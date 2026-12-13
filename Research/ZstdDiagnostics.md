# Diagnostic Zstandard decoding

[RFC 8878 §3](https://www.rfc-editor.org/rfc/rfc8878.html#section-3)
requires a precise error and message when a decoder declines
a stream parameter. The Option-valued reference distinguishes
success from failure but cannot say whether a smaller window
or an absent dictionary caused the failure. `Zstd.Report`
now refines the incremental decoder. The `Pipe zstd` and
`Pipe zstd-inclusive` paths use this reader.

## Observable contract

The pure result is `Except Fault Bytes`. Each fault has a
stable symbolic code and a detail string. Window errors include
the requested and allowed sizes. Dictionary errors distinguish
an unavailable ID, a different supplied ID and a public policy
requiring registration. Private use remains the default.
The descriptor's unused bit is still accepted and the reserved
bit rejected. Raw and formatted dictionary-file validation still
precedes stream processing.

The CLI writes the symbolic code and message to stderr. Exit
5 still signals an incomplete or empty stream and 9 a rejection
while reading. Exit 1 is a command error, and 7 covers dictionary
file validation. Use the symbolic code to select recovery. A
later failure can follow delivered bytes. Successful EOF remains
mandatory before committing data. No new user data is included
in errors beyond numeric format fields and counts.

| Condition | Representative code |
|---|---|
| Policy window exceeded | `ZSTD_WINDOW_LIMIT` |
| Missing or mismatched ID | `ZSTD_MISSING_DICTIONARY`, `ZSTD_WRONG_DICTIONARY` |
| Public policy declines a reserved ID | `ZSTD_UNREGISTERED_DICTIONARY` |
| Output allowance exhausted | `ZSTD_OUTPUT_LIMIT` |
| Encoded block expands beyond its permitted size | `ZSTD_BLOCK_EXPANSION` |
| Distance-rule violation or unavailable source | `ZSTD_DISTANCE`, `ZSTD_MISSING_HISTORY` |
| Literal payload too short for its shape | `ZSTD_LITERAL_SIZE` |
| Content length or checksum mismatch | `ZSTD_CONTENT_SIZE`, `ZSTD_CHECKSUM` |

See [Fault.code and Fault.detail](../RCompress/Formats/Zstd/Report/ZstdFault.lean)
for the full set. Several unrelated syntax errors share a
category, for example a bad literal stream and a missing
Huffman tree. An error identifies the first failed check in
this pipeline. Another independent failure may be masked.
The RFC and inclusive distance rules are selected by the
caller, without retry under a different rule.

## Proofs and algorithm

- `start_eq` preserves initialization and skip handling.
  `tooWide` and `failStart` characterize the configured
  window refusal. `reserved`, `missing` and `mismatch` give
  the precise dictionary selection conditions. No lookup is
  inferred from a file name or assumed to authenticate data.
- `literalBody` checks the
  [one- or four-stream lower bound](VerifiedErrata.md).
  `body_eq` and `literals_eq` prove no valid section is lost.
  The header is read once. The gate is constant arithmetic
  on sizes before the indicated data are cut or decoded.
- `replay_eq` relates the budget and bytes-spent counters to
  the original countdown. The new path checks the same forms
  and calls the same rolling or dictionary copy code. Only on
  a failed guard does it inspect which conjunct failed.
  `violation_ok` yields a `Reason` with positive evidence
  for the selected comparison. `need` assigns the block
  ceiling first if both size limits are exceeded. A message
  says how many bytes the current block already needs. A
  malformed block may never have a complete decoded size.
- `produce_eq`, `wrongSize` and `wrongHash` cover end checks
  and `step_eq` proves the typed driver erases to exactly the
  original state and output after a byte. It still consumes a
  block at a time through the same input scanner. Numeric
  reporting adds counters and error values. No second frame
  decode or retry with a larger resource allowance is required.
- `success` gives soundness and completeness under policy and
  output budget. `sameError` includes the full diagnostic on
  any two packetizations of the same bytes. `event` and
  `resumes` relate the pull loop to all future bytes.
  `irreversible` distinguishes a permanent error from a
  pause. EOF is evaluated separately. A short prefix on a
  live transport is not by itself grounds to reject.

## Checks and application

```bash
set -euo pipefail
lake build Pipe ReportStudy
lake exe ReportStudy .lake/diagnostic | cmp - Research/Data/Reports.csv
p=.lake/build/bin/Pipe
while IFS=, read -r name _ cap code _
do
  case "$name" in
    case|registration|different) continue ;;
  esac
  case "$code" in
    ZSTD_EMPTY|ZSTD_SHORT_HEADER|ZSTD_SHORT_BLOCK|ZSTD_SHORT_CHECKSUM) expected=5 ;;
    *) expected=9 ;;
  esac
  for n in 1 5 2048
  do
    if "$p" zstd "$n" "$cap" < ".lake/diagnostic/$name.zst" > .lake/report.out 2> .lake/report.err
    then exit 1
    else test "$?" -eq "$expected"
    fi
    grep -q "^$code " .lake/report.err
  done
done < Research/Data/Reports.csv
"$p" zstd-inclusive 1 1027 < .lake/diagnostic/atwindow.zst > .lake/report.ok
test "$(wc -c < .lake/report.ok)" -eq 1027
```

[Cases](Data/Reports.csv) cover 22 fault codes, each tested with
all pairs of cuts and inserted empty packets plus separate
one-byte replay. The suite exercises 26 cases and 2,475 cut
pairs. Its pure policy harness includes public registration and
a deliberately mismatched dictionary. Other cases also go
through actual pipes at three read widths. A repeated match
using distance 1,024 at window 1,024 fails under the strict
rule and yields 1,027 bytes under the inclusive rule.
Both registered and matching private dictionary controls pass.
The [maximum alphabet witness](OffsetSpan.md) with nine bytes
of credit emits seven provisional bytes. The new message
reports that the final block needs at least three and has
only two left. The 55 full Canterbury settings and the raw
and formatted dictionary fixtures also passed.

In a port, carry the specific fault through the transport
instead of reconstructing it from final buffer sizes. Preserve
the selected precedence and validate formatted dictionaries
outside the frame state machine. Keep policy checks separate
from content errors. This result proves the pure decoder and
tests the IO adapter. Filesystem behavior, localized messages
and platform allocation failures are outside the proof.
