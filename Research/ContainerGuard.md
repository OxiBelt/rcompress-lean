# Rejecting over-budget archives from a directory probe

[Directory lookup](ContainerDirectoryJump.md) alone cannot
validate an untrusted file. However, it can supply a necessary
condition for successful extraction. Use a one-sided guard.

1. For the profile allowing arbitrary padding after the
   final footer, run ordinary extraction directly.
2. Otherwise, try [indexed listing](ContainerListing.md)
   using the declared footer convention. A local failure
   rules out successful full extraction.
3. If no directory is present, fall back to full extraction.
   If present, compare the reconstructed total with the
   caller's output limit. Failure is definitive.
4. On a pass perform the ordinary **complete** extraction,
   including layout, referenced data and integrity checks.

## Why the short query is safe here

[DirectoryGuard](../RCompress/Algorithms/DirectoryGuard.lean)
proves that a successful extraction implies an accepted
layout with total charge at most the limit. Hence all of
its required directory and footer observations are truthful
and the check passes. Contraposition gives a sound rejection
on arbitrary inputs. `identical` proves equality of the
complete optional archive for every input, limit, policy
and caller-supplied dictionary environment.

This reasoning permits the [27-byte recovery shortcut](ContainerFooterMinimum.md)
**inside this guard**, even on untrusted input. On a file
where its promise fails, any false pass still goes through
the ordinary decoder. [DirectoryCounter](../RCompress/Experiments/DirectoryCounter.lean)
shows why the final check must stay. A changed length
byte can pass the short guard while failing the longer
one. Another input has an intact local footer but contains
no resource. Neither is accepted.

[DirectoryThreshold](../RCompress/Cost/DirectoryThreshold.lean)
proves the converse on a narrower domain. For a valid
physical-last file with a directory, the check passes
exactly at and above the extraction threshold. It has
no such guarantee when the directory is absent.

## Experiment and trade-offs

`lake exe CGuardStudy` compares the guard with direct
extraction. [The log](Data/CGuard.txt) covers 170 valid
file and budget queries for each convention, with 74
early refusals per convention and four insufficient
budgets left to ordinary extraction because there is
no directory. For each footer mode it also exercises
8,976 prefix, mutation and budget combinations. There
were 230 successes, 6,618 early refusals and 2,128
later refusals in each run. The different guard outcomes
on the separate counterexample are proved in Lean. The
trailing-padding fallback was also compared on these
inputs.

Potential use depends on the incidence of early rejection.
For large over-budget resources, the directory read can
avoid touching most payload bytes. On success the reference
code pays for an extra directory traversal. A malformed
file can still force an expensive directory parse. The
output limit does not bound allocation for the index.
Use checked extents and a separate storage policy. The
theorem preserves the optional archive. It does not
preserve the first failing diagnostic or failure timing.
