# Mathematical physics results

A collection of reproducible mathematical results for many-body physics, maintained under the handle `scarlet-devil`. Each entry states its precise scope, model convention, verification method and limitations. The [machine-readable catalog](catalog.json) uses stable result identifiers.

| ID | Result | Verification |
| --- | --- | --- |
| [MP01-A](results/MP01-A/README.md) | Failure of eventual full-window Pick positivity in a hard-cutoff IPT–DMFT dimer | Coq 8.20.1 and recursive `coqchk` |

## Reproduce MP01-A

With Python 3.10 or later and the standard Coq 8.20.1 distribution on the executable path, run this command from the repository root.

```sh
python3 results/MP01-A/verify.py
```

The script compiles source copies in an empty temporary directory. It needs no network access. The printed assumptions and kernel check concern the mathematical statements in [Main.v](results/MP01-A/proof/Main.v). The correspondence with the cited physics paper is documented in the [result note](results/MP01-A/README.md).

This is an AI-assisted research record. No journal publication, external peer review or priority claim is implied.

