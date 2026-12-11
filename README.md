# FLT Proof Watch

Independent, read-only source audit of the proof spine of the
[Imperial College London Lean FLT project](https://github.com/ImperialCollegeLondon/FLT).
It reports explicit `sorry` and `admit` spellings in `FLT/Proof.lean` and links
each finding to the exact upstream commit. It never runs upstream code, uses
no model or personal token, and does not file issues or open pull requests.

## Run locally

```sh
python3 -m unittest discover -s tests -v
git clone --depth 1 https://github.com/ImperialCollegeLondon/FLT.git flt-upstream
python3 audit.py --repo flt-upstream
```

The included GitHub Actions workflow tests the scanner and uploads its JSON
report on manual runs, pushes, or every half hour at minutes 07 and 37 UTC.
GitHub may delay a scheduled run. Reports are retained for 14 days.

## Limits

This is a deliberately narrow scan of literal source text, not a Lean parser
or proof checker. Zero findings is not proof completion: imported declarations,
axioms, generated terms, tactics, and other files are outside its scope.
See the upstream project for proof ownership, contribution rules and status.
