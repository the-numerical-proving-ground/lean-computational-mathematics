# Numerical stability benchmarks

[`numerical_stability_tasks.tex`](numerical_stability_tasks.tex) contains
the benchmark tasks and comparison protocol for formalizing numerical
stability results.

Build the report with a TeX distribution and `latexmk`:

```text
latexmk -pdf -interaction=nonstopmode numerical_stability_tasks.tex
```

Run `latexmk -c` to remove intermediate files. The generated PDF and auxiliary
files stay outside Git.
