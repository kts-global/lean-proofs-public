# Foundations of Jacobs Geometry

## Moving Infinity in Both Directions: Distance, Direction and Time

### Every Point an Origin

Tim Jacobs  
KTS Global  
Geometry Intelligence Research Programme  
Dubai, United Arab Emirates

Original scientific manuscript: 29 December 2026 (edition 0.4, published as version 1.0.0)

## Abstract

Two observers leave a common point in opposite directions at equal speed. Their combined signed displacement is zero and their midpoint remains fixed. Their separation and accumulated movement can nevertheless continue to increase without bound.

Foundations of Jacobs Geometry examines the relationships between geometric extension, realised movement, distance, direction, time and observation. It distinguishes the unbounded availability of geometric positions from the conditions under which an evolving system actually reaches them.

The accompanying Lean 4 project provides formal proofs of specified results using Mathlib. The manuscript distinguishes formally checked statements from supplementary hand derivations and open research questions.

## Principal construction

![Two endpoints moving equal distances in opposite directions from a fixed origin](docs/Two-Opposing-Extensions.svg)

Let $`P`$ be a fixed origin and $`u`$ a unit direction. For a common nonnegative speed $`v`$, integrable on finite initial intervals, define

```math
L(t)=\int_0^t v(s)\,ds, \qquad X_+(t)=P+L(t)u, \qquad X_-(t)=P-L(t)u.
```

Then

```math
(X_+(t)-P)+(X_-(t)-P)=0, \qquad \frac{X_+(t)+X_-(t)}{2}=P, \qquad \|X_+(t)-X_-(t)\|=2L(t).
```

For outward monotone travel, the total length of the two paths is also twice the common advance. The finite polygonal subdivision identity is formalised. The passage to the supremum defining path length is a hand argument in the paper.

## Moving infinity

The two endpoints together visit every finite signed coordinate on their line if and only if

```math
\lim_{t\to\infty}\int_0^t v(s)\,ds=+\infty.
```

A time existing for each finite target is different from one finite time at which every target is reached. No additional real point called infinity is introduced.

## Examples

| Speed law | Accumulated distance | Behaviour |
|---|---|---|
| Constant $`v>0`$ | $`vt`$ | Unbounded linear travel |
| $`1/(1+t)`$ | $`\log(1+t)`$ | Unbounded logarithmic travel |
| $`1/(1+t)^2`$ | $`t/(1+t)`$ | Bounded travel, below one |
| $`1/(T-t)`$, $`t<T`$ | $`\log(T/(T-t))`$ | Every finite radius before $`T`$ |

The deadline example is a mathematical construction, not a claim of physically attainable unlimited speed.

## Formal modules

| Module | Theorems | Subject |
|---|---:|---|
| [Rays](JacobsGeometry/Rays.lean) | 10 | Distance, opposing rays, origins and incidence |
| [Clocks](JacobsGeometry/Clocks.lean) | 12 | Speed integrals, coverage and time |
| [Extension](JacobsGeometry/Extension.lean) | 3 | Integrated motion and complete reach |
| [Direction](JacobsGeometry/Direction.lean) | 5 | Radial progression and logarithmic variation |
| [Mirror](JacobsGeometry/Mirror.lean) | 7 | Reflection and transverse observation |
| Total | 37 | Named theorems |

The count includes supporting lemmas and is not a claim of 37 independent discoveries. Some results are already in Mathlib or are classical. [`JacobsGeometry.lean`](JacobsGeometry.lean) imports all five modules.

## Investigations

- Intrinsic distance along a unit line; equal and unequal opposing extensions.
- Zero resultant displacement with positive movement.
- Necessary and sufficient conditions for complete reach.
- Positive speed with bounded travel, and unlimited reach before a finite deadline.
- Radial advancement and the effect of direction.
- Changes of origin, overlapping histories and simultaneous encounters.
- Reflection, translation and critical-line zeta-zero symmetry.
- Limits of one-dimensional observation; logarithmic change and accumulated variation.

## Verification

- Lean 4.34.1, Mathlib v4.34.1 (`d13f23b`).
- [Verification log](verification/Verification.log) and [replay log](verification/Replay-2026-12-29.log), both dated 29 December 2026, run for the author on Linux with warnings treated as errors.
- [Declaration index](verification/Declaration-Index.csv): file, line, printed type and axioms for all 37.
- Axioms used: `propext`, `Classical.choice`, `Quot.sound`. No `sorry` or added axioms.
- No independent replay, second-kernel check or peer review has taken place.

To reproduce, from this directory:

```bash
lake update
lake exe cache get
lake env bash replay.sh
```

Expected final line: `PASS: 37 named theorems checked; axiom lists within allowed set.`

## Scientific limitations

This work uses conventional mathematics and establishes no new physical law. The critical-line results do not establish the Riemann hypothesis. The logarithmic variation results do not establish Navier–Stokes regularity. Formal verification of the listed theorems does not establish priority, peer review or the correctness of every statement in the manuscript.

## Documents

- [Foundations of Jacobs Geometry (PDF)](docs/Foundations-of-Jacobs-Geometry.pdf) · [Markdown](docs/Foundations-of-Jacobs-Geometry.md)
- [Evidence and Proof Guide](docs/Evidence-and-Proof-Guide.md)
- [Mathematical evidence matrix](docs/Mathematical-Evidence-Matrix.csv)
- [Declaration index](verification/Declaration-Index.csv)
- [Verification records](verification/)

## Citation

Tim Jacobs. *Foundations of Jacobs Geometry: Moving Infinity in Both Directions: Distance, Direction and Time.* Version 1.0.0, KTS Global, Dubai, 2026. [10.5281/zenodo.25760643](https://doi.org/10.5281/zenodo.25760643). Proof library: [10.5281/zenodo.25760658](https://doi.org/10.5281/zenodo.25760658). See [`CITATION.cff`](CITATION.cff).

## Author

Tim Jacobs, Founder and CEO, KTS Global; developer of Geometry Intelligence.
[ORCID 0009-0008-7130-1448](https://orcid.org/0009-0008-7130-1448) · [tim-jacobs.net](https://tim-jacobs.net/) · [ktsglobal.live](https://ktsglobal.live/) · [geometricintelligence.ai](https://geometricintelligence.ai/)

Research direction and publication: Tim Jacobs. Drafting and Lean proof development used AI assistance under his direction. Built on Lean and Mathlib.

Unrelated to Harold R. Jacobs' school textbook *Geometry*.

## Licence

Free for research and other noncommercial use. Code: PolyForm Noncommercial 1.0.0 ([`LICENSE`](LICENSE)). Paper and documentation: CC BY-NC 4.0 ([`LICENSE-DOCS`](LICENSE-DOCS)). Commercial use needs a separate written licence; see [`LICENSING.md`](LICENSING.md).

Independent examination, reproduction and correction are welcome.
