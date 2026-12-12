# Exact-count BLR majority decoding for finite groups

This is a Lean formalization of the three-query additive test with Boolean output
(`ZMod 2`), on an arbitrary finite group written additively. The domain need not be
commutative. For a map f, let N be the domain size and R the number of ordered
pairs rejected. If 9R < 2N², the executable majority decoder is additive, and it is
the unique homomorphism at Hamming distance d with 3d < N.

The proof gives 3dN ≤ R + 6d². In particular, it proves the convenient explicit
consequences 11d < N and 27dN ≤ 11R. The code uses exact natural-number counts,
not simulated probabilities. The 2/9 boundary is real in this general source-group
model: on Z/3 → Z/2, the map 0,1,1 has precisely two rejected pairs out of nine,
equals its own strictly determined majority decoder, and is not additive.
This is not a claim about an endpoint example on a Boolean cube.

## Formalization and scope

- `Pairing.lean` charges each disagreeing pair of votes to one of two
  original test failures by bijective translations.
- `Majority.lean` implements majority and uses the exact disagreement
  count of the two vote values to get a pointwise two-thirds bound.
- `Glue.lean` intersects three sets of good votes and uses an identity
  valid without commuting the inputs. `Distance.lean` counts rejected
  pairs using both the per-input vote bound and pairwise independence.
- `Decoder.lean` constructs the additive map and proves its uniqueness;
  `Sharper.lean` derives the stated distance estimates.
- `Boundary.lean` checks the Z/3 witness with the Lean kernel.

The technique and 2/9 regime are classical. See [Blum, Luby and Rubinfeld,
*Self-Testing/Correcting with Applications to Numerical Problems*](https://doi.org/10.1016/0022-0000(93)90044-W)
and [Bellare, Coppersmith, Håstad, Kiwi and Sudan, *Linearity Testing in Characteristic Two*](https://cseweb.ucsd.edu/~mihir/papers/linearity.pdf).
[CSLib Frontier's related formalization](https://github.com/cslib-community/cslib-frontier/blob/8b5d0d691a891d5c051c4d5518af1c049884b3ce/CslibFrontier/Computability/PropertyTesting/Boolean/SharpLinearityAndGroupBLR.lean)
proves the 2/9 result on finite commutative domains with more general targets,
along with sharpness witnesses. This artifact takes the complementary scope of
possibly noncommutative source groups and a Boolean target, with an explicit
executable decoder. It is an independent local proof, not a first proof, a
P vs NP breakthrough, or a submission to OpenGoat.

## Replay

Use Lean 4.37.0-rc2, the Mathlib revision in `PIN.txt`, and an existing checkout
with its prebuilt Lake dependencies. This builds only these local source files,
not the entire Mathlib or CSLib library. The audit is an ordinary importing
client. The exhaustive finite regressions are independent checks, not the proof.

```sh
./replay.sh /path/to/prepared-checkout /path/to/lean-4.37.0-rc2/bin
```
