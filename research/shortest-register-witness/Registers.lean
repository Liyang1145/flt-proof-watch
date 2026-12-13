import Bound
import Mathlib.Tactic.Ring

namespace PrefixSurvivor

abbrev State (k : ℕ) := ℚ × (Fin k → ℚ)

def next {k : ℕ} (d : Fin k → ℚ) (H : Fin k → Fin k → ℚ) (z : State k) (i : Fin k) :
    State k := (z.1 - d i * z.2 i, fun j => z.2 j - H j i * z.2 i)

def encode {k : ℕ} (z : State k) : Option (Fin k) → ℚ
  | none => z.1
  | some i => z.2 i

def step {k : ℕ} (d : Fin k → ℚ) (H : Fin k → Fin k → ℚ) (i : Fin k) :
    (Option (Fin k) → ℚ) →ₗ[ℚ] (Option (Fin k) → ℚ) where
  toFun z j :=
    match j with
    | none => z none - d i * z (some i)
    | some j => z (some j) - H j i * z (some i)
  map_add' x y := by
    funext j
    cases j <;> simp <;> ring
  map_smul' a x := by
    funext j
    cases j <;> simp <;> ring

@[simp] theorem step_encode {k : ℕ} (d : Fin k → ℚ) (H : Fin k → Fin k → ℚ)
    (i : Fin k) (z : State k) : step d H i (encode z) = encode (next d H z i) := by
  funext j
  cases j <;> rfl

@[simp] theorem run_encode {k : ℕ} (d : Fin k → ℚ) (H : Fin k → Fin k → ℚ)
    (w : List (Fin k)) (z : State k) :
    run (step d H) w (encode z) = encode (w.foldl (next d H) z) := by
  induction w generalizing z with
  | nil => rfl
  | cons i w ih => simp [run, ih]

def score {k : ℕ} (d e : Fin k → ℚ) (H G : Fin k → Fin k → ℚ)
    (x y : State k) (w : List (Fin k)) : ℚ :=
  (w.foldl (next d H) x).1 * (w.foldl (next e G) y).1

theorem register_bound {k : ℕ} (d e : Fin k → ℚ) (H G : Fin k → Fin k → ℚ)
    (x y : State k) (w : List (Fin k))
    (hw : score d e H G x y w ≠ 0)
    (hs : ∀ v : List (Fin k), 0 < v.length → v.length < w.length → score d e H G x y v = 0) :
    w.length ≤ (k + 1) ^ 2 := by
  let ev : (Option (Fin k) → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj none
  have ev_run (a : Fin k → ℚ) (B : Fin k → Fin k → ℚ)
      (z : State k) (v : List (Fin k)) :
      ev (run (step a B) v (encode z)) = (v.foldl (next a B) z).1 := by
    rw [run_encode]
    rfl
  have hh := shortest_length_bound (step d H) (step e G) ev ev (encode x) (encode y) w
  simp only [ev_run, Fintype.card_option, Fintype.card_fin] at hh
  simpa [pow_two] using hh hw hs

theorem short_witness {k : ℕ} (d e : Fin k → ℚ) (H G : Fin k → Fin k → ℚ)
    (x y : State k)
    (hex : ∃ w : List (Fin k), 0 < w.length ∧ score d e H G x y w ≠ 0) :
    ∃ w : List (Fin k), 0 < w.length ∧ w.length ≤ (k+1)^2 ∧ score d e H G x y w ≠ 0 := by
  classical
  let P (n : ℕ) := ∃ w : List (Fin k), w.length = n ∧ 0 < w.length ∧ score d e H G x y w ≠ 0
  have hP : ∃ n, P n := by
    obtain ⟨w, hp, hn⟩ := hex
    exact ⟨w.length, w, rfl, hp, hn⟩
  obtain ⟨w, hlen, hpos, hnz⟩ := Nat.find_spec hP
  refine ⟨w, hpos, register_bound d e H G x y w hnz ?_, hnz⟩
  intro v hv hlt
  by_contra hvn
  exact (Nat.find_min hP (hlt.trans_eq hlen)) ⟨v, rfl, hv, hvn⟩

#print axioms register_bound
#print axioms short_witness

end PrefixSurvivor
