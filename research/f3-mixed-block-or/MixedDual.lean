import MixedGeometry
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

set_option autoImplicit false
open scoped BigOperators
namespace MixedOR
open AdaptiveOR
open OrbitAction (F)

structure Hard (I W : Type*) [Fintype I] [DecidableEq I] [Fintype W] where
  mass : W → ℚ
  distribution : Law mass
  world : W → Table I
  nonempty_world : ∀ w, world w ≠ (fun _ => false)
  cap : ℚ
  cap_pos : 0 < cap
  pointwise : ∀ q : Query I, (∑ w, mass w * hitWeight (eval (world w) q)) ≤ cap

theorem hit_mul (x y : F) :
    (hitWeight (x*y) : ℚ) = hitWeight x * hitWeight y := by
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hitWeight, hx, hy, mul_eq_zero]

def Hard.mix {I J W U : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype W] [Fintype U]
    (a : Hard I W) (b : Hard J U) : Hard (I ⊕ J) (W × U) where
  mass w := a.mass w.1 * b.mass w.2
  distribution := by
    constructor
    · intro w; exact mul_nonneg (a.distribution.1 _) (b.distribution.1 _)
    · rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, a.distribution.2, b.distribution.2, one_mul]
  world w := combine (a.world w.1) (b.world w.2)
  nonempty_world w := combine_ne_zero _ _ (a.nonempty_world _) (b.nonempty_world _)
  cap := a.cap * b.cap
  cap_pos := mul_pos a.cap_pos b.cap_pos
  pointwise q := by
    simp only [eval_combine, hit_mul]
    let A (w : W) : ℚ := a.mass w * hitWeight (eval (a.world w) (q ∘ Sum.inl))
    let B (u : U) : ℚ := b.mass u * hitWeight (eval (b.world u) (q ∘ Sum.inr))
    calc
      _ = ∑ w : W × U, A w.1 * B w.2 := by
        apply Finset.sum_congr rfl
        intro w _
        dsimp [A,B]
        ring
      _ = (∑ w, A w) * (∑ u, B u) := by rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
      _ ≤ a.cap * b.cap := mul_le_mul (a.pointwise _) (b.pointwise _)
        (Finset.sum_nonneg fun u _ => mul_nonneg (b.distribution.1 u) (hit_nonneg _))
        a.cap_pos.le

def Hard.rename {I J W : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype W]
    (a : Hard I W) (e : I ≃ J) : Hard J W where
  mass := a.mass
  distribution := a.distribution
  world w := relabel e (a.world w)
  nonempty_world w := relabel_ne_zero e _ (a.nonempty_world w)
  cap := a.cap
  cap_pos := a.cap_pos
  pointwise q := by simpa only [eval_relabel] using a.pointwise (q ∘ e)

def padding (I : Type*) [Fintype I] [DecidableEq I] : Hard I Unit where
  mass _ := 1
  distribution := ⟨fun _ => by norm_num, by simp⟩
  world _ _ := true
  nonempty_world _ h := by have hh := congrFun h (fun _ => false); contradiction
  cap := 1
  cap_pos := by norm_num
  pointwise q := by simp [eval_all_true, hitWeight]

def orbitBlocks {k b : Nat} (masks tickets : Fin 5 → Nat) (den cap : Nat)
    (hd : 0 < den) (hc : 0 < cap) (ht : (∑ i, tickets i) = den)
    (hn : ∀ i : Fin 5, ∃ v : OrbitAction.Vertex k, OrbitAction.fromMask (masks i) v = true)
    (h : ∀ d ≤ k, (∑ q ∈ OrbitAction.slice k d, OrbitAction.profile masks tickets q) ≤
      cap * (OrbitAction.slice k d).card) :
    Hard (Fin b × Fin k) (OrbitAction.TensorWitness k b) where
  mass := OrbitAction.tensorWeight tickets den
  distribution := OrbitAction.tensor_law _ _ hd ht
  world w := flatten (OrbitAction.tensorWorld masks w)
  nonempty_world w := flatten_ne_zero _ (OrbitAction.tensor_positive masks hn w)
  cap := ((cap : ℚ) / den)^b
  cap_pos := pow_pos (div_pos (by exact_mod_cast hc) (by exact_mod_cast hd)) _
  pointwise q := by
    simp only [eval_flatten]
    exact OrbitAction.tensor_cap masks tickets den cap hd ht h _

def accept {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S] (r : S → ℚ)
    (alg : S → Tree (Query I) F) (f : Table I) : ℚ :=
  approval r alg (eval f)

theorem accept_zero {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S] (r : S → ℚ)
    (alg : S → Tree (Query I) F) : accept r alg (fun _ => false) = approval r alg (fun _ => 0) := by
  unfold accept
  congr 1
  funext q
  exact eval_all_false q

theorem Hard.lower {I W S : Type*} [Fintype I] [DecidableEq I] [Fintype W] [Fintype S] (a : Hard I W)
    (r : S → ℚ) (hr : Law r) (alg : S → Tree (Query I) F) (T : Nat)
    (hT : ∀ s, (zeroPath (alg s)).length ≤ T) (eps : ℚ) (heps : 0 ≤ eps) (hhalf : eps < 1 / 2)
    (hz : accept r alg (fun _ => false) ≤ eps)
    (hp : ∀ f : Table I, f ≠ (fun _ => false) → 1 - eps ≤ accept r alg f) :
    ((1 - 2 * eps) / (1 - eps)) / a.cap ≤ (T : ℚ) := by
  let e := accept r alg (fun _ => false)
  have he : e ≤ eps := hz
  have he₁ : 0 < 1 - e := by linarith
  have hep : 0 < 1 - eps := by linarith
  have hl : 1 - eps ≤ ∑ w, a.mass w * accept r alg (a.world w) := by
    calc
      _ = (∑ w, a.mass w) * (1 - eps) := by rw [a.distribution.2, one_mul]
      _ ≤ _ := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun w _ =>
          mul_le_mul_of_nonneg_left (hp _ (a.nonempty_world w)) (a.distribution.1 w)
  have hA : 1 - eps ≤ e + (1 - e) * ((T : ℚ) * a.cap) := by
    exact hl.trans (by
      simpa only [e, accept, accept_zero r alg] using adaptive_average a.mass a.distribution
        (fun w => eval (a.world w)) a.cap a.cap_pos.le a.pointwise r hr alg T hT)
  have hB : (1 - eps - e) / (1 - e) ≤ (T : ℚ) * a.cap := by
    apply (div_le_iff₀ he₁).2
    nlinarith only [hA]
  have hC : (1 - 2 * eps) / (1 - eps) ≤ (1 - eps - e) / (1 - e) := by
    apply (div_le_div_iff₀ hep he₁).2
    have hh := mul_nonneg heps (sub_nonneg.mpr he)
    nlinarith only [hh]
  exact (div_le_iff₀ a.cap_pos).2 (hC.trans hB)
end MixedOR
