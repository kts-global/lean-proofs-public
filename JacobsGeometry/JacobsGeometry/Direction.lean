import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace JacobsGeometry
open MeasureTheory Set

theorem radial_derivative {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : ℝ → E} {v p : E} {t : ℝ} (hd : HasDerivAt X v t) (hn : X t ≠ p) :
    HasDerivAt (fun s => ‖X s - p‖) (inner ℝ (X t-p) v / ‖X t-p‖) t := by
  have h : ‖X t-p‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hn)
  have e := (hd.sub_const p).norm_sq.sqrt (pow_ne_zero 2 h)
  simp only [Real.sqrt_sq (norm_nonneg _)] at e
  rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)] at e
  exact e

theorem turn_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (p : E) {X V : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ uIcc a b, HasDerivAt X (V t) t)
    (hi : IntervalIntegrable V volume a b) :
    |dist (X b) p - dist (X a) p| ≤ ∫ t in a..b, ‖V t‖ := by
  apply le_trans (abs_dist_sub_le _ _ _)
  rw [dist_eq_norm, ← intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  exact intervalIntegral.norm_integral_le_integral_norm hab

theorem log_rate {G : ℝ → ℝ} {b t g : ℝ} (hb : 0 < b) (hp : 0 < G t)
    (hd : HasDerivAt G g t) :
    HasDerivAt (fun x => Real.log (G x / b)) (g/G t) t := by
  have h := (hd.div_const b).log (div_ne_zero hp.ne' hb.ne')
  rw [div_div_div_cancel_right₀ hb.ne'] at h
  exact h

theorem log_scaling {G b : ℝ} (hg : 0 < G) (hb : 0 < b) (n : ℕ) :
    Real.log ((2:ℝ)^n*G/b) - Real.log (G/b) = n * Real.log 2 ∧
    Real.log (G/(2:ℝ)^n/b) - Real.log (G/b) = -(n * Real.log 2) := by
  have h : (2:ℝ)^n ≠ 0 := pow_ne_zero n (by norm_num)
  rw [Real.log_div (mul_ne_zero h hg.ne') hb.ne',Real.log_div hg.ne' hb.ne',
    Real.log_mul h hg.ne',Real.log_div (div_ne_zero hg.ne' h) hb.ne',
    Real.log_div hg.ne' h, Real.log_pow]
  constructor <;> ring

theorem log_expenditure {G V : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hp : ∀ t ∈ uIcc a b, 0 < G t) (hd : ∀ t ∈ uIcc a b, HasDerivAt G (V t) t)
    (hi : IntervalIntegrable (fun t => V t / G t) volume a b) :
    |Real.log (G b) - Real.log (G a)| ≤ ∫ t in a..b, |V t / G t| := by
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => Real.log (G t)) (fun t ht => (hd t ht).log (hp t ht).ne') hi
  rw [← e]
  simpa only [Real.norm_eq_abs] using
    (intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun t => V t / G t) hab)
end JacobsGeometry
