import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace JacobsGeometry
noncomputable section
open Complex

def scan (h : ℝ) : ℂ := ⟨1/2,h⟩

theorem scan_reflection (h : ℝ) :
    1 - scan h = scan (-h) ∧ star (scan h) = scan (-h) := by
  constructor <;> apply Complex.ext <;> simp [scan]
  ring

theorem transverse_distance (z : ℂ) (h : ℝ) :
    ‖z - scan h‖ ^ 2 = (z.re-1/2)^2 + (z.im-h)^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [scan,pow_two]

theorem distance_minimum (z : ℂ) (h : ℝ) :
    (z.re-1/2)^2 ≤ ‖z - scan h‖ ^ 2 ∧
    (‖z - scan h‖ ^ 2 = (z.re-1/2)^2 ↔ h = z.im) := by
  rw [transverse_distance]
  refine ⟨le_add_of_nonneg_right (sq_nonneg _),?_⟩
  rw [add_eq_left, sq_eq_zero_iff, sub_eq_zero, eq_comm]

theorem positive_half_zero {s : ℂ} (hs : 0 < s.re) :
    riemannZeta s = 0 ↔ completedRiemannZeta s = 0 := by
  have hn : s ≠ 0 := fun h => by simp [h] at hs
  rw [riemannZeta_def_of_ne_zero hn,div_eq_zero_iff]
  simp [Gammaℝ_ne_zero_of_re_pos hs]

theorem strip_pair {z : ℂ} (hl : 0 < z.re) (hr : z.re < 1) :
    riemannZeta z = 0 ↔ riemannZeta (1-z) = 0 := by
  have hs : 0 < (1-z).re := by simp; linarith
  rw [positive_half_zero hl,positive_half_zero hs,completedRiemannZeta_one_sub]

theorem paired_zeros (h : ℝ) :
    riemannZeta (scan h) = 0 ↔ riemannZeta (scan (-h)) = 0 := by
  rw [← (scan_reflection h).1]
  exact strip_pair (by norm_num [scan]) (by norm_num [scan])

theorem symmetric_off_line :
    ∃ F : ℂ → ℂ, (∀ z, F (1-z) = F z) ∧ (∀ z, F (star z) = star (F z)) ∧
    (∀ h : ℝ, F (scan h) ≠ 0) ∧
    ∃ z : ℂ, 0 < z.re ∧ z.re < 1 ∧ z.re ≠ 1/2 ∧ F z = 0 := by
  refine ⟨fun z => (z-1/4)*(z-3/4),?_,?_,?_,?_⟩
  · intro z; ring
  · intro z; simp [mul_comm]
  · intro h
    apply mul_ne_zero
    · apply sub_ne_zero.mpr; intro e; have := congrArg Complex.re e; norm_num [scan] at this
    · apply sub_ne_zero.mpr; intro e; have := congrArg Complex.re e; norm_num [scan] at this
  · exact ⟨1/4,by norm_num,by norm_num,by norm_num,by simp⟩
end
end JacobsGeometry
