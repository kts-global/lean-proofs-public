import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/- A unit direction, no dimension parameter and no preferred origin. -/
namespace JacobsGeometry
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def point (p u : E) (x : ℝ) := p + x • u

theorem line_metric (p u : E) (hu : ‖u‖ = 1) (s t : ℝ) :
    dist (point p u s) (point p u t) = |s - t| := by
  rw [dist_eq_norm, point, point, add_sub_add_left_eq_sub, ← sub_smul,
    norm_smul, Real.norm_eq_abs, hu, mul_one]

theorem opposite_radii (p u : E) (hu : ‖u‖ = 1) {r : ℝ} (hr : 0 ≤ r) :
    dist (point p u r) p = r ∧ dist (point p u (-r)) p = r := by
  simp [point, dist_eq_norm, norm_smul, hu, Real.norm_eq_abs, abs_of_nonneg hr]

theorem both_beyond (p u : E) (hu : ‖u‖ = 1) (B : ℝ) :
    ∃ r : ℝ, 0 ≤ r ∧ B < dist (point p u r) p ∧ B < dist (point p u (-r)) p := by
  have h : 0 ≤ |B| + 1 := by linarith [abs_nonneg B]
  obtain ⟨ha,hb⟩ := opposite_radii p u hu h
  exact ⟨_,h,by rw [ha]; linarith [le_abs_self B],by rw [hb]; linarith [le_abs_self B]⟩

theorem joint_motion (p u : E) (hu : ‖u‖ = 1) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    dist (point p u a) (point p u (-b)) = a + b ∧
    (point p u a - p) + (point p u (-b) - p) = (a - b) • u ∧
    (1/2 : ℝ) • (point p u a + point p u (-b)) = point p u ((a-b)/2) := by
  refine ⟨?_,?_,?_⟩
  · rw [line_metric p u hu, sub_neg_eq_add, abs_of_nonneg (add_nonneg ha hb)]
  · unfold point; module
  · unfold point; module

theorem equal_motion (p u : E) (hu : ‖u‖ = 1) {r : ℝ} (hr : 0 ≤ r) :
    (point p u r - p) + (point p u (-r) - p) = 0 ∧
    (1/2 : ℝ) • (point p u r + point p u (-r)) = p ∧
    dist (point p u r) (point p u (-r)) = 2*r ∧
    dist (point p u r) p + dist (point p u (-r)) p = 2*r := by
  obtain ⟨h1,h2,h3⟩ := joint_motion p u hu hr hr
  obtain ⟨h4,h5⟩ := opposite_radii p u hu hr
  exact ⟨by simpa using h2, by simpa [point] using h3, by rw [h1,two_mul],
    by rw [h4,h5,two_mul]⟩

theorem rebase (p u : E) (x a : ℝ) :
    point (point p u a) u (x-a) = point p u x := by
  unfold point; module

omit [NormedSpace ℝ E] in
theorem change_of_radius (p x y : E) :
    |dist x p - dist y p| ≤ dist x y := abs_dist_sub_le x y p

theorem overlap {A B a b : ℝ} (hab : A ≤ B) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∃ x : ℝ, A-a ≤ x ∧ x ≤ A+a ∧ B-b ≤ x ∧ x ≤ B+b) ↔ B-A ≤ a+b := by
  constructor
  · rintro ⟨x,_,hx,hy,_⟩; linarith
  · intro h
    exact ⟨max A (B-b), by exact le_trans (by linarith : A-a ≤ A) (le_max_left _ _),
      max_le (by linarith) (by linarith), le_max_right _ _, max_le (by linarith) (by linarith)⟩

theorem facing_meet {A B v w t : ℝ} (h : 0 < v+w) :
    A+v*t = B-w*t ↔ t = (B-A)/(v+w) := by
  rw [eq_div_iff h.ne']; constructor <;> intro e <;> linarith

theorem two_centres {F : ℝ → ℝ} {a b : ℝ}
    (ha : ∀ x, F (2*a-x) = F x) (hb : ∀ x, F (2*b-x) = F x) :
    ∀ x, F (x + 2*(b-a)) = F x := by
  intro x
  rw [show x + 2*(b-a) = 2*b-(2*a-x) by ring, hb, ha]
end
end JacobsGeometry
