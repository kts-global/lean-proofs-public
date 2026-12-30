import JacobsGeometry.Rays
import JacobsGeometry.Clocks

namespace JacobsGeometry
open Set MeasureTheory Filter

theorem integrated_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p u : E) (hu : ‖u‖ = 1) {v : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hi : IntervalIntegrable v volume 0 t) (hv : ∀ x ∈ Icc 0 t, 0 ≤ v x) :
    let a := point p u (travel v t)
    let b := point p u (-travel v t)
    dist a p = travel v t ∧ dist b p = travel v t ∧
    (a-p)+(b-p) = 0 ∧ (1/2 : ℝ) • (a+b) = p ∧
    dist a b = 2 * travel v t ∧ dist a p + dist b p = 2 * travel v t ∧
    ContinuousOn (travel v) (Icc 0 t) := by
  have h : 0 ≤ travel v t := intervalIntegral.integral_nonneg ht hv
  obtain ⟨ha,hb⟩ := opposite_radii p u hu h
  obtain ⟨hc,hd,he,hf⟩ := equal_motion p u hu h
  refine ⟨ha,hb,hc,hd,he,hf,?_⟩
  have h' := intervalIntegrable_iff.mp hi
  rw [uIoc_of_le ht] at h'
  have hi' : IntegrableOn v (uIcc 0 t) volume := by
    rw [uIcc_of_le ht,integrableOn_Icc_iff_integrableOn_Ioc]
    exact h'
  have he' := intervalIntegral.continuousOn_primitive_interval hi'
  rw [uIcc_of_le ht] at he'
  exact he'

theorem integral_reach {v : ℝ → ℝ}
    (hv : ∀ t, 0 ≤ t → IntervalIntegrable v volume 0 t)
    (hp : ∀ x, 0 ≤ x → 0 ≤ v x) :
    (∀ y : ℝ, ∃ t ≥ 0, travel v t = y ∨ -travel v t = y) ↔
      Tendsto (travel v) atTop atTop := by
  have hm := clock_mono hv hp
  have hz : travel v 0 = 0 := by simp [travel]
  constructor
  · intro hy
    refine tendsto_atTop.2 fun b => ?_
    obtain ⟨t,ht,e⟩ := hy b
    have h0 : 0 ≤ travel v t := intervalIntegral.integral_nonneg ht (fun x hx => hp x hx.1)
    filter_upwards [eventually_ge_atTop t] with x hx
    have h := hm ht (ht.trans hx) hx
    rcases e with he|he <;> linarith
  · intro hd y
    obtain ⟨T,ht,h⟩ := ((eventually_ge_atTop (0:ℝ)).and (tendsto_atTop.1 hd |y|)).exists
    have hc := (integrated_pair (0:ℝ) 1 (by simp) ht (hv T ht)
      (fun x hx => hp x hx.1)).2.2.2.2.2.2
    obtain ⟨t,ht',e⟩ := intermediate_value_Icc ht hc
      (show |y| ∈ Icc (travel v 0) (travel v T) from ⟨by rw [hz]; exact abs_nonneg _,h⟩)
    refine ⟨t,ht'.1,?_⟩
    rcases le_total 0 y with h0|h0
    · exact Or.inl (e.trans (abs_of_nonneg h0))
    · exact Or.inr (by rw [e,abs_of_nonpos h0,neg_neg])

theorem polygon_length {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p u : E) (hu : ‖u‖ = 1) (s : ℕ → ℝ) (hs : Monotone s) (n : ℕ) :
    (∑ k ∈ Finset.range n, dist (point p u (s (k+1))) (point p u (s k))) =
    s n - s 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,line_metric p u hu,abs_of_nonneg
      (sub_nonneg.mpr (hs (Nat.le_succ n)))]
    ring
end JacobsGeometry
