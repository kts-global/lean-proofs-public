import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace JacobsGeometry
open Filter Set MeasureTheory
open scoped Topology
noncomputable section

def travel (v : ℝ → ℝ) (t : ℝ) : ℝ := ∫ x in (0 : ℝ)..t, v x

theorem clock_mono {v : ℝ → ℝ} (hv : ∀ t, 0 ≤ t → IntervalIntegrable v volume 0 t)
    (hp : ∀ x, 0 ≤ x → 0 ≤ v x) : MonotoneOn (travel v) (Ici 0) := by
  intro s hs t ht hst
  have hi := (hv s hs).symm.trans (hv t ht)
  have he := intervalIntegral.integral_add_adjacent_intervals (hv s hs) hi
  have h := intervalIntegral.integral_nonneg (μ := volume) (f := v) hst
    (fun x hx => hp x (le_trans hs hx.1))
  unfold travel; linarith

theorem coverage {H : ℝ → ℝ} (hc : ContinuousOn H (Ici 0)) (hz : H 0 = 0)
    (hm : MonotoneOn H (Ici 0)) {T y : ℝ} (ht : 0 ≤ T) :
    (∃ t ∈ Icc 0 T, H t = y ∨ -H t = y) ↔ |y| ≤ H T := by
  constructor
  · rintro ⟨t,ht',he⟩
    have h := hm ht'.1 ht ht'.2
    have h0 := hm (mem_Ici.mpr (le_refl 0)) ht'.1 ht'.1
    rw [hz] at h0
    rcases he with e|e <;> rw [← e] <;> simp [abs_of_nonneg h0,h]
  · intro h
    obtain ⟨t,ht',e⟩ := intermediate_value_Icc ht (hc.mono Icc_subset_Ici_self)
      (show |y| ∈ Icc (H 0) (H T) from ⟨hz.symm ▸ abs_nonneg _, h⟩)
    refine ⟨t,ht',?_⟩
    rcases le_total 0 y with h0|h0
    · exact Or.inl (e.trans (abs_of_nonneg h0))
    · exact Or.inr (by rw [e,abs_of_nonpos h0,neg_neg])

theorem unlimited_iff {H : ℝ → ℝ} (hc : ContinuousOn H (Ici 0)) (hz : H 0 = 0)
    (hm : MonotoneOn H (Ici 0)) :
    (∀ y : ℝ, ∃ t ≥ 0, H t = y ∨ -H t = y) ↔ Tendsto H atTop atTop := by
  constructor
  · intro he
    refine tendsto_atTop.2 fun b => ?_
    obtain ⟨t,ht,h⟩ := he b
    have hb := (coverage hc hz hm ht (y := b)).mp ⟨t,⟨ht,le_rfl⟩,h⟩
    filter_upwards [eventually_ge_atTop t] with x hx
    exact (le_abs_self b).trans (hb.trans (hm ht (ht.trans hx) hx))
  · intro hd y
    obtain ⟨T,ht,h⟩ := ((eventually_ge_atTop (0:ℝ)).and (tendsto_atTop.1 hd |y|)).exists
    obtain ⟨t,hs,e⟩ := (coverage hc hz hm ht).mpr h
    exact ⟨t,hs.1,e⟩

theorem constant_travel (v t : ℝ) : travel (fun _ => v) t = v*t := by
  simp [travel,intervalIntegral.integral_const,mul_comm]

theorem speed_cap {v : ℝ → ℝ} {t M : ℝ} (ht : 0 ≤ t)
    (hi : IntervalIntegrable v volume 0 t) (hb : ∀ x ∈ Icc 0 t, v x ≤ M) :
    travel v t ≤ M*t := by
  rw [← constant_travel]
  exact intervalIntegral.integral_mono_on ht hi intervalIntegrable_const hb

theorem harmonic_travel {t : ℝ} (ht : 0 ≤ t) :
    travel (fun x => 1/(1+x)) t = Real.log (1+t) := by
  have hn : ∀ x ∈ uIcc 0 t, (1:ℝ)+x ≠ 0 := by
    rw [uIcc_of_le ht]; intro x hx; linarith [hx.1]
  have hi : IntervalIntegrable (fun x => 1/(1+x)) volume 0 t :=
    (continuousOn_const.div (continuousOn_const.add continuousOn_id) hn).intervalIntegrable
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => Real.log (1+x)) (fun x hx => ((hasDerivAt_id' x).const_add 1).log (hn x hx)) hi
  simpa [travel] using h

theorem squared_travel {t : ℝ} (ht : 0 ≤ t) :
    travel (fun x => 1/(1+x)^2) t = t/(1+t) := by
  have hn : ∀ x ∈ uIcc 0 t, (1:ℝ)+x ≠ 0 := by
    rw [uIcc_of_le ht]; intro x hx; linarith [hx.1]
  have hi : IntervalIntegrable (fun x => 1/(1+x)^2) volume 0 t :=
    (continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2)
      (fun x hx => pow_ne_zero 2 (hn x hx))).intervalIntegrable
  have hd : ∀ x ∈ uIcc 0 t, HasDerivAt (fun y => y/(1+y)) (1/(1+x)^2) x := by
    intro x hx
    convert (hasDerivAt_id' x).div ((hasDerivAt_id' x).const_add 1) (hn x hx) using 1
    simp
  simpa [travel] using intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi

theorem squared_misses {t : ℝ} (ht : 0 ≤ t) :
    travel (fun x => 1/(1+x)^2) t < 1 := by
  rw [squared_travel ht, div_lt_iff₀ (by linarith : 0 < 1+t)]; linarith

theorem harmonic_limit : Tendsto (travel (fun x => 1/(1+x))) atTop atTop := by
  have h : Tendsto (fun t : ℝ => 1+t) atTop atTop :=
    tendsto_atTop_mono (f := fun t => t) (fun t => by linarith) tendsto_id
  exact (Real.tendsto_log_atTop.comp h).congr'
    ((eventually_ge_atTop 0).mono fun t ht => (harmonic_travel ht).symm)

theorem squared_limit : Tendsto (travel (fun x => 1/(1+x)^2)) atTop (𝓝 1) := by
  have h : Tendsto (fun t : ℝ => 1+t) atTop atTop :=
    tendsto_atTop_mono (f := fun t => t) (fun t => by linarith) tendsto_id
  have hl := (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_inv_atTop_zero.comp h)
  rw [sub_zero] at hl
  apply hl.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  change 1 - (1+t)⁻¹ = _
  rw [squared_travel ht]; field_simp; ring

theorem finite_horizon {T t : ℝ} (ht : 0 ≤ t) (hT : t < T) :
    travel (fun x => 1/(T-x)) t = Real.log T - Real.log (T-t) := by
  have hn : ∀ x ∈ uIcc 0 t, T-x ≠ 0 := by
    rw [uIcc_of_le ht]; intro x hx; linarith [hx.2]
  have hi : IntervalIntegrable (fun x => 1/(T-x)) volume 0 t :=
    (continuousOn_const.div (continuousOn_const.sub continuousOn_id) hn).intervalIntegrable
  have hd : ∀ x ∈ uIcc 0 t, HasDerivAt (fun y => -Real.log (T-y)) (1/(T-x)) x := by
    intro x hx
    simpa only [neg_div,neg_neg,Pi.neg_def] using
      (((hasDerivAt_id' x).const_sub T).log (hn x hx)).neg
  unfold travel
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi,sub_zero]; ring

theorem every_distance_before {T r : ℝ} (hT : 0 < T) (hr : 0 ≤ r) :
    ∃ t ∈ Ico 0 T, travel (fun x => 1/(T-x)) t = r := by
  have h : T * Real.exp (-r) ≤ T := by
    simpa using mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr)) hT.le
  refine ⟨T-T*Real.exp (-r),⟨sub_nonneg.mpr h,sub_lt_self T (by positivity)⟩,?_⟩
  rw [finite_horizon (sub_nonneg.mpr h) (sub_lt_self T (by positivity)),
    sub_sub_cancel,Real.log_mul hT.ne' (Real.exp_pos _).ne',Real.log_exp]; ring
end
end JacobsGeometry
