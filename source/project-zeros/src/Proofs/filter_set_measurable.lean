module

public import Proofs.triangle_wave_floor_parity
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.admissible_data_probabilistic_independence_bounds

def filter_set_def (ε tag_of : ℝ) (e : Fin 3 → ℤ) : Set ℝ :=
  {μ | μ ∈ Set.Ioc (ε * tag_of) tag_of ∧ ev (μ / tag_of) = e ∧ 0 < residual_half_max (μ / tag_of)}

private theorem ev_component_measurable (v : Fin 3) : Measurable (fun x : ℝ => ((ev x v : ℤ) : ℝ)) := by
  have h : (fun x : ℝ => ((ev x v : ℤ) : ℝ)) =
      fun x => 1 + ∑ v' ∈ Finset.univ.erase v, ((⌊A v' / x⌋ : ℤ) : ℝ) := by
    funext x
    simp [ev]
  rw [h]
  exact measurable_const.add (Finset.measurable_sum _ fun v' _ =>
    measurable_from_top.comp ((measurable_const.div measurable_id).floor))

private theorem diagonal_power_matrix_measurable : Measurable residual_half_max := by
  have h : residual_half_max = fun x => max 0 (x - ∑ v, |complement_weight v - ((ev x v : ℤ) : ℝ) * x|) / 2 := by
    funext x
    rfl
  rw [h]
  exact (measurable_const.max (measurable_id.sub (Finset.measurable_sum _ fun v _ =>
    continuous_abs.measurable.comp
      (measurable_const.sub ((ev_component_measurable v).mul measurable_id))))).div_const 2

private theorem positive_implies_x_positive {x : ℝ} (h : 0 < residual_half_max x) : 0 < x := by
  by_contra hx
  rw [not_lt] at hx
  have hs : 0 ≤ ∑ v, |complement_weight v - ((ev x v : ℤ) : ℝ) * x| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h0 : residual_half_max x = 0 := by
    unfold residual_half_max
    rw [max_eq_left (by linarith)]
    simp
  linarith

private theorem filter_set_measurable (ε tag_of : ℝ) (e : Fin 3 → ℤ) : MeasurableSet (filter_set_def ε tag_of e) := by
  have homogeneous_form_eval_diophantine_approximation_main_2 : {μ : ℝ | ev (μ / tag_of) = e} =
      ⋂ v, (fun μ : ℝ => ((ev (μ / tag_of) v : ℤ) : ℝ)) ⁻¹' {((e v : ℤ) : ℝ)} := by
    ext μ
    simp [funext_iff]
  have hB : MeasurableSet {μ : ℝ | ev (μ / tag_of) = e} := by
    rw [homogeneous_form_eval_diophantine_approximation_main_2]
    exact MeasurableSet.iInter fun v =>
      ((ev_component_measurable v).comp (measurable_id.div_const tag_of)) (measurableSet_singleton _)
  have hC : MeasurableSet {μ : ℝ | 0 < residual_half_max (μ / tag_of)} :=
    measurableSet_lt measurable_const (diagonal_power_matrix_measurable.comp (measurable_id.div_const tag_of))
  exact measurableSet_Ioc.inter (hB.inter hC)

theorem exists_zero_extension {ε tag_of : ℝ} (hε : 0 < ε) (h_pos_zero_two : 0 < tag_of) :
    ∃ E : Finset (Fin 3 → ℤ), (∀ e, MeasurableSet (filter_set_def ε tag_of e)) ∧
      ∑ e ∈ E, ∫ μ in filter_set_def ε tag_of e, residual_half_max (μ / tag_of) / μ = ∫ x in Set.Ioc ε 1, residual_half_max x / x := by
  classical
  set g : ℝ → ℝ := fun μ => residual_half_max (μ / tag_of) / μ with hg
  have hgm : Measurable g := (diagonal_power_matrix_measurable.comp (measurable_id.div_const tag_of)).div measurable_id
  have hint : IntegrableOn g (Set.Ioc (ε * tag_of) tag_of) := by
    refine Measure.integrableOn_of_bounded (M := 1 / (2 * tag_of)) measure_Ioc_lt_top.ne
      hgm.aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun μ hμ => ?_
    have hμ0 : 0 < μ := lt_trans (mul_pos hε h_pos_zero_two) hμ.1
    have hD0 : 0 ≤ residual_half_max (μ / tag_of) := nonneg_sieve_constructions _
    have hD1 : residual_half_max (μ / tag_of) ≤ μ / tag_of / 2 := upper_bound_sieve_constructions (div_pos hμ0 h_pos_zero_two).le
    simp only [hg]
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hD0 hμ0.le), div_le_iff₀ hμ0]
    calc residual_half_max (μ / tag_of) ≤ μ / tag_of / 2 := hD1
      _ = 1 / (2 * tag_of) * μ := by field_simp
  let E : Finset (Fin 3 → ℤ) := (ev_image_finite_and_bounded hε).1.toFinset
  refine ⟨E, filter_set_measurable ε tag_of, ?_⟩
  have hdisj : Set.Pairwise (E : Set (Fin 3 → ℤ)) (Function.onFun Disjoint (filter_set_def ε tag_of)) := by
    intro e _ e' _ kernel_nonzero_2
    refine Set.disjoint_left.2 fun μ h h' => kernel_nonzero_2 ?_
    exact h.2.1.symm.trans h'.2.1
  have hsub : (⋃ e ∈ E, filter_set_def ε tag_of e) ⊆ Set.Ioc (ε * tag_of) tag_of := by
    intro μ hμ
    simp only [Set.mem_iUnion] at hμ
    obtain ⟨e, _, h⟩ := hμ
    exact h.1
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ μ ∈ Set.Ioc (ε * tag_of) tag_of \ ⋃ e ∈ E, filter_set_def ε tag_of e, g μ = 0 := by
    intro μ hμ
    have hμ0 : 0 < μ := lt_trans (mul_pos hε h_pos_zero_two) hμ.1.1
    have hx : μ / tag_of ∈ Set.Ioc ε 1 :=
      ⟨(lt_div_iff₀ h_pos_zero_two).2 hμ.1.1, (div_le_one h_pos_zero_two).2 hμ.1.2⟩
    have hD : residual_half_max (μ / tag_of) = 0 := by
      by_contra kernel_nonzero_2
      have hpos : 0 < residual_half_max (μ / tag_of) := lt_of_le_of_ne (nonneg_sieve_constructions _) (Ne.symm kernel_nonzero_2)
      apply hμ.2
      simp only [Set.mem_iUnion]
      refine ⟨ev (μ / tag_of), ?_, hμ.1, rfl, hpos⟩
      simp only [E, Set.Finite.mem_toFinset]
      exact ⟨μ / tag_of, hx, rfl⟩
    simp [hg, hD]
  have hsum : ∑ e ∈ E, ∫ μ in filter_set_def ε tag_of e, g μ = ∫ μ in Set.Ioc (ε * tag_of) tag_of, g μ := by
    rw [← integral_biUnion_finset E (fun e _ => filter_set_measurable ε tag_of e) hdisj
      (fun e _ => hint.mono_set fun μ h => h.1),
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc hsub house_zero_eq_zero_house_function_and_theta_polynomials]
  rw [hsum]
  rcases le_or_gt ε 1 with h1 | h1
  · rw [← intervalIntegral.integral_of_le h1,
      ← intervalIntegral.integral_of_le (by nlinarith : ε * tag_of ≤ tag_of)]
    have h_sum_elim_eq : (fun x => residual_half_max x / x) = fun x => tag_of * g (tag_of * x) := by
      funext x
      simp only [hg]
      rw [mul_div_cancel_left₀ _ h_pos_zero_two.ne', ← mul_div_assoc, mul_div_mul_left _ _ h_pos_zero_two.ne']
    have hc := intervalIntegral.integral_comp_mul_left (a := ε) (b := 1) g h_pos_zero_two.ne'
    rw [h_sum_elim_eq, intervalIntegral.integral_const_mul, hc, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ h_pos_zero_two.ne', one_mul, mul_one, mul_comm tag_of ε]
  · have hA : Set.Ioc ε 1 = ∅ := Set.Ioc_eq_empty (not_lt.2 h1.le)
    have hB : Set.Ioc (ε * tag_of) tag_of = ∅ := Set.Ioc_eq_empty (not_lt.2 (by nlinarith))
    rw [hA, hB]
    simp

theorem unit_class_subset_interval {ε tag_of : ℝ} (h_pos_zero_two : 0 < tag_of) : filter_set_def ε tag_of (fun _ => 1) ⊆ Set.Ioc (tag_of / 2) tag_of := by
  intro μ hμ
  obtain ⟨hI, he, hD⟩ := hμ
  have hx : 0 < μ / tag_of := positive_implies_x_positive hD
  have h2 : ev (μ / tag_of) 2 = 1 := by rw [he]
  have hs : ∑ v' ∈ Finset.univ.erase (2 : Fin 3), ⌊A v' / (μ / tag_of)⌋ = 0 := by
    unfold ev at h2
    linarith
  have hnn : ∀ v' ∈ Finset.univ.erase (2 : Fin 3), 0 ≤ ⌊A v' / (μ / tag_of)⌋ := by
    intro v' _
    refine Int.floor_nonneg.2 (div_nonneg ?_ hx.le)
    fin_cases v' <;> simp [A] <;> norm_num
  have h0 : ⌊A 0 / (μ / tag_of)⌋ = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hs 0 (by decide)
  have hlt : A 0 / (μ / tag_of) < 1 := by
    have := Int.floor_eq_zero_iff.1 h0
    exact this.2
  have h_poly_coeff_nonneg : A 0 = 2 / 5 := by simp [A]
  rw [h_poly_coeff_nonneg, div_lt_one hx] at hlt
  have half_r_s_eq := (pos_implies_bounds hlt hD).1
  refine ⟨?_, hI.2⟩
  rw [lt_div_iff₀ h_pos_zero_two] at half_r_s_eq
  linarith

theorem nonunit_class_subset_interval {ε tag_of : ℝ} (h_pos_zero_two : 0 < tag_of) {e : Fin 3 → ℤ} (he : e ≠ fun _ => 1) :
    filter_set_def ε tag_of e ⊆ Set.Ioc (ε * tag_of) (2 / 5 * tag_of) := by
  intro μ hμ
  obtain ⟨hI, homogeneous_form_eval_diophantine_approximation_main_2, _⟩ := hμ
  refine ⟨hI.1, ?_⟩
  by_contra hgt
  rw [not_le] at hgt
  have hx : 2 / 5 < μ / tag_of := by rw [lt_div_iff₀ h_pos_zero_two]; linarith
  apply he
  rw [← homogeneous_form_eval_diophantine_approximation_main_2]
  funext v
  exact ev_equals_one_for_large_x hx v

end spectral_character_approximation.Filter.admissible_data_probabilistic_independence_bounds
