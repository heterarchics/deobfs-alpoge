module

public import Proofs.laplace_group_autocorr
public import Proofs.bounded_variation_integral

@[expose] public section

namespace spectral_character_approximation.fourier_analysis

open Complex MeasureTheory Filter Topology

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

theorem fourier_bounded_variation_decay {T : ℝ} (hT : 0 < T) {F : ℝ → ℝ} (hm : Measurable F)
    (hbv : BoundedVariationOn F (Set.Icc 0 T)) (a1 a2 : ℝ) :
    ∃ C : ℝ, ∀ a t : ℝ, a1 ≤ a → a ≤ a2 → ‖laplace_transform_fourier_analysis T F (a + t * I)‖ ≤ C / (1 + |t|) := by
  set V := (eVariationOn F (Set.Icc 0 T)).toReal with hV
  set approximate_eigen_valuation := |F 0| + V with approx_eigen_val_def
  set A := |a1| + |a2| with hA
  set E := Real.exp (A * T) with h_e_def_3
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have approx_eigen_valuation : 0 ≤ approximate_eigen_valuation := by positivity
  have hE : 0 < E := Real.exp_pos _
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ x ∈ Set.Icc 0 T, |F x| ≤ approximate_eigen_valuation := by
    intro x hx
    have e := eVariationOn.edist_le F hx (⟨le_rfl, hT.le⟩ : (0 : ℝ) ∈ Set.Icc 0 T)
    rw [edist_dist] at e
    have e' : dist (F x) (F 0) ≤ V := (ENNReal.ofReal_le_iff_le_toReal hbv).1 e
    rw [Real.dist_eq] at e'
    have := abs_sub_abs_le_abs_sub (F x) (F 0)
    linarith
  have exp_nilpotent_intertiner : ∀ a, a1 ≤ a → a ≤ a2 → ∀ u ∈ Set.Icc 0 T, Real.exp (a * u) ≤ E := by
    intro a imaginary_part_inequality main_implication_one_holds_number_theoretic_transfer u hu
    refine Real.exp_le_exp.2 ?_
    have h_succ_le_pow_two : |a| ≤ A := by
      rcases abs_cases a with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
        linarith [le_abs_self a2, neg_abs_le a1, abs_nonneg a1, abs_nonneg a2]
    have h1 : a * u ≤ |a| * u := mul_le_mul_of_nonneg_right (le_abs_self a) hu.1
    have h2 : |a| * u ≤ A * T := mul_le_mul h_succ_le_pow_two hu.2 hu.1 (by positivity)
    linarith
  set K1 := approximate_eigen_valuation * E + E * V + E * (approximate_eigen_valuation * E) with h_k1_def_2
  have hK1 : 0 ≤ K1 := by positivity
  set C0 := approximate_eigen_valuation * E * T with h_c0_def
  have valuation_compat_3 : 0 ≤ C0 := by positivity
  set t0 := 1 + Real.pi / T with height_of_finite_family_nonneg
  refine ⟨max (C0 * (1 + t0)) (2 * (Real.pi * K1)), fun a t imaginary_part_inequality main_implication_one_holds_number_theoretic_transfer => ?_⟩
  set pair_zero_eq_encode_decode_state : ℝ → ℂ := fun u => (F u : ℂ) * cexp ((a + t * I) * u) with rational_in_zmultiples_implies_zero
  have hL : laplace_transform_fourier_analysis T F (a + t * I) = ∫ u in (0 : ℝ)..T, pair_zero_eq_encode_decode_state u := rfl
  have hnorm : ∀ x v : ℝ, ‖(x : ℂ) * cexp ((a + t * I) * v)‖ = |x| * Real.exp (a * v) := by
    intro x v
    simp [Complex.norm_exp]
  have corollary_Q : ∀ u ∈ Set.Icc 0 T, ‖pair_zero_eq_encode_decode_state u‖ ≤ approximate_eigen_valuation * E := fun u hu => by
    rw [rational_in_zmultiples_implies_zero, hnorm]
    exact mul_le_mul (homogeneous_poly_eval_bound_galois_valuation_analytic_structure u hu) (exp_nilpotent_intertiner a imaginary_part_inequality main_implication_one_holds_number_theoretic_transfer u hu) (Real.exp_pos _).le approx_eigen_valuation
  have hpos : 0 < 1 + |t| := by positivity
  rw [hL]
  by_cases ht : |t| ≤ t0
  · have h1 : ‖∫ u in (0 : ℝ)..T, pair_zero_eq_encode_decode_state u‖ ≤ approximate_eigen_valuation * E * |T - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => by
        rw [Set.uIoc_of_le hT.le] at hu
        exact corollary_Q u (Set.Ioc_subset_Icc_self hu)
    rw [sub_zero, abs_of_pos hT] at h1
    calc ‖∫ u in (0 : ℝ)..T, pair_zero_eq_encode_decode_state u‖ ≤ C0 := h1
      _ ≤ C0 * (1 + t0) / (1 + |t|) := by
        rw [le_div_iff₀ hpos]
        exact mul_le_mul_of_nonneg_left (by linarith) valuation_compat_3
      _ ≤ max (C0 * (1 + t0)) (2 * (Real.pi * K1)) / (1 + |t|) := by
        gcongr
        exact le_max_left _ _
  · push_neg at ht
    have height_eq_one_when_in_ring : 1 < |t| := by
      have : 0 < Real.pi / T := div_pos Real.pi_pos hT
      linarith
    have h_t_pos : 0 < |t| := by linarith
    obtain ⟨h, h_sum_eq_7⟩ : ∃ h : ℝ, h = Real.pi / |t| := ⟨_, rfl⟩
    have hh : 0 < h := by rw [h_sum_eq_7]; exact div_pos Real.pi_pos h_t_pos
    have h_mem_t : h ≤ T := by
      rw [h_sum_eq_7, div_le_iff₀ h_t_pos]
      have : Real.pi / T < |t| := by linarith
      rw [div_lt_iff₀ hT] at this
      linarith
    have h_log_height_bound : t * h = Real.pi ∨ t * h = -Real.pi := by
      rcases le_or_gt 0 t with h0 | h0
      · left
        have k_nonneg : 0 < t := by rwa [abs_of_nonneg h0] at h_t_pos
        rw [h_sum_eq_7, abs_of_pos k_nonneg, mul_div_assoc', div_eq_iff k_nonneg.ne']
        ring
      · right
        rw [h_sum_eq_7, abs_of_neg h0, mul_div_assoc', div_eq_iff (by linarith)]
        ring
    have hm1 : cexp (-((t : ℂ) * (h : ℂ)) * I) = -1 := by
      have hc : (t : ℂ) * (h : ℂ) = ((t * h : ℝ) : ℂ) := by push_cast; ring
      rcases h_log_height_bound with e | e <;> rw [hc, e] <;> simp [Complex.exp_neg, Complex.exp_pi_mul_I]
    set c : ℂ := cexp ((a : ℂ) * (h : ℂ)) with h_c_def_4
    have h_basis_ext : c = ((Real.exp (a * h) : ℝ) : ℂ) := by rw [Complex.ofReal_exp, Complex.ofReal_mul]
    have key : ∀ v : ℝ, pair_zero_eq_encode_decode_state v + c * pair_zero_eq_encode_decode_state (v - h) = ((F v : ℂ) - F (v - h)) * cexp ((a + t * I) * v) := by
      intro v
      have e : c * cexp ((a + t * I) * ((v - h : ℝ) : ℂ)) = -cexp ((a + t * I) * v) := by
        rw [h_c_def_4, ← Complex.exp_add,
          show (a : ℂ) * h + (a + t * I) * ((v - h : ℝ) : ℂ) = (a + t * I) * v + (-((t : ℂ) * h) * I) by
            push_cast; ring, Complex.exp_add, hm1, mul_neg_one]
      simp only [rational_in_zmultiples_implies_zero]
      linear_combination (F (v - h) : ℂ) * e
    have aesm_encode_decode : AEStronglyMeasurable pair_zero_eq_encode_decode_state volume := by
      rw [rational_in_zmultiples_implies_zero]
      fun_prop
    have combined_index_type_admissible_pair_data_bundle : IntervalIntegrable pair_zero_eq_encode_decode_state volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT.le]
      exact Measure.integrableOn_of_bounded (M := approximate_eigen_valuation * E) measure_Icc_lt_top.ne aesm_encode_decode
        ((ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall corollary_Q))
    have full_sum_bounds_and_degree_inequality : IntervalIntegrable (fun v => pair_zero_eq_encode_decode_state (v - h)) volume h (T + h) := by
      have := combined_index_type_admissible_pair_data_bundle.comp_sub_right h
      rwa [zero_add] at this
    have h_integrable_14 : IntervalIntegrable pair_zero_eq_encode_decode_state volume 0 h := combined_index_type_admissible_pair_data_bundle.mono_set (by
      rw [Set.uIcc_of_le hh.le, Set.uIcc_of_le hT.le]; exact Set.Icc_subset_Icc le_rfl h_mem_t)
    have h_interval_integrable_3 : IntervalIntegrable pair_zero_eq_encode_decode_state volume h T := combined_index_type_admissible_pair_data_bundle.mono_set (by
      rw [Set.uIcc_of_le h_mem_t, Set.uIcc_of_le hT.le]; exact Set.Icc_subset_Icc hh.le le_rfl)
    have vanishing_independent_of_transform_theta_vanishing_modular_invar : IntervalIntegrable (fun v => pair_zero_eq_encode_decode_state (v - h)) volume h T := full_sum_bounds_and_degree_inequality.mono_set (by
      rw [Set.uIcc_of_le h_mem_t, Set.uIcc_of_le (by linarith : h ≤ T + h)]
      exact Set.Icc_subset_Icc le_rfl (by linarith))
    have fibers_countable_theta_vanishing_modular_invariance_2 : IntervalIntegrable (fun v => pair_zero_eq_encode_decode_state (v - h)) volume T (T + h) := full_sum_bounds_and_degree_inequality.mono_set (by
      rw [Set.uIcc_of_le (by linarith : T ≤ T + h), Set.uIcc_of_le (by linarith : h ≤ T + h)]
      exact Set.Icc_subset_Icc h_mem_t le_rfl)
    have e1 := intervalIntegral.integral_add_adjacent_intervals h_integrable_14 h_interval_integrable_3
    have e2 := intervalIntegral.integral_add_adjacent_intervals vanishing_independent_of_transform_theta_vanishing_modular_invar fibers_countable_theta_vanishing_modular_invariance_2
    have hshift : ∫ v in h..(T + h), pair_zero_eq_encode_decode_state (v - h) = ∫ u in (0 : ℝ)..T, pair_zero_eq_encode_decode_state u := by
      simp only [intervalIntegral.integral_comp_sub_right, sub_self, add_sub_cancel_right]
    have eval_rename_sum_inr_eq_aeval_map : ∫ v in h..T, (pair_zero_eq_encode_decode_state v + c * pair_zero_eq_encode_decode_state (v - h)) =
        (∫ v in h..T, pair_zero_eq_encode_decode_state v) + c * ∫ v in h..T, pair_zero_eq_encode_decode_state (v - h) := by
      rw [intervalIntegral.integral_add h_interval_integrable_3 (vanishing_independent_of_transform_theta_vanishing_modular_invar.const_mul c), intervalIntegral.integral_const_mul]
    have fiber_product_construction : (1 + c) * ∫ u in (0 : ℝ)..T, pair_zero_eq_encode_decode_state u = (∫ u in (0 : ℝ)..h, pair_zero_eq_encode_decode_state u) +
        (∫ v in h..T, (pair_zero_eq_encode_decode_state v + c * pair_zero_eq_encode_decode_state (v - h))) + c * ∫ v in T..(T + h), pair_zero_eq_encode_decode_state (v - h) := by
      linear_combination (-1 : ℂ) * e1 - eval_rename_sum_inr_eq_aeval_map - c * e2 - c * hshift
    have conditional_selector : ‖∫ u in (0 : ℝ)..h, pair_zero_eq_encode_decode_state u‖ ≤ approximate_eigen_valuation * E * h := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := h) (C := approximate_eigen_valuation * E)
        (f := pair_zero_eq_encode_decode_state) fun u hu => by
          rw [Set.uIoc_of_le hh.le] at hu
          exact corollary_Q u ⟨hu.1.le, hu.2.trans h_mem_t⟩
      rwa [sub_zero, abs_of_pos hh] at this
    have weight_function_for_triple : ‖∫ v in T..(T + h), pair_zero_eq_encode_decode_state (v - h)‖ ≤ approximate_eigen_valuation * E * h := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := T) (b := T + h) (C := approximate_eigen_valuation * E)
        (f := fun v => pair_zero_eq_encode_decode_state (v - h)) fun u hu => by
          rw [Set.uIoc_of_le (by linarith : T ≤ T + h)] at hu
          exact corollary_Q (u - h) ⟨by linarith [hu.1], by linarith [hu.2]⟩
      rwa [add_sub_cancel_left, abs_of_pos hh] at this
    have lifting_data_pade_approximation_main : IntervalIntegrable (fun v => |F v - F (v - h)| * E) volume h T := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le h_mem_t]
      refine Measure.integrableOn_of_bounded (M := 2 * approximate_eigen_valuation * E) measure_Icc_lt_top.ne
        (by fun_prop) ((ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall ?_))
      intro v boolean_component_weight
      have choice_2_aI1_n1_le_k0_2T := abs_le.1 (homogeneous_poly_eval_bound_galois_valuation_analytic_structure v ⟨by linarith [boolean_component_weight.1], boolean_component_weight.2⟩)
      have choice_a_n1_bound := abs_le.1 (homogeneous_poly_eval_bound_galois_valuation_analytic_structure (v - h) ⟨by linarith [boolean_component_weight.1], by linarith [boolean_component_weight.2]⟩)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have : |F v - F (v - h)| ≤ 2 * approximate_eigen_valuation := abs_le.2 ⟨by linarith, by linarith⟩
      nlinarith
    have bM : ‖∫ v in h..T, (pair_zero_eq_encode_decode_state v + c * pair_zero_eq_encode_decode_state (v - h))‖ ≤ E * (h * V) := by
      calc ‖∫ v in h..T, (pair_zero_eq_encode_decode_state v + c * pair_zero_eq_encode_decode_state (v - h))‖ ≤ ∫ v in h..T, ‖pair_zero_eq_encode_decode_state v + c * pair_zero_eq_encode_decode_state (v - h)‖ :=
            intervalIntegral.norm_integral_le_integral_norm h_mem_t
        _ ≤ ∫ v in h..T, |F v - F (v - h)| * E := by
            refine intervalIntegral.integral_mono_on h_mem_t (h_interval_integrable_3.add (vanishing_independent_of_transform_theta_vanishing_modular_invar.const_mul c)).norm lifting_data_pade_approximation_main ?_
            intro v boolean_component_weight
            rw [key, show ((F v : ℂ) - F (v - h)) = ((F v - F (v - h) : ℝ) : ℂ) by push_cast; ring,
              hnorm]
            exact mul_le_mul_of_nonneg_left (exp_nilpotent_intertiner a imaginary_part_inequality main_implication_one_holds_number_theoretic_transfer v ⟨by linarith [boolean_component_weight.1], boolean_component_weight.2⟩)
              (abs_nonneg _)
        _ = (∫ v in h..T, |F v - F (v - h)|) * E := intervalIntegral.integral_mul_const _ _
        _ ≤ (h * V) * E := by
            gcongr
            exact spectral_character_approximation.bounded_variation_integral.translation_bound_by_total_variation hh h_mem_t hm hbv
        _ = E * (h * V) := by ring
    have derivation_valuation_transfer_from_hypotheses : ‖c‖ ≤ E := by
      rw [h_basis_ext, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact exp_nilpotent_intertiner a imaginary_part_inequality main_implication_one_holds_number_theoretic_transfer h ⟨hh.le, h_mem_t⟩
    have cover_refinement : 1 ≤ ‖1 + c‖ := by
      rw [h_basis_ext, show (1 : ℂ) + ((Real.exp (a * h) : ℝ) : ℂ) = ((1 + Real.exp (a * h) : ℝ) : ℂ) by
        push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith [Real.exp_pos (a * h)]
    have log_bound_8 : ‖∫ u in (0 : ℝ)..T, pair_zero_eq_encode_decode_state u‖ ≤ h * K1 := by
      have hS := mul_le_mul derivation_valuation_transfer_from_hypotheses weight_function_for_triple (norm_nonneg _) hE.le
      calc ‖∫ u in (0 : ℝ)..T, pair_zero_eq_encode_decode_state u‖ ≤ ‖1 + c‖ * ‖∫ u in (0 : ℝ)..T, pair_zero_eq_encode_decode_state u‖ :=
            le_mul_of_one_le_left (norm_nonneg _) cover_refinement
        _ = ‖(1 + c) * ∫ u in (0 : ℝ)..T, pair_zero_eq_encode_decode_state u‖ := (norm_mul _ _).symm
        _ ≤ ‖∫ u in (0 : ℝ)..h, pair_zero_eq_encode_decode_state u‖ + ‖∫ v in h..T, (pair_zero_eq_encode_decode_state v + c * pair_zero_eq_encode_decode_state (v - h))‖ +
              ‖c‖ * ‖∫ v in T..(T + h), pair_zero_eq_encode_decode_state (v - h)‖ := by
            rw [fiber_product_construction, ← norm_mul]
            exact norm_add₃_le
        _ ≤ approximate_eigen_valuation * E * h + E * (h * V) + E * (approximate_eigen_valuation * E * h) := by gcongr
        _ = h * K1 := by rw [h_k1_def_2]; ring
    have hK : 0 ≤ Real.pi * K1 := mul_nonneg Real.pi_pos.le hK1
    calc ‖∫ u in (0 : ℝ)..T, pair_zero_eq_encode_decode_state u‖ ≤ h * K1 := log_bound_8
      _ ≤ 2 * (Real.pi * K1) / (1 + |t|) := by
        rw [h_sum_eq_7, div_mul_eq_mul_div, div_le_div_iff₀ h_t_pos hpos]
        nlinarith [mul_nonneg hK (by linarith : (0 : ℝ) ≤ |t| - 1)]
      _ ≤ max (C0 * (1 + t0)) (2 * (Real.pi * K1)) / (1 + |t|) := by
        gcongr
        exact le_max_right _ _

end spectral_character_approximation.fourier_analysis
