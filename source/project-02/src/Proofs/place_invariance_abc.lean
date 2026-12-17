import Proofs.dixon_abc_height_bounds

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.composite_algebraic_properties_structure

open NumberField Height Module Polynomial
open adelic_structure
open bounded_height_framework.height_bound_conjectures_2.adelic_structure

theorem place_invariance_affine_transform {E : Type} [Field E] [NumberField E] {d : ℕ}
    (α : Fin d → E) (b a : E) (ha : a ≠ 0) (v : FinitePlace E) :
    dual_number_polynomial_separation_holds (fun i => (α i - b) / a) v = dual_number_polynomial_separation_holds α v := by
  have hva : 0 < v a := FinitePlace.pos_iff.mpr ha
  have hc : 0 ≤ (v a)⁻¹ := inv_nonneg.mpr hva.le
  have hc0 : (v a)⁻¹ ≠ 0 := inv_ne_zero hva.ne'
  have key : ∀ i j, v ((α i - b) / a - (α j - b) / a) = v (α i - α j) * (v a)⁻¹ := by
    intro i j
    rw [show (α i - b) / a - (α j - b) / a = (α i - α j) / a by ring, map_div₀, div_eq_mul_inv]
  unfold dual_number_polynomial_separation_holds
  simp only [key]
  simp only [← Real.iSup_mul_of_nonneg hc, ← Real.iInf_mul_of_nonneg hc]
  exact mul_div_mul_right _ _ hc0

theorem main_hypotheses_chain_theorem : main_hypotheses_chain_dixon_abc_height_bounds := by
  intro h_divisor_2 h_weighted_homog_sum all_evals_vanish_4 hCB h_extra_48 h_extension_8 analytic_bound F E _ _ _ _ _ d m f α hd h_half_dim hinj hf
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos h_half_dim (by omega)
  have algebra_map_injective : Function.Injective (algebraMap F E) := (algebraMap F E).injective
  have hfm : f.Monic := Polynomial.monic_of_injective algebra_map_injective (by
    rw [hf]; exact monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (α i))
  have rational_in_zmultiples_implies_zero : f ≠ 0 := hfm.ne_zero
  have hroots : splits_as_linear_factors f α := by
    unfold splits_as_linear_factors; rw [hfm.leadingCoeff, map_one, C_1, one_mul]; exact hf
  have hP : ∀ β : Fin d → E, Function.Injective β →
      (∏ i, ∏ j ∈ Finset.Ioi i, (β i - β j) ^ 2) ≠ 0 :=
    fun β hβ => Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj =>
      pow_ne_zero _ (sub_ne_zero.mpr (hβ.ne (Finset.mem_Ioi.mp hj).ne))
  obtain ⟨total_coeff_degree, hdisc⟩ := h_divisor_2 F E f d α rational_in_zmultiples_implies_zero hroots
  have discr_nonzero : f.discr ≠ 0 := by
    intro h
    rw [h, map_zero, hfm.leadingCoeff, map_one, one_pow, one_mul] at hdisc
    exact hP α hinj hdisc.symm
  obtain ⟨h_b_finite, cone_satisfaction⟩ := h_extra_48 F m f hfm (total_coeff_degree ▸ h_half_dim) discr_nonzero
  obtain ⟨support_finite_2, -⟩ := all_evals_vanish_4 F E d f α rational_in_zmultiples_implies_zero hroots hinj
  have bs_bound := hCB E d α hd hinj
  have pred_trace := (h_weighted_homog_sum.2.2.1 F E).2.2
  have v_le_bound_expr : ∀ w ∈ {w | ¬ valuation_derivative_bound_linear_recurrence_and_polynomial_bounds f w} \ {w | ¬ good_reduction_condition_height_bound_conjectures_3 m f w}, ∃ t : F, t ≠ 0 ∧ w t < 1 ∧
      ∀ v ∈ gen_set_at_j E {w}, -Real.log (v (algebraMap F E t)) ≤ Real.log (dual_number_polynomial_separation_holds α v) / m := by
    rintro w ⟨h_w_ne_zero, hwB⟩
    simp only [Set.mem_ofPred_eq, not_not] at h_w_ne_zero hwB
    obtain ⟨a, b, t, g, ha, ht, hg, h_deg, h_ineq_4⟩ := cone_satisfaction w hwB
    set ι := algebraMap F E with hι
    have ha' : ι a ≠ 0 := (map_ne_zero ι).mpr ha
    have ht' : ι t ≠ 0 := (map_ne_zero ι).mpr ht
    set β : Fin d → E := fun i => (α i - ι b) / ι a with hβ
    have h_ring_hom_inv : g.map ι = C (ι t ^ m) * ∏ i, (X - C (β i)) := by
      rw [hg, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_comp, hf, Polynomial.prod_comp,
        total_coeff_degree]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
        sub_comp, X_comp, C_comp]
      have hfac : ∀ i, C (ι a) * X + C (ι b) - C (α i) = C (ι a) * (X - C (β i)) := by
        intro i
        have e : ι a * β i = α i - ι b := by simp only [hβ]; field_simp
        rw [mul_sub, ← C_mul, e, C_sub]; ring
      simp only [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ← C_pow, ← mul_assoc, ← C_mul]
      congr 2
      rw [map_div₀, map_pow, map_pow]; field_simp
    have map_leading_coeff : (g.map ι).leadingCoeff = ι t ^ m := by
      rw [h_ring_hom_inv, leadingCoeff_mul, leadingCoeff_C,
        (monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (β i)).leadingCoeff, mul_one]
    have hlc : g.leadingCoeff = t ^ m :=
      algebra_map_injective (by rw [← leadingCoeff_map_of_injective algebra_map_injective, map_leading_coeff, map_pow])
    have hg0 : g ≠ 0 := by
      intro h; rw [h, leadingCoeff_zero] at hlc; exact pow_ne_zero m ht hlc.symm
    have h_weight_bound_13 : w t ≤ 1 := by
      have h1 := h_deg g.natDegree
      rw [coeff_natDegree, hlc, map_pow] at h1
      exact (pow_le_one_iff_of_nonneg (FinitePlace.pos_iff.mpr ht).le hm0.ne').mp h1
    have splits_linear : splits_as_linear_factors g β := by
      unfold splits_as_linear_factors; rw [hlc, map_pow]; exact h_ring_hom_inv
    obtain ⟨-, main_theorem_assembly_3⟩ := h_divisor_2 F E g d β hg0 splits_linear
    rw [hlc, map_pow] at main_theorem_assembly_3
    have hwt : w t < 1 := by
      refine lt_of_le_of_ne h_weight_bound_13 fun h1 =>
        h_w_ne_zero ⟨a, b, (a ^ f.natDegree)⁻¹, C ((t ^ m)⁻¹) * g, ha, ?_, ?_, ?_, ?_⟩
      · rw [hg, ← mul_assoc, ← C_mul]; congr 2; field_simp
      · rw [Monic, leadingCoeff_mul, leadingCoeff_C, hlc, inv_mul_cancel₀ (pow_ne_zero m ht)]
      · intro i; rw [coeff_C_mul, map_mul, map_inv₀, map_pow, h1, one_pow, inv_one, one_mul]
        exact h_deg i
      · have hg1 : (C ((t ^ m)⁻¹) * g).leadingCoeff = 1 := by
          rw [leadingCoeff_mul, leadingCoeff_C, hlc, inv_mul_cancel₀ (pow_ne_zero m ht)]
        have hr1 : splits_as_linear_factors (C ((t ^ m)⁻¹) * g) β := by
          unfold splits_as_linear_factors
          rw [hg1, map_one, C_1, one_mul, Polynomial.map_mul, Polynomial.map_C, h_ring_hom_inv, ← mul_assoc,
            ← C_mul, map_inv₀, map_pow, inv_mul_cancel₀ (pow_ne_zero m ht'), C_1, one_mul]
        have kernel_nonzero : C ((t ^ m)⁻¹) * g ≠ 0 := by
          intro h; rw [h, leadingCoeff_zero] at hg1; exact zero_ne_one hg1
        obtain ⟨-, moller_column_decomposition⟩ := h_divisor_2 F E _ d β kernel_nonzero hr1
        rw [hg1, map_one, one_pow, one_mul] at moller_column_decomposition
        have hrel : g.discr = (t ^ m) ^ (2 * d - 2) * (C ((t ^ m)⁻¹) * g).discr :=
          algebra_map_injective (by rw [map_mul, moller_column_decomposition, main_theorem_assembly_3, map_pow, map_pow])
        rw [hrel, map_mul, map_pow, map_pow, h1, one_pow, one_pow, one_mul] at h_ineq_4
        exact h_ineq_4
    refine ⟨t, ht, hwt, fun v frame_derivative_formula => ?_⟩
    have h_s_c_ne_zero : ∀ i, v ((g.map ι).coeff i) ≤ 1 := fun i => by
      rw [coeff_map]; exact ((pred_trace w v frame_derivative_formula _).1).mpr (h_deg i)
    have h_aeval_map_zero : splits_as_linear_factors (g.map ι) β := by
      unfold splits_as_linear_factors
      rw [Algebra.algebraMap_self, Polynomial.map_id, map_leading_coeff, RingHom.id_apply]; exact h_ring_hom_inv
    obtain ⟨-, d_le_e⟩ := h_divisor_2 E E (g.map ι) d β (Polynomial.map_ne_zero hg0) h_aeval_map_zero
    simp only [Algebra.algebraMap_self, RingHom.id_apply, map_leading_coeff] at d_le_e
    have h_forall_k_j : v (g.map ι).discr = 1 := by
      rw [d_le_e, ← main_theorem_assembly_3]; exact ((pred_trace w v frame_derivative_formula _).2).mpr h_ineq_4
    have hiso := h_extension_8 E d (g.map ι) β v hd (Polynomial.map_ne_zero hg0) h_aeval_map_zero h_s_c_ne_zero h_forall_k_j
    rw [map_leading_coeff] at hiso
    have hαβ : dual_number_polynomial_separation_holds α v = dual_number_polynomial_separation_holds β v :=
      (place_invariance_affine_transform α (ι b) (ι a) ha' v).symm
    have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0.ne'
    rw [hαβ, hiso, map_pow, Real.log_inv, Real.log_pow]
    exact le_of_eq (by field_simp)
  have obtained_val := analytic_bound F E ({w | ¬ valuation_derivative_bound_linear_recurrence_and_polynomial_bounds f w} \ {w | ¬ good_reduction_condition_height_bound_conjectures_3 m f w})
    (fun v => Real.log (dual_number_polynomial_separation_holds α v) / m) (support_finite_2.subset Set.sdiff_subset)
    (fun v => div_nonneg (Real.log_nonneg (bs_bound.1 v)) (Nat.cast_nonneg m))
    (bs_bound.2.1.subset fun v frame_derivative_formula => by
      rw [Function.mem_support] at frame_derivative_formula
      simp only [Set.mem_ofPred_eq]
      intro h; apply frame_derivative_formula; rw [h, Real.log_one, zero_div]) v_le_bound_expr
  have hsum : (∑ᶠ v, Real.log (dual_number_polynomial_separation_holds α v) / (m : ℝ)) = local_contribution α / m := by
    simp only [local_contribution, div_eq_mul_inv, finsum_mul]
  rw [hsum] at obtained_val
  have hpos : (0 : ℝ) < finrank F E := Nat.cast_pos.mpr Module.finrank_pos
  have hS : sum_log_abs_norm_places ({w | ¬ valuation_derivative_bound_linear_recurrence_and_polynomial_bounds f w} \ {w | ¬ good_reduction_condition_height_bound_conjectures_3 m f w}) ≤
      local_contribution α / m / finrank F E := by
    rw [le_div_iff₀ hpos]; linarith
  have hsplit : sum_log_abs_norm_places {w | ¬ valuation_derivative_bound_linear_recurrence_and_polynomial_bounds f w} =
      sum_log_abs_norm_places ({w | ¬ valuation_derivative_bound_linear_recurrence_and_polynomial_bounds f w} ∩ {w | ¬ good_reduction_condition_height_bound_conjectures_3 m f w}) +
      sum_log_abs_norm_places ({w | ¬ valuation_derivative_bound_linear_recurrence_and_polynomial_bounds f w} \ {w | ¬ good_reduction_condition_height_bound_conjectures_3 m f w}) := by
    unfold sum_log_abs_norm_places; exact (finsum_mem_inter_add_sdiff _ support_finite_2).symm
  have hAB := (h_weighted_homog_sum.1 F ({w | ¬ valuation_derivative_bound_linear_recurrence_and_polynomial_bounds f w} ∩ {w | ¬ good_reduction_condition_height_bound_conjectures_3 m f w}) _).2 h_b_finite
    Set.inter_subset_right
  linarith

end bounded_height_framework.height_bound_conjectures_2.composite_algebraic_properties_structure
