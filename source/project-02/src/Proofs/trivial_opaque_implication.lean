import Proofs.witt_vector_frobenius_product

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.hypothesis_bundle_cocycle_weight_difference.witt_vector_frobenius_product
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.teichmuller_coefficient_annihilator MvPolynomial

theorem trivial_implication_between_opaque_props (h : gen_eval_product_formula) : linear_map_support_complement_property := by
  intro p _ ι _ _ dep K _ _ _ c hc N hN
  obtain ⟨t, ht, h_theta_zero, pred_trace⟩ := divided_power_module_end_realization (p := p) (dep := dep) (K := K) N
  obtain ⟨A, _, _, f, T, hf, hT, h_exists_24, complex_sign_to_zmod2⟩ := ht.divided_power_lift_existence
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ I l i, dep l ≤ i → p ^ i ≤ level_weight p I l → T.coeff I = 0 := fun I l i hi hI => by
    apply hf
    rw [h_exists_24, map_zero]
    refine LinearMap.ext fun Q => Subtype.ext ?_
    rw [h_theta_zero]
    exact divisibility_vanishes (hN.trans (valuation_lower_bound_teichmuller_coefficient_annihilator ((Nat.pow_le_pow_right hp1 hi).trans hI))) Q
  have hM : ∀ l, dep l ≤ Finset.univ.sup dep := fun l => Finset.le_sup (Finset.mem_univ l)
  obtain ⟨ν, hν, -, H_product_rule⟩ := hT.divisor_equiv_exists hc K (Finset.univ.sup dep) fun I l => house_zero_eq_zero_house_function_and_theta_polynomials I l _ (hM l)
  have h_nonneg_7 : ∀ l i, dep l ≤ i → ν l i = 0 := fun l i hi => by
    refine (Submodule.span_eq_bot.2 ?_).le (hν l i)
    rintro _ ⟨I, hI, rfl⟩
    exact house_zero_eq_zero_house_function_and_theta_polynomials I l i hi (by rw [hI, Pi.single_eq_same])
  have hp : (p : A) = 0 := by rw [← map_natCast (algebraMap K A), CharP.cast_eq_zero, map_zero]
  have hgr : filtration_data_structure_module_map_teichmuller p K ν T := H_product_rule ▸ prod_teichmuller_coeff_in_hom hp h_nonneg_7 _
  have hε : ∀ I, ((zero_map_to_module p K N).comp f.toLinearMap) (T.coeff I) = dual_coefficient_map p K N I := fun I => by
    refine LinearMap.ext fun Q => ?_
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, h_exists_24, dual_coefficient_map_apply, ← constant_coeff_hasse_derivative (p := p), ← h_theta_zero]
    rfl
  refine ⟨_, support_restriction_complementary_identity hT hν hgr _ hε, fun y B M hB => ?_⟩
  have he : f (gen dep K ν (witt_product_over_depth dep c K y)) = val t y := by
    rw [h p dep c K A ν _ hc.zero h_nonneg_7 hM y, ← H_product_rule, ← complex_sign_to_zmod2]
  have hinv : ∀ y y' : tree_truncation_data p ι K, y + y' = 0 → ∀ Q, val t y (val t y' Q) = Q := fun y y' hy Q => by
    apply Subtype.ext
    rw [pred_trace, pred_trace, ← teichmuller_add_composition, hy, teichmuller_zero_is_identity_graded_ideal_witt_constructions, AlgHom.id_apply]
  rw [← dual_map_annihilator_comap (pred_trace y) (hinv _ _ (add_neg_cancel _)) (hinv _ _ (neg_add_cancel _)), ← hB,
    ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  refine LinearMap.ext fun φ => ?_
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply]
  rw [mul_comm, map_mul, map_mul, he, end_map_multiplicative]

end bounded_height_framework.algebraic_number_theory_minkowski.hypothesis_bundle_cocycle_weight_difference.witt_vector_frobenius_product
