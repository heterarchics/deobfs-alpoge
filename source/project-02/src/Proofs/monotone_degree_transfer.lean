import Proofs.graded_valuation_growth
import Proofs.abelian_variety_transfer
import Proofs.log_discriminant_height

namespace abelian_variety_computability

open CategoryTheory AlgebraicGeometry MonObj NumberField Module MvPolynomial valuation_height_bounds_3.derivation_height_main bounded_height_framework.V.algebraic_independence_bounding

namespace transfer_property_one

variable {K : setup_hypotheses_bundle} {A : proper_integral_group_scheme K} {r m : ℕ} {c : A.chart_data_matrix_quadratic_forms (r + 1)}
  {ρ : Fin m → MvPolynomial (Fin (r + 1)) K} {ω : gluing_data_structure_derivation_height_main ρ} {G₁ : ω.group_structure_data}
  {f : Additive (A.pointed_stalk_hom (algebraMap K hypothesis_bundle_discriminant_height_main)) ≃+ G₁.pointed_stalk_hom hypothesis_bundle_discriminant_height_main}

theorem evaluation_divisibility_monotone {τ L : Type} [CommRing L] {a a' : ℕ} {y : τ → L} {x : L} (h : a ≤ a')
    (hx : bounded_dependence_with_constant a y x) : bounded_dependence_with_constant a' y x := by
  obtain ⟨H, hH, hb, homogeneous_form_eval_diophantine_approximation_main_2⟩ := hx
  exact ⟨H, hH, growth_function_bounds_and_valuation_monotonicity.poly_degree_monotone_algebraic_independence_bounding h hb, homogeneous_form_eval_diophantine_approximation_main_2⟩

theorem monotone_subgroup_level (hf : ∀ P x, (f (.ofMul P)).compatibility_condition_extension_data_boundedness x ↔ c.unit_ratio_condition P x) {a a' : ℕ} (ha : a ≤ a')
    {H : AddSubgroup (G₁.pointed_stalk_hom hypothesis_bundle_discriminant_height_main)} (hH : G₁.subgroup_transfer_condition a H) :
    c.subgroup_transfer_condition a' (implies_opaque_from_opaque.preimage_indices f H) := by
  obtain ⟨L, _, _, _, _, δ, o, b, T, hδ, hbo, hind, hsize, hmem⟩ := hH
  refine ⟨L, inferInstance, inferInstance, o, b, T, hbo, hind, fun l => evaluation_divisibility_monotone ha (hsize l),
    fun P y hy => ?_⟩
  rw [implies_opaque_from_opaque.mem_preimage_iff_x, hmem]
  have hP := (hf P y).2 hy
  refine forall_congr' fun q => forall_congr' fun e => forall_congr' fun hq => ?_
  rw [growth_function_bounds_and_valuation_monotonicity.aeval_rep_vanishes_iff hδ hq, growth_function_bounds_and_valuation_monotonicity.aeval_rep_vanishes_iff hP hq]

theorem membership_iff_range_subset {κ : Type} {σ : κ → MvPolynomial (Fin (r + 1)) K} (hσ : abelian_function_data σ)
    (hf : ∀ P x, (f (.ofMul P)).compatibility_condition_extension_data_boundedness x ↔ c.unit_ratio_condition P x) {P : A.pointed_stalk_hom (algebraMap K hypothesis_bundle_discriminant_height_main)}
    {x : Fin (r + 1) → hypothesis_bundle_discriminant_height_main} (hx : c.unit_ratio_condition P x) : (f (.ofMul P)).is_pull_family σ ↔ ∀ i, aeval x (σ i) = 0 :=
  forall_congr' fun i => by
    obtain ⟨e, he⟩ := hσ i
    exact growth_function_bounds_and_valuation_monotonicity.aeval_rep_vanishes_iff ((hf P x).2 hx) he

end transfer_property_one

open transfer_property_one growth_function_bounds_and_valuation_monotonicity in
theorem transfer_property_one_under_triangulating_polynomials : transfer_property_one := by
  intro model_bounded_2 presentation main_result_180 G G' left_kernel_of_one_minus_eps resize cond_implication_b g K _ θ A r c hc κ σ hσ bounded_dependence_14 F _ exp_upper_bound P x n z hPx h_val_ge_one
    hn hz
  obtain ⟨m, ρ, ω, G₁, f, L, _, _, o, ζ, hρ, span, closed, hΛ, h_condition_5, h_closed_bound, hgen, hf⟩ :=
    main_presentation_construction model_bounded_2 presentation main_result_180 resize hc
  letI : Algebra K F := (IntermediateField.inclusion exp_upper_bound).toRingHom.toAlgebra
  haveI : IsScalarTower K F hypothesis_bundle_discriminant_height_main := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsAlgClosure F hypothesis_bundle_discriminant_height_main := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  have h_main_implication_4 : (f (.ofMul P)).is_pull_family σ := (membership_iff_range_subset hσ hf hPx).2 h_val_ge_one
  have h_remaining_assumption : (n • f (.ofMul P)).compatibility_condition_extension_data_boundedness fun l => algebraMap F hypothesis_bundle_discriminant_height_main (z l) := by
    rw [← map_nsmul, ← ofMul_pow]
    exact (hf _ _).2 hz
  obtain ⟨H, Q, F'', _, y, hsize, hQ, hPQ, hcos, total_coeff_degree, h_approx_bound_16⟩ :=
    cond_implication_b (G g) K θ r (Fin m) κ ρ hρ ω G₁ span closed hΛ h_condition_5 (group_valuation_monotone (growth_fn_self_le left_kernel_of_one_minus_eps g) h_closed_bound) L o ζ
      hgen σ hσ (fun i => monotone_in_L (growth_fn_self_le left_kernel_of_one_minus_eps g) (bounded_dependence_14 i)) F hypothesis_bundle_discriminant_height_main (f (.ofMul P)) n z h_main_implication_4 hn h_remaining_assumption
  have hrank : finrank ℚ F * finrank F F'' = finrank ℚ (F''.restrictScalars ℚ) := Module.finrank_mul_finrank ℚ F F''
  refine ⟨implies_opaque_from_opaque.preimage_indices f H, (f.symm Q).toMul, F''.restrictScalars ℚ, ‹NumberField F''›, y,
    monotone_subgroup_level hf (growth_function_shifted_bound left_kernel_of_one_minus_eps g _) hsize, fun t ht => F''.algebraMap_mem ⟨t, ht⟩,
    (hf _ _).1 (by rw [ofMul_toMul, AddEquiv.apply_symm_apply]; exact hQ), ?_, fun b hb w hw => ?_, ?_, ?_⟩
  · rw [implies_opaque_from_opaque.mem_preimage_iff_x, ofMul_mul, ofMul_inv, map_add, map_neg, ofMul_toMul, AddEquiv.apply_symm_apply,
      neg_add_eq_sub]
    exact hPQ
  · have h1 := hcos _ ((implies_opaque_from_opaque.mem_preimage_iff_x f H b).1 hb)
    rw [← AddEquiv.apply_symm_apply f Q, ← map_add, ← ofMul_toMul (f.symm Q), ← ofMul_mul] at h1
    exact (membership_iff_range_subset hσ hf hw).1 h1
  · rw [← hrank]
    exact (Nat.mul_le_mul_left _ total_coeff_degree).trans (growth_function_scaled_bound left_kernel_of_one_minus_eps g _)
  · refine h_approx_bound_16.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast growth_function_shifted_bound left_kernel_of_one_minus_eps g _) ?_)
    linarith [bounded_height_framework.V.integral_closure_condition_integral_closure_valuation_correspondence.nonneg_log_discriminant F]

end abelian_variety_computability
