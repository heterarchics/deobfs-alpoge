import Proofs.submatrix_restriction
import Proofs.integer_matrix_mod_equivalence
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.derivation_eval_structure
open Matrix Complex matrix_quadratic_form_bounds NumberField
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (vector_field_and_frame_conditions minimal_height_height_bounds_and_theta_series_approximation polynomial_data_structure scaling_factor_existence automorphic_data_structure_automorphic_equivariance_bounds lie_algebra_approximation_property exists_nontrivial_section_with_bound bounded_by_X floor_power_bound_existence descent_with_degree_bound_height_bounds_and_theta_series_approximation quotient_ker_one_minus_sigma_mod_range symmetric_submodule ht p_adic_condition inner_derivation_mod valuation_ring_contraction family_of_points pairwise_comparison_bound flat_instance_indexed_norm_entropy_fiber divisibility_and_valuation_minimization toroidal_decomposition_data algebraic_structure_data_centralizer_adjoin_approximation mod_p_map)
open theta_series_lie_algebra.lie_algebra_height_and_submodule (triangular_group_structure extract_witness_from_existential_bounded_field_degree_framework Ext main_conjugation_result universal_product_expansion_holds prime_ideal_divisibility_tools theta_value_rationality_bound character_exponential_field_bound)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation.G (matrix_map_K_to_C map_mem_extension linear_map_preserves_extension mem_extension_iff_map mem_extension_implies_mem commutator_preserves_extension lie_subalgebra_of_predicate ad_real_span_closure normalizer_iff_bracket_in_subalgebra indicator_vec imag_det_def pp good_data)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

section
variable {m n p : Type}
theorem is_clearable_by_scaling.mul [Fintype n] {D D' : ℕ} {α : Matrix m n ℚ} {β : Matrix n p ℚ} (h : is_clearable_by_scaling D α) (h' : is_clearable_by_scaling D' β) :
    is_clearable_by_scaling (D * D') (α * β) := by
  obtain ⟨a, A, e⟩ := h
  obtain ⟨b, B, e'⟩ := h'
  refine ⟨Nat.mul_pos a b, A * B, (Matrix.map_mul (f := Int.castRingHom ℚ)).trans ?_⟩
  erw [e, e']
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Nat.cast_mul]
theorem is_clearable_by_scaling.int (A : Matrix m n ℤ) : is_clearable_by_scaling 1 (A.map (Int.cast : ℤ → ℚ)) := ⟨one_pos, A, by simp⟩
theorem is_clearable_by_scaling.up {D D' : ℕ} {α : Matrix m n ℚ} (h : is_clearable_by_scaling D α) (h' : 0 < D') : is_clearable_by_scaling (D * D') α := by
  obtain ⟨a, A, e⟩ := h
  refine ⟨Nat.mul_pos a h', (D' : ℤ) • A, ?_⟩
  rw [mul_comm, Nat.cast_mul, ← smul_smul, ← e]
  ext; simp
end
theorem is_clearable_by_scaling.action_preserves_membership {D : ℕ} {α : matrix_over g ℚ} (s : α ∈ symplecticGroup (Fin g) ℚ) (h : is_clearable_by_scaling D α) : is_clearable_by_scaling D α⁻¹ := by
  obtain ⟨a, A, e⟩ := h
  have j : omega_is_good (J (Fin g) ℤ) = J (Fin g) ℚ := by ext (i | i) (j | j) <;> simp [omega_is_good, J, one_apply]
  refine ⟨a, -J (Fin g) ℤ * Aᵀ * J (Fin g) ℤ, ?_⟩
  change omega_is_good _ = _
  rw [poly_q.int_to_rat_mul, poly_q.int_to_rat_mul, poly_q.norm_neg_lie_ideal_classification_and_cocycle, j, SymplecticGroup.inv_eq_symplectic_inv _ s, omega_is_good, transpose_map, e]
  simp
theorem is_clearable_by_scaling.opaque_ext_implies_bound {D : ℕ} {α β : matrix_over g ℚ} {u u' u'' : ℕ → matrix_over g ℤ} (h : is_clearable_by_scaling D α) (l : canonical_submodule_pair u u'' α β)
    (i : ∀ N, 0 < N → approx_mod_integer N (u' N * u N) 1) : is_clearable_by_scaling D β := by
  obtain ⟨a, A₁, e⟩ := h
  obtain ⟨D₀, A, B, d, eA, eB, c⟩ := l
  have d' : (D₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d.ne'
  have x : D • A = D₀ • A₁ := Matrix.ext fun i j => Int.cast_injective (α := ℚ) (by
    have p := congrFun (congrFun e i) j
    have q := congrFun (congrFun eA i) j
    simp only [omega_is_good, map_apply, Matrix.smul_apply, smul_eq_mul, nsmul_eq_mul] at p q ⊢
    push_cast
    rw [p, q]; ring)
  have y : approx_mod_integer D₀ (D • B) 0 := by
    have c1 := poly_q.equiv_mod_iff_map_eq.1 (c D₀ d)
    have i_two_ge_one := poly_q.equiv_mod_iff_map_eq.1 (i D₀ d)
    have z : approx_mod_integer D₀ (D₀ • A₁) 0 := fun i j => ⟨A₁ i j, by rw [sub_zero, Matrix.smul_apply, nsmul_eq_mul]⟩
    rw [← x, poly_q.equiv_mod_iff_map_eq] at z
    rw [map_mul, map_one, mul_eq_one_comm] at i_two_ge_one
    simp only [map_mul, map_nsmul, map_zero, poly_q.equiv_mod_iff_map_eq] at c1 z ⊢
    rw [← mul_one (D • _), ← i_two_ge_one, ← mul_assoc, smul_mul_assoc, ← c1, ← mul_smul_comm, z, mul_zero, zero_mul]
  choose C hC using y
  refine ⟨a, of C, Matrix.ext fun i j => mul_left_cancel₀ d' ?_⟩
  have p := congrArg (Int.cast : ℤ → ℚ) (hC i j)
  have q := congrFun (congrFun eB i) j
  rw [sub_zero, Matrix.smul_apply] at p
  simp only [omega_is_good, map_apply, Matrix.smul_apply, smul_eq_mul, nsmul_eq_mul, of_apply] at p q ⊢
  push_cast at p
  rw [← p, q]; ring
theorem integral_closed_mul {α β : matrix_over (g + r) ℚ} (h : stabilizes_low_vectors α) (h' : stabilizes_low_vectors β) : stabilizes_low_vectors (α * β) :=
  ⟨mul_mem h.1 h'.1, fun j => by rw [← mulVec_mulVec, h'.2, h.2]⟩
theorem one_is_integral_in_matrix_bundle : stabilizes_low_vectors (1 : matrix_over (g + r) ℚ) := ⟨one_mem _, fun _ => one_mulVec _⟩
theorem action_inv_right (E : Ext) {α : matrix_over (g + r) ℚ} (h : stabilizes_low_vectors α) {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) : mobius_transform_matrix_quadratic_form_bounds α⁻¹ (mobius_transform_matrix_quadratic_form_bounds α T) = T := by
  rw [← ((E.weight_div_mul_left.2.2.2.1 g r T hT).2.2.2 α h).2.2 _ (E.weight_div_mul_left.2.2.2.2.2.1 g r α h).1,
    nonsing_inv_mul _ (SymplecticGroup.symplectic_det h.1), ((E.fr.hL2 _).2.2.1 T).1]
theorem predicate_monotone_in_Y {Y Y' : ℕ} {𝔨 : Lie g} {B : Submodule ℚ (theta_series_lie_algebra.is_product_function g r ℚ)} {L : Sub r} (t : bounded_lie_submodule_condition Y 𝔨 B L) (h : Y ≤ Y') :
    bounded_lie_submodule_condition Y' 𝔨 B L := ⟨t.1, bound_matrix_monotone t.2.1 h, bound_matrix_monotone t.2.2.1 h, bound_matrix_monotone t.2.2.2 h⟩
theorem complement_level_set_sup {M : ℕ} {𝒯 : Finset (Finset (separating_model_data g M))} (graded_alg_hom_iterated : main_structural_conditions_theta_series_lie_algebra g r M 𝒯) {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) :
    co M T ≠ 0 := fun e => ((graded_alg_hom_iterated.off T hT).2 none).elim fun c h => h (congrFun e _)
theorem integral_scalar_relation (E : Ext) {M : ℕ} {𝒯 : Finset (Finset (separating_model_data g M))} (graded_alg_hom_iterated : main_structural_conditions_theta_series_lie_algebra g r M 𝒯) {σ : ℂ ≃+* ℂ} {T U V : triplet_structure (g + r)}
    (a : F.filtered_module_data (extended_siegel_domain g r) (co M) σ T U) (b : F.filtered_module_data (extended_siegel_domain g r) (co M) σ T V) :
    ∃ γ, stabilizes_low_vectors γ ∧ is_clearable_by_scaling 1 γ ∧ V = mobius_transform_matrix_quadratic_form_bounds γ U := by
  obtain ⟨γ, h, e⟩ := graded_alg_hom_iterated.sep U a.2.1 V b.2.1 (same_norm_implies_conj ((conj_implies_same_norm b.2.2).trans (conj_implies_same_norm a.2.2).symm))
  exact ⟨omega_is_good γ.1, ((E.weight_div_mul_left.2.1 g r).2.2.1 γ ((graded_alg_hom_iterated.mem γ).1 h).1).1, is_clearable_by_scaling.int _, e.trans ((E.fr.hL2 _).1 _ _)⟩

theorem opaque_prop_chain_holds : implication_chain_prop_structure_compatibility_and_submodule_decomposition := by
  intro E g2 h0 hQ hL hD hN hH hP hB g
  obtain ⟨-, -, -, good, graded_alg_hom_iterated, gc⟩ := E.b
  refine subset_of_null_is_null (and_of_null_sets (hH g) (infinitely_many_finite_pi _ (g + 1) fun a _ => and_of_null_sets (hP a) (good a))) fun M M0 ⟨hH, lv⟩ r => ?_
  obtain ⟨cN, hN⟩ := hN g r
  obtain ⟨cH, hH⟩ := hH r
  choose! countable_polynomial hP using fun a ha => (lv a ha).1 (g - a) r
  choose supported_by_K_only hL using fun a => hL a r
  choose box_theta_transform hQ using fun a => hQ a r
  obtain ⟨c1, h1⟩ := ex_norm_bounded (fun a => countable_polynomial a + supported_by_K_only a + box_theta_transform a + cH + Fintype.card (coefficient_sum_type a r M) ^ 2) g
  have indexed_family_pullback_along_sigma := (e7_structure.identity_is_polynomial_growth.add e7_structure.iterate_R_ge_two).pow cN
  have complex_coeq_id := (indexed_family_pullback_along_sigma.add e7_structure.iterate_R_ge_two).pow c1
  obtain ⟨c, hc⟩ := (((e7_structure.const c1).mul (complex_coeq_id.mul (complex_coeq_id.add e7_structure.one_2))).add (complex_coeq_id.mul complex_coeq_id)).add
    ((((indexed_family_pullback_along_sigma.mul complex_coeq_id).add ((complex_coeq_id.add indexed_family_pullback_along_sigma).add (((e7_structure.one_2.add e7_structure.identity_is_polynomial_growth).add e7_structure.iterate_R_ge_two).pow c1))).add e7_structure.iterate_R_ge_two).pow c1)
  refine ⟨c, fun X T k _ y span_of_pair hT height_data_distance => ?_⟩
  obtain ⟨g₀, g₁, Y, rfl, g1, hY, α, D, T₀, m₀, T₁, m₁, 𝔨, B, L, pα, dα, analytic_box_measure_dynamics, eα, t, ad, boolean_component_weight, ins⟩ := hN X T hT.1 height_data_distance
  have hP := hP g₁ (by omega)
  rw [Nat.add_sub_cancel] at hP
  obtain ⟨_, _, h_mu_property⟩ := (lv (g₀ + g₁) (by omega)).2
  obtain ⟨_, _, lv_g0_result⟩ := (lv g₀ (by omega)).2
  obtain ⟨_, _, lv_result⟩ := (lv g₁ (by omega)).2
  have b := h1 (g₀ + g₁) le_rfl
  have b₀ := h1 g₀ (by omega)
  have b₁ := h1 g₁ (by omega)
  change mobius_transform_matrix_quadratic_form_bounds α T = _ at eα
  obtain ⟨k₁, l₁, d₁, p₁, t₁⟩ := hH T k α D ⟨hT.1, inferInstance, hT.2.1, fun i j => by
    have := (y (i, j)).2; rwa [hT.2.2] at this⟩ pα dα
  rw [eα] at p₁ t₁
  obtain ⟨S, k₂, eta_to_fourth, hs, l₂, d₂, p₂, t₂⟩ := hP T₀ m₀ T₁ m₁ k₁ Y 𝔨 B L p₁ t ad boolean_component_weight
  have := p₂.2.1
  have := product_sum_eval k₂
  have up : ∀ (W : ℝ) (a e : ℕ), X ≤ W → a ≤ Y → e ≤ c1 → ((a : ℝ) + 2) ^ e ≤ ((W + 2) ^ cN + 2) ^ c1 := fun W a e w ha he => by
    have : (a : ℝ) ≤ (W + 2) ^ cN := (Nat.cast_le.2 ha).trans (hY.trans (by gcongr))
    exact (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) a]) he).trans (by gcongr)
  have u1 := up X D cH le_rfl analytic_box_measure_dynamics (by omega)
  have double_submodule_via_product := up X Y (countable_polynomial g₁) le_rfl le_rfl (by omega)
  have hX := (hc X span_of_pair).2
  beta_reduce at hX
  have kernel_vanishes_on_range_complement : 0 ≤ ((X + 2) ^ cN + 2) ^ c1 := by positivity
  have hX1 : c1 * (((X + 2) ^ cN + 2) ^ c1 * (((X + 2) ^ cN + 2) ^ c1 + 1)) + ((X + 2) ^ cN + 2) ^ c1 *
    ((X + 2) ^ cN + 2) ^ c1 ≤ X ^ c := le_trans (le_add_of_nonneg_right (by positivity)) hX
  clear hX
  generalize ((X + 2) ^ cN + 2) ^ c1 = V at u1 double_submodule_via_product kernel_vanishes_on_range_complement hX1
  refine ⟨g₀, by omega, T₀ + corner_pair g₀ S, L, k₂, this, fun i => ⟨_, p₂.2.2.2 i.1 i.2⟩, l₁.trans l₂, ?_,
    ⟨p₂.1, p₂.2.2.1, fun _ => rfl⟩, ?_, t.1.2.1, fun σ T' union_finset 𝔲 Z hu z matrix_conjugate log_cubed_bound_result nb => ?_⟩
  · have a₂ : (Module.finrank ℚ k₂ : ℝ) ≤ Module.finrank ℚ k * (D + 2) ^ cH * (Y + 2) ^ countable_polynomial g₁ := by
      exact_mod_cast d₂.trans (Nat.mul_le_mul_right _ d₁)
    calc _ ≤ (Module.finrank ℚ k : ℝ) * V * V := a₂.trans (by gcongr)
      _ = V * V * Module.finrank ℚ k := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_trans (le_add_of_nonneg_left (by positivity)) hX1) (Nat.cast_nonneg _)
  · have y0_in_domain_X := ht_nonneg_height_degree_bounds_3 y
    have a := ((h0.1 _ _).2.2.2 k y (complement_level_set_sup (graded_alg_hom_iterated _ r M _ _ h_mu_property) hT.1) hT.2.2).1
    have a₁ : minimal_height_height_bounds_and_theta_series_approximation (co M (combine_tori T₀ T₁)) ≤ V * (ht y + 1) := t₁.trans
      ((mul_le_mul_of_nonneg_left (add_le_add_left a 1) (by positivity)).trans (by gcongr))
    have a₂ : minimal_height_height_bounds_and_theta_series_approximation (co M (T₀ + corner_pair g₀ S)) ≤ V * ((V + 1) * (ht y + 1)) := t₂.trans
      ((mul_le_mul_of_nonneg_left (show _ ≤ (V + 1) * (ht y + 1) by linarith) (by positivity)).trans (by gcongr))
    have a₃ : (Fintype.card (coefficient_sum_type g₀ r M) : ℝ) ^ 2 ≤ c1 := by exact_mod_cast le_trans (Nat.le_add_left _ _) b₀
    refine ((h0.1 _ _).2.2.2 k₂ _ (complement_level_set_sup (graded_alg_hom_iterated _ r M _ _ lv_g0_result) p₂.1) fun _ => rfl).2.trans ?_
    calc _ ≤ (Fintype.card (coefficient_sum_type g₀ r M) : ℝ) ^ 2 * (V * ((V + 1) * (ht y + 1))) := by gcongr
      _ ≤ c1 * (V * ((V + 1) * (ht y + 1))) := by gcongr
      _ = c1 * (V * (V + 1)) * (ht y + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_trans (le_add_of_nonneg_right (by positivity)) hX1) (by positivity)
  have edge_valuation_dichotomy := relation_implies_nonneg nb
  obtain ⟨n₁, s1, s2, cancellation_mod_three, -⟩ := shift E m₁ eta_to_fourth.neg
  have eta_bound_2 := ((hD g₀ g₁ r).1 _ m₀ _ m₁).2.2.2.2.2.1 S eta_to_fourth
  have good_seq_property : theta_series_lie_algebra.good_sequence_properties (mk true 𝔨 B L) (T₁ + corner_pair g₁ (-S)) := ((E.weight_div_mul_left.2.2.2.2.2.2 g₁ r _ n₁).2.1 𝔨 B L t.1).1.2
    ⟨s1.symm ▸ ad, s2.symm ▸ boolean_component_weight, by rwa [cancellation_mod_three, ← sub_eq_add_neg]⟩
  obtain ⟨U, u, mk, param_bound⟩ := gc _ r M M0 h_mu_property.p_adic_main_theorem σ (sigma_fixes_gauss_sum M0 z) T hT.1
  obtain ⟨U₀, u₀, mk₀, h_gal_condition⟩ := gc _ r M M0 lv_g0_result.p_adic_main_theorem σ (sigma_fixes_gauss_sum M0 z) _ p₂.1
  obtain ⟨U₁, u₁, mk₁, -⟩ := gc _ r M M0 lv_result.p_adic_main_theorem σ (sigma_fixes_gauss_sum M0 z) _ n₁
  obtain ⟨γ, h_gamma_sub_delta, d_composed, rfl⟩ := integral_scalar_relation E (graded_alg_hom_iterated _ r M _ _ h_mu_property) param_bound matrix_conjugate
  obtain ⟨γ₀, integral_scalar_relation_2, h_integral_relation, e₀⟩ := integral_scalar_relation E (graded_alg_hom_iterated _ r M _ _ lv_g0_result) log_cubed_bound_result h_gal_condition
  have h_integral_matrix_result := hQ g₀ γ₀ 1 1 _ Z _ _ integral_scalar_relation_2 one_is_integral_in_matrix_bundle h_integral_relation (poly_q.ring_hom_one_matrix_quadratic_form_bounds_2 ▸ is_clearable_by_scaling.int 1) (property_closed_under_sup hu t.1.2.1) nb
  rw [← e₀, ((E.fr.hL2 _).2.2.1 _).1] at h_integral_matrix_result
  obtain ⟨sum_problem_instance_parameters, mk₂, -⟩ := ((E.p_adic_main_theorem.2.1 _ _).1 σ _ _ _ (((E.p_adic_main_theorem.2.1 _ _).1 σ _ _ _ mk₁).2.2.1 _ _ _ _ _ mk₀)).2.2.2 r (digit_weighted_with_piecewise_gamma r)
  change compatible_isomorphism_structure σ (combine_tori _ _) (combine_tori _ _) _ at mk₂
  rw [eta_bound_2, ← eα] at mk₂
  obtain ⟨β, pβ, span_of_algebra_map_image, eβ⟩ := g2 _ r σ T U _ u sum_problem_instance_parameters α pα mk mk₂
  obtain ⟨u', -, valuation_prime_not_dvd⟩ := ((E.p_adic_main_theorem.2.1 _ _).1 σ _ _ _ mk).1
  obtain ⟨β₁, D₁, h_finite_sub, B', h_prime_bound_2, hl_result, h_mem_condition, t', mem_A_j_div_mem_A_j⟩ := hL g₁ σ _ _ _ Y 𝔨 B L mk₁ t good_seq_property
  obtain ⟨β₂, h_beta_exists_3, h_beta_4, h_beta2_exists⟩ := ((hD g₀ g₁ r).1 _ mk₀.tgt _ mk₁.tgt).2.2.2.2.2.2.2 β₁ D₁ h_prime_bound_2 hl_result
  have h_bound_120 := hB g₀ g₁ r _ _ _ _ ((Y + 2) ^ supported_by_K_only g₁ + Y) _ 𝔨 B h_finite_sub B' L 𝔲 (predicate_monotone_in_Y t (Nat.le_add_left _ _))
    (predicate_monotone_in_Y t' (Nat.le_add_right _ _)) good_seq_property mem_A_j_div_mem_A_j hu (eta_bound_2.symm ▸ ins) h_integral_matrix_result
  rw [eta_bound_2, ← eα, ← h_beta2_exists, eβ, ← ((E.weight_div_mul_left.2.2.2.1 _ r U mk.tgt).2.2.2 β pβ).2.2 _ h_beta_exists_3] at h_bound_120
  have prod_measure_fact := integral_closed_mul h_beta_exists_3 pβ
  have h_val_ext := (E.weight_div_mul_left.2.2.2.2.2.1 _ r _ prod_measure_fact).1
  have h_q_bound := hQ _ (γ * (β₂ * β)⁻¹) α⁻¹ (D * D₁) 𝔲 _ _ _ (integral_closed_mul h_gamma_sub_delta h_val_ext) (E.weight_div_mul_left.2.2.2.2.2.1 _ r _ pα).1
    (by simpa [mul_comm D₁] using d_composed.mul ((h_beta_4.mul (dα.opaque_ext_implies_bound span_of_algebra_map_image valuation_prime_not_dvd)).action_preserves_membership prod_measure_fact.1)) ((dα.action_preserves_membership pα.1).up hl_result.1) hu h_bound_120
  rw [action_inv_right E pα hT.1, ((E.weight_div_mul_left.2.2.2.1 _ r _ ((E.weight_div_mul_left.2.2.2.1 _ r U mk.tgt).2.2.2 _ prod_measure_fact).1).2.2.2 _ h_val_ext).2.2 _ h_gamma_sub_delta,
    action_inv_right E prod_measure_fact mk.tgt] at h_q_bound
  refine count_monotonicity h_q_bound (le_trans ?_ (le_trans (le_add_of_nonneg_left ?_) (hc (X + Z) (by linarith)).2))
  · have v1 := up (X + Z) Y (supported_by_K_only g₁) (by linarith) le_rfl (by omega)
    have v2 : (Y : ℝ) ≤ (X + Z + 2) ^ cN := hY.trans (by gcongr; linarith)
    have v3 : (D : ℝ) ≤ (X + Z + 2) ^ cN := (Nat.cast_le.2 analytic_box_measure_dynamics).trans v2
    have bound_g_by_beta_J : (D₁ : ℝ) ≤ ((X + Z + 2) ^ cN + 2) ^ c1 := le_trans (by exact_mod_cast h_mem_condition) v1
    have height_one_spectrum_at_five : (1 + Z + 2) ^ box_theta_transform g₀ ≤ (1 + (X + Z) + 2) ^ c1 :=
      (pow_le_pow_right₀ (by linarith) (show _ ≤ c1 by omega)).trans (by gcongr; linarith)
    push_cast
    refine (pow_le_pow_right₀ (le_add_of_nonneg_of_le (by positivity) one_le_two) (show _ ≤ c1 by omega)).trans ?_
    gcongr
  · positivity
end theta_series_lie_algebra.derivation_eval_structure
