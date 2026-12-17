import Proofs.denominator_clearing_lattice
import Proofs.pairwise_product_span
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.derivation_eval_structure
open Matrix Complex matrix_quadratic_form_bounds NumberField
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (vector_field_and_frame_conditions minimal_height_height_bounds_and_theta_series_approximation polynomial_data_structure scaling_factor_existence automorphic_data_structure_automorphic_equivariance_bounds lie_algebra_approximation_property exists_nontrivial_section_with_bound bounded_by_X floor_power_bound_existence descent_with_degree_bound_height_bounds_and_theta_series_approximation quotient_ker_one_minus_sigma_mod_range symmetric_submodule ht p_adic_condition inner_derivation_mod valuation_ring_contraction family_of_points pairwise_comparison_bound flat_instance_indexed_norm_entropy_fiber divisibility_and_valuation_minimization toroidal_decomposition_data algebraic_structure_data_centralizer_adjoin_approximation mod_p_map)
open theta_series_lie_algebra.lie_algebra_height_and_submodule (triangular_group_structure extract_witness_from_existential_bounded_field_degree_framework Ext main_conjugation_result universal_product_expansion_holds prime_ideal_divisibility_tools theta_value_rationality_bound character_exponential_field_bound)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation.G (matrix_map_K_to_C map_mem_extension linear_map_preserves_extension matrix_cast_mul map_smul_matrix map_sub_matrix_lie_subalgebra_constructions_and_rational_maps map_all_ones_matrix lie_subalgebra_of_predicate ad_real_span_closure span_of_pairwise_products bounded_rational_matrix_lie_algebra_height_and_submodule strict_inequality_condition period_domain_seminorm_axiom_bundle left_mul_end right_mul_end base_case_zero_power)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

structure partition_data (N : ℕ) (ε : matrix_over g ℚ) (𝔨 : Lie g) (B : Submodule ℚ (theta_series_lie_algebra.is_product_function g r ℚ)) (T : triplet_structure (g + r)) : Prop where
  adj : εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε
  three_way_shifted_sum : principal_element_conditions 𝔨 B (span_of_pairwise_products B)
  s1 : bounded_rational_submodule 𝔨.toSubmodule N
  s2 : bounded_rational_submodule B N
  matrix_right_inverse : ∀ a ∈ 𝔨, ε * a = a
  matrix_left_inverse : ∀ b ∈ B, ε * b = b
  over_matrix_identity : matrix_map_K_to_C ℝ ε * cast_to_complex (delta_i T) ∈ real_span_lie 𝔨
  boolean_component_weight : matrix_map_K_to_C ℝ ε * abs_ev T ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B
  torus_element_in_commutator : strict_inequality_condition ⊥ (mk false 𝔨 B (span_of_pairwise_products B)) T

theorem scalar_action_preserves_span {m n : Type} [Fintype m] {U : Submodule ℚ (Matrix m n ℚ)} {ε : Matrix m m ℚ} (h : ∀ b ∈ U, ε * b = b) :
    ∀ Y ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ U, matrix_map_K_to_C ℝ ε * Y = Y := fun _ y => LinearMap.eqOn_span (f := left_mul_end (matrix_map_K_to_C ℝ ε)) (g := LinearMap.id) (by
  rintro _ ⟨b, hb, rfl⟩; exact (matrix_cast_mul ε b).symm.trans (congrArg (matrix_map_K_to_C ℝ) (h b hb))) y
theorem existence_of_idempotent_with_structure (E : Ext) (F : period_domain_seminorm_axiom_bundle) {N : ℕ} {T : triplet_structure (g + r)} (m : T ∈ extended_siegel_domain g r) (h : height_bounds_and_theta_series_approximation.involutive_structure N T) :
    ∃ β ε 𝔨 B, stabilizes_low_vectors β ∧ is_clearable_by_scaling (2 * N * N) β ∧ theta_function_properties_trace_identities_and_valuation_bounds (N ^ 2) ε ∧ ε * ε = ε ∧ ε ≠ 0 ∧ partition_data N ε 𝔨 B (mobius_transform_matrix_quadratic_form_bounds β T) := by
  obtain ⟨e, 𝔨, B, v₀, triangular_action_conditions, e1, e2, be, -, sk, s1, s2, matrix_right_inverse, matrix_left_inverse, over_matrix_identity, boolean_component_weight, w_of_EE_identity, w_of_WEx_identity⟩ := h
  have three_way_shifted_sum : principal_element_conditions 𝔨 B (span_of_pairwise_products B) := ⟨sk, fun S hS => height_bounds_and_theta_series_approximation.G.sub_object_satisfies_condition S (Submodule.span_mono (by
      rintro _ ⟨b, -, b', -, rfl⟩; exact ((F.m1 g r).1 ℚ 0 0 0 0 0 b b' 0 0).2.2.2.1) hS),
    fun a ha => (matrix_right_inverse a ha).2, fun b hb b' hb' => Submodule.subset_span ⟨b, hb, b', hb', rfl⟩⟩
  obtain ⟨p, d, mem_A_zero_iff, spec_condition_a⟩ := F.g_at_base ((N : ℚ)⁻¹ • v₀.map Int.cast) (c := 0) isSymm_zero
  obtain ⟨t1, t2, sum_bounded_by_next_growth, opaque_implication_3⟩ := spec_condition_a T m
  have height_bound_implications : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 triangular_action_conditions.ne'
  have un : ∀ {κ : Type} (b : Matrix (fin_g_coproduct g) κ ℚ), omega_is_good e * b = N • b → ((N : ℚ)⁻¹ • omega_is_good e) * b = b := fun b k => by
    rw [Matrix.smul_mul, k, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ height_bound_implications]
  have exp_decay_factor : ((N : ℚ)⁻¹ • omega_is_good e) * ((N : ℚ)⁻¹ • omega_is_good e) = (N : ℚ)⁻¹ • omega_is_good e := by
    rw [Matrix.mul_smul, un (omega_is_good e) (by rw [← poly_q.int_to_rat_mul, e1]; exact map_nsmul (Int.castRingHom ℚ).mapMatrix N e)]
  have ad : ((N : ℚ)⁻¹ • omega_is_good e)ᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ((N : ℚ)⁻¹ • omega_is_good e) := by
    have := congrArg omega_is_good e2
    rw [poly_q.int_to_rat_mul, poly_q.int_to_rat_mul, show omega_is_good (J (Fin g) ℤ) = J (Fin g) ℚ from map_J (Fin g) (Int.castRingHom ℚ)] at this
    rw [transpose_smul, smul_mul_assoc, mul_smul_comm]; exact congrArg _ this
  have submatrix_2 : theta_function_properties_trace_identities_and_valuation_bounds (N ^ 2) ((N : ℚ)⁻¹ • omega_is_good e) := ⟨N, e, triangular_action_conditions, Nat.le_self_pow two_ne_zero N,
    height_bounds_and_theta_series_approximation.G.matrix_bounded_iff_entrywise.1 (by exact_mod_cast be), (smul_inv_smul₀ height_bound_implications _).symm⟩
  have delta_x_expansion_sum : matrix_map_K_to_C ℝ ((N : ℚ)⁻¹ • omega_is_good e) * cast_to_complex (delta_i T) ∈ real_span_lie 𝔨 := by
    rw [map_smul_matrix, smul_mul_assoc]; exact Submodule.smul_mem _ _ over_matrix_identity
  have v1 : matrix_map_K_to_C ℝ ((N : ℚ)⁻¹ • omega_is_good e) * abs_ev T - map_to_real_x ((N : ℚ)⁻¹ • v₀.map (Int.cast : ℤ → ℚ)) ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B := by
    convert Submodule.smul_mem _ (((N : ℚ)⁻¹ : ℚ) : ℝ) boolean_component_weight using 1
    rw [map_smul_matrix, smul_sub, Matrix.smul_mul]
    congr 1
    ext; simp [map_to_real_x]
  have bound_iterated := fun a ha => un a (matrix_right_inverse a ha).1
  have k_leq_R_bound := fun a ha => un a (matrix_left_inverse a ha).1
  generalize (N : ℚ)⁻¹ • omega_is_good e = ε at exp_decay_factor ad submatrix_2 delta_x_expansion_sum v1 bound_iterated k_leq_R_bound
  have u1 : ∀ Y ∈ real_span_lie 𝔨, matrix_map_K_to_C ℝ ε * Y = Y := scalar_action_preserves_span (U := 𝔨.toSubmodule) bound_iterated
  have double_submodule_via_product : ∀ b ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B, matrix_map_K_to_C ℝ ε * b = b := scalar_action_preserves_span k_leq_R_bound
  have v2 : matrix_map_K_to_C ℝ ε * abs_ev (mobius_transform_matrix_quadratic_form_bounds (six_zero_instance 1 ((N : ℚ)⁻¹ • v₀.map Int.cast) 0)⁻¹ T) ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B := by
    rwa [← double_submodule_via_product _ v1, Matrix.mul_sub, ← Matrix.mul_assoc, ← matrix_cast_mul, exp_decay_factor, ← Matrix.mul_sub, ← opaque_implication_3] at v1
  refine ⟨_, ε, 𝔨, B, (F.galois_analytic_div g r _ p).1, (denominator_clearing_block_matrix (denominator_clearing_identity_matrix triangular_action_conditions) (by simpa using (is_clearable_by_scaling.int v₀).bounded_div_instance triangular_action_conditions) (denominator_clearing_zero_matrix triangular_action_conditions)).action_preserves_membership p.1,
    submatrix_2, exp_decay_factor, fun z => ?_, ad, three_way_shifted_sum, s1, s2, bound_iterated, k_leq_R_bound, sum_bounded_by_next_growth.symm ▸ delta_x_expansion_sum, v2, F.torus_element_in_commutator E.fr.analytic_coord_subalg E.weight_div_mul_left.2.2.2.2.2.2 t1
      (fun S h => (Submodule.mem_bot ℚ).1 h ▸ isSymm_zero) three_way_shifted_sum (ε := matrix_map_K_to_C ℝ ε) (by
        have := congrArg (matrix_map_K_to_C ℝ) ad
        rwa [matrix_cast_mul, matrix_cast_mul, map_all_ones_matrix] at this) u1 double_submodule_via_product (fun b hb => ?_) (sum_bounded_by_next_growth.symm ▸ delta_x_expansion_sum) v2 (sum_bounded_by_next_growth ▸ w_of_EE_identity) (sum_bounded_by_next_growth ▸ w_of_WEx_identity)⟩
  · obtain ⟨τ', x, y⟩ := w_of_WEx_identity
    have := u1 _ x.2
    rw [z, height_bounds_and_theta_series_approximation.G.map_zero_matrix, zero_mul] at this
    exact y ((F.l1 g).2.1 x.1 m.2 (sub_eq_zero.1 this.symm))
  · rw [(F.galois_analytic_div g r _ p).2.2.1 _ _ t1, t2, mem_A_zero_iff _ _ _ height_bounds_and_theta_series_approximation.G.zero_is_central]
    have := add_mem (matrix_left_inverse b hb).2 (LieSubalgebra.smul_mem _ 1 ((le_sup_right : theta_series_lie_algebra.pair_well_formed g _ ≤ combined_lie_algebra (symmetric_submodule r) T)
      (((F.m1 g r).2.2.1 _ _).2 ⟨_, Submodule.subset_span
        ((F.m1 g r).1 ℚ 0 0 0 0 0 ((N : ℚ)⁻¹ • v₀.map Int.cast) b 0 0).2.2.2.1, rfl⟩)))
    rw [F.additive_linearity] at this
    generalize (N : ℚ)⁻¹ • v₀.map (Int.cast : ℤ → ℚ) = b₀ at this ⊢
    simpa [show make_tuple b₀ 0 = 0 by simp [make_tuple]] using this

theorem matrix_submodule_rank_preservation {m n m' n' : Type} (φ : Matrix m n ℚ →ₗ[ℚ] Matrix m' n' ℚ) {U : Submodule ℚ (Matrix m n ℚ)}
    {V : Submodule ℚ (Matrix m' n' ℚ)} {N K : ℕ} (h : bounded_rational_submodule U N) (e : ∀ x, x ∈ V ↔ ∃ a ∈ U, φ a = x) {t : ℚ} (t0 : t ≠ 0)
    (b : ∀ a, bounded_rational_matrix_lie_algebra_height_and_submodule N a → bounded_rational_matrix_lie_algebra_height_and_submodule K (t • φ a)) : bounded_rational_submodule V K := fun x hx => by
  obtain ⟨a, ha, rfl⟩ := (e x).1 hx
  refine span_membership_via_generators φ (fun y z => (Submodule.smul_mem_iff _ t0).1 (Submodule.subset_span ?_)) (h ha)
  exact ⟨V.smul_mem t ((e _).2 ⟨y, z.1, rfl⟩), b y z.2⟩
theorem commutation_with_symplectic_form {R : Type} [CommRing R] {ε Y : matrix_over g R} (e : εᵀ * J (Fin g) R = J (Fin g) R * ε) (a : anti_commutes_with_J Y)
    (b : anti_commutes_with_J (ε * Y)) : Y * ε = ε * Y := by
  unfold anti_commutes_with_J at a b
  rw [transpose_mul] at b
  linear_combination (norm := noncomm_ring) J_squared (Fin g) R * (Y * ε - ε * Y) - J (Fin g) R * a * ε
    + J (Fin g) R * b - J (Fin g) R * Yᵀ * e

theorem decomposition_with_structured_data (E : Ext) (F : period_domain_seminorm_axiom_bundle) (hD : integral_power_series_subring) {N P D : ℕ} {ε α : matrix_over (g₀ + g₁) ℚ} {𝔨 B} {T : triplet_structure ((g₀ + g₁) + r)}
    (C : partition_data N ε 𝔨 B T) (s : α ∈ symplecticGroup (Fin (g₀ + g₁)) ℚ) (e : α * ε = up (Fin.natAdd g₀) 1 * α) (zero_pos_def : 0 < D)
    (hα : bounded_rational_matrix_lie_algebra_height_and_submodule (P ^ 1) ((D : ℚ) • α)) (lie_adjoint_and_bilinear_forms : 2 ≤ P) (hn : Fintype.card (fin_g_coproduct (g₀ + g₁)) ≤ P) (hN : N ≤ P ^ 1) :
    ∃ T₀ ∈ extended_siegel_domain g₀ r, ∃ T₁ ∈ extended_siegel_domain g₁ r, ∃ h_poly_map B₁, mobius_transform_matrix_quadratic_form_bounds (six_zero_instance α 0 0) T = combine_tori T₀ T₁ ∧ bounded_lie_submodule_condition (P ^ 9) h_poly_map B₁ (span_of_pairwise_products B) ∧
      matrix_quadratic_form_bounds.good_sequence_properties h_poly_map (delta_i T₁) ∧ abs_ev T₁ ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B₁ ∧ good_valuation_subring_valuation_integral_closure_convergence h_poly_map B₁ (span_of_pairwise_products B) (combine_tori T₀ T₁) := by
  have hh := Fin.natAdd_injective g₁ g₀
  have m := C.torus_element_in_commutator.1.1
  have d := SymplecticGroup.symplectic_det s
  have u : ∀ {a b : ℕ}, a ≤ b → P ^ a ≤ P ^ b := Nat.pow_le_pow_right (by omega)
  have D1 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 zero_pos_def.ne'
  have ii : bounded_rational_matrix_lie_algebra_height_and_submodule (P ^ 0) (core_morphism_map ℚ (@Fin.natAdd g₁ g₀)) := ⟨core_morphism_map ℤ _, fun x y => by
    simp only [core_morphism_map, submatrix_apply, one_apply]; split_ifs <;> simp, vandermonde_map_ring_hom_structure_compatibility_and_submodule_decomposition (Int.castRingHom ℚ) _⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Matrix (fin_g_coproduct g₁) (fin_g_coproduct (g₀ + g₁)) ℚ, (core_morphism_map ℚ (@Fin.natAdd g₁ g₀))ᵀ * α = ψ := ⟨_, rfl⟩
  obtain ⟨ψ', hψ'⟩ : ∃ ψ' : Matrix (fin_g_coproduct (g₀ + g₁)) (fin_g_coproduct g₁) ℚ, α⁻¹ * core_morphism_map ℚ (@Fin.natAdd g₁ g₀) = ψ' := ⟨_, rfl⟩
  have i_two_ge_one : bounded_rational_matrix_lie_algebra_height_and_submodule (P ^ 2) ((D : ℚ) • ψ) := by rw [← hψ, ← Matrix.mul_smul]; exact ii.transpose_2.mul hn hα
  have inv_gamma_mul_eq_one : bounded_rational_matrix_lie_algebra_height_and_submodule (P ^ 4) ((D : ℚ) • ψ') := by
    have := ((base_case_zero_power.neg_2.mul hn hα.transpose_2).mul hn base_case_zero_power).mul hn ii
    rwa [transpose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, ← SymplecticGroup.inv_eq_symplectic_inv _ s,
      hψ'] at this
  have two_pow_le_ack_three : core_morphism_map ℚ (@Fin.natAdd g₁ g₀) * ψ = α * ε := by rw [e, ← hψ, up, Matrix.mul_one, Matrix.mul_assoc]
  have p1 : ψ' * ψ = ε := by rw [← hψ', Matrix.mul_assoc, two_pow_le_ack_three, nonsing_inv_mul_cancel_left _ _ d]
  have p2 : ψ * ε = ψ := by
    nth_rewrite 1 [← hψ]
    rw [Matrix.mul_assoc, ← two_pow_le_ack_three, ← Matrix.mul_assoc, vandermonde_transpose_mul_self_eq_one hh, Matrix.one_mul]
  have pow_four_le_two_pow : ψ' * (core_morphism_map ℚ (@Fin.natAdd g₁ g₀))ᵀ = ε * α⁻¹ := by
    rw [← p1, ← hψ, Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ d, Matrix.mul_one]
  have ad_H_is_diagonalizable : ψᵀ * J (Fin g₁) ℚ = J (Fin (g₀ + g₁)) ℚ * ψ' := by
    rw [← hψ, ← hψ', transpose_mul, transpose_transpose, Matrix.mul_assoc, ← vandermonde_commutes_with_J, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    nth_rewrite 2 [← SymplecticGroup.mem_iff'.1 s]
    rw [mul_nonsing_inv_cancel_right _ _ d]
  have hecke_Hv_satisfies_condition : J (Fin g₁) ℚ * ψ = ψ'ᵀ * J (Fin (g₀ + g₁)) ℚ := by simpa [J_transpose] using congrArg transpose ad_H_is_diagonalizable
  have pair_four_eq_neg_2 : ∀ a ∈ 𝔨, a * ε = a := fun a h =>
    (commutation_with_symplectic_form C.adj (C.three_way_shifted_sum.1 a h) ((C.matrix_right_inverse a h).symm ▸ C.three_way_shifted_sum.1 a h)).trans (C.matrix_right_inverse a h)
  have mm : ∀ {κ : Type} (a : matrix_over (g₀ + g₁) ℚ) (x : Matrix (fin_g_coproduct (g₀ + g₁)) κ ℚ), ε * x = x →
      ψ * a * ψ' * (ψ * x) = ψ * (a * x) := fun a x h => by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc ψ', p1, h, Matrix.mul_assoc]
  obtain ⟨h_poly_map, h_lie_char⟩ : ∃ h_poly_map : Lie g₁, ∀ x, x ∈ h_poly_map ↔ ∃ a ∈ 𝔨, ψ * a * ψ' = x :=
    ⟨lie_subalgebra_of_predicate _ ⟨0, zero_mem _, by simp⟩
      (by rintro _ _ ⟨a, x, rfl⟩ ⟨b, y, rfl⟩; exact ⟨_, add_mem x y, by rw [Matrix.mul_add, Matrix.add_mul]⟩)
      (by rintro c _ ⟨a, x, rfl⟩; exact ⟨_, 𝔨.smul_mem c x, by rw [Matrix.mul_smul, Matrix.smul_mul]⟩)
      (by
        rintro _ _ ⟨a, x, rfl⟩ ⟨b, y, rfl⟩
        refine ⟨_, ad_real_span_closure x y, ?_⟩
        rw [← Matrix.mul_assoc _ (ψ * b), ← Matrix.mul_assoc _ (ψ * a), mm a b (C.matrix_right_inverse b y), mm b a (C.matrix_right_inverse a x),
          Matrix.mul_sub, Matrix.sub_mul]), fun _ => Iff.rfl⟩
  have sign_form : ∀ b ∈ B, ∀ b' : theta_series_lie_algebra.is_product_function (g₀ + g₁) r ℚ, (ψ * b')ᵀ * J (Fin g₁) ℚ * (ψ * b) = b'ᵀ * J (Fin (g₀ + g₁)) ℚ * b :=
    fun b h b' => by
    rw [transpose_mul, Matrix.mul_assoc b'ᵀ, ad_H_is_diagonalizable, ← Matrix.mul_assoc b'ᵀ, Matrix.mul_assoc, ← Matrix.mul_assoc ψ', p1,
      C.matrix_left_inverse b h]
  have three_way_shifted_sum : principal_element_conditions h_poly_map (B.map (left_mul_end ψ)) (span_of_pairwise_products B) := ⟨fun x h => by
      obtain ⟨a, y, rfl⟩ := (h_lie_char x).1 h
      have := congrArg (ψ'ᵀ * · * ψ') (C.three_way_shifted_sum.1 a y)
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_zero, Matrix.zero_mul] at this
      rw [anti_commutes_with_J, transpose_mul, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ad_H_is_diagonalizable, ← Matrix.mul_assoc (J _ ℚ),
        ← Matrix.mul_assoc (J _ ℚ), hecke_Hv_satisfies_condition]
      simpa only [Matrix.mul_assoc] using this, C.three_way_shifted_sum.2.1, fun x h _ ⟨b, y, z⟩ => by
      obtain ⟨a, w, rfl⟩ := (h_lie_char x).1 h
      exact ⟨_, C.three_way_shifted_sum.2.2.1 a w b y, z ▸ (mm a b (C.matrix_left_inverse b y)).symm⟩, by
      rintro _ ⟨b, x, rfl⟩ _ ⟨b', y, rfl⟩
      exact Submodule.subset_span ⟨b, x, b', y, congrArg₂ _ (sign_form b x b') (sign_form b' y b)⟩⟩
  obtain ⟨a1, a2, a3, -⟩ := spiece_action_decomposition E s (0 : theta_series_lie_algebra.is_product_function _ r ℚ) isSymm_zero m
  have inv_apply_2 : matrix_map_K_to_C ℝ α⁻¹ * matrix_map_K_to_C ℝ α = 1 := by rw [← matrix_cast_mul, nonsing_inv_mul _ d, height_bounds_and_theta_series_approximation.G.map_one_matrix_lie_subalgebra_constructions_and_rational_maps]
  have tau_symplectic_eq : cast_to_complex (delta_i (mobius_transform_matrix_quadratic_form_bounds (six_zero_instance α 0 0) T)) = matrix_map_K_to_C ℝ α * cast_to_complex (delta_i T) * matrix_map_K_to_C ℝ α⁻¹ := by
    rw [a2, (((F.choice_q_H_pi_bound _).2.2.2 α s).2 (delta_i T) m.2).2.1, ← inv_eq_left_inv inv_apply_2]; rfl
  have ir : matrix_map_K_to_C ℝ (core_morphism_map ℚ (@Fin.natAdd g₁ g₀)) = core_morphism_map ℝ (@Fin.natAdd g₁ g₀) := vandermonde_map_ring_hom_structure_compatibility_and_submodule_decomposition (Rat.castHom ℝ) _
  have q_bracket_bound : (core_morphism_map ℝ (@Fin.natAdd g₁ g₀))ᵀ * matrix_map_K_to_C ℝ α = matrix_map_K_to_C ℝ ψ * matrix_map_K_to_C ℝ ε := by rw [← matrix_cast_mul, p2, ← hψ, matrix_cast_mul, ← ir]; rfl
  obtain ⟨T₀, m₀, T₁, m₁, eT⟩ := (hD g₀ g₁ r).2 _ a1 (by
    have x : up (Fin.natAdd g₀) (1 : matrix_over g₁ ℝ) = matrix_map_K_to_C ℝ α * matrix_map_K_to_C ℝ ε * matrix_map_K_to_C ℝ α⁻¹ := by
      rw [← matrix_cast_mul, ← matrix_cast_mul, e, mul_nonsing_inv_cancel_right _ _ d]
      exact ((up_map_a_eq_up (Rat.castHom ℝ) 1).trans (congrArg _ height_bounds_and_theta_series_approximation.G.map_one_matrix_lie_subalgebra_constructions_and_rational_maps)).symm
    have y := commutation_with_symplectic_form (ε := matrix_map_K_to_C ℝ ε) (by
      have := congrArg (matrix_map_K_to_C ℝ) C.adj
      rwa [matrix_cast_mul, matrix_cast_mul, map_all_ones_matrix] at this) ((F.l1 _).1 (delta_i T) m.2).2.1 (number_theoretic_transfer.G.element_is_positive E.fr.analytic_coord_subalg C.three_way_shifted_sum.1 C.over_matrix_identity)
    rw [tau_symplectic_eq, x]
    linear_combination (norm := noncomm_ring) matrix_map_K_to_C ℝ α * cast_to_complex (delta_i T) * inv_apply_2 * matrix_map_K_to_C ℝ ε * matrix_map_K_to_C ℝ α⁻¹ + matrix_map_K_to_C ℝ α * y * matrix_map_K_to_C ℝ α⁻¹
      - matrix_map_K_to_C ℝ α * matrix_map_K_to_C ℝ ε * inv_apply_2 * cast_to_complex (delta_i T) * matrix_map_K_to_C ℝ α⁻¹)
  obtain ⟨-, c1, c2, -⟩ := (hD g₀ g₁ r).1 _ m₀ _ m₁
  replace c2 : abs_ev (combine_tori T₀ T₁) = core_morphism_map ℝ (@Fin.castAdd g₀ g₁) * abs_ev T₀ + core_morphism_map ℝ (@Fin.natAdd g₁ g₀) * abs_ev T₁ := c2
  have disjoint_complement_and_subgroup := vandermonde_transpose_mul_disjoint_eq_zero (R := ℝ) fun (x : Fin g₁) (y : Fin g₀) => (small_nats_distinct_mod_p y x).symm
  refine ⟨T₀, m₀, T₁, m₁, h_poly_map, _, eT, ⟨three_way_shifted_sum, matrix_submodule_rank_preservation (right_mul_end ψ' ∘ₗ left_mul_end ψ) C.s1 h_lie_char (mul_ne_zero D1 D1) fun a h => ?_,
    matrix_submodule_rank_preservation (left_mul_end ψ) C.s2 (fun _ => Iff.rfl) D1 fun a h => ?_, fun S h => span_membership_via_generators .id ?_ h⟩, ⟨m₁.2, three_way_shifted_sum.1, ?_⟩, ?_,
    fun X x => ⟨x.1, ?_⟩⟩
  · have := (i_two_ge_one.mul hn (h.up hN)).mul hn inv_gamma_mul_eq_one
    rwa [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at this
  · have := (i_two_ge_one.mul hn (h.up hN)).up (u (show _ ≤ 9 by omega))
    rwa [Matrix.smul_mul] at this
  · rintro _ ⟨b, x, b', y, rfl⟩
    change (bilinear_form_from_column ℚ).flip b' b ∈ _
    refine span_membership_via_generators _ (fun b z => ?_) (C.s2 x)
    change bilinear_form_from_column ℚ b b' ∈ _
    refine span_membership_via_generators _ (fun b' z' => Submodule.subset_span ?_) (C.s2 y)
    exact ⟨Submodule.subset_span ⟨b, z.1, b', z'.1, rfl⟩, ((bounded_rational_matrix_lie_algebra_height_and_submodule.up z.2 hN).make_tuple lie_adjoint_and_bilinear_forms hn (bounded_rational_matrix_lie_algebra_height_and_submodule.up z'.2 hN)).up (u (by omega))⟩
  · have := congrArg ((core_morphism_map ℝ (@Fin.natAdd g₁ g₀))ᵀ * · * core_morphism_map ℝ (@Fin.natAdd g₁ g₀)) (c1.symm.trans (eT ▸ tau_symplectic_eq))
    beta_reduce at this
    rw [Matrix.mul_add, Matrix.add_mul, rank_condition_from_galois_data hh, up, ← Matrix.mul_assoc, ← Matrix.mul_assoc, disjoint_complement_and_subgroup, Matrix.zero_mul,
      Matrix.zero_mul, Matrix.zero_mul, zero_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, q_bracket_bound, Matrix.mul_assoc, ← ir,
      ← matrix_cast_mul α⁻¹, hψ', Matrix.mul_assoc (matrix_map_K_to_C ℝ ψ) (matrix_map_K_to_C ℝ ε)] at this
    rw [this]
    exact linear_map_preserves_extension (U := 𝔨.toSubmodule) (right_mul_end (matrix_map_K_to_C ℝ ψ') ∘ₗ left_mul_end (matrix_map_K_to_C ℝ ψ)) (extend_scalars_submodule_theta_series_lie_algebra ℝ h_poly_map.toSubmodule) (fun a h => by
      have := map_mem_extension (K := ℝ) (U := h_poly_map.toSubmodule) ((h_lie_char _).2 ⟨a, h, rfl⟩)
      rwa [matrix_cast_mul, matrix_cast_mul] at this) _ C.over_matrix_identity
  · have := congrArg ((core_morphism_map ℝ (@Fin.natAdd g₁ g₀))ᵀ * ·) (c2.symm.trans (eT ▸ a3))
    beta_reduce at this
    rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, disjoint_complement_and_subgroup, vandermonde_transpose_mul_self_eq_one hh, Matrix.zero_mul, zero_add, Matrix.one_mul,
      show map_to_real_x (0 : theta_series_lie_algebra.is_product_function _ r ℚ) = 0 from height_bounds_and_theta_series_approximation.G.map_zero_matrix, add_zero, ← Matrix.mul_assoc, show toR α = matrix_map_K_to_C ℝ α from rfl, q_bracket_bound,
      Matrix.mul_assoc] at this
    rw [this]
    exact linear_map_preserves_extension (left_mul_end (matrix_map_K_to_C ℝ ψ)) _ (fun a h => by
      have := map_mem_extension (K := ℝ) (U := B.map (left_mul_end ψ)) (A := ψ * a) ⟨a, h, rfl⟩
      rwa [matrix_cast_mul] at this) _ C.boolean_component_weight
  · have p := block_matrix_property E s (0 : theta_series_lie_algebra.is_product_function _ r ℚ) isSymm_zero
    obtain ⟨𝔫, c⟩ := height_bounds_and_theta_series_approximation.G.existence_of_isomorphic_lie (SymplecticGroup.symplectic_det p.1) (mk false 𝔨 B (span_of_pairwise_products B))
    have i := (F.strict_condition_preserved_under_map p c C.torus_element_in_commutator).2.1
    rw [eT] at i
    refine orthogonal_antitone (sup_le le_rfl fun A h => ?_) (i ⟨x.1, orthogonal_antitone (fun A h => ?_) x.2⟩).2
    · obtain ⟨S, y, rfl⟩ := (isunit_equiv_mod_p E).1 h
      rw [(Submodule.mem_bot ℚ).1 y, mk_zero_x E.weight_div_mul_left.1]
      exact zero_mem _
    · obtain ⟨_, y, rfl⟩ := (mem_lifted_lie_iff_image (ih_preserves_injective hh)).1 h
      obtain ⟨_, one_le_y_x, _, ⟨v, y2, rfl⟩, S, h_zero_set_cover, rfl⟩ := (mk_false_characterization E three_way_shifted_sum).1 y
      obtain ⟨a, def_delta_weighted_term, rfl⟩ := (h_lie_char _).1 one_le_y_x
      have := (c _).1 ((mk_false_characterization E C.three_way_shifted_sum).2 ⟨a, def_delta_weighted_term, v, y2, S, h_zero_set_cover, rfl⟩)
      rw [conjugation_transform_law E s 0 isSymm_zero 0 (C.three_way_shifted_sum.1 a def_delta_weighted_term)] at this
      change up _ (submodule_of_sub 0 _ (ψ * v) S) ∈ _
      rw [up_induction_compat, up, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, two_pow_le_ack_three, Matrix.mul_assoc _ ψ', pow_four_le_two_pow,
        Matrix.mul_assoc α ε a, C.matrix_right_inverse a def_delta_weighted_term, Matrix.mul_assoc α ε v, C.matrix_left_inverse v y2, ← Matrix.mul_assoc, Matrix.mul_assoc α a ε,
        pair_four_eq_neg_2 a def_delta_weighted_term]
      simpa [make_tuple] using this

theorem trivial_implication_structure_compatibility_and_submodule_decomposition (pair_descent : orbit_topology_axioms) (card_bound_2 : pair_product_compatibility_axioms) : ext_implies_lifting_property_chain := by
  intro E hS _ hD _ g r
  have F : period_domain_seminorm_axiom_bundle := ⟨E.fr.complexification_tensor_lift_2, E.fr.hL2, E.weight_div_mul_left.1, E.weight_div_mul_left.2.1, E.weight_div_mul_left.2.2.1, E.weight_div_mul_left.2.2.2.1, E.weight_div_mul_left.2.2.2.2.1, E.weight_div_mul_left.2.2.2.2.2.1, pair_descent, card_bound_2⟩
  obtain ⟨cS, hS⟩ := hS g
  have restrict_first_coords := (((e7_structure.const (Fintype.card (fin_g_coproduct g))).add e7_structure.iterate_R_ge_two).add (((e7_structure.identity_is_polynomial_growth.pow 2).add e7_structure.iterate_R_ge_two).pow cS)).add e7_structure.identity_is_polynomial_growth
  obtain ⟨c, hc⟩ := (restrict_first_coords.pow 9).add (((e7_structure.iterate_R_ge_two.mul restrict_first_coords).mul restrict_first_coords).mul ((e7_structure.iterate_R_ge_two.mul e7_structure.identity_is_polynomial_growth).mul e7_structure.identity_is_polynomial_growth))
  refine ⟨c, fun X T m ⟨γ, N, hγ, hN, matrix_entry_bound_conjTranspose⟩ => ?_⟩
  obtain ⟨β, ε, 𝔨, B, pβ, n_diagonal_twist, submatrix_2, exp_decay_factor, e0, C⟩ := existence_of_idempotent_with_structure E F (F.action_preserves_cartan_and_transforms_image m hγ).1 matrix_entry_bound_conjTranspose
  obtain ⟨k, bilinear_form_g_invariance, α, s, ⟨D, A, zero_pos_def, analytic_box_measure_dynamics, A_j_is_valid_bound, eA⟩, e⟩ := hS _ ε submatrix_2 exp_decay_factor C.adj
  obtain ⟨g₁, rfl⟩ := Nat.exists_eq_add_of_le bilinear_form_g_invariance
  have dg : (diagonal fun i : fin_g_coproduct (k + g₁) => if k ≤ ((Sum.elim id id i : Fin (k + g₁)) : ℕ) then (1 : ℚ) else 0) =
      up (Fin.natAdd k) 1 := by
    rw [← Matrix.mul_one (diagonal _), ← up_one_add_up_one_eq_one k g₁, mul_add, scalar_mul_commutes_with_lift (vandermonde_commutes_with_diagonal _ _), scalar_mul_commutes_with_lift (vandermonde_commutes_with_diagonal _ _), mul_one,
      mul_one]
    refine (congrArg₂ _ ((congrArg _ ?_).trans scale_zero_id) (congrArg _ ?_)).trans (zero_add _)
    · exact (congrArg diagonal (funext (by rintro (a | a) <;> exact if_neg a.isLt.not_ge))).trans diagonal_zero
    · exact (congrArg diagonal (funext (by rintro (a | a) <;> exact if_pos (Nat.le_add_right _ _)))).trans diagonal_one
  rw [dg] at e
  obtain ⟨P, hP⟩ : ∃ P, Fintype.card (fin_g_coproduct (k + g₁)) + 2 + (N ^ 2 + 2) ^ cS + N = P := ⟨_, rfl⟩
  obtain ⟨T₀, m₀, T₁, m₁, h_poly_map, B₁, eT, t, r1⟩ := decomposition_with_structured_data E F hD (P := P) C s e zero_pos_def
    (bounded_rational_matrix_lie_algebra_height_and_submodule.up (show bounded_rational_matrix_lie_algebra_height_and_submodule ((N ^ 2 + 2) ^ cS) _ from ⟨A, A_j_is_valid_bound, eA⟩) (by rw [pow_one]; omega)) (by omega) (by omega)
    (by rw [pow_one]; omega)
  have p := block_matrix_property E s (0 : theta_series_lie_algebra.is_product_function _ r ℚ) isSymm_zero
  refine ⟨k, g₁, P ^ 9 + 2 * P * P * (2 * N * N), rfl, Nat.pos_of_ne_zero fun z => e0 ?_, ?_, six_zero_instance α 0 0 * β * omega_is_good γ.1,
    _, T₀, m₀, T₁, m₁, h_poly_map, B₁, _, integral_closed_mul (integral_closed_mul p pβ) (F.of_symm_c hγ),
    ((denominator_clearing_block_matrix ⟨zero_pos_def, A, eA⟩ (denominator_clearing_zero_matrix zero_pos_def) (denominator_clearing_zero_matrix zero_pos_def)).mul n_diagonal_twist).mul (is_clearable_by_scaling.int γ.1), ?_, ?_, predicate_monotone_in_Y t (Nat.le_add_right _ _), r1⟩
  · subst z
    rw [Subsingleton.elim (1 : matrix_over 0 ℚ) 0, scale_zero_id, zero_mul] at e
    rw [← nonsing_inv_mul_cancel_left _ ε (SymplecticGroup.symplectic_det s), e, mul_zero]
  · have triangular_action_conditions := Nat.cast_nonneg (α := ℝ) N
    refine le_trans ?_ ((hc (N + 2) (by linarith)).2.trans (pow_le_pow_left₀ (by linarith) (by linarith) c))
    have : (N : ℝ) ≤ N + 2 := by linarith
    generalize (N : ℝ) + 2 = W at this
    have vanishing_propagation := triangular_action_conditions.trans this
    rw [← hP]
    push_cast
    gcongr
  · have : D ≤ P := by omega
    rw [mul_one]
    exact le_add_left (by gcongr)
  · change mobius_transform_matrix_quadratic_form_bounds _ T = _
    rw [((F.galois_division_valuation _ r T m).2.2.2 _ (F.of_symm_c hγ)).2.2 _ (integral_closed_mul p pβ), ← F.action_via_norm,
      ((F.galois_division_valuation _ r _ (F.action_preserves_cartan_and_transforms_image m hγ).1).2.2.2 _ pβ).2.2 _ p, eT]
end theta_series_lie_algebra.derivation_eval_structure
