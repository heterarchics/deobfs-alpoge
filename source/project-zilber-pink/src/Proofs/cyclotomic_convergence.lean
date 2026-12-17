import Proofs.galois_eigenvalue_conditions

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.p_adic_galois_framework.A
open Matrix Complex PadicInt
open frobenius_lift_framework (rule_entry)

theorem cyclotomic_convergence_result (stratified_image_dimension_bound : is_p_adic_int_cond) (tor : H.existence_x) (char_p_of : expressible_by_small_shifted_circuit.existence_of_coprime_valuation) (good : expressible_by_small_shifted_circuit.base_data_existence_prop) (opaque_long_chain_implication : exists_axiomatic_p_adic_lfun) (final_classification : base_axioms) (co_exp_ad_eq_xi : period_axiom) (S : zeta_measure_structure)
    (cyc : G.good_condition_definition_galois_eigenvalue_conditions S) (h_uniform_liftability : filtration_structure_module_map_teichmuller_2.uniform_liftability S) (con : stability_implies_membership S) : specialization_condition_p_adic_galois_framework S := fun D ite_choice y k opaque_X_property_from_group_data r height_zero_real => by
  obtain ⟨g, c, ζ, z, h_uniform_liftability⟩ := h_uniform_liftability D ite_choice
  obtain ⟨c', ζ', z', con⟩ := con D ite_choice
  obtain ⟨K', c'', _, c0, cyc⟩ := cyc D ite_choice g.𝔱 _ ⟨g.tower_one_lower_bound.1, fun b => (g.tower_one_lower_bound.2.1 b).trans
    (forall₂_congr fun a _ => by rw [L.ad_antisymmetric_simultaneous_diagonalization_lie, neg_eq_zero])⟩
  have le : D.minimal_sub_object D.y₀ ≤ g.𝔱 := sInf_le g.tower_one_lower_bound.1.2
  have cm : D.matrix_entrywise_bounded_analytic D.y₀ := ⟨g.tower_one_lower_bound.1.1, Submodule.span_eq_bot.2 (by
    rintro _ ⟨a, ha, b, hb, rfl⟩; exact (g.tower_one_lower_bound.2.1 a).1 (le ha) b (le hb))⟩
  obtain ⟨K₁, -, vanishing_set_function_family, -, hK₁, -⟩ := tor D _ cm
  obtain ⟨K, _, def_index_map, h_k_le⟩ : ∃ K : Top.filtration_structure_filtration_weight_decomposition, FiniteDimensional ℚ K ∧ K₁ ≤ K ∧ K' ≤ K := ⟨K₁ ⊔ K', inferInstance, le_sup_left, le_sup_right⟩
  have hK := fun i j => And.imp (@def_index_map _) (@def_index_map _) (hK₁ i j)
  obtain ⟨k₀, h₀, -⟩ := (good D (S.C D)).2 _ cm
  obtain ⟨N, triangular_action_conditions, h_mu_property⟩ := (good D (S.C D)).1 k y opaque_X_property_from_group_data
  haveI := opaque_X_property_from_group_data.2.1; haveI := h₀.2.1
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {ζ, ζ'}) :=
    IntermediateField.finiteDimensional_adjoin (by rintro _ (rfl | rfl); exacts [z.isIntegral, z'.isIntegral])
  obtain ⟨p, v, nd, one, fx⟩ := char_p_of (k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'}) _ 1 (r * N * (c + c' + c'' + 2).factorial)
    inferInstance le_rfl (fun _ _ => rfl) (by positivity)
  haveI hp : Fact p.Prime := ⟨v.hp.1⟩
  have tower_one_lower_bound : c + c' + c'' + 2 < p := not_le.1 fun h => nd (((Nat.Prime.dvd_factorial hp.out).2 h).mul_left _)
  have lifting_with_ring_hom : ∀ a ∈ ({ζ, ζ'} : Set ℂ), a ∈ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'} := fun a h =>
    (le_sup_right : _ ≤ k ⊔ k₀ ⊔ K ⊔ _) (IntermediateField.subset_adjoin _ _ h)
  have l1 : k ≤ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'} := le_sup_of_le_left (le_sup_of_le_left le_sup_left)
  have choice_q_H_pi_bound : k₀ ≤ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'} := le_sup_of_le_left (le_sup_of_le_left le_sup_right)
  have m_divisible_by_three : K ≤ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'} := le_sup_of_le_left le_sup_right
  obtain ⟨e, rfl, eg⟩ := h_uniform_liftability p v (by omega) one.1 (fx _ (lifting_with_ring_hom _ (.inl rfl)))
  obtain ⟨u, matrix_of_pair_index, extended_dimension_count⟩ := final_classification.1 p e.toLoc
  have nat_poly_bound_growth_bound_predicates : product_dimension_structure u e.w := fun x => by rw [matrix_of_pair_index]; exact e.valuation_power_set_bound x
  have t_is_divisible_by_p : ∀ a ∈ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'}, a ∈ u.j.range := fun a ha =>
    height_range_card stratified_image_dimension_bound u (by omega) (by rw [matrix_of_pair_index]; exact one.2 a ha)
  have lift_affine_point : ∀ a ∈ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'}, a ∈ u.K := fun a ha => by
    obtain ⟨b, rfl⟩ := t_is_divisible_by_p a ha; exact (u.hj b).1
  obtain ⟨good_parameters_condition, property_embedding_monotone_in_R⟩ := opaque_long_chain_implication p D.n (by omega)
  obtain ⟨θ, t, -⟩ := (co_exp_ad_eq_xi D (S.C D) p good_parameters_condition property_embedding_monotone_in_R).1 u y ⟨opaque_X_property_from_group_data.1, lift_affine_point _ (l1 opaque_X_property_from_group_data.2.2.1), fun i j => lift_affine_point _ (l1 (opaque_X_property_from_group_data.2.2.2 i j))⟩
  obtain ⟨lattice_height_bound, t₀, -⟩ := (co_exp_ad_eq_xi D (S.C D) p good_parameters_condition property_embedding_monotone_in_R).1 u _ ⟨h₀.1, lift_affine_point _ (choice_q_H_pi_bound h₀.2.2.1), fun i j => lift_affine_point _ (choice_q_H_pi_bound (h₀.2.2.2 i j))⟩
  obtain ⟨ε, cyc⟩ : ∃ ε : ℤˣ, ∀ σ ∈ u.G ∅, ∀ (z : ℤ_[p]ˣ) (a : sq_matrix D.n ℤ_[p]), acts_as_p_power_frobenius σ z → structure_special_element_closure_congruence (S.C D) σ D.y₀ D.y₀ a → (pos_sqrt_matrix a).map u.j =
      1 + (u.j z.1.1 ^ ε.1 - 1) • D.filter_add_step D.y₀ + (u.j z.1.1 ^ (-ε.1) - 1) • D.pm D.y₀ := ⟨-1, fun σ h z a c m => by
    simpa using cyc p u (Nat.not_dvd_of_pos_of_lt c0 (by omega)) (matrix_of_pair_index ▸ one.mono (h_k_le.trans m_divisible_by_three)) σ h z a c m⟩
  have e₀ : lattice_height_bound = (-ε) • I • unit_conjugate D.y₀ := by
    obtain ⟨-, ρ, mk, ad_scaling_real_extended, a⟩ := t₀
    obtain ⟨p1, p2, two_pow_le_ack_three, pow_four_le_two_pow, ad_H_is_diagonalizable⟩ := existence_of_commuting_projection h₀.1
    have f := fun σ h => cyc σ h _ _ (cyclotomic_character_satisfies_relation σ) (mk σ h)
    have m1 := fun i j => t_is_divisible_by_p _ (m_divisible_by_three (hK i j).1)
    have double_poly_map := fun i j => t_is_divisible_by_p _ (m_divisible_by_three (hK i j).2)
    have w_of_EE_identity := wt property_embedding_monotone_in_R u ad_scaling_real_extended _ ε m1 fun σ h => by simp only [f σ h, mul_add, mul_smul_comm, p1, p2, mul_one]; module
    have w_of_WEx_identity := wt property_embedding_monotone_in_R u ad_scaling_real_extended _ (-ε) double_poly_map fun σ h => by simp only [f σ h, mul_add, mul_smul_comm, two_pow_le_ack_three, pow_four_le_two_pow, mul_one]; module
    have W_cubed_zero := wt property_embedding_monotone_in_R u ad_scaling_real_extended (1 - D.filter_add_step D.y₀ - D.pm D.y₀) 0 (fun i j => sub_mem (sub_mem (by
      rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]) (m1 i j)) (double_poly_map i j)) fun σ h => by
        simp only [f σ h, mul_add, mul_smul_comm, sub_mul, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow, mul_one, one_mul, zpow_zero]; module
    apply L.ad_L_injective_char_zero (connectedComponentIn_subset _ _ h₀.1)
    rw [← a, Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ, L.ad_smul_linear_bilinear_symplectic_bounds, L.ad_smul_linear_bilinear_symplectic_bounds]
    rw [sub_mul, sub_mul, one_mul, w_of_EE_identity, w_of_WEx_identity] at W_cubed_zero
    show _ = _ • I • D.embed_right_real D.y₀
    rw [← ad_H_is_diagonalizable]; push_cast at W_cubed_zero ⊢
    linear_combination (norm := module) W_cubed_zero
  obtain ⟨-, h, -, ⟨i, ch, -⟩, -⟩ := e.M_of.gamma_component_divisibility.2
  refine ⟨p, hp, u.j, θ, -ε, fun d => nd ((d.mul_right _).mul_right _), fun Q q => ?_, fun k' Q f v => ?_⟩
  · rw [← e₀]
    exact con p u e.w good_parameters_condition Q _ y lattice_height_bound θ (by omega) (by rw [matrix_of_pair_index]; exact one.1) (t_is_divisible_by_p _ (lifting_with_ring_hom _ (.inr rfl))) nat_poly_bound_growth_bound_predicates property_embedding_monotone_in_R q ⟨i, ch⟩
      (valuation_implies nat_poly_bound_growth_bound_predicates (by rw [matrix_of_pair_index]; exact h_mu_property p _ (fun d => nd ((d.mul_left _).mul_right _)) ⟨one.1, fun a h => one.2 a (l1 h)⟩)) t₀ t
  · obtain ⟨-, ρ, mk, ad_scaling_real_extended, a⟩ := t
    obtain ⟨x, x1, c0_prime_bound⟩ := filtration_structure_module_map_teichmuller_2.fixed_element_in_adjoin k'
    have s : u.G {x} ⊆ u.G ∅ := fun σ h => ⟨h.1, h.2.1, fun _ h => absurd h (Finset.notMem_empty _)⟩
    rw [← a]
    exact property_embedding_monotone_in_R.loc u {x} ρ Q ⟨integrality_transfer_through_injective_map u x1, ad_scaling_real_extended.2.1, fun σ h τ h' => ad_scaling_real_extended.2.2.1 σ (s h) τ (s h'), fun η h =>
      let ⟨b, bound_iterated, k_leq_R_bound⟩ := ad_scaling_real_extended.2.2.2 η h; ⟨b, bound_iterated, fun σ h => k_leq_R_bound σ (s h)⟩⟩
      fun σ h => v σ _ (c0_prime_bound σ (h.2.2 x (Finset.mem_singleton_self _))) (mk σ (s h))

end almost_complex_lattice_automorphic.p_adic_galois_framework.A
