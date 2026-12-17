import Proofs.p_adic_integral_conditions

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.A
open Matrix data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L
variable {D : data_bundle_almost_complex_lattice_automorphic} {p : ℕ} {U : nat_le_mul_class D.n}
theorem componentwise_membership_implies_global {v : vec_2 D.n (contraction_like_map p)} (h : ∀ q : primes_neq_p p, (fun i => v i q) ∈ weighted_l1_ball ℚ_[q.1.1] U) : v ∈ span_of_rational_lattice p U := by
  obtain ⟨f, hf⟩ := LinearMap.exists_leftInverse_of_injective U.subtype U.ker_subtype
  have k : ∀ x, LinearMap.toMatrix' (U.subtype ∘ₗ f) *ᵥ x = f x := fun x => LinearMap.toMatrix'_mulVec _ x
  generalize LinearMap.toMatrix' (U.subtype ∘ₗ f) = π at k
  have e : semiconj_map p π *ᵥ v = v := funext fun i => funext fun q => by
    have := submodule_span_extension (W := ⊥) (π.map Rat.cast - 1) (fun x m => by
      rw [sub_mulVec, adjoin_map_compatibility, one_mulVec, k, show f x = ⟨x, m⟩ from LinearMap.congr_fun hf ⟨x, m⟩, sub_self]
      exact zero_mem _) _ (h q)
    rw [Submodule.mem_bot, sub_mulVec, one_mulVec, sub_eq_zero] at this
    exact congrFun ((matrix_vec_mul_componentwise q (semiconj_map p π) v).trans this) i
  rw [← e, show semiconj_map p π *ᵥ v = ∑ j, v j • combined_param p (π *ᵥ Pi.single j 1) from funext fun i => by
    simp only [mulVec_single_one, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact (dotProduct_comm _ _).trans rfl]
  exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, Set.mem_of_eq_of_mem (k _) (f _).2, rfl⟩)
theorem adjoint_action_preserves_set {F : Type} [Field F] [CharZero F] (h : D.Sub U) {x : vec_2 D.n F} (m : x ∈ weighted_l1_ball F U) : ∀ y ∈ weighted_l1_ball F U, ad D.L F x *ᵥ y ∈ weighted_l1_ball F U :=
  submodule_span_extension _ fun y u => ad_antisymmetric_simultaneous_diagonalization_lie (L := D.L) x _ ▸ neg_mem (submodule_span_extension _ (fun z v => by rw [ad_of_coe_eq_map_coe, adjoin_map_compatibility]; exact coe_mem_span (h y u z v)) x m)
theorem matrix_power_preserves_submodule_idempotent_eigenvalue_bounds {n : ℕ} {F : Type} [Field F] {A : sq_matrix n F} {W : Submodule F (vec_2 n F)} (h : ∀ x ∈ W, A *ᵥ x ∈ W) (k : ℕ) :
    ∀ x ∈ W, A ^ k *ᵥ x ∈ W := adjoin_element_preserves_invariant_subspace h (pow_mem (Algebra.self_mem_adjoin_singleton F A) k)
theorem drop_prefix_x (grp : ring_structure_axiom) (property_downward : joint_property_prop) (wr : central_element_fixed_point) (top_level_sigma_equals_base : lie_element_in_adjoin_property) (membership_in_W_from_valuation : submodule_stability_property) (keep : closure_under_operation_property_p_adic_valuation_galois_2) (to_function : ring_homomorphism_properties) (h_eigen_cond : expressible_by_small_shifted_circuit.unit_eigenvalue_condition) : main_structural_property :=
    fun D C g ite_choice => by
  obtain ⟨c1, -, grp⟩ := grp D C g ite_choice
  obtain ⟨c2, -, property_downward⟩ := property_downward D C g ite_choice
  refine ⟨c1 + c2 + 3, by omega, fun p hp e eg hc r₀ U t y u γ θ N a 𝔱 x δ f pr h2 ne gen mk lie_subalgebra_from_embedding cg t_is_divisible_by_p coefficient_true_branch preserves_mem mt tγ f_i_nonzero h_val_ext h_delta_eq
    ⟨m, θ', m0, h_closure_ops, theta_equiv⟩ => ?_⟩
  obtain ⟨h_main_conjunction, G2, -, form_preservation_diophantine, -⟩ := grp p e eg (by omega)
  obtain ⟨h_floor_bounds, J_fast_growing_bounds_algebraic⟩ := property_downward p e eg (by omega)
  have h3 : 3 < p := by omega
  have I := (h_main_conjunction e.good_p_adic_elements (.inl (.inr rfl))).2
  have property_N := fun g (m : g ∈ transfer_structure_congruence D p) => (J_fast_growing_bounds_algebraic g m).1
  obtain ⟨γ', h_orthogonal_levels_3, l'⟩ := form_preservation_diophantine _ _ _ mk
  obtain rfl : γ = γ' := prime_gt_three_implies_equal hp.out h3 fun M l => equiv_iff_valuation.2 fun q =>
    (equiv_iff_valuation.1 (lie_subalgebra_from_embedding M l.1 l.2.2) q).symm.trans (equiv_iff_valuation.1 (l' M l.1 l.2.2) q)
  have opaque_satisfies_relation_at_tau := commutes_with_span gen.1.2.2 fun a h => adjoint_pair_vanishing_symmetry (gen.2.2.1 a h)
  have commute_semiconj_map : Commute γ (semiconj_map p θ) := galois_commutes_with_reduced_adjoin coefficient_true_branch.2.1 (property_N _ h_orthogonal_levels_3.1) (divisibility_implies_fixed_point_mod_p hp.out h3 lie_subalgebra_from_embedding (to_function D C _ y u mk t opaque_satisfies_relation_at_tau))
  have r := K.right_inverse_in_units_set h3 preserves_mem.1
  have l := K.left_inverse_in_units_set h3 preserves_mem.1
  have inverse_map_roundtrip := (K.inverse_in_level_set h3 preserves_mem).1
  let φ := matrix_conjugate r l
  have h_quotient_injective_2 : Function.Injective φ := fun z z' h => ((property_N a preserves_mem.1).1.mul_left_cancel ((property_N _ inverse_map_roundtrip).1.mul_right_cancel h))
  have ta : ∀ g, bounded_growth_subalgebra a 𝔱 g ↔ ∀ q, ∀ z ∈ 𝔱, ev_injective_second q (φ g) *ᵥ cast_vec_to_field _ z = cast_vec_to_field _ z := fun g =>
    ⟨fun h q z m => matrix_eq_iff_componentwise.1 ((mulVec_mulVec _ _ _).symm.trans (h z m)) q,
      fun h z m => (mulVec_mulVec _ _ _).trans (matrix_eq_iff_componentwise.2 fun q => h q z m)⟩
  have alg_hom_map : ∀ α g, semiconj_map p α * a = a * g → φ g = semiconj_map p α := fun α g h => (congrArg (· * a⁻¹) h.symm).trans (by
    rw [mul_assoc, r, mul_one])
  have log_cubed_bound_fn : ∀ g ∈ transfer_structure_congruence D p, φ g ∈ transfer_structure_congruence D p := fun g m => K.target_set_mul_closed (K.target_set_mul_closed preserves_mem.1 m) inverse_map_roundtrip
  have φv : ∀ q g v, ev_injective_second q g *ᵥ ev_injective_second q a⁻¹ *ᵥ v = ev_injective_second q a⁻¹ *ᵥ ev_injective_second q (φ g) *ᵥ v := fun q g v => by
    rw [mulVec_mulVec, mulVec_mulVec, ← map_mul, ← map_mul, show φ g = a * g * a⁻¹ from rfl, ← mul_assoc, ← mul_assoc, l, one_mul]
  have lv : ∀ q v, ev_injective_second q a⁻¹ *ᵥ ev_injective_second q a *ᵥ v = v := fun q v => by rw [mulVec_mulVec, ← map_mul, l, map_one, one_mulVec]
  obtain ⟨q₀, rfl⟩ : ∃ q₀ : primes_neq_p p, q₀.1.1 = r₀ := ⟨⟨⟨r₀, pr⟩, ne⟩, rfl⟩
  obtain ⟨i, -, hi⟩ := coefficient_true_branch.pair_height_add h_eigen_cond gen.1.1 opaque_satisfies_relation_at_tau m0 (A := ev_injective_second q₀ γ ^ f) ((commute_semiconj_map.map (ev_injective_second q₀)).pow_left f)
  have h_witt_ideal := h_val_ext.mul (h_closure_ops.pow i)
  have h_rho_3 : φ (γ ^ f * semiconj_map p θ ^ (m * i)) = semiconj_map p (δ * θ' ^ i) := by
    rw [map_mul, pow_mul, map_pow φ _ i, alg_hom_map _ _ h_delta_eq, alg_hom_map _ _ theta_equiv, map_preserves_multiplication_p_adic_valuation_galois_2, map_pow_eq_pow_p_adic_valuation_galois_2_3]
  generalize δ * θ' ^ i = ρ at h_witt_ideal h_rho_3
  have fx : ∀ k, 0 < k → ∀ z, ρ ^ k *ᵥ z = z → ad D.L _ (cast_vec_to_field _ (cast_vec_int_to_rat t)) *ᵥ ev_injective_second q₀ a⁻¹ *ᵥ cast_vec_to_field _ z = 0 ∧
      ev_injective_second q₀ γ *ᵥ ev_injective_second q₀ a⁻¹ *ᵥ cast_vec_to_field _ z = ev_injective_second q₀ a⁻¹ *ᵥ cast_vec_to_field _ z := fun k kappa_injective z h => (hi k kappa_injective _ (by
    have := φv q₀ ((γ ^ f * semiconj_map p θ ^ (m * i)) ^ k) (cast_vec_to_field _ z)
    rw [map_pow φ, h_rho_3, ← map_pow_eq_pow_p_adic_valuation_galois_2_3 ρ, matrix_eq_iff_componentwise.1 ((map_smul_compat_p_adic_valuation_galois_2 _ z).trans (congrArg _ h)) q₀, map_pow, map_mul, map_pow, map_pow] at this
    exact this)).imp_right fun w => matrix_power_fixpoint h2 (mul_pos f_i_nonzero kappa_injective) (congruent_mod_integer_matrix_subring lie_subalgebra_from_embedding q₀ cg) (by rwa [pow_mul])
  have reg : ∀ k, 0 < k → ∀ z, ρ ^ k *ᵥ z = z → z ∈ 𝔱 := fun k kappa_injective z h => (mt.2 z).2 fun w v => by
    have s := fx k kappa_injective w ((h_witt_ideal.pow k).2.2 w v)
    have := ad_ker_pairing_zero q₀ lie_subalgebra_from_embedding t_is_divisible_by_p s.1 (fx k kappa_injective z h).1 s.2 (fx k kappa_injective z h).2
    rw [← parabolic_automorphism_structure.commutator_x (lie_condition_preserved_under_eval (property_N _ inverse_map_roundtrip) q₀).2, ad_of_coe_eq_map_coe, adjoin_map_compatibility, ← mulVec_zero (ev_injective_second q₀ a⁻¹), ← coe_zero_p_adic_valuation_galois_2] at this
    exact coe_injective_p_adic_valuation_galois_2 (mulVec_injective_of_isUnit (lie_condition_preserved_under_eval (property_N _ inverse_map_roundtrip) q₀).1 this)
  obtain ⟨t₀, m₀, top_level_sigma_equals_base⟩ := top_level_sigma_equals_base D 𝔱 x mt
  have proj_omega_action := fun g (m : g ∈ transfer_structure_congruence D p) (h : bounded_growth_subalgebra a 𝔱 g) q => top_level_sigma_equals_base _ _ (lie_condition_preserved_under_eval (property_N _ (log_cubed_bound_fn g m)) q) ((ta g).1 h q)
  have cm : ∀ g ∈ transfer_structure_congruence D p, ∀ g' ∈ transfer_structure_congruence D p, bounded_growth_subalgebra a 𝔱 g → bounded_growth_subalgebra a 𝔱 g' → g * g' = g' * g := fun g m g' m' h h' => h_quotient_injective_2 (ev_eq_implies_f_eq_f fun q => by
    rw [map_mul, map_mul, map_mul, map_mul]
    exact Algebra.commute_of_mem_adjoin_singleton_of_commute (proj_omega_action g' m' h' q)
      (Algebra.commute_of_mem_adjoin_singleton_of_commute (proj_omega_action g m h q) (Commute.refl _)).symm)
  have amf_construction : ∀ g ∈ transfer_structure_congruence D p, bounded_growth_subalgebra a 𝔱 g → g *ᵥ combined_param p (cast_vec_int_to_rat t) = combined_param p (cast_vec_int_to_rat t) := fun g m h => matrix_eq_iff_componentwise.2 fun q =>
    coefficient_true_branch.span_implies (lie_condition_preserved_under_eval (property_N g m) q) m0 (by
      have := congrArg (ev_injective_second q) (cm g m _ (mem_set_pow_closed (K.alpha_construction_in_target_set coefficient_true_branch.1) _) h ((ta _).2 fun q z v => by
        rw [alg_hom_map _ _ theta_equiv]; exact (adjoin_map_compatibility _ z).trans (congrArg _ (h_closure_ops.2.2 z v))))
      rwa [map_mul, map_mul, map_pow] at this)
  have unit_l_adic_element : ∀ q, ∀ z ∈ 𝔱, ev_injective_second q a⁻¹ *ᵥ cast_vec_to_field _ z ∈ weighted_l1_ball _ U := fun q z v => by
    rw [← inv_eq_right_inv (A := ev_injective_second q a) (B := ev_injective_second q a⁻¹) (by rw [← map_mul, r, map_one])]
    refine membership_in_W_from_valuation D U y 𝔱 x ρ gen.1 gen.2.2.2.2 mt h_witt_ideal reg _ _ (ev_injective_second q (γ ^ f * semiconj_map p θ ^ (m * i))) (lie_condition_preserved_under_eval (property_N a preserves_mem.1) q) ?_
      (fun z v => ?_) z v
    · rw [← map_mul, show ρ.map Rat.cast = ev_injective_second q (semiconj_map p ρ) from rfl, ← map_mul, ← h_rho_3, show φ _ = a * _ * a⁻¹ from rfl, mul_assoc, l,
        mul_one]
    · rw [map_mul, map_pow, map_pow, ← mulVec_mulVec, exists_power_fixing (show ev_injective_second q (semiconj_map p θ) *ᵥ cast_vec_to_field _ z = cast_vec_to_field _ z from (adjoin_map_compatibility θ z).trans
        (congrArg _ (pow_one θ ▸ ((coefficient_true_branch.2.2 1 one_pos).2 z).2 (gen.2.2.1 z v))))]
      exact matrix_power_preserves_submodule_idempotent_eigenvalue_bounds (galois_action_preserves_subspace (keep D C _ y u U mk gen.1) lie_subalgebra_from_embedding q) f _ (coe_mem_span v)
  refine ⟨⟨preserves_mem, ⟨x, mt⟩, fun g n => ⟨⟨fun h => (ta g).2 fun q => (wr D 𝔱 x mt).1 ρ h_witt_ideal reg _ _
    (h_floor_bounds _ ((I _ ((I _ (approximation_subgroup_membership_from_level3 preserves_mem)).2.2 g n)).2.2 _ (approximation_subgroup_membership_from_level3 (K.inverse_in_level_set h3 preserves_mem))) q) ?_, fun h => ⟨cm g (G2 n) γ h_orthogonal_levels_3.1 h tγ,
      galois_commutes_with_reduced_adjoin coefficient_true_branch.2.1 (property_N g (G2 n)) (amf_construction g (G2 n) h)⟩⟩, fun g' m' => cm g (G2 n) g' (G2 m')⟩⟩,
    fun z v => componentwise_membership_implies_global fun q => matrix_vec_mul_componentwise q _ _ ▸ unit_l_adic_element q z v, fun g m h => ⟨amf_construction g (G2 m) h, fun z v => componentwise_membership_implies_global fun q => ?_⟩⟩
  · have := (((Commute.pow_right h.1 f).mul_right (Commute.pow_right h.2 (m * i))).map φ).map (ev_injective_second q)
    rwa [h_rho_3] at this
  rw [matrix_vec_mul_componentwise, ← lv q fun i => combined_param p z i q, φv]
  exact adjoin_element_preserves_invariant_subspace (W := (weighted_l1_ball _ U).comap (ev_injective_second q a⁻¹).mulVecLin) (fun x w => show ev_injective_second q a⁻¹ *ᵥ _ ∈ weighted_l1_ball _ U by
    rw [parabolic_automorphism_structure.commutator_x (lie_condition_preserved_under_eval (property_N _ inverse_map_roundtrip) q).2]; exact adjoint_action_preserves_set gen.1.2.1 (unit_l_adic_element q t₀ m₀) _ w) (proj_omega_action g (G2 m) h q) _
      (show ev_injective_second q a⁻¹ *ᵥ _ ∈ weighted_l1_ball _ U by rw [lv]; exact coe_mem_span v)

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.A
