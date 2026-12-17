import Proofs.kappa_embedding_commutes

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integrality_spectral.form_preservation_diophantine
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.E.p_adic_complete_regular Module Filter NumberField
open frobenius_lift_framework (rule_entry map_int_to_rat is_clearable_by_scaling OpSubgroupStructure)
open E (vector_field_and_frame_conditions theta_linear_map transfer_relation_at_N arc_relation_property)
open lie_adjugation_intertwining hiding transcendental_witness field_data weight_data_structure_analytic_structural_axioms
open weight_decomposition_proximity (transcendental_witness theta_function_properties_trace_identities_and_valuation_bounds)
open matrix_determinant_diophantine_approximation (map_ofReal_formula)
open A (ball_norm_equivalence contraction_matrix_vector_bound unit_iff_two_sided_inverse_norm_one lift_matrix_invariance mem_ad_stabilizer_iff mem_proj_second_iff norm_sub_le_max norm_add_le_of_norm_le)
open B (fixing_subgroup_membership product_sum_eval)
variable {l : ℕ} [Fact l.Prime] {D : data_bundle_almost_complex_lattice_automorphic} {𝔱 V : nat_le_mul_class D.n} {N d : ℕ} {z : vec_2 D.n ℤ} {f : Polynomial ℤ}

theorem p_adic_norm_of_coprime_nat (h : ¬ l ∣ N) : ‖(N : ℚ_[l])‖ = 1 := Padic.norm_natCast_eq_one_iff.2 ((Fact.out : l.Prime).coprime_iff_not_dvd.2 h)
theorem unit_l_adic_element (h : kernel_structure_data_valuation_integrality_spectral D 𝔱 N z f d) (n : ¬ l ∣ d) : flow_relation D.L (option_elim_nat (cast_vec_int_to_rat z) : vec_2 D.n ℚ_[l]) := by
  refine ⟨(pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by simpa [option_elim_nat, cast_vec_int_to_rat] using Padic.norm_int_le_one (z i), ?_, f, h.to_mvpolynomial.1, ?_, ?_⟩
  · rw [eval_eq_identity_under_condition h]
    exact rational_form_leq (S := (Algebra.adjoin ℚ_[l] {ad D.L ℚ_[l] (option_elim_nat (cast_vec_int_to_rat z))}).toSubmodule.comap (ad_linear_map_simultaneous_diagonalization_lie D.L ℚ_[l])) fun x m => by
      show ad D.L ℚ_[l] (option_elim_nat x) ∈ Algebra.adjoin _ _
      rw [ad_commutes_with_embedding_form_preservation_diophantine, ad_commutes_with_embedding_form_preservation_diophantine]; exact valuation_integrality_spectral.B.adjoin_map_mem_subalgebra (Rat.castHom ℚ_[l]) ((h.ker x).2 m)
  · rw [show ad D.L ℚ_[l] (option_elim_nat (cast_vec_int_to_rat z)) = (integer_cast_bound_at_level ℚ_[l]).toIntAlgHom (ad D.L ℤ z) from
      ((map_ad_map (Int.castRingHom ℚ_[l]) z).trans (congrArg _ (funext fun i => (Rat.cast_intCast _).symm))).symm,
      Polynomial.aeval_algHom_apply, h.to_mvpolynomial.2.2.2.1, map_zero]
  · obtain ⟨u, v, e⟩ := Ideal.mem_span_pair.1 h.gcd_in_span_bound.2.2
    refine ⟨Polynomial.C (d : ZMod l)⁻¹ * u.map (Int.castRingHom _), Polynomial.C (d : ZMod l)⁻¹ * v.map (Int.castRingHom _), ?_⟩
    rw [Polynomial.derivative_map, mul_assoc, mul_assoc, ← mul_add, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, e,
      Polynomial.map_natCast, ← Polynomial.C_eq_natCast, ← map_mul, inv_mul_cancel₀ (mt (ZMod.natCast_eq_zero_iff _ _).1 n), map_one]
theorem stable_element_in_module {x : vec_2 D.n ℚ} (h : ∀ b ∈ V, ad D.L ℚ x *ᵥ b ∈ V) : option_elim_nat x ∈ top_divides_y0 D.L (global_lift_condition l V) := mem_ad_stabilizer_iff.2 (ad_commutes_with_embedding_form_preservation_diophantine (l := l) x ▸ invariant_matrix_preserves_rational_form h)
theorem linear_map_lift (s : D.Sub V) (h : D.valuation_divisibility_property_bounded_integer_matrix_constructions V N) (n : ¬ l ∣ N) : ∃ π, good_pair_structure_good_pair_approximation D.L π (global_lift_condition l V) := by
  obtain ⟨P, p⟩ := transfer_structure_congruence.existence_of_v_under_D h
  have triangular_action_conditions : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 p.1.ne'
  obtain ⟨π, e⟩ : ∃ π, π = (N : ℚ)⁻¹ • map_int_to_rat P := ⟨_, rfl⟩
  have a : ∀ x, π *ᵥ x ∈ V ∧ x - π *ᵥ x ∈ transfer_structure_congruence.ad_injective_via_dot_product D V := fun x => let ⟨u, v⟩ := (transfer_structure_congruence.integral_element_characterization.1 p).2 ((N : ℚ)⁻¹ • x)
    ⟨by rwa [e, smul_mulVec, ← mulVec_smul], by
      rwa [sub_mulVec, smul_mulVec, one_mulVec, smul_inv_smul₀ triangular_action_conditions, mulVec_smul, ← smul_mulVec, show _ • transfer_structure_congruence.map_int_to_rat P = π from e.symm] at v⟩
  have b : ∀ x ∈ V, π *ᵥ x = x := fun x m => (sub_eq_zero.1 (transfer_structure_congruence.infimum_is_bot p ⟨sub_mem m (a x).1, (a x).2⟩)).symm
  have c : ∀ x y, x ⬝ᵥ transpose_relation D.L ℚ *ᵥ π *ᵥ y = (π *ᵥ x) ⬝ᵥ transpose_relation D.L ℚ *ᵥ π *ᵥ y := fun x y => by
    have := transfer_structure_congruence.annihilator_membership_transfer_structure_congruence.1 (a x).2 _ (a y).1
    rwa [transfer_structure_congruence.fixed_subfield_def, sub_dotProduct, sub_eq_zero] at this
  refine ⟨le_pow_base_bound ℚ_[l] π, (ball_norm_equivalence zero_le_one).2 ?_, (map_mul _ _ _).symm.trans (congrArg _ (ext_iff_mulVec.2 fun x =>
    (mulVec_mulVec _ _ _).symm.trans (b _ (a x).1))), ?_, le_antisymm ?_ (rational_form_leq fun x m => ⟨option_elim_nat x, (matrix_mult_commutes_with_embedding π x).trans (congrArg _ (b x m))⟩),
    fun x m => mem_ad_stabilizer_iff.1 (rational_form_leq (fun x m => stable_element_in_module (s x m)) m)⟩
  · rw [e, map_q_matrix_smul, norm_smul, Rat.cast_inv, Rat.cast_natCast, norm_inv, p_adic_norm_of_coprime_nat n, inv_one, one_mul]; exact integer_matrix_norm_bound P
  · rw [← ring_hom_map_identity_matrix (Rat.castHom ℚ_[l]), ← rat_cast_matrix_transpose, ← map_mul, ← map_mul]
    refine congrArg _ (matrix_bilinear_form_injective fun x y => ?_)
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, c, dot_product_symmetry, c, dot_product_symmetry]
  · rintro _ ⟨x, rfl⟩
    exact rational_form_characterization.2 fun φ => (E7.map_mulVec_rational_matrix φ π x).symm ▸ (a _).1
theorem adjoin_finrank_eq_minpoly_degree (m : f.Monic) (S : Finset ℂ) (h : ∀ z ∈ S, Polynomial.aeval z f = 0) : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (S : Set ℂ)) ∧
    finrank ℚ (IntermediateField.adjoin ℚ (S : Set ℂ)) ≤ f.natDegree ^ S.card := by
  have i : ∀ z, Polynomial.aeval z f = 0 → IsIntegral ℚ (z : ℂ) := fun z p => IsIntegral.tower_top (R := ℤ) ⟨f, m, p⟩
  refine ⟨IntermediateField.finiteDimensional_adjoin fun z p => i z (h z p), ?_⟩
  induction S using Finset.cons_induction with
  | empty => rw [Finset.coe_empty, IntermediateField.adjoin_empty, IntermediateField.finrank_bot]; simp
  | cons z S n ih =>
    rw [Finset.coe_cons, Set.insert_eq, IntermediateField.adjoin_union, Finset.card_cons, pow_succ']
    refine (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul ?_ (ih fun x p => h x (by simp [p])))
    rw [IntermediateField.adjoin.finrank (i z (h z (by simp)))]
    exact (Polynomial.natDegree_le_natDegree (minpoly.min ℚ z (m.map (algebraMap ℤ ℚ)) (by
      rw [Polynomial.aeval_map_algebraMap]; exact h z (by simp)))).trans Polynomial.natDegree_map_le
theorem pair_action_identity (h : kernel_structure_data_valuation_integrality_spectral D 𝔱 N z f d) : let F := IntermediateField.adjoin ℚ (f.rootSet ℂ)
    FiniteDimensional ℚ F ∧ finrank ℚ F ≤ (D.n + 1) ^ (D.n + 1) ∧ (∀ σ : fixed_weight_structure, ∀ x ∈ f.rootSet ℂ, σ x ∈ f.rootSet ℂ) ∧ ∀ σ : fixed_weight_structure, ∀ x ∈ F, σ x ∈ F := by
  obtain ⟨a, b⟩ := adjoin_finrank_eq_minpoly_degree h.to_mvpolynomial.1 (f.rootSet_finite ℂ).toFinset fun z p => Polynomial.aeval_eq_zero_of_mem_rootSet (by simpa using p)
  rw [Set.Finite.coe_toFinset] at a b
  have r : ∀ σ : fixed_weight_structure, ∀ x ∈ f.rootSet ℂ, σ x ∈ f.rootSet ℂ := fun σ x p => Polynomial.rootSet_mapsTo σ.toRingHom.toIntAlgHom p
  refine ⟨a, b.trans ((Nat.pow_le_pow_left h.to_mvpolynomial.2.1 _).trans (Nat.pow_le_pow_right (by omega) ?_)), r, fun σ =>
    (IntermediateField.adjoin_le_iff (T := .comap σ.toRingHom.toRatAlgHom (.adjoin ℚ (f.rootSet ℂ)))).2 fun x p =>
      show σ x ∈ IntermediateField.adjoin ℚ _ from IntermediateField.subset_adjoin ℚ _ (r σ x p)⟩
  exact (Set.ncard_eq_toFinset_card _ _).ge.trans ((f.ncard_rootSet_le ℂ).trans h.to_mvpolynomial.2.1)
theorem commutativity_and_module_closure {C : D.galois_descent_data_approximation_admissibility} {y t p} {v : rule_entry p} {E x w δ₀} (st : refinement_existence) (G : height_growth_structure D y V t N) (h : good_data_existence C y V t v E x w 𝔱 δ₀) :
    𝔱 ⊔ closure_transfer_across_spans D V = closure_transfer_across_spans D V ⊔ complex_analytic_bound D V t ∧ ∀ a ∈ 𝔱, ∀ b ∈ closure_transfer_across_spans D V, ad D.L ℚ a *ᵥ b ∈ closure_transfer_across_spans D V := by
  obtain ⟨-, _, _, _, _, _, -, k, u⟩ := h
  obtain ⟨s1, s2, -⟩ := st D V y G.energy_minus_max_def.1.1
  refine ⟨le_antisymm (sup_le u.2.1 le_sup_left) (sup_le le_sup_right (le_sup_of_le_left fun c m => (k.tor.2.1 c).2 fun a i => ?_)),
    fun a i b j => ?_⟩ <;> obtain ⟨s, p, c', q, rfl⟩ := Submodule.mem_sup.1 (u.2.1 i) <;> rw [ad_additive_adjoint_structure_constants, add_mulVec]
  · rw [mem_iff_ad_zero.1 (s2.ge m.1) s p, G.linear_form_in_ideal.2.2 c' q c m.2, add_zero]
  · rw [ad_antisymmetric_simultaneous_diagonalization_lie c', mem_iff_ad_zero.1 (s2.ge q.1) b j, neg_zero, add_zero]; exact s1.1.2.1 s p b j

end almost_complex_lattice_automorphic.valuation_integrality_spectral.form_preservation_diophantine
