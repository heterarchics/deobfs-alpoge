import Proofs.semilinear_embedding_bounds
import Proofs.valuation_property_template

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open fast_growing_bounds_algebraic.X
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity.basis_good_condition
open Matrix NumberField Finset
open Module (finrank)
open L (parabolic_automorphism_structure left_mult_conjugation ad_trace_form_symmetric ad_complex_lifts_real ad_negation_simultaneous_diagonalization_lie)
open E (vector_field_and_frame_conditions)
open matrix_determinant_diophantine_approximation (map_ofReal_formula)
section
variable {n m : ℕ} {L : structure_alt_jac n} {L₁ : structure_alt_jac m} {ι κ μ : Type} {F : vector_field_and_frame_conditions}
end
section
variable {D D' : data_bundle_almost_complex_lattice_automorphic} {i : monotone_predicate_le D D'} {c q c₁ C C' q₁ : ℕ} {s : braid_structure i c q} {τ : auxiliary_data_weight_decomposition_proximity s} (κ : approximation_data_weight_decomposition_proximity τ c₁ C C' q₁)
end
theorem spectral_height_bound_under_sc_class [fast_growing_bounds_algebraic.T.Sc] (auxiliary_result_B : uniform_bounded_prime_existence) (conjunction_implies_target : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.trace_valuation_bound_weight_decomposition_proximity_3) (perturbed_matrix : trace_norm_inequality) (instance_algebraic_integer_cardinality_3 : product_formula_bound) (mod_p_ring_hom : main_theorem_statement_weight_decomposition_proximity) : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.hat_predicate := fun c c₁ => by
  obtain ⟨C₀, h₀⟩ := conjunction_implies_target c c₁
  refine ⟨C₀, fun C C' hC => ?_⟩
  obtain ⟨k, hk⟩ := h₀ C C' hC
  clear h₀
  refine ⟨(k + 11) * (c * c₁), fun D D' i q s τ q₁ κ hf q₂ H a a' ta chain_tails_property hH hN j hj y hy => ?_⟩
  replace hk := hk D D' i q s τ q₁ κ q₂ a a' ta chain_tails_property
  have scaling_factor_existence := s.scaling_factor_existence.2.1
  have jp := relation_preserved_under_b κ.b s.determinant_nat_abs.1.fa.2.2.1
  have := congrArg (· *ᵥ y) (lift_to_QD mod_p_ring_hom τ (module_tensor_product (module_tensor_product κ.b.rat.2.1 (rational_matrix_satisfies_predicate (a * a'⁻¹).1)) κ.b.rat.1) (fun j hj => ?_) j hj)
  · simpa only [← mulVec_mulVec, complement_projection_fixes_T s.R' hy, zero_mulVec] using this
  have ar := fun σ => valuation_power_decay κ perturbed_matrix (a * a'⁻¹) (mul_mem ta.1 (inv_mem chain_tails_property.1)).1.1.1 σ j
  by_contra ne
  have x0 : evaluated_family_in_kernel κ j (a * a'⁻¹) ≠ 0 := fun z => ne (eigenvector_separation fun y => by
    have e : κ.b.J * s.R'.π j * κ.b.J' * map_ofReal_formula (a * a'⁻¹).1 * (κ.b.J * (1 - ∑ j, s.R'.π j) * κ.b.J') = 0 := (ar (.refl ℂ)).2 z
    have := congrArg (fun X => (s.R'.π j * κ.b.J' * X * κ.b.J) *ᵥ (1 - ∑ j, s.R'.π j) *ᵥ y) e
    simp only [← Matrix.mul_assoc, Matrix.mul_assoc _ κ.b.J' κ.b.J, jp.a, projection_idempotent_on_subspace s.R' j jp.e, Matrix.mul_assoc _ s.ε κ.b.J', jp.c,
      Matrix.mul_zero, Matrix.zero_mul, zero_mulVec] at this ⊢
    rwa [← mulVec_mulVec, ← mulVec_mulVec, complement_projection_fixes_T s.R' (projection_preserves_T s.R' jp.e (complement_projection_maps_into_T s.R' y)), mulVec_mulVec, Matrix.mul_assoc, jp.b,
      mulVec_mulVec] at this)
  have q0 := κ.b.quarter_min.2.1
  have p0 := ta.2.1
  have := s.scaling_factor_existence.1.pt.2.2.1
  have := scaling_factor_existence.pt.2.2.1
  have := s.fl.1.1
  have : NumberField ↥(s.L ⊔ s.L') := {}
  have : NumberField ↥(s.L ⊔ s.L' ⊔ i.F) := {}
  have h_matrix_proximity : ∀ j, matrix_entries_in_field_weight_decomposition_proximity (s.L ⊔ s.L' ⊔ i.F) (s.R'.π j) := fun j p r =>
    le_sup_left (a := s.L ⊔ s.L') (le_sup_right (a := s.L) ((scaling_factor_existence.pr j).2.2.1 p r))
  have h_aux_5 : matrix_entries_in_field_weight_decomposition_proximity (s.L ⊔ s.L' ⊔ i.F) κ.b.J := fun p r => le_sup_right (a := s.L ⊔ s.L') (κ.b.rat.1 p r)
  have substitution_preserves_property : matrix_entries_in_field_weight_decomposition_proximity (s.L ⊔ s.L' ⊔ i.F) κ.b.J' := fun p r => le_sup_right (a := s.L ⊔ s.L') (κ.b.rat.2.1 p r)
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ↥(s.L ⊔ s.L' ⊔ i.F), ξ.1 = evaluated_family_in_kernel κ j (a * a'⁻¹) * q₁ ^ k * (q₁ ^ 6 * q₂ ^ 4) := ⟨⟨_, sum_mem fun p _ =>
    module_tensor_product (module_tensor_product (module_tensor_product (module_tensor_product (module_tensor_product (module_tensor_product (module_tensor_product (h_matrix_proximity j) substitution_preserves_property) (rational_matrix_satisfies_predicate _)) h_aux_5) (predicate_one_minus_sum h_matrix_proximity)) substitution_preserves_property) (rational_matrix_satisfies_predicate _)) h_aux_5 p p⟩ *
      q₁ ^ k * (q₁ ^ 6 * q₂ ^ 4), by push_cast; rfl⟩
  have sign_eq_eval : ∀ σ : ℂ ≃+* ℂ, σ ξ = σ (evaluated_family_in_kernel κ j (a * a'⁻¹)) * q₁ ^ k * (q₁ ^ 6 * q₂ ^ 4) := fun σ => by simp [hξ]
  have eigenvalue_condition_pullback : 1 ≤ q₁ + q₂ + H := by omega
  have := instance_algebraic_integer_cardinality_3 _ ξ τ.N ((q₁ + q₂ + H : ℕ) ^ (k + 11)) (fun z => by
      have := congrArg Subtype.val z
      rw [hξ] at this
      simp [x0, q0.ne', p0.ne'] at this)
    (Nat.cast_ne_zero.2 (Nat.ne_zero_of_lt hN)) (fun φ => ?_) fun l _ => ⟨τ.v ⟨l, Fact.out⟩, ?_⟩
  · rw [← pow_mul] at this
    norm_cast at this
    exact hN.not_ge (this.trans (Nat.pow_le_pow_right eigenvalue_condition_pullback (Nat.mul_le_mul_left _
      ((IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul s.scaling_factor_existence.2.2 κ.num.2.2.1)))))
  · obtain ⟨σ, e⟩ := gamma_in_level3_implies_L_property _ φ
    have := (ar σ).1.trans hH
    simp only [← e, sign_eq_eval, norm_mul, norm_pow, Complex.norm_natCast]
    calc _ ≤ ((q₁ + q₂ + H : ℕ) : ℝ) * (q₁ + q₂ + H : ℕ) ^ k * ((q₁ + q₂ + H : ℕ) ^ 6 * (q₁ + q₂ + H : ℕ) ^ 4) := by
          gcongr
          exacts [this.trans (Nat.cast_le.2 (by omega)), by omega, by omega, by omega]
      _ = _ := by ring
  obtain ⟨l, rfl⟩ : ∃ l' : e7_structure, l'.1 = l := ⟨⟨l, Fact.out⟩, rfl⟩
  show ∏ φ : _ →+* ℂ, (τ.v l).ν (φ ξ) ≤ _
  have n1 : ∀ N : ℕ, (τ.v l).ν N ≤ 1 := fun N => (auxiliary_result_B 2).2.1 _ _ (isIntegral_natCast N)
  rw [Rat.cast_natCast, p_adic_norm_of_element]
  split_ifs with hl
  · obtain ⟨S, hS, cS⟩ := s.fl.2.2.2.2.2.1 l (τ.v l)
    obtain ⟨-, -, -, height_zero_real, -, rc, -⟩ := τ.pl l hl
    have A1 : (1 : ℝ) ≤ l.1 ^ τ.a l := one_le_pow₀ (height_one_inv_le_two l)
    have c1 : 0 < c := Module.finrank_pos.trans_le s.scaling_factor_existence.2.2
    refine finsupp_of_tuple _ _ s.scaling_factor_existence.2.2 hf S hS _ (τ.v l).ν.nonneg ξ A1 (ρ := max (τ.r l) (l.1 ^ τ.a l)⁻¹) (by positivity) ?_ fun σ => ?_
    · obtain e | e := max_choice (τ.r l) (l.1 ^ τ.a l)⁻¹ <;> rw [e]
      exacts [by rwa [← one_div, le_div_iff₀ (by positivity)],
        pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ A1) (by positivity)]
    have u : (τ.v l).ν (σ ξ) ≤ (τ.v l).ν (σ (evaluated_family_in_kernel κ j (a * a'⁻¹)) * q₁ ^ k) := by
      rw [sign_eq_eval, map_mul]; exact mul_le_of_le_one_right ((τ.v l).ν.nonneg _) (by exact_mod_cast n1 (q₁ ^ 6 * q₂ ^ 4))
    obtain ⟨u₁, sum_problem_instance_parameters⟩ := hk j hj l hl σ
    exact ⟨u.trans (u₁.trans_eq (pow_mul' _ _ _)), fun nb => (sum_problem_instance_parameters fun ⟨ρ, p, e⟩ => nb ((cS ρ p).imp fun _ w =>
      ⟨w.1, fun z m => (e z m).trans (w.2 z m)⟩)).imp u.trans fun w e => u.trans (w e)⟩
  · refine prod_le_one₀ (fun _ _ => (τ.v l).ν.nonneg _) fun φ _ => ?_
    obtain ⟨σ, e⟩ := gamma_in_level3_implies_L_property _ φ
    have embed_to_r_vector : ∀ N : ℕ, 0 < N → 0 < (τ.v l).ν N := fun N p => (τ.v l).ν.pos (Nat.cast_ne_zero.2 p.ne')
    have u₁ := embed_to_r_vector _ q0
    have sum_problem_instance_parameters := embed_to_r_vector _ p0
    have h_wronskian_pair := fun j => valuation_bound_of_mapped_matrix σ auxiliary_result_B (τ.v l).toVal (scaling_factor_existence.pr j).2.1 κ.num.1 q0
    have j_invariant_shifted_product := valuation_bound_of_mapped_matrix σ auxiliary_result_B (τ.v l).toVal κ.b.rat.2.2.1 dvd_rfl q0
    have valuation_bound_11 := valuation_bound_of_mapped_matrix σ auxiliary_result_B (τ.v l).toVal κ.b.rat.2.2.2.1 dvd_rfl q0
    have index_three := valuation_rank_identity_minus_sum ((one_le_inv₀ u₁).2 (n1 _)) h_wronskian_pair
    have G : ∀ a a', κ.structure_morphism_data q₂ a → κ.structure_morphism_data q₂ a' → lifting_condition_integrality_embedding_bounded (τ.v l).toVal (((τ.v l).ν q₂)⁻¹ * ((τ.v l).ν q₂)⁻¹) (map_ofReal_formula (a * a'⁻¹).1) :=
      fun a a' p p' => by
        rw [← decomposition_kappa_map (τ.v l), map_mul, map_inv, valuation_of_natural_at_least_one_over_n]
        exact valuation_rank_map_preservation _ (((p.2.2 l).1 hl).1.mul ((p'.2.2 l).1 hl).2 (by positivity) (by positivity))
    have := main_convergence_result_torus_fourier_theta_series ((((((((h_wronskian_pair j).mul valuation_bound_11 (by positivity) (by positivity)).mul (G a a' ta chain_tails_property) (by positivity) (by positivity)).mul j_invariant_shifted_product
      (by positivity) (by positivity)).mul index_three (by positivity) (by positivity)).mul valuation_bound_11 (by positivity) (by positivity)).mul
      (G a' a chain_tails_property ta) (by positivity) (by positivity)).mul j_invariant_shifted_product (by positivity) (by positivity)) (by positivity)
    rw [← e, sign_eq_eval, mul_right_comm, map_mul, map_mul, evaluated_family_in_kernel, map_trace_matrix, show (a * a'⁻¹)⁻¹ = a' * a⁻¹ by group]
    simp only [bounded_mat_mul, reduction_idempotent, map_preserves_matrix_subtraction, one_matrix_degree_bound, map_finset_sum_matrix, map_mul, map_pow]
    refine mul_le_one₀ ((mul_le_mul_of_nonneg_right this (by positivity)).trans_eq (by field_simp)) (by positivity)
      (pow_le_one₀ u₁.le (n1 _))
end almost_complex_lattice_automorphic.weight_decomposition_proximity.basis_good_condition
