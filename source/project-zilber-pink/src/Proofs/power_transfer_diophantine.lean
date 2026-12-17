import Proofs.denominator_transfer_span
import Proofs.growth_bound_predicates_2
import Proofs.inductive_step_transfer
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.Sc]
local instance (priority := 500) fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.h_instance_3 {Sₜ shift_le_out_inst} {h_index_type : Type} {h_weight_fn : h_index_type → ℝ} {n : h_index_type → ℕ} [shift_le_inst : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_out Sₜ (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.bounded_commuting_family h_weight_fn fun flat_instance_shift => delta% almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U.e2 (n flat_instance_shift)) shift_le_out_inst] : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_out Sₜ (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.bounded_commuting_family h_weight_fn fun flat_instance_shift => almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U.e2 (n flat_instance_shift)) shift_le_out_inst := shift_le_inst
local instance (priority := 500) fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.inst_shift_le {Sₜ shift_le_out_inst} {h_index_type : Type} {h_weight_fn : h_index_type → ℝ} {n : h_index_type → ℕ} [shift_le_inst : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_out Sₜ (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.bounded_commuting_family h_weight_fn fun flat_instance_shift => delta% almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U.exp_decay_factor (n flat_instance_shift)) shift_le_out_inst] : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_out Sₜ (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.bounded_commuting_family h_weight_fn fun flat_instance_shift => almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U.exp_decay_factor (n flat_instance_shift)) shift_le_out_inst := shift_le_inst
local instance fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.norm_entropy_instance {Sₜ shift_le_out_inst} {n : ℕ} [shift_le_inst : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_out Sₜ (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds (delta% almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U.e2 n)) shift_le_out_inst] : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_out Sₜ (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds (almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U.e2 n)) shift_le_out_inst := shift_le_inst
local instance fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.flat_instance_local {Sₜ shift_le_out_inst} {n : ℕ} [shift_le_inst : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_out Sₜ (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds (delta% almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U.exp_decay_factor n)) shift_le_out_inst] : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_out Sₜ (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds (almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U.exp_decay_factor n)) shift_le_out_inst := shift_le_inst
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.zmod_two
open Matrix NumberField almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.A almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U almost_complex_lattice_automorphic.descent_approximation_framework almost_complex_lattice_automorphic.descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity almost_complex_lattice_automorphic.descent_approximation_framework.bounded_valuation_data Submodule
open galois_descent_framework.adjoint_action_invariant_subspace (y0_in_X_adjoint_action_invariant_subspace)
open E.centralizer_idempotent_matrix_embedding (ad_embed_eq_mapMatrix mem_centralizer_iff_commute_eigenspace_valuation_conjugation)
open W (commutant_of_lie_element over_morphism_component_properties integrality_conditions_main irreducibility_and_nonzero theta_functoriality denominators_bounded_by root_system_parameters height_growth_structure)
open NormedSpace (exp)
open scoped N.special_point_condition
variable {D' D E : data_bundle_almost_complex_lattice_automorphic} {K' K : Type} [Field K'] [Field K] [NumberField K'] [NumberField K] {ρ' : K' →+* sq_matrix D'.n ℚ} {ρ : K →+* sq_matrix D.n ℚ}
  {ω : K →+* sq_matrix E.n ℚ} {j : K' →+* K} {α : Matrix (Fin D.n) (Fin D'.n) ℚ} {ι : Matrix (Fin E.n) (Fin D'.n) ℚ} {N X N' X' : ℕ}
  {β : sq_matrix D'.n ℚ} {g : sq_matrix E.n ℚ}
theorem power_transfer_property_arithmetic_denominator_transfer (w : polynomial_bound_property_matrix_determinant_diophantine_approximation_2) (z : bounded_integer_orthogonality_property) (n : ℕ) : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.root_system_parameters (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds n) (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.tower_10_pow_100 12) fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds fun c => ∀ (D' E : data_bundle_almost_complex_lattice_automorphic) ι X W y, base_change_data n W D' → base_change_data n W E → theta_functoriality D' E ι 1 X → almost_complex_lattice_automorphic.W.multiplicative_submultiplicative D' W y →
    almost_complex_lattice_automorphic.W.multiplicative_submultiplicative E (W ^ c) (integrality_conditions_main ι y) := by
  obtain ⟨c, p⟩ := inductive_step_fixed_point_commuting w z n
  obtain ⟨d, q⟩ := inductive_step_commuting_span w z n
  refine ⟨(n + c + 1) * d, fun D' E ι X W y o' o b s => ?_⟩
  obtain ⟨S, s1, s2, cancellation_mod_three⟩ := p D' W y (map_int_to_rat 1) o' s (group_element_gives_hom (M := 3) (one_mem _)).1 (denominator_bound_monotone (scaled_aeval_is_integer _) (one_le_two.trans o.2.2.2))
    (by simp [integrality_conditions_main, map_int_to_rat])
  obtain ⟨A, rfl⟩ := rat_matrix_integer_lift b.1
  have m := b.2.2.2.1 y s.1.1
  rw [pow_mul]
  refine q E _ _ ((map_to_real_x (matrix_int_cast A)).mulVecLin '' S) (o.mono (Nat.le_self_pow (by omega) W)) m ?_ ?_ ((span_image (map_to_real_x (matrix_int_cast A)).mulVecLin).ge (mem_map_of_mem cancellation_mod_three))
  · rintro _ ⟨a, h, rfl⟩
    obtain ⟨⟨u, rfl⟩, t⟩ := s1 h
    refine ⟨⟨A *ᵥ u, (matrix_mul_cast_commutes A u).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => (Rat.cast_intCast _).symm))⟩, ?_⟩
    rw [← quadratic_form_equals_bilinear] at t ⊢
    refine (le_mul_of_one_le_left (nonneg_centralizer_extension m _) (Nat.one_le_cast.2 (p_is_nonunit o'.2.1))).trans ((bilinear_form_scaling_relation o'.2.1 o.2.1 b y _).trans_le ?_)
    rw [Nat.cast_pow]
    exact (product_le_pow_sum o.iterate_R_ge_two (nat_le_pow_main_reduction_assembly o.1 o.iterate_R_ge_two) t (nonneg_centralizer_extension s.1.1 _)).trans (computable_pred_nat_le_computable_function_closure_5 o.iterate_R_ge_two (Nat.le_succ _))
  · rintro _ ⟨a, h, rfl⟩ _ ⟨a', h', rfl⟩
    exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ a') (ad_equiv_real_scalar b.2.2.1 a).symm).trans ((mulVec_mulVec _ _ _).symm.trans
      ((congrArg _ ((s2 a h).2 a' h')).trans (mulVec_zero _))))
variable (s : irreducibility_and_nonzero D') (r' : Set.range ρ' = commutant_of_lie_element D')
include s r'
variable (q : Set.range ω = commutant_of_lie_element E) (b : theta_functoriality D' E ι N X) (h : ∀ x, ι * ρ' x = ω (j x) * ι)
include q b h
omit s r' q b h
theorem main_result_68 (w : polynomial_bound_property_matrix_determinant_diophantine_approximation_2) (z : bounded_integer_orthogonality_property) (downward_map : descent_property_prop_descent_approximation_framework) : matrix_determinant_diophantine_approximation.diophantine_approximation_property_matrix_determinant_diophantine_approximation_4 := fun n => by
  classical
  obtain ⟨c, sp⟩ := power_transfer_property_arithmetic_denominator_transfer w z n
  refine ⟨((n + 1) * n + 1) * (c + 1), fun D D' X l s s' k' => ?_⟩
  by_cases ne : ¬ ∃ α N, theta_functoriality D' D α N X
  · exact ⟨∅, 1, 1, Nat.zero_le _, one_pos, Nat.one_le_pow _ _ (by omega), one_pos, (p_is_nonunit s).trans_le l,
      fun α N b => (ne ⟨α, N, b⟩).elim, fun _ h => (Finset.notMem_empty _ h).elim⟩
  obtain ⟨α₀, N₀, b₀⟩ := not_not.1 ne
  have l' : D'.n ≤ D.n := b₀.2.1.ge.trans (rank_le_height _)
  obtain ⟨K, _, _, _, ρ, r, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2⟩ := pair_action_identity s
  obtain ⟨K', _, _, -, ρ', r', K_difference_in_span, -⟩ := pair_action_identity s'
  have : Nonempty (Fin D'.n) := ⟨⟨0, p_is_nonunit s'⟩⟩
  have inv_apply_2 := Function.leftInverse_invFun ρ'.injective
  choose E ι Y ω e1 _ e2 g_inverse_lipschitz eventually_property_c_at_top bounded_height_and_index_main_implication nonzero_weight_existence_main_implication_chains_2 using fun j : K' →+* K => E.centralizer_idempotent_matrix_embedding.subpolynomial_counting_bound s' (j ∘ Function.invFun ρ')
    (by rw [← ρ'.map_one, Function.comp, inv_apply_2, map_one]) fun a p a' p' => by
      obtain ⟨x, rfl⟩ := r'.ge p
      obtain ⟨x', rfl⟩ := r'.ge p'
      simp only [← map_add, ← map_mul, Function.comp, inv_apply_2 _, and_self]
  replace bounded_height_and_index_main_implication : ∀ j x, ι j * ρ' x = ω j (j x) * ι j := fun j x => by simpa only [Function.comp, inv_apply_2 _] using bounded_height_and_index_main_implication j _ (r'.le ⟨x, rfl⟩)
  obtain ⟨_, cd⟩ := fintype_ring_homs_bound K' K
  have iterate_99 : ∀ {a : ℤ}, |a| ≤ X → a.natAbs ≤ X + 2 := fun p => by rw [Int.abs_eq_natAbs] at p; omega
  have up : ∀ {W a b : ℕ}, a ≤ b → (W + 2) ^ a ≤ (W + 2) ^ b := Nat.pow_le_pow_right (by omega)
  have u1 : ∀ W a : ℕ, W + 2 ≤ (W + 2) ^ (a + 1) := fun W a => Nat.le_self_pow (by omega) _
  have double_submodule_via_product : ∀ W : ℕ, (W + 2) ^ ((n + 1) * n + 1) ≤ (W + 2) ^ (((n + 1) * n + 1) * (c + 1)) := fun W => up (Nat.le_mul_of_pos_right _ c.succ_pos)
  refine ⟨(Finset.univ.filter fun j => (E j).n = D.n).image fun j => ⟨E j, ι j⟩, (transpose_relation D.L ℤ).det.natAbs, D.n / D'.n,
    Finset.card_image_le.trans ((Finset.card_le_univ _).trans (cd.trans (K_difference_in_span.trans (l'.trans l)))), Int.natAbs_pos.2 unit_shift_lemma,
    (iterate_99 b₀.2.2.2.2.1).trans ((u1 _ _).trans (double_submodule_via_product X)), Nat.div_pos l' (p_is_nonunit s'), (Nat.div_le_self _ _).trans l, fun α N b d => ?_, fun p m => ?_⟩
  · obtain ⟨j, hj⟩ := ring_homomorphism_from s' r' r b
    obtain ⟨η, i, rfl, t⟩ := inv_sq s' r' (eventually_property_c_at_top j) (e2 j) (bounded_height_and_index_main_implication j) r b hj
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ j, i.2.1⟩), η, i, rfl, energy_vector (fun x => (nonzero_weight_existence_main_implication_chains_2 j).le ⟨x, rfl⟩) ?_⟩
    rintro _ ⟨a, x, rfl⟩
    obtain ⟨y, e⟩ := dvd_map d x
    obtain ⟨A, f⟩ := pair_four_eq_neg_2 _ ((transpose_relation D.L ℤ).det.sign • a).isIntegral_coe
    refine ⟨A *ᵥ y, (map_matrix_mul_vec_commute (Int.castRingHom ℚ) A y).trans ((congrArg₂ _ f e).trans ?_)⟩
    rw [mulVec_mulVec _ η, t, ← mulVec_mulVec _ (ρ _) η, mulVec_mulVec _ η, map_zsmul (algebraMap _ K), smul_smul, Int.mul_sign_self, map_zsmul,
      smul_mulVec, mulVec_smul, Nat.cast_mul, mul_smul, natCast_zsmul, Nat.cast_smul_eq_nsmul ℚ (Int.natAbs _)]
    rfl
  obtain ⟨j, m', rfl⟩ := Finset.mem_image.1 m
  replace m := (Finset.mem_filter.1 m').2
  have one_le_y_x : ∀ B, |(transpose_relation (E j).L ℤ).det| ≤ ((X + B + 2) ^ ((n + 1) * n + 1) : ℕ) := fun B => (e2 j).2.2.2.2.1.trans (Nat.cast_le.2 ((g_inverse_lipschitz j).trans
    ((Nat.pow_le_pow_left (Nat.mul_le_mul (matrix_left_inverse.trans ((Nat.pow_le_pow_left (iterate_99 b₀.2.2.2.2.1) _).trans (up (matrix_right_inverse.trans l)))) (iterate_99 k')) _).trans
      ((pow_mul (X + 2) (n + 1) _).ge.trans ((up ((Nat.mul_le_mul_left _ (m.trans_le l)).trans (Nat.le_succ _))).trans
        (Nat.pow_le_pow_left (by omega) _))))))
  rw [show D.n / D'.n = (E j).n / D'.n by rw [m]]
  refine ⟨e1 j, m, ⟨(e2 j).1, (e2 j).2.1, (e2 j).2.2.1, (e2 j).2.2.2.1, (one_le_y_x 0).trans (Nat.cast_le.2 (double_submodule_via_product X)), (e2 j).2.2.2.2.2⟩,
    fun t' t B l₀ y x f e p => ?_, (downward_map _ D' _ 1 _ (e1 j) s' (e2 j)).imp fun J p => ⟨p.1, fun M k r z Δ a =>
      ⟨fun i => p.2.1 M M k _ a.pos.2.2.1 (compatible_structure_canonical_family s' r' (eventually_property_c_at_top j) (e2 j) (bounded_height_and_index_main_implication j) (nonzero_weight_existence_main_implication_chains_2 j) a.pos.2.1 a.pos.2.2.1) (a.theta_specialization i),
        fun M' k' f => p.2.2 M k r z Δ M' k' f a⟩⟩⟩
  obtain ⟨l₁, ⟨g, ⟨g1, g2, eta2_over_eta3_cubed⟩, analytic_zeta_polynomial_dependence_result⟩, integer_null_vector_existence_result⟩ := orbit_set_def s' r' (eventually_property_c_at_top j) (e2 j) (bounded_height_and_index_main_implication j) (nonzero_weight_existence_main_implication_chains_2 j) (x 0).1 f
  have t := u1 (X + B) ((n + 1) * n)
  refine ⟨l₁, ⟨g, ⟨g1, g2, denominator_bound_monotone eta2_over_eta3_cubed (le_trans (by omega) (double_submodule_via_product _))⟩, analytic_zeta_polynomial_dependence_result⟩, ?_, approximation_level_monotone (sp D' _ _ _ _ y
    ⟨l'.trans l, s', k'.trans (Nat.cast_le.2 (by omega)), by omega⟩ ⟨m.trans_le l, e1 j, one_le_y_x B, by omega⟩ (e2 j) (approximation_level_monotone p (by omega)))
    ((pow_mul _ _ _).ge.trans (up (Nat.mul_le_mul_left _ c.le_succ)))⟩
  change map_to_real_x l₁ *ᵥ map_to_real_x (ι j) *ᵥ y = _
  rw [mulVec_mulVec, ← rat_det_mul, integer_null_vector_existence_result, rat_det_mul, ← mulVec_mulVec]
  exact congrArg _ e
end almost_complex_lattice_automorphic.zmod_two
