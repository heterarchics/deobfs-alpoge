import Proofs.matrix_entry_uniform_bounds
import Proofs.bounded_height_approximation

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.matrix_eigenspace_communication
open Polynomial Matrix almost_complex_lattice_automorphic.L
open frobenius_lift_framework (map_int_to_rat is_clearable_by_scaling)
variable {n : ℕ} {D : data_bundle_almost_complex_lattice_automorphic} {y : vec_2 D.n ℝ}
theorem opaque_trivial_claim_parametric_polynomial_construction_3 : fast_growing_bounds_algebraic.galois_descent_iterated_bounds.main_claim_30 := by
  intro D normalized_valuation_ratio_diophantine_approximation_and_valuation f_preserves_bound sz ⟨c, _, E⟩
  have := sz.1
  obtain ⟨s, _, hs⟩ : ∃ s ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, ∀ p : Fin D.n × Fin D.n × Fin D.n, (D.L.c p.1 p.2.1 p.2.2).natAbs ≤ s := ⟨normalized_valuation_ratio_diophantine_approximation_and_valuation, le_rfl, fun p => sz.2 _ _ _⟩
  obtain ⟨c', reindex_family_via_equiv_structure_transfer_via_reindexing, b⟩ := fast_growing_bounds_algebraic.gl_scaling_invariance.polynomial_eval_growth_bound_lie_algebra_determinant_bounds (C (c + 1) * ((C D.n * (C D.n * (X * C s)) + 2) ^ c * (C D.n * (C D.n * (X * C s)) + 1) ^ c) +
    (C (c + 1) * ((C D.n * (X + 1) + 2) ^ c * C ((c + 1) ^ c))) ^ 2)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at b reindex_family_via_equiv_structure_transfer_via_reindexing
  refine ⟨c', reindex_family_via_equiv_structure_transfer_via_reindexing.trans (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound), fun x hx a B H => ?_⟩
  have q_bracket_bound : ad D.L ℚ (cast_vec_int_to_rat a) = map_int_to_rat (ad D.L ℤ a) := (galois_descent_framework.galois_eigenvalue_adjoint_action.map_ad_map (Int.castRingHom ℚ) a).symm
  have hA : (ad D.L ℚ (cast_vec_int_to_rat a)).map (Rat.cast : ℚ → ℂ) = (ad D.L ℤ a).map (Int.castRingHom ℂ) :=
    q_bracket_bound ▸ Matrix.ext fun _ _ => Rat.cast_intCast _
  obtain ⟨s1, s2, cancellation_mod_three⟩ := closure_transfer_across_spans (ad D.L ℤ a)
  replace E := fun (t : ℕ) (k : ∀ (μ : ℂ) v, (ad D.L ℤ a).map (Int.castRingHom ℂ) *ᵥ v = μ • v → v ≠ 0 → ‖μ‖ ≤ t) =>
    E _ t s1 s2 fun μ m => ⟨(cancellation_mod_three μ m).1, by
      obtain rfl | ⟨v, z, e | e⟩ := m
      exacts [by simp, k μ v e z, norm_neg μ ▸ k _ v (by rw [neg_smul, ← e, neg_mulVec, neg_neg]) z], (cancellation_mod_three μ m).2⟩
  have I := fun {t P q m z₀} (u : auxiliary_structure_parametric_polynomial_construction_3 c t (multiplicative_submultiplicative ((ad D.L ℤ a).map (Int.castRingHom ℂ))) P q m z₀) (w : ℚ) (n : aeval w q ≠ 0) =>
    have n' := (Rat.cast_ne_zero (α := ℂ)).2 n
    have k : aeval (0 : ℂ) (approx_of_leq_R P q w) = 1 := by rw [(aeval_composition_eval_inverse P q w 0).1, u.zero (.inl rfl), ← (aeval_composition_eval_inverse P q w 0).2, inv_mul_cancel₀ n']
    And.intro k (lift_map_ring_equiv_compat hx H hA k fun μ m ν m' l => by
      have := congrArg (eval (w : ℂ)) (u.mul μ m ν m' l)
      rw [eval_mul, eval_mul, ← (aeval_composition_eval_inverse P q w 0).2] at this
      rw [(aeval_composition_eval_inverse P q w _).1, (aeval_composition_eval_inverse P q w _).1, (aeval_composition_eval_inverse P q w _).1, mul_mul_mul_comm, ← this]
      field_simp)
  refine ⟨fun k => ?_, fun k => ?_⟩
  · have t : ∀ i j, |ad D.L ℤ a i j| ≤ (D.n * (B * s) : ℕ) := fun i j => by
      rw [ad, Matrix.sum_apply]
      exact transfer_structure_congruence.integral_lift_result.extract_witness_from_existential_bounded_field_degree_framework k fun l => (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (hs (l, i, j)))
    obtain ⟨P, q, m, z₀, u⟩ := E (D.n * (D.n * (B * s))) fun μ v e z => (eigenvalue_bound_by_entry_norm (fun i j => (Complex.norm_intCast _).trans_le
      (by exact_mod_cast t i j)) e z).trans_eq (Nat.cast_mul _ _).symm
    obtain ⟨u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, u4, -, h_snd_bound, -⟩ := u.sz
    have l := le_self_add.trans (b B)
    have l1 := (Nat.le_succ c).trans ((Nat.le_mul_of_pos_right _ (by positivity)).trans l)
    have J : ∀ (l : ℕ) (M : sq_matrix D.n ℤ), (∀ μ ∈ multiplicative_submultiplicative ((ad D.L ℤ a).map (Int.castRingHom ℂ)), ∀ v, (ad D.L ℤ a).map (Int.castRingHom ℂ) *ᵥ v =
        μ • v → (ev P μ).coeff l • v = M.map (Int.castRingHom ℂ) *ᵥ v) → (aeval ((ad D.L ℤ a).map C) P).map (·.coeff l) = M :=
      fun l M e => map_injective (Int.castRingHom ℂ).injective_int (ex hx H hA fun μ m _ v k => (coeff_matrix_eigenvector_relation P l k).trans (e μ m v k))
    refine ⟨aeval ((ad D.L ℤ a).map C) P, q, m, ⟨u4, h_snd_bound, ?_⟩, ⟨J 0 _ fun μ m v k => ?_, J 1 _ fun μ m v k => ?_⟩, fun w n => ?_⟩
    · rintro _ (rfl | ⟨i, rfl⟩)
      · exact ⟨triple_product_of_t_minus_one_is_zero.1.trans l1, fun i => (triple_product_of_t_minus_one_is_zero.2 i).trans (Int.ofNat_le.2 (((Nat.le_mul_of_pos_right _ (by positivity)).trans
          (Nat.le_mul_of_pos_left _ c.succ_pos)).trans l))⟩
      · exact (degree_and_coefficient_bound_matrix_poly u1 double_submodule_via_product t i.1 i.2).imp l1.trans' fun e i => (e i).trans (Int.ofNat_le.2 l)
    · rw [← RingHom.mapMatrix_apply, map_zsmul, RingHom.map_one, smul_mulVec, one_mulVec, (u.cons_vector μ m).1,
        Int.cast_smul_eq_zsmul]
    · rw [← RingHom.mapMatrix_apply, map_add, map_zsmul, map_zsmul, RingHom.map_one, add_mulVec, smul_mulVec, smul_mulVec,
        one_mulVec, RingHom.mapMatrix_apply, k, (u.cons_vector μ m).2]
      module
    · rw [← eval_polynomial_at_pair, ← q_bracket_bound]
      exact ⟨(I u w n).2.1, aeval_mem_adjoin_singleton ℚ _, (I u w n).2.2.2⟩
  obtain ⟨P, q, m, z₀, u⟩ := E (D.n * (B + 1)) fun μ v e z => (eigenvalue_bound_skew_symmetric (t := B) (posDef_simultaneous_diagonalization_lie (X_mem_domain_of_L hx)) (sc_from_ack hx H) (by
    rw [← ad_trace_bilinear_form, show int_to_rat_coe (cast_vec_int_to_rat a) ⬝ᵥ transpose_relation D.L ℝ *ᵥ int_to_rat_coe (cast_vec_int_to_rat a) = (a ⬝ᵥ transpose_relation D.L ℤ *ᵥ a : ℤ) by
      simp [int_to_rat_coe, cast_vec_int_to_rat, transpose_relation, mulVec, dotProduct]]
    exact_mod_cast k) (by
      rw [ad_real_commutes_with_coe, ← e, ← hA]
      exact congrArg (· *ᵥ v) (Matrix.ext fun _ _ => Complex.ofReal_ratCast _)) z).trans_eq (by push_cast; rfl)
  obtain ⟨-, -, triple_product_of_t_minus_one_is_zero, -, u4, -, h_snd_bound⟩ := u.sz
  have e : ∀ p : ℤ[X], aeval (z₀ : ℚ) p = (p.eval (z₀ : ℤ) : ℤ) := fun p => aeval_algebraMap_apply_eq_algebraMap_eval (z₀ : ℤ) p
  have n : aeval (z₀ : ℚ) q ≠ 0 := e q ▸ Int.cast_ne_zero.2 h_snd_bound
  obtain ⟨i0, i_two_ge_one, inv_gamma_mul_eq_one, iterate_three_eq_compose⟩ := I u _ n
  have d : ∀ M : sq_matrix D.n ℤ, map_int_to_rat (q.eval (z₀ : ℤ) • (aeval (M.map C) P).map (eval (z₀ : ℤ))) =
      (((q.eval (z₀ : ℤ)).natAbs ^ 2 : ℕ) : ℚ) • aeval (map_int_to_rat M) (approx_of_leq_R P q z₀) := fun M => by
    rw [eval_polynomial_at_pair, smul_smul, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs, ← e, sq, mul_inv_cancel_right₀ n]
    exact Matrix.ext fun i j => by simp only [map_int_to_rat, map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, e]
  refine ⟨_, (q.eval (z₀ : ℤ)).natAbs ^ 2, (Nat.pow_le_pow_left (Int.ofNat_le.1 ?_) 2).trans (le_add_self.trans (b B)), i_two_ge_one.2.2,
    ⟨pow_pos (Int.natAbs_pos.2 h_snd_bound) 2, (isUnit_det_of_right_inverse inv_gamma_mul_eq_one).ne_zero, _, _, q_bracket_bound ▸ d _, (d (-ad D.L ℤ a)).trans (by
      rw [inv_eq_right_inv inv_gamma_mul_eq_one, q_bracket_bound, map_int_to_rat, Matrix.map_neg _ Int.cast_neg]; rfl)⟩, aeval_mem_adjoin_singleton ℚ _,
    fun v => ⟨fun t => ?_, iterate_three_eq_compose v⟩⟩
  · rw [Int.natCast_natAbs, eval_eq_sum_range' (Nat.lt_succ_of_le triple_product_of_t_minus_one_is_zero.1), Finset.sum_range]
    exact transfer_structure_congruence.integral_lift_result.extract_witness_from_existential_bounded_field_degree_framework (fun i => triple_product_of_t_minus_one_is_zero.2 i) fun i => by
      exact_mod_cast (Nat.pow_le_pow_left (u4.trans c.le_succ) _).trans (Nat.pow_le_pow_right c.succ_pos i.is_le)
  have := s1.to_subtype
  obtain ⟨p, hp⟩ := (exists_eval_eq_iff (fun μ : multiplicative_submultiplicative _ => aeval μ.1 (approx_of_leq_R P q z₀)) fun μ => μ.1).2 fun μ ν t => u.inj μ.2 ν.2 (by
    simp only [(aeval_composition_eval_inverse P q z₀ _).1] at t
    exact mul_left_cancel₀ (inv_ne_zero (Rat.cast_ne_zero.2 n)) t)
  have w := aeval_eigenvector_eigenvalue_parametric_polynomial_construction_3 ((galois_descent_framework.galois_eigenvalue_adjoint_action.map_submodule_by_linear (Rat.castHom ℂ) _ v).symm.trans ((congrArg _ t).trans (one_smul ℂ _).symm)) p
  rw [← i0, hp ⟨0, .inl rfl⟩, zero_smul, ex hx H hA (M := aeval ((aeval (ad D.L ℚ (cast_vec_int_to_rat a)) (approx_of_leq_R P q z₀)).map
    (Rat.castHom ℂ)) p) (M' := (ad D.L ℚ (cast_vec_int_to_rat a)).map (Rat.castHom ℂ))
    fun μ m _ v k => (aeval_eigenvector_eigenvalue_parametric_polynomial_construction_3 (transfer_structure_congruence.eigenvalue_polynomial_evaluation.ev (hA.symm ▸ k) _) p).trans (by rw [hp ⟨μ, m⟩, ← k, ← hA]; rfl), ← galois_descent_framework.galois_eigenvalue_adjoint_action.map_submodule_by_linear] at w
  exact funext fun i => Rat.cast_eq_zero.1 (congrFun w i)
end almost_complex_lattice_automorphic.lie_adjugation_intertwining.matrix_eigenspace_communication
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.approximation_data_existence_2
open Matrix Polynomial almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.lie_adjugation_intertwining.matrix_eigenspace_communication
open weight_decomposition_proximity (weight_space_structure)
open weight_decomposition_proximity.pure_shimura_bounds_composite_structure (map_submodule_by_linear good_filter comp_injective_on_functions f_comp_zero rational_cast_mem_iff span_le_iff transform_preserves_nonvanishing_and_bounds_height linear_map_equality_on_spanning_set)
open frobenius_lift_framework (map_int_to_rat is_clearable_by_scaling)
variable {D : data_bundle_almost_complex_lattice_automorphic} {U : nat_le_mul_class D.n} {x y : vec_2 D.n ℝ}
theorem bounded_coefficient_existence_via_ackermann_bound {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) (D : data_bundle_almost_complex_lattice_automorphic) (_ : D.n ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (el : ∃ c ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.apply_to_n (1 + D.n + D.n) c) : ∃ c ≤ fast_growing_bounds_algebraic.A 12 normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.extract_witness_from_existential_bounded_field_degree_framework (fun h => bounded_height_polynomial_existence h D) c := by
  obtain ⟨c, _, E⟩ := el
  obtain ⟨c', reindex_family_via_equiv_structure_transfer_via_reindexing, b⟩ := fast_growing_bounds_algebraic.gl_scaling_invariance.polynomial_eval_growth_bound_lie_algebra_determinant_bounds ((C (c + 1) * ((C D.n * (X + 1) + 2) ^ c * C ((c + 1) ^ c))) ^ 2)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at b reindex_family_via_equiv_structure_transfer_via_reindexing
  refine ⟨c', reindex_family_via_equiv_structure_transfer_via_reindexing.trans (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound), fun x hx a B H k => ?_⟩
  have q_bracket_bound : ad D.L ℚ (cast_vec_int_to_rat a) = map_int_to_rat (ad D.L ℤ a) := (galois_descent_framework.galois_eigenvalue_adjoint_action.map_ad_map (Int.castRingHom ℚ) a).symm
  have hA : (ad D.L ℚ (cast_vec_int_to_rat a)).map (Rat.cast : ℚ → ℂ) = (ad D.L ℤ a).map (Int.castRingHom ℂ) :=
    q_bracket_bound ▸ Matrix.ext fun _ _ => Rat.cast_intCast _
  obtain ⟨s1, s2, cancellation_mod_three⟩ := matrix_eigenspace_communication.closure_transfer_across_spans (ad D.L ℤ a)
  replace E := fun (t : ℕ) (k : ∀ (μ : ℂ) v, (ad D.L ℤ a).map (Int.castRingHom ℂ) *ᵥ v = μ • v → v ≠ 0 → ‖μ‖ ≤ t) =>
    E _ t s1 s2 fun μ m => ⟨(cancellation_mod_three μ m).1, by
      obtain rfl | ⟨v, z, e | e⟩ := m
      exacts [by simp, k μ v e z, norm_neg μ ▸ k _ v (by rw [neg_smul, ← e, neg_mulVec, neg_neg]) z], (cancellation_mod_three μ m).2⟩
  obtain ⟨P, q, m, z₀, u⟩ := E (D.n * (B + 1)) fun μ v e z => (eigenvalue_bound_skew_symmetric (t := B) (posDef_simultaneous_diagonalization_lie (X_mem_domain_of_L hx)) (sc_from_ack hx H) (by
    rw [← ad_trace_bilinear_form, show int_to_rat_coe (cast_vec_int_to_rat a) ⬝ᵥ transpose_relation D.L ℝ *ᵥ int_to_rat_coe (cast_vec_int_to_rat a) = (a ⬝ᵥ transpose_relation D.L ℤ *ᵥ a : ℤ) by
      simp [int_to_rat_coe, cast_vec_int_to_rat, transpose_relation, mulVec, dotProduct]]
    exact_mod_cast k) (by
      rw [ad_real_commutes_with_coe, ← e, ← hA]
      exact congrArg (· *ᵥ v) (Matrix.ext fun _ _ => Complex.ofReal_ratCast _)) z).trans_eq (by push_cast; rfl)
  obtain ⟨-, -, triple_product_of_t_minus_one_is_zero, -, u4, -, h_snd_bound⟩ := u.sz
  have e : ∀ p : ℤ[X], aeval (z₀ : ℚ) p = (p.eval (z₀ : ℤ) : ℤ) := fun p => aeval_algebraMap_apply_eq_algebraMap_eval (z₀ : ℤ) p
  have n : aeval (z₀ : ℚ) q ≠ 0 := e q ▸ Int.cast_ne_zero.2 h_snd_bound
  have n' := (Rat.cast_ne_zero (α := ℂ)).2 n
  have i0 : aeval (0 : ℂ) (approx_of_leq_R P q z₀) = 1 := by rw [(aeval_composition_eval_inverse P q z₀ 0).1, u.zero (.inl rfl), ← (aeval_composition_eval_inverse P q z₀ 0).2, inv_mul_cancel₀ n']
  obtain ⟨i_two_ge_one, inv_gamma_mul_eq_one, -⟩ := lift_map_ring_equiv_compat hx H hA i0 fun μ m ν m' l => by
    have := congrArg (eval ((z₀ : ℚ) : ℂ)) (u.mul μ m ν m' l)
    rw [eval_mul, eval_mul, ← (aeval_composition_eval_inverse P q z₀ 0).2] at this
    rw [(aeval_composition_eval_inverse P q z₀ _).1, (aeval_composition_eval_inverse P q z₀ _).1, (aeval_composition_eval_inverse P q z₀ _).1, mul_mul_mul_comm, ← this]
    field_simp
  have d : ∀ M : sq_matrix D.n ℤ, map_int_to_rat (q.eval (z₀ : ℤ) • (aeval (M.map C) P).map (eval (z₀ : ℤ))) =
      (((q.eval (z₀ : ℤ)).natAbs ^ 2 : ℕ) : ℚ) • aeval (map_int_to_rat M) (approx_of_leq_R P q z₀) := fun M => by
    rw [eval_polynomial_at_pair, smul_smul, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs, ← e, sq, mul_inv_cancel_right₀ n]
    exact Matrix.ext fun i j => by simp only [map_int_to_rat, map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, e]
  refine ⟨_, (q.eval (z₀ : ℤ)).natAbs ^ 2, (Nat.pow_le_pow_left (Int.ofNat_le.1 ?_) 2).trans (b B), i_two_ge_one.2.2,
    ⟨pow_pos (Int.natAbs_pos.2 h_snd_bound) 2, (isUnit_det_of_right_inverse inv_gamma_mul_eq_one).ne_zero, _, _, q_bracket_bound ▸ d _, (d (-ad D.L ℤ a)).trans (by
      rw [inv_eq_right_inv inv_gamma_mul_eq_one, q_bracket_bound, map_int_to_rat, Matrix.map_neg _ Int.cast_neg]; rfl)⟩, i0, hA ▸ fun μ m ν m' t => u.inj m m' (by
    simp only [(aeval_composition_eval_inverse P q z₀ _).1] at t
    exact mul_left_cancel₀ (inv_ne_zero n') t)⟩
  rw [Int.natCast_natAbs, eval_eq_sum_range' (Nat.lt_succ_of_le triple_product_of_t_minus_one_is_zero.1), Finset.sum_range]
  exact transfer_structure_congruence.integral_lift_result.extract_witness_from_existential_bounded_field_degree_framework (fun i => triple_product_of_t_minus_one_is_zero.2 i) fun i => by
    exact_mod_cast (Nat.pow_le_pow_left (u4.trans c.le_succ) _).trans (Nat.pow_le_pow_right c.succ_pos i.is_le)
theorem power_bound_existence (lv : F.theta_abelian_variety_heights) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (action_preserves_subspace_and_rank : F.axiom_equivariance) (approx_norm : fast_growing_bounds_algebraic.bounded_approximation_properties_2.quadratic_bound_property_bounded_approximation_properties_2) (D : data_bundle_almost_complex_lattice_automorphic) {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (mk_derivative_from_leibniz : fast_growing_bounds_algebraic.galois_descent_iterated_bounds.h_structure D normalized_valuation_ratio_diophantine_approximation_and_valuation) :
    ∃ c ≤ fast_growing_bounds_algebraic.A 20 normalized_valuation_ratio_diophantine_approximation_and_valuation, ∀ y U (B : ℕ), D.compatible_tau_lie U y → D.valuation_divisibility_property_bounded_integer_matrix_constructions U B → algebraic_structure_data_centralizer_adjoin_approximation D U → hypothesis_structure_nonzero_weights D U y ((B + 2) ^ c) := by
  have f_preserves_bound := mk_derivative_from_leibniz.tower_one_lower_bound
  have := mk_derivative_from_leibniz.sz.1
  have : normalized_valuation_ratio_diophantine_approximation_and_valuation ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation := le_rfl
  obtain ⟨c, PP, re, -, monomial_inverse_map, -⟩ := fast_growing_bounds_algebraic.galois_descent_iterated_bounds.B.truncated_composition_in_kernel mk_derivative_from_leibniz.red
  obtain ⟨c1, _, sum_of_coefficients⟩ := mk_derivative_from_leibniz.exists_integer_vector_sequence
  obtain ⟨κ, _, approx_norm⟩ : ∃ κ ≤ fast_growing_bounds_algebraic.A 3 normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.extract_witness_from_existential_bounded_field_degree_framework (fun h => minimizing_polynomial_existence h D) κ := ⟨_, by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound, approx_norm D⟩
  obtain ⟨s, _, hs⟩ := fast_growing_bounds_algebraic.galois_descent_iterated_bounds.B.exists_uniform_bound_on_matrix_entries f_preserves_bound mk_derivative_from_leibniz.sz
  obtain ⟨e, el, he⟩ := fast_growing_bounds_algebraic.gl_scaling_invariance.polynomial_eval_growth_bound_lie_algebra_determinant_bounds (C D.n * ((C normalized_valuation_ratio_diophantine_approximation_and_valuation * X ^ 2 + C (D.n + κ) + 2) ^ c1 * (C D.n * (C s *
    (C normalized_valuation_ratio_diophantine_approximation_and_valuation * X ^ 2 + C (D.n + κ) + 2) ^ c1))))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at he el
  refine ⟨e, el.trans (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound), fun y U B o de max_bound_bounded_arithmetic_instances_3_2 => ?_⟩
  obtain ⟨γ, hγ, P, hP, hr⟩ := re y o.1
  have g := group_action_analytic_solution.polynomial_data_structure.membership_implies_condition hγ
  refine conjugate_sandwich_eq_id lv action_preserves_subspace_and_rank g o ?_
  replace o := (bounded_lattice_approximation.transpose_2 lv action_preserves_subspace_and_rank g o).1
  replace de := bounded_lattice_approximation.map_preserves_dependence g de
  replace max_bound_bounded_arithmetic_instances_3_2 : algebraic_structure_data_centralizer_adjoin_approximation D (U.map (int_vec_to_rat γ).mulVecLin) := max_bound_bounded_arithmetic_instances_3_2.elim fun a h => ⟨_, ⟨a, h.1, rfl⟩, fun b k => by
    have e : gl_int_to_matrix_R ℚ γ *ᵥ gl_int_to_matrix_R ℚ γ⁻¹ *ᵥ b = b := by rw [mulVec_mulVec, (gl_int_to_matrix_R_inv γ).1, one_mulVec]
    refine ⟨_, h.2 _ ?_, e⟩
    rw [← one_mulVec (ad D.L ℚ a *ᵥ _), ← (gl_int_to_matrix_R_inv γ).2, ← mulVec_mulVec, parabolic_automorphism_structure.commutator_x (ad_int_equivariance g), e]
    exact (congrArg _ k).trans (mulVec_zero _)⟩
  generalize U.map (int_vec_to_rat γ).mulVecLin = U at o de max_bound_bounded_arithmetic_instances_3_2
  generalize multiplicative_action_instance γ y = y at o hr
  obtain ⟨G, g1, g2, eta2_over_eta3_cubed⟩ := gen le_H_plus_one_times_pi o (max_bound_bounded_arithmetic_instances_3_2.imp fun a h => ⟨h.1, fun b k => Submodule.mem_sup_left (h.2 b k)⟩)
  rw [sup_of_le_left (max_bound_bounded_arithmetic_instances_3_2.elim fun a h b k => h.2 b (mem_iff_ad_zero.1 k a h.1))] at eta2_over_eta3_cubed
  obtain ⟨_, ⟨a, m, rfl⟩, h_is_greatest⟩ := BddAbove.exists_isGreatest_of_nonempty (S := (fun a => matrix_spectrum_cardinality (ad D.L ℂ (matrix_map_subtype a))) '' (U : Set _))
    ⟨D.n, by rintro _ ⟨a, -, rfl⟩; exact spectrum_ncard_le_dim_approximation_data_existence _⟩ ⟨_, 0, U.zero_mem, rfl⟩
  obtain ⟨Q, q_bracket_bound, pm_identity, ev_negation_identity⟩ := approx_norm a
  obtain ⟨t, x, m, p, n, b⟩ := sum_of_coefficients U y _ _ _ o (monomial_inverse_map P hP U y B hr o de).1
    ((MvPolynomial.totalDegree_mul G Q).trans (Nat.add_le_add g1 q_bracket_bound)) (iterate_R_ge_two g2 ⟨a, m, pm_identity⟩)
  rw [map_mul, mul_ne_zero_iff] at n
  replace b : ∀ i, |t i| ≤ ((normalized_valuation_ratio_diophantine_approximation_and_valuation * B ^ 2 + (D.n + κ) + 2) ^ c1 : ℕ) := fun i => by exact_mod_cast b i
  exact ⟨t, x, m, p, (transfer_structure_congruence.integral_lift_result.extract_witness_from_existential_bounded_field_degree_framework b fun i => transfer_structure_congruence.integral_lift_result.extract_witness_from_existential_bounded_field_degree_framework (fun j => (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (hs (i, j)))) b).trans
    (Int.ofNat_le.2 (he B)), eta2_over_eta3_cubed _ p.1 n.1, fun a' m' => (h_is_greatest ⟨a', m', rfl⟩).trans (ev_negation_identity _ n.2)⟩
theorem lie_algebra_main_conclusion (lv : F.theta_abelian_variety_heights) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (action_preserves_subspace_and_rank : F.axiom_equivariance) (t_is_divisible_by_p : valuation_integrality_spectral.nonempty_invariant_subspace) : fast_growing_bounds_algebraic.galois_descent_iterated_bounds.main_claim_40_from_2 := by
  intro approx_norm D normalized_valuation_ratio_diophantine_approximation_and_valuation mk_derivative_from_leibniz twisted_eval_hom
  have f_preserves_bound := mk_derivative_from_leibniz.tower_one_lower_bound
  obtain ⟨c, _, h⟩ := power_bound_existence lv le_H_plus_one_times_pi action_preserves_subspace_and_rank approx_norm D mk_derivative_from_leibniz
  obtain ⟨c', _, el⟩ := bounded_coefficient_existence_via_ackermann_bound f_preserves_bound D mk_derivative_from_leibniz.sz.1 twisted_eval_hom
  refine ⟨(c + 2) * c', by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound, fun y U B am de max_bound_bounded_arithmetic_instances_3_2 => ?_⟩
  obtain ⟨t, x, m, p, b, k, l⟩ := h y U B (strong_implies_weak_condition am) de max_bound_bounded_arithmetic_instances_3_2
  obtain ⟨P, N, n1, shift_two, degree_triple, square_cubic_bound, triple_product_cubic_bound⟩ := el x m.1 t _ (transfer_structure_congruence.bounded_approximation_properties.computable_snd_snd_triple p) b
  rw [transfer_structure_congruence.root_data_structure] at p
  generalize cast_vec_int_to_rat t = t at *
  obtain ⟨𝔱, e, h_ker_char⟩ : ∃ 𝔱 : nat_le_mul_class D.n, 𝔱 = LinearMap.ker (ad D.L ℚ t).mulVecLin ∧ ∀ a, a ∈ 𝔱 ↔ ad D.L ℚ t *ᵥ a = 0 := ⟨_, rfl, fun _ => Iff.rfl⟩
  have A (a) : (ad D.L ℚ a).map (Rat.cast : ℚ → ℂ) = ad D.L ℂ (matrix_map_subtype a) := good_filter (Rat.castHom ℂ) a
  have tt : t ∈ 𝔱 := (h_ker_char t).2 (ad_self_zero t)
  have hd (a) (q : a ∈ 𝔱) : transfer_structure_congruence.spectral_sl2_analytic D x a := p.2 a (k a ((h_ker_char a).1 q)) (by rw [ad_antisymmetric_simultaneous_diagonalization_lie, (h_ker_char a).1 q, neg_zero])
  have image_in_domain (s) : s ∈ cons_bit 𝔱 ↔ ad D.L ℂ (matrix_map_subtype t) *ᵥ s = 0 := ⟨fun q => span_le_iff (V := LinearMap.ker (ad D.L ℂ (matrix_map_subtype t)).mulVecLin) (fun a q =>
    show ad D.L ℂ (matrix_map_subtype t) *ᵥ matrix_map_subtype a = 0 by rw [← good_filter, ← map_submodule_by_linear, (h_ker_char a).1 q, f_comp_zero]) q, fun q => lie_algebra_galois_descent.2 fun φ => (h_ker_char _).2 (funext fun i => by
      simpa [← A, mulVec, dotProduct, ← Rat.smul_def] using congrArg φ (congrFun q i))⟩
  have dg (a) (q : a ∈ 𝔱) := map_complement (B := ad D.L ℂ (matrix_map_subtype a)) fun M z => ex m.1 (hd a q) (A a) fun μ _ _ v w => (z μ v w).trans (zero_mulVec v).symm
  have cm (a) (q : a ∈ 𝔱) : ad D.L ℂ (matrix_map_subtype t) * ad D.L ℂ (matrix_map_subtype a) = ad D.L ℂ (matrix_map_subtype a) * ad D.L ℂ (matrix_map_subtype t) :=
    sub_eq_zero.1 (by rw [← ad_antisymmetry_lie_algebra_adjoint_properties, (image_in_domain _).1 (rational_cast_mem_iff.2 q), ad_zero_simultaneous_diagonalization_lie])
  have on (a) (q : a ∈ 𝔱) := one_2 (cm a q) fun s => by
    rw [← ad_smul_linear_bilinear_symplectic_bounds, ← ad_additive_adjoint_structure_constants, show matrix_map_subtype t + (s : ℂ) • matrix_map_subtype a = matrix_map_subtype (t + s • a) from funext fun i => by simp]
    exact l _ (add_mem p.1 (U.smul_mem s (k a ((h_ker_char a).1 q))))
  have ad_orthogonality (a) (q : a ∈ 𝔱) : ∀ s ∈ cons_bit 𝔱, ad D.L ℂ (matrix_map_subtype a) *ᵥ s = 0 := dg a q _ (fun s w => (image_in_domain _).2 (by
      rw [mulVec_mulVec, cm a q, ← mulVec_mulVec, (image_in_domain s).1 w, mulVec_zero])) fun ν v w z r => by
    by_cases a0 : matrix_map_subtype a = 0
    · rw [a0, ad_zero_simultaneous_diagonalization_lie, zero_mulVec] at r; exact (smul_eq_zero_iff_left z).1 r.symm
    · exact congrArg Prod.snd (on a q (x₁ := (0, ν)) (x₂ := (0, 0)) ⟨v, z, ((image_in_domain v).1 w).trans (zero_smul ℂ v).symm, r⟩
        ⟨_, a0, ((image_in_domain _).1 (rational_cast_mem_iff.2 q)).trans (zero_smul ℂ _).symm, (ad_self_zero _).trans (zero_smul ℂ _).symm⟩ rfl)
  obtain ⟨R⟩ := t_is_divisible_by_p _ D.L ℂ (cons_bit 𝔱) ⟨_, D.mem⟩ (fun s w => span_le_iff (V := LinearMap.ker (ad D.L ℂ s).mulVecLin) fun a q =>
    show ad D.L ℂ s *ᵥ matrix_map_subtype a = 0 by rw [ad_antisymmetric_simultaneous_diagonalization_lie, ad_orthogonality a q s w, neg_zero]) fun s w => (image_in_domain s).2 (dg t tt ((cons_bit 𝔱).comap (ad D.L ℂ (matrix_map_subtype t)).mulVecLin)
      (fun u r => show ad D.L ℂ (matrix_map_subtype t) *ᵥ ad D.L ℂ (matrix_map_subtype t) *ᵥ u ∈ cons_bit 𝔱 by rw [(image_in_domain (ad D.L ℂ (matrix_map_subtype t) *ᵥ u)).1 r]; exact zero_mem _) (fun ν v r z q => by
        have := (image_in_domain (ad D.L ℂ (matrix_map_subtype t) *ᵥ v)).1 r
        rw [q, mulVec_smul, q, smul_smul] at this
        exact mul_self_eq_zero.1 ((smul_eq_zero_iff_left z).1 this)) s
      ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 w _) (rational_cast_mem_iff.2 tt)))
  have int_weight_to_lie (a) (q : a ∈ 𝔱) (j) := ((R.span_covers_top _ (rational_cast_mem_iff.2 q)).2 j).1
  have bi : Function.Injective fun o : Option (Fin R.m) => aeval (o.elim 0 (R.α · (matrix_map_subtype t))) P := by
    have z (j) : R.α j (matrix_map_subtype t) ≠ 0 := fun z => (R.existence_of_commuting_projection j).1 ((R.existence_of_commuting_projection j).2.1.symm.trans ((R.existence_of_commuting_projection j).2.2.2 _ ((image_in_domain _).2 (by
      rw [int_weight_to_lie t tt, z, zero_smul]))))
    have s (o : Option (Fin R.m)) : o.elim 0 (R.α · (matrix_map_subtype t)) ∈ multiplicative_submultiplicative ((ad D.L ℚ t).map (Rat.cast : ℚ → ℂ)) := by
      cases o with
      | none => exact .inl rfl
      | some j => exact .inr ⟨_, (R.existence_of_commuting_projection j).1, .inl (A t ▸ int_weight_to_lie t tt j)⟩
    rintro (_ | i) (_ | j) q <;> replace q := triple_product_cubic_bound (s _) (s _) q
    exacts [rfl, absurd q.symm (z j), absurd q (z i), congrArg some (R.inj i j (span_le_iff (V := LinearMap.eqLocus (R.α i) (R.α j)) fun a w =>
      congrArg Prod.snd (on a w (x₁ := (_, _)) (x₂ := (_, _)) ⟨_, (R.existence_of_commuting_projection i).1, int_weight_to_lie t tt i, int_weight_to_lie a w i⟩ ⟨_, (R.existence_of_commuting_projection j).1, int_weight_to_lie t tt j, int_weight_to_lie a w j⟩ q)))]
  have d0 (s) (w : s ∈ cons_bit 𝔱) := transfer_structure_congruence.eigenvalue_polynomial_evaluation.ev (A := ad D.L ℚ t) (μ := 0) (A t ▸ ((image_in_domain s).1 w).trans (zero_smul ℂ s).symm) P
  have d1 (j) := transfer_structure_congruence.eigenvalue_polynomial_evaluation.ev (A := ad D.L ℚ t) (A t ▸ int_weight_to_lie t tt j) P
  generalize aeval (ad D.L ℚ t) P = δ at *
  have scaling_factor_existence {μ : ℂ} {v} (z : v ≠ 0) (q : δ.map (Rat.cast : ℚ → ℂ) *ᵥ v = μ • v) : aeval μ (minpoly ℚ δ) = 0 := by
    have := transfer_structure_congruence.eigenvalue_polynomial_evaluation.ev q (minpoly ℚ δ)
    rw [minpoly.aeval, Matrix.map_zero _ Rat.cast_zero, zero_mulVec] at this
    exact (smul_eq_zero_iff_left z).1 this.symm
  have us : U ≤ closure_transfer_across_spans D U := fun a q => Submodule.subset_span ⟨1, fun z => Commute.one_left _, a, q, (one_mulVec a).symm⟩
  have trans_basis_subset : 𝔱 ≤ U := fun a q => k a ((h_ker_char a).1 q)
  refine ⟨x, 𝔱, δ, ⟨⟨⟨m.1, e ▸ galois_descent_framework.galois_eigenvalue_adjoint_action.equiv_extension_pointwise_iff.1, e ▸ galois_descent_framework.galois_eigenvalue_adjoint_action.equiv_extension_pointwise_iff.2 x (hd t tt)⟩, le_antisymm (fun a q => (h_ker_char a).2 (mem_iff_ad_zero.1 q t tt))
    fun a q => mem_iff_ad_zero.2 fun s w => comp_injective_on_functions (Rat.castHom ℂ) (by rw [map_submodule_by_linear, good_filter, ad_orthogonality s w _ (rational_cast_mem_iff.2 q), f_comp_zero]), fun a => ⟨fun q =>
      comp_injective_on_functions (Rat.castHom ℂ) ((map_submodule_by_linear _ _ _).trans ((d0 _ (rational_cast_mem_iff.2 q)).trans (by rw [square_cubic_bound, one_smul]))), fun q => rational_cast_mem_iff.1 (transform_preserves_nonvanishing_and_bounds_height R le_rfl fun j =>
        .inl ?_)⟩⟩, ⟨shift_two, ⟨N, weight_decomposition_proximity.pure_shimura_bounds_composite_structure.nat_poly_bound_growth_bound_predicates le_rfl n1, degree_triple⟩, inst_mem_setOf fun r q => weight_decomposition_proximity.pure_shimura_bounds_composite_structure.matrix_eq_of_map_eq (Rat.castHom ℂ) ?_, (rank_in_subset R).trans (Nat.add_le_add_right ?_ _)⟩,
    ⟨m.1, real_span_mono.2 us m.2⟩, trans_basis_subset.trans (us.trans le_sup_left)⟩, trans_basis_subset⟩
  · have s : R.π j * δ.map (Rat.cast : ℚ → ℂ) = aeval (R.α j (matrix_map_subtype t)) P • R.π j := linear_map_equality_on_spanning_set R (fun s w => by
      rw [← mulVec_mulVec, d0 s w, mulVec_smul, smul_mulVec, (R.existence_of_commuting_projection j).2.2.2 s w, smul_zero, smul_zero]) fun i => by
        rw [← mulVec_mulVec, d1, mulVec_smul, smul_mulVec]
        by_cases w : j = i
        · rw [w]
        · rw [(R.existence_of_commuting_projection i).2.2.1 j w, smul_zero, smul_zero]
    have := congrArg (R.π j *ᵥ Rat.castHom ℂ ∘ ·) q
    simp only [map_submodule_by_linear, mulVec_mulVec] at this
    rw [Rat.coe_castHom, s, smul_mulVec] at this
    exact by_contra fun z => Option.some_ne_none j (bi ((smul_left_injective ℂ z (this.trans (one_smul _ _).symm)).trans square_cubic_bound.symm))
  · have w {μ : ℂ} {v} (s : δ.map (Rat.cast : ℚ → ℂ) *ᵥ v = μ • v) : (aeval δ r).map (Rat.cast : ℚ → ℂ) *ᵥ v = (0 : sq_matrix D.n ℂ) *ᵥ v := by
      rw [transfer_structure_congruence.eigenvalue_polynomial_evaluation.ev s, zero_mulVec]; exact smul_eq_zero.2 (or_iff_not_imp_right.2 fun z => q _ (scaling_factor_existence z s))
    rw [weight_decomposition_proximity.pure_shimura_bounds_composite_structure.zero_ring_subsingleton]
    exact linear_map_equality_on_spanning_set R (fun s u => w (d0 s u)) fun j => w (d1 j)
  · refine (Nat.eq_zero_or_pos _).elim (fun z => z.trans_le (Nat.zero_le _)) fun z => Nat.le_sub_one_of_lt ?_
    simpa using degree_2 (minpoly.ne_zero_of_finite ℚ δ) bi fun o => by
      cases o with
      | none => exact scaling_factor_existence (fun q => by simpa [q, (R.co _).2.1] using ((R.co ⟨0, z⟩).2.2 ⟨0, z⟩).1) (d0 _ (R.co ⟨0, z⟩).1)
      | some j => exact scaling_factor_existence (R.existence_of_commuting_projection j).1 (d1 j)
end almost_complex_lattice_automorphic.lie_adjugation_intertwining.approximation_data_existence_2
