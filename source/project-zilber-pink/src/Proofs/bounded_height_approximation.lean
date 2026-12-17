import Proofs.spectrum_eigenvalue_bounds
import Proofs.matrix_rank_lie_submodule
import Proofs.polynomial_function_closure
import Proofs.matrix_spectrum_eigenvalue_bounds
import Proofs.galois_subgroup_conditions

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.approximation_data_existence_2
open Matrix Polynomial almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.lie_adjugation_intertwining.matrix_eigenspace_communication
open weight_decomposition_proximity (weight_space_structure)
open weight_decomposition_proximity.pure_shimura_bounds_composite_structure (map_submodule_by_linear good_filter comp_injective_on_functions f_comp_zero rational_cast_mem_iff span_le_iff transform_preserves_nonvanishing_and_bounds_height linear_map_equality_on_spanning_set)
open frobenius_lift_framework (map_int_to_rat is_clearable_by_scaling)
variable {D : data_bundle_almost_complex_lattice_automorphic} {U : nat_le_mul_class D.n} {x y : vec_2 D.n ℝ}

abbrev matrix_map_subtype {n : ℕ} (a : vec_2 n ℚ) : vec_2 n ℂ := Rat.castHom ℂ ∘ a
theorem bounded_height_polynomial_existence (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (D : data_bundle_almost_complex_lattice_automorphic) : ∃ c : ℕ, ∀ x ∈ D.X, ∀ (a : vec_2 D.n ℤ) (B : ℕ), transfer_structure_congruence.spectral_sl2_analytic D x (cast_vec_int_to_rat a) → |a ⬝ᵥ transpose_relation D.L ℤ *ᵥ a| ≤ B →
    ∃ (P : ℚ[X]) (N : ℕ), N ≤ (B + 2) ^ c ∧ D.Hom D (aeval (ad D.L ℚ (cast_vec_int_to_rat a)) P) ∧ is_clearable_by_scaling N (aeval (ad D.L ℚ (cast_vec_int_to_rat a)) P) ∧
      aeval (0 : ℂ) P = 1 ∧ Set.InjOn (aeval · P) (multiplicative_submultiplicative ((ad D.L ℚ (cast_vec_int_to_rat a)).map (Rat.cast : ℚ → ℂ))) := by
  obtain ⟨c, E⟩ := existence_for_finite_set a2 (1 + D.n + D.n)
  obtain ⟨c', b⟩ := transfer_structure_congruence.integral_lift_result.polynomial_nat_bounded_by_power ((C (c + 1) * ((C D.n * (X + 1) + 2) ^ c * C ((c + 1) ^ c))) ^ 2)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at b
  refine ⟨c', fun x hx a B H k => ?_⟩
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

theorem minimizing_polynomial_existence (approx_norm : spectrum_cardinality_polynomial_characterization_lie_adjugation_intertwining) (D : data_bundle_almost_complex_lattice_automorphic) : ∃ κ, ∀ a, ∃ Q : MvPolynomial (Fin D.n) ℚ, Q.totalDegree ≤ κ ∧ MvPolynomial.eval a Q ≠ 0 ∧
    ∀ t, MvPolynomial.eval t Q ≠ 0 → matrix_spectrum_cardinality (ad D.L ℂ (matrix_map_subtype a)) ≤ matrix_spectrum_cardinality (ad D.L ℂ (matrix_map_subtype t)) := by
  choose 𝒬 h using approx_norm D.n
  choose s s1 s2 using fun m => finite_subset_determines_ideal (𝒬 m)
  obtain ⟨φ, e⟩ : ∃ φ : MvPolynomial (Fin D.n × Fin D.n) ℤ → MvPolynomial (Fin D.n) ℚ, ∀ a Q, MvPolynomial.eval a (φ Q) = 0 ↔
      MvPolynomial.aeval (fun i => ad D.L ℂ (matrix_map_subtype a) i.1 i.2) Q = 0 := ⟨MvPolynomial.aeval fun i => ad D.L _ MvPolynomial.X i.1 i.2, fun a Q => by
    rw [← Rat.cast_eq_zero (α := ℂ), show matrix_map_subtype a = (Rat.castHom ℂ).comp (MvPolynomial.eval a) ∘ MvPolynomial.X from
      funext fun i => by simp, ← good_filter]
    exact Eq.congr_left (MvPolynomial.comp_aeval_apply _ ((Rat.castHom ℂ).comp (MvPolynomial.eval a)).toIntAlgHom Q)⟩
  refine ⟨(Finset.range D.n).sup fun m => (s m).sup fun Q => (φ Q).totalDegree, fun a => ?_⟩
  rcases k : matrix_spectrum_cardinality (ad D.L ℂ (matrix_map_subtype a)) with _ | m
  · exact ⟨1, by simp, by simp, fun _ _ => Nat.zero_le _⟩
  · obtain ⟨Q, p⟩ := not_forall.1 fun p => (k.ge.trans ((h m ℂ _).2 (s2 m _ p))).not_gt m.lt_succ_self
    rw [Classical.not_imp] at p
    exact ⟨φ Q, (Finset.le_sup (f := fun Q => (φ Q).totalDegree) p.1).trans (Finset.le_sup (f := fun m => (s m).sup fun Q =>
      (φ Q).totalDegree) (Finset.mem_range.2 (k.ge.trans (spectrum_ncard_le_dim_approximation_data_existence _)))), mt (e a Q).1 p.2,
      fun t n => not_le.1 fun l => n ((e t Q).2 ((h m ℂ _).1 l Q (s1 m p.1)))⟩

def hypothesis_structure_nonzero_weights (D : data_bundle_almost_complex_lattice_automorphic) (U : nat_le_mul_class D.n) (y : vec_2 D.n ℝ) (B : ℕ) : Prop := ∃ t, ∃ x ∈ D.shifted_set U y, transfer_structure_congruence.root_data_structure D U t x ∧ |t ⬝ᵥ transpose_relation D.L ℤ *ᵥ t| ≤ B ∧
  (∀ b, ad D.L ℚ (cast_vec_int_to_rat t) *ᵥ b = 0 → b ∈ U) ∧ ∀ a ∈ U, matrix_spectrum_cardinality (ad D.L ℂ (matrix_map_subtype a)) ≤ matrix_spectrum_cardinality (ad D.L ℂ (matrix_map_subtype (cast_vec_int_to_rat t)))
theorem conjugate_sandwich_eq_id (lv : F.theta_abelian_variety_heights) (action_preserves_subspace_and_rank : F.axiom_equivariance) {γ : gl_int D.n} (g : preserves_structure D.L D.y₀ γ) (o : D.compatible_tau_lie U y) {B : ℕ}
    (h : hypothesis_structure_nonzero_weights D (U.map (int_vec_to_rat γ).mulVecLin) (multiplicative_action_instance γ y) B) : hypothesis_structure_nonzero_weights D U y B := by
  obtain ⟨t, x, m, p, b, k, l⟩ := h
  rw [← (bounded_lattice_approximation.transpose_2 lv action_preserves_subspace_and_rank g o).2.1] at m
  obtain ⟨x, m, rfl⟩ := m
  obtain ⟨t, rfl⟩ : ∃ s, gl_int_to_matrix_R ℤ γ *ᵥ s = t := ⟨gl_int_to_matrix_R ℤ γ⁻¹ *ᵥ t, by rw [mulVec_mulVec, (gl_int_to_matrix_R_inv γ).1, one_mulVec]⟩
  have e : cast_vec_int_to_rat (gl_int_to_matrix_R ℤ γ *ᵥ t) = gl_int_to_matrix_R ℚ γ *ᵥ cast_vec_int_to_rat t := map_submodule_by_linear (Int.castRingHom ℚ) _ _
  have i {R : Type} [CommRing R] {a b : vec_2 D.n R} (h : gl_int_to_matrix_R R γ *ᵥ a = gl_int_to_matrix_R R γ *ᵥ b) : a = b := by
    rw [← one_mulVec a, ← (gl_int_to_matrix_R_inv γ).2, ← mulVec_mulVec, h, mulVec_mulVec, (gl_int_to_matrix_R_inv γ).2, one_mulVec]
  have u {a} (h : gl_int_to_matrix_R ℚ γ *ᵥ a ∈ U.map (int_vec_to_rat γ).mulVecLin) : a ∈ U := h.elim fun b q => i (R := ℚ) q.2 ▸ q.1
  have v (a) : matrix_spectrum_cardinality (ad D.L ℂ (matrix_map_subtype (gl_int_to_matrix_R ℚ γ *ᵥ a))) = matrix_spectrum_cardinality (ad D.L ℂ (matrix_map_subtype a)) := by
    rw [show matrix_map_subtype (gl_int_to_matrix_R ℚ γ *ᵥ a) = gl_int_to_matrix_R ℂ γ *ᵥ matrix_map_subtype a from (map_submodule_by_linear _ _ _).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => Rat.cast_intCast _)),
      parabolic_automorphism_structure.ad_linear_expansion (ad_int_equivariance g) (gl_int_to_matrix_R_inv γ).1]
    exact congrArg Set.ncard (spectrum.units_conjugate (u := ⟨_, _, (gl_int_to_matrix_R_inv γ).1, (gl_int_to_matrix_R_inv γ).2⟩))
  rw [transfer_structure_congruence.root_data_structure, e] at p
  rw [e] at k l
  refine ⟨t, x, m, ⟨u p.1, fun a q z => i ?_⟩, ?_, fun b z => u (k _ (by rw [← parabolic_automorphism_structure.commutator_x (ad_int_equivariance g), z, mulVec_zero])),
    fun a q => by simpa only [v] using l (gl_int_to_matrix_R ℚ γ *ᵥ a) ⟨a, q, rfl⟩⟩
  · have := p.2 (gl_int_to_matrix_R ℚ γ *ᵥ a) ⟨a, q, rfl⟩ (by rw [← parabolic_automorphism_structure.commutator_x (ad_int_equivariance g), z, mulVec_zero])
    rw [parabolic_automorphism_structure.commutator_x (ad_int_equivariance g), mulVec_zero, ← this, ← coe_matrix_vecMul_commute]
    exact congrArg _ (congrFun (bounded_lattice_approximation.linear_action_on_integer_vector_matches_real_embedding γ) _).symm
  · rwa [← M_invariant_under_int_symplectic g, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
theorem reflexive_relation_implies_property (lv : F.theta_abelian_variety_heights) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (action_preserves_subspace_and_rank : F.axiom_equivariance) (re : self_referential_property) (monomial_inverse_map : def_integral_approximation_bound) (sum_of_coefficients : nonvanishing_integer_point) (approx_norm : spectrum_cardinality_polynomial_characterization_lie_adjugation_intertwining) (D : data_bundle_almost_complex_lattice_automorphic) :
    ∃ c : ℕ, ∀ y U (B : ℕ), D.compatible_tau_lie U y → D.valuation_divisibility_property_bounded_integer_matrix_constructions U B → algebraic_structure_data_centralizer_adjoin_approximation D U → hypothesis_structure_nonzero_weights D U y ((B + 2) ^ c) := by
  obtain ⟨c, PP, c0, re⟩ := re D
  choose K monomial_inverse_map using fun P => transfer_structure_congruence.bounded_approximation_properties.existence_of_bounded_coefficients_bounded_approximation_properties_3 (D := D) monomial_inverse_map P c0
  obtain ⟨c1, sum_of_coefficients⟩ := sum_of_coefficients D
  obtain ⟨κ, approx_norm⟩ := minimizing_polynomial_existence approx_norm D
  obtain ⟨s, hs⟩ := Finite.exists_le fun p : Fin D.n × Fin D.n => (transpose_relation D.L ℤ p.1 p.2).natAbs
  obtain ⟨e, he⟩ := transfer_structure_congruence.integral_lift_result.polynomial_nat_bounded_by_power (C D.n * ((C (PP.sup K) * X ^ 2 + C (D.n + κ) + 2) ^ c1 * (C D.n * (C s *
    (C (PP.sup K) * X ^ 2 + C (D.n + κ) + 2) ^ c1))))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at he
  refine ⟨e, fun y U B o de max_bound_bounded_arithmetic_instances_3_2 => ?_⟩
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
  obtain ⟨t, x, m, p, n, b⟩ := sum_of_coefficients U y _ _ _ o (transfer_structure_congruence.integral_lift_result.mono (monomial_inverse_map P U y B hr o de).1 (Nat.mul_le_mul_right _ (Finset.le_sup hP)))
    ((MvPolynomial.totalDegree_mul G Q).trans (Nat.add_le_add g1 q_bracket_bound)) (iterate_R_ge_two g2 ⟨a, m, pm_identity⟩)
  rw [map_mul, mul_ne_zero_iff] at n
  replace b : ∀ i, |t i| ≤ ((PP.sup K * B ^ 2 + (D.n + κ) + 2) ^ c1 : ℕ) := fun i => by exact_mod_cast b i
  exact ⟨t, x, m, p, (transfer_structure_congruence.integral_lift_result.extract_witness_from_existential_bounded_field_degree_framework b fun i => transfer_structure_congruence.integral_lift_result.extract_witness_from_existential_bounded_field_degree_framework (fun j => (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (hs (i, j)))) b).trans
    (Int.ofNat_le.2 (he B)), eta2_over_eta3_cubed _ p.1 n.1, fun a' m' => (h_is_greatest ⟨a', m', rfl⟩).trans (ev_negation_identity _ n.2)⟩

theorem rank_in_subset {n : ℕ} {L : structure_alt_jac n} {𝔱 : nat_le_mul_class n} (R : weight_space_structure L (cons_bit 𝔱)) : n ≤ R.m + Module.finrank ℚ 𝔱 := by
  have b := Module.finBasis ℚ 𝔱
  simpa using finrank_le_of_span_eq_top (R := ℂ) (v := Sum.elim R.z fun k => matrix_map_subtype (b k).1) (top_unique fun y _ => transform_preserves_nonvanishing_and_bounds_height R (span_le_iff fun a m => by
    rw [show Rat.castHom ℂ ∘ a = ∑ k, (b.repr ⟨a, m⟩ k : ℂ) • matrix_map_subtype (b k).1 from funext fun i => by
      simpa [-Module.Basis.sum_repr] using congrArg (fun z : 𝔱 => (z.1 i : ℂ)) (b.sum_repr ⟨a, m⟩).symm]
    exact sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr k, rfl⟩)) fun j => .inr (Submodule.subset_span ⟨.inl j, rfl⟩))

theorem existence_from_constraints (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (lv : F.theta_abelian_variety_heights) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (action_preserves_subspace_and_rank : F.axiom_equivariance) (re : self_referential_property) (monomial_inverse_map : def_integral_approximation_bound) (sum_of_coefficients : nonvanishing_integer_point) (approx_norm : spectrum_cardinality_polynomial_characterization_lie_adjugation_intertwining) (t_is_divisible_by_p : valuation_integrality_spectral.nonempty_invariant_subspace) : main_claim_40_from_2 := by
  intro D
  obtain ⟨c, h⟩ := reflexive_relation_implies_property lv le_H_plus_one_times_pi action_preserves_subspace_and_rank re monomial_inverse_map sum_of_coefficients approx_norm D
  obtain ⟨c', el⟩ := bounded_height_polynomial_existence a2 D
  refine ⟨(c + 2) * c', fun y U B am de max_bound_bounded_arithmetic_instances_3_2 => ?_⟩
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
