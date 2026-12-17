import Proofs.bounded_diophantine_approx_2

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.R
open Matrix Complex almost_complex_lattice_automorphic.L
open matrix_quadratic_form_bounds (triplet_structure matrix_over fin_g_coproduct symm_implies cast_to_complex tau_matrix extract_row_from_torus toR omega_is_good int_matrix_to_real_matrix_quadratic_form_bounds anti_commutes_with_J conjugate_tau period_domain_axiom_holds_matrix_quadratic_form_bounds helper_lemma)
open matrix_quadratic_form_bounds.torus_fourier_theta_series (real_cast_bound_at_level)
open W (bounded_integral_element_conjecture_hypothesis_coercions nonvanishing_up_to_scalar symplectic_structure over_morphism_component_properties integrality_conditions_main section_data irreducibility_and_nonzero denominators_bounded_by)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (inner_product_of_Z_up proj_second_component integer_cast_bound_at_level)
open good_tuple_structure_polynomial_representation_and_determinant_solvers (special_theta_set)
open matrix_quadratic_form_bounds.gaussian_sum_period_domain.T (determinant_mul_lie_lattice_entry_bounds up toR_jacobian_eq)
open almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.T (clear numerator_map_smul integral_map_commutes_with_reduction)
variable {g : ℕ} {σ σ' : triplet_structure g}

open scoped MatrixOrder in
theorem trace_scaling_relation {ι : Type} [Fintype ι] [DecidableEq ι] {Q N : Matrix ι ι ℝ} (h : Q.PosDef) (n : N.PosSemidef) (v : ι → ℝ) :
    v ⬝ᵥ N *ᵥ v ≤ (Q⁻¹ * N).trace * v ⬝ᵥ Q *ᵥ v := by
  obtain ⟨A, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 n.nonneg
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, ← mul_assoc, trace_mul_comm, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_transpose, trace, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have := posdef_entry_bound h.posSemidef v (Q⁻¹ *ᵥ A i)
  rw [mulVec_mulVec, mul_nonsing_inv _ h.det_pos.ne'.isUnit, one_mulVec, sq, dotProduct_comm v, mul_comm (_ ⬝ᵥ Q *ᵥ v),
    dotProduct_comm _ (A i)] at this
  exact this
theorem mul_bound_bounded_arithmetic_instances_2 {ι d : Type} [Fintype ι] [DecidableEq ι] (F : Matrix ι ι ℤ) (S : Matrix ι d ℤ) :
    (F * S).map (Int.cast : ℤ → ℂ) = complex_exponential_at_rational F * S.map (Int.cast : ℤ → ℂ) := Matrix.map_mul (f := Int.castRingHom ℂ)
theorem trace_bound_transfer (h : σ ∈ symm_implies g) (h' : σ' ∈ symm_implies g) {N : ℕ} {φ : matrix_over g ℚ} (i : delta_approximation_relation N σ σ' φ) : ∃ (Λ : triplet_structure g) (F : matrix_over g ℤ) (q : ℕ),
    tau_matrix σ' * map_ofReal_formula φ = Λ * tau_matrix σ ∧ 0 < q ∧ q ≤ N ∧ Λ.det ≠ 0 ∧ (∀ S, embed_to_r_vector σ' (F * S) = q ^ g * Λ.det * embed_to_r_vector σ S) ∧ ∀ s,
      |(int_matrix_to_real_matrix_quadratic_form_bounds F *ᵥ s) ⬝ᵥ (J (Fin g) ℝ * cast_to_complex σ') *ᵥ (int_matrix_to_real_matrix_quadratic_form_bounds F *ᵥ s)| ≤ N ^ 3 * |s ⬝ᵥ (J (Fin g) ℝ * cast_to_complex σ) *ᵥ s| := by
  obtain ⟨phi_is_nonzero, ⟨q, q0, q_bracket_bound, hq⟩, first_coord_increases, c⟩ := i
  obtain ⟨F, hF : omega_is_good F = _⟩ := clear hq
  have r1 : real_cast_bound_at_level (toR φ) = map_ofReal_formula φ := Matrix.ext fun i j => ofReal_ratCast _
  have e := alpha_mul_x_zero_iff (τ := σ) (Y := tau_matrix σ' * map_ofReal_formula φ) (by
    have := congrArg (fun M => tau_matrix σ' * real_cast_bound_at_level M * extract_row_from_torus σ) c
    simp only [map_mul, r1, ← Matrix.mul_assoc (tau_matrix σ'), (span_covers_top h').2.2.1, Matrix.mul_assoc _ (real_cast_bound_at_level (cast_to_complex σ)), (span_covers_top h).2.1, Matrix.smul_mul,
      Matrix.mul_smul] at this
    refine (smul_eq_zero.1 ?_).resolve_left (mul_ne_zero two_ne_zero I_ne_zero)
    linear_combination (norm := module) this)
  refine ⟨_, F, q, e, q0, q_bracket_bound, left_ne_zero_of_mul (b := (tau_matrix σ * (map_ofReal_formula φ⁻¹ * fromRows (1 : triplet_structure g) (0 : triplet_structure g) :) :).det) ?_, fun S => ?_,
    fun s => ?_⟩
  · rw [← det_mul, ← Matrix.mul_assoc, ← e, Matrix.mul_assoc, ← Matrix.mul_assoc (map_ofReal_formula φ), ← T.mapMatrix_mul, mul_nonsing_inv _ phi_is_nonzero.isUnit,
      ← matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.ring_hom_one_matrix_quadratic_form_bounds_2, integral_map_commutes_with_reduction, map_one, Matrix.one_mul, tau_matrix, fromCols_mul_fromRows]
    simp
  · generalize (tau_matrix σ' * map_ofReal_formula φ).toCols₁ = Λ at e
    rw [embed_to_r_vector, embed_to_r_vector, mul_bound_bounded_arithmetic_instances_2, ← integral_map_commutes_with_reduction, hF, numerator_map_smul,
      Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, e, Matrix.mul_assoc, det_smul, det_mul, Fintype.card_fin, Rat.cast_natCast,
      mul_assoc]
  obtain ⟨-, i_two_ge_one, inv_gamma_mul_eq_one, -⟩ := (period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 σ h
  obtain ⟨-, delta_x_expansion_sum, delta_eq_difference, -⟩ := (period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 σ' h'
  have k : ∀ σ ∈ symm_implies g, ∀ s, |s ⬝ᵥ (J (Fin g) ℝ * cast_to_complex σ) *ᵥ s| = s ⬝ᵥ matrix_quadratic_form_bounds.neg_j_times_tau σ *ᵥ s := fun σ h s => by
    rw [← abs_neg, ← dotProduct_neg, ← neg_mulVec]
    exact abs_of_nonneg (((period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 σ h).2.2.1.posSemidef.dotProduct_mulVec_nonneg s)
  have c2 : (toR φ)ᴴ * matrix_quadratic_form_bounds.neg_j_times_tau σ' * toR φ = matrix_quadratic_form_bounds.neg_j_times_tau σ * -toR (J (Fin g) ℚ * φᵀ * J (Fin g) ℚ * φ) := by
    have := congrArg transpose c
    rw [transpose_mul, transpose_mul] at this
    rw [matrix_quadratic_form_bounds.neg_j_times_tau, matrix_quadratic_form_bounds.neg_j_times_tau, ← eq_neg_of_add_eq_zero_left i_two_ge_one, ← eq_neg_of_add_eq_zero_left delta_x_expansion_sum, conjTranspose_eq_transpose_of_trivial,
      matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.toR_preserves_matrix_mul, matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.toR_preserves_matrix_mul, matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.toR_preserves_matrix_mul, matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.toR_map_jordan_block, show toR φᵀ = (toR φ)ᵀ from rfl]
    linear_combination (norm := noncomm_ring) ((cast_to_complex σ)ᵀ * J_squared (Fin g) ℝ * (toR φ)ᵀ - this) * J (Fin g) ℝ * toR φ
  have := trace_scaling_relation inv_gamma_mul_eq_one (delta_eq_difference.posSemidef.conjTranspose_mul_mul_same (toR φ)) s
  nth_rw 2 [c2] at this
  rw [nonsing_inv_mul_cancel_left _ _ inv_gamma_mul_eq_one.det_pos.ne'.isUnit, trace_neg, matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.toR_preserves_trace, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec, conjTranspose_eq_transpose_of_trivial, vecMul_transpose] at this
  rw [k _ h, k _ h', ← toR_jacobian_eq, hF, matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.toR_map_smul, smul_mulVec, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    Rat.cast_natCast, pow_three, mul_assoc, mul_assoc]
  have s0 : 0 ≤ s ⬝ᵥ matrix_quadratic_form_bounds.neg_j_times_tau σ *ᵥ s := k _ h s ▸ abs_nonneg _
  have s1 : 0 ≤ (toR φ *ᵥ s) ⬝ᵥ matrix_quadratic_form_bounds.neg_j_times_tau σ' *ᵥ toR φ *ᵥ s := k _ h' _ ▸ abs_nonneg _
  gcongr
  exact this.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast first_coord_increases) s0)

theorem secondary_implication_chain_diophantine_approximation_bounds_7_2 : descent_approximation_framework.hypothesis_chain_5 := fun combine_tori matrix_map_subtype complex_analytic_bound is g => by
  obtain ⟨M₀, m0, complex_analytic_bound⟩ := complex_analytic_bound g
  obtain ⟨M₁, m1, is⟩ := is g
  refine ⟨M₀ * M₁, by positivity, fun M hM hd n q p b c₁ => ?_⟩
  obtain ⟨c₂, complex_analytic_bound⟩ := complex_analytic_bound M hM (dvd_of_mul_right_dvd hd)
  obtain ⟨c₃, is⟩ := is M hM (dvd_of_mul_left_dvd hd)
  obtain ⟨c₄, matrix_map_subtype⟩ := matrix_map_subtype n g q
  obtain ⟨h_witness_32, combine_tori⟩ := combine_tori n
  obtain ⟨K, e1, e2, g_inverse_lipschitz⟩ : ∃ K, c₁ ≤ K ∧ 3 + 2 * c₄ ≤ K ∧ 2 * h_witness_32 ≤ K := ⟨c₁ + (3 + 2 * c₄) + 2 * h_witness_32, by omega, by omega, by omega⟩
  obtain ⟨L, f1, f2, l_fixes_vector_c⟩ : ∃ L, (K + 2) * c₁ ≤ L ∧ ((2 * c₄ + 2) * c₂ + 1 + 1 + 2) * c₃ ≤ L ∧ g + b + 1 ≤ L :=
    ⟨(K + 2) * c₁ + ((2 * c₄ + 2) * c₂ + 1 + 1 + 2) * c₃ + (g + b + 1), by omega, by omega, by omega⟩
  refine ⟨L * 5, fun D l l' r r' τ τ' B B₀ 𝒥 h_j_2 γ φ y n1 s1 matrix_right_inverse hB h h' a f f' s i ring_int_embedding wronskian_ne_zero monomial_eval_polynomial_representation_degree => ?_⟩
  have hy : y ∈ symplectic_structure D (over_morphism_component_properties l) := ⟨s.1.1, f⟩
  have hy' : multiplicative_action_instance γ y ∈ symplectic_structure D (over_morphism_component_properties l') := ⟨(action_preserves_height_bound a s.1).1, f'⟩
  obtain ⟨⟨δ, hδ⟩, U⟩ := ((matrix_map_subtype D l r τ B n1 s1 matrix_right_inverse h).2.2 y hy).2 B s.1
  obtain ⟨U, u1, double_submodule_via_product⟩ := U s
  obtain ⟨P, hP⟩ := (combine_tori D B n1 s1 matrix_right_inverse 3 B y s.1).1
  obtain ⟨Λ, F, q₀, i_two_ge_one, q0, q_bracket_bound, h_nonneg_13, inv_gamma_mul_eq_one, iterate_three_eq_compose⟩ := trace_bound_transfer (reindexed_product_function h hy) (reindexed_product_function h' hy') i
  have H := complex_analytic_bound _ (reindexed_product_function h hy) ((B + B + 2) ^ c₄) U (fun A m => ⟨(double_submodule_via_product A m).2.2, (Commute.span_left (by
    rintro _ ⟨A', m', rfl⟩
    exact (determinant_mul_lie_lattice_entry_bounds _ _).symm.trans ((congrArg int_matrix_to_real_matrix_quadratic_form_bounds ((double_submodule_via_product A' m').2.2 A m)).trans (determinant_mul_lie_lattice_entry_bounds _ _))) _ u1).eq,
      by exact_mod_cast (double_submodule_via_product A m).2.1⟩) u1
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 H.1
  obtain ⟨-, s₀, s0, hs⟩ := is _ (reindexed_product_function h hy) _ (reindexed_product_function h' hy') φ B _ Λ (by positivity) i i_two_ge_one H
  obtain ⟨⟨-, t₁, t0, ht⟩, -, t₂, h_t_nonneg, ht'⟩ := monomial_eval_polynomial_representation_degree ((B + 2) ^ K) (Nat.pow_le_pow_right (by omega) e1)
  have e_base_sequence : (0 : ℝ) ≤ B := B.cast_nonneg
  have c0_prime_bound : (2 : ℝ) ≤ B + 2 := by linarith
  have x1 : ∀ k, (B : ℝ) ≤ (B + 2) ^ (k + 1) := fun k => le_trans (by linarith) (le_self_pow₀ (by linarith) k.add_one_ne_zero)
  have n0_times_c0_cubed_bound : ∀ k, ((B : ℝ) + B + 2) ^ k ≤ (B + 2) ^ (2 * k) := fun k =>
    (pow_le_pow_left₀ (by positivity) (by nlinarith) k).trans_eq (pow_mul _ 2 k).symm
  have delta_le_v0_times_two_pow_T : ∀ k ≤ K, ((B : ℝ) + 2) ^ k ≤ ((B + 2) ^ K : ℕ) := fun k l => by push_cast; exact computable_pred_nat_le_computable_function_closure_5 c0_prime_bound l
  obtain ⟨I, hI⟩ := nonvanishing_submatrix (τ y) δ
  obtain ⟨I', hI'⟩ : ∃ I, conditional_select D B₀ y (P.1.submatrix id I) ≠ 0 := by
    have := (pseudo_inverse_decomposition hB hy.1).1
    rw [Matrix.mul_assoc, ← inverse_left_action (P := P⁻¹.1ᵀ) (P' := P.1ᵀ) (M := transpose_relation D.L ℂ * special_theta_set D B₀ y) (by
      rw [← transpose_mul, P.mul_inv, transpose_one]), ← Matrix.mul_assoc, cauchy_binet_formula_diophantine_bounded_representation] at this
    obtain ⟨I, -, k⟩ := Finset.exists_ne_zero_of_sum_ne_zero this
    exact ⟨I, by rw [conditional_select, Matrix.mul_assoc]; exact right_ne_zero_of_mul k⟩
  have v := fun j => (tor_extended_result (reindexed_product_function h hy) δ hδ (I j)).1.trans (n0_times_c0_cubed_bound _)
  have w := fun j => (hP (I' j)).trans ((n0_times_c0_cubed_bound _).trans (delta_le_v0_times_two_pow_T _ g_inverse_lipschitz))
  have a1 := ht (.inl ⟨P.1.submatrix id I', w⟩)
  have a2 := ht (.inr ⟨δ⁻¹.1.submatrix id I, fun j => (v j).trans (delta_le_v0_times_two_pow_T _ (by omega))⟩)
  have a3 := ht' (.inl ⟨γ.1 * P.1.submatrix id I', fun j =>
    ((congrArg _ (matrix_mul_cast_commutes γ.1 (P.1ᵀ (I' j)))).trans (distance_invariant_under_action_diophantine_bounded_representation a y _)).trans_le (w j)⟩)
  have a_le_t_minus_invR_times_J_with_Q := ht' (.inr ⟨F * δ⁻¹.1.submatrix id I, fun j => by
    convert (iterate_three_eq_compose _).trans ((product_bound_by_power_diophantine_bounded_representation c0_prime_bound (pow_le_pow_left₀ e_base_sequence (by linarith) 3) (v j) (abs_nonneg _)).trans (delta_le_v0_times_two_pow_T _ e2)) using 3 <;>
      simp only [int_matrix_to_real_matrix_quadratic_form_bounds, mul_apply, mulVec, dotProduct, Int.cast_sum, Int.cast_mul, funext_iff, map_apply, transpose_apply,
        submatrix_apply, id, implies_true]⟩)
  have ackermann_bound_by_A : conditional_select D B₀ (multiplicative_action_instance γ y) (γ.1 * P.1.submatrix id I') * D.twisted_determinant (integer_cast_bound_at_level D γ) y = conditional_select D B₀ y (P.1.submatrix id I') := by
    obtain ⟨u, g1, g2⟩ := existence_of_transition_matrix hB a hy.1
    rw [conditional_select, conditional_select, ← g2, ← det_mul, Matrix.mul_assoc, ← g1, mul_bound_bounded_arithmetic_instances_2,
      transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (transpose_relation D.L ℂ),
      Matrix.mul_assoc _ _ (complex_exponential_at_rational γ.1), show (complex_exponential_at_rational γ.1)ᵀ * transpose_relation D.L ℂ * complex_exponential_at_rational γ.1 = _ from M_invariant_under_int_symplectic (gamma_in_level3_implies_L_property a)]
  have twisted_determinant := weight_function_nonzero_diophantine_bounded_representation hB a hy.1
  simp only [Sum.elim_inl, Sum.elim_inr, inv_gamma_mul_eq_one] at a1 a2 a3 a_le_t_minus_invR_times_J_with_Q
  rw [← ackermann_bound_by_A] at a1 hI'
  have t : (2 : ℝ) ≤ (B + 2) ^ L := c0_prime_bound.trans (le_self_pow₀ (by linarith) (by omega))
  have d : ∀ k ≤ L, (k : ℝ) ≤ (B + 2) ^ L := fun k l => (nat_le_power_of_two c0_prime_bound k).trans (computable_pred_nat_le_computable_function_closure_5 c0_prime_bound l)
  have m₁ : ∀ {z}, bounded_integral_element_conjecture_hypothesis_coercions ((((B + 2) ^ K : ℕ) + 2) ^ c₁) z → bounded_integral_element_conjecture_hypothesis_coercions (((B + 2) ^ L) ^ 1) z := fun z => W.matrix_determinant_and_nullspace.mono z
    ((up c0_prime_bound (by positivity) (by push_cast; rfl) c₁).trans ((computable_pred_nat_le_computable_function_closure_5 c0_prime_bound f1).trans_eq (pow_one _).symm))
  have m₂ := fun i => house_pow_le_pow_house t (d b (by omega)) (W.matrix_determinant_and_nullspace.mono (hs i) ((up c0_prime_bound (by positivity) ((add_le_add ((up c0_prime_bound (by positivity)
    (by push_cast; exact n0_times_c0_cubed_bound _) c₂).trans (computable_pred_nat_le_computable_function_closure_5 c0_prime_bound (Nat.le_succ _))) (x1 _)).trans (p_ne_two_jet_integral_uniqueness c0_prime_bound _)) c₃).trans ((computable_pred_nat_le_computable_function_closure_5 c0_prime_bound f2).trans_eq (pow_one _).symm)))
  refine ⟨Function.ne_iff.2 ⟨.inr i₀, mul_ne_zero (pow_ne_zero _ twisted_determinant) (mul_ne_zero ring_int_embedding (pow_ne_zero _ hi))⟩,
    s₀ ^ b * (t₁ * conditional_select D B₀ (multiplicative_action_instance γ y) (γ.1 * P.1.submatrix id I') ^ p) * (t₂ * (q₀ ^ g * Λ.det * embed_to_r_vector (τ y) (δ⁻¹.1.submatrix id I)) ^ b),
    by simp [s0, t0, h_t_nonneg, left_ne_zero_of_mul hI', hI, h_nonneg_13, q0.ne'], ?_⟩
  rw [pow_mul]
  rintro (i | i)
  · convert bound_monotone_exponent t (bound_mul_diophantine_approximation_bounds_7 t (bound_mul_diophantine_approximation_bounds_7 t (bound_mul_diophantine_approximation_bounds_7 t (m₁ a3) (m₁ a2)) (m₂ (.inr i))) (house_pow_le_pow_house t (d b (by omega)) (house_pow_le_pow_house t (d g (by omega))
      (hint (k := 1) q₀ (by simpa using (Nat.cast_le.2 q_bracket_bound).trans ((x1 0).trans (computable_pred_nat_le_computable_function_closure_5 c0_prime_bound (by omega)))))))) (k' := 5) using 1
    simp only [Sum.elim_inl, Sum.elim_inr, trace_sequence, Int.cast_natCast]
    ring
  · convert bound_monotone_exponent t (bound_mul_diophantine_approximation_bounds_7 t (bound_mul_diophantine_approximation_bounds_7 t (m₁ a1) (m₁ a_le_t_minus_invR_times_J_with_Q)) (m₂ (.inl i))) (k' := 5) using 1
    simp only [Sum.elim_inl, Sum.elim_inr, trace_sequence, Pi.smul_apply, smul_eq_mul]
    ring

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.R
