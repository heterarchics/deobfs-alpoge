import Proofs.unitary_pigeonhole
import Proofs.multiplicative_character_bound_2

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.isderm_structure
open Matrix Polynomial
open L (parabolic_automorphism_structure)
open frobenius_lift_framework (OpSubgroupStructure map_int_to_rat is_clearable_by_scaling)
open expressible_by_small_shifted_circuit (scaling_factor_existence conjugates_finite)
open fast_growing_bounds_algebraic.inductive_growth_and_conjugacy_bounds (factorial_power_bound_inductive_growth_and_conjugacy_bounds recurrence_seq)
theorem automorphism_preserves_commuting_representation (map_preserves_matrix : E.nilpotent_exp_approximation) (aut : expressible_by_small_shifted_circuit.unit_eigenvalue_condition) : fast_growing_bounds_algebraic.inductive_growth_and_conjugacy_bounds.main_inductive_step_prop := fun D C p hp e h3 main_result_step_three c2 abs_le_one_cases r₀ c₁ c' implies_E finsupp_of_tuple red property_downward height_zero_real hc
    P b γ u E f x W 𝔱 δ₀ δ bs mk lie_subalgebra_from_embedding span_of_algebra_map_image => by
  replace property_downward := property_downward.2
  have submatrix_2 := denominator_bound_for_units D.n (factorial_power_bound_inductive_growth_and_conjugacy_bounds D.n) (mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
  generalize recurrence_seq D.n (factorial_power_bound_inductive_growth_and_conjugacy_bounds D.n) = linear_bound_coefficient at submatrix_2 hc
  obtain ⟨f_i_nonzero, -, hδ, cubic_derivation_witness, ⟨N, -, h_extension_2⟩, ⟨-, -, A, -, dA, -⟩, h_val_ext, fr⟩ := span_of_algebra_map_image.frob
  have m_divisible_by_three : ∀ M, 0 < M → M.Coprime p → OpSubgroupStructure p (3 * M) := fun M a b => ⟨by omega, dvd_mul_right _ _, (K.abs_le_one_cases h3).mul_left b⟩
  obtain ⟨w, lw⟩ := K.ultralimit hp.out (fun M => semiconj_map p (map_int_to_rat (W (3 * M)).1)) fun M M' a b c => congruent_mod_N_iff_map_zmod hp.out fun i j => (Int.natCast_dvd_natCast.2
    (dvd_mul_left M 3)).trans ((span_of_algebra_map_image.galois_equivariant_pair_implies_approx_sequence _ (m_divisible_by_three M (Nat.pos_of_dvd_of_pos c a) (b.coprime_dvd_left c))).2 _ (m_divisible_by_three M' a b) (mul_dvd_mul_left 3 c) i j)
  have wK := K.unit_in_level_set h3 fun M a b => ⟨_, (span_of_algebra_map_image.galois_equivariant_pair_implies_approx_sequence _ (m_divisible_by_three M a b)).1, lw M a b⟩
  replace lw : ∀ M, OpSubgroupStructure p M → p_adic_approximation_p_adic_valuation_galois_2 M (semiconj_map p (map_int_to_rat (W M).1)) w := fun M l => equiv_iff_valuation.2 fun q =>
    (equiv_iff_valuation.1 (congruent_mod_N_iff_map_zmod hp.out ((span_of_algebra_map_image.galois_equivariant_pair_implies_approx_sequence M l).2 _ (m_divisible_by_three M l.1 l.2.2) (dvd_mul_left _ _))) q).trans (equiv_iff_valuation.1 (lw M l.1 l.2.2) q)
  obtain ⟨⟨w, rfl⟩, alpha_mul_w_zero⟩ := (property_downward _ wK.1).1
  obtain ⟨γ, rfl⟩ := (property_downward _ bs.2.2.2.1.1).1.1
  have downward_map := order_three_implies_order_one wK
  have abs_le_one_cases : expressible_by_small_shifted_circuit.norm_bounded_by_p_adic_valuation_galois_2 3 δ 1 := by
    obtain ⟨d, B, a, k⟩ := span_of_algebra_map_image.one 0
    obtain ⟨-, -, w_of_EE_identity, w_of_WEx_identity, -⟩ := C.wf _ _ _ _ mk
    simp only [zero_add, pow_one] at k
    choose Z one_point_weighted_sum_probabilistic_independence_bounds using fun i j => dvd_sub (w_of_EE_identity i j) (w_of_WEx_identity 3 _ (by omega) (dvd_mul_right 3 r₀) i j)
    generalize u (3 * r₀) = v at *
    generalize W (3 * r₀) = V at *
    have z : v - 1 = (3 : ℤ) • of Z := Matrix.ext fun i j => (by simp : _ = _).trans (one_point_weighted_sum_probabilistic_independence_bounds i j)
    refine ⟨d, V⁻¹.1 * ((r₀ : ℤ) • B + (d : ℤ) • ((∑ i ∈ Finset.range c₁, v ^ i) * of Z * V.1)), a.coprime_mul_right_right, ?_⟩
    rw [eq_add_of_sub_eq (geom_sum_mul v c₁).symm, z, mul_smul_comm, add_mul, one_mul, smul_mul_assoc] at k
    generalize (∑ i ∈ Finset.range c₁, v ^ i) * of Z * V.1 = Y at k
    rw [mul_integral_extension_automorphism_2, ← mul_smul_comm]
    refine ((filter_mul_step (Int.castRingHom ℚ) V).inv_mul_cancel_left _).symm.trans (congrArg (map_int_to_rat V⁻¹.1 * ·) (show map_int_to_rat V.1 * _ = _ from ?_))
    rw [mul_smul_comm, mul_sub, mul_one]
    generalize map_int_to_rat V.1 * δ = T at k
    ext i j
    have := congrFun₂ k i j
    simp only [map_int_to_rat, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.map_apply, smul_eq_mul] at this ⊢
    push_cast at this ⊢
    linear_combination this
  obtain ⟨-, s, n1, mp⟩ := aut D x span_of_algebra_map_image.tor.1.1 δ hδ.1 h_extension_2.2.1 (fixed_point_eigenvalue_one span_of_algebra_map_image.tor.1.2.2 cubic_derivation_witness)
  have fr : w.1 * semiconj_map p δ ^ f = γ.1 ^ (c₁ * f) * w.1 := prime_gt_three_implies_equal hp.out h3 fun M l => equiv_iff_valuation.2 fun q => by
    have i := congruence_from_coprime_scaling (q := q) (N := 1) (fun k => q.2 ((Nat.prime_dvd_prime_iff_eq q.1.2 hp.out).1 (q.1.2.dvd_of_dvd_pow k)))
      ⟨A, by rwa [Nat.cast_one, one_smul]⟩
    have k := equiv_iff_valuation.1 (equiv_of_eqv hp.out (fr M l)) q
    rw [map_preserves_multiplication_p_adic_valuation_galois_2, mul_integral_extension_automorphism_2, map_preserves_multiplication_p_adic_valuation_galois_2, int_map_pow_eq_pow, map_pow_eq_pow_p_adic_valuation_galois_2_3, map_pow_eq_pow_p_adic_valuation_galois_2_3] at k
    rw [Nat.cast_one, one_smul, map_pow_eq_pow_p_adic_valuation_galois_2_3] at i
    have a := equiv_iff_valuation.1 (lw M l) q
    exact ((a.symm.sandwich_mul_distrib (integral_zero_diff (norm_nonneg _)) (norm_nonneg _) (unit_norm_condition_at_one_iff.1 downward_map q).1 i).trans k).trans (((equiv_iff_valuation.1 (lie_subalgebra_from_embedding M l.1 l.2.2) q).integral_pow_diff
      (norm_nonneg _) (int_reduction_norm_bounded _) lie_subalgebra_from_embedding.int _).sandwich_mul_distrib a (norm_nonneg _) ((int_reduction_norm_bounded _).pow _) (unit_norm_condition_at_one_iff.1 downward_map q).1)
  have cm : ∀ y : (sq_matrix D.n ℚ)ˣ, y.1 ∈ Algebra.adjoin ℚ {δ} → ∀ η, η = 1 ∨ definable_by_bounded_degree_polynomials e γ 1 η → Commute (w⁻¹ * η * w) (rational_units_to_U_map p y) := fun y m η c =>
    Units.ext (preservation s abs_le_one_cases f_i_nonzero (by
      rw [← w.inv_mul_cancel_left (_ ^ f), fr, ← mul_assoc]
      exact Commute.units_val (((c.elim (· ▸ .one_left _) (·.2.1)).pow_right (c₁ * f)).map (MulAut.conj w⁻¹))) m)
  have coefficient_true_branch : (1 : U D.n p).1 ∈ transfer_structure_congruence D p ∧ approximable_by_witness P (P.mul_preservation (1 : U D.n p).1) ∧ Commute γ 1 := by
    obtain ⟨-, ⟨_, -, -, -, -, _, _, ⟨-, ok, -⟩, -⟩, -⟩ := bs
    exact ⟨K.special_set_subset_of_target K.zero_set_in_family, (one_p_adic_valuation_galois_2_2 (P := P)).symm ▸ (red.1 P ok).1, .one_right _⟩
  have nat_poly_bound_growth_bound_predicates : ∀ {i j}, i ≤ j → p ^ i ≤ p ^ j := Nat.pow_le_pow_right hp.out.pos
  refine ⟨fun _ => ⟨δ, Algebra.self_mem_adjoin_singleton _ _, Algebra.self_mem_adjoin_singleton _ _, hδ, ?_, p ^ c₁, nat_poly_bound_growth_bound_predicates (by omega),
    pow_pos hp.out.pos _, Nat.cast_pow (α := ℚ) p c₁ ▸ h_val_ext⟩, trivial⟩
  have iR : ∀ b ∈ triangular_group_structure δ, ‖b‖ = 1 ∧ IsIntegral ℤ ((p ^ c₁ : ℕ) * b) := fun b m => ⟨n1 b (right_mul_end.1 m), by
    have := expressible_by_small_shifted_circuit.factorial_scalar_matrix_integral (P := (p : ℚ) ^ c₁ • X) (right_mul_end.1 m) (by rwa [map_smul, aeval_X])
    rwa [map_smul, aeval_X, Rat.smul_def, Rat.cast_pow, Rat.cast_natCast, ← Nat.cast_pow] at this⟩
  obtain ⟨N₁, n0, hN⟩ := expressible_by_small_shifted_circuit.den s
  replace submatrix_2 := fun Q matrix_auxiliary_linear_relation_existence => submatrix_2 p _ ((1 * p) ^ main_result_step_three) Q δ s abs_le_one_cases (pow_pos hp.out.pos c₁) (by positivity) matrix_auxiliary_linear_relation_existence iR fun t y F a l => by
    obtain ⟨i, inverse_right_mul_eq_one, j, three_p_pow_j_pos, ne, k⟩ := pigeonhole_eigenvalue_collision map_preserves_matrix implies_E h3 finsupp_of_tuple wK.1 downward_map (g := w) (N₁ := N₁) ⟨⟨b, bs⟩, coefficient_true_branch, alpha_mul_w_zero, ((unit_val_is_unit_conjugate (α := 1) (condition_implies_p_adic_valuation_galois_2 (K.norm_one_is_unit n0))).mul downward_map).of_exists_and_bound
      (by rw [map_one, one_mul]), fun q => (unit_norm_condition_at_one_iff.1 ((downward_map.action_preserves_membership.mul (order_three_implies_order_one bs.2.2.2.1)).mul downward_map) q).1, (downward_map.action_preserves_membership.mul downward_map).of_exists_and_bound (by rw [mul_one])⟩ wK.1 (integrality_submonoid δ)
      (by rintro _ ⟨y, hy, rfl⟩; exact (hN y fun b m => Submonoid.mem_iInf.1 hy ⟨b, right_mul_end.2 m⟩).imp fun _ => Eq.symm) t y F (fun i m =>
        let ⟨⟨f_i_nonzero, P, a', b⟩, c⟩ := a i m; ⟨⟨b ▸ (mp P a').1.2.2, (aut D x span_of_algebra_map_image.tor.1.1 _ (b ▸ (mp P a').1.2.2.1)
          ((isUnit_iff_isUnit_det _).1 (y i).isUnit).ne_zero (fixed_point_eigenvalue_one span_of_algebra_map_image.tor.1.2.2 fun z k => b ▸ (mp P a').2 z (cubic_derivation_witness z k))).2.1, f_i_nonzero, fun j m' =>
          let ⟨⟨_, P', _, b'⟩, _⟩ := a j m'
          (show Commute (y j) (y i) from Units.ext (show (y j).1 * (y i).1 = (y i).1 * (y j).1 by
            rw [b, b', ← map_mul, mul_comm, map_mul])).map (rational_units_to_U_map p)⟩, cm _ (b ▸ aeval_mem_adjoin_singleton _ _), c⟩) l
    exact ⟨i, inverse_right_mul_eq_one, j, three_p_pow_j_pos, ne, fun q a => (by group : w⁻¹ * (w * rational_units_to_U_map p ((y i ^ factorial_power_bound_inductive_growth_and_conjugacy_bounds D.n)⁻¹ * y j ^ factorial_power_bound_inductive_growth_and_conjugacy_bounds D.n) * w⁻¹) * w = rational_units_to_U_map p ((y i ^ factorial_power_bound_inductive_growth_and_conjugacy_bounds D.n)⁻¹ * y j ^ factorial_power_bound_inductive_growth_and_conjugacy_bounds D.n)) ▸ (k q a).1⟩
  obtain ⟨F, Δ, a1, -, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ := submatrix_2 p (by omega)
  obtain ⟨F', Δ', -, bound_iterated, -, card_le_two_pow_T, block_matrix_assembly, le_two_pow_T⟩ := submatrix_2 (p * F) (by nlinarith)
  have k : ∀ o ∈ integrality_submonoid δ, ∃ j, ∀ i, ∃ A, map_int_to_rat A = ((Δ * Δ' * p ^ (j + i) : ℕ) : ℚ) • o := fun o m => by
    obtain ⟨j, A, k⟩ := equiv_from_data (p := p) (α := ((Δ * Δ' : ℕ) : ℚ) • o) (β := 0) one_pos (by
      rw [map_eq_cast_ring_hom_map 0, map_zero, map_commutes_with_nsmul, Nat.cast_mul]
      refine unit_criterion_iff.2 fun q => ?_
      by_cases c : q.1.1 ∣ F
      · rw [mul_smul]
        exact ((iff_exists_scaled a3).2 (le_two_pow_T q (fun c' => q.1.2.not_dvd_one (bound_iterated.gcd_eq_one ▸ Nat.dvd_gcd c' (c.mul_left p))) o m)).mono
          ((mul_one _).trans_le (nat_le_pow_T q _))
      · rw [mul_comm, mul_smul]
        exact ((iff_exists_scaled card_le_two_pow_T).2 (ackermann_bound_by_A q c o m)).mono ((mul_one _).trans_le (nat_le_pow_T q _)))
    rw [sub_zero, Nat.cast_one, one_smul] at k
    exact ⟨j, fun i => ⟨_, (coe_int_smul_compat (p ^ i) A).trans (by rw [← k, smul_smul, smul_smul]; congr 1; push_cast; ring)⟩⟩
  obtain ⟨y, P', one_le_y_x, y2, h_zero_set_cover⟩ := lift_mul_invariance s (x := (·.1)) (P := X) (fun _ _ _ => id)
    (fun b => norm_ne_zero_iff.1 ((iR b b.2).1 ▸ one_ne_zero)) fun _ => aeval_X _
  obtain ⟨j, matrix_right_inverse⟩ := k _ (label_set (P := X) fun b => (aeval_X (R := ℚ) b.1).symm ▸ (iR b b.2).2)
  obtain ⟨j', matrix_left_inverse⟩ := k _ (label_set (P := P') fun b => by
    rw [h_zero_set_cover, Complex.inv_eq_conj (iR b b.2).1]; exact (iR _ (right_mul_end.2 (expressible_by_small_shifted_circuit.ring_equiv_preserves_roots starRingAut (right_mul_end.1 b.2)))).2)
  obtain ⟨A, matrix_right_inverse⟩ := matrix_right_inverse j'
  obtain ⟨B, matrix_left_inverse⟩ := matrix_left_inverse j
  rw [← y2, coe_units_inv, one_le_y_x, add_comm] at matrix_left_inverse
  rw [aeval_X, smul_smul, ← Nat.cast_mul, mul_assoc, ← pow_add] at matrix_right_inverse matrix_left_inverse
  refine ⟨Δ * Δ', ?_, _, by positivity, h_extension_2.2.1, A, B, matrix_right_inverse, matrix_left_inverse⟩
  rw [show p * F * (1 * p) ^ main_result_step_three * p ^ c₁ = F * p ^ (1 + main_result_step_three + c₁) by ring] at block_matrix_assembly
  rw [show p * (1 * p) ^ main_result_step_three * p ^ c₁ = p ^ (1 + main_result_step_three + c₁) by ring] at a2 a_le_t_minus_invR_times_J_with_Q
  refine (Nat.mul_le_mul a_le_t_minus_invR_times_J_with_Q (block_matrix_assembly.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ a2) _))).trans ?_
  rw [← pow_succ, ← pow_mul _ (linear_bound_coefficient + 1), ← pow_add, ← pow_mul]
  exact nat_poly_bound_growth_bound_predicates (by omega)

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.isderm_structure
