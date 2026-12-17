import Proofs.polynomial_growth_bounds_2
import Proofs.transcendence_valuation_bounds_2
import Proofs.poly_height_transcendence
import Proofs.transcendence_valuation_integrality
set_option autoImplicit false
noncomputable section
section
namespace matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.polynomial_height_bounds_2
open MvPolynomial
theorem numeric_inequality_step {m C C' a e : ℕ} (he : e ≤ 64) (ha : a ≤ 2 * C + 5) (h : C' ≤ (512 * 64 ^ m * (e * C + 1)) ^ m) :
    a * C' * e + 1 ≤ (512 * 64 ^ (m + 1) * (C + 1)) ^ (m + 1) := by
  have p : 1 ≤ 64 ^ m := Nat.one_le_pow _ _ (by norm_num)
  have h1 : 512 * 64 ^ m * (e * C + 1) ≤ 512 * 64 ^ (m + 1) * (C + 1) := by
    rw [pow_succ, mul_assoc, mul_assoc, mul_assoc]
    gcongr
    nlinarith
  have h2 := h.trans (Nat.pow_le_pow_left h1 m)
  have h3 : 320 * (C + 1) + 1 ≤ 512 * 64 ^ (m + 1) * (C + 1) := by rw [pow_succ]; nlinarith
  have h4 : 1 ≤ (512 * 64 ^ (m + 1) * (C + 1)) ^ m := Nat.one_le_pow _ _ (by omega)
  rw [pow_succ (512 * 64 ^ (m + 1) * (C + 1))]
  generalize (512 * 64 ^ (m + 1) * (C + 1)) ^ m = V at h2 h4
  have h5 : a * C' * e ≤ 5 * (C + 1) * V * 64 := by gcongr; omega
  nlinarith [Nat.mul_le_mul_left V h3]
theorem prime_base_case_bound (h1 : poly_q) (hS : univariate_substitution_height_bound) (h0 : quotient_ker_one_minus_sigma_mod_range) (h4 : bounded_degree_and_evaluation_matrix) : ∃ e : ℕ, e ≤ 64 ∧ ∀ (m : ℕ) (F : Type) [Field F] [CharZero F]
    [IsAlgClosed F] (S : Fin (m + 1) → F) (f : MvPolynomial (Fin (m + 1)) ℤ) (Y : ℕ), f ≠ 0 → analytic_path_structure f Y → aeval S f = 0 →
    ∃ S' : Fin m → F, ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L) (index_map_2 : Fin m → L)
      (ev : integral_closure_with_rationals T →+* F) (N X Z : ℕ), 2 ≤ X → (Y + 2) * Y + Y ≤ X → presentation_data_descent_data_frobenius_lifting S' X Z T index_map_2 ev N →
      X ≤ X ^ e ∧ ∃ (ξ : Fin (m + 1) → L) (N' : ℕ), presentation_data_descent_data_frobenius_lifting S (X ^ e) Z T ξ ev N' := by
  have p2 := approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.identity_is_polynomial_growth.add approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.identity_is_polynomial_growth
  have pr : approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds _ fun X => scaling_factor_existence (X + X) := ((((((approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const 2).mul p2).mul p2).add p2).add (approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const 1)).add
    (p2.mul ((p2.mul p2).add p2))).add p2
  obtain ⟨e, e₁, he⟩ := approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.ex <| (pr.add (p2.mul p2)).add ((approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const 8).mul approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.identity_is_polynomial_growth)
  refine ⟨e, by rw [e₁]; decide, fun m F _ _ _ S f Y f_i_nonzero hf hS0 => ?_⟩
  clear e₁ pr
  obtain ⟨c, N₁, Q, triangular_action_conditions, hc, nd, imaginary_part_det, lc, hQ, h_unipotent_bound⟩ := apply_equiv_x h1 hS f_i_nonzero hf
  refine ⟨fun j => c 0 * S j.succ - c j.succ * S 0, fun σ L _ _ _ _ T index_map_2 ev N X Z span_of_pair h_proper_analytic_action_2 M => ?_⟩
  have he : scaling_factor_existence (X + X) + (X + X) * (X + X) + 8 * X ≤ X ^ e := he X span_of_pair
  refine ⟨by omega, ?_⟩
  have variable_in_iterated_poly_has_degree_one : ∀ i, c i ≤ 2 ^ X := fun i => up_integer_matrix_bound (hc i).2 (by omega)
  have c0 : (c 0 : L) ≠ 0 := Nat.cast_ne_zero.2 (hc 0).1.ne'
  have h_obtained_2 : (c 0 : F) ≠ 0 := Nat.cast_ne_zero.2 (hc 0).1.ne'
  obtain ⟨w, w_is_grade_zero, w_of_EE_identity⟩ : ∃ w : Fin (m + 1) → L, w 0 = 0 ∧ ∀ j : Fin m, c 0 * w j.succ = index_map_2 j :=
    ⟨Fin.cons 0 fun j => index_map_2 j / c 0, rfl, fun j => mul_div_cancel₀ _ c0⟩
  have weight_bound_mul : 0 < N * c 0 := Nat.mul_pos M.pos (hc 0).1
  have hν := product_of_powers_of_two_bound M.le (variable_in_iterated_poly_has_degree_one 0)
  have hw : ∀ i, bounded_integral_element_conjecture_hypothesis_coercions T ((N * c 0 : ℕ) * w i) (X + X) := Fin.cases (by rw [w_is_grade_zero, mul_zero]; exact height_zero_polynomial_height_bounds_8) fun j => by
    rw [Nat.cast_mul, mul_assoc, w_of_EE_identity]; exact height_monotone_in_index (M.hs j) (Nat.le_add_right _ _)
  have theta_power_homogeneous_poly : ∀ i, w i ∈ integral_closure_with_rationals T := fun i => torsion_free_integral_domain weight_bound_mul (hw i).val_in_ring_of_int
  have valuation_power_set_bound : ∀ i, val ev (w i) + c i * (S 0 / c 0) = S i := Fin.cases (by rw [w_is_grade_zero, val_phi_zero]; field_simp; simp) fun j => by
    have := M.eval_linear_map_equals_eval j
    rw [← w_of_EE_identity, val_map_mul ev (natCast_mem _ _) (theta_power_homogeneous_poly _), val_phi_nat_cast] at this
    field_simp
    linear_combination this
  obtain ⟨p, pm, pd, pc, perm_cond_apply⟩ := monic_polynomial_from_leading_coeff w (s := 0) nd lc triangular_action_conditions (by simp)
  simp only [map_zero, Polynomial.coeff_zero, sub_zero] at pc
  obtain ⟨t, diagonal_torus_element_root_group_frobenius, ht, witt_vector_iterated_verschiebung⟩ := (h0 σ L T M.basis F).2 ev p (S 0 / c 0) pm
    (fun k => pc k ▸ mul_mem (aeval_in_subfield _ theta_power_homogeneous_poly _) (mem_adjoin_of_ratCast T _)) (by
      have a := h_unipotent_bound F (fun i => val ev (w i)) (S 0 / c 0)
      simp only [valuation_power_set_bound] at a
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.natDegree_map_le.trans (nd.trans pd.symm).le))] at a
      have b := congrArg (· * (((N₁ : ℚ)⁻¹ : ℚ) : F)) (a.trans hS0)
      simp only [Finset.sum_mul, zero_mul] at b
      refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) b
      rw [pc, val_map_mul ev (aeval_in_subfield _ theta_power_homogeneous_poly _) (mem_adjoin_of_ratCast T _), val_phi_aeval ev theta_power_homogeneous_poly, val_rational_eq_id, Polynomial.coeff_map, adjoin_aeval_eq]
      ring)
  have hQ' : ∀ k, analytic_path_structure (Q.coeff k) (X + X) := fun k => mv_poly_height_bound_mono (hQ k) (by omega)
  have hr := root_bound h1 h4 M.basis nd (by omega) lc triangular_action_conditions hQ' weight_bound_mul hν hw height_zero_polynomial_height_bounds_8 (by simp) ((perm_cond_apply t).1 ht)
  have hA := power_bound_2pow hν (mv_poly_const_height_bound_iff (lc ▸ hQ' _))
  have mem_A_zero_iff : 0 < (N * c 0) ^ (X + X) * N₁.natAbs := Nat.mul_pos (pow_pos weight_bound_mul _) (Int.natAbs_pos.2 triangular_action_conditions)
  generalize (N * c 0) ^ (X + X) * N₁.natAbs = A at hr hA mem_A_zero_iff
  have sq : (X + X) * (X + X) = 4 * (X * X) := by ring
  refine ⟨fun i => w i + c i * t, N * c 0 * A, M.basis, Nat.mul_pos weight_bound_mul mem_A_zero_iff, up_integer_matrix_bound (product_of_powers_of_two_bound hν hA) (by omega), fun i => ?_,
    fun i => ?_, fun j => ?_, (rank_bounded_by_card _ ?_).2, M.indep⟩
  · have e1 : ((N * c 0 * A : ℕ) : L) * (w i + c i * t) =
        A * ((N * c 0 : ℕ) * w i) + (N * c 0 * c i : ℕ) * (A * t) := by push_cast; ring
    rw [e1]
    exact height_monotone_in_index (integral_add_bounded_approximation_and_integrality (Y := scaling_factor_existence (X + X) + (X + X) * (X + X) + 4 * X) (height_monotone_in_index (height_mul_le_sum (nat_height_bound_polynomial_height_bounds_8 hA) (hw i)) (by omega))
      (height_monotone_in_index (height_mul_le_sum (nat_height_bound_polynomial_height_bounds_8 (product_of_powers_of_two_bound hν (variable_in_iterated_poly_has_degree_one i))) hr) (by omega))) (by omega)
  · rw [val_map_add ev (theta_power_homogeneous_poly i) (mul_mem (natCast_mem _ _) diagonal_torus_element_root_group_frobenius), val_map_mul ev (natCast_mem _ _) diagonal_torus_element_root_group_frobenius, val_phi_nat_cast, witt_vector_iterated_verschiebung, valuation_power_set_bound]
  · obtain ⟨G, hG, gb_result⟩ := M.poly j
    have c0_prime_bound : (X + 1 + 1) * X = X * X + 2 * X := by ring
    refine ⟨_, mv_poly_height_bound_mono (mv_poly_height_bound_aeval hG fun i => mv_poly_binomial_height_bound (variable_in_iterated_poly_has_degree_one 0) (variable_in_iterated_poly_has_degree_one i.succ) i.succ 0) (by omega), ?_⟩
    rw [comp_aeval_apply, ← gb_result]
    congr 2
    funext i
    simp [w_is_grade_zero, ← w_of_EE_identity]
    ring
  · have al : Algebra.IsAlgebraic (kernel_sub T) L := M.basis.isAlgebraic_field
    have := adjoin_finite_algebraic_is_finite_dim (K := kernel_sub T) index_map_2
    have epsilon_fn : ∀ i, w i ∈ IntermediateField.adjoin (kernel_sub T) (Set.range index_map_2) :=
      Fin.cases (w_is_grade_zero ▸ zero_mem _) fun j => by
        rw [eq_div_of_mul_eq c0 ((mul_comm _ _).trans (w_of_EE_identity j))]
        exact div_mem (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩) (natCast_mem _ _)
    have r1 := root_set_adjoin_bound (K := IntermediateField.adjoin (kernel_sub T) (Set.range index_map_2)) pm.ne_zero (fun k => by
      rw [range_subset_of_lt, pc]; exact mul_mem (aeval_in_subfield _ epsilon_fn _) (SubfieldClass.ratCast_mem _ _)) ht
    rw [range_subset_of_lt] at r1
    refine ((adjoin_single_is_finite_dimensional _).trans r1).mono subset_rfl (adjoin_subset_of_subfield (E := (IntermediateField.adjoin _ {t}).toSubfield)
      (fun a => IntermediateField.algebraMap_mem _ (⟨a, IntermediateField.algebraMap_mem _ a⟩ :
        IntermediateField.adjoin (kernel_sub T) (Set.range index_map_2))) (Set.range_subset_iff.2 fun i => add_mem
        (IntermediateField.algebraMap_mem _ (⟨w i, epsilon_fn i⟩ : IntermediateField.adjoin (kernel_sub T) (Set.range index_map_2)))
        (mul_mem (natCast_mem _ _) (IntermediateField.mem_adjoin_simple_self _ t))))
      ((Nat.mul_le_mul (show p.natDegree ≤ X by omega) M.rank).trans (by omega))
theorem existence_of_bounded_constant (h1 : poly_q) (hS : univariate_substitution_height_bound) (h0 : quotient_ker_one_minus_sigma_mod_range) (h4 : bounded_degree_and_evaluation_matrix) : ∀ m C : ℕ, ∃ C' : ℕ, C' ≤ (512 * 64 ^ m * (C + 1)) ^ m ∧
    ∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F] (S : Fin m → F) (P : ℕ),
    2 ≤ P → ∃ (r X : ℕ) (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (T : Fin r → L) (ξ : Fin m → L)
      (ev : integral_closure_with_rationals T →+* F) (N : ℕ), r ≤ m ∧ P ≤ X ∧ X ≤ P ^ C' ∧ presentation_data_descent_data_frobenius_lifting S X (X ^ C) T ξ ev N := by
  obtain ⟨e, b₀, st⟩ := prime_base_case_bound h1 hS h0 h4
  intro m
  induction m with
  | zero =>
    refine fun C => ⟨1, by simp, fun F _ _ _ S P lie_adjoint_and_bilinear_forms => ?_⟩
    obtain ⟨L, _, _, _, T, ev, M⟩ := lifted_polynomial h0 S (Z := P ^ C) lie_adjoint_and_bilinear_forms fun f _ hf => by
      rw [eq_C_of_isEmpty f] at hf ⊢
      rw [show f.coeff 0 = 0 by simpa using hf, map_zero]
    exact ⟨0, P, L, _, _, inferInstance, T, T, ev, 1, le_rfl, le_rfl, by simp, M⟩
  | succ m ih =>
    intro C
    obtain ⟨C', b₁, ih⟩ := ih (e * C)
    have weierstrass_rhs_toK : approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds C fun P => P ^ C := fun _ _ => le_rfl
    obtain ⟨a, e₁, ha⟩ := approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.ex <| (((weierstrass_rhs_toK.add (approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const 2)).mul weierstrass_rhs_toK).add weierstrass_rhs_toK).add approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.identity_is_polynomial_growth
    refine ⟨a * C' * e + 1, numeric_inequality_step b₀ (by omega) b₁, fun F _ _ _ S P lie_adjoint_and_bilinear_forms => ?_⟩
    clear e₁ b₁
    by_cases h : Indep S (P ^ C)
    · obtain ⟨L, _, _, _, T, ev, M⟩ := lifted_polynomial h0 S lie_adjoint_and_bilinear_forms h
      exact ⟨m + 1, P, L, _, _, inferInstance, T, T, ev, 1, le_rfl, le_rfl, Nat.le_self_pow (by omega) P, M⟩
    unfold Indep at h
    push Not at h
    obtain ⟨f, hf, e0, f_i_nonzero⟩ := h
    obtain ⟨S', st⟩ := st m F S f _ f_i_nonzero hf e0
    have ha : (P ^ C + 2) * P ^ C + P ^ C + P ≤ P ^ a := ha P lie_adjoint_and_bilinear_forms
    obtain ⟨r, X, L, _, _, _, T, index_map_2, ev, N, multiplicative_theta_operator_algebra, compose_polynomial_with_arg, adjoint_kernel_and_exponential_coordinate_bounds, M⟩ := ih F S' (P ^ a) (by omega)
    obtain ⟨st_decompose, ξ, N', M'⟩ := st _ L T index_map_2 ev N X _ (by omega) (by omega) M
    rw [pow_mul] at M'
    refine ⟨r, X ^ e, L, _, _, inferInstance, T, ξ, ev, N', by omega, by omega, ?_, M'⟩
    refine (Nat.pow_le_pow_left adjoint_kernel_and_exponential_coordinate_bounds e).trans ?_
    rw [← pow_mul, ← pow_mul, ← mul_assoc]
    exact Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
theorem main_bounded_degree_extension (h1 : poly_q) (hS : univariate_substitution_height_bound) (h0 : quotient_ker_one_minus_sigma_mod_range) (h4 : bounded_degree_and_evaluation_matrix) : bounded_degree_extension_property_transcendence_valuation_bounds := fun m C R₀ hR hm₀ hC₀ =>
  let ⟨C', b, h⟩ := existence_of_bounded_constant h1 hS h0 h4 m C
  ⟨C', b.trans (by
    have index_three := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.le_R_implies_le_E 0 hm₀)
    have bound_iterated := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.le_R_implies_le_E 0 hC₀)
    refine approximation_growth_bounds.up (approximation_growth_bounds.approximate_function (k := 0) hR ?_)
    repeat' first
      | with_reducible exact index_three _
      | with_reducible exact bound_iterated _
      | with_reducible apply approximation_growth_bounds.Le.add
      | with_reducible apply approximation_growth_bounds.Le.mul
      | with_reducible apply approximation_growth_bounds.Le.pow
      | with_reducible apply approximation_growth_bounds.Le.le_factorial
      | with_reducible apply approximation_growth_bounds.Le.max
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.nat_ceil_bound_bounded_arithmetic_instances_3
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.add
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.mul
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.pow
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.max
      | with_reducible apply approximation_growth_bounds.Le.le_step_two_product_cardinality
      | with_reducible apply approximation_growth_bounds.Le.le_step_three_product_cardinality
      | (apply approximation_growth_bounds.Le.self_2; decide)
      | (apply approximation_growth_bounds.abs_le_iterated_F.self_2; norm_num; done)), h⟩
end matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.polynomial_height_bounds_2
end

section
namespace matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds
open Polynomial
variable {σ τ L : Type} [Field L] [CharZero L] {T : σ → L}
theorem final_nonvanishing_or_extension (p1 : poly_q) (sh : univariate_substitution_height_bound) (h3 : ideal_generation_bounds) (reduction_coordinate_height_dichotomy : height_bounds_and_monotonicity) (semiconjugacy_from_eigenvalue : bounded_degree_extension_property_transcendence_valuation_bounds) : nonvanishing_or_extension_property_transcendence_valuation_bounds := by
  intro m C R₀ hR hm₀ hC₀
  let theta_composed_with_alpha : ℕ → ℕ := fun X => (X * X + 2) * (X * X) + (X + 1) * X + X * X + X + 3
  let spec_inclusion_to_invertible_subalgebra : ℕ → ℕ := fun X => 8 * (theta_composed_with_alpha X * theta_composed_with_alpha X)
  obtain ⟨c, b₀, hc⟩ : ∃ c, c ≤ R₀ ∧ ∀ W, 2 ≤ W → (fun X => 4 * (spec_inclusion_to_invertible_subalgebra X * X) + 4 * (X * theta_composed_with_alpha X) + 4 * theta_composed_with_alpha X) W ≤ W ^ c := by
    have off_diag_param := approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.identity_is_polynomial_growth.mul approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.identity_is_polynomial_growth
    have A_j_is_valid_bound : approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds _ theta_composed_with_alpha := (((((off_diag_param.add (approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const 2)).mul off_diag_param).add ((approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.identity_is_polynomial_growth.add (approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const 1)).mul approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.identity_is_polynomial_growth)).add off_diag_param).add
      approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.identity_is_polynomial_growth).add (approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const 3)
    refine ⟨_, ?_, (((approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const 4).mul (((approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const 8).mul (A_j_is_valid_bound.mul A_j_is_valid_bound)).mul approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.identity_is_polynomial_growth)).add ((approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const 4).mul (approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.identity_is_polynomial_growth.mul A_j_is_valid_bound))).add
      ((approximation_growth_bounds.polynomial_growth_bound_approximation_growth_bounds.const 4).mul A_j_is_valid_bound)⟩
    exact le_trans (by decide) hR
  obtain ⟨C', b₁, semiconjugacy_from_eigenvalue⟩ := semiconjugacy_from_eigenvalue m (c * (C + 1)) _ (hR.E 1) (approximation_growth_bounds.le_R_implies_le_E 1 hm₀) (by
    have index_three := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.le_R_implies_le_E 0 b₀)
    have bound_iterated := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.le_R_implies_le_E 0 hC₀)
    refine approximation_growth_bounds.up (approximation_growth_bounds.approximate_function (k := 0) hR ?_)
    repeat' first
      | with_reducible exact index_three _
      | with_reducible exact bound_iterated _
      | with_reducible apply approximation_growth_bounds.Le.add
      | with_reducible apply approximation_growth_bounds.Le.mul
      | with_reducible apply approximation_growth_bounds.Le.pow
      | with_reducible apply approximation_growth_bounds.Le.le_factorial
      | with_reducible apply approximation_growth_bounds.Le.max
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.nat_ceil_bound_bounded_arithmetic_instances_3
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.add
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.mul
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.pow
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.max
      | with_reducible apply approximation_growth_bounds.Le.le_step_two_product_cardinality
      | with_reducible apply approximation_growth_bounds.Le.le_step_three_product_cardinality
      | (apply approximation_growth_bounds.Le.self_2; decide)
      | (apply approximation_growth_bounds.abs_le_iterated_F.self_2; norm_num; done))
  rw [approximation_growth_bounds.E_add_cancel] at b₁
  refine ⟨C' * c, (by
    have index_three := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.le_R_implies_le_E 4 b₀)
    have bound_iterated := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 4) b₁)
    refine approximation_growth_bounds.up (approximation_growth_bounds.approximate_function (k := 4) hR ?_)
    repeat' first
      | with_reducible exact index_three _
      | with_reducible exact bound_iterated _
      | with_reducible apply approximation_growth_bounds.Le.add
      | with_reducible apply approximation_growth_bounds.Le.mul
      | with_reducible apply approximation_growth_bounds.Le.pow
      | with_reducible apply approximation_growth_bounds.Le.le_factorial
      | with_reducible apply approximation_growth_bounds.Le.max
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.nat_ceil_bound_bounded_arithmetic_instances_3
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.add
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.mul
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.pow
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.max
      | with_reducible apply approximation_growth_bounds.Le.le_step_two_product_cardinality
      | with_reducible apply approximation_growth_bounds.Le.le_step_three_product_cardinality
      | (apply approximation_growth_bounds.Le.self_2; decide)
      | (apply approximation_growth_bounds.abs_le_iterated_F.self_2; norm_num; done)), ?_⟩
  clear b₁
  intro F _ _ _ S i₀ P hS hP
  obtain ⟨r, X, L, _, _, _, T, ξ, ev, N, multiplicative_theta_operator_algebra, compose_polynomial_with_arg, adjoint_kernel_and_exponential_coordinate_bounds, M⟩ := semiconjugacy_from_eigenvalue F S P hP
  have hc : 4 * (spec_inclusion_to_invertible_subalgebra X * X) + 4 * (X * theta_composed_with_alpha X) + 4 * theta_composed_with_alpha X ≤ X ^ c := hc X (by omega)
  have x2 : X ^ c ≤ P ^ (C' * c) := by rw [pow_mul]; exact Nat.pow_le_pow_left adjoint_kernel_and_exponential_coordinate_bounds c
  have hA : theta_composed_with_alpha X = (X * X + 2) * (X * X) + (X + 1) * X + X * X + X + 3 := rfl
  have hB : spec_inclusion_to_invertible_subalgebra X = 8 * (theta_composed_with_alpha X * theta_composed_with_alpha X) := rfl
  generalize theta_composed_with_alpha X = A at *
  have := M.basis.isAlgebraic_field
  choose quadratic_form_bound_span sc_from_growth gb_result using M.poly
  have xi_in_closure : ∀ i, ξ i ∈ integral_closure_with_rationals T := fun i => mem_of_nat_mul M.pos (M.hs i).val_in_ring_of_int
  have : FiniteDimensional (kernel_sub T) (IntermediateField.adjoin (kernel_sub T) (Set.range ξ)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have dg : degree_2 T (N * ξ i₀) ≤ X := (minpoly_degree_bounded_by_finrank_transcendence_valuation_bounds (mul_mem (natCast_mem _ N)
    (IntermediateField.subset_adjoin (kernel_sub T) _ (Set.mem_range_self i₀)))).trans M.rank
  obtain ⟨p, -, pd, perm_cond_apply, embed_to_r_vector⟩ := h3 _ L T M.basis _ (M.hs i₀).1
  have embed_to_r_vector : ∀ k, integer_matrix_properties (p.coeff k) (X * X) (2 ^ ((X + 1) * X)) := fun k => (embed_to_r_vector X _ (one_le_two_pow_nat X) (M.hs i₀) k).mono
    (Nat.mul_le_mul_right X (by omega)) ((shift_le_out.iterate_R_ge_two X).pow dg).2
  have germ_at_zero : p.coeff 0 ≠ 0 := fun e => by
    have h := congrArg (coeff · 0) perm_cond_apply
    simp only [coeff_map, e, map_zero] at h
    have := (minpoly.coeff_zero_eq_zero (Algebra.IsIntegral.isIntegral _)).1 ((map_eq_zero _).1 h.symm)
    exact hS (by rw [← M.eval_linear_map_equals_eval, (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 M.pos.ne'), val_phi_zero])
  have cG : ∀ f, MvPolynomial.aeval ξ (MvPolynomial.aeval quadratic_form_bound_span f) = eval_ring_hom_transcendence_valuation_bounds_3 T f := fun f => by
    rw [MvPolynomial.comp_aeval_apply]; simp only [gb_result]; rfl
  have bN := shift_le_out.of_exists_and_bound M.le
  have xA := Nat.mul_le_mul_left X (show X * X ≤ A by omega)
  obtain ⟨Q, sQ, modular_e4⟩ : ∃ Q, integer_matrix_properties Q (X ^ c) (2 ^ X ^ c) ∧ eval_ring_hom_transcendence_valuation_bounds_3 T (p.coeff 0) = ξ i₀ * MvPolynomial.aeval ξ Q := by
    have scaled_partial_sum_probabilistic_independence_bounds_3 : ∀ n : ℤ, n.natAbs = N → integer_matrix_properties (MvPolynomial.C n : MvPolynomial (Fin m) ℤ) 0 (2 ^ X) := fun n hn =>
      (integer_matrix_properties.C n).mono le_rfl (by rw [← Int.cast_abs, ← Nat.cast_natAbs, hn]; exact bN.2)
    refine ⟨MvPolynomial.C (-N : ℤ) * ∑ k ∈ Finset.range X, MvPolynomial.aeval quadratic_form_bound_span (p.coeff (k + 1)) *
      (MvPolynomial.C (N : ℤ) * MvPolynomial.X i₀) ^ k, ((scaled_partial_sum_probabilistic_independence_bounds_3 _ (by simp)).mul (integer_matrix_properties.height_sum_le_bounded_arithmetic_instances_3 _ fun k hk =>
        ((embed_to_r_vector (k + 1)).comp (one_le_two_pow_nat X) sc_from_growth).mul ((((scaled_partial_sum_probabilistic_independence_bounds_3 _ (by simp)).mul (integer_matrix_properties.X i₀)).pow k).mono (D' := X) (B' := 2 ^ (X * X))
          (by simpa using (Finset.mem_range.1 hk).le)
          (by rw [mul_one]; exact ((shift_le_out.top_level_sigma_equals_base X).pow (Finset.mem_range.1 hk).le).2)))).mono (by omega)
      (((shift_le_out.top_level_sigma_equals_base X).mul ((shift_le_out.lift_compat_map_eq (Finset.card_range X).le).mul (((shift_le_out.top_level_sigma_equals_base _).mul ((shift_le_out.top_level_sigma_equals_base X).pow le_rfl)).mul
        (shift_le_out.top_level_sigma_equals_base _)))).le (by omega)), ?_⟩
    have e : p.eval₂ (eval_ring_hom_transcendence_valuation_bounds_3 T) (N * ξ i₀) = 0 := by rw [← eval_map, perm_cond_apply, eval_map_algebraMap, minpoly.aeval]
    rw [eval₂_eq_sum_range' _ (show p.natDegree < X + 1 by omega), Finset.sum_range_succ', pow_zero, mul_one] at e
    simp only [map_mul, map_sum, map_pow, cG, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Finset.mul_sum]
    rw [eq_neg_of_add_eq_zero_right e, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by simp; ring
  have frame_at_zero_iff := embed_to_r_vector 0
  generalize p.coeff 0 = G at germ_at_zero modular_e4 frame_at_zero_iff
  by_cases d0 : G.totalDegree = 0
  · obtain ⟨g, hg⟩ : ∃ g, G = MvPolynomial.C g := ⟨_, MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 d0⟩
    refine .inl ⟨g, Q, fun e => germ_at_zero (by rw [hg, e, map_zero]), ?_, ?_⟩
    · have := ((hg ▸ frame_at_zero_iff : integer_matrix_properties (MvPolynomial.C g) _ _).mono le_rfl ((shift_le_out.top_level_sigma_equals_base _).le (b := P ^ (C' * c)) (by omega)))
        0 1 le_rfl (by simp)
      have h : |(g : ℝ)| ≤ 2 ^ P ^ (C' * c) := by simpa using this
      exact_mod_cast h
    · have := congrArg (val ev) modular_e4
      rw [hg, val_map_mul ev (xi_in_closure _) (aeval_in_subfield _ xi_in_closure Q), val_phi_aeval ev xi_in_closure] at this
      simpa [M.eval_linear_map_equals_eval] using this
  obtain rfl | ⟨n, rfl⟩ := r.eq_zero_or_eq_succ_pred.imp id fun e => (⟨_, e⟩ : ∃ n, r = n + 1)
  · exact absurd (by rw [MvPolynomial.eq_C_of_isEmpty G, MvPolynomial.totalDegree_C]) d0
  obtain ⟨e, ν, weight_bound_mul, he, q_bracket_bound, pm_identity, ev_negation_identity⟩ := sh _ G germ_at_zero
  have cone_membership_divisibility := (p1 _ _ _ _ frame_at_zero_iff).1
  let H : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℤ := Fin.cons G fun j =>
    MvPolynomial.C (e 0 : ℤ) * MvPolynomial.X j.succ - MvPolynomial.C (e j.succ : ℤ) * MvPolynomial.X 0
  have transformed_z : ∀ j, integer_matrix_properties (H j) A (2 ^ A) := by
    have : ∀ i k : Fin (n + 1), integer_matrix_properties (MvPolynomial.C (e i : ℤ) * MvPolynomial.X k) A (2 ^ (X * X + 1)) := fun i k =>
      ((integer_matrix_properties.C _).mul (integer_matrix_properties.X k)).mono (by omega) (by simpa using (shift_le_out.lift_compat_map_eq ((he i).2.trans (Nat.succ_le_succ cone_membership_divisibility))).2)
    exact Fin.cases (frame_at_zero_iff.mono (by omega) ((shift_le_out.top_level_sigma_equals_base _).le (by omega))) fun j =>
      ((this _ _).sub_2 (this _ _)).mono le_rfl (((shift_le_out.top_level_sigma_equals_base _).add (shift_le_out.top_level_sigma_equals_base _)).le (by omega))
  let T' : Fin (n + 1) → L := fun j => eval_ring_hom_transcendence_valuation_bounds_3 T (H j)
  let b : Fin (n + 1) → L := Fin.cons 0 fun j => T' j.succ / e 0
  have e0 : (e 0 : L) ≠ 0 := Nat.cast_ne_zero.2 (by have := (he 0).1; omega)
  have eT : ∀ i, T i = b i + e i * (T 0 / e 0) := Fin.cases (by simp [b]; field_simp) fun j => by
    simp [b, T', H]; field_simp; ring
  have eval_at_point_derivation_wronskian_galois_invariance := aeval_shift_commutes e G b (T 0 / e 0)
  simp only [← eT] at eval_at_point_derivation_wronskian_galois_invariance
  change _ = T' 0 at eval_at_point_derivation_wronskian_galois_invariance
  obtain ⟨N', n0, n1, shift_two⟩ := approximate_function (T := T') p1 (b := b) (c := e) (N := e 0) (X := A) (by omega) (he 0).1
    (((he 0).2.trans (by omega)).trans Nat.lt_two_pow_self.le) (Fin.cases (by simpa [b] using lattice_reindexing_linear_maps.integrable_zero_2 (by positivity))
      fun j => by simpa [b, mul_div_cancel₀ _ e0] using (lattice_reindexing_linear_maps.projection_2 (T := T') j.succ).mono (by omega) (one_le_two_pow_nat A))
    (fun i => (he i).2.trans (by omega)) weight_bound_mul (Nat.pos_of_ne_zero d0) (by omega) q_bracket_bound pm_identity (fun k => (ev_negation_identity _ _ frame_at_zero_iff k).mono
      (by omega) (by
        have := (((shift_le_out.lift_compat_map_eq (le_refl (X * X + 2))).pow (le_refl (X * X))).mul (shift_le_out.top_level_sigma_equals_base ((X + 1) * X))).le (b := A) (by omega)
        exact_mod_cast this)) ((lattice_reindexing_linear_maps.projection_2 0).mono (by omega) (one_le_two_pow_nat A)) eval_at_point_derivation_wronskian_galois_invariance
  simp only [← eT, ← hB] at n1 shift_two
  have bounded_growth_subalgebra : ∀ i, T i ∈ integral_closure_with_rationals T' := fun i => mem_of_nat_mul n0 (shift_two i).val_in_ring_of_int
  have eA : integral_closure_with_rationals T' = integral_closure_with_rationals T := le_antisymm
    (fun a ha => mem_iff_valuation_subring_transcendence_valuation_bounds_3.2 fun O h1 h2 => mem_iff_valuation_subring_transcendence_valuation_bounds_3.1 ha O (fun j => aeval_in_subfield O h1 _) h2)
    fun a ha => mem_iff_valuation_subring_transcendence_valuation_bounds_3.2 fun O h1 h2 => mem_iff_valuation_subring_transcendence_valuation_bounds_3.1 ha O (fun j => mem_iff_valuation_subring_transcendence_valuation_bounds_3.1 (bounded_growth_subalgebra j) O h1 h2) h2
  have bs := shift_y M.basis bounded_growth_subalgebra
  obtain ⟨eval2_vanishing_specialized, homogeneous_form_eval_diophantine_approximation_main_2⟩ : ∃ eval2_vanishing_specialized : integral_closure_with_rationals T' →+* F, ∀ a, val eval2_vanishing_specialized a = val ev a := by
    rw [eA]; exact ⟨ev, fun _ => rfl⟩
  have matrix_right_inverse : kernel_sub T' ≤ kernel_sub T := le_of_T_in_A fun j => aeval_in_subfield _ (mem_adjoin_range_T T) _
  have matrix_left_inverse : kernel_sub T ≤ kernel_sub ξ := le_of_T_in_A fun j => gb_result j ▸ aeval_in_subfield _ (mem_adjoin_range_T ξ) _
  have witt_frobenius_correction_poly : ∀ i, b i ∈ kernel_sub T' := Fin.cases (zero_mem _) fun j => div_mem (mem_adjoin_range_T T' _) (natCast_mem _ _)
  have bN' := shift_le_out.of_exists_and_bound n1
  refine .inr ⟨n, X ^ c, L, _, ‹_›, ‹_›, T', ξ, eval2_vanishing_specialized, N' ^ X * N, multiplicative_theta_operator_algebra, by omega, x2, ⟨bs, Nat.mul_pos (pow_pos n0 X) M.pos,
    by exact_mod_cast ((bN'.pow (le_refl X)).mul bN).le (b := X ^ c) (by omega), fun i => ?_,
    fun i => (homogeneous_form_eval_diophantine_approximation_main_2 _).trans (M.eval_linear_map_equals_eval i), fun j => ⟨_, ((transformed_z j).comp (one_le_two_pow_nat X) sc_from_growth).mono (by omega)
      (((shift_le_out.top_level_sigma_equals_base A).mul ((shift_le_out.top_level_sigma_equals_base X).pow le_rfl)).le (by omega)), cG _⟩, ?_, fun f sf hf => ?_⟩, Q, sQ, modular_e4⟩
  · rw [Nat.cast_mul, mul_assoc]
    exact (scaling n0 (one_le_two_pow_nat _) shift_two ((reduction_coordinate_height_dichotomy _ L T M.basis _ X _ (one_le_two_pow_nat X)).1 (M.hs i)) (eA ▸ (M.hs i).2)).mono (by omega)
      (((bN'.pow le_rfl).mul ((shift_le_out.top_level_sigma_equals_base X).mul ((shift_le_out.top_level_sigma_equals_base _).pow le_rfl))).le (by omega))
  · have r1 := rank_bounded_by_card matrix_right_inverse (div_mem (mem_adjoin_range_T T 0) (natCast_mem _ (e 0))) witt_frobenius_correction_poly eT (p := map (eval_ring_hom_transcendence_valuation_bounds_3 b) _ - Polynomial.C (T' 0))
      (fun h => by
        have := congrArg (coeff · G.totalDegree) h
        simp only [coeff_sub, coeff_map, pm_identity, coeff_C_of_ne_zero d0] at this
        simp [weight_bound_mul] at this)
      (fun k => by
        rw [coeff_sub, coeff_map, coeff_C]
        exact sub_mem (aeval_in_subfield _ witt_frobenius_correction_poly _) (by split_ifs; exacts [mem_adjoin_range_T T' 0, zero_mem _]))
      ((eval_sub _ _ _).trans (sub_eq_zero.2 (((eval_map _ _).trans eval_at_point_derivation_wronskian_galois_invariance).trans eval_C.symm)))
    rw [natDegree_sub_C] at r1
    have r2 := M.rank
    rw [as_sum_smul matrix_left_inverse] at r2
    rw [as_sum_smul (matrix_right_inverse.trans matrix_left_inverse), ← IntermediateField.relfinrank_mul_relfinrank matrix_right_inverse matrix_left_inverse, mul_comm]
    exact (Nat.mul_le_mul r2 (r1.trans (natDegree_map_le.trans (q_bracket_bound.trans_le cone_membership_divisibility)))).trans (by omega)
  · have integer_matrix_one : (A + 1) * (X ^ c) ^ C ≤ X ^ (c * (C + 1)) := by
      rw [pow_mul, pow_succ']; exact Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at integer_matrix_one
    have := M.indep _ ((sf.comp (one_le_two_pow_nat A) transformed_z).mono (by omega) (((shift_le_out.top_level_sigma_equals_base _).mul ((shift_le_out.top_level_sigma_equals_base A).pow le_rfl)).le (by omega))) (by
      rw [MvPolynomial.comp_aeval_apply, ← hf]
      simp only [homogeneous_form_eval_diophantine_approximation_main_2]
      simp only [T', adjoin_aeval_eq, val_phi_aeval ev (mem_adjoin_of_mem_transcendence_valuation_bounds T)])
    refine alg_indep_injective bs.1 ?_
    have h := congrArg (MvPolynomial.aeval T) this
    rw [MvPolynomial.comp_aeval_apply] at h
    exact h.trans ((map_zero _).trans (map_zero _).symm)
end matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds
end
