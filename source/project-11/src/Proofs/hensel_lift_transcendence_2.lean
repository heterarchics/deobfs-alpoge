import Proofs.hensel_lift_transcendence_3
import Proofs.directional_derivations_rule

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.hensel_lift_transcendence
open MvPolynomial directional_derivations

private abbrev nonvanishing_index_type_hensel_lift_transcendence {d N : ℕ} (a : Fin d → ℚ) (ξ : Fin N → MvPolynomial (Fin d) ℤ) : Type :=
  {i // aeval a (ξ i) ≠ 0}

private abbrev extended_index_sum_type {d N : ℕ} (r : ℕ) (a : Fin d → ℚ)
    (ξ : Fin N → MvPolynomial (Fin d) ℤ) : Type :=
  Fin r ⊕ (Unit ⊕ nonvanishing_index_type_hensel_lift_transcendence a ξ)

section System
variable {Y b s r d N : ℕ} {a : Fin d → ℚ} (S : number_field_height_closure.galois_descent_data_galois_descent_heights Y b s r a)
  (ξ : Fin N → MvPolynomial (Fin d) ℤ)

private def shift (i : Fin r) : ℤ := if scaled_left_sum S i = 0 then 1 else 0

private def shift_variable_poly (i : Fin r) : MvPolynomial (Fin s ⊕ extended_index_sum_type r a ξ) ℤ :=
  X (.inr (.inl i)) - C (shift S i)

private def substituted_equation (i : Fin r) : MvPolynomial (Fin s ⊕ extended_index_sum_type r a ξ) ℤ :=
  (S.eqn i).sum fun k P => rename Sum.inl P * shift_variable_poly S ξ i ^ k

private def linear_form_polynomial_hensel_lift_main_2 (l : Fin d) : MvPolynomial (Fin s ⊕ extended_index_sum_type r a ξ) ℤ :=
  ∑ k, C (S.scale * S.right l (.inl k)) * X (.inl k) + ∑ i, C (S.right l (.inr i)) * shift_variable_poly S ξ i

private def constraint_poly_hensel_lift_transcendence (c : ℕ) : extended_index_sum_type r a ξ → MvPolynomial (Fin s ⊕ extended_index_sum_type r a ξ) ℤ
  | .inl i => substituted_equation S ξ i
  | .inr (.inl _) => X (.inr (.inr (.inl ()))) - C 2
  | .inr (.inr k) => C (S.scale ^ c) * X (.inr (.inr (.inr k))) - aeval (linear_form_polynomial_hensel_lift_main_2 S ξ)
                       (directional_derivations.reindex_mvpoly S.scale c (ξ k.1))

private def lift_to_away_den : Fin s ⊕ extended_index_sum_type r a ξ → ℚ
  | .inl j => S.restrict_evaluation_to_finset j
  | .inr (.inl i) => scaled_left_sum S i + shift S i
  | .inr (.inr (.inl _)) => 2
  | .inr (.inr (.inr k)) => aeval a (ξ k.1)

private def derivative_assignment (w : Fin s → Fin r → ℚ) (j : Fin s) : Fin s ⊕ extended_index_sum_type r a ξ → ℚ
  | .inl l => if j = l then 1 else 0
  | .inr (.inl i) => w j i
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr k)) => ∑ l, aeval a (pderiv l (ξ k.1)) * right_coefficient_correction S w j l

private def ratio_mod_p (i : Fin r) : ℚ := (S.eqn i).sum fun k P =>
    aeval S.restrict_evaluation_to_finset P * (k * scaled_left_sum S i ^ (k - 1))

private theorem eqn_derivative_eval_eq (i : Fin r) :
    ratio_mod_p S i = (S.eqn i).derivative.eval₂ (aeval S.restrict_evaluation_to_finset).toRingHom (scaled_left_sum S i) := by
  rw [Polynomial.derivative_apply, Polynomial.sum_def, Polynomial.eval₂_finsetSum, ratio_mod_p,
      Polynomial.sum_def]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, map_mul, map_natCast]
  simp
  ring

private theorem left_right_inverse_hensel_lift_main_2 (l : Fin d) :
    ∑ m, (S.right l m : ℚ) * ∑ l', (S.left m l' : ℚ) * a l' = a l := by
  have h1 : ∀ l', ∑ m, (S.right l m : ℚ) * S.left m l' = if l = l' then 1 else 0 := by
    intro l'
    have h := congrFun (congrFun S.inv.2.1 l) l'
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    split_ifs at h ⊢ <;> exact_mod_cast h
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, h1]
  simp

private theorem base_var_eval_at_solution (i : Fin r) : aeval (lift_to_away_den S ξ) (shift_variable_poly S ξ i) = scaled_left_sum S i := by
  simp [shift_variable_poly, lift_to_away_den]

private theorem rename_inl_eval_eq (P : MvPolynomial (Fin s) ℤ) :
    aeval (lift_to_away_den S ξ) (rename Sum.inl P) = aeval S.restrict_evaluation_to_finset P := by
  rw [aeval_rename]
  rfl

private theorem aeval_linear_eq_scale (l : Fin d) : aeval (lift_to_away_den S ξ) (linear_form_polynomial_hensel_lift_main_2 S ξ l) = S.scale * a l := by
  rw [← left_right_inverse_hensel_lift_main_2 S l, Fintype.sum_sum_type]
  simp only [linear_form_polynomial_hensel_lift_main_2, map_add, map_sum, map_mul, map_intCast, aeval_X, base_var_eval_at_solution,
    eq_intCast, lift_to_away_den, number_field_height_closure.galois_descent_data_galois_descent_heights.restrict_evaluation_to_finset, scaled_left_sum, mul_add, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ => ?_ <;> ring

private theorem aeval_base_constraint_zero (i : Fin r) : aeval (lift_to_away_den S ξ) (substituted_equation S ξ i) = 0 := by
  have h := (S.monic_height_bound i).2.2
  rw [Polynomial.eval₂_eq_sum] at h
  simp only [substituted_equation, Polynomial.sum_def, map_sum, map_mul, map_pow, rename_inl_eval_eq,
      base_var_eval_at_solution]
  exact h

private theorem jacobian_base_constraint (v : Fin s ⊕ extended_index_sum_type r a ξ → ℚ) (i : Fin r) :
    directional_derivative_form_directional_derivations (lift_to_away_den S ξ) v (substituted_equation S ξ i) =
      (S.eqn i).sum (fun k P => (∑ l, aeval S.restrict_evaluation_to_finset (pderiv l P) * v (.inl l)) * scaled_left_sum S
        i ^ k) + ratio_mod_p S i * v (.inr (.inl i)) := by
  have hr : ∀ P : MvPolynomial (Fin s) ℤ,
      directional_derivative_form_directional_derivations (lift_to_away_den S ξ) v (rename Sum.inl P) = ∑ l,
          aeval S.restrict_evaluation_to_finset (pderiv l P) * v (.inl l) := by
    intro P
    have he : rename Sum.inl P = aeval (fun m =>
        (X (Sum.inl m) : MvPolynomial (Fin s ⊕ extended_index_sum_type r a ξ) ℤ)) P := by
      induction P using MvPolynomial.induction_on with
      | C z => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p m h => simp only [map_mul, rename_X, aeval_X, h]
    rw [he]
    have hp : (fun m => lift_to_away_den S ξ (Sum.inl m)) = S.restrict_evaluation_to_finset := funext fun _ => rfl
    rw [derivation_aeval_expansion]
    simp only [aeval_X, derivation_variable_directional_derivations, hp]
  have hs : directional_derivative_form_directional_derivations (lift_to_away_den S ξ) v (shift_variable_poly S ξ i) = v (.inr (.inl i)) := by
    rw [shift_variable_poly, directional_form_subtractive, derivation_variable_directional_derivations, derivation_const_zero_directional_derivations, sub_zero]
  simp only [substituted_equation, ratio_mod_p, Polynomial.sum_def, derivation_sum, derivation_product_rule_derivation_norm_properties, derivation_power_rule_derivation_norm_properties, hr, hs,
    map_pow, rename_inl_eval_eq, base_var_eval_at_solution, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  simp_rw [← mul_assoc]
  ring

private theorem jacobian_linear_poly (v : Fin s ⊕ extended_index_sum_type r a ξ → ℚ) (l : Fin d) :
    directional_derivative_form_directional_derivations (lift_to_away_den S ξ) v (linear_form_polynomial_hensel_lift_main_2 S ξ l) =
      ∑ k, (S.scale : ℚ) * S.right l (.inl k) * v (.inl k) + ∑ i,
          (S.right l (.inr i) : ℚ) * v (.inr (.inl i)) := by
  simp only [linear_form_polynomial_hensel_lift_main_2, shift_variable_poly, directional_form_additive, derivation_sum, derivation_constant_multiple, directional_form_subtractive, derivation_variable_directional_derivations,
    derivation_const_zero_directional_derivations, sub_zero]
  push_cast
  rfl

private theorem higher_order_eqn_vanishes {c : ℕ} (hξ : ∀ i, (ξ i).totalDegree ≤ c) (i : extended_index_sum_type r a ξ) :
    aeval (lift_to_away_den S ξ) (constraint_poly_hensel_lift_transcendence S ξ c i) = 0 := by
  rcases i with i | _ | k
  · exact aeval_base_constraint_zero S ξ i
  · simp [constraint_poly_hensel_lift_transcendence, lift_to_away_den]
  · simp only [constraint_poly_hensel_lift_transcendence, map_sub, map_mul, aeval_C, aeval_X, subst_then_aeval_eq_eval, aeval_linear_eq_scale, lift_to_away_den]
    rw [show (fun l => (S.scale : ℚ) * a l) = fun l => algebraMap ℤ ℚ S.scale * a l from rfl,
      scaled_polynomial_eval_directional_derivations _ (hξ k.1)]
    simp

private theorem jacobian_scaled_constraint (c : ℕ) (v : Fin s ⊕ extended_index_sum_type r a ξ → ℚ) (k : nonvanishing_index_type_hensel_lift_transcendence a ξ) :
    directional_derivative_form_directional_derivations (lift_to_away_den S ξ) v (constraint_poly_hensel_lift_transcendence S ξ c (.inr (.inr k))) =
      (S.scale : ℚ) ^ c * v (.inr (.inr (.inr k))) - ∑ l, aeval (fun m => (S.scale : ℚ) * a m)
        (pderiv l (directional_derivations.reindex_mvpoly S.scale c (ξ k.1))) * directional_derivative_form_directional_derivations (lift_to_away_den S ξ) v (linear_form_polynomial_hensel_lift_main_2 S
            ξ l) := by
  simp only [constraint_poly_hensel_lift_transcendence, directional_form_subtractive, derivation_constant_multiple, derivation_variable_directional_derivations, derivation_aeval_expansion, aeval_linear_eq_scale]
  push_cast
  rfl

private theorem jacobian_linear_at_solution (w : Fin s → Fin r → ℚ) (hq : S.scale ≠ 0) (j : Fin s)
    (l : Fin d) :
    directional_derivative_form_directional_derivations (lift_to_away_den S ξ) (derivative_assignment S ξ w j) (linear_form_polynomial_hensel_lift_main_2 S ξ l) = S.scale * right_coefficient_correction S w j l := by
  rw [jacobian_linear_poly]
  simp only [derivative_assignment, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    right_coefficient_correction, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (S.scale : ℚ) ≠ 0 := by exact_mod_cast hq
  field_simp

private theorem jacobian_constraint_vanishing {c : ℕ} (w : Fin s → Fin r → ℚ) (hS : partial_derivative_expansion S w)
    (hq : S.scale ≠ 0)
    (hξ : ∀ i, (ξ i).totalDegree ≤ c) (j : Fin s) (i : extended_index_sum_type r a ξ) :
    directional_derivative_form_directional_derivations (lift_to_away_den S ξ) (derivative_assignment S ξ w j) (constraint_poly_hensel_lift_transcendence S ξ c i) = 0 := by
  rcases i with i | _ | k
  · rw [constraint_poly_hensel_lift_transcendence, jacobian_base_constraint, eqn_derivative_eval_eq]
    simp only [derivative_assignment, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [add_comm]
    exact (hS i).2 j
  · rw [constraint_poly_hensel_lift_transcendence, directional_form_subtractive, derivation_variable_directional_derivations, derivation_const_zero_directional_derivations]
    simp [derivative_assignment]
  · rw [jacobian_scaled_constraint]
    simp only [jacobian_linear_at_solution S ξ w hq]
    rw [scaled_polynomial_pderiv_identity _ (hξ k.1)]
    simp [derivative_assignment]

private theorem pderiv_eqn_as_chain_rule (c : ℕ) (i j : extended_index_sum_type r a ξ) :
    aeval (lift_to_away_den S ξ) (pderiv (.inr j) (constraint_poly_hensel_lift_transcendence S ξ c i)) =
      directional_derivative_form_directional_derivations (lift_to_away_den S ξ) (fun l => if l = .inr j then 1 else 0) (constraint_poly_hensel_lift_transcendence S ξ c i) :=
  (derivation_equals_partial _ _ _).symm

private theorem constraint_product_nonzero (c : ℕ) (w : Fin s → Fin r → ℚ) (hS : partial_derivative_expansion S w)
    (hq : S.scale ≠ 0) :
    aeval (lift_to_away_den S ξ) (witt_vector_height_assembly.step_finite_decomposition.jacobian_matrix_outside_set (constraint_poly_hensel_lift_transcendence S ξ c)) ≠ 0 := by
  rw [witt_vector_height_assembly.step_finite_decomposition.jacobian_matrix_outside_set, AlgHom.map_det]
  set M := (aeval (lift_to_away_den S ξ)).mapMatrix
      (Matrix.of fun i j => pderiv (.inr j) (constraint_poly_hensel_lift_transcendence S ξ c i)) with matrix_def_proof
  have hM : ∀ i j, M i j = directional_derivative_form_directional_derivations (lift_to_away_den S ξ) (fun l => if l = .inr j then 1 else 0)
      (constraint_poly_hensel_lift_transcendence S ξ c i) := by
    intro i j
    rw [matrix_def_proof, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, pderiv_eqn_as_chain_rule]
  have h12 : M.toBlocks₁₂ = 0 := by
    ext i j
    simp [Matrix.toBlocks₁₂, hM, constraint_poly_hensel_lift_transcendence, jacobian_base_constraint, Polynomial.sum_def]
  have hd_one_one : M.toBlocks₁₁ = Matrix.diagonal (ratio_mod_p S) := by
    ext i j
    simp [Matrix.toBlocks₁₁, hM, constraint_poly_hensel_lift_transcendence, jacobian_base_constraint, Polynomial.sum_def,
        Matrix.diagonal_apply]
  have h_block_off_diag : M.toBlocks₂₂.toBlocks₁₂ = 0 := by
    ext i j
    simp only [Matrix.toBlocks₁₂, Matrix.toBlocks₂₂, Matrix.of_apply, hM, constraint_poly_hensel_lift_transcendence, directional_form_subtractive,
      derivation_variable_directional_derivations, derivation_const_zero_directional_derivations]
    simp
  have h_blocks_eq_one : M.toBlocks₂₂.toBlocks₁₁ = 1 := by
    ext i j
    simp only [Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, Matrix.of_apply, hM, constraint_poly_hensel_lift_transcendence, directional_form_subtractive,
      derivation_variable_directional_derivations, derivation_const_zero_directional_derivations]
    simp
  have h_blocks_eq_diag : M.toBlocks₂₂.toBlocks₂₂ = Matrix.diagonal fun _ => (S.scale : ℚ) ^ c := by
    ext i j
    simp only [Matrix.toBlocks₂₂, Matrix.of_apply, hM, jacobian_scaled_constraint, jacobian_linear_poly]
    simp [Matrix.diagonal_apply]
  rw [← Matrix.fromBlocks_toBlocks M, h12, Matrix.det_fromBlocks_zero₁₂, hd_one_one, Matrix.det_diagonal,
    ← Matrix.fromBlocks_toBlocks M.toBlocks₂₂, h_block_off_diag, Matrix.det_fromBlocks_zero₁₂, h_blocks_eq_one, h_blocks_eq_diag,
    Matrix.det_one, Matrix.det_diagonal, one_mul]
  have hq' : (S.scale : ℚ) ≠ 0 := by exact_mod_cast hq
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => ?_)
      (Finset.prod_ne_zero_iff.2 fun _ _ => pow_ne_zero _ hq')
  rw [eqn_derivative_eval_eq]
  exact (hS i).1

private theorem shift_natAbs_le_one_hensel_lift_main_2 (i : Fin r) : (shift S i).natAbs ≤ 1 := by
  unfold shift
  split_ifs <;> simp

private theorem shift_poly_degree_bound (i : Fin r) : (shift_variable_poly S ξ i).totalDegree ≤ 1 ∧
    multivariate_polynomial_homogeneous.mv_polynomial_l1_norm_polynomial_l1_norm_height (shift_variable_poly S ξ i) ≤ 2 := by
  refine ⟨(totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (by rw [totalDegree_C]; omega)),
    (norm_sub_triangle_inequality _ _).trans ?_⟩
  rw [norm_of_constant_polynomial, norm_of_variable_polynomial]
  have := shift_natAbs_le_one_hensel_lift_main_2 S i
  omega

private theorem base_constraint_degree_bound (hY : 2 ≤ Y) (i : Fin r) :
    (substituted_equation S ξ i).totalDegree ≤ 2 * b ∧ multivariate_polynomial_homogeneous.mv_polynomial_l1_norm_polynomial_l1_norm_height (substituted_equation S ξ i) ≤ Y ^ (3 * b) := by
  have homogeneous_submodule_as_span := (S.monic_height_bound i).2.1
  have hk : ∀ k ∈ (S.eqn i).support, k ≤ b :=
      fun k hk => (Polynomial.le_natDegree_of_mem_supp k hk).trans homogeneous_submodule_as_span.1
  have h_approx_cond := shift_poly_degree_bound S ξ i
  rw [substituted_equation, Polynomial.sum_def]
  constructor
  · refine totalDegree_sum_le _ _ fun k hk' => (totalDegree_mul _ _).trans ?_
    have h1 := (totalDegree_rename_le (Sum.inl : Fin s → Fin s ⊕ extended_index_sum_type r a ξ)
        ((S.eqn i).coeff k)).trans (homogeneous_submodule_as_span.2 k).1
    have h2 := (totalDegree_pow (shift_variable_poly S ξ i) k).trans (Nat.mul_le_mul_left k h_approx_cond.1)
    have := hk k hk'
    omega
  · have hcard : (S.eqn i).support.card ≤ b + 1 :=
      (Finset.card_le_card Polynomial.supp_subset_range_natDegree_succ).trans (by simp [homogeneous_submodule_as_span.1])
    refine (norm_sum_bound_derivation_norm_properties _ _ (B := Y ^ b * Y ^ b) fun k hk' => ?_).trans ?_
    · refine (multivariate_polynomial_homogeneous.coeff_nat_abs_mul_le _ _).trans (Nat.mul_le_mul ?_ ?_)
      · rw [norm_rename_injective_derivation_norm_properties Sum.inl_injective]
        exact (homogeneous_submodule_as_span.2 k).2
      · exact (multivariate_polynomial_homogeneous.coeff_nat_abs_pow_le _ _).trans ((Nat.pow_le_pow_left (h_approx_cond.2.trans hY) k).trans
          (Nat.pow_le_pow_right (by omega) (hk k hk')))
    · have hb : b + 1 ≤ Y ^ b := Nat.succ_le_of_lt
          (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hY b))
      calc _ ≤ Y ^ b * (Y ^ b * Y ^ b) := Nat.mul_le_mul_right _ (hcard.trans hb)
        _ = Y ^ (3 * b) := by ring

private theorem linear_poly_degree_bound_hensel_lift_transcendence (hY : 2 ≤ Y) (hd : s + r = d) (hb : d ≤ b) (l : Fin d) :
    (linear_form_polynomial_hensel_lift_main_2 S ξ l).totalDegree ≤ 1 ∧ multivariate_polynomial_homogeneous.mv_polynomial_l1_norm_polynomial_l1_norm_height (linear_form_polynomial_hensel_lift_main_2 S ξ l) ≤ Y ^ (3 * b + 1) := by
  have hq := S.scale_nonzero_bound.2
  have hR := S.inv.2.2.2
  have h_kappa_prop : 1 ≤ Y ^ b := Nat.one_le_pow _ _ (by omega)
  constructor
  · refine (totalDegree_add _ _).trans (max_le
      (totalDegree_sum_le _ _ fun k _ => constant_times_var_total_degree_le_one _ _)
      (totalDegree_sum_le _ _ fun i _ => (totalDegree_mul _ _).trans ?_))
    rw [totalDegree_C, zero_add]
    exact (shift_poly_degree_bound S ξ i).1
  · have h1 : multivariate_polynomial_homogeneous.mv_polynomial_l1_norm_polynomial_l1_norm_height (∑ k, C (S.scale * S.right l (.inl k)) * X (.inl k) :
        MvPolynomial (Fin s ⊕ extended_index_sum_type r a ξ) ℤ) ≤ s * (2 * (Y ^ b * Y ^ b)) := by
      refine (norm_sum_bound_derivation_norm_properties _ _ (B := 2 * (Y ^ b * Y ^ b)) fun k _ => ?_).trans (by simp)
      rw [norm_of_monomial_degree_one, Int.natAbs_mul]
      have := hR l (.inl k)
      nlinarith [Nat.mul_le_mul hq this]
    have h2 : multivariate_polynomial_homogeneous.mv_polynomial_l1_norm_polynomial_l1_norm_height (∑ i, C (S.right l (.inr i)) * shift_variable_poly S ξ i) ≤ r * (2 * (Y ^ b * Y ^
        b)) := by
      refine (norm_sum_bound_derivation_norm_properties _ _ (B := 2 * (Y ^ b * Y ^ b)) fun i _ => ?_).trans (by simp)
      refine (multivariate_polynomial_homogeneous.coeff_nat_abs_mul_le _ _).trans ?_
      rw [norm_of_constant_polynomial]
      have h3 := (shift_poly_degree_bound S ξ i).2
      have h4 := hR l (.inr i)
      nlinarith [Nat.mul_le_mul h4 h3]
    refine (multivariate_polynomial_homogeneous.coeff_nat_abs_add_le _ _).trans ?_
    have h_d_le_ypow : d ≤ Y ^ b := hb.trans (multivariate_polynomial_homogeneous.nat_le_pow_self_multivariate_polynomial_homogeneous hY b)
    calc _ ≤ s * (2 * (Y ^ b * Y ^ b)) + r * (2 * (Y ^ b * Y ^ b)) := add_le_add h1 h2
      _ = d * (2 * (Y ^ b * Y ^ b)) := by rw [← hd]; ring
      _ ≤ Y ^ b * (Y * (Y ^ b * Y ^ b)) := Nat.mul_le_mul h_d_le_ypow (Nat.mul_le_mul_right _ hY)
      _ = Y ^ (3 * b + 1) := by ring

private theorem composed_poly_degree_bound_hensel_lift_transcendence (hY : 2 ≤ Y) (hd : s + r = d) (hb : d ≤ b) {c : ℕ}
    (P : MvPolynomial (Fin d) ℤ)
    (hP : number_field_height_closure.size_constraints 2 c P) :
    (aeval (linear_form_polynomial_hensel_lift_main_2 S ξ) (directional_derivations.reindex_mvpoly S.scale c P)).totalDegree ≤ c ∧
      multivariate_polynomial_homogeneous.mv_polynomial_l1_norm_polynomial_l1_norm_height (aeval (linear_form_polynomial_hensel_lift_main_2 S ξ) (directional_derivations.reindex_mvpoly S.scale c P)) ≤ Y ^ (c + b * c + (3
          * b + 1) * c) := by
  have hq := S.scale_nonzero_bound.2
  have h_kappa_prop : 1 ≤ Y ^ b := Nat.one_le_pow _ _ (by omega)
  have hL : ∀ l, number_field_height_closure.size_constraints (Y ^ (3 * b + 1)) 1 (linear_form_polynomial_hensel_lift_main_2 S ξ l) := fun l => by
    have := linear_poly_degree_bound_hensel_lift_transcendence S ξ hY hd hb l
    exact ⟨this.1, by rw [pow_one]; exact this.2⟩
  have hm : ∀ m ∈ P.support, (m.sum fun _ e => e) ≤ c := fun m hm => (le_totalDegree hm).trans hP.1
  simp only [directional_derivations.reindex_mvpoly, map_sum]
  constructor
  · exact totalDegree_sum_le _ _ fun m hm' =>
        (number_field_height_closure.aeval_monomial_degree_bound_number_field_height_closure _ hL m _).1.trans ((one_mul _).le.trans (hm m hm'))
  · refine (multivariate_polynomial_homogeneous.coeff_nat_abs_finset_sum_le _ _).trans ?_
    calc _ ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * (Y ^ (b * c) * Y ^ ((3 * b + 1) * c)) :=
          Finset.sum_le_sum fun m hm' => by
            refine (number_field_height_closure.aeval_monomial_degree_bound_number_field_height_closure _ hL m _).2.trans ?_
            rw [Int.natAbs_mul, Int.natAbs_pow, mul_assoc]
            refine Nat.mul_le_mul_left _ (Nat.mul_le_mul ?_ ?_)
            · calc S.scale.natAbs ^ (c - m.sum fun _ e => e) ≤ (Y ^ b) ^ (c - m.sum fun _ e => e) :=
                    Nat.pow_le_pow_left hq _
                _ ≤ (Y ^ b) ^ c := Nat.pow_le_pow_right h_kappa_prop (Nat.sub_le _ _)
                _ = Y ^ (b * c) := (pow_mul _ _ _).symm
            · rw [one_mul, ← pow_mul]
              exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (hm m hm'))
      _ = multivariate_polynomial_homogeneous.mv_polynomial_l1_norm_polynomial_l1_norm_height P * (Y ^ (b * c) * Y ^ ((3 * b + 1) * c)) := by rw [multivariate_polynomial_homogeneous.mv_polynomial_l1_norm_polynomial_l1_norm_height, Finset.sum_mul]
      _ ≤ Y ^ c * (Y ^ (b * c) * Y ^ ((3 * b + 1) * c)) :=
          Nat.mul_le_mul_right _ (hP.2.trans (Nat.pow_le_pow_left hY c))
      _ = Y ^ (c + b * c + (3 * b + 1) * c) := by ring

private theorem height_bound_for_indexed_element (hY : 2 ≤ Y) (hd : s + r = d) (hb : d ≤ b) {c : ℕ}
    (hξ : ∀ i, number_field_height_closure.size_constraints 2 c (ξ i))
    (i : extended_index_sum_type r a ξ) : number_field_height_closure.size_constraints Y (4 * (c + 1) * (b + 1)) (constraint_poly_hensel_lift_transcendence S ξ c i) := by
  have hT : ∀ {e : ℕ}, e ≤ 4 * (c + 1) * (b + 1) → Y ^ e ≤ Y ^ (4 * (c + 1) * (b + 1)) :=
    fun h => Nat.pow_le_pow_right (by omega) h
  rcases i with i | _ | k
  · have h := base_constraint_degree_bound S ξ hY i
    exact ⟨h.1.trans (by nlinarith), h.2.trans (hT (by nlinarith))⟩
  · refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_X _).trans_le (by nlinarith))
      (by rw [totalDegree_C]; omega)), (norm_sub_triangle_inequality _ _).trans ?_⟩
    rw [norm_of_constant_polynomial, norm_of_variable_polynomial]
    refine le_trans ?_ (hT (e := 2) (by nlinarith))
    have : (2 : ℤ).natAbs = 2 := rfl
    rw [this]
    nlinarith
  · have h := composed_poly_degree_bound_hensel_lift_transcendence S ξ hY hd hb _ (hξ k.1)
    have hq := S.scale_nonzero_bound.2
    refine ⟨(totalDegree_sub _ _).trans (max_le ((constant_times_var_total_degree_le_one _ _).trans (by nlinarith))
      (h.1.trans (by nlinarith))), (norm_sub_triangle_inequality _ _).trans ?_⟩
    rw [norm_of_monomial_degree_one, Int.natAbs_pow]
    set E := c + b * c + (3 * b + 1) * c
    have h1 : S.scale.natAbs ^ c ≤ Y ^ E := (Nat.pow_le_pow_left hq c).trans (by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by simp only [E]; nlinarith))
    calc _ ≤ Y ^ E + Y ^ E := add_le_add h1 h.2
      _ ≤ Y ^ (E + 1) := by rw [pow_succ]; nlinarith
      _ ≤ _ := hT (by simp only [E]; nlinarith)

private theorem nonvanishing_of_combined_element (hc : ∀ i, S.restrict_evaluation_to_finset i ≠ 0) (l : Fin s ⊕ extended_index_sum_type r a ξ) :
    lift_to_away_den S ξ l ≠ 0 := by
  rcases l with j | i | _ | k
  · exact hc j
  · simp only [lift_to_away_den, shift]
    split_ifs with h <;> simp [h]
  · simp [lift_to_away_den]
  · exact k.2

private theorem exists_bounded_degree_polynomial_representation (hY : 2 ≤ Y) (hb : d ≤ b) {c : ℕ} (hξ : ∀ i, number_field_height_closure.size_constraints 2 c (ξ i))
    (l : Fin s ⊕ extended_index_sum_type r a ξ) :
    ∃ P : MvPolynomial (Fin d) ℤ, P.totalDegree ≤ c + 1 ∧ multivariate_polynomial_homogeneous.mv_polynomial_l1_norm_polynomial_l1_norm_height P ≤ Y ^ (c + 3 * b + 1) ∧
      lift_to_away_den S ξ l = aeval a P := by
  have hL := S.inv.2.2.1
  have hq := S.scale_nonzero_bound.2
  have h_d_le_ypow : d ≤ Y ^ b := hb.trans (multivariate_polynomial_homogeneous.nat_le_pow_self_multivariate_polynomial_homogeneous hY b)
  have h_kappa_prop : 1 ≤ Y ^ b := Nat.one_le_pow _ _ (by omega)
  have hmono : ∀ {e : ℕ}, e ≤ c + 3 * b + 1 → Y ^ e ≤ Y ^ (c + 3 * b + 1) :=
    fun h => Nat.pow_le_pow_right (by omega) h
  rcases l with j | i | _ | k
  · refine ⟨∑ l, C (S.left (.inl j) l) * X l,
      totalDegree_sum_le _ _ fun l _ => (constant_times_var_total_degree_le_one _ _).trans (by omega), ?_, ?_⟩
    · refine (norm_sum_bound_derivation_norm_properties _ _ (B := Y ^ b)
          fun l _ => by rw [norm_of_monomial_degree_one]; exact hL _ _).trans ?_
      simp only [Finset.card_univ, Fintype.card_fin]
      calc d * Y ^ b ≤ Y ^ b * Y ^ b := Nat.mul_le_mul_right _ h_d_le_ypow
        _ = Y ^ (2 * b) := by ring
        _ ≤ _ := hmono (by omega)
    · simp [lift_to_away_den, number_field_height_closure.galois_descent_data_galois_descent_heights.restrict_evaluation_to_finset]
  · refine ⟨∑ l, C (S.scale * S.left (.inr i) l) * X l + C (shift S i), ?_, ?_, ?_⟩
    · exact (totalDegree_add _ _).trans (max_le (totalDegree_sum_le _ _ fun l _ =>
        (constant_times_var_total_degree_le_one _ _).trans (by omega)) (by rw [totalDegree_C]; omega))
    · refine (multivariate_polynomial_homogeneous.coeff_nat_abs_add_le _ _).trans ?_
      rw [norm_of_constant_polynomial]
      have h1 : multivariate_polynomial_homogeneous.mv_polynomial_l1_norm_polynomial_l1_norm_height (∑ l, C (S.scale * S.left (.inr i) l) * X l : MvPolynomial (Fin d) ℤ) ≤
          d * (Y ^ b * Y ^ b) := by
        refine (norm_sum_bound_derivation_norm_properties _ _ (B := Y ^ b * Y ^ b) fun l _ => ?_).trans (by simp)
        rw [norm_of_monomial_degree_one, Int.natAbs_mul]
        exact Nat.mul_le_mul hq (hL _ _)
      have h2 := shift_natAbs_le_one_hensel_lift_main_2 S i
      have h3 : d * (Y ^ b * Y ^ b) ≤ Y ^ b * (Y ^ b * Y ^ b) := Nat.mul_le_mul_right _ h_d_le_ypow
      have h4 : 1 ≤ Y ^ b * (Y ^ b * Y ^ b) := Nat.one_le_iff_ne_zero.2 (by positivity)
      calc _ ≤ Y ^ b * (Y ^ b * Y ^ b) + Y ^ b * (Y ^ b * Y ^ b) := by omega
        _ ≤ Y * (Y ^ b * (Y ^ b * Y ^ b)) := by nlinarith
        _ = Y ^ (3 * b + 1) := by ring
        _ ≤ _ := hmono (by omega)
    · simp [lift_to_away_den, scaled_left_sum, Finset.mul_sum, mul_assoc]
  · refine ⟨C 2, by rw [totalDegree_C]; omega, ?_, by simp [lift_to_away_den]⟩
    rw [norm_of_constant_polynomial]
    calc (2 : ℤ).natAbs = 2 := rfl
      _ ≤ Y := hY
      _ = Y ^ 1 := (pow_one Y).symm
      _ ≤ _ := hmono (by omega)
  · exact ⟨ξ k.1, (hξ k.1).1.trans (by omega),
      (hξ k.1).2.trans ((Nat.pow_le_pow_left hY c).trans (hmono (by omega))), rfl⟩

end System

theorem extended_system_construction_main : extended_system_construction_hensel_lift_transcendence := by
  intro Y b c s r d N a S w ξ hY hd hb hS hξ hc
  have hq := S.scale_nonzero_bound.1
  have total_coeff_degree : ∀ i, (ξ i).totalDegree ≤ c := fun i => (hξ i).1
  let e : extended_index_sum_type r a ξ ≃ Fin (Fintype.card (extended_index_sum_type r a ξ)) := Fintype.equivFin _
  let σ : Fin s ⊕ extended_index_sum_type r a ξ ≃ Fin s ⊕ Fin (Fintype.card (extended_index_sum_type r a ξ)) :=
      Equiv.sumCongr (Equiv.refl _) e
  have hσ : (lift_to_away_den S ξ ∘ σ.symm) ∘ σ = lift_to_away_den S ξ := funext fun u => by simp
  refine ⟨Fintype.card (extended_index_sum_type r a ξ), fun i => rename σ (constraint_poly_hensel_lift_transcendence S ξ c (e.symm i)),
    lift_to_away_den S ξ ∘ σ.symm, Matrix.of fun j u => derivative_assignment S ξ w j (σ.symm u), fun k =>
    σ (.inr (.inr (.inr k))), Fintype.card_pos_iff.2 ⟨.inr (.inl ())⟩, ?_, fun i => ⟨?_, ?_⟩, ?_,
    fun l => nonvanishing_of_combined_element S ξ hc _,
    ⟨fun j u => by simp [σ, derivative_assignment], fun j i => ?_⟩, fun i => by simp [σ, lift_to_away_den],
    fun k => ⟨by simp [σ, lift_to_away_den], fun j => by simp [σ, derivative_assignment]⟩, fun l =>
        exists_bounded_degree_polynomial_representation S ξ hY hb hξ (σ.symm l)⟩
  · have := Fintype.card_subtype_le (fun i : Fin N => aeval a (ξ i) ≠ 0)
    simp only [extended_index_sum_type, nonvanishing_index_type_hensel_lift_transcendence, Fintype.card_sum, Fintype.card_unit,
        Fintype.card_fin] at this ⊢
    omega
  · have h := height_bound_for_indexed_element S ξ hY hd hb hξ (e.symm i)
    exact ⟨(totalDegree_rename_le _ _).trans h.1, (norm_rename_injective_derivation_norm_properties σ.injective _).le.trans h.2⟩
  · rw [aeval_rename, hσ]
    exact higher_order_eqn_vanishes S ξ total_coeff_degree (e.symm i)
  · have key : aeval (lift_to_away_den S ξ ∘ σ.symm)
        (witt_vector_height_assembly.step_finite_decomposition.jacobian_matrix_outside_set fun i => rename σ (constraint_poly_hensel_lift_transcendence S ξ c (e.symm i))) =
            aeval (lift_to_away_den S ξ) (witt_vector_height_assembly.step_finite_decomposition.jacobian_matrix_outside_set (constraint_poly_hensel_lift_transcendence S ξ c)) := by
      rw [witt_vector_height_assembly.step_finite_decomposition.jacobian_matrix_outside_set, witt_vector_height_assembly.step_finite_decomposition.jacobian_matrix_outside_set, AlgHom.map_det,
        AlgHom.map_det, ← Matrix.det_submatrix_equiv_self e.symm]
      congr 1
      ext i j
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply]
      have : (Sum.inr j : Fin s ⊕ Fin (Fintype.card (extended_index_sum_type r a ξ))) = σ (.inr (e.symm j)) := by
        simp [σ]
      rw [this, pderiv_rename σ.injective, aeval_rename, hσ]
    rw [key]
    exact constraint_product_nonzero S ξ c w hS hq
  · rw [← Equiv.sum_comp σ]
    simp only [pderiv_rename σ.injective, aeval_rename, hσ, Matrix.of_apply, Equiv.symm_apply_apply]
    exact jacobian_constraint_vanishing S ξ w hS hq total_coeff_degree j (e.symm i)

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.hensel_lift_transcendence
