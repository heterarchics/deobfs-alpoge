module
public import Proofs.hensel_lift_height_bounds
import Proofs.polynomial_l1_norm_height
import Proofs.directional_derivations

@[expose] public section

noncomputable section
namespace bounded_height_framework.One
open MvPolynomial bounded_height_framework.height_bound_implications.Core bounded_height_framework.height_bound_implications.algebraic_height_bounds_4 directional_derivations

private abbrev nonvanishing_index_subtype {d N : ℕ} (a : Fin d → ℚ) (ξ : Fin N → MvPolynomial (Fin d) ℤ) : Type := {i // aeval a (ξ i) ≠ 0}

private abbrev germ_implicit_function {d N : ℕ} (r : ℕ) (a : Fin d → ℚ) (ξ : Fin N → MvPolynomial (Fin d) ℤ) : Type :=
  Fin r ⊕ (Unit ⊕ nonvanishing_index_subtype a ξ)

section System
variable {Y b s r d N : ℕ} {a : Fin d → ℚ} (S : galois_descent_data_galois_descent_heights Y b s r a) (ξ : Fin N → MvPolynomial (Fin d) ℤ)

private def shift (i : Fin r) : ℤ := if witt_vector_coefficient_evaluation S i = 0 then 1 else 0

private def shifted_polynomial_map (i : Fin r) : MvPolynomial (Fin s ⊕ germ_implicit_function r a ξ) ℤ := X (.inr (.inl i)) - C (shift S i)

private def substituted_equation (i : Fin r) : MvPolynomial (Fin s ⊕ germ_implicit_function r a ξ) ℤ :=
  (S.eqn i).sum fun k P => rename Sum.inl P * shifted_polynomial_map S ξ i ^ k

private def affine_linear_poly (l : Fin d) : MvPolynomial (Fin s ⊕ germ_implicit_function r a ξ) ℤ :=
  ∑ k, C (S.scale * S.right l (.inl k)) * X (.inl k) + ∑ i, C (S.right l (.inr i)) * shifted_polynomial_map S ξ i

private def build_covering_data (c : ℕ) : germ_implicit_function r a ξ → MvPolynomial (Fin s ⊕ germ_implicit_function r a ξ) ℤ
  | .inl i => substituted_equation S ξ i
  | .inr (.inl _) => X (.inr (.inr (.inl ()))) - C 2
  | .inr (.inr k) => C (S.scale ^ c) * X (.inr (.inr (.inr k))) - aeval (affine_linear_poly S ξ) (double_variable_polynomial_map S.scale c (ξ k.1))

private def evaluation_2 : Fin s ⊕ germ_implicit_function r a ξ → ℚ
  | .inl j => S.pad_with_one j
  | .inr (.inl i) => witt_vector_coefficient_evaluation S i + shift S i
  | .inr (.inr (.inl _)) => 2
  | .inr (.inr (.inr k)) => aeval a (ξ k.1)

private def matrix_extension (w : Fin s → Fin r → ℚ) (j : Fin s) : Fin s ⊕ germ_implicit_function r a ξ → ℚ
  | .inl l => if j = l then 1 else 0
  | .inr (.inl i) => w j i
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr k)) => ∑ l, aeval a (pderiv l (ξ k.1)) * right_component_with_correction S w j l

private def ratio_mod_p (i : Fin r) : ℚ := (S.eqn i).sum fun k P => aeval S.pad_with_one P * (k * witt_vector_coefficient_evaluation S i ^ (k - 1))

private theorem s_function_decomposition (i : Fin r) :
    ratio_mod_p S i = (S.eqn i).derivative.eval₂ (aeval S.pad_with_one).toRingHom (witt_vector_coefficient_evaluation S i) := by
  rw [Polynomial.derivative_apply, Polynomial.sum_def, Polynomial.eval₂_finsetSum, ratio_mod_p, Polynomial.sum_def]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, map_mul, map_natCast]
  simp
  ring

private theorem left_right_identity (l : Fin d) :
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

private theorem base_var_eval_at_solution (i : Fin r) : aeval (evaluation_2 S ξ) (shifted_polynomial_map S ξ i) = witt_vector_coefficient_evaluation S i := by
  simp [shifted_polynomial_map, evaluation_2]

private theorem rename_inl_eval_eq (P : MvPolynomial (Fin s) ℤ) :
    aeval (evaluation_2 S ξ) (rename Sum.inl P) = aeval S.pad_with_one P := by
  rw [aeval_rename]
  rfl

private theorem scaled_eqn_eval (l : Fin d) : aeval (evaluation_2 S ξ) (affine_linear_poly S ξ l) = S.scale * a l := by
  rw [← left_right_identity S l, Fintype.sum_sum_type]
  simp only [affine_linear_poly, map_add, map_sum, map_mul, map_intCast, aeval_X, base_var_eval_at_solution,
    eq_intCast, evaluation_2, galois_descent_data_galois_descent_heights.pad_with_one, witt_vector_coefficient_evaluation, mul_add, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ => ?_ <;> ring

private theorem homogeneous_eqn_eval_zero (i : Fin r) : aeval (evaluation_2 S ξ) (substituted_equation S ξ i) = 0 := by
  have h := (S.monic_height_bound i).2.2
  rw [Polynomial.eval₂_eq_sum] at h
  simp only [substituted_equation, Polynomial.sum_def, map_sum, map_mul, map_pow, rename_inl_eval_eq, base_var_eval_at_solution]
  exact h

private theorem chain_rule_eqn_poly (v : Fin s ⊕ germ_implicit_function r a ξ → ℚ) (i : Fin r) :
    directional_derivative_form_directional_derivations (evaluation_2 S ξ) v (substituted_equation S ξ i) =
      (S.eqn i).sum (fun k P => (∑ l, aeval S.pad_with_one (pderiv l P) * v (.inl l)) * witt_vector_coefficient_evaluation S i ^ k) +
        ratio_mod_p S i * v (.inr (.inl i)) := by
  have hr : ∀ P : MvPolynomial (Fin s) ℤ,
      directional_derivative_form_directional_derivations (evaluation_2 S ξ) v (rename Sum.inl P) = ∑ l, aeval S.pad_with_one (pderiv l P) * v (.inl l) := by
    intro P
    have he : rename Sum.inl P = aeval (fun m => (X (Sum.inl m) : MvPolynomial (Fin s ⊕ germ_implicit_function r a ξ) ℤ)) P := by
      induction P using MvPolynomial.induction_on with
      | C z => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p m h => simp only [map_mul, rename_X, aeval_X, h]
    rw [he]
    have hp : (fun m => evaluation_2 S ξ (Sum.inl m)) = S.pad_with_one := funext fun _ => rfl
    rw [derivation_aeval_formula_directional_derivations]
    simp only [aeval_X, derivation_variable_directional_derivations, hp]
  have hs : directional_derivative_form_directional_derivations (evaluation_2 S ξ) v (shifted_polynomial_map S ξ i) = v (.inr (.inl i)) := by
    rw [shifted_polynomial_map, directional_form_subtractive, derivation_variable_directional_derivations, derivation_const_zero_directional_derivations, sub_zero]
  simp only [substituted_equation, ratio_mod_p, Polynomial.sum_def, derivation_sum, derivation_mul_levniz, derivation_pow, hr, hs, map_pow,
    rename_inl_eval_eq, base_var_eval_at_solution, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  simp_rw [← mul_assoc]
  ring

private theorem chain_rule_scaled_eqn (v : Fin s ⊕ germ_implicit_function r a ξ → ℚ) (l : Fin d) :
    directional_derivative_form_directional_derivations (evaluation_2 S ξ) v (affine_linear_poly S ξ l) =
      ∑ k, (S.scale : ℚ) * S.right l (.inl k) * v (.inl k) + ∑ i, (S.right l (.inr i) : ℚ) * v (.inr (.inl i)) := by
  simp only [affine_linear_poly, shifted_polynomial_map, directional_form_additive, derivation_sum, derivation_const_mul, directional_form_subtractive, derivation_variable_directional_derivations, derivation_const_zero_directional_derivations,
    sub_zero]
  push_cast
  rfl

private theorem higher_order_eqn_vanishes {c : ℕ} (hξ : ∀ i, (ξ i).totalDegree ≤ c) (i : germ_implicit_function r a ξ) :
    aeval (evaluation_2 S ξ) (build_covering_data S ξ c i) = 0 := by
  rcases i with i | _ | k
  · exact homogeneous_eqn_eval_zero S ξ i
  · simp [build_covering_data, evaluation_2]
  · simp only [build_covering_data, map_sub, map_mul, aeval_C, aeval_X, subst_aeval_eq, scaled_eqn_eval, evaluation_2]
    rw [show (fun l => (S.scale : ℚ) * a l) = fun l => algebraMap ℤ ℚ S.scale * a l from rfl,
      aeval_double_variable_splitting_identity _ (hξ k.1)]
    simp

private theorem chain_rule_higher_order (c : ℕ) (v : Fin s ⊕ germ_implicit_function r a ξ → ℚ) (k : nonvanishing_index_subtype a ξ) :
    directional_derivative_form_directional_derivations (evaluation_2 S ξ) v (build_covering_data S ξ c (.inr (.inr k))) =
      (S.scale : ℚ) ^ c * v (.inr (.inr (.inr k))) - ∑ l, aeval (fun m => (S.scale : ℚ) * a m)
        (pderiv l (double_variable_polynomial_map S.scale c (ξ k.1))) * directional_derivative_form_directional_derivations (evaluation_2 S ξ) v (affine_linear_poly S ξ l) := by
  simp only [build_covering_data, directional_form_subtractive, derivation_const_mul, derivation_variable_directional_derivations, derivation_aeval_formula_directional_derivations, scaled_eqn_eval]
  push_cast
  rfl

private theorem chain_rule_derivative_assignment_scaled_eqn (w : Fin s → Fin r → ℚ) (hq : S.scale ≠ 0) (j : Fin s) (l : Fin d) :
    directional_derivative_form_directional_derivations (evaluation_2 S ξ) (matrix_extension S ξ w j) (affine_linear_poly S ξ l) = S.scale * right_component_with_correction S w j l := by
  rw [chain_rule_scaled_eqn]
  simp only [matrix_extension, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, right_component_with_correction, mul_add,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (S.scale : ℚ) ≠ 0 := by exact_mod_cast hq
  field_simp

private theorem chain_rule_derivative_assignment_higher_order_zero {c : ℕ} (w : Fin s → Fin r → ℚ) (hS : lipschitz_gradient_closure S w) (hq : S.scale ≠ 0)
    (hξ : ∀ i, (ξ i).totalDegree ≤ c) (j : Fin s) (i : germ_implicit_function r a ξ) :
    directional_derivative_form_directional_derivations (evaluation_2 S ξ) (matrix_extension S ξ w j) (build_covering_data S ξ c i) = 0 := by
  rcases i with i | _ | k
  · rw [build_covering_data, chain_rule_eqn_poly, s_function_decomposition]
    simp only [matrix_extension, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [add_comm]
    exact (hS i).2 j
  · rw [build_covering_data, directional_form_subtractive, derivation_variable_directional_derivations, derivation_const_zero_directional_derivations]
    simp [matrix_extension]
  · rw [chain_rule_higher_order]
    simp only [chain_rule_derivative_assignment_scaled_eqn S ξ w hq]
    rw [scaled_polynomial_pderiv_identity _ (hξ k.1)]
    simp [matrix_extension]

private theorem pderiv_eqn_as_chain_rule (c : ℕ) (i j : germ_implicit_function r a ξ) :
    aeval (evaluation_2 S ξ) (pderiv (.inr j) (build_covering_data S ξ c i)) =
      directional_derivative_form_directional_derivations (evaluation_2 S ξ) (fun l => if l = .inr j then 1 else 0) (build_covering_data S ξ c i) :=
  (derivation_equals_partial _ _ _).symm

private theorem aeval_of_construction_nonzero (c : ℕ) (w : Fin s → Fin r → ℚ) (hS : lipschitz_gradient_closure S w) (hq : S.scale ≠ 0) :
    aeval (evaluation_2 S ξ) (bounded_height_framework.V.four_distinct_indices.wit_jacobian_determinant (build_covering_data S ξ c)) ≠ 0 := by
  rw [bounded_height_framework.V.four_distinct_indices.wit_jacobian_determinant, AlgHom.map_det]
  set M := (aeval (evaluation_2 S ξ)).mapMatrix (Matrix.of fun i j => pderiv (.inr j) (build_covering_data S ξ c i)) with matrix_def_proof
  have hM : ∀ i j, M i j = directional_derivative_form_directional_derivations (evaluation_2 S ξ) (fun l => if l = .inr j then 1 else 0) (build_covering_data S ξ c i) := by
    intro i j
    rw [matrix_def_proof, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, pderiv_eqn_as_chain_rule]
  have h12 : M.toBlocks₁₂ = 0 := by
    ext i j
    simp [Matrix.toBlocks₁₂, hM, build_covering_data, chain_rule_eqn_poly, Polynomial.sum_def]
  have hd_one_one : M.toBlocks₁₁ = Matrix.diagonal (ratio_mod_p S) := by
    ext i j
    simp [Matrix.toBlocks₁₁, hM, build_covering_data, chain_rule_eqn_poly, Polynomial.sum_def, Matrix.diagonal_apply]
  have h_block_off_diag : M.toBlocks₂₂.toBlocks₁₂ = 0 := by
    ext i j
    simp only [Matrix.toBlocks₁₂, Matrix.toBlocks₂₂, Matrix.of_apply, hM, build_covering_data, directional_form_subtractive, derivation_variable_directional_derivations,
      derivation_const_zero_directional_derivations]
    simp
  have h_blocks_eq_one : M.toBlocks₂₂.toBlocks₁₁ = 1 := by
    ext i j
    simp only [Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, Matrix.of_apply, hM, build_covering_data, directional_form_subtractive, derivation_variable_directional_derivations,
      derivation_const_zero_directional_derivations]
    simp
  have h_blocks_eq_diag : M.toBlocks₂₂.toBlocks₂₂ = Matrix.diagonal fun _ => (S.scale : ℚ) ^ c := by
    ext i j
    simp only [Matrix.toBlocks₂₂, Matrix.of_apply, hM, chain_rule_higher_order, chain_rule_scaled_eqn]
    simp [Matrix.diagonal_apply]
  rw [← Matrix.fromBlocks_toBlocks M, h12, Matrix.det_fromBlocks_zero₁₂, hd_one_one, Matrix.det_diagonal,
    ← Matrix.fromBlocks_toBlocks M.toBlocks₂₂, h_block_off_diag, Matrix.det_fromBlocks_zero₁₂, h_blocks_eq_one, h_blocks_eq_diag, Matrix.det_one,
    Matrix.det_diagonal, one_mul]
  have hq' : (S.scale : ℚ) ≠ 0 := by exact_mod_cast hq
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => ?_) (Finset.prod_ne_zero_iff.2 fun _ _ => pow_ne_zero _ hq')
  rw [s_function_decomposition]
  exact (hS i).1

private theorem shift_natAbs_le_one_hensel_lift_main_2 (i : Fin r) : (shift S i).natAbs ≤ 1 := by
  unfold shift
  split_ifs <;> simp

private theorem degree_and_height_bound_for_linear_form (i : Fin r) : (shifted_polynomial_map S ξ i).totalDegree ≤ 1 ∧ mv_polynomial_l1_norm_polynomial_l1_norm_height (shifted_polynomial_map S ξ i) ≤ 2 := by
  refine ⟨(totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (by rw [totalDegree_C]; omega)),
    (sub_triangular _ _).trans ?_⟩
  rw [norm_const_x, norm_variable]
  have := shift_natAbs_le_one_hensel_lift_main_2 S i
  omega

private theorem degree_and_height_bound_for_quadratic_form (hY : 2 ≤ Y) (i : Fin r) :
    (substituted_equation S ξ i).totalDegree ≤ 2 * b ∧ mv_polynomial_l1_norm_polynomial_l1_norm_height (substituted_equation S ξ i) ≤ Y ^ (3 * b) := by
  have homogeneous_submodule_as_span := (S.monic_height_bound i).2.1
  have hk : ∀ k ∈ (S.eqn i).support, k ≤ b := fun k hk => (Polynomial.le_natDegree_of_mem_supp k hk).trans homogeneous_submodule_as_span.1
  have h_approx_cond_2 := degree_and_height_bound_for_linear_form S ξ i
  rw [substituted_equation, Polynomial.sum_def]
  constructor
  · refine sum_degree_le_max_degree _ _ fun k hk' => (totalDegree_mul _ _).trans ?_
    have h1 := (totalDegree_rename_le (Sum.inl : Fin s → Fin s ⊕ germ_implicit_function r a ξ) ((S.eqn i).coeff k)).trans (homogeneous_submodule_as_span.2 k).1
    have h2 := (totalDegree_pow (shifted_polynomial_map S ξ i) k).trans (Nat.mul_le_mul_left k h_approx_cond_2.1)
    have := hk k hk'
    omega
  · have hcard : (S.eqn i).support.card ≤ b + 1 :=
      (Finset.card_le_card Polynomial.supp_subset_range_natDegree_succ).trans (by simp [homogeneous_submodule_as_span.1])
    refine (sum_degree_bound_by_card_times_B _ _ (B := Y ^ b * Y ^ b) fun k hk' => ?_).trans ?_
    · refine (mv_polynomial_l1_norm_mul_le _ _).trans (Nat.mul_le_mul ?_ ?_)
      · rw [rename_invariant_lifted_polynomial_coefficient_bounds Sum.inl_injective]
        exact (homogeneous_submodule_as_span.2 k).2
      · exact (max_coeff_pow_le_pow_polynomial_l1_norm_height _ _).trans ((Nat.pow_le_pow_left (h_approx_cond_2.2.trans hY) k).trans
          (Nat.pow_le_pow_right (by omega) (hk k hk')))
    · have hb : b + 1 ≤ Y ^ b := Nat.succ_le_of_lt (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hY b))
      calc _ ≤ Y ^ b * (Y ^ b * Y ^ b) := Nat.mul_le_mul_right _ (hcard.trans hb)
        _ = Y ^ (3 * b) := by ring

private theorem degree_and_height_bound_for_evaluation_polynomial (hY : 2 ≤ Y) (hd : s + r = d) (hb : d ≤ b) (l : Fin d) :
    (affine_linear_poly S ξ l).totalDegree ≤ 1 ∧ mv_polynomial_l1_norm_polynomial_l1_norm_height (affine_linear_poly S ξ l) ≤ Y ^ (3 * b + 1) := by
  have hq := S.scale_nonzero_bound.2
  have hR := S.inv.2.2.2
  have h_kappa_prop : 1 ≤ Y ^ b := Nat.one_le_pow _ _ (by omega)
  constructor
  · refine (totalDegree_add _ _).trans (max_le (sum_degree_le_max_degree _ _ fun k _ => constant_times_var_total_degree_le_one _ _)
      (sum_degree_le_max_degree _ _ fun i _ => (totalDegree_mul _ _).trans ?_))
    rw [totalDegree_C, zero_add]
    exact (degree_and_height_bound_for_linear_form S ξ i).1
  · have h1 : mv_polynomial_l1_norm_polynomial_l1_norm_height (∑ k, C (S.scale * S.right l (.inl k)) * X (.inl k) : MvPolynomial (Fin s ⊕ germ_implicit_function r a ξ) ℤ) ≤
        s * (2 * (Y ^ b * Y ^ b)) := by
      refine (sum_degree_bound_by_card_times_B _ _ (B := 2 * (Y ^ b * Y ^ b)) fun k _ => ?_).trans (by simp)
      rw [norm_const_times_var, Int.natAbs_mul]
      have := hR l (.inl k)
      nlinarith [Nat.mul_le_mul hq this]
    have h2 : mv_polynomial_l1_norm_polynomial_l1_norm_height (∑ i, C (S.right l (.inr i)) * shifted_polynomial_map S ξ i) ≤ r * (2 * (Y ^ b * Y ^ b)) := by
      refine (sum_degree_bound_by_card_times_B _ _ (B := 2 * (Y ^ b * Y ^ b)) fun i _ => ?_).trans (by simp)
      refine (mv_polynomial_l1_norm_mul_le _ _).trans ?_
      rw [norm_const_x]
      have h3 := (degree_and_height_bound_for_linear_form S ξ i).2
      have h4 := hR l (.inr i)
      nlinarith [Nat.mul_le_mul h4 h3]
    refine (mv_polynomial_l1_norm_add_le _ _).trans ?_
    have h_d_le_ypow : d ≤ Y ^ b := hb.trans (nat_le_pow_self_algebraic_height_bounds_5 hY b)
    calc _ ≤ s * (2 * (Y ^ b * Y ^ b)) + r * (2 * (Y ^ b * Y ^ b)) := add_le_add h1 h2
      _ = d * (2 * (Y ^ b * Y ^ b)) := by rw [← hd]; ring
      _ ≤ Y ^ b * (Y * (Y ^ b * Y ^ b)) := Nat.mul_le_mul h_d_le_ypow (Nat.mul_le_mul_right _ hY)
      _ = Y ^ (3 * b + 1) := by ring

private theorem degree_and_height_bound_for_composed_polynomial (hY : 2 ≤ Y) (hd : s + r = d) (hb : d ≤ b) {c : ℕ} (P : MvPolynomial (Fin d) ℤ)
    (hP : MainHypothesis 2 c P) :
    (aeval (affine_linear_poly S ξ) (double_variable_polynomial_map S.scale c P)).totalDegree ≤ c ∧
      mv_polynomial_l1_norm_polynomial_l1_norm_height (aeval (affine_linear_poly S ξ) (double_variable_polynomial_map S.scale c P)) ≤ Y ^ (c + b * c + (3 * b + 1) * c) := by
  have hq := S.scale_nonzero_bound.2
  have h_kappa_prop : 1 ≤ Y ^ b := Nat.one_le_pow _ _ (by omega)
  have hL : ∀ l, MainHypothesis (Y ^ (3 * b + 1)) 1 (affine_linear_poly S ξ l) := fun l => by
    have := degree_and_height_bound_for_evaluation_polynomial S ξ hY hd hb l
    exact ⟨this.1, by simpa using this.2⟩
  have hm : ∀ m ∈ P.support, (m.sum fun _ e => e) ≤ c := fun m hm => (le_totalDegree hm).trans hP.1
  simp only [double_variable_polynomial_map, map_sum]
  constructor
  · exact sum_degree_le_max_degree _ _ fun m hm' => (aeval_monomial_degree_and_norm_bound _ hL m _).1.trans (by simpa using hm m hm')
  · refine (mv_polynomial_l1_norm_finset_sum_le _ _).trans ?_
    calc _ ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * (Y ^ (b * c) * Y ^ ((3 * b + 1) * c)) :=
          Finset.sum_le_sum fun m hm' => by
            refine (aeval_monomial_degree_and_norm_bound _ hL m _).2.trans ?_
            rw [Int.natAbs_mul, Int.natAbs_pow, mul_assoc]
            refine Nat.mul_le_mul_left _ (Nat.mul_le_mul ?_ ?_)
            · calc S.scale.natAbs ^ (c - m.sum fun _ e => e) ≤ (Y ^ b) ^ (c - m.sum fun _ e => e) :=
                    Nat.pow_le_pow_left hq _
                _ ≤ (Y ^ b) ^ c := Nat.pow_le_pow_right h_kappa_prop (Nat.sub_le _ _)
                _ = Y ^ (b * c) := (pow_mul _ _ _).symm
            · rw [one_mul, ← pow_mul]
              exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (hm m hm'))
      _ = mv_polynomial_l1_norm_polynomial_l1_norm_height P * (Y ^ (b * c) * Y ^ ((3 * b + 1) * c)) := by rw [mv_polynomial_l1_norm_polynomial_l1_norm_height, Finset.sum_mul]
      _ ≤ Y ^ c * (Y ^ (b * c) * Y ^ ((3 * b + 1) * c)) :=
          Nat.mul_le_mul_right _ (hP.2.trans (Nat.pow_le_pow_left hY c))
      _ = Y ^ (c + b * c + (3 * b + 1) * c) := by ring

private theorem height_bound_for_indexed_construction (hY : 2 ≤ Y) (hd : s + r = d) (hb : d ≤ b) {c : ℕ} (hξ : ∀ i, MainHypothesis 2 c (ξ i))
    (i : germ_implicit_function r a ξ) : MainHypothesis Y (4 * (c + 1) * (b + 1)) (build_covering_data S ξ c i) := by
  have hT : ∀ {e : ℕ}, e ≤ 4 * (c + 1) * (b + 1) → Y ^ e ≤ Y ^ (4 * (c + 1) * (b + 1)) :=
    fun h => Nat.pow_le_pow_right (by omega) h
  rcases i with i | _ | k
  · have h := degree_and_height_bound_for_quadratic_form S ξ hY i
    exact ⟨h.1.trans (by nlinarith), h.2.trans (hT (by nlinarith))⟩
  · refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_X _).trans_le (by nlinarith))
      (by rw [totalDegree_C]; omega)), (sub_triangular _ _).trans ?_⟩
    rw [norm_const_x, norm_variable]
    refine le_trans ?_ (hT (e := 2) (by nlinarith))
    have : (2 : ℤ).natAbs = 2 := rfl
    rw [this]
    nlinarith
  · have h := degree_and_height_bound_for_composed_polynomial S ξ hY hd hb _ (hξ k.1)
    have hq := S.scale_nonzero_bound.2
    refine ⟨(totalDegree_sub _ _).trans (max_le ((constant_times_var_total_degree_le_one _ _).trans (by nlinarith))
      (h.1.trans (by nlinarith))), (sub_triangular _ _).trans ?_⟩
    rw [norm_const_times_var, Int.natAbs_pow]
    set E := c + b * c + (3 * b + 1) * c
    have h1 : S.scale.natAbs ^ c ≤ Y ^ E := (Nat.pow_le_pow_left hq c).trans (by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by simp only [E]; nlinarith))
    calc _ ≤ Y ^ E + Y ^ E := add_le_add h1 h.2
      _ ≤ Y ^ (E + 1) := by rw [pow_succ]; nlinarith
      _ ≤ _ := hT (by simp only [E]; nlinarith)

private theorem nonzero_matrix_quadratic_forms_3 (hc : ∀ i, S.pad_with_one i ≠ 0) (l : Fin s ⊕ germ_implicit_function r a ξ) : evaluation_2 S ξ l ≠ 0 := by
  rcases l with j | i | _ | k
  · exact hc j
  · simp only [evaluation_2, shift]
    split_ifs with h <;> simp [h]
  · simp [evaluation_2]
  · exact k.2

private theorem exists_polynomial_representation_hensel_lift_main_2 (hY : 2 ≤ Y) (hb : d ≤ b) {c : ℕ} (hξ : ∀ i, MainHypothesis 2 c (ξ i)) (l : Fin s ⊕ germ_implicit_function r a ξ) :
    ∃ P : MvPolynomial (Fin d) ℤ, P.totalDegree ≤ c + 1 ∧ mv_polynomial_l1_norm_polynomial_l1_norm_height P ≤ Y ^ (c + 3 * b + 1) ∧
      evaluation_2 S ξ l = aeval a P := by
  have hL := S.inv.2.2.1
  have hq := S.scale_nonzero_bound.2
  have h_d_le_ypow : d ≤ Y ^ b := hb.trans (nat_le_pow_self_algebraic_height_bounds_5 hY b)
  have h_kappa_prop : 1 ≤ Y ^ b := Nat.one_le_pow _ _ (by omega)
  have hmono : ∀ {e : ℕ}, e ≤ c + 3 * b + 1 → Y ^ e ≤ Y ^ (c + 3 * b + 1) :=
    fun h => Nat.pow_le_pow_right (by omega) h
  rcases l with j | i | _ | k
  · refine ⟨∑ l, C (S.left (.inl j) l) * X l,
      sum_degree_le_max_degree _ _ fun l _ => (constant_times_var_total_degree_le_one _ _).trans (by omega), ?_, ?_⟩
    · refine (sum_degree_bound_by_card_times_B _ _ (B := Y ^ b) fun l _ => by rw [norm_const_times_var]; exact hL _ _).trans ?_
      simp only [Finset.card_univ, Fintype.card_fin]
      calc d * Y ^ b ≤ Y ^ b * Y ^ b := Nat.mul_le_mul_right _ h_d_le_ypow
        _ = Y ^ (2 * b) := by ring
        _ ≤ _ := hmono (by omega)
    · simp [evaluation_2, galois_descent_data_galois_descent_heights.pad_with_one]
  · refine ⟨∑ l, C (S.scale * S.left (.inr i) l) * X l + C (shift S i), ?_, ?_, ?_⟩
    · exact (totalDegree_add _ _).trans (max_le (sum_degree_le_max_degree _ _ fun l _ =>
        (constant_times_var_total_degree_le_one _ _).trans (by omega)) (by rw [totalDegree_C]; omega))
    · refine (mv_polynomial_l1_norm_add_le _ _).trans ?_
      rw [norm_const_x]
      have h1 : mv_polynomial_l1_norm_polynomial_l1_norm_height (∑ l, C (S.scale * S.left (.inr i) l) * X l : MvPolynomial (Fin d) ℤ) ≤
          d * (Y ^ b * Y ^ b) := by
        refine (sum_degree_bound_by_card_times_B _ _ (B := Y ^ b * Y ^ b) fun l _ => ?_).trans (by simp)
        rw [norm_const_times_var, Int.natAbs_mul]
        exact Nat.mul_le_mul hq (hL _ _)
      have h2 := shift_natAbs_le_one_hensel_lift_main_2 S i
      have h3 : d * (Y ^ b * Y ^ b) ≤ Y ^ b * (Y ^ b * Y ^ b) := Nat.mul_le_mul_right _ h_d_le_ypow
      have h4 : 1 ≤ Y ^ b * (Y ^ b * Y ^ b) := Nat.one_le_iff_ne_zero.2 (by positivity)
      calc _ ≤ Y ^ b * (Y ^ b * Y ^ b) + Y ^ b * (Y ^ b * Y ^ b) := by omega
        _ ≤ Y * (Y ^ b * (Y ^ b * Y ^ b)) := by nlinarith
        _ = Y ^ (3 * b + 1) := by ring
        _ ≤ _ := hmono (by omega)
    · simp [evaluation_2, witt_vector_coefficient_evaluation, Finset.mul_sum, mul_assoc]
  · refine ⟨C 2, by rw [totalDegree_C]; omega, ?_, by simp [evaluation_2]⟩
    rw [norm_const_x]
    calc (2 : ℤ).natAbs = 2 := rfl
      _ ≤ Y := hY
      _ = Y ^ 1 := (pow_one Y).symm
      _ ≤ _ := hmono (by omega)
  · exact ⟨ξ k.1, (hξ k.1).1.trans (by omega),
      (hξ k.1).2.trans ((Nat.pow_le_pow_left hY c).trans (hmono (by omega))), rfl⟩

end System

theorem auxiliary_system_construction_instance : auxiliary_system_construction := by
  intro Y b c s r d N a S w ξ hY hd hb hS hξ hc
  have hq := S.scale_nonzero_bound.1
  have total_coeff_degree : ∀ i, (ξ i).totalDegree ≤ c := fun i => (hξ i).1
  let e : germ_implicit_function r a ξ ≃ Fin (Fintype.card (germ_implicit_function r a ξ)) := Fintype.equivFin _
  let σ : Fin s ⊕ germ_implicit_function r a ξ ≃ Fin s ⊕ Fin (Fintype.card (germ_implicit_function r a ξ)) := Equiv.sumCongr (Equiv.refl _) e
  have hσ : (evaluation_2 S ξ ∘ σ.symm) ∘ σ = evaluation_2 S ξ := funext fun u => by simp
  refine ⟨Fintype.card (germ_implicit_function r a ξ), fun i => rename σ (build_covering_data S ξ c (e.symm i)), evaluation_2 S ξ ∘ σ.symm,
    Matrix.of fun j u => matrix_extension S ξ w j (σ.symm u), fun k => σ (.inr (.inr (.inr k))),
    Fintype.card_pos_iff.2 ⟨.inr (.inl ())⟩, ?_, fun i => ⟨?_, ?_⟩, ?_, fun l => nonzero_matrix_quadratic_forms_3 S ξ hc _,
    ⟨fun j u => by simp [σ, matrix_extension], fun j i => ?_⟩, fun i => by simp [σ, evaluation_2],
    fun k => ⟨by simp [σ, evaluation_2], fun j => by simp [σ, matrix_extension]⟩, fun l => exists_polynomial_representation_hensel_lift_main_2 S ξ hY hb hξ (σ.symm l)⟩
  · have := Fintype.card_subtype_le (fun i : Fin N => aeval a (ξ i) ≠ 0)
    simp only [germ_implicit_function, nonvanishing_index_subtype, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin] at this ⊢
    omega
  · have h := height_bound_for_indexed_construction S ξ hY hd hb hξ (e.symm i)
    exact ⟨(totalDegree_rename_le _ _).trans h.1, (rename_invariant_lifted_polynomial_coefficient_bounds σ.injective _).le.trans h.2⟩
  · rw [aeval_rename, hσ]
    exact higher_order_eqn_vanishes S ξ total_coeff_degree (e.symm i)
  · have key : aeval (evaluation_2 S ξ ∘ σ.symm) (bounded_height_framework.V.four_distinct_indices.wit_jacobian_determinant fun i => rename σ (build_covering_data S ξ c (e.symm i))) =
        aeval (evaluation_2 S ξ) (bounded_height_framework.V.four_distinct_indices.wit_jacobian_determinant (build_covering_data S ξ c)) := by
      rw [bounded_height_framework.V.four_distinct_indices.wit_jacobian_determinant, bounded_height_framework.V.four_distinct_indices.wit_jacobian_determinant, AlgHom.map_det, AlgHom.map_det,
        ← Matrix.det_submatrix_equiv_self e.symm]
      congr 1
      ext i j
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply]
      have : (Sum.inr j : Fin s ⊕ Fin (Fintype.card (germ_implicit_function r a ξ))) = σ (.inr (e.symm j)) := by simp [σ]
      rw [this, pderiv_rename σ.injective, aeval_rename, hσ]
    rw [key]
    exact aeval_of_construction_nonzero S ξ c w hS hq
  · rw [← Equiv.sum_comp σ]
    simp only [pderiv_rename σ.injective, aeval_rename, hσ, Matrix.of_apply, Equiv.symm_apply_apply]
    exact chain_rule_derivative_assignment_higher_order_zero S ξ w hS hq total_coeff_degree j (e.symm i)

end bounded_height_framework.One
