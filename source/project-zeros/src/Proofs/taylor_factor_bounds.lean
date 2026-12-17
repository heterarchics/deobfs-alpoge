module

public import Proofs.shear_matrix_node_polynomials
public import Proofs.relation_measure_decomposition

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights.rank_submodule_and_taylor_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 Matrix Polynomial

variable {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ}

theorem taylor_coefficient_sum_formula (c : ℤ) (f' p : ℤ[X]) {N : ℕ} (hp : p.natDegree < N) (i : ℕ) :
    ∑ n : Fin N, ((Polynomial.X + C c) ^ (n : ℕ) * f').coeff i * p.coeff n = (taylor c p * f').coeff i := by
  conv_rhs => rw [p.as_sum_range' N hp]
  rw [map_sum, Finset.sum_mul, finsetSum_coeff,
    ← Fin.sum_univ_eq_sum_range (fun n => (taylor c (monomial n (p.coeff n)) * f').coeff i) N]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [taylor_monomial, mul_assoc, coeff_C_mul, mul_comm]

theorem taylor_factor_product_formula (F : labeled_edge_structure A k) (c : ℤ) (w : Fin k) :
    taylor c (F.node_polynomial_product_step_function_and_node_energy w) = ∏ u ∈ Finset.univ.erase w, (Polynomial.X + C (c - F.node u)) := by
  rw [taylor_apply, labeled_edge_structure.node_polynomial_product_step_function_and_node_energy, Polynomial.prod_comp]
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [sub_comp, X_comp, C_comp, C_sub]
  ring

theorem taylor_factor_degree_bound (F : labeled_edge_structure A k) (w : Fin k) : (F.node_polynomial_product_step_function_and_node_energy w).natDegree ≤ k - 1 := by
  unfold labeled_edge_structure.node_polynomial_product_step_function_and_node_energy
  refine (natDegree_prod_le _ _).trans ?_
  refine (Finset.sum_le_sum fun u _ => natDegree_X_sub_C_le (F.node u)).trans ?_
  simp [Finset.card_erase_of_mem]

theorem degree_bound_of_powered_lagrange_term (F : labeled_edge_structure A k) (j : Fin (2 * F.pair_relation_def)) (w : Fin k) :
    ((Polynomial.X - C (F.node w)) ^ (j : ℕ) * F.node_polynomial_product_step_function_and_node_energy w ^ (2 * F.pair_relation_def)).natDegree < k * (2 * F.pair_relation_def) := by
  have h2 : ((Polynomial.X - C (F.node w)) ^ (j : ℕ)).natDegree ≤ (j : ℕ) := by
    refine natDegree_pow_le.trans ?_
    rw [natDegree_X_sub_C, mul_one]
  have h3 : (F.node_polynomial_product_step_function_and_node_energy w ^ (2 * F.pair_relation_def)).natDegree ≤ 2 * F.pair_relation_def * (k - 1) :=
    natDegree_pow_le.trans (Nat.mul_le_mul_left _ (taylor_factor_degree_bound F w))
  have hj := j.isLt
  have e : k * (2 * F.pair_relation_def) = 2 * F.pair_relation_def * (k - 1) + 2 * F.pair_relation_def := by
    have := F.two_le
    calc k * (2 * F.pair_relation_def) = (k - 1 + 1) * (2 * F.pair_relation_def) := by rw [Nat.sub_add_cancel (by omega)]
      _ = _ := by ring
  calc _ ≤ _ := natDegree_mul_le
    _ ≤ (j : ℕ) + 2 * F.pair_relation_def * (k - 1) := add_le_add h2 h3
    _ < k * (2 * F.pair_relation_def) := by rw [e]; linarith

theorem matrix_factorization_exists_rank_submodule_and_taylor_bounds (F : labeled_edge_structure A k) (v : Fin k) :
    ∃ Q : Matrix (Fin (2 * F.pair_relation_def)) (Fin (k * (2 * F.pair_relation_def))) ℤ,
      Q * F.interpolation_matrix = (F.eval_polynomial_at_node v ^ (2 * (2 * F.pair_relation_def))) • ite_choice ℤ (fun i : Fin (2 * F.pair_relation_def) => (i, v)) := by
  obtain ⟨f', hf'⟩ := spectral_character_approximation.arithmetic_geometry_heights.exists_poly_coeff_factorization (σ := ↥(Finset.univ.erase v))
    (fun u => F.node v - F.node u)
    (fun u => sub_ne_zero.mpr fun h => (Finset.mem_erase.mp u.2).1 (F.inj h).symm)
    (fun _ => 2 * F.pair_relation_def) (2 * F.pair_relation_def)
  refine ⟨Matrix.of fun i n => ((Polynomial.X + C (F.node v)) ^ (n : ℕ) * f').coeff i, ?_⟩
  ext i ⟨j, w⟩
  have hi := i.isLt
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply, labeled_edge_structure.interpolation_matrix]
  rw [taylor_coefficient_sum_formula _ _ _ (degree_bound_of_powered_lagrange_term F j w)]
  by_cases hw : w = v
  · subst hw
    simp only [Matrix.smul_apply, ite_choice, smul_eq_mul, Prod.mk.injEq, and_true, mul_ite, mul_one,
      mul_zero]
    have hT : taylor (F.node w) ((Polynomial.X - C (F.node w)) ^ (j : ℕ) * F.node_polynomial_product_step_function_and_node_energy w ^ (2 * F.pair_relation_def)) =
        Polynomial.X ^ (j : ℕ) * ∏ s : ↥(Finset.univ.erase w), (Polynomial.X + C (F.node w - F.node s)) ^ (2 * F.pair_relation_def) := by
      rw [taylor_mul, taylor_pow, taylor_pow, taylor_factor_product_formula, map_sub, taylor_X, taylor_C,
        add_sub_cancel_right, Finset.prod_pow]
      congr 2
      exact Finset.prod_subtype _ (fun _ => Iff.rfl) _
    have hdisc : F.eval_polynomial_at_node w = ∏ u ∈ Finset.univ.erase w, (F.node w - F.node u) := by
      simp [labeled_edge_structure.eval_polynomial_at_node, labeled_edge_structure.node_polynomial_product_step_function_and_node_energy, eval_prod]
    have H_product_rule : ∏ s : ↥(Finset.univ.erase w), (F.node w - F.node s) ^ (2 * F.pair_relation_def + 2 * F.pair_relation_def) =
        F.eval_polynomial_at_node w ^ (2 * (2 * F.pair_relation_def)) := by
      have hs : ∏ s : ↥(Finset.univ.erase w), (F.node w - F.node s) =
          ∏ u ∈ Finset.univ.erase w, (F.node w - F.node u) :=
        (Finset.prod_subtype (Finset.univ.erase w) (fun _ => Iff.rfl) fun u => F.node w - F.node u).symm
      rw [Finset.prod_pow, hs, ← hdisc]
      ring
    rw [hT, mul_assoc, coeff_X_pow_mul']
    by_cases hji : j = i
    · subst hji
      rw [if_pos le_rfl, Nat.sub_self, hf' 0 (by omega), if_pos rfl, if_pos rfl, H_product_rule]
    · rw [if_neg hji]
      split_ifs with hle
      · rw [hf' _ (by omega), if_neg]
        intro h
        exact hji (Fin.ext (by omega))
      · rfl
  · simp only [Matrix.smul_apply, ite_choice, smul_eq_mul, Prod.mk.injEq, hw, and_false, ite_false,
      mul_zero]
    have hX : (Polynomial.X : ℤ[X]) ∣ taylor (F.node v) (F.node_polynomial_product_step_function_and_node_energy w) := by
      rw [taylor_factor_product_formula]
      have boolean_component_weight : v ∈ Finset.univ.erase w := Finset.mem_erase.mpr ⟨Ne.symm hw, Finset.mem_univ _⟩
      calc (Polynomial.X : ℤ[X]) = Polynomial.X + C (F.node v - F.node v) := by
            rw [sub_self, map_zero, add_zero]
        _ ∣ _ := Finset.dvd_prod_of_mem (fun u => Polynomial.X + C (F.node v - F.node u)) boolean_component_weight
    have hdvd : (Polynomial.X : ℤ[X]) ^ (2 * F.pair_relation_def) ∣
        taylor (F.node v) ((Polynomial.X - C (F.node w)) ^ (j : ℕ) * F.node_polynomial_product_step_function_and_node_energy w ^ (2 * F.pair_relation_def)) * f' := by
      rw [taylor_mul, taylor_pow, taylor_pow]
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (pow_dvd_pow_of_dvd hX _) _) _
    exact X_pow_dvd_iff.mp hdvd i hi

end spectral_character_approximation.arithmetic_geometry_heights.rank_submodule_and_taylor_bounds
