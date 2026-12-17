module
public import Proofs.submodule_vertex_polynomial

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights.partial_product_composition_coefficients

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial spectral_character_approximation.arithmetic_geometry_heights.padic_submodule_bound

variable {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (F : labeled_edge_structure A k)

def partial_product_minimal_polynomial (b : ℕ) (m : Fin k) : ℤ[X] :=
  ∏ w ∈ (Finset.univ : Finset (Fin k)).filter (fun w => w < m), (Polynomial.X - Polynomial.C (F.node w)) ^ b

theorem partial_product_degree_bound (b : ℕ) {e' e : ℕ} (he : e' + k * b ≤ e) (m : Fin k) (j : ℕ) (hj : j < e') :
    (partial_product_minimal_polynomial F b m).natDegree + j < e := by
  have h1 : (partial_product_minimal_polynomial F b m).natDegree ≤ k * b := by
    unfold partial_product_minimal_polynomial
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => b) fun w _ => ?_).trans ?_
    · exact (Polynomial.natDegree_pow_le_of_le b (Polynomial.natDegree_X_sub_C_le (F.node w))).trans
        (Nat.mul_one b).le
    · rw [Finset.sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right b ((Finset.card_le_univ _).trans (Fintype.card_fin k).le)
  calc (partial_product_minimal_polynomial F b m).natDegree + j < k * b + e' := Nat.add_lt_add_of_le_of_lt h1 hj
    _ = e' + k * b := Nat.add_comm _ _
    _ ≤ e := he

theorem coeff_comp_shift_sum (c : ℤ) (b N : ℕ) (f : ℤ[X]) (hf : f.natDegree < N) (a : Fin b) :
    ∑ n : Fin N, binomial_falling_matrix c b N a n * f.coeff n = (f.comp (Polynomial.X + Polynomial.C c)).coeff a := by
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_over_range' _ (fun n => by simp) N hf,
    Polynomial.finset_sum_coeff, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow]
  simp only [binomial_falling_matrix, Matrix.of_apply]
  ring

theorem matrix_entry_comp_coeff (q : ℤ[X]) (b : ℕ) {e' e : ℕ}
    (hq : ∀ i : Fin e', (q * Polynomial.X ^ (i : ℕ)).natDegree < e) (j : Fin b) (v : Fin k) (i : Fin e') :
    (F.binomial_matrix_step_function_and_node_energy b e * poly_coeff_matrix_matrix_step_filtration_foundations q e' e) (j, v) i =
      ((q * Polynomial.X ^ (i : ℕ)).comp (Polynomial.X + Polynomial.C (F.node v))).coeff j := by
  rw [Matrix.mul_apply, ← coeff_comp_shift_sum (F.node v) b e _ (hq i) j]
  rfl

theorem shifted_poly_natDegree_bound (b : ℕ) {e' e : ℕ} (he : e' + k * b ≤ e) (m : Fin k) (i : Fin e') :
    (partial_product_minimal_polynomial F b m * Polynomial.X ^ (i : ℕ)).natDegree < e := by
  have h1 := partial_product_degree_bound F b he m i i.2
  have h2 : (partial_product_minimal_polynomial F b m * Polynomial.X ^ (i : ℕ)).natDegree ≤ (partial_product_minimal_polynomial F b m).natDegree + i := by
    refine (Polynomial.natDegree_mul_le).trans ?_
    rw [Polynomial.natDegree_X_pow]
  omega

theorem comp_shift_eq_transformed (b : ℕ) (m : Fin k) :
    (partial_product_minimal_polynomial F b m).comp (Polynomial.X + Polynomial.C (F.node m)) = product_polynomial_over_nodes F b m := by
  unfold partial_product_minimal_polynomial product_polynomial_over_nodes
  rw [Polynomial.prod_comp]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
    Polynomial.C_sub]
  ring

theorem coeff_comp_mul_pow_shift (c : ℤ) (D P : ℤ[X])
    (h_divisor : D.comp (Polynomial.X + Polynomial.C c) = P) (b i j : ℕ) (hj : j < b) :
    ((D * Polynomial.X ^ i).comp (Polynomial.X + Polynomial.C c)).coeff j =
      ∑ r ∈ Finset.range b, (P * Polynomial.X ^ r).coeff j * (((i.choose r : ℕ) : ℤ) * c ^ (i - r)) := by
  rw [Polynomial.mul_comp, h_divisor, Polynomial.X_pow_comp, mul_comm P, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hsub : Finset.range (j + 1) ⊆ Finset.range b := fun x hx => by
    have := Finset.mem_range.1 hx
    exact Finset.mem_range.2 (by omega)
  rw [← Finset.sum_subset hsub ?_]
  · refine Finset.sum_congr rfl fun r hr => ?_
    have hr' := Finset.mem_range.1 hr
    rw [Polynomial.coeff_X_add_C_pow, Polynomial.coeff_mul_X_pow', if_pos (by omega)]
    ring
  · intro r _ hr
    have hr' : ¬ r < j + 1 := fun h => hr (Finset.mem_range.2 h)
    rw [Polynomial.coeff_mul_X_pow', if_neg (by omega), zero_mul]

theorem low_times_matrix_product_zero (b : ℕ) {e' e : ℕ} (he : e' + k * b ≤ e) (m : Fin k) :
    low (Fin b) m * F.binomial_matrix_step_function_and_node_energy b e * poly_coeff_matrix_matrix_step_filtration_foundations (partial_product_minimal_polynomial F b m) e' e = 0 := by
  rw [Matrix.mul_assoc]
  ext ⟨j, v⟩ i
  simp only [low, Matrix.diagonal_mul, Matrix.zero_apply]
  rw [matrix_entry_comp_coeff F _ b (shifted_poly_natDegree_bound F b he m) j v i]
  split_ifs with boolean_component_weight
  · rw [one_mul]
    have h_forall_k_j : (Polynomial.X - Polynomial.C (F.node v)) ^ b ∣ partial_product_minimal_polynomial F b m :=
      Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, boolean_component_weight⟩)
    have hX : (Polynomial.X : ℤ[X]) ^ b ∣
        (partial_product_minimal_polynomial F b m * Polynomial.X ^ (i : ℕ)).comp (Polynomial.X + Polynomial.C (F.node v)) := by
      obtain ⟨s, hs⟩ := h_forall_k_j
      rw [hs, mul_assoc, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
        Polynomial.X_comp, Polynomial.C_comp, add_sub_cancel_right]
      exact dvd_mul_right _ _
    exact (Polynomial.X_pow_dvd_iff.1 hX) j j.2
  · rw [zero_mul]

theorem high_times_matrix_product_factorization (b : ℕ) {e' e : ℕ} (he : e' + k * b ≤ e) (m : Fin k) :
    column_selector_matrix (Fin b) m * F.binomial_matrix_step_function_and_node_energy b e * poly_coeff_matrix_matrix_step_filtration_foundations (partial_product_minimal_polynomial F b m) e' e =
      poly_coeff_matrix_matrix_step_filtration_foundations (product_polynomial_over_nodes F b m) b b * binomial_falling_matrix (F.node m) b e' := by
  rw [Matrix.mul_assoc]
  ext j i
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [column_selector_matrix, ite_choice, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [matrix_entry_comp_coeff F _ b (shifted_poly_natDegree_bound F b he m) j m i,
    coeff_comp_mul_pow_shift (F.node m) _ _ (comp_shift_eq_transformed F b m) b i j j.2, Finset.sum_range]
  rfl

end spectral_character_approximation.arithmetic_geometry_heights.partial_product_composition_coefficients
