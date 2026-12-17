module

public import Proofs.binomial_coeff_matrix
public import Proofs.shear_matrix_node_polynomials
public import Proofs.submodule_lattice_operations_2
public import Proofs.unipotent_matrix_action
public import Proofs.step_function_sum_identities

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights.pullback_submodule_and_distance_bounds.polynomial_coefficient_matrix_and_unipotent

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial normed_smul_metric_space spectral_character_approximation.arithmetic_geometry_heights spectral_character_approximation.arithmetic_geometry_heights.pullback_submodule_and_distance_bounds

variable {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ}

private theorem taylor_coefficient_formula_polynomial_coefficient_matrix_and_unipotent (c : ℤ) (f : ℤ[X]) {N : ℕ} (hf : f.natDegree < N) (m : ℕ) :
    (Polynomial.taylor c f).coeff m =
      ∑ n : Fin N, c ^ ((n : ℕ) - m) * ((n : ℕ).choose m : ℤ) * f.coeff n := by
  conv_lhs => rw [f.as_sum_range' N hf]
  simp only [map_sum, Polynomial.taylor_monomial, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_add_C_pow]
  rw [← Fin.sum_univ_eq_sum_range (fun n => f.coeff n * (c ^ (n - m) * (n.choose m : ℤ))) N]
  exact Finset.sum_congr rfl fun n _ => by ring

private theorem node_polynomial_degree_bound (node : Fin k → ℤ) : (node_polynomial node).natDegree ≤ k := by
  unfold node_polynomial
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  refine (Finset.sum_le_sum fun w _ => Polynomial.natDegree_X_sub_C_le (node w)).trans ?_
  simp

private theorem monomial_degree_bound_polynomial_coefficient_matrix_and_unipotent (node : Fin k → ℤ) {R : ℕ} (p : Fin (2 * R) × Fin k) :
    ((Polynomial.X : ℤ[X]) ^ (p.2 : ℕ) * node_polynomial node ^ (p.1 : ℕ)).natDegree < 2 * R * k := by
  have h1 := Polynomial.natDegree_mul_le (p := (Polynomial.X : ℤ[X]) ^ (p.2 : ℕ)) (q := node_polynomial node ^ (p.1 : ℕ))
  have h2 : ((Polynomial.X : ℤ[X]) ^ (p.2 : ℕ)).natDegree ≤ p.2 := Polynomial.natDegree_X_pow_le _
  have h3 : (node_polynomial node ^ (p.1 : ℕ)).natDegree ≤ (p.1 : ℕ) * k :=
    Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ (node_polynomial_degree_bound node))
  have h4 : (p.1 : ℕ) * k + k ≤ 2 * R * k := by
    have := Nat.mul_le_mul_right k (Nat.succ_le_of_lt p.1.2)
    rwa [Nat.succ_mul] at this
  have h5 := p.2.2
  omega

private theorem coefficient_identity_polynomial_coefficient_matrix_and_unipotent (node : Fin k → ℤ) {R : ℕ} (v : Fin k) (m : Fin (2 * R * k)) (m' : Fin (2 * R))
    (hm : (m : ℕ) = m') (p : Fin (2 * R) × Fin k) :
    ∑ n, binomial_power_matrix (node v) (2 * R * k) m n * polynomial_coefficient_matrix_polynomial_coefficient_matrix_and_unipotent node R n p = taylor_coefficient_matrix node R (m', v) p := by
  simp only [binomial_power_matrix, polynomial_coefficient_matrix_polynomial_coefficient_matrix_and_unipotent, taylor_coefficient_matrix, Matrix.of_apply]
  rw [taylor_coefficient_formula_polynomial_coefficient_matrix_and_unipotent (node v) _ (monomial_degree_bound_polynomial_coefficient_matrix_and_unipotent node p), hm]

private theorem matrix_product_rational_cast {ι κ μ : Type} [Fintype κ] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (i : μ) (j : ι) :
    (matrix_map_int_to_ring ℚ s * matrix_map_int_to_ring ℚ t) i j = ((∑ n, s i n * t n j : ℤ) : ℚ) := by
  simp [matrix_map_int_to_ring, Matrix.mul_apply]

theorem pull_evaluation_identity (E : bounded_matrix_family A k) (node : Fin k → ℤ) (hg : ∀ v, E.parameterized_level_map v = foldr_update (node v)) {R : ℕ}
    (hR : ∀ v, E.R v = R) :
    pull node R (step_sub_module E.z R) = (E.step_infimum_submodule (2 * R * k)).preimage_2 (matrix_map_int_to_ring ℚ (polynomial_coefficient_matrix_polynomial_coefficient_matrix_and_unipotent node R)) := by
  ext x
  rw [pull, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, mem_D_basis_iff_existence E node hg hR]
  simp only [step_sub_module, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_iSup, matrix_step_filtration_foundations.pi_mem_iff_forall, matrix_to_linear_map_mul_apply]
  have key : ∀ (v : Fin k) (m : Fin (2 * R * k)) (m' : Fin (2 * R)), (m : ℕ) = m' →
      base_tag_true A.M.W (matrix_map_int_to_ring ℚ (binomial_power_matrix (node v) (2 * R * k)) * matrix_map_int_to_ring ℚ (polynomial_coefficient_matrix_polynomial_coefficient_matrix_and_unipotent node R)) x m =
        base_tag_true A.M.W (matrix_map_int_to_ring ℚ (taylor_coefficient_matrix node R)) x (m', v) := by
    intro v m m' hm
    rw [mulVec_apply_x, mulVec_apply_x]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [matrix_product_rational_cast, coefficient_identity_polynomial_coefficient_matrix_and_unipotent node v m m' hm p]
    simp [matrix_map_int_to_ring]
  constructor
  · intro h v m
    by_cases hm : (m : ℕ) < 2 * R
    · rw [key v m ⟨m, hm⟩ rfl]
      exact h v ⟨m, hm⟩
    · have hle : ((R : ℝ) - ((m : ℕ) : ℝ)) ≤ -(E.R v : ℝ) := by
        rw [hR v]
        have : ((2 * R : ℕ) : ℝ) ≤ ((m : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_not_lt hm
        push_cast at this
        linarith
      rw [probabilistic_independence_bounds.projective_line_submodule_rank.step_top_for_large_a (E.int v) hle]
      trivial
  · intro h v m'
    have hk : 0 < k := Fin.pos v
    have hm : (m' : ℕ) < 2 * R * k := by
      have := m'.2
      have : 2 * R ≤ 2 * R * k := Nat.le_mul_of_pos_right _ hk
      omega
    have := h v ⟨m', hm⟩
    rwa [key v ⟨m', hm⟩ m' rfl] at this


end spectral_character_approximation.arithmetic_geometry_heights.pullback_submodule_and_distance_bounds.polynomial_coefficient_matrix_and_unipotent
