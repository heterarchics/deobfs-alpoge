module
public import Proofs.block_matrix_valuation
public import Proofs.coeff_vector_degree_bound
public import Proofs.pi_map_submodule_rank
public import Proofs.submodule_matrix_rank_properties

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.evaluation_subspace_2.block_diagonal_resultant

open entropy_decomposition_determinant additive_combinatorics_sieve additive_combinatorics_sieve.Field normed_smul_metric_space

theorem coeff_sum_shift_identity_house_bound_infrastructure {K : Type} [CommRing K] (Q F : K[X]) {n r : ℕ} (hr : r < n) :
    ∑ j : Fin n, (Q * X ^ (j : ℕ)).coeff r * F.coeff j = (Q * F).coeff r := by
  rw [mul_comm Q F, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a c => F.coeff a * Q.coeff c)]
  simp only [Fin.sum_univ_eq_sum_range (fun j => (Q * X ^ j).coeff r * F.coeff j) n]
  simp_rw [coeff_mul_X_pow', ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  have hs : (Finset.range n).filter (fun j => j ≤ r) = Finset.range (r + 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hs]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem resultant_multiplicative {K : Type} [CommRing K] (Q R : K[X]) (n : ℕ) :
    matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations Q n n * matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations R n n = matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations (Q * R) n n := by
  ext r i
  simp only [Matrix.mul_apply, matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations]
  rw [coeff_sum_shift_identity_house_bound_infrastructure Q (R * X ^ (i : ℕ)) r.2, mul_assoc]

theorem resultant_invertible {K : Type} [Field K] (Q : K[X]) (hQ : Q.coeff 0 ≠ 0) (n : ℕ) :
    ∃ R : K[X], matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations Q n n * matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations R n n = 1 := by
  have hX : IsCoprime (X ^ n : K[X]) Q := by
    apply IsCoprime.pow_left
    rw [Irreducible.coprime_iff_not_dvd irreducible_X, X_dvd_iff]
    exact hQ
  obtain ⟨a, c, hac⟩ := hX
  refine ⟨c, ?_⟩
  rw [resultant_multiplicative]
  have one_minus_eps_commutes_with_ad : Q * c = 1 - a * X ^ n := by rw [← hac]; ring
  ext r i
  simp only [matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations, Matrix.one_apply]
  rw [one_minus_eps_commutes_with_ad, sub_mul, one_mul, coeff_sub, mul_assoc, ← pow_add, coeff_mul_X_pow', coeff_X_pow]
  have hr : ¬ (n + (i : ℕ) ≤ r) := by omega
  rw [if_neg hr, sub_zero]; simp only [Fin.ext_iff]

section Blocks

variable {L : Type} [Field L] {k m : ℕ}

def block_diagonal_matrix_house_bound_infrastructure (f : Fin k → Matrix (Fin m) (Fin m) L) : Matrix (Fin k × Fin m) (Fin k × Fin m) L :=
  Matrix.of fun p p' => if p.1 = p'.1 then f p.1 p.2 p'.2 else 0

theorem block_diag_mul_house_bound_infrastructure (f g : Fin k → Matrix (Fin m) (Fin m) L) : block_diagonal_matrix_house_bound_infrastructure f * block_diagonal_matrix_house_bound_infrastructure g = block_diagonal_matrix_house_bound_infrastructure fun v => f v * g v := by
  ext p p'
  simp only [block_diagonal_matrix_house_bound_infrastructure, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single p.1]
  · by_cases hp : p.1 = p'.1
    · simp [hp, Matrix.mul_apply]
    · simp [hp]
  · intro w _ hw
    simp [Ne.symm hw]
  · simp

theorem block_diag_one_house_bound_infrastructure : block_diagonal_matrix_house_bound_infrastructure (fun _ : Fin k => (1 : Matrix (Fin m) (Fin m) L)) = 1 := by
  ext p p'
  simp only [block_diagonal_matrix_house_bound_infrastructure, Matrix.of_apply, Matrix.one_apply, Prod.ext_iff]
  by_cases h1 : p.1 = p'.1 <;> by_cases h2 : p.2 = p'.2 <;> simp [h1, h2]

end Blocks

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : masking_structure L} {k : ℕ}

theorem map_block_diag_factorization (E : h.matrix_family_structure k) (b : ℕ) :
    (block_matrix_valuation.block_matrix_def_block_matrix_valuation E b).map (algebraMap (𝓞 L) L) =
      block_diagonal_matrix_house_bound_infrastructure fun v => matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations ((block_matrix_valuation.option_elim_nat E b v).map (algebraMap (𝓞 L) L)) (2 * b) (2 * b) := by
  ext p p'
  simp only [block_matrix_valuation.block_matrix_def_block_matrix_valuation, block_diagonal_matrix_house_bound_infrastructure, Matrix.map_apply, Matrix.of_apply]
  split_ifs
  · simp only [matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations, ← Polynomial.coeff_map, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
  · simp

theorem matrix_product_equals_block_diag (E : h.matrix_family_structure k) (b : ℕ) :
    (toF (swap_limit E b) : Matrix (Fin k × Fin (2 * b)) (Fin (matrix_dim k b)) L) *
      (toF (dual_matrix E b) : Matrix (Fin (matrix_dim k b)) (Fin k × Fin (2 * b)) L) =
      block_diagonal_matrix_house_bound_infrastructure fun v => matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations ((block_matrix_valuation.option_elim_nat E b v).map (algebraMap (𝓞 L) L)) (2 * b) (2 * b) := by
  rw [← Matrix.map_mul, block_matrix_valuation.product_of_constructions_equals_block_matrix, map_block_diag_factorization]

theorem sub_module_map_bound (z : Fin k → h.W.M.F) (b : ℕ) (q : Fin k → L[X]) :
    matroid_structure_entropy_decomposition_determinant_4.Sub.map (block_diagonal_matrix_house_bound_infrastructure fun v => matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations (q v) (2 * b) (2 * b)) (evaluation_subspace h z b) ≤ evaluation_subspace h z b := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2, matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le]
  intro x hx
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x]
  unfold evaluation_subspace at hx ⊢
  rw [matrix_step_filtration_foundations.pi_mem_iff_forall] at hx ⊢
  intro p
  rw [mulVec_apply_x]
  have e : (fun _ : Unit => ∑ p', (block_diagonal_matrix_house_bound_infrastructure fun v => matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations (q v) (2 * b) (2 * b)) p p' • x p') =
      ∑ p', (block_diagonal_matrix_house_bound_infrastructure fun v => matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations (q v) (2 * b) (2 * b)) p p' • (fun _ : Unit => x p') := by
    funext u; simp [Finset.sum_apply]
  rw [e]
  refine Submodule.sum_mem _ fun p' _ => ?_
  by_cases hp : p.1 = p'.1 ∧ (p'.2 : ℕ) ≤ p.2
  · refine Submodule.smul_mem _ _ ?_
    have hle : (z p'.1).step ((b : ℝ) - (p'.2 : ℝ)) ≤ (z p.1).step ((b : ℝ) - (p.2 : ℝ)) := by
      rw [hp.1]
      apply (z p'.1).anti
      have : ((p'.2 : ℕ) : ℝ) ≤ (p.2 : ℕ) := by exact_mod_cast hp.2
      linarith
    exact matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.mp hle (hx p')
  · have h0 : (block_diagonal_matrix_house_bound_infrastructure fun v => matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations (q v) (2 * b) (2 * b)) p p' = 0 := by
      simp only [block_diagonal_matrix_house_bound_infrastructure, Matrix.of_apply, matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations]
      split_ifs with h1
      · rw [coeff_mul_X_pow', if_neg fun hle => hp ⟨h1, hle⟩]
      · rfl
    rw [h0, zero_smul]; exact Submodule.zero_mem _

theorem matrix_product_submodule_le (E : h.matrix_family_structure k) (z : Fin k → h.W.M.F) (b : ℕ) :
    matroid_structure_entropy_decomposition_determinant_4.Sub.map ((toF (swap_limit E b) : Matrix (Fin k × Fin (2 * b)) (Fin (matrix_dim k b)) L) *
      (toF (dual_matrix E b) : Matrix (Fin (matrix_dim k b)) (Fin k × Fin (2 * b)) L)) (evaluation_subspace h z b) ≤ evaluation_subspace h z b := by
  rw [matrix_product_equals_block_diag]
  exact sub_module_map_bound z b _

theorem matrix_product_det_nonzero (E : h.matrix_family_structure k) (b : ℕ) :
    ((toF (swap_limit E b) : Matrix (Fin k × Fin (2 * b)) (Fin (matrix_dim k b)) L) *
      (toF (dual_matrix E b) : Matrix (Fin (matrix_dim k b)) (Fin k × Fin (2 * b)) L)).det ≠ 0 := by
  choose R hR using fun v => resultant_invertible ((block_matrix_valuation.option_elim_nat E b v).map (algebraMap (𝓞 L) L))
    (by rw [Polynomial.coeff_map]; exact NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (block_matrix_valuation.block_polynomial_constant_nonzero E b v))
    (2 * b)
  have h1 : (toF (swap_limit E b) : Matrix (Fin k × Fin (2 * b)) (Fin (matrix_dim k b)) L) *
      (toF (dual_matrix E b) : Matrix (Fin (matrix_dim k b)) (Fin k × Fin (2 * b)) L) *
        block_diagonal_matrix_house_bound_infrastructure (fun v => matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations (R v) (2 * b) (2 * b)) = 1 := by
    rw [matrix_product_equals_block_diag, block_diag_mul_house_bound_infrastructure]
    simp only [hR]
    exact block_diag_one_house_bound_infrastructure
  intro h0
  have h2 := congrArg Matrix.det h1
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h2
  exact zero_ne_one h2

theorem submodule_map_eq_of_det_ne_zero {ι : Type} [Fintype ι] [DecidableEq ι] {t : Matrix ι ι L} (ht : t.det ≠ 0)
    {X : h.W.M.Sub ι} (hX : matroid_structure_entropy_decomposition_determinant_4.Sub.map t X ≤ X) : matroid_structure_entropy_decomposition_determinant_4.Sub.map t X = X := by
  refine matrix_step_filtration_foundations.cocycle_rotation_degree_bounds.eq_of_le_and_rank_le_cocycle_rotation_degree_bounds hX ?_
  rw [matrix_step_filtration_foundations.cocycle_rotation_degree_bounds.rank_map_of_ker_trivial (matrix_step_filtration_foundations.cocycle_rotation_degree_bounds.ker_invertible_matrix_trivial ht)]

theorem coeff_zero_nonzero_block_diagonal_resultant (E : h.matrix_family_structure k) (h₀ : E.twisted_all_steps_in_complement (0, 1)) :
    algebraMap (𝓞 L) L ((theta_element E).coeff 0) ≠ 0 := by
  have hc : (theta_element E).coeff 0 = ∏ v, E.parameterized_level_map v 0 1 := by
    simp [theta_element, cross_rel, matrix_step_filtration_foundations.matrix_row_to_poly, coeff_zero_prod]
  rw [hc, map_prod]
  refine Finset.prod_ne_zero_iff.mpr fun v _ => ?_
  have boolean_component_weight := h₀.2 v
  simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.integral_step_def, mul_zero, mul_one, zero_add] at boolean_component_weight
  rw [E.cast v] at boolean_component_weight
  simpa only [toF, Matrix.map_apply] using boolean_component_weight

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.evaluation_subspace_2.block_diagonal_resultant
