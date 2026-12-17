import Proofs.matrix_ring_hom_properties

set_option autoImplicit false
noncomputable section
namespace bilinear_form_shift_operator
open Matrix Complex
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev epsilon_closure {R : Type} (x : ι × ι → R) (j : ι) : ι → R := fun i => x (i, j)

theorem matrix_mul_column_commutes {R : Type} [CommRing R] (A : Matrix ι ι R) (x : ι × ι → R) (j : ι) : epsilon_closure (mollified_bound A *ᵥ x) j = A *ᵥ epsilon_closure x j := by
  ext i
  simp [mollified_bound, mulVec, dotProduct, blockDiagonal_apply, Fintype.sum_prod_type]

theorem bilinear_form_decomposition_bilinear_form_shift_operator (E : Matrix ι ι ℤ) (x y : ι × ι → ℝ) : sigma_ratio (mollified_bound E) x y = ∑ j, sigma_ratio E (epsilon_closure x j) (epsilon_closure y j) := by
  have : (mollified_bound E).map (Int.cast : ℤ → ℝ) = mollified_bound (E.map Int.cast) := blockDiagonal_map _ _ Int.cast_zero
  simp only [sigma_ratio, this, ← matrix_mul_column_commutes, dotProduct, Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem quadratic_form_decomposition_bilinear_form_shift_operator (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (x : ι × ι → ℝ) :
    squared_norm_vector (mollified_bound E) (mollified_bound J) x = ∑ j, squared_norm_vector E J (epsilon_closure x j) := by simp only [squared_norm_vector, bilinear_form_decomposition_bilinear_form_shift_operator, matrix_mul_column_commutes]

theorem product_over_columns_bilinear_form_shift_operator (E : Matrix ι ι ℤ) (x y : ι × ι → ℝ) :
    e_anticommutation (sigma_ratio (mollified_bound E) x y / 2) = ∏ j, e_anticommutation (sigma_ratio E (epsilon_closure x j) (epsilon_closure y j) / 2) := by
  simp only [e_anticommutation, bilinear_form_decomposition_bilinear_form_shift_operator, Finset.sum_div, ofReal_sum, Finset.mul_sum, exp_sum]

theorem theta_product_decomposition_bilinear_form_shift_operator (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) (y p : ι × ι → ℝ) :
    periodicity_data_structure (mollified_bound E) y (power_sum_product_bound θ) p = ∏ j, periodicity_data_structure E (epsilon_closure y j) θ (epsilon_closure p j) := by
  simp only [periodicity_data_structure, product_over_columns_bilinear_form_shift_operator, Finset.prod_mul_distrib]
  rfl

theorem block_matrix_square_neg_one {R : Type} [CommRing R] {A : Matrix ι ι R} (h : A * A = -1) : mollified_bound A * mollified_bound A = -1 := by
  rw [mollified_bound, ← blockDiagonal_mul, ← blockDiagonal_one, ← blockDiagonal_neg]
  exact congrArg _ (funext fun _ => h)

theorem block_matrix_preserves_condition {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} (h : hermitian_complex_structure E J) : hermitian_complex_structure (mollified_bound E) (mollified_bound J) where
  perm_congr_left_right := by
    rw [mollified_bound, blockDiagonal_transpose, ← blockDiagonal_neg]
    exact congrArg _ (funext fun _ => h.perm_congr_left_right)
  teichm_ller_lift := by
    rw [mollified_bound, det_blockDiagonal, Finset.prod_const]
    exact h.teichm_ller_lift.pow _
  sq := block_matrix_square_neg_one h.sq
  sym x y := by simp only [bilinear_form_decomposition_bilinear_form_shift_operator, matrix_mul_column_commutes, h.sym (epsilon_closure x _)]
  pos x hx := by
    obtain ⟨⟨i, j⟩, hp⟩ := Function.ne_iff.1 hx
    rw [quadratic_form_decomposition_bilinear_form_shift_operator]
    refine Finset.sum_pos' (fun l _ => ?_) ⟨j, Finset.mem_univ _, h.pos _ fun h => hp (congrFun h i)⟩
    obtain e | e := eq_or_ne (epsilon_closure x l) 0
    exacts [by simp [e, squared_norm_vector, sigma_ratio], (h.pos _ e).le]

omit [DecidableEq ι] in
theorem norm_product_bound_bilinear_form_shift_operator {f : ι → ℂ} {η : ℝ} (h : ∀ j, ‖f j‖ ≤ Real.exp η) :
    ‖∏ j, f j‖ ≤ Real.exp (Fintype.card ι * η) := by
  rw [norm_prod, Real.exp_nat_mul, ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => h j

theorem block_matrix_theta_preservation {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {θ : (ι → ℝ) → ℂ} (T : relation_data_fast_growing_bounds_algebraic E J θ) : relation_data_fast_growing_bounds_algebraic (mollified_bound E) (mollified_bound J) (power_sum_product_bound θ) := by
  refine ⟨block_matrix_preserves_condition T.map_aeval_2, ⟨continuous_finset_prod _ fun j _ => T.c_prime_is_valid.cont.comp (by fun_prop), fun q w => ?_⟩,
    fun a => ?_, fun x => Finset.prod_congr rfl fun j _ => T.even (epsilon_closure x j), fun h => T.ne (funext fun x => ?_)⟩
  · convert Differentiable.fun_finset_prod (u := Finset.univ) fun j _ => T.c_prime_is_valid.zero_adjoined_range (epsilon_closure q j) (epsilon_closure w j) using 2 with t
    rw [theta_product_decomposition_bilinear_form_shift_operator, quadratic_form_decomposition_bilinear_form_shift_operator, Finset.prod_mul_distrib, Finset.mul_sum, Finset.sum_div, ofReal_sum, exp_sum]
    simp only [cons_bit, ← matrix_mul_column_commutes]
    rfl
  · have : ∀ j, ∃ s : ℂ, s ^ 2 = 1 ∧ periodicity_data_structure E (epsilon_closure (evaluate_over_D a) j) θ = s • θ := fun j =>
      (T.affine_transform (epsilon_closure a j)).elim (fun h => ⟨1, by simp, h.trans (by simp)⟩) fun h => ⟨-1, by simp, h.trans (by simp)⟩
    choose s s1 hs using this
    have e : periodicity_data_structure (mollified_bound E) (evaluate_over_D a) (power_sum_product_bound θ) = (∏ j, s j) • power_sum_product_bound θ := funext fun p => by
      simp only [theta_product_decomposition_bilinear_form_shift_operator, hs, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
      rfl
    rw [e]
    exact (sq_eq_one_iff.1 (by simp [← Finset.prod_pow, s1] : (∏ j, s j) ^ 2 = 1)).imp
      (by rw [·, one_smul]) (by rw [·, neg_one_smul])
  · obtain ⟨j, -, h⟩ := Finset.prod_eq_zero_iff.1 (congrFun h fun p => x p.1)
    exact h

theorem complex_sum_le : symmetric_maps_and_von_mangoldt_structure := by
  refine fun ι _ _ E J θ => ⟨fun x y => ⟨?_, rationalization_mul_compat x y⟩, block_matrix_preserves_condition, fun h => ⟨block_matrix_square_neg_one h.1, fun p q => ?_⟩, block_matrix_theta_preservation,
    fun k η D => ⟨mul_nonneg (Nat.cast_nonneg _) D.nonneg, fun N a theta_nonvanishing_bound => .prod _ fun j _ => D.int N (epsilon_closure a j) theta_nonvanishing_bound,
      fun σ N a theta_nonvanishing_bound => ?_, fun x => norm_product_bound_bilinear_form_shift_operator fun j => D.sup _, fun a => prod_mem fun j _ => D.mem (epsilon_closure a j),
      D.ne.elim fun a h => ⟨fun p => a p.1, Finset.prod_ne_zero_iff.2 fun _ _ => h⟩⟩,
    fun N σ u ⟨⟨κ, e, h⟩, h'⟩ => ⟨⟨∏ _j : ι, κ, fun p => e p.1, fun a => ?_⟩, fun a b => ?_⟩⟩
  · rw [bilinear_form_decomposition_bilinear_form_shift_operator, Matrix.mul_assoc]
    simp [sigma_ratio, Matrix.trace, mul_apply, dotProduct, mulVec, element_family_pullback_morphism, rational_to_real_matrix, int_matrix_to_rat_bilinear_form_shift_operator]
  · rw [mollified_bound, blockDiagonal_apply]
    split_ifs
    exacts [h.2 _ _, by simp]
  · rw [power_sum_product_bound, map_prod]
    exact norm_product_bound_bilinear_form_shift_operator fun j => D.conj σ N (epsilon_closure a j) theta_nonvanishing_bound
  · rw [power_sum_product_bound, map_prod, theta_product_decomposition_bilinear_form_shift_operator, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => (h (epsilon_closure a j)).trans (by rw [← matrix_mul_column_commutes]; rfl)
  · rw [product_over_columns_bilinear_form_shift_operator, product_over_columns_bilinear_form_shift_operator, map_prod]
    exact Finset.prod_congr rfl fun j _ => (h' (epsilon_closure a j) (epsilon_closure b j)).trans (by rw [← matrix_mul_column_commutes, ← matrix_mul_column_commutes]; rfl)

end bilinear_form_shift_operator
