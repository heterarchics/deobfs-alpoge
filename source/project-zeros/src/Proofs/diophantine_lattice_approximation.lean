module
public import Proofs.binomial_substitution_map
public import Proofs.gl2_polynomial_action
public import Proofs.linear_factor_splits

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace spectral_character_approximation.lattice_gl2_resultant
open entropy_decomposition_determinant entropy_decomposition_determinant.matrix_step_filtration_foundations entropy_decomposition_determinant.probabilistic_independence_bounds spectral_character_approximation.coprime_polynomial_existence

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem lattice_map_inequality (g : GL (Fin 2) K) (a : approximation_data_field_sieve_construction M) (e : ℕ) :
    (a.polynomial_closure_of_family e).map (matrix_from_poly_coeffs (g : Matrix (Fin 2) (Fin 2) K) e) ≤
      approximation_data_field_sieve_construction.polynomial_closure_of_family (fun e => (a e).map (matrix_from_poly_coeffs (g : Matrix (Fin 2) (Fin 2) K) e)) e := by
  rw [linear_product_factorization_valuations.ideal_col_rank_sup_formula, finite_strict_complete_distance.map_sup_commutes]
  refine iSup_le fun x => ?_
  obtain ⟨⟨q, m⟩, hq⟩ := x
  simp only [linear_product_factorization_valuations.good_pair_to_element]
  have h_matrix_def_2 : poly_coeff_matrix_matrix_step_filtration_foundations q e (e + m) * matrix_from_poly_coeffs ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) e =
      matrix_from_poly_coeffs ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) (e + m) *
        poly_coeff_matrix_matrix_step_filtration_foundations (binomial_substitution_map m (matrix_row_to_poly (g : Matrix (Fin 2) (Fin 2) K) 0) (matrix_row_to_poly (g : Matrix (Fin 2) (Fin 2) K) 1) q) e
          (e + m) := by
    have total_coeff_degree := natDegree_bound_of_resultant_eval (D := m) (matrix_row_poly_degree_bound (g : Matrix (Fin 2) (Fin 2) K) 0)
      (matrix_row_poly_degree_bound (g : Matrix (Fin 2) (Fin 2) K) 1) q
    rw [matrix_poly_factorization _ (by omega), show e + m - e = m by omega]
    have := resultant_eval_gl_inverse_cancels g⁻¹ (D := m) (u := q) hq.splits_as_degree_bound
    rw [inv_inv] at this
    rw [this]
  rw [linear_product_factorization_valuations.gl_map_submodule_inverse, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose, h_matrix_def_2, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose,
    ← linear_product_factorization_valuations.gl_map_submodule_inverse]
  exact linear_product_factorization_valuations.valuation_of_polynomial_apply_le (a := fun e => (a e).map (matrix_from_poly_coeffs (g : Matrix (Fin 2) (Fin 2) K) e))
    (resultant_eval_preserves_property g hq) rfl

theorem lattice_map_equality (g : GL (Fin 2) K) (a : approximation_data_field_sieve_construction M) (e : ℕ) :
    (a.polynomial_closure_of_family e).map (matrix_from_poly_coeffs (g : Matrix (Fin 2) (Fin 2) K) e) =
      approximation_data_field_sieve_construction.polynomial_closure_of_family (fun e => (a e).map (matrix_from_poly_coeffs (g : Matrix (Fin 2) (Fin 2) K) e)) e := by
  refine le_antisymm (lattice_map_inequality g a e) ?_
  have h1 := lattice_map_inequality g⁻¹ (fun e => (a e).map (matrix_from_poly_coeffs (g : Matrix (Fin 2) (Fin 2) K) e)) e
  have h2 : (fun e => ((a e).map (matrix_from_poly_coeffs (g : Matrix (Fin 2) (Fin 2) K) e)).map
      (matrix_from_poly_coeffs ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) e)) = a := by
    funext e
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, ← mul_anti, ← Units.val_mul, mul_inv_cancel, Units.val_one, matrix_fn_identity,
      matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self]
  simp only [h2] at h1
  calc approximation_data_field_sieve_construction.polynomial_closure_of_family (fun e => (a e).map (matrix_from_poly_coeffs (g : Matrix (Fin 2) (Fin 2) K) e)) e
      = ((approximation_data_field_sieve_construction.polynomial_closure_of_family (fun e => (a e).map (matrix_from_poly_coeffs (g : Matrix (Fin 2) (Fin 2) K) e)) e).map
          (matrix_from_poly_coeffs ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) e)).map
          (matrix_from_poly_coeffs (g : Matrix (Fin 2) (Fin 2) K) e) := by
        rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, ← mul_anti, ← Units.val_mul, inv_mul_cancel, Units.val_one, matrix_fn_identity,
          matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self]
    _ ≤ (a.polynomial_closure_of_family e).map (matrix_from_poly_coeffs (g : Matrix (Fin 2) (Fin 2) K) e) := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ h1

theorem lattice_transform_polynomial_action (α β : GL (Fin 2) K) {F G F' G' : K[X]} {δ : ℕ} (hF : F.natDegree ≤ δ)
    (hG : G.natDegree ≤ δ)
    (hF' : F' = C ((α⁻¹ : GL (Fin 2) K) 1 0) * binomial_substitution_map δ (matrix_row_to_poly (β : Matrix (Fin 2) (Fin 2) K) 0)
        (matrix_row_to_poly (β : Matrix (Fin 2) (Fin 2) K) 1) G +
      C ((α⁻¹ : GL (Fin 2) K) 1 1) * binomial_substitution_map δ (matrix_row_to_poly (β : Matrix (Fin 2) (Fin 2) K) 0)
        (matrix_row_to_poly (β : Matrix (Fin 2) (Fin 2) K) 1) F)
    (hG' : G' = C ((α⁻¹ : GL (Fin 2) K) 0 0) * binomial_substitution_map δ (matrix_row_to_poly (β : Matrix (Fin 2) (Fin 2) K) 0)
        (matrix_row_to_poly (β : Matrix (Fin 2) (Fin 2) K) 1) G +
      C ((α⁻¹ : GL (Fin 2) K) 0 1) * binomial_substitution_map δ (matrix_row_to_poly (β : Matrix (Fin 2) (Fin 2) K) 0)
        (matrix_row_to_poly (β : Matrix (Fin 2) (Fin 2) K) 1) F)
    (a : approximation_data_field_sieve_construction M) (e : ℕ) :
    (sup_module_map_def F G δ a e).map (matrix_from_poly_coeffs (β : Matrix (Fin 2) (Fin 2) K) e) =
      sup_module_map_def F' G' δ (fun n => (a n).map (matrix_from_poly_coeffs (α : Matrix (Fin 2) (Fin 2) K) n)) e := by
  subst hF' hG'
  simp only [sup_module_map_def, finite_strict_complete_distance.map_sup_commutes, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp]
  apply le_antisymm
  · refine iSup_le fun n => iSup_le fun u => iSup_le fun hu => ?_
    have hd := natDegree_bound_of_resultant_eval (D := e - (δ * (n - 1) + 1))
      (matrix_row_poly_degree_bound (β : Matrix (Fin 2) (Fin 2) K) 0) (matrix_row_poly_degree_bound (β : Matrix (Fin 2) (Fin 2) K) 1) u
    refine le_iSup_of_le n (le_iSup_of_le (binomial_substitution_map (e - (δ * (n - 1) + 1)) (matrix_row_to_poly (β : Matrix (Fin 2) (Fin 2) K) 0)
      (matrix_row_to_poly (β : Matrix (Fin 2) (Fin 2) K) 1) u) (le_iSup_of_le (by omega) (le_of_eq ?_)))
    rw [resultant_gl2_compatibility α β hF hG hu]
  · refine iSup_le fun n => iSup_le fun u => iSup_le fun hu => ?_
    have hd := natDegree_bound_of_resultant_eval (D := e - (δ * (n - 1) + 1))
      (matrix_row_poly_degree_bound ((β⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 0)
      (matrix_row_poly_degree_bound ((β⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 1) u
    have hu2 : (binomial_substitution_map (e - (δ * (n - 1) + 1)) (matrix_row_to_poly ((β⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 0)
        (matrix_row_to_poly ((β⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 1) u).natDegree + (δ * (n - 1) + 1) ≤ e := by
      omega
    refine le_iSup_of_le n (le_iSup_of_le _ (le_iSup_of_le hu2 (le_of_eq ?_)))
    rw [resultant_gl2_compatibility α β hF hG hu2, resultant_eval_gl_inverse_cancels β (by omega)]


theorem gl2_transitive_on_one_point [DecidableEq K] (t : OnePoint K) :
    ∃ g : GL (Fin 2) K, g • ((0 : K) : OnePoint K) = t := by
  cases t with
  | infty =>
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp [Matrix.det_fin_two]), ?_⟩
    rw [OnePoint.smul_some_eq_ite]
    simp [Matrix.GeneralLinearGroup.mkOfDetNeZero]
  | coe v =>
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, v; 0, 1] (by simp [Matrix.det_fin_two]), ?_⟩
    rw [OnePoint.smul_some_eq_ite]
    simp [Matrix.GeneralLinearGroup.mkOfDetNeZero]

theorem empty_index_eq_neg_two_times {ι : Type} (a : ι → ℕ) (b l : ι → OnePoint K) (f g : K[X]) :
    approx_error a ∅ b l f g = -(2 * (max_nat_degree f g : ℤ)) := by
  simp [approx_error]

theorem unit_index_decomposition (a : Unit → ℕ) (b l : Unit → OnePoint K) (f g : K[X]) :
    approx_error a Finset.univ b l f g = local_contribution (a ()) (b ()) (l ()) f g - 2 * (max_nat_degree f g : ℤ) := by
  simp [approx_error]

theorem nonzero_for_coprime {f g : K[X]} (h : IsCoprime f g) (hδ : 1 ≤ max_nat_degree f g) (l : OnePoint K) :
    linear_combination_at_point l f g ≠ 0 := by
  have key : ¬ (f.natDegree = 0 ∧ g.natDegree = 0) := by
    rintro ⟨h1, h2⟩
    simp [max_nat_degree, h1, h2] at hδ
  intro h0
  cases l with
  | infty =>
    have hf : f = 0 := h0
    subst hf
    exact key ⟨natDegree_zero, natDegree_eq_zero_of_isUnit (isCoprime_zero_left.1 h)⟩
  | coe v =>
    have hg : g = C v * f := sub_eq_zero.1 h0
    subst hg
    have h1 := natDegree_eq_zero_of_isUnit (isCoprime_self.1 h.of_mul_right_right)
    exact key ⟨h1, Nat.le_zero.1 ((natDegree_C_mul_le v f).trans h1.le)⟩

theorem cancellation_implies_equality {f g f' g' : K[X]} {b l b' l' : OnePoint K} (h : linear_combination_at_point l f g ≠ 0)
    (h' : linear_combination_at_point l' f' g' ≠ 0)
    (hc : local_contribution (boundary_weight_probabilistic_independence_bounds b (max_nat_degree f g) (linear_combination_at_point l f g) + boundary_weight_probabilistic_independence_bounds b' (max_nat_degree f' g') (linear_combination_at_point l' f' g')) b l f g =
      local_contribution (boundary_weight_probabilistic_independence_bounds b (max_nat_degree f g) (linear_combination_at_point l f g) + boundary_weight_probabilistic_independence_bounds b' (max_nat_degree f' g') (linear_combination_at_point l' f' g')) b' l' f' g') :
    boundary_weight_probabilistic_independence_bounds b (max_nat_degree f g) (linear_combination_at_point l f g) = boundary_weight_probabilistic_independence_bounds b' (max_nat_degree f' g') (linear_combination_at_point l' f' g') := by
  simp only [local_contribution, h, h', ite_false] at hc
  rw [min_eq_right (by push_cast; omega), min_eq_right (by push_cast; omega)] at hc
  omega

end spectral_character_approximation.lattice_gl2_resultant
