module
public import Proofs.block_matrix_filtration

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.Field.submodule_step_entropy_bounds.filtration_interpolation
open entropy_decomposition_determinant Polynomial
open additive_combinatorics_sieve.basis_polynomial_construction (basis_polynomial complementary_degree_offset degree_sum_identity basis_polynomial_nat_degree_bound basis_polynomial_reflect linear_poly_coeff_zero linear_poly_coeff_succ linear_poly_pow_natDegree product_linear_poly_natDegree reflect_linear_poly_swap reflect_linear_poly_pow reflect_product_linear_poly_powers coprime_linear_forms_nonvanishing_cross_product linear_form_not_divides_constant multivariate_polynomial_identity_vanishing)

section vanishing_degree_property
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : masking_structure L} {k : ℕ} (E : h.matrix_family_structure k) {s : Fin k → ℕ} {e : ℕ}

def interpolation_polynomial_filtration_interpolation (c : Fin e ⊕ (Σ v, Fin (s v)) → L) : L[X] :=
  product_polynomial_from_edges E s * ∑ j : Fin e, C (c (Sum.inl j)) * X ^ (j : ℕ) +
    ∑ p, C (c (Sum.inr p)) * basis_polynomial s e (pair_eval E) p

theorem mulvec_coefficient_identity (c : Fin e ⊕ (Σ v, Fin (s v)) → L) (r : Fin (e + ∑ v, s v)) :
    (block_matrix E s e).mulVec c r = (interpolation_polynomial_filtration_interpolation E c).coeff r := by
  have h1 : ∀ j : Fin e, product_polynomial_from_edges E s * (C (c (Sum.inl j)) * X ^ (j : ℕ)) =
      C (c (Sum.inl j)) * (product_polynomial_from_edges E s * X ^ (j : ℕ)) := fun j => by ring
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, block_matrix_inl_coeff, block_matrix_inr_coeff, matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations,
    interpolation_polynomial_filtration_interpolation, Finset.mul_sum, h1, coeff_add, finsetSum_coeff, coeff_C_mul]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem poly_degree_bound_basis_polynomial_construction (he : 2 * ∑ v, s v + 1 ≤ e) (c : Fin e ⊕ (Σ v, Fin (s v)) → L) :
    (interpolation_polynomial_filtration_interpolation E c).natDegree ≤ e + ∑ v, s v - 1 := by
  unfold interpolation_polynomial_filtration_interpolation
  refine natDegree_add_le_of_degree_le ?_ ?_
  · have h1 := product_linear_poly_natDegree Finset.univ (fun v => pair_eval E v 0) s
    have h2 : (∑ j : Fin e, C (c (Sum.inl j)) * X ^ (j : ℕ)).natDegree ≤ e - 1 :=
      natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_X_pow_le _ _).trans (by omega)
    rw [product_formula_filtration_interpolation]
    exact natDegree_mul_le.trans (by omega)
  · exact natDegree_sum_le_of_forall_le _ _ fun p _ => (natDegree_C_mul_le _ _).trans (basis_polynomial_nat_degree_bound he _ p)

theorem reflect_additive {ι : Type} [DecidableEq ι] (N : ℕ) (t : Finset ι) (f : ι → L[X]) :
    reflect N (∑ p ∈ t, f p) = ∑ p ∈ t, reflect N (f p) := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, reflect_add, ih]

theorem reflect_poly_expansion (he : 2 * ∑ v, s v + 1 ≤ e) (c : Fin e ⊕ (Σ v, Fin (s v)) → L) :
    reflect (e + ∑ v, s v - 1) (interpolation_polynomial_filtration_interpolation E c) =
      (∏ v, linear_poly_from_pair ((pair_eval E v 0).2, (pair_eval E v 0).1) ^ s v) *
          reflect (e - 1) (∑ j : Fin e, C (c (Sum.inl j)) * X ^ (j : ℕ)) +
        ∑ p, C (c (Sum.inr p)) * basis_polynomial s e (fun v a => ((pair_eval E v a).2, (pair_eval E v a).1)) p := by
  unfold interpolation_polynomial_filtration_interpolation
  rw [reflect_add]
  congr 1
  · have h2 : (∑ j : Fin e, C (c (Sum.inl j)) * X ^ (j : ℕ)).natDegree ≤ e - 1 :=
      natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_X_pow_le _ _).trans (by omega)
    rw [show e + ∑ v, s v - 1 = ∑ v, s v + (e - 1) by omega, product_formula_filtration_interpolation,
      reflect_mul _ _ (product_linear_poly_natDegree _ _ _) h2, reflect_product_linear_poly_powers]
  · rw [reflect_additive]
    exact Finset.sum_congr rfl fun p _ => by rw [reflect_C_mul, basis_polynomial_reflect he]

theorem nonvanishing_entry (h₀ : E.bounded_prime_predicate (0, 1)) (v : Fin k) : E.g v 0 1 ≠ 0 := by
  have := h₀.2 v
  simpa [matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_combination_of_evaluations] using this

theorem poly_injective_on_coefficients (h₀ : E.bounded_prime_predicate (0, 1)) (he : 2 * ∑ v, s v + 1 ≤ e) {c : Fin e ⊕ (Σ v, Fin (s v)) → L}
    (hc : interpolation_polynomial_filtration_interpolation E c = 0) : c = 0 := by
  have hrel := reflect_poly_expansion E he c
  rw [hc, reflect_zero] at hrel
  have hd := multivariate_polynomial_identity_vanishing (fun v => ((pair_eval E v 0).2, (pair_eval E v 0).1))
    (fun v => ((pair_eval E v 1).2, (pair_eval E v 1).1)) s (complementary_degree_offset s e) (fun v => nonvanishing_entry E h₀ v)
    (fun v => coprime_linear_forms_nonvanishing_cross_product fun h => E.det v (by
      simp only [pair_eval] at h
      rw [Matrix.det_fin_two]
      linear_combination -h))
    (fun v u hvu => coprime_linear_forms_nonvanishing_cross_product fun h => E.reduced_matrix_construction hvu (by
      simp only [pair_eval] at h
      linear_combination -h))
    _ (fun p => c (Sum.inr p)) hrel.symm
  have hr : ∀ p, c (Sum.inr p) = 0 := fun p => congrFun hd p
  have hx : product_polynomial_from_edges E s * ∑ j : Fin e, C (c (Sum.inl j)) * X ^ (j : ℕ) = 0 := by
    simpa [interpolation_polynomial_filtration_interpolation, hr] using hc
  have hπ : product_polynomial_from_edges E s ≠ 0 := by
    rw [product_formula_filtration_interpolation]
    refine Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ fun h0 => nonvanishing_entry E h₀ v ?_
    have := congrArg (coeff · 0) h0
    simpa [linear_poly_from_pair, pair_eval] using this
  have hx0 := (mul_eq_zero.1 hx).resolve_left hπ
  funext i
  rcases i with j | p
  · have := congrArg (coeff · (j : ℕ)) hx0
    simpa [finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj] using this
  · exact hr p

theorem mulvec_injective_at_zero (h₀ : E.bounded_prime_predicate (0, 1)) (he : 2 * ∑ v, s v + 1 ≤ e)
    {c : Fin e ⊕ (Σ v, Fin (s v)) → L} (hc : (block_matrix E s e).mulVec c = 0) : c = 0 := by
  apply poly_injective_on_coefficients E h₀ he
  ext r
  by_cases hr : r < e + ∑ v, s v
  · have := congrFun hc ⟨r, hr⟩
    rw [mulvec_coefficient_identity] at this
    simpa using this
  · rw [coeff_zero]
    exact coeff_eq_zero_of_natDegree_lt (by have := poly_degree_bound_basis_polynomial_construction E he c; omega)

theorem reduced_mulvec_injective (h₀ : E.bounded_prime_predicate (0, 1)) (he : 2 * ∑ v, s v + 1 ≤ e)
    {x : Fin e ⊕ (Σ v, Fin (s v)) → h.W.M.W} (hx : multiplicative_action_instance h.W.M.W (block_matrix E s e) x = 0) : x = 0 := by
  have existence_of_differentiable_determinant_function : LinearMap.ker (Matrix.toLin' (block_matrix E s e)) = ⊥ :=
    LinearMap.ker_eq_bot'.2 fun c hc => mulvec_injective_at_zero E h₀ he (by simpa [Matrix.toLin'_apply] using hc)
  obtain ⟨g, hg⟩ := (Matrix.toLin' (block_matrix E s e)).exists_leftInverse_of_injective existence_of_differentiable_determinant_function
  have hst : LinearMap.toMatrix' g * block_matrix E s e = 1 := by
    conv_lhs => rw [← LinearMap.toMatrix'_toLin' (block_matrix E s e)]
    rw [← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id]
  calc x = multiplicative_action_instance h.W.M.W (LinearMap.toMatrix' g * block_matrix E s e) x := by rw [hst]; simp
    _ = multiplicative_action_instance h.W.M.W (LinearMap.toMatrix' g) (multiplicative_action_instance h.W.M.W (block_matrix E s e) x) := action_composition_group_action_height_bounds_2 _ _ _
    _ = 0 := by rw [hx, map_zero]



end vanishing_degree_property

end additive_combinatorics_sieve.Field.submodule_step_entropy_bounds.filtration_interpolation
