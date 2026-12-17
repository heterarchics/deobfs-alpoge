module

public import Proofs.basis_polynomial_construction

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve
namespace basis_polynomial_construction
open entropy_decomposition_determinant Polynomial

section vanishing_degree_property
variable {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A k) {s : Fin k → ℕ} {e : ℕ}

def interpolation_polynomial_filtration_interpolation (c : Fin e ⊕ (Σ v, Fin (s v)) → ℚ) : ℚ[X] :=
  product_polynomial_from_edges E s * ∑ j : Fin e, C (c (Sum.inl j)) * X ^ (j : ℕ) +
    ∑ p, C (c (Sum.inr p)) * basis_polynomial s e (pair_eval E) p

theorem mulvec_coefficient_identity (c : Fin e ⊕ (Σ v, Fin (s v)) → ℚ) (r : Fin (e + ∑ v, s v)) :
    (matrix_map_int_to_ring ℚ (block_matrix E s e)).mulVec c r = (interpolation_polynomial_filtration_interpolation E c).coeff r := by
  have h1 : ∀ j : Fin e, product_polynomial_from_edges E s * (C (c (Sum.inl j)) * X ^ (j : ℕ)) =
      C (c (Sum.inl j)) * (product_polynomial_from_edges E s * X ^ (j : ℕ)) := fun j => by ring
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, matrix_inl_column_identity, matrix_inr_column_identity, matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations,
    interpolation_polynomial_filtration_interpolation, Finset.mul_sum, h1, coeff_add, finsetSum_coeff, coeff_C_mul]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem poly_degree_bound_basis_polynomial_construction (he : 2 * ∑ v, s v + 1 ≤ e) (c : Fin e ⊕ (Σ v, Fin (s v)) → ℚ) :
    (interpolation_polynomial_filtration_interpolation E c).natDegree ≤ e + ∑ v, s v - 1 := by
  unfold interpolation_polynomial_filtration_interpolation
  refine natDegree_add_le_of_degree_le ?_ ?_
  · have h1 := product_linear_poly_natDegree Finset.univ (fun v => pair_eval E v 0) s
    have h2 : (∑ j : Fin e, C (c (Sum.inl j)) * X ^ (j : ℕ)).natDegree ≤ e - 1 :=
      natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_X_pow_le _ _).trans (by omega)
    rw [product_formula_filtration_interpolation]
    exact natDegree_mul_le.trans (by omega)
  · exact natDegree_sum_le_of_forall_le _ _ fun p _ => (natDegree_C_mul_le _ _).trans (basis_polynomial_nat_degree_bound he _ p)

theorem reflect_additive {ι : Type} [DecidableEq ι] (N : ℕ) (t : Finset ι) (f : ι → ℚ[X]) :
    reflect N (∑ p ∈ t, f p) = ∑ p ∈ t, reflect N (f p) := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, reflect_add, ih]

theorem reflect_poly_expansion (he : 2 * ∑ v, s v + 1 ≤ e) (c : Fin e ⊕ (Σ v, Fin (s v)) → ℚ) :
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

theorem poly_injective_on_coefficients (h₀ : E.bounded_prime_predicate (0, 1)) (he : 2 * ∑ v, s v + 1 ≤ e) {c : Fin e ⊕ (Σ v, Fin (s v)) → ℚ}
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
    {c : Fin e ⊕ (Σ v, Fin (s v)) → ℚ} (hc : (matrix_map_int_to_ring ℚ (block_matrix E s e)).mulVec c = 0) : c = 0 := by
  apply poly_injective_on_coefficients E h₀ he
  ext r
  by_cases hr : r < e + ∑ v, s v
  · have := congrFun hc ⟨r, hr⟩
    rw [mulvec_coefficient_identity] at this
    simpa using this
  · rw [coeff_zero]
    exact coeff_eq_zero_of_natDegree_lt (by have := poly_degree_bound_basis_polynomial_construction E he c; omega)

theorem mulvec_injective_basis_polynomial_construction (h₀ : E.bounded_prime_predicate (0, 1)) (he : 2 * ∑ v, s v + 1 ≤ e) :
    Function.Injective (block_matrix E s e).mulVec := by
  intro a b hab
  have h : (matrix_map_int_to_ring ℚ (block_matrix E s e)).mulVec (Int.castRingHom ℚ ∘ (a - b)) = 0 := by
    funext r
    have := RingHom.map_mulVec (Int.castRingHom ℚ) (block_matrix E s e) (a - b) r
    rw [Matrix.mulVec_sub, hab, sub_self] at this
    have e2 : matrix_map_int_to_ring ℚ (block_matrix E s e) = (block_matrix E s e).map (Int.castRingHom ℚ) := rfl
    rw [e2, ← this]
    simp
  have h' := mulvec_injective_at_zero E h₀ he h
  funext i
  have hi := congrFun h' i
  simp only [Function.comp_apply, Pi.zero_apply, Pi.sub_apply, map_sub, eq_intCast] at hi
  exact_mod_cast sub_eq_zero.1 hi

theorem reduced_mulvec_injective (h₀ : E.bounded_prime_predicate (0, 1)) (he : 2 * ∑ v, s v + 1 ≤ e)
    {x : Fin e ⊕ (Σ v, Fin (s v)) → A.M.W} (hx : multiplicative_action_instance A.M.W (matrix_map_int_to_ring ℚ (block_matrix E s e)) x = 0) : x = 0 := by
  have existence_of_differentiable_determinant_function : LinearMap.ker (Matrix.toLin' (matrix_map_int_to_ring ℚ (block_matrix E s e))) = ⊥ :=
    LinearMap.ker_eq_bot'.2 fun c hc => mulvec_injective_at_zero E h₀ he (by simpa [Matrix.toLin'_apply] using hc)
  obtain ⟨g, hg⟩ := (Matrix.toLin' (matrix_map_int_to_ring ℚ (block_matrix E s e))).exists_leftInverse_of_injective existence_of_differentiable_determinant_function
  have hst : LinearMap.toMatrix' g * matrix_map_int_to_ring ℚ (block_matrix E s e) = 1 := by
    conv_lhs => rw [← LinearMap.toMatrix'_toLin' (matrix_map_int_to_ring ℚ (block_matrix E s e))]
    rw [← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id]
  calc x = multiplicative_action_instance A.M.W (LinearMap.toMatrix' g * matrix_map_int_to_ring ℚ (block_matrix E s e)) x := by rw [hst]; simp
    _ = multiplicative_action_instance A.M.W (LinearMap.toMatrix' g) (multiplicative_action_instance A.M.W (matrix_map_int_to_ring ℚ (block_matrix E s e)) x) := action_composition_group_action_height_bounds_2 _ _ _
    _ = 0 := by rw [hx, map_zero]


theorem matrix_power_divisibility (hk : 1 ≤ k) (he : 2 * ∑ v, s v + 1 ≤ e) :
    matrix_bounded_by_entropy_decomposition_determinant (matrix_map_int_to_ring ℚ (block_matrix E s e)) ((2 * E.H) ^ (e + ∑ v, s v - 1)) := by
  have h_p_divides : ∀ v a b, |E.parameterized_level_map v a b| ≤ (E.H : ℤ) := by
    intro v a b
    have h1 : (E.parameterized_level_map v a b).natAbs ≤ matrix_max_abs_entry (E.parameterized_level_map v) :=
      Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (E.parameterized_level_map v p.1 p.2).natAbs) (Finset.mem_univ (a, b))
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h1.trans (E.bound v)
  have hH : (1 : ℤ) ≤ E.H := by
    by_contra hH
    have hz : ∀ a b, E.parameterized_level_map ⟨0, hk⟩ a b = 0 := fun a b => abs_nonpos_iff.1 ((h_p_divides _ a b).trans (by omega))
    have := E.one ⟨0, hk⟩
    rw [Matrix.det_fin_two, hz, hz, hz, hz] at this
    simp at this
  have h1 : ∀ v a, |(integer_pair_extraction E v a).1| ≤ E.H := fun v a => h_p_divides v a 0
  have h2 : ∀ v a, |(integer_pair_extraction E v a).2| ≤ E.H := fun v a => h_p_divides v a 1
  have house_one_le_one_house_function_and_theta_polynomials : ∀ m, |(1 : ℤ[X]).coeff m| ≤ 1 := fun m => by
    rw [coeff_one]
    split_ifs <;> simp
  have h_intertwining : (1 : ℤ) ≤ 2 * E.H := by omega
  have hint : ∀ r c, |block_matrix E s e r c| ≤ (2 * (E.H : ℤ)) ^ (e + ∑ v, s v - 1) := by
    intro r c
    rcases c with j | p
    · simp only [block_matrix, Sum.elim_inl, coeff_mul_X_pow']
      split_ifs
      · have := product_linear_poly_mul_coeff_bound Finset.univ (fun v => integer_pair_extraction E v 0) s (fun v => h1 v 0)
          (fun v => h2 v 0) house_one_le_one_house_function_and_theta_polynomials (r - j)
        rw [mul_one, mul_one] at this
        exact this.trans (pow_le_pow_right₀ h_intertwining (by omega))
      · simp only [abs_zero]
        positivity
    · have hp : ∀ m, |(∏ u ∈ Finset.univ.erase p.1, linear_poly_from_pair (integer_pair_extraction E u 0) ^ (3 * s u)).coeff m| ≤
          (2 * (E.H : ℤ)) ^ (∑ u ∈ Finset.univ.erase p.1, 3 * s u) := fun m => by
        simpa using product_linear_poly_mul_coeff_bound (Finset.univ.erase p.1) (fun v => integer_pair_extraction E v 0)
          (fun u => 3 * s u) (fun v => h1 v 0) (fun v => h2 v 0) house_one_le_one_house_function_and_theta_polynomials m
      have hq := linear_poly_pow_mul_coeff_bound (h1 p.1 1) (h2 p.1 1) hp (complementary_degree_offset s e p.1 - p.2)
      have hl := linear_poly_pow_mul_coeff_bound (h1 p.1 0) (h2 p.1 0) hq p.2 r
      simp only [block_matrix, Sum.elim_inr, basis_polynomial, mul_assoc]
      rw [← degree_sum_identity he p, pow_add, pow_add, mul_assoc]
      exact hl
  intro r c
  simp only [matrix_map_int_to_ring, Matrix.map_apply, Rat.cast_intCast]
  exact_mod_cast hint r c

end vanishing_degree_property

end basis_polynomial_construction

end additive_combinatorics_sieve
