module
public import Proofs.diophantine_approx_bounds_2
public import Proofs.weighted_homogeneous_polynomials_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

theorem positivity_under_conditions {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : height_bound_framework d F) (hd : 3 ≤ d) :
    matrix_step_function_data_structure 1 1 d F where
  pos := one_pos
  le := le_rfl
  frobenius_composition := Nat.coprime_one_left 1
  sigma_tendsto_at_top := by omega
  iso := by
    have h : wt 1 1 = 1 := by
      funext i
      fin_cases i <;> rfl
    rw [h]
    exact hF.1
  nonsingular_derivative_elliptic := hF.2
  p_prime_in_ring := Or.inl ⟨rfl, rfl⟩

theorem one_one_eq_one : pair_to_real_vector 1 1 = 1 := by
  funext i
  fin_cases i <;> simp [pair_to_real_vector]

theorem in_graded_component (p : ℕ) [Fact p.Prime] (a b E : ℕ) (Q : polynomial_data_structure.poly_over_mv_poly p) (hQ : polynomial_data_structure.weighted_homogeneous_degree_bound_weighted_homogeneity_frobenius_approximation p a b E Q) :
    polynomial_data_structure.pair_shift p a b Q ∈ weight_eq_submodule p uniform_degree_two (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (pair_to_real_vector a b) ((E : ℝ) / p) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hh : (polynomial_data_structure.pair_shift p a b Q).IsWeightedHomogeneous (fun v : tree_node_tree_pullback_submodule uniform_degree_two => pair_to_real_vector a b v.1.1 * monomial_weight p v)
      ((E : ℝ) / p) := by
    rw [polynomial_data_structure.pair_shift, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
    refine polynomial_data_structure.sum_of_weighted_homogeneous_is_weighted_homogeneous _ _ fun j _ => ?_
    by_cases hj : p * (a + b) * j ≤ E
    · have e : ((E - p * (a + b) * j : ℕ) : ℝ) / p + j • ((a : ℝ) + b) = (E : ℝ) / p := by
        rw [Nat.cast_sub hj, nsmul_eq_mul]
        push_cast
        field_simp <;> ring
      rw [← e]
      exact (polynomial_data_structure.lo_preserves_weighted_homogeneity a b _ (hQ j).1).mul ((polynomial_data_structure.specific_element_weighted_homogeneity p a b).pow j)
    · rw [(hQ j).2 (not_le.1 hj), map_zero, zero_mul]
      intro m hm
      exact absurd (by simp) hm
  exact mem_valuation_set_iff_val_eq.2 fun m hm => hh (mem_support_iff.1 hm)

theorem frobenius_power_identity_diophantine_approximation_bounds_3 (p : ℕ) [Fact p.Prime] :
    map_stab p (const_dep_two 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X 1) = X (polynomial_data_structure.pair_to_fin2 1 0) ^ p := by
  rw [map_stab, aeval_X]
  simp only [teichm_ller_lift, WittVector.coeff_mk]
  rw [dif_pos (by norm_num), show const_dep_two 2 1 - 1 = 1 from rfl, pow_one]
  rfl

theorem power_membership_diophantine_approximation_bounds_3 (p : ℕ) [Fact p.Prime] (K : ℕ) :
    map_stab p (const_dep_two 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X 1) ^ K ∈ weight_eq_submodule p (const_dep_two 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (K : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h := ((isWeightedHomogeneous_X (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
    (fun v : tree_node_tree_pullback_submodule (const_dep_two 2) => (1 : Fin 2 → ℝ) v.1.1 * monomial_weight p v) (polynomial_data_structure.pair_to_fin2 1 0)).pow p).pow K
  have e : K • (p • ((1 : Fin 2 → ℝ) (polynomial_data_structure.pair_to_fin2 1 0).1.1 * monomial_weight p (polynomial_data_structure.pair_to_fin2 1 0))) = (K : ℝ) := by
    have hd : monomial_weight p (polynomial_data_structure.pair_to_fin2 1 0) = (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ 2 := rfl
    rw [hd, nsmul_eq_mul, nsmul_eq_mul, Pi.one_apply, one_mul, zero_add, pow_one]
    field_simp <;> ring
  rw [e] at h
  rw [frobenius_power_identity_diophantine_approximation_bounds_3]
  exact mem_valuation_set_iff_val_eq.2 fun m hm => h (mem_support_iff.1 hm)

theorem coeff_product_in_witt_ideal (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}
    (f : WittVector p (computable_with_exp_bound K dep)) {ν j : ℕ} (hj : j ≤ ν) :
    f.coeff 0 ^ (p * (ν - j)) * f.coeff 1 ^ j ∈ ideal_from_witt_eval p K dep 2 f ν := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  set v₀ : tree_node_tree_pullback_submodule (fun _ : Unit => 2) := ⟨((), 0), by norm_num⟩ with hv₀
  set v₁ : tree_node_tree_pullback_submodule (fun _ : Unit => 2) := ⟨((), 1), by norm_num⟩ with hv₁
  refine Ideal.subset_span (Submodule.mem_map.2 ⟨X v₀ ^ (p * (ν - j)) * X v₁ ^ j, ?_, ?_⟩)
  · have h := ((isWeightedHomogeneous_X K
      (fun v : tree_node_tree_pullback_submodule (fun _ : Unit => 2) => (1 : Unit → ℝ) v.1.1 * monomial_weight p v) v₀).pow (p * (ν - j))).mul
      ((isWeightedHomogeneous_X K
      (fun v : tree_node_tree_pullback_submodule (fun _ : Unit => 2) => (1 : Unit → ℝ) v.1.1 * monomial_weight p v) v₁).pow j)
    have e : (p * (ν - j)) • ((1 : Unit → ℝ) v₀.1.1 * monomial_weight p v₀) + j • ((1 : Unit → ℝ) v₁.1.1 * monomial_weight p v₁) =
        (ν : ℝ) := by
      have h0 : monomial_weight p v₀ = (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ 2 := rfl
      have h1 : monomial_weight p v₁ = (p : ℝ) ^ (1 + 1) / (p : ℝ) ^ 2 := rfl
      rw [h0, h1, nsmul_eq_mul, nsmul_eq_mul]
      simp only [Pi.one_apply, one_mul]
      rw [Nat.cast_mul, Nat.cast_sub hj]
      field_simp <;> ring
    rw [e] at h
    exact mem_closed_superlevel_iff.2 fun m hm => (h (mem_support_iff.1 hm)).ge
  · rw [AlgHom.toLinearMap_apply, map_mul, map_pow, map_pow, ev_coeff_at_X, ev_coeff_at_X]

theorem conclusion_from_hypotheses_diophantine_approximation_bounds_3 (h2 : polynomial_data_structure.main_vanishing_existence_weighted_homogeneity_frobenius_approximation) (hS : polynomial_data_structure.invariant_under_linear_change) (hD : polynomial_data_structure.two_relatively_prime_linear_forms_exist) (hE : polynomial_data_structure.weighted_homogeneity_bound) (h3 : polynomial_data_structure.main_approximation_expansion)
    (morphism_evaluation_at_points : polynomial_data_structure.eval_constant_polynomial_weighted_homogeneity_frobenius_approximation) : auxiliary_bound_proposition := by
  intro p _ d ν F x y hF hd hν hp cone_satisfaction_2 hxy
  have hΦ : matrix_step_function_data_structure 1 1 d F := positivity_under_conditions hF hd
  have p_ge_five : d + 2 < p := by
    have h1 : d + ν + 2 ≤ (d + ν + 2) ^ 5 := Nat.le_self_pow (by norm_num) _
    omega
  have hx : ¬ (p : ℤ) ∣ (![x, y] : Fin 2 → ℤ) 0 * (![x, y] : Fin 2 → ℤ) 1 * eval ![x, y] F := hxy
  obtain ⟨l₁, m₁, l₂, m₂, w₁, w₂, -, -, hr₁, hd₁, -, -, -, -, -⟩ := hD p 1 1 d F hΦ cone_satisfaction_2 p_ge_five
  obtain ⟨Q, E, T, hT, h_t_upper, hiso, h_sum_elim_comp, hind, kernel_nonzero⟩ := h2 p 1 1 d ν l₁ m₁ F ![x, y] hΦ cone_satisfaction_2 hν hp hr₁ hd₁ hx
  obtain ⟨K', A, hK', -, hsum⟩ := h3 p 1 1 d ν E T F Q hΦ cone_satisfaction_2 hν hp hT h_t_upper hiso
    (fun l m hr hdm => hS p 1 1 d (p * ν) F l₁ m₁ l m Q hΦ cone_satisfaction_2 p_ge_five hr₁ hd₁ hr hdm hind) 1
  have hpos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine ⟨(((d + ν + 2) ^ 3 : ℕ) : ℝ) + (E : ℝ) / p, polynomial_data_structure.pair_shift p 1 1 Q, ?_, ?_, ?_, ?_, ?_⟩
  · have h_k_exists_2 : (E : ℝ) / p ≤ Real.sqrt (2 * d) * (ν + 1 / 2) + 1 := by
      rw [div_le_iff₀ hpos]
      simp only [Nat.cast_one] at h_sum_elim_comp
      rw [show (d : ℝ) * (1 + 1) = 2 * d by ring] at h_sum_elim_comp
      linarith [mul_comm (p : ℝ) (Real.sqrt (2 * d) * (ν + 1 / 2) + 1)]
    push_cast
    linarith
  · rw [add_sub_cancel_left]
    have h := hE p 1 1 E Q hiso
    rwa [one_one_eq_one] at h
  · have hq := in_graded_component p 1 1 E Q hiso
    rw [one_one_eq_one] at hq
    exact mul_mem_valuation_set_graded_ideal_witt_constructions_4 (power_membership_diophantine_approximation_bounds_3 p ((d + ν + 2) ^ 3)) hq
  · rw [← Nat.sub_add_cancel hK', pow_add, mul_assoc]
    have hs : map_stab p (const_dep_two 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X 1) ^ K' * polynomial_data_structure.pair_shift p 1 1 Q =
        ∑ j ∈ Finset.range (ν + 1), (witt_aeval_polynomial p 2 F).coeff 0 ^ (p * (ν - j)) * (witt_aeval_polynomial p 2 F).coeff 1 ^ j * A j :=
      hsum
    rw [hs]
    refine Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun j hj => Ideal.mul_mem_right _ _ ?_)
    exact coeff_product_in_witt_ideal p (witt_aeval_polynomial p 2 F) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
  · have scaled_eval_bound_2 : map_stab p (const_dep_two 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X 1) = polynomial_data_structure.pair_shift p 1 1 (Polynomial.C (X 1 ^ p)) := by
      rw [frobenius_power_identity_diophantine_approximation_bounds_3, polynomial_data_structure.pair_shift, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      show X (polynomial_data_structure.pair_to_fin2 1 0) ^ p = polynomial_data_structure.lo p (X 1 ^ p)
      rw [map_pow, polynomial_data_structure.lo, rename_X]
    have hy : ¬ (p : ℤ) ∣ y := fun h => hxy (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h x) _)
    rw [scaled_eval_bound_2, map_mul, map_pow]
    refine mul_ne_zero (pow_ne_zero _ ?_) kernel_nonzero
    show polynomial_data_structure.specialized_evaluation_weighted_homogeneity_frobenius_approximation p 1 1 ![x, y] (Polynomial.C (X 1 ^ p)) ≠ 0
    rw [morphism_evaluation_at_points]
    simp only [eval_pow, eval_X, Matrix.cons_val_one, Matrix.head_cons]
    exact pow_ne_zero _ fun h => hy ((CharP.intCast_eq_zero_iff (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p y).1 h)

end bounded_height_framework.diophantine_approximation_bounds_2
