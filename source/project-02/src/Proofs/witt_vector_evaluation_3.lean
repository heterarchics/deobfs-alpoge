import Proofs.witt_vector_eval_divisibility
import Proofs.weight_grading_norm_formula

noncomputable section
namespace bounded_height_framework.Flat.One
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski
open bounded_height_framework.height_bound_framework
open bounded_height_framework.height_bound_framework.polynomial_data_structure (restricted_evaluation_sum)
open bounded_height_framework.height_bound_framework.polynomial_data_structure.evaluation_difference_bound_weighted_homogeneous_ideal_bound (witt_poly_index_type left_weight_function right_weight_function witt_var_j0 witt_var_right witt_poly_pair equiv_finite_inl main_witt_vector_property
  weight_p_pow_formula weight_eq_normalized_weight mem_ball_mono weighted_set_finite_product eval_maps_valuation_set)
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

namespace main_polar_statement

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ : Type} {m k : ℕ} {y w : WittVector p (computable_with_exp_bound K (constant_succ ι m))}

private def total_count (y w : WittVector p (computable_with_exp_bound K (constant_succ ι m))) : MvPolynomial (witt_poly_index_type m) K →ₐ[K] computable_with_exp_bound K (constant_succ ι m) :=
  aeval (Sum.elim (fun v => y.coeff v.1.2) fun j => w.coeff j)

private theorem witt_ev_monomial_identity (I : grid_index_type (const_fin_fun 2 (m + 1))) :
    ev K (const_fin_fun 2 (m + 1)) (![0, y * w] : tree_truncation_data p (Fin 2) (computable_with_exp_bound K (constant_succ ι m))) (monomial I 1) =
      total_count y w (ev K (const_fin_fun 2 (m + 1)) (witt_poly_pair p K m 1 0) (monomial I 1)) := by
  rw [ev_map_commute]
  refine DFunLike.congr_fun (ev_truncate_congruence fun l => ?_) _
  fin_cases l
  · simp [tree_truncation_data.map, witt_poly_pair]
  · show WittVector.truncate (m + 1) (y * w) =
      WittVector.truncate (m + 1) (WittVector.map _ (WittVector.map C 1 * witt_var_j0 p K m 0 * witt_var_right p K m))
    rw [map_one, one_mul, map_mul, map_mul, map_mul]
    refine congrArg₂ (· * ·) ?_ ?_ <;> refine (valuation_weight_filtration.witt_truncate_eq_iff.2 fun j hj => ?_).symm
    · simp only [witt_var_j0, total_count, WittVector.map_coeff, WittVector.coeff_mk, Nat.lt_succ_of_le hj, ↓reduceDIte]
      exact (aeval_X _ _).trans rfl
    · simp [witt_var_right, total_count, hj]

private theorem ev_monomial_decomposition (d : witt_poly_index_type m →₀ ℕ) :
    total_count y w (monomial d 1) = ev K (fun _ : Fin 5 => m + 1) (fun _ => y) (monomial (equiv_finite_inl d) 1) *
      ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j) := by
  rw [total_count, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_sum_type, ev, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [equiv_finite_inl]

private theorem coeff_product_in_ideal {Γ : ℝ} (hw : ∀ j ≤ m, w.coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_succ ι m) K 1 (Γ * p ^ j / p ^ m))
    (d : witt_poly_index_type m →₀ ℕ) :
    ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_succ ι m) K 1 (Γ * ((Finsupp.weight (right_weight_function p m) d : ℝ) / (p : ℝ) ^ m)) := by
  refine mem_ball_mono (le_of_eq ?_)
    (weighted_set_finite_product Finset.univ _ _ fun j _ => pow_mem_valuation_set_graded_ideal_witt_constructions_2 (hw j (Nat.lt_succ_iff.1 j.2)) (d (Sum.inr j)))
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp [right_weight_function, Finset.sum_div, Finset.mul_sum, mul_div_assoc]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem eval_monomial_in_filter (ρ : tree_truncation_data p κ (computable_with_exp_bound K (constant_succ ι m))) (i₀ : κ) {a : grid_index_type fun _ : Fin 5 => m + 1}
    (h1 : 1 ≤ degree_2 p 1 a) (hk : degree_2 p 1 a ≤ k) :
    ev K (fun _ : Fin 5 => m + 1) (fun _ => ρ i₀) (monomial a 1) ∈ evaluation_submodule_bounded_height_framework p K (m + 1) k ρ := by
  let f : tree_node_tree_pullback_submodule (fun _ : Fin 5 => m + 1) → tree_node_tree_pullback_submodule fun _ : κ => m + 1 := fun v => ⟨(i₀, v.1.2), v.2⟩
  have total_coeff_degree : degree_2 p 1 (a.mapDomain f) = degree_2 p 1 a := by
    rw [degree_2, degree_2, Finsupp.weight_apply, Finsupp.weight_apply]
    exact Finsupp.sum_mapDomain_index (h := fun v c => c • ((1 : κ → ℝ) v.1.1 * monomial_weight p v)) (fun _ => zero_smul _ _)
      fun _ _ _ => add_smul _ _ _
  refine ⟨monomial (a.mapDomain f) 1, Submodule.mem_inf.2 ⟨fun b hb => ?_, fun b hb => ?_⟩, ?_⟩
  · rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
    exact h1.trans total_coeff_degree.ge
  · rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
    exact total_coeff_degree.le.trans hk
  · rw [AlgHom.toLinearMap_apply, ← rename_monomial, ev, ev, aeval_rename]
    rfl

private theorem generator_scaled_in_set (ρ : tree_truncation_data p κ (computable_with_exp_bound K (constant_succ ι m))) (i₀ : κ) {Λ Γ D' : ℝ} (hΛ : 0 ≤ Λ) (hΓ : 0 ≤ Γ)
    (hw : ∀ j ≤ m, w.coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_succ ι m) K 1 (Γ * p ^ j / p ^ m)) (I : grid_index_type (const_fin_fun 2 (m + 1)))
    (h1 : 1 ≤ degree_2 p 1 I) (hID : degree_2 p 1 I ≤ D') (hD' : D' ≤ k) {Q : computable_with_exp_bound K (constant_succ ι m)}
    (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_succ ι m) K 1 (Λ * (D' - degree_2 p 1 I))) :
    Q * ev K (const_fin_fun 2 (m + 1)) (![0, ρ i₀ * w] : tree_truncation_data p (Fin 2) (computable_with_exp_bound K (constant_succ ι m))) (monomial I 1) ∈
      evaluation_submodule_bounded_height_framework p K (m + 1) k ρ * weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_succ ι m) K 1 ((Λ + Γ) * D') := by
  have hrel := main_witt_vector_property (K := K) (w := left_weight_function p m) 1 0 (add_zero 1)
    (fun _ j _ => by rw [one_mul]; exact Nat.cast_pow p j) (fun _ _ => by rw [zero_mul]; exact Nat.cast_zero)
    (1 : WittVector p K) 0
  have h_product_bound_3 := main_witt_vector_property (K := K) (w := right_weight_function p m) 0 1 (zero_add 1)
    (fun _ _ _ => by rw [zero_mul]; exact Nat.cast_zero) (fun j _ => by rw [one_mul]; exact Nat.cast_pow p j)
    (1 : WittVector p K) 0
  rw [witt_ev_monomial_identity, (ev K (const_fin_fun 2 (m + 1)) (witt_poly_pair p K m 1 0) (monomial I 1)).as_sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hm : monomial d ((ev K (const_fin_fun 2 (m + 1)) (witt_poly_pair p K m 1 0) (monomial I 1)).coeff d) =
      (ev K (const_fin_fun 2 (m + 1)) (witt_poly_pair p K m 1 0) (monomial I 1)).coeff d • monomial d (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  have total_coeff_degree : degree_2 p 1 (equiv_finite_inl d) = degree_2 p 1 I := by rw [weight_eq_normalized_weight, weight_p_pow_formula hrel I hd]
  have h_coeff_in_ideal := coeff_product_in_ideal hw d
  rw [weight_p_pow_formula h_product_bound_3 I hd] at h_coeff_in_ideal
  rw [hm, map_smul, ev_monomial_decomposition, mul_smul_comm, mul_comm Q, mul_assoc]
  refine Submodule.smul_mem _ _ (Submodule.mul_mem_mul
    (eval_monomial_in_filter ρ i₀ (total_coeff_degree ▸ h1) (total_coeff_degree ▸ hID.trans hD')) (mem_ball_mono ?_ (mul_mem_valuation_set_graded_ideal_witt_constructions_2 h_coeff_in_ideal hQ)))
  nlinarith [derivation_nonneg (p := p) (ω := (1 : Fin 2 → ℝ)) (fun _ => zero_le_one) I]

end

theorem flat_evaluation_minus_truncation_in_ideal {p : ℕ} [Fact p.Prime] {ι κ : Type} {m k : ℕ} (ρ : κ → MvPolynomial ι ℤ) (i₀ : κ)
    (P : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_fin_fun 2 (m + 1))) (x : tree_truncation_data p (Fin 2) (combinatorial_structure_probabilistic_independence_bounds_2 p (m + 1) ι)) (w : WittVector p (combinatorial_structure_probabilistic_independence_bounds_2 p (m + 1) ι))
    (D' Λ Γ : ℝ) (hP : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 D') (hD' : D' ≤ k) (hΛ : 0 ≤ Λ) (hΓ : 0 ≤ Γ)
    (hx : ∀ i, ∀ j ≤ m, (x i).coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_succ ι m) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (Λ * p ^ j / p ^ m))
    (hw : ∀ j ≤ m, w.coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_succ ι m) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (Γ * p ^ j / p ^ m)) :
    ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (x + ![0, Flat.symbol p (m + 1) (ρ i₀) * w]) P -
        restricted_evaluation_sum p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) m P x ![0, Flat.symbol p (m + 1) (ρ i₀) * w] ∈
      evaluation_submodule_bounded_height_framework p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1) k (fun i => Flat.symbol p (m + 1) (ρ i)) * weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_succ ι m) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((Λ + Γ) * D') := by
  rw [truncated_binomial_matrix x _ P (subset_refl _), restricted_evaluation_sum,
    ← Finset.sum_filter_add_sum_filter_not _ (fun I => degree_2 p 1 I < 1), add_sub_cancel_left]
  refine Submodule.sum_mem _ fun I hI => ?_
  have h1 : 1 ≤ degree_2 p 1 I := not_lt.1 (Finset.mem_filter.1 hI).2
  by_cases hID : degree_2 p 1 I ≤ D'
  · exact generator_scaled_in_set (fun i => Flat.symbol p (m + 1) (ρ i)) i₀ hΛ hΓ hw I h1 hID hD'
      (eval_maps_valuation_set (fun _ => rfl) hΛ x (fun v => hx v.1.1 v.1.2 (Nat.lt_succ_iff.1 v.2)) (derivative_mem_valuation_set_graded_ideal_witt_constructions_2 I hP))
  · have house_zero_eq_zero_house_function_and_theta_polynomials : D p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) I P = 0 := by
      refine MvPolynomial.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun a ha => ?_)
      have h : degree_2 p 1 a ≤ D' - degree_2 p 1 I := derivative_mem_valuation_set_graded_ideal_witt_constructions_2 I hP ha
      rw [not_le] at hID
      linarith [derivation_nonneg (p := p) (ω := (1 : Fin 2 → ℝ)) (fun _ => zero_le_one) a]
    rw [house_zero_eq_zero_house_function_and_theta_polynomials, map_zero, zero_mul]
    exact zero_mem _

end main_polar_statement
end bounded_height_framework.Flat.One
