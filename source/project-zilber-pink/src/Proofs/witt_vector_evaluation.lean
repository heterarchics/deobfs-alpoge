import Proofs.witt_vector_divisibility
import Proofs.weight_grading_norm_formula

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.complex_structure_matrix.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski
open bounded_height_framework.height_bound_framework.polynomial_data_structure (restricted_evaluation_sum)
open bounded_height_framework.height_bound_framework.polynomial_data_structure.evaluation_difference_bound_weighted_homogeneous_ideal_bound (witt_poly_index_type left_weight_function right_weight_function witt_var_j0 witt_var_right witt_poly_pair equiv_finite_inl main_witt_vector_property
  weight_p_pow_formula weight_eq_normalized_weight valuation_set_monotone_valuation_set_filtration_properties weighted_set_finite_product ev_poly_mem)

namespace evaluation_difference_bound_weighted_homogeneous_ideal_bound

section witt_vector_algebra_map
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ} {ρ : Fin 5 → MvPolynomial (move_type r) (WittVector p K)}
  {w : WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m))} {c' : WittVector p K} {j₀ : Fin 5}

variable (p K m) in
def witt_vector_algebra_map (r : ℕ) (ρ : Fin 5 → MvPolynomial (move_type r) (WittVector p K)) (w : WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m))) :
    MvPolynomial (witt_poly_index_type m) K →ₐ[K] main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m) :=
  aeval (Sum.elim (fun v => (evaluate_polynomials p K r m ρ v.1.1).coeff v.1.2) fun j => w.coeff j)

theorem witt_truncate_map_identity (l : Fin 2) :
    WittVector.truncate (m + 1)
        (triplet_structure.map (witt_vector_algebra_map p K m r ρ w : MvPolynomial (witt_poly_index_type m) K →+* main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m)) (witt_poly_pair p K m c' j₀) l) =
      WittVector.truncate (m + 1)
        ((![0, WittVector.map C c' * evaluate_polynomials p K r m ρ j₀ * w] : triplet_structure p (Fin 2) (main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m))) l) := by
  fin_cases l
  · simp [triplet_structure.map, witt_poly_pair]
  · show WittVector.truncate (m + 1) (WittVector.map _ (WittVector.map C c' * witt_var_j0 p K m j₀ * witt_var_right p K m)) =
      WittVector.truncate (m + 1) (WittVector.map C c' * evaluate_polynomials p K r m ρ j₀ * w)
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_ <;> refine valuation_weight_filtration.witt_truncate_eq_iff.2 fun j hj => ?_
    · simp [witt_vector_algebra_map]
    · simp only [witt_var_j0, witt_vector_algebra_map, WittVector.map_coeff, WittVector.coeff_mk, Nat.lt_succ_of_le hj, ↓reduceDIte]
      exact (aeval_X _ _).trans rfl
    · simp [witt_var_right, witt_vector_algebra_map, hj]

theorem witt_ev_monomial_identity (I : spanning_communicator_condition (const_fin_fun 2 (m + 1))) :
    ev K (const_fin_fun 2 (m + 1)) (![0, WittVector.map C c' * evaluate_polynomials p K r m ρ j₀ * w] : triplet_structure p (Fin 2) (main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m)))
        (monomial I 1) =
      witt_vector_algebra_map p K m r ρ w (ev K (const_fin_fun 2 (m + 1)) (witt_poly_pair p K m c' j₀) (monomial I 1)) := by
  rw [ev_commutes_with_alg_hom_graded_ideal_witt_constructions, eval_congr_on_vars (fun l => (witt_truncate_map_identity l).symm)]

theorem ev_monomial_decomposition (d : witt_poly_index_type m →₀ ℕ) :
    witt_vector_algebra_map p K m r ρ w (monomial d 1) =
      ev K (fun _ : Fin 5 => m + 1) (evaluate_polynomials p K r m ρ) (monomial (equiv_finite_inl d) 1) *
        ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j) := by
  rw [witt_vector_algebra_map, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_sum_type, ev, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [equiv_finite_inl]

theorem coeff_product_in_ideal {Γ : ℝ} (hw : ∀ j ≤ m, w.coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (Γ * p ^ j / p ^ m))
    (d : witt_poly_index_type m →₀ ℕ) :
    ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (Γ * ((Finsupp.weight (right_weight_function p m) d : ℝ) / (p : ℝ) ^ m)) := by
  refine valuation_set_monotone_valuation_set_filtration_properties (le_of_eq ?_)
    (weighted_set_finite_product Finset.univ _ _ fun j _ => mem_set_mul_pow_grade (hw j (Nat.lt_succ_iff.1 j.2)) (d (Sum.inr j)))
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp [right_weight_function, Finset.sum_div, Finset.mul_sum, mul_div_assoc]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end witt_vector_algebra_map

section submodule_derivative_comparison
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m k : ℕ}
  {ρ : Fin 5 → MvPolynomial (move_type r) (WittVector p K)} {w : WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m))} {c' : WittVector p K}
  {j₀ : Fin 5}

theorem ev_monomial_in_set {d : witt_poly_index_type m →₀ ℕ} (h1 : 1 ≤ degree_2 p 1 (equiv_finite_inl d)) (hk : degree_2 p 1 (equiv_finite_inl d) ≤ k) :
    ev K (fun _ : Fin 5 => m + 1) (evaluate_polynomials p K r m ρ) (monomial (equiv_finite_inl d) 1) ∈ submodule_from_polys p K r m k ρ := by
  refine Submodule.mem_map_of_mem (Submodule.mem_inf.2 ⟨fun a ha => ?_, fun a ha => ?_⟩)
  · rw [Finset.mem_singleton.1 (support_monomial_subset ha)]; exact h1
  · rw [Finset.mem_singleton.1 (support_monomial_subset ha)]; exact hk

theorem scaled_generator_in {Λ Γ D' : ℝ} (hΛ : 0 ≤ Λ) (hΓ : 0 ≤ Γ)
    (hw : ∀ j ≤ m, w.coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (Γ * p ^ j / p ^ m)) (I : spanning_communicator_condition (const_fin_fun 2 (m + 1)))
    (h1 : 1 ≤ degree_2 p 1 I) (hID : degree_2 p 1 I ≤ D') (hD' : D' ≤ k) {Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m)}
    (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (Λ * (D' - degree_2 p 1 I))) :
    Q * ev K (const_fin_fun 2 (m + 1))
        (![0, WittVector.map C c' * evaluate_polynomials p K r m ρ j₀ * w] : triplet_structure p (Fin 2) (main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m))) (monomial I 1) ∈
      submodule_from_polys p K r m k ρ * weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 ((Λ + Γ) * D') := by
  have hrel := main_witt_vector_property (K := K) (w := left_weight_function p m) 1 0 (add_zero 1)
    (fun _ j _ => by rw [one_mul]; exact Nat.cast_pow p j) (fun _ _ => by rw [zero_mul]; exact Nat.cast_zero) c' j₀
  have h_product_bound_2 := main_witt_vector_property (K := K) (w := right_weight_function p m) 0 1 (zero_add 1)
    (fun _ _ _ => by rw [zero_mul]; exact Nat.cast_zero) (fun j _ => by rw [one_mul]; exact Nat.cast_pow p j) c' j₀
  rw [witt_ev_monomial_identity, (ev K (const_fin_fun 2 (m + 1)) (witt_poly_pair p K m c' j₀) (monomial I 1)).as_sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hm : monomial d ((ev K (const_fin_fun 2 (m + 1)) (witt_poly_pair p K m c' j₀) (monomial I 1)).coeff d) =
      (ev K (const_fin_fun 2 (m + 1)) (witt_poly_pair p K m c' j₀) (monomial I 1)).coeff d • monomial d (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  have total_coeff_degree : degree_2 p 1 (equiv_finite_inl d) = degree_2 p 1 I := by rw [weight_eq_normalized_weight, weight_p_pow_formula hrel I hd]
  have h_coeff_in_ideal := coeff_product_in_ideal hw d
  rw [weight_p_pow_formula h_product_bound_2 I hd] at h_coeff_in_ideal
  rw [hm, map_smul, ev_monomial_decomposition, mul_smul_comm,
    show Q * (ev K (fun _ : Fin 5 => m + 1) (evaluate_polynomials p K r m ρ) (monomial (equiv_finite_inl d) 1) *
        ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j)) =
      ev K (fun _ : Fin 5 => m + 1) (evaluate_polynomials p K r m ρ) (monomial (equiv_finite_inl d) 1) *
        ((∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j)) * Q) by ring]
  refine Submodule.smul_mem _ _ (Submodule.mul_mem_mul (ev_monomial_in_set (total_coeff_degree ▸ h1) (total_coeff_degree ▸ hID.trans hD'))
    (valuation_set_monotone_valuation_set_filtration_properties ?_ (mem_set_mul_add_grade h_coeff_in_ideal hQ)))
  nlinarith [weighted_sum_nonneg_graded_ideal_witt_constructions (p := p) (ω := (1 : Fin 2 → ℝ)) (fun _ => zero_le_one) I]

end submodule_derivative_comparison

end evaluation_difference_bound_weighted_homogeneous_ideal_bound

open evaluation_difference_bound_weighted_homogeneous_ideal_bound in
theorem evaluation_difference_bound_witt_vector_decomposition : evaluation_difference_bound_weighted_homogeneous_ideal_bound := by
  intro p _ K _ r m k ρ j₀ c' P x w D' Λ Γ hP hD' hΛ hΓ hx hw
  rw [ev_add_eq_sum_D x _ P (subset_refl _), restricted_evaluation_sum,
    ← Finset.sum_filter_add_sum_filter_not _ (fun I => degree_2 p 1 I < 1), add_sub_cancel_left]
  refine Submodule.sum_mem _ fun I hI => ?_
  have h1 : 1 ≤ degree_2 p 1 I := not_lt.1 (Finset.mem_filter.1 hI).2
  by_cases hID : degree_2 p 1 I ≤ D'
  · exact scaled_generator_in hΛ hΓ hw I h1 hID hD'
      (ev_poly_mem (fun _ => rfl) hΛ x (fun v => hx v.1.1 v.1.2 (Nat.lt_succ_iff.1 v.2)) (mem_set_div_grade I hP))
  · have house_zero_eq_zero_house_function_and_theta_polynomials : D p K I P = 0 := by
      refine MvPolynomial.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun a ha => ?_)
      have h : degree_2 p 1 a ≤ D' - degree_2 p 1 I := mem_set_div_grade I hP ha
      rw [not_le] at hID
      linarith [weighted_sum_nonneg_graded_ideal_witt_constructions (p := p) (ω := (1 : Fin 2 → ℝ)) (fun _ => zero_le_one) a]
    rw [house_zero_eq_zero_house_function_and_theta_polynomials, map_zero, zero_mul]
    exact zero_mem _

end bounded_height_framework.algebraic_number_theory_minkowski.complex_structure_matrix.polynomial_data_structure
