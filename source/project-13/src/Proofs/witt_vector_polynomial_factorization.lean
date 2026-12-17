import Proofs.witt_vector_index_type
import Proofs.graded_witt_vector_filtration
import Proofs.witt_vector_valuation

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.algebraic_number_theory_minkowski
open bounded_height_framework.height_bound_framework.polynomial_data_structure (teichmuller_ev_prop_holds)

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem coeff_zero_in_witt_vector_subgroup (r m q : ℕ) (g₀ : WittVector p K)
    (θ : Fin q → WittVector p K)
    (v : Fin q) : (interpolation_product p K r m g₀ θ v).coeff 0 ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (q / p ^ m) := by
  have hu : ∀ l, (teichm_ller_lift p (ring_dim r m) K l).coeff 0 ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (1 / p ^ m) :=
      fun l => by
    simpa using bounded_height_framework.height_bound_framework.polynomial_data_structure.norm_closure_properties.coeff_j_in_p_pow_ball (ω := 1) m l rfl 0 (Nat.zero_le m)
  have hf : ∀ u ∈ Finset.univ.erase v, (teichm_ller_lift p (ring_dim r m) K move_type.index_one_index_type_constructors_3).coeff 0 -
      C ((θ u).coeff 0) * (teichm_ller_lift p (ring_dim r m) K move_type.index_zero_index_type_constructors_3).coeff 0 ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1
          (1 / p ^ m) :=
    fun u _ => sub_mem (hu _)
      (by simpa using mul_mem_valuation_set_graded_ideal_witt_constructions_2 (bounded_height_framework.height_bound_framework.polynomial_data_structure.norm_closure_properties.constant_witt_in_ball ((θ u).coeff 0)) (hu _))
  have H_product_rule := bounded_height_framework.height_bound_framework.polynomial_data_structure.polynomial_weight_bounds.valuation_ball_prod (Finset.univ.erase v) _
      (fun _ => 1) _ hf
  simp only [pow_one, Nat.cast_one, one_mul, Finset.sum_const, nsmul_eq_mul] at H_product_rule
  rw [← WittVector.constantCoeff_apply]
  simp only [interpolation_product, map_mul, map_prod, map_sub, WittVector.constantCoeff_apply,
      WittVector.map_coeff]
  refine bounded_height_framework.height_bound_framework.polynomial_data_structure.norm_closure_properties.weighted_set_monotone ?_
    (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (bounded_height_framework.height_bound_framework.polynomial_data_structure.norm_closure_properties.constant_witt_in_ball (g₀.coeff 0)) H_product_rule)
  have hcard : ((Finset.univ.erase v).card : ℝ) ≤ q := by
    exact_mod_cast (Finset.card_erase_le).trans (by simp)
  have pm_intertwining : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  rw [zero_add, ← div_eq_mul_one_div]
  exact div_le_div_of_nonneg_right hcard pm_intertwining.le

theorem coefficient_bound_propagation_main (hP : witt_vector_polynomial_factorization) (hH : witt_vector_algebra_map) : filtered_module_membership := by
  intro p _ K _ r m k q g₀ θ v ρ j₀ c' Y w P N₀ D Λ Γ hw hG sup_tangent_det_pos hN mul_ineq hΛ hΓ hx0 hx1 h_nat_degree_eq_2
  set y := interpolation_product p K r m g₀ θ v with hy
  set c := y.coeff 0 ^ (m + 1) with hc
  set x : tree_lift_data p (Fin 2) (computable_with_exp_bound K (ring_dim r m)) :=
    ![WittVector.teichmuller p c * teichm_ller_lift p (ring_dim r m) K move_type.index_zero_index_type_constructors_3,
      WittVector.map C (θ v) * (WittVector.teichmuller p c * teichm_ller_lift p (ring_dim r m) K move_type.index_zero_index_type_constructors_3) +
          Y * w] with hx
  set e : tree_lift_data p (Fin 2) (computable_with_exp_bound K (ring_dim r m)) :=
      ![0, WittVector.map C c' * evaluate_witt_polynomials p K r m ρ j₀ * w] with he
  have homogeneous_scaling_identity : c ^ N₀ * ev K _ (base_pair p K r m) P = ev K _ (x + e) P := by
    rw [← teichmuller_ev_prop_holds p K (const_fin_fun 2 (m + 1)) _ (base_pair p K r m) c N₀ P sup_tangent_det_pos]
    refine congrArg (fun f => f P) (ev_congr_of_coeff_eq (K := K) (dep := const_fin_fun 2 (m + 1))
      (z := fun l => WittVector.teichmuller p c * base_pair p K r m l) (z' := x + e) ?_)
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · simp only [x, e, base_pair, Pi.add_apply, Matrix.cons_val_zero, add_zero]
    · have hs := hP p K r m q g₀ θ v w hw
      rw [hG, ← hy, ← hc] at hs
      simp only [x, e, base_pair, Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [show const_fin_fun 2 (m + 1) 1 = m + 1 from rfl, hs]
      exact congrArg (WittVector.truncate (m + 1)) (by ring)
  have house_pow_le_pow_house : y.coeff 0 ^ (p ^ m * ((m + 1) * D)) = c ^ (p ^ m * D - N₀) * c ^ N₀ := by
    rw [← pow_add, Nat.sub_add_cancel hN, hc, ← pow_mul]
    ring_nf
  have h_pow_bound_8 := hH p K r m k ρ j₀ c' P x w D Λ Γ
    (bounded_height_framework.height_bound_framework.polynomial_data_structure.filtered_module_membership.weighted_homogeneous_in_filtered_module sup_tangent_det_pos hN) mul_ineq hΛ hΓ
    (by intro i; fin_cases i; exacts [hx0, hx1]) h_nat_degree_eq_2
  have total_degree_bound_2 : c ^ (p ^ m * D - N₀) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 ((m + 1) * q * D) := by
    have h1 := pow_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (coeff_zero_in_witt_vector_subgroup r m q g₀ θ v) (m + 1)) (p ^ m * D - N₀)
    refine bounded_height_framework.height_bound_framework.polynomial_data_structure.norm_closure_properties.weighted_set_monotone ?_ h1
    have pm_intertwining : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
    have hE : ((p ^ m * D - N₀ : ℕ) : ℝ) ≤ (p : ℝ) ^ m * D := by exact_mod_cast Nat.sub_le _ _
    have h_k_exists : ((p ^ m * D - N₀ : ℕ) : ℝ) / (p : ℝ) ^ m ≤ D := by
      rw [div_le_iff₀ pm_intertwining]; linarith
    calc ((p ^ m * D - N₀ : ℕ) : ℝ) * ((m + 1 : ℕ) * (q / (p : ℝ) ^ m))
        = (m + 1) * q * (((p ^ m * D - N₀ : ℕ) : ℝ) / (p : ℝ) ^ m) := by push_cast; ring
      _ ≤ (m + 1) * q * D := mul_le_mul_of_nonneg_left h_k_exists (by positivity)
  have hmul := bounded_height_framework.height_bound_framework.polynomial_data_structure.filtered_module_membership.mul_mem_span_mul_ball_add total_degree_bound_2 h_pow_bound_8
  have heq : ((Λ + Γ + (m + 1) * q) * D : ℝ) = (Λ + Γ) * D + (m + 1) * q * D := by ring
  rw [heq, house_pow_le_pow_house, mul_assoc (c ^ (p ^ m * D - N₀)), homogeneous_scaling_identity, ← mul_sub]
  exact hmul

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.polynomial_data_structure

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski

namespace witt_vector_polynomial_factorization

theorem polynomial_evaluation_expansion (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m q : ℕ) (g₀ : WittVector p K)
    (θ : Fin q → WittVector p K) (v : Fin q) :
    eval2_witt_map_weighted_homogeneous_ideal_bound p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) =
      (teichm_ller_lift p (ring_dim r m) K move_type.index_one_index_type_constructors_3 - WittVector.map C (θ v) * teichm_ller_lift p
          (ring_dim r m) K move_type.index_zero_index_type_constructors_3) *
        interpolation_product p K r m g₀ θ v := by
  simp only [eval2_witt_map_weighted_homogeneous_ideal_bound, interpolation_product, eval₂_mul, eval₂_C, eval₂_prod, eval₂_sub, eval₂_X, base_pair,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
  ring

end witt_vector_polynomial_factorization

theorem witt_vector_factorization_result : witt_vector_polynomial_factorization := by
  intro p _ K _ r m q g₀ θ v w h
  rw [witt_vector_polynomial_factorization.polynomial_evaluation_expansion, mul_assoc, map_add, map_mul _ (_ - _), h, ← map_mul, ← map_add]
  generalize (WittVector.teichmuller p ((interpolation_product p K r m g₀ θ v).coeff 0 ^ (m + 1)) :
    WittVector p (computable_with_exp_bound K (ring_dim r m))) = t
  generalize teichm_ller_lift p (ring_dim r m) K move_type.index_one_index_type_constructors_3 = b
  generalize teichm_ller_lift p (ring_dim r m) K move_type.index_zero_index_type_constructors_3 = a
  generalize WittVector.map C (θ v) = s
  exact congrArg _ (by ring)

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.polynomial_data_structure

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski
open bounded_height_framework.height_bound_framework.polynomial_data_structure (restricted_evaluation_sum)
open bounded_height_framework.height_bound_framework.polynomial_data_structure.witt_vector_algebra_map (witt_poly_index_type left_weight_function right_weight_function witt_var_j0 witt_var_right witt_poly_pair finsupp_to_fun_on_fin
  witt_vector_weight_bound
  weight_p_pow_formula weight_eq_normalized_weight weighted_set_monotone valuation_ball_prod_real ev_general_bound)

namespace witt_vector_algebra_map

section witt_poly_alg_hom
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}
  {ρ : Fin 5 → MvPolynomial (move_type r) (WittVector p K)}
  {w : WittVector p (computable_with_exp_bound K (ring_dim r m))} {c' : WittVector p K} {j₀ : Fin 5}

variable (p K m) in
def witt_poly_alg_hom (r : ℕ) (ρ : Fin 5 → MvPolynomial (move_type r) (WittVector p K))
    (w : WittVector p (computable_with_exp_bound K (ring_dim r m))) :
    MvPolynomial (witt_poly_index_type m) K →ₐ[K] computable_with_exp_bound K (ring_dim r m) :=
  aeval (Sum.elim (fun v => (evaluate_witt_polynomials p K r m ρ v.1.1).coeff v.1.2) fun j => w.coeff j)

theorem truncation_equality_multivariate (l : Fin 2) :
    WittVector.truncate (m + 1)
        (tree_lift_data.map (witt_poly_alg_hom p K m r ρ w : MvPolynomial (witt_poly_index_type m) K →+* computable_with_exp_bound K (ring_dim r m))
            (witt_poly_pair p K m c' j₀) l) =
      WittVector.truncate (m + 1)
        ((![0, WittVector.map C c' * evaluate_witt_polynomials p K r m ρ j₀ * w] :
            tree_lift_data p (Fin 2) (computable_with_exp_bound K (ring_dim r m))) l) := by
  fin_cases l
  · simp [tree_lift_data.map, witt_poly_pair]
  · show WittVector.truncate (m + 1) (WittVector.map _
        (WittVector.map C c' * witt_var_j0 p K m j₀ * witt_var_right p K m)) =
      WittVector.truncate (m + 1) (WittVector.map C c' * evaluate_witt_polynomials p K r m ρ j₀ * w)
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_ <;> refine valuation_weight_filtration.witt_truncate_eq_iff.2 fun j
        hj => ?_
    · simp [witt_poly_alg_hom]
    · simp only [witt_var_j0, witt_poly_alg_hom, WittVector.map_coeff, WittVector.coeff_mk, Nat.lt_succ_of_le hj,
          ↓reduceDIte]
      exact (aeval_X _ _).trans rfl
    · simp [witt_var_right, witt_poly_alg_hom, hj]

theorem ev_monomial_coefficient_extraction (I : grid_index_type (const_fin_fun 2 (m + 1))) :
    ev K (const_fin_fun 2 (m + 1)) (![0, WittVector.map C c' * evaluate_witt_polynomials p K r m ρ j₀ * w] :
        tree_lift_data p (Fin 2) (computable_with_exp_bound K (ring_dim r m)))
        (monomial I 1) =
      witt_poly_alg_hom p K m r ρ w (ev K (const_fin_fun 2 (m + 1)) (witt_poly_pair p K m c' j₀) (monomial I 1)) := by
  rw [ev_map_commute, ev_congr_of_coeff_eq (fun l => (truncation_equality_multivariate l).symm)]

theorem monomial_evaluation_product_formula (d : witt_poly_index_type m →₀ ℕ) :
    witt_poly_alg_hom p K m r ρ w (monomial d 1) =
      ev K (fun _ : Fin 5 => m + 1) (evaluate_witt_polynomials p K r m ρ) (monomial (finsupp_to_fun_on_fin d) 1) *
        ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j) := by
  rw [witt_poly_alg_hom, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_sum_type, ev, aeval_monomial, map_one, one_mul,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [finsupp_to_fun_on_fin]

theorem coeff_product_in_ideal {Γ : ℝ} (hw : ∀ j ≤ m, w.coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (Γ * p ^ j / p ^ m))
    (d : witt_poly_index_type m →₀ ℕ) :
    ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (Γ * ((Finsupp.weight (right_weight_function p m) d : ℝ) / (p : ℝ) ^ m)) := by
  refine weighted_set_monotone (le_of_eq ?_)
    (valuation_ball_prod_real Finset.univ _ _ fun j _ => pow_mem_valuation_set_graded_ideal_witt_constructions_2 (hw j (Nat.lt_succ_iff.1 j.2)) (d (Sum.inr j)))
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp [right_weight_function, Finset.sum_div, Finset.mul_sum, mul_div_assoc]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end witt_poly_alg_hom

section submodule_derivative_comparison
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m k : ℕ}
  {ρ : Fin 5 → MvPolynomial (move_type r) (WittVector p K)} {w : WittVector p (computable_with_exp_bound K (ring_dim r m))}
  {c' : WittVector p K}
  {j₀ : Fin 5}

theorem monomial_eval_in_filtered_submodule {d : witt_poly_index_type m →₀ ℕ} (h1 : 1 ≤ degree_2 p 1 (finsupp_to_fun_on_fin d))
    (hk : degree_2 p 1 (finsupp_to_fun_on_fin d) ≤ k) :
    ev K (fun _ : Fin 5 => m + 1) (evaluate_witt_polynomials p K r m ρ)
        (monomial (finsupp_to_fun_on_fin d) 1) ∈ submodule_from_evaluated_polynomials p K r m k ρ := by
  refine Submodule.mem_map_of_mem (Submodule.mem_inf.2 ⟨fun a ha => ?_, fun a ha => ?_⟩)
  · rw [Finset.mem_singleton.1 (support_monomial_subset ha)]; exact h1
  · rw [Finset.mem_singleton.1 (support_monomial_subset ha)]; exact hk

theorem generator_scaled_in_set {Λ Γ D' : ℝ} (hΛ : 0 ≤ Λ) (hΓ : 0 ≤ Γ)
    (hw : ∀ j ≤ m, w.coeff j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (Γ * p ^ j / p ^ m))
    (I : grid_index_type (const_fin_fun 2 (m + 1)))
    (h1 : 1 ≤ degree_2 p 1 I) (hID : degree_2 p 1 I ≤ D') (hD' : D' ≤ k) {Q : computable_with_exp_bound K (ring_dim r m)}
    (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (Λ * (D' - degree_2 p 1 I))) :
    Q * ev K (const_fin_fun 2 (m + 1))
        (![0, WittVector.map C c' * evaluate_witt_polynomials p K r m ρ j₀ * w] : tree_lift_data p (Fin 2) (computable_with_exp_bound K (ring_dim r m)))
            (monomial I 1) ∈
      submodule_from_evaluated_polynomials p K r m k ρ * weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 ((Λ + Γ) * D') := by
  have hrel := witt_vector_weight_bound (K := K) (w := left_weight_function p m) 1 0 (add_zero 1)
    (fun _ j _ => by rw [one_mul]; exact Nat.cast_pow p j)
        (fun _ _ => by rw [zero_mul]; exact Nat.cast_zero) c' j₀
  have h_product_bound := witt_vector_weight_bound (K := K) (w := right_weight_function p m) 0 1 (zero_add 1)
    (fun _ _ _ => by rw [zero_mul]; exact Nat.cast_zero)
        (fun j _ => by rw [one_mul]; exact Nat.cast_pow p j) c' j₀
  rw [ev_monomial_coefficient_extraction, (ev K (const_fin_fun 2 (m + 1)) (witt_poly_pair p K m c' j₀) (monomial I 1)).as_sum, map_sum,
      Finset.mul_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hm : monomial d ((ev K (const_fin_fun 2 (m + 1)) (witt_poly_pair p K m c' j₀) (monomial I 1)).coeff d) =
      (ev K (const_fin_fun 2 (m + 1)) (witt_poly_pair p K m c' j₀) (monomial I 1)).coeff d • monomial d
          (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  have total_coeff_degree : degree_2 p 1 (finsupp_to_fun_on_fin d) = degree_2 p 1 I := by rw [weight_eq_normalized_weight, weight_p_pow_formula hrel I hd]
  have h_coeff_in_ideal := coeff_product_in_ideal hw d
  rw [weight_p_pow_formula h_product_bound I hd] at h_coeff_in_ideal
  rw [hm, map_smul, monomial_evaluation_product_formula, mul_smul_comm,
    show Q * (ev K (fun _ : Fin 5 => m + 1) (evaluate_witt_polynomials p K r m ρ) (monomial (finsupp_to_fun_on_fin d) 1) *
        ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j)) =
      ev K (fun _ : Fin 5 => m + 1) (evaluate_witt_polynomials p K r m ρ) (monomial (finsupp_to_fun_on_fin d) 1) *
        ((∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j)) * Q) by ring]
  refine Submodule.smul_mem _ _ (Submodule.mul_mem_mul
      (monomial_eval_in_filtered_submodule (total_coeff_degree ▸ h1) (total_coeff_degree ▸ hID.trans hD'))
    (weighted_set_monotone ?_ (mul_mem_valuation_set_graded_ideal_witt_constructions_2 h_coeff_in_ideal hQ)))
  nlinarith [weighted_sum_nonneg_graded_ideal_witt_constructions (p := p) (ω := (1 : Fin 2 → ℝ)) (fun _ => zero_le_one) I]

end submodule_derivative_comparison

end witt_vector_algebra_map

open witt_vector_algebra_map in
theorem trunc_ge : witt_vector_algebra_map := by
  intro p _ K _ r m k ρ j₀ c' P x w D' Λ Γ hP hD' hΛ hΓ hx hw
  rw [truncated_binomial_matrix x _ P (subset_refl _), restricted_evaluation_sum,
    ← Finset.sum_filter_add_sum_filter_not _ (fun I => degree_2 p 1 I < 1), add_sub_cancel_left]
  refine Submodule.sum_mem _ fun I hI => ?_
  have h1 : 1 ≤ degree_2 p 1 I := not_lt.1 (Finset.mem_filter.1 hI).2
  by_cases hID : degree_2 p 1 I ≤ D'
  · exact generator_scaled_in_set hΛ hΓ hw I h1 hID hD'
      (ev_general_bound (fun _ => rfl) hΛ x (fun v => hx v.1.1 v.1.2 (Nat.lt_succ_iff.1 v.2)) (derivative_mem_valuation_set_graded_ideal_witt_constructions_2 I hP))
  · have house_zero_eq_zero_house_function_and_theta_polynomials : D p K I P = 0 := by
      refine MvPolynomial.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun a ha => ?_)
      have h : degree_2 p 1 a ≤ D' - degree_2 p 1 I := derivative_mem_valuation_set_graded_ideal_witt_constructions_2 I hP ha
      rw [not_le] at hID
      linarith [weighted_sum_nonneg_graded_ideal_witt_constructions (p := p) (ω := (1 : Fin 2 → ℝ)) (fun _ => zero_le_one) a]
    rw [house_zero_eq_zero_house_function_and_theta_polynomials, map_zero, zero_mul]
    exact zero_mem _

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.polynomial_data_structure

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski
open bounded_height_framework.height_bound_framework (evaluation_submodule_height_bound_framework_4)
open bounded_height_framework.height_bound_framework.polynomial_data_structure (restricted_evaluation_sum twisted_gl_map witt_p_weight)

theorem main_theorem_implies_result (hF : witt_divisibility_prop) : divisibility_by_power_of_variable := by
  intro p _ K _ r m θ e g P y L U E' N hP hN hLU
  have key : ∀ I ∈ (frobenius_composition p (const_fin_fun 2 (m + 1)) K P).support.filter (fun I => degree_2 p 1 I < 1),
      ∃ R : computable_with_exp_bound K (ring_dim r m), ev K (const_fin_fun 2 (m + 1))
        ![L, WittVector.map C θ * L + teichm_ller_lift p (ring_dim r m) K y ^ e * U] (D p K I P) =
            variable_to_witt p K r m y ^ N * R := by
    intro I hI
    have hlt := (Finset.mem_filter.1 hI).2
    have h0 : 0 ≤ degree_2 p 1 I := weighted_sum_nonneg_graded_ideal_witt_constructions (p := p) (fun _ => zero_le_one) I
    refine hF p K r m θ e g P I y L U N hP ?_ hLU
    have : ((e : ℝ) + m + 1) * degree_2 p 1 I ≤ (e + m + 1) := by
      have : (0 : ℝ) ≤ e + m + 1 := by positivity
      nlinarith
    linarith
  choose R hR using key
  classical
  refine ⟨∑ I ∈ (frobenius_composition p (const_fin_fun 2 (m + 1)) K P).support.filter (fun I => degree_2 p 1 I < 1),
    (if hI : I ∈ (frobenius_composition p (const_fin_fun 2 (m + 1)) K P).support.filter
        (fun I => degree_2 p 1 I < 1) then R I hI else 0) *
      ev K (const_fin_fun 2 (m + 1)) E' (monomial I 1), ?_⟩
  rw [restricted_evaluation_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hI => ?_
  simp only [hI, ↓reduceDIte]
  rw [hR I hI, mul_assoc]

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.polynomial_data_structure

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski
open bounded_height_framework.height_bound_framework (witt_vector_pair_construction evaluation_submodule_height_bound_framework_4)

namespace witt_divisibility_prop

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

theorem nested_evaluation_linearity_identity (θ : WittVector p K) (e : ℕ) (y : move_type r)
    (L U : WittVector p (computable_with_exp_bound K (ring_dim r m)))
    (Q : computable_with_exp_bound K (const_fin_fun 2 (m + 1))) :
    ev K (const_fin_fun 3 (m + 1)) ![L, teichm_ller_lift p (ring_dim r m) K y, U]
        (ev K (const_fin_fun 2 (m + 1)) (witt_vector_pair_construction p K m θ e) Q) =
      ev K (const_fin_fun 2 (m + 1)) ![L, WittVector.map C θ * L + teichm_ller_lift p (ring_dim r m) K y ^ e * U] Q := by
  set φ := ev K (const_fin_fun 3 (m + 1)) ![L, teichm_ller_lift p (ring_dim r m) K y, U]
  have h : ∀ l, WittVector.truncate (m + 1)
      (WittVector.map (φ : computable_with_exp_bound K (const_fin_fun 3 (m + 1)) →+* computable_with_exp_bound K (ring_dim r m))
      (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K l)) = WittVector.truncate (m + 1)
          (![L, teichm_ller_lift p (ring_dim r m) K y, U] l) :=
    fun l => truncate_n_map_ghostComp_eq (dep := const_fin_fun 3 (m + 1)) _ l
  have hC : WittVector.map (φ : computable_with_exp_bound K (const_fin_fun 3 (m + 1)) →+* computable_with_exp_bound K (ring_dim r m)) (WittVector.map C θ) =
      WittVector.map C θ := by
    ext j
    simp [WittVector.map_coeff, φ, ev]
  rw [ev_map_commute]
  refine DFunLike.congr_fun (ev_congr_of_coeff_eq fun l => ?_) Q
  fin_cases l
  · simpa [witt_vector_pair_construction, tree_lift_data.map] using h 0
  · have h0 : WittVector.truncate (m + 1)
        (WittVector.map (φ : computable_with_exp_bound K (const_fin_fun 3 (m + 1)) →+* computable_with_exp_bound K (ring_dim r m))
        (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 0)) = WittVector.truncate (m + 1) L := h 0
    have h1 : WittVector.truncate (m + 1)
        (WittVector.map (φ : computable_with_exp_bound K (const_fin_fun 3 (m + 1)) →+* computable_with_exp_bound K (ring_dim r m))
        (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 1)) = WittVector.truncate (m + 1) (teichm_ller_lift p (ring_dim r m) K y) := h 1
    have h2 : WittVector.truncate (m + 1)
        (WittVector.map (φ : computable_with_exp_bound K (const_fin_fun 3 (m + 1)) →+* computable_with_exp_bound K (ring_dim r m))
        (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 2)) = WittVector.truncate (m + 1) U := h 2
    show WittVector.truncate (m + 1) (WittVector.map (φ : computable_with_exp_bound K (const_fin_fun 3 (m + 1)) →+* computable_with_exp_bound K (ring_dim r m))
        (WittVector.map C θ * teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 0 +
          teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 1 ^ e * teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 2)) =
      WittVector.truncate (m + 1) (WittVector.map C θ * L + teichm_ller_lift p (ring_dim r m) K y ^ e * U)
    simp only [map_add, map_mul, map_pow, hC, h0, h1, h2]

theorem divisibility_of_evaluated_expression (y : move_type r) (L U : WittVector p (computable_with_exp_bound K (ring_dim r m))) {N : ℕ} {s : ℝ}
    {Q : computable_with_exp_bound K (const_fin_fun 3 (m + 1))} (hQ : Q ∈ support_growth_submodule p K m s) (hs : (N : ℝ) ≤ s) :
    variable_to_witt p K r m y ^ N ∣ ev K (const_fin_fun 3 (m + 1)) ![L, teichm_ller_lift p (ring_dim r m) K y, U] Q := by
  have hb : variable_to_witt p K r m y ^ N = (teichm_ller_lift p (ring_dim r m) K y).coeff 0 ^ (p ^ m * N) := by
    rw [variable_to_witt, map_stab, aeval_X, pow_mul]
    rfl
  rw [hb, ← Q.support_sum_monomial_coeff, map_sum]
  refine Finset.dvd_sum fun a ha => ?_
  have hN : p ^ m * N ≤ a (canonical_index_one_zero m) := by
    have h : s ≤ (a (canonical_index_one_zero m) : ℝ) / (p : ℝ) ^ m := (mem_restrictSupport_iff K).1 hQ ha
    have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
    have h' : (N : ℝ) * (p : ℝ) ^ m ≤ a (canonical_index_one_zero m) := (le_div_iff₀ hp).1 (hs.trans h)
    rw [mul_comm]
    exact_mod_cast h'
  rw [ev, aeval_monomial]
  refine Dvd.dvd.mul_left ((pow_dvd_pow _ hN).trans ?_) _
  by_cases h0 : a (canonical_index_one_zero m) = 0
  · simp [h0]
  · exact Finset.dvd_prod_of_mem (fun v =>
        ((![L, teichm_ller_lift p (ring_dim r m) K y, U] v.1.1).coeff v.1.2) ^ a v)
      (Finsupp.mem_support_iff.2 h0)

end witt_divisibility_prop

theorem trivial_witt_vector_decomposition : witt_divisibility_prop := by
  intro p _ K _ r m θ e g P I y L U N hP hN _
  have hQ : ev K _ (witt_vector_pair_construction p K m θ e) (D p K I P) ∈ support_growth_submodule p K m (g - (e + m + 1) * degree_2 p 1 I) :=
    (Submodule.mem_iInf _).1 hP I
  obtain ⟨R, hR⟩ := witt_divisibility_prop.divisibility_of_evaluated_expression y L U hQ hN
  exact ⟨R, by rw [← witt_divisibility_prop.nested_evaluation_linearity_identity, hR]⟩

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.polynomial_data_structure

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski

namespace frobenius_power_monomial_lift

theorem monomial_divides_iff_support_le {σ K : Type} [Field K] (s : σ →₀ ℕ) (Q : MvPolynomial σ K) :
    monomial s (1 : K) ∣ Q ↔ ∀ a ∈ Q.support, s ≤ a := by
  rw [← Ideal.mem_span_singleton, ← Set.image_singleton (f := fun s => monomial s (1 : K)),
    mem_ideal_span_monomial_image_iff_dvd]
  refine forall₂_congr fun a ha => ?_
  simp only [Set.mem_singleton_iff, exists_eq_left, monomial_dvd_monomial, one_dvd, and_true]
  exact or_iff_right (mem_support_iff.1 ha)

def lift_to_extended (r m : ℕ) (y : move_type r) : tree_node_tree_pullback_submodule (ring_dim r m) := ⟨(y, 0), Nat.succ_pos m⟩

theorem eq_X_pow_variable_to_witt_power_monomial (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : move_type r) :
    variable_to_witt p K r m y = X (lift_to_extended r m y) ^ p ^ m := by
  simp only [variable_to_witt, map_stab, aeval_X, teichm_ller_lift, WittVector.coeff_mk, lift_to_extended, ring_dim, Nat.add_sub_cancel,
    Nat.succ_pos, ↓reduceDIte]

end frobenius_power_monomial_lift

open frobenius_power_monomial_lift in
theorem coprime_factorization_descent_witt_vector_decomposition : frobenius_power_monomial_lift := by
  intro p _ K _ r m n y N Q hy hQ
  have boolean_component_weight : Function.Injective fun j => lift_to_extended r m (y j) := fun i j h =>
    hy (congrArg (fun v : tree_node_tree_pullback_submodule (ring_dim r m) => v.1.1) h)
  have house_pow_le_pow_house : ∀ j, variable_to_witt p K r m (y j) ^ N j =
      monomial (Finsupp.single (lift_to_extended r m (y j)) (p ^ m * N j)) 1 := by
    intro j
    rw [eq_X_pow_variable_to_witt_power_monomial, ← pow_mul, X_pow_eq_monomial]
  have H_product_rule : (∏ j, variable_to_witt p K r m (y j) ^ N j) =
      monomial (∑ j, Finsupp.single (lift_to_extended r m (y j)) (p ^ m * N j)) 1 := by
    simp only [house_pow_le_pow_house, monomial_sum_one]
  rw [← dvd_iff_exists_eq_mul_right, H_product_rule, monomial_divides_iff_support_le]
  intro a ha u
  rw [Finsupp.finsetSum_apply]
  by_cases hu : ∃ j, lift_to_extended r m (y j) = u
  · obtain ⟨j, rfl⟩ := hu
    rw [Finset.sum_eq_single j (fun i _ hij => Finsupp.single_eq_of_ne (fun h => hij (boolean_component_weight h.symm)))
      (fun h => absurd (Finset.mem_univ j) h), Finsupp.single_eq_same]
    have hj := hQ j
    rw [← dvd_iff_exists_eq_mul_right, house_pow_le_pow_house, monomial_divides_iff_support_le] at hj
    simpa using hj a ha (lift_to_extended r m (y j))
  · simp only [not_exists] at hu
    rw [Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne (Ne.symm (hu i))]
    exact Nat.zero_le _

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.polynomial_data_structure

end
