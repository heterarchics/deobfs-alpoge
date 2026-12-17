import Proofs.multivariate_witt_bounds
import Proofs.bounded_poly_evaluation

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial hilbert_nullstellensatz_core

namespace degree_membership_lemma
variable {ι : Type} [Fintype ι] {n : ℕ} {p : ℕ} [Fact p.Prime]

omit [Fintype ι] in
theorem eval2_valuation_bound_nonneg [DecidableEq ι] {T : Finset ι} {m : ℕ} {σ : Type} {u : σ → WittVector p (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n))}
    {γ : ℤ} (hγ : 0 ≤ γ) (hu : ∀ i, valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n T) γ m (u i))
    {P : MvPolynomial σ (witt_vector_over_Zp p)} {e : ℕ} (hP : P.totalDegree ≤ e) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n T) (e * γ) m (eval₂ (WittVector.map C) u P) := by
  classical
  rw [eval₂_eq]
  refine valuation_weight_filtration.coeff_in_filter_scaled.eval_finset_sum_valuation_height_bounds_5 fun a ha => ?_
  have H_product_rule : ∀ s : Finset σ, valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n T)
      (((∑ i ∈ s, a i : ℕ) : ℤ) * γ) m (∏ i ∈ s, u i ^ a i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using valuation_weight_filtration.coeff_in_filter_scaled.one_2
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (((hu i).pow (a i)).mul ih).approx_eq_gamma (by push_cast; ring)
  have hc : valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n T) 0 m (WittVector.map C (P.coeff a)) :=
    fun j _ => by
      rw [WittVector.map_coeff, zero_mul]
      exact valuation_weight_filtration.constant_in_weight_filtration_zero _ _
  refine (hc.mul (H_product_rule a.support)).mono (witt_filtration_valuation_bound.filtration_F_is_monotone (p := p)) ?_
  rw [zero_add]
  have h : ∑ i ∈ a.support, a i ≤ e := (le_totalDegree ha).trans hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hγ

theorem monomial_in_filtration_witt_eval_divisibility_bound {κ : Type} [Fintype κ] (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) {k : ℕ} (hρ : ∀ c, (ρ c).totalDegree ≤ k)
    (hn : 0 < n) (B : grid_index_type (fun _ : κ => n)) :
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : κ => n) (wit_vector_polynomial_eval p n ρ) (monomial B 1) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (k * degree_2 p 1 B) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hu : ∀ l : ι, valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : ι => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1) Finset.univ) 1 m
      (teichm_ller_lift p (fun _ : ι => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) l) := fun l => by
    have h := graded_ideal_coefficient_property (p := p) (dep := fun _ : ι => m + 1) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (n := m + 1)
      Finset.univ l m
    simp only [Finset.mem_univ, ite_true, Nat.sub_self, pow_zero] at h
    exact h
  have hz : ∀ c, valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (fun _ : ι => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1) Finset.univ) ((k : ℕ) : ℤ) m
      (wit_vector_polynomial_eval p (m + 1) ρ c) := fun c => by
    have h := eval2_valuation_bound_nonneg zero_le_one hu (hρ c)
    rw [mul_one] at h
    exact h
  have hA : (monomial B (1 : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (degree_2 p 1 B) := by
    refine mem_closed_sublevel_iff.2 fun a ha => ?_
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  exact witt_filtration_valuation_bound.eval_maps_valuation_set (fun _ => le_rfl) hz hA

end degree_membership_lemma

theorem witt_vector_main_result_witt_vector_submodule_bounds : degree_membership_lemma := by
  intro ι κ _ _ n s k p _ ρ pl hn hk hρ
  constructor
  · intro j _
    have h1 : (X (pl j) : MvPolynomial ι (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).totalDegree ≤ k := by
      rw [totalDegree_X]
      exact hk
    exact maps_into_target_set (frobenius_image_in hn _ h1)
  · intro B
    exact maps_into_target_set (degree_membership_lemma.monomial_in_filtration_witt_eval_divisibility_bound ρ hρ hn B)

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds
