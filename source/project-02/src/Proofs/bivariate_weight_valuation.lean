module
public import Proofs.witt_bounded_forms

@[expose] public section

noncomputable section
namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open bounded_height_framework.height_bound_implications.is_fixed (witt_mv_polynomial)

namespace main_structure_prop

variable {ι κ : Type} [Fintype ι] [Fintype κ] {c p : ℕ} [Fact p.Prime] (S : main_structure_prop ι κ c p)
  (K : Type) [Field K]

private def bivariate_monomial {R : Type} [CommRing R] (e i : ℕ) (q : R) : Polynomial (Polynomial R) :=
  Polynomial.C (Polynomial.C q * Polynomial.X ^ i) * Polynomial.X ^ e

private theorem bivariate_monomial_mul {R : Type} [CommRing R] (e i e' i' : ℕ) (q q' : R) :
    bivariate_monomial e i q * bivariate_monomial e' i' q' = bivariate_monomial (e + e') (i + i') (q * q') := by
  simp only [bivariate_monomial, pow_add, map_mul]
  ring

omit [Fact p.Prime] in
private theorem weighted_sum_linear {ν : Type} {dep : ν → ℕ} {ω ω₁ ω₂ : ν → ℝ} (a b : ℝ)
    (h : ∀ l, ω l = a * ω₁ l + b * ω₂ l) (m : grid_index_type dep) :
    degree_2 p ω m = a * degree_2 p ω₁ m + b * degree_2 p ω₂ m := by
  simp only [degree_2, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, h, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by ring

omit [Fact p.Prime] in
private theorem degree_single_point {ν : Type} {dep : ν → ℕ} (ω : ν → ℝ) (v : tree_node_tree_pullback_submodule dep) :
    degree_2 p ω (Finsupp.single v 1) = ω v.1.1 * monomial_weight p v := by
  simp [degree_2, Finsupp.weight_single]

omit [Fact p.Prime] in
private theorem weight_function_zero_is_zero {ν : Type} {dep : ν → ℕ} (m : grid_index_type dep) :
    degree_2 p (0 : ν → ℝ) m = 0 := by
  simp [degree_2, Finsupp.weight_apply]

private theorem valuation_set_monotone_witt_vector_bounded_forms {ν : Type} {dep : ν → ℕ} {ω : ν → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') :
    weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ' :=
  fun _ hQ => mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hQ a ha).trans h

private theorem one_in_valuation_ring {ν : Type} {dep : ν → ℕ} (ω : ν → ℝ) :
    (1 : computable_with_exp_bound K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω 0 := by
  simpa using pow_mem_valuation_set_graded_ideal_witt_constructions_2 (Q := 0) (Submodule.zero_mem (weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω 0)) 0

private def weight_indicator_option : ι ⊕ Option κ → ℝ := Sum.elim 0 fun e => e.elim 0 fun _ => 1

private def weight_indicator_some : ι ⊕ Option κ → ℝ := Sum.elim 0 fun e => e.elim 1 fun _ => 0

variable (p) in
private def polynomial_degree_valuation_condition (τ : ι → ℝ) (ω : ι ⊕ Option κ → ℝ)
    (F : Polynomial (Polynomial (witt_mv_polynomial K 2 ι))) (m : grid_index_type fun _ : ι ⊕ Option κ => 2) : Prop :=
  F = 0 ∨ ∃ (e i : ℕ) (q : witt_mv_polynomial K 2 ι), F = bivariate_monomial e i q ∧
    (e : ℝ) = p * degree_2 p (weight_indicator_option (κ := κ)) m ∧ (i : ℝ) = p * degree_2 p (weight_indicator_some (κ := κ)) m ∧
      q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (degree_2 p ω m)

omit [Fintype ι] [Fintype κ] in
private theorem polynomial_condition_base_case (τ : ι → ℝ) (ω : ι ⊕ Option κ → ℝ) :
    polynomial_degree_valuation_condition p K τ ω 1 0 :=
  Or.inr ⟨0, 0, 1, by simp [bivariate_monomial], by simp [degree_2], by simp [degree_2], by
    simpa [degree_2] using one_in_valuation_ring K τ⟩

omit [Fintype ι] [Fintype κ] in
private theorem polynomial_degree_valuation_condition.mul {τ : ι → ℝ} {ω : ι ⊕ Option κ → ℝ} {F F'} {m m'}
    (h : polynomial_degree_valuation_condition p K τ ω F m) (h' : polynomial_degree_valuation_condition p K τ ω F' m') :
    polynomial_degree_valuation_condition p K τ ω (F * F') (m + m') := by
  rcases h with rfl | ⟨e, i, q, rfl, he, hi, hq⟩
  · exact Or.inl (zero_mul _)
  rcases h' with rfl | ⟨e', i', q', rfl, coroot_commutes_with_other_e, hi', hq'⟩
  · exact Or.inl (mul_zero _)
  refine Or.inr ⟨e + e', i + i', q * q', bivariate_monomial_mul .., ?_, ?_, ?_⟩
  · simp only [degree_2, map_add] at he coroot_commutes_with_other_e ⊢
    push_cast
    rw [he, coroot_commutes_with_other_e]
    ring
  · simp only [degree_2, map_add] at hi hi' ⊢
    push_cast
    rw [hi, hi']
    ring
  · simpa only [degree_2, map_add] using mul_mem_valuation_set_graded_ideal_witt_constructions_2 hq hq'

private theorem polynomial_condition_single_term (τ : ι → ℝ) (t₀ : ℝ)
    (hρ : ∀ b, (def_witt_eval_poly p K (S.ρ b)).coeff 0 ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (c * t₀ / p))
    (v : tree_node_tree_pullback_submodule fun _ : ι ⊕ Option κ => 2) :
    polynomial_degree_valuation_condition p K τ (Sum.elim τ fun e => e.elim 0 fun _ => c * t₀)
      (ev K _ (S.lifted_witt_vector_map K) (X v)) (Finsupp.single v 1) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hj : v.1.2 < 2 := v.2
  rw [ev, aeval_X]
  rcases hl : v.1.1 with l | _ | b
  · refine Or.inr ⟨0, 0, X ⟨(l, v.1.2), hj⟩, ?_, ?_, ?_, ?_⟩
    · simp [lifted_witt_vector_map, bivariate_monomial, teichm_ller_lift, WittVector.map_coeff, Nat.le_of_lt_succ hj]
    · simp [degree_single_point, weight_indicator_option, hl]
    · simp [degree_single_point, weight_indicator_some, hl]
    · refine mem_closed_sublevel_iff.2 fun a ha => ?_
      unfold X at ha
      rw [Finset.mem_singleton.1 (support_monomial_subset ha), degree_single_point]
      simp only [hl, Sum.elim_inl]
      exact (degree_single_point (dep := fun _ : ι => 2) τ ⟨(l, v.1.2), hj⟩).le
  · rcases hj' : v.1.2 with _ | _ | j
    · refine Or.inr ⟨0, 1, 1, ?_, ?_, ?_, ?_⟩
      · simp [lifted_witt_vector_map, bivariate_monomial, WittVector.teichmuller_coeff_zero]
      · simp [degree_single_point, weight_indicator_option, hl]
      · simp only [degree_single_point, weight_indicator_some, monomial_weight, hl, hj']
        field_simp
        simp
      · simpa [degree_single_point, hl] using one_in_valuation_ring K τ
    · refine Or.inl ?_
      simp only [lifted_witt_vector_map]
      exact WittVector.teichmuller_coeff_pos _ _ _ (by omega)
    · omega
  · rcases hj' : v.1.2 with _ | _ | j
    · refine Or.inr ⟨1, 0, (def_witt_eval_poly p K (S.ρ b)).coeff 0, ?_, ?_, ?_, ?_⟩
      · simp only [lifted_witt_vector_map, WittVector.teichmuller_coeff_zero, bivariate_monomial, pow_zero, pow_one,
          mul_one]
        ring
      · simp only [degree_single_point, weight_indicator_option, monomial_weight, hl, hj']
        field_simp
        simp
      · simp [degree_single_point, weight_indicator_some, hl]
      · refine valuation_set_monotone_witt_vector_bounded_forms K (le_of_eq ?_) (hρ b)
        simp [degree_single_point, monomial_weight, hl, hj']
        field_simp
    · refine Or.inl ?_
      simp only [lifted_witt_vector_map]
      exact WittVector.teichmuller_coeff_pos _ _ _ (by omega)
    · omega

private theorem polynomial_condition_monomial (τ : ι → ℝ) (t₀ : ℝ)
    (hρ : ∀ b, (def_witt_eval_poly p K (S.ρ b)).coeff 0 ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (c * t₀ / p))
    (m : grid_index_type fun _ : ι ⊕ Option κ => 2) :
    polynomial_degree_valuation_condition p K τ (Sum.elim τ fun e => e.elim 0 fun _ => c * t₀)
      (ev K _ (S.lifted_witt_vector_map K) (monomial m 1)) m := by
  induction m using Finsupp.induction_linear with
  | zero => simpa using polynomial_condition_base_case K τ _
  | add f g hf hg =>
    rw [← mul_one (1 : K), ← monomial_mul_monomial, map_mul]
    exact hf.mul K hg
  | single v k =>
    rw [← X_pow_eq_monomial, map_pow]
    induction k with
    | zero => simpa using polynomial_condition_base_case K τ _
    | succ k ih =>
      rw [pow_succ, Finsupp.single_add]
      exact ih.mul K (polynomial_condition_single_term S K τ t₀ hρ v)

private theorem reflect_coeff_in_valuation_set (τ : ι → ℝ) (t₀ γ : ℝ) (ht₀ : 0 ≤ t₀)
    (hΔ : (def_witt_eval_poly p K S.Δ).coeff 0 ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (c * t₀ / p))
    (hρ : ∀ b, (def_witt_eval_poly p K (S.ρ b)).coeff 0 ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (c * t₀ / p))
    (m : grid_index_type fun _ : ι ⊕ Option κ => 2)
    (hm₁ : degree_2 p (Sum.elim τ fun e => e.elim 0 fun _ => -(2 * 0 + c * t₀)) m ≤ γ)
    (hm₂ : degree_2 p (Sum.elim (0 : ι → ℝ) fun e => e.elim 1 fun _ => -(2 * 1 + c * 0)) m ≤ 0)
    {j : ℕ} (hj : j < p) :
    Polynomial.eval ((def_witt_eval_poly p K S.Δ).coeff 0) (Polynomial.reflect (2 * p)
      ((ev K _ (S.lifted_witt_vector_map K) (monomial m 1)).coeff j)) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (γ + 4 * c * t₀) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  rcases polynomial_condition_monomial S K τ t₀ hρ m with h | ⟨e, i, q, h, he, hi, hq⟩
  · simp [h]
  rw [h, bivariate_monomial, Polynomial.coeff_C_mul_X_pow]
  split_ifs with poly_subst_rename
  swap
  · simp
  subst poly_subst_rename
  have h_nonneg : (j : ℝ) < p := Nat.cast_lt.2 hj
  have h_additive_property := weighted_sum_linear (p := p) (ω := Sum.elim τ fun e => e.elim 0 fun _ => c * t₀)
    (ω₁ := Sum.elim τ fun e => e.elim 0 fun _ => -(2 * 0 + c * t₀)) (ω₂ := weight_indicator_option (κ := κ))
    1 (2 * c * t₀) (by rintro (l | _ | b) <;> simp [weight_indicator_option]; ring) m
  have h_weighted_sum_linear := weighted_sum_linear (p := p)
    (ω := Sum.elim (0 : ι → ℝ) fun e => e.elim 1 fun _ => -(2 * 1 + c * 0))
    (ω₁ := weight_indicator_some (κ := κ)) (ω₂ := weight_indicator_option (κ := κ)) 1 (-2)
    (by rintro (l | _ | b) <;> simp [weight_indicator_option, weight_indicator_some]) m
  set y := degree_2 p (weight_indicator_option (κ := κ)) m
  have hy1 : y ≤ 1 := by nlinarith
  have hy0 : 0 ≤ y := by nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have h_i_le_2p : i ≤ 2 * p := by exact_mod_cast (show (i : ℝ) ≤ 2 * p by nlinarith)
  rw [Polynomial.reflect_C_mul_X_pow, Polynomial.revAt_le h_i_le_2p, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  refine valuation_set_monotone_witt_vector_bounded_forms K ?_ (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hq (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hΔ (2 * p - i)))
  have hct : (0 : ℝ) ≤ c * t₀ := by positivity
  have hsub : ((2 * p - i : ℕ) : ℝ) * (c * t₀ / p) ≤ 2 * c * t₀ := by
    have h2 : ((2 * p - i : ℕ) : ℝ) ≤ 2 * p := by
      rw [Nat.cast_sub h_i_le_2p]
      push_cast
      linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    calc ((2 * p - i : ℕ) : ℝ) * (c * t₀ / p) ≤ 2 * p * (c * t₀ / p) := by gcongr
      _ = 2 * c * t₀ := by field_simp
  nlinarith

end main_structure_prop

open main_structure_prop

theorem main_result_ball_containment_transcendence_7 : degree_condition := by
  intro hcf theta_series_eq ι κ _ _ c p _ S K _ _ τ t₀ γ ht₀ hτ A hA
  have hΔ := ((hcf p K ι S.Δ).1 c τ t₀ S.total_degree_le_c ht₀ fun l => (hτ l).2).1
  have hρ := fun b => ((hcf p K ι (S.ρ b)).1 c τ t₀ (S.degree_bound_6 b) ht₀ fun l => (hτ l).2).1
  have h₁ := theta_series_eq ι κ c p S K τ t₀ 0 γ ht₀ le_rfl hτ A hA
  have h₂ := theta_series_eq ι κ c p S K 0 0 1 0 le_rfl zero_le_one (fun _ => ⟨le_rfl, le_rfl⟩) A
    (mem_closed_sublevel_iff.2 fun a _ => (weight_function_zero_is_zero a).le)
  rw [frobenius_like_operator, ← support_sum_monomial_coeff (S.shift K A), map_sum]
  refine Submodule.sum_mem _ fun j hj => Finset.sum_induction _
    (fun F : Polynomial (Polynomial (witt_mv_polynomial K 2 ι)) =>
      Polynomial.eval ((def_witt_eval_poly p K S.Δ).coeff 0) (Polynomial.reflect (2 * p) (F.coeff j)) ∈
        weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (γ + 4 * c * t₀))
    (fun F F' hF hF' => by
      rw [Polynomial.coeff_add, Polynomial.reflect_add, Polynomial.eval_add]
      exact add_mem hF hF')
    (by simp) fun m hm => ?_
  have h_nat_degree_bound_3 : monomial m ((S.shift K A).coeff m) = (S.shift K A).coeff m • monomial m 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h_nat_degree_bound_3, map_smul, Polynomial.coeff_smul, Algebra.smul_def, Polynomial.algebraMap_apply,
    Polynomial.reflect_C_mul, Polynomial.eval_mul, Polynomial.eval_C, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (reflect_coeff_in_valuation_set S K τ t₀ γ ht₀ hΔ hρ m
    (mem_closed_sublevel_iff.1 h₁ m hm) (mem_closed_sublevel_iff.1 h₂ m hm) (Finset.mem_range.1 hj))

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding
