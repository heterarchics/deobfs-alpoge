module
public import Proofs.number_field_p_adic

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.diophantine_approximation_bounds.approximation_teichmuller.witt_vector_teichmuller_main
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework_2.height_bound_implications.ratio_in_submodule bounded_height_framework_2.V.number_field_p_adic_transfer

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ μ : Type} {d : ℕ}

def evaluated_witt_polynomial (den : Fin d → MvPolynomial α (WittVector p K)) (num : Fin d → β → MvPolynomial α (WittVector p K))
    (e : σ → α) (u : α) (a E : ℕ) (mon : μ → σ →₀ ℕ) :
    valuation_ring_structure p ((β ⊕ Bool ⊕ μ × μ) × Fin d) (local_chart_data_theta_series_lie_algebra K n (variable_index_type_number_field_p_adic_transfer α β μ × Fin d)) := fun q =>
  eval₂ (WittVector.map C) (fun l => teichm_ller_lift p (fun _ : variable_index_type_number_field_p_adic_transfer α β μ × Fin d => n) K (l, q.2))
    (constraint_polynomial_system_number_field_p_adic_transfer (den q.2) (num q.2) e u a E mon q.1)

def var_selector (G : ℕ → ℕ) : ℕ → Unit → local_chart_data_theta_series_lie_algebra K n (variable_index_type_number_field_p_adic_transfer α β μ × Fin d) := fun j _ =>
  (∏ i, d_minus p _ K (X (.inr (.inl (if j = 0 then 2 else 3)), i))) ^ (if j = 0 then 1 else G (j - 1))

def iterate_next (k' : ℕ) (den : Fin d → MvPolynomial α (WittVector p K)) (num : Fin d → β → MvPolynomial α (WittVector p K))
    (e : σ → α) (u : α) (a E : ℕ) (mon : μ → σ →₀ ℕ) (τ : variable_index_type_number_field_p_adic_transfer α β μ → ℝ) (γ : ℕ → ℝ) (G : ℕ → ℕ) (j : ℕ) :
    Submodule K (local_chart_data_theta_series_lie_algebra K n (variable_index_type_number_field_p_adic_transfer α β μ × Fin d)) :=
  null (ι := variable_index_type_number_field_p_adic_transfer α β μ × Fin d) (κ := (β ⊕ Bool ⊕ μ × μ) × Fin d) (φ := Unit) p K n k'
    (evaluated_witt_polynomial p K n den num e u a E mon) (fun q => τ q.1) γ (var_selector p K n G) j

def witt_vector_coefficient_power (j : Fin 4) (i : Fin d) : local_chart_data_theta_series_lie_algebra K n (variable_index_type_number_field_p_adic_transfer α β μ × Fin d) :=
  d_minus p _ K (X ((.inr (.inl j) : variable_index_type_number_field_p_adic_transfer α β μ), i))

def denominator_coefficient_power (den : Fin d → MvPolynomial α (WittVector p K)) (i : Fin d) : local_chart_data_theta_series_lie_algebra K n (variable_index_type_number_field_p_adic_transfer α β μ × Fin d) :=
  (eval₂ (WittVector.map C) (fun l => teichm_ller_lift p (fun _ : variable_index_type_number_field_p_adic_transfer α β μ × Fin d => n) K ((.inl (.inl l) : variable_index_type_number_field_p_adic_transfer α β μ), i))
    (den i)).coeff 0 ^ p ^ (n - 1)

def renamed_polynomial_element (e : σ → α) (h : MvPolynomial σ K) (i : Fin d) : local_chart_data_theta_series_lie_algebra K n (variable_index_type_number_field_p_adic_transfer α β μ × Fin d) :=
  d_minus p _ K (rename (fun s => ((.inl (.inl (e s)) : variable_index_type_number_field_p_adic_transfer α β μ), i)) h)

def denominator_product_power (den : Fin d → MvPolynomial α (WittVector p K)) (E : ℕ) : local_chart_data_theta_series_lie_algebra K n (variable_index_type_number_field_p_adic_transfer α β μ × Fin d) :=
  ∏ i, (witt_vector_coefficient_power (β := β) (μ := μ) p K n 1 i * denominator_coefficient_power (β := β) (μ := μ) p K n den i) ^ E

def monomial_expansion_element [Fintype μ] (mon : μ → σ →₀ ℕ) (h : MvPolynomial σ K) (b : μ) (i : Fin d) :
    local_chart_data_theta_series_lie_algebra K n (variable_index_type_number_field_p_adic_transfer α β μ × Fin d) :=
  ∑ j, h.coeff (mon j) • d_minus p _ K (X ((.inr (.inr (.inr (b, j, true))) : variable_index_type_number_field_p_adic_transfer α β μ), i))

def main_test_polynomial [Fintype μ] (den : Fin d → MvPolynomial α (WittVector p K)) (mon : μ → σ →₀ ℕ) (h : Fin d → MvPolynomial σ K)
    (a' E : ℕ) (G : ℕ → ℕ) (b : Fin d → μ) : local_chart_data_theta_series_lie_algebra K n (variable_index_type_number_field_p_adic_transfer α β μ × Fin d) :=
  denominator_product_power (β := β) (μ := μ) p K n den E * ∏ i : Fin d, (monomial_expansion_element (β := β) p K n mon (h i) (b i) i ^ (a' + G i) *
    ∏ i' ∈ Finset.univ.erase i, witt_vector_coefficient_power (β := β) (μ := μ) p K n 3 i' ^ G i)
end

def constant_coeff_power_in_ideal_witt_vector_teichmuller_main_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n k : ℕ) {ι κ : Type}
  (r : valuation_ring_structure p κ (local_chart_data_theta_series_lie_algebra K n ι)) (q : κ), 0 < n → 1 ≤ k → (r q).coeff 0 ^ p ^ (n - 1) ∈ evaluation_submodule_bounded_height_framework p K n k r

def ideal_membership_conditions : Prop := ∀ (p : ℕ) [Fact p.Prime] (K α β σ μ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β]
  [Fintype μ] (n d k a E : ℕ) (den : Fin d → MvPolynomial α (WittVector p K))
  (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (mon : μ → σ →₀ ℕ), 0 < n → 1 ≤ k →
  ∀ i : Fin d,
    witt_vector_coefficient_power (β := β) (μ := μ) p K n 1 i - witt_vector_coefficient_power (β := β) (μ := μ) p K n 0 i * denominator_coefficient_power (β := β) (μ := μ) p K n den i ∈
        evaluation_submodule_bounded_height_framework p K n k (evaluated_witt_polynomial p K n den num e u a E mon) ∧
    witt_vector_coefficient_power (β := β) (μ := μ) p K n 2 i -
        d_minus p _ K (X ((.inl (.inl u) : variable_index_type_number_field_p_adic_transfer α β μ), i)) ^ a * witt_vector_coefficient_power (β := β) (μ := μ) p K n 1 i ^ E ∈
        evaluation_submodule_bounded_height_framework p K n k (evaluated_witt_polynomial p K n den num e u a E mon) ∧
    (∀ b j, d_minus p _ K (X ((.inr (.inr (.inr (b, j, true))) : variable_index_type_number_field_p_adic_transfer α β μ), i)) -
        (d_minus p _ K (X ((.inr (.inr (.inl b)) : variable_index_type_number_field_p_adic_transfer α β μ), i)) *
            renamed_polynomial_element (β := β) (μ := μ) p K n e (monomial (mon j) 1) i +
          witt_vector_coefficient_power (β := β) (μ := μ) p K n 3 i * d_minus p _ K (X ((.inr (.inr (.inr (b, j, false))) : variable_index_type_number_field_p_adic_transfer α β μ), i))) ∈
        evaluation_submodule_bounded_height_framework p K n k (evaluated_witt_polynomial p K n den num e u a E mon)) ∧
    ∀ k₀ ≤ k, (evaluation_submodule_bounded_height_framework p K n k₀ (rel p K n (den i) (num i))).map
        (pull p K n (fun l : α ⊕ β => ((.inl l : variable_index_type_number_field_p_adic_transfer α β μ), i))).toLinearMap ≤
      evaluation_submodule_bounded_height_framework p K n k (evaluated_witt_polynomial p K n den num e u a E mon)

def frobenius_iterate_valuation : Prop := ∀ (d N n k a a' κ E : ℕ), 0 < n → ∃ c₁ : ℕ, ∀ k' ≥ c₁,
  ∀ (p : ℕ) [Fact p.Prime] (K α β σ μ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : Fin d → MvPolynomial α (WittVector p K)) (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α)
    (u : α) (mon : μ → σ →₀ ℕ) (τ : variable_index_type_number_field_p_adic_transfer α β μ → ℝ) (γ' t : ℝ) (γ : ℕ → ℝ) (G : ℕ → ℕ),
    (∀ i, (den i).totalDegree ≤ N) → (∀ l, 0 ≤ τ l ∧ τ l ≤ t) →
    (∀ i, submodule_approximation_condition_number_field_p_adic_transfer_2 p K n (den i) (num i) e u (τ ∘ .inl) γ' a a' κ E k) →
    d * (γ' + E * τ (.inr (.inl 1))) ≤ γ 0 →
    ∃ h : Fin d → MvPolynomial σ K, (∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous κ) ∧
      denominator_product_power (β := β) (μ := μ) p K n den E * ∏ i, renamed_polynomial_element (β := β) (μ := μ) p K n e (h i) i ^ a' ∈
        (iterate_next p K n k' den num e u a E mon τ γ G 1 ⊔ evaluation_submodule_bounded_height_framework p K n k' (evaluated_witt_polynomial p K n den num e u a E mon)) *
          weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 c₁

def witt_valuation_ring_filtration : Prop := ∀ (d N n a' κ E c₁ : ℕ), 0 < n → ∃ c₀ : ℕ, ∀ G : ℕ → ℕ, ∃ k₀ : ℕ, ∀ k' ≥ k₀,
  ∀ (p : ℕ) [Fact p.Prime] (K α β σ μ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : Fin d → MvPolynomial α (WittVector p K)) (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α)
    (u : α) (a : ℕ) (mon : μ → σ →₀ ℕ) (h : Fin d → MvPolynomial σ K) (τ : variable_index_type_number_field_p_adic_transfer α β μ → ℝ) (t s : ℝ) (γ : ℕ → ℝ),
    (∀ i, (den i).totalDegree ≤ N) → Function.Injective mon → (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) →
    (∀ i, (h i).IsHomogeneous κ) → (∀ l, 0 ≤ τ l ∧ τ l ≤ t) → (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) →
    (∀ j < d, c₀ * t + ∑ i ∈ Finset.range (j + 1), ((a' + G i) * s + G i * (d - 1) * τ (.inr (.inl 3))) ≤ γ (j + 1)) →
    denominator_product_power (β := β) (μ := μ) p K n den E * ∏ i, renamed_polynomial_element (β := β) (μ := μ) p K n e (h i) i ^ a' ∈
      (iterate_next p K n k' den num e u a E mon τ γ G 1 ⊔ evaluation_submodule_bounded_height_framework p K n k' (evaluated_witt_polynomial p K n den num e u a E mon)) *
        weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 c₁ →
    ∀ b : Fin d → μ, main_test_polynomial (β := β) p K n den mon h a' E G b ∈ iterate_next p K n k' den num e u a E mon τ γ G (d + 1)

def witt_coeff_zero_evaluation : Prop := ∀ (p : ℕ) [Fact p.Prime] (K α β σ μ : Type) [Field K] [CharP K p] [Fintype μ]
  [DecidableEq μ] (n d κ a' E : ℕ) (den : Fin d → MvPolynomial α (WittVector p K)) (mon : μ → σ →₀ ℕ)
  (h : Fin d → MvPolynomial σ K) (G : ℕ → ℕ) (x : valuation_ring_structure p (variable_index_type_number_field_p_adic_transfer α β μ × Fin d) K), 0 < n →
  Function.Injective mon → (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) → (∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous κ) →
  (∀ i, (x (.inr (.inl 1), i) * eval (fun l => x (.inl (.inl l), i)) (den i) * x (.inr (.inl 3), i) *
    (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))), i)).det).coeff 0 ≠ 0) →
  ∃ b : Fin d → μ, ev K _ x (main_test_polynomial (β := β) p K n den mon h a' E G b) ≠ 0

def main_implication_step1 : Prop := combined_conclusion_height_bound_roth_theorem → constant_coeff_power_in_ideal_witt_vector_teichmuller_main_2 → ideal_membership_conditions
def main_implication_step2_proposition : Prop := combined_conclusion_height_bound_roth_theorem → ideal_membership_conditions → frobenius_iterate_valuation
def main_implication_step3_proposition : Prop := main_iterative_step → ideal_membership_conditions → witt_valuation_ring_filtration

theorem main_theorem_witt_vector_teichmuller_main (h_iteration : constant_coeff_power_in_ideal_witt_vector_teichmuller_main_2) (T_structure_bundle : main_implication_step1) (one : main_implication_step2_proposition)
    (descend : main_implication_step3_proposition) (last : witt_coeff_zero_evaluation) : main_theorem_part_two_number_field_p_adic_transfer := by
  intro iterated_exp_properties_hold reduce_to_single_pivot d N n k a a' κ E hn
  have hb := T_structure_bundle iterated_exp_properties_hold h_iteration
  obtain ⟨c₁, hc₁⟩ := one iterated_exp_properties_hold hb d N n k a a' κ E hn
  obtain ⟨c₀, hc₀⟩ := descend reduce_to_single_pivot hb d N n a' κ E c₁ hn
  refine ⟨c₀, fun G => ?_⟩
  obtain ⟨k₀, hk₀⟩ := hc₀ G
  refine ⟨max k₀ c₁, fun k' hk' p _ K α β σ μ _ _ _ _ _ _ den num e u mon τ γ' t s γ hden h_nat_degree_bound_3 hsurj hτ hs h_forall_b_y h_diag_bound_2
    hγ x hx => ?_⟩
  by_contra kernel_nonzero
  push Not at kernel_nonzero
  obtain ⟨h, hh, hstart⟩ :=
    hc₁ k' (le_of_max_le_right hk') p K α β σ μ den num e u mon τ γ' t γ G hden hτ h_forall_b_y h_diag_bound_2
  obtain ⟨b, hb'⟩ := last p K α β σ μ n d κ a' E den mon h G x hn h_nat_degree_bound_3 hsurj hh kernel_nonzero
  exact hb' (hx _ (hk₀ k' (le_of_max_le_left hk') p K α β σ μ den num e u a mon h τ t s γ hden h_nat_degree_bound_3 hsurj
    (fun i => (hh i).2) hτ hs hγ hstart b))

end bounded_height_framework_2.diophantine_approximation_bounds.approximation_teichmuller.witt_vector_teichmuller_main
