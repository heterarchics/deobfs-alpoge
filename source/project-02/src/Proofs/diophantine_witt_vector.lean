import Proofs.witt_vector_submodule

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField hilbert_nullstellensatz_core
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)
open height_bound_monomial_system

def over_statement : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (x : configuration_type_transcendence_size_parameter_2 ι Unit s k),
  rules_have_short_pl (main_structure_instance_transcendence_size_parameter ι κ Unit n s k x)

def evaluation_log_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι] (k Q B : ℕ) (J : ℝ)
    (ρ : MvPolynomial ι (𝓞 F)) (x : ι → ℕ), Fintype.card ι ≤ k → 0 < Q → (∀ m, x m ≤ B) → bounded_polynomial_condition_algebraic_number_theory_minkowski_2 k Q J ρ →
  log_house (eval (fun m => (x m : 𝓞 F)) ρ) ≤ J / Q + (k + 1) * Real.log ((B + 2) * (k + 1))

def height_integer_embedding : Prop := evaluation_log_bound → parameter_growth_conditions → ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι]
    [Fintype κ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (Q : ℕ) (J : ℝ) (pl : ℕ → ι) (w : ℕ → 𝓞 F) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F) (q : ℕ)
    (y : ι → 𝓞 F) (e : ι → ℕ) (ρ : κ → MvPolynomial ι (𝓞 F)) (x : configuration_type_transcendence_size_parameter_2 ι Unit s k),
    (((Q + 1) * tower_height k : ℕ) : ℝ) ≤ J → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ w j ∣ M ∧ cone_height (w j) ≤ J / 4) →
    (∀ l, e l * Real.log q ≤ τ l * J ∧ (((Q + 1) * tower_height k : ℕ) : ℝ) * (log_house (y l) - e l * Real.log q) ≤ J) →
    (∀ i, bounded_polynomial_condition_algebraic_number_theory_minkowski_2 k ((Q + 1) * tower_height k) J (ρ i)) → (∀ j < s, y (pl j) = w j) → valid_assignment_conditions x (fun j _ => g j) τ γ →
    diophantine_approximation_data_algebraic_number_theory_minkowski (main_structure_instance_transcendence_size_parameter ι κ Unit n s k x) Q J q M (truncated_oval_component (s := s) (k := k) n y ρ pl)
      (truncated_exponent_component (s := s) (k := k) n e pl)

def witt_vector_frobenius_scalar : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ)
    (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* witt_vector_over_Zp p) (q : ℕ) (pl : ℕ → ι) (y : ι → 𝓞 F) (e : ι → ℕ)
    (ρ : κ → MvPolynomial ι (𝓞 F)) (z : ι → witt_vector_over_Zp p),
  q.Prime → p ≠ q → (∀ i, aeval (fun l => (y l : F) / (q : F) ^ e l) (ρ i) = 0) →
  (∀ l, (q : witt_vector_over_Zp p) ^ e l * z l = σ (y l)) →
  (∀ v l, (q : witt_vector_over_Zp p) ^ truncated_exponent_component (s := s) (k := k) n e pl v l *
      dual_truncated_witt_component (s := s) (k := k) n z (fun c => MvPolynomial.map σ (ρ c)) pl v l =
      (⇑(WittVector.frobenius (p := p) (R := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))^[n - node_weight_hilbert_nullstellensatz_core ι κ Unit n s l]
        (σ (truncated_oval_component (s := s) (k := k) n y ρ pl v l))) ∧
  ∀ c, eval z (MvPolynomial.map σ (ρ c)) = 0

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds
