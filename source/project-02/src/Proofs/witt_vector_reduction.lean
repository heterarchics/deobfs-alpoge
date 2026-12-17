import Proofs.tower_exp_approximation
import Proofs.different_kahler_approximation
import Proofs.uniform_height_bounds

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField height_bound_monomial_system
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)

abbrev witt_vector_over_Zp (p : ℕ) [Fact p.Prime] : Type := WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)

def cone_height {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : ℝ := negation_vector (Algebra.norm ℤ x) / Module.finrank ℚ F

def bounded_polynomial_condition_algebraic_number_theory_minkowski_2 {F : Type} [Field F] [NumberField F] {ι : Type} (k Q : ℕ) (J : ℝ) (ρ : MvPolynomial ι (𝓞 F)) : Prop :=
  ρ.totalDegree ≤ k ∧ ∀ a, Q * log_house (ρ.coeff a) ≤ J

def Witt_null_submodule_construction (p : ℕ) [Fact p.Prime] {ι κ : Type} (n k : ℕ) (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) (u : ℕ → ι) (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) : ℕ → Submodule (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => n) :=
  null (φ := Unit) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k
    (fun i => eval₂ (WittVector.map C) (teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (ρ i)) τ γ
    fun j _ => map_stab p _ _ (X (u j)) ^ g j

def Witt_vector_vanishing_condition (p : ℕ) [Fact p.Prime] {ι κ : Type} (n s k : ℕ) (z : ι → witt_vector_over_Zp p) (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p))
    (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  ∀ G ∈ Witt_null_submodule_construction p n k ρ u g τ γ s, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) z G = 0

section Calculus
variable (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (n s k Q : ℕ) (J : ℝ)

def reduction_mod_p_existence_algebraic_number_theory_minkowski (ok : 𝓞 F → Prop) : Prop :=
  ∀ (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F),
    (∀ l, log_house (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) → (∀ i, bounded_polynomial_condition_algebraic_number_theory_minkowski_2 k Q J (ρ i) ∧ eval z (ρ i) = 0) →
    (∀ j < s, g j ≤ k ∧ ok (z (u j)) ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (cone_height (z (u j)) / J)) →
    M ≠ 0 → cone_height M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* witt_vector_over_Zp p), IsUnit (σ M) ∧ k < p ∧
      Witt_vector_vanishing_condition p n s k (fun l => σ (z l)) (fun i => MvPolynomial.map σ (ρ i)) u g τ γ

def nonzero_element_reduction_property : Prop := reduction_mod_p_existence_algebraic_number_theory_minkowski F ι κ n s k Q J fun u => u ≠ 0

def house_bound_reduction_property : Prop := reduction_mod_p_existence_algebraic_number_theory_minkowski F ι κ n s k Q J fun u => ∀ φ : F →+* ℂ, house (u : F) ≤ 3 * ‖φ u‖

def exceptional_prime_exclusion_property : Prop :=
  ∀ (pl : ℕ → ι) (w : ℕ → 𝓞 F) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ w j ∣ M ∧ cone_height (w j) ≤ J / 4 ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (cone_height (w j) / J)) →
    M ≠ 0 → cone_height M ≤ k * J → ∃ q : ℕ, q.Prime ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ (y : ι → 𝓞 F) (e : ι → ℕ) (ρ : κ → MvPolynomial ι (𝓞 F)),
      (∀ l, e l * Real.log q ≤ τ l * J ∧ Q * (log_house (y l) - e l * Real.log q) ≤ J) →
      (∀ i, bounded_polynomial_condition_algebraic_number_theory_minkowski_2 k Q J (ρ i) ∧ aeval (fun l => (y l : F) / (q : F) ^ e l) (ρ i) = 0) →
      (∀ j < s, y (pl j) = w j) →
      ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* witt_vector_over_Zp p), p ≠ q ∧ IsUnit (σ M) ∧ k < p ∧
        ∀ z : ι → witt_vector_over_Zp p, (∀ l, (q : witt_vector_over_Zp p) ^ e l * z l = σ (y l)) →
          Witt_vector_vanishing_condition p n s k z (fun i => MvPolynomial.map σ (ρ i)) pl g τ γ
end Calculus

def uniform_bound_framework (P : ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ], ℕ → ℕ → ℕ → ℕ → ℝ → Prop)
    (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (J : ℝ), Fintype.card ι ≤ k →
    Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k → height_error_bound (B k) F ≤ J → P F ι κ n s k (B k) J

def nonzero_reduction_uniform_bound (B : ℕ → ℕ) : Prop := uniform_bound_framework (fun F _ _ ι κ _ _ => nonzero_element_reduction_property F ι κ) B
def house_bound_uniform_property (B : ℕ → ℕ) : Prop := uniform_bound_framework (fun F _ _ ι κ _ _ => house_bound_reduction_property F ι κ) B
def exceptional_prime_uniform_property (B : ℕ → ℕ) : Prop := uniform_bound_framework (fun F _ _ ι κ _ _ => exceptional_prime_exclusion_property F ι κ) B

section Mirror
variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ) (y : V → ι → witt_vector_over_Zp p)
def teichmuller_lift_algebraic_number_theory_minkowski : move_type ι V → Submodule (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (filtration_dual p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N)
  | .t z T θ => annulus p dep _ N (comap_submodule_graded_ideal_witt_constructions dep _ (y z) (indicator_function_graded_ideal_witt_constructions T) (θ * N))
  | .c ω γ => annulus p dep _ N (weight_lt_submodule_graded_ideal_witt_constructions_2 p dep _ (fun l => (ω l : ℝ)) (γ * N))
def normalized_eval_ratio (x x' : boolean_formula (move_type ι V)) : ℝ :=
  relative_rank_complement (x.eval (teichmuller_lift_algebraic_number_theory_minkowski p dep N y)) (x'.eval (teichmuller_lift_algebraic_number_theory_minkowski p dep N y)) /
    Module.finrank (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (filtration_dual p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N)
end Mirror

section Machine
variable {F : Type} [Field F] [NumberField F] (T : problem_data)

structure diophantine_approximation_data_algebraic_number_theory_minkowski (Q : ℕ) (J : ℝ) (q : ℕ) (M : 𝓞 F) (y : T.V → T.ι → 𝓞 F) (e : T.V → T.ι → ℕ) : Prop where
  zero : y T.o = 0
  adm : ∀ v l, e v l * Real.log q ≤ (T.τ l - 1 / T.k) * J ∧ Q * (log_house (y v l) - e v l * Real.log q) ≤ J
  small : ∀ v ∈ T.small, e v = 0
  wt : ∀ r ∈ T.rules, ∀ l, r.ω l = T.τ l ∨ r.ω l = 0 ∧ y r.z l = 0
  index_to_variable : ∀ r ∈ T.rules, ∀ f ∈ r.pl, y r.z f.ϖ ∣ M ∧ 2 * cone_height (y r.z f.ϖ) ≤ (T.τ f.ϖ - 1 / T.k) * J
  flat : m3_bound_coefficient T.n F ≤ J ∧ (∀ l, m3_bound_coefficient T.n F ≤ T.τ l * J) ∧ (∀ v l, approximation_by_surjective_eval T.n (y v l)) ∧
    ∀ v ∈ T.small, ∀ l, ∃ c : ℤ, y v l = c

variable (F) in
def main_approximation_property_algebraic_number_theory_minkowski_3 (Q : ℕ) (J : ℝ) : Prop :=
  ∀ M : 𝓞 F, M ≠ 0 → cone_height M ≤ T.k * J → ∃ q : ℕ, q.Prime ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, diophantine_approximation_data_algebraic_number_theory_minkowski T Q J q M y e → ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* witt_vector_over_Zp p) (N : ℝ),
      p ≠ q ∧ IsUnit (σ M) ∧ T.k < p ∧ T.k ≤ N ∧ N ^ 3 ≤ p ∧
      ∀ y' : T.V → T.ι → witt_vector_over_Zp p,
        (∀ v l, (q : witt_vector_over_Zp p) ^ e v l * y' v l = (WittVector.frobenius)^[T.n - T.dep l] (σ (y v l))) →
        E.length_bound_condition T (normalized_eval_ratio p T.dep N y') (fun v l => cone_height (y v l) / J) (1 / T.k)
end Machine

def rules_have_short_pl (T : problem_data) : Prop := ∀ r ∈ T.rules, r.pl.length ≤ 1

def diagonal_bound_property (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (T : problem_data) (J : ℝ), T.problem_valid → rules_have_short_pl T → (∀ l, T.τ l ≤ 1) →
    height_error_bound (B T.k) F ≤ J → main_approximation_property_algebraic_number_theory_minkowski_3 F T (B T.k) J

def growth_implies : Prop := ∀ B : ℕ → ℕ, diagonal_bound_property B → exceptional_prime_uniform_property (E.scaled_f_bound_defined_via_tower_height B)
def implies_algebraic_number_theory_minkowski_2 : Prop := ∀ B : ℕ → ℕ, exceptional_prime_uniform_property B → house_bound_uniform_property (E.squared_polynomial_bound B)
end bounded_height_framework.algebraic_number_theory_minkowski

namespace bounded_height_framework.algebraic_number_theory_minkowski
def explicit_growth_bound (B : ℕ → ℕ) (k : ℕ) : ℕ := 100 * k ^ 2 * (B (8 * k ^ 2) + 1)
def implies_final_bound : Prop := ∀ B : ℕ → ℕ, house_bound_uniform_property B → nonzero_reduction_uniform_bound (explicit_growth_bound B)

theorem main_theorem_algebraic_number_theory_minkowski_3 {B : ℕ → ℕ} (hM : diagonal_bound_property B) (h₁ : growth_implies) (h₂ : implies_algebraic_number_theory_minkowski_2) (h₃ : implies_final_bound) :
    nonzero_reduction_uniform_bound (explicit_growth_bound (E.squared_polynomial_bound (E.scaled_f_bound_defined_via_tower_height B))) := h₃ _ (h₂ _ (h₁ _ hM))
end bounded_height_framework.algebraic_number_theory_minkowski
