import Proofs.indexed_element_weight_transfer
import Proofs.tower_height_recursive_bound
import Proofs.bounded_height_computation

namespace bounded_height_framework.E
open number_field_data
def tower_double_exp_approximation_framework (m : ℕ) : ℕ := 2 ^ 2 ^ (100000 * m + 100000)
def composite_bound_p (D P : ℕ → ℕ) (k : ℕ) : ℕ := P (2 * k * D (20 * k ^ 4))
def scaled_f_bound_defined_via_tower_height (F : ℕ → ℕ) (k : ℕ) : ℕ := (F (hilbert_nullstellensatz_core.tower_height k) + 1) * hilbert_nullstellensatz_core.tower_height k
def squared_polynomial_bound (F : ℕ → ℕ) (k : ℕ) : ℕ := (10 ^ 4 * k ^ 8 * (F (1000 * k ^ 8) + 1)) ^ 2
def triple_composition_bound (D P : ℕ → ℕ) : ℕ → ℕ := squared_polynomial_bound (scaled_f_bound_defined_via_tower_height (composite_bound_p D P))
end bounded_height_framework.E

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions MvPolynomial number_field_data
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula ultrafilter_limit_structure_reduction_valuation_roth)

structure admissible_data_approximation_framework_2 (T : problem_data) (Q : ℕ) (J : ℝ) (q : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ) : Prop where
  zero : y T.o = 0
  adm : ∀ v l, e v l * Real.log q ≤ (T.τ l - 1 / T.k) * J ∧ Q * (iterate_F_R (y v l) - e v l * Real.log q) ≤ J
  small : ∀ v ∈ T.small, e v = 0
  wt : ∀ r ∈ T.rules, ∀ l, r.ω l = T.τ l ∨ r.ω l = 0 ∧ y r.z l = 0
  index_to_variable : ∀ r ∈ T.rules, (∀ f ∈ r.pl, 0 < y r.z f.ϖ ∧ ¬ (q : ℤ) ∣ y r.z f.ϖ ∧
                    2 * iterate_F_R (y r.z f.ϖ) ≤ (T.τ f.ϖ - 1 / T.k) * J) ∧
    r.pl.Pairwise fun f f' => IsCoprime (y r.z f.ϖ) (y r.z f'.ϖ)
def congruence_modulus_condition {α : Type} (q : ℕ) (m : ℤ) (y : α → ℤ) (e : α → ℕ) (y' : α → ℤ) : Prop :=
  ∀ l, (q : ℤ) ^ e l * y' l ≡ y l [ZMOD m]

def prime_extraction_property_approximation_framework (T : problem_data) (J₀ Q : ℕ) : Prop :=
  ∀ J : ℝ, J₀ ≤ J → ∀ M : ℤ, M ≠ 0 → iterate_F_R M ≤ T.k * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, admissible_data_approximation_framework_2 T Q J q y e → ∃ (p : ℕ) (_ : Fact p.Prime) (N : ℝ), ¬ (p : ℤ) ∣ q * M ∧ T.k < p ∧ T.k ≤ N ∧ N ^ 3 ≤ p ∧
      ∀ y', (∀ v, congruence_modulus_condition q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) → T.rule_inequality p N y' fun v l => iterate_F_R (y v l) / J
def uniform_prime_bound_hypothesis (F : ℕ → ℕ) : Prop := ∀ T : problem_data, T.problem_valid → (∀ l, T.τ l ≤ 1) → prime_extraction_property_approximation_framework T (F T.k) (F T.k)

def equidistribution_bound_property_approximation_framework (F : ℕ → ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ), Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ n) →
    Fintype.card ι ≤ k → n ≤ k → ∃ s : ultrafilter_limit_structure_reduction_valuation_roth, s.A ≤ F k ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧ 1 ≤ F k * s.N ∧
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p) (ζ : greedy_basis_inductive W n) (σ : ℝ)
      (E : G.dimension_parameters dep → probabilistic_independence_bounds.product_finite_type → ZMod (p ^ n)) {V : Type} (y : V → ι → ℤ),
      module_map_teichmuller.compatible_shift_sequences ζ (σ ^ 2) → probabilistic_independence_bounds.uniform_random_variable (fun ω α => E α ω) → F k ≤ σ → σ ^ 3 ≤ p →
      1 ≤ F k * G.rel_distance_mod_p_transference_main_2 s ζ E σ ∧ ∀ x x' : boolean_formula (move_type ι V), x.holds_free_lattice_evaluation (move_type.valid_encoding_structure_conditional_midpoint_protocol k) → x'.holds_free_lattice_evaluation (move_type.valid_encoding_structure_conditional_midpoint_protocol k) →
        module_map_teichmuller.unitary_approximation_setup.expression_node_count x + module_map_teichmuller.unitary_approximation_setup.expression_node_count x' ≤ k →
        |valued_lattice.rel (G.eval_mod_p s ζ E σ y x) (G.eval_mod_p s ζ E σ y x') - G.rel_distance_mod_p_transference_main_2 s ζ E σ * height_data_distance p dep (s.N * σ) y x x'| ≤
          1 / k * G.rel_distance_mod_p_transference_main_2 s ζ E σ

def exists_monotone_computable_function_with_property : Prop := ∃ F : ℕ → ℕ, Computable F ∧ Monotone F ∧ equidistribution_bound_property_approximation_framework F

def length_bound_condition (T : problem_data) (len : boolean_formula (move_type T.ι T.V) → boolean_formula (move_type T.ι T.V) → ℝ) (dp : T.V → T.ι → ℝ) (e : ℝ) : Prop :=
  ∀ r ∈ T.rules, ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * len r.S (r.K T.o) ≤
    (r.pl.map fun f => dp r.z f.ϖ * f.g * (len r.S f.P + len r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum + e

def prime_factorization_property_approximation_framework (T : problem_data) (s : ultrafilter_limit_structure_reduction_valuation_roth) (m Q : ℕ) (J : ℝ) : Prop :=
  ∀ M : ℤ, M ≠ 0 → iterate_F_R M ≤ m * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, admissible_data_approximation_framework_2 T Q J q y e → ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p) (ζ : greedy_basis_inductive W T.n) (σ : ℝ)
      (E : G.dimension_parameters T.dep → probabilistic_independence_bounds.product_finite_type → ZMod (p ^ T.n)), ¬ (p : ℤ) ∣ q * M ∧ module_map_teichmuller.compatible_shift_sequences ζ (σ ^ 2) ∧
      probabilistic_independence_bounds.uniform_random_variable (fun ω α => E α ω) ∧ m ≤ σ ∧ σ ^ 3 ≤ p ∧
      ∀ y', (∀ v, congruence_modulus_condition q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) →
        length_bound_condition T (fun x x' => valued_lattice.rel (G.eval_mod_p s ζ E σ y' x) (G.eval_mod_p s ζ E σ y' x')) (fun v l => iterate_F_R (y v l) / J) (1 / m)
def function_satisfies_prime_property (F : ℕ → ℕ) : Prop := ∀ (T : problem_data) (s : ultrafilter_limit_structure_reduction_valuation_roth) (m : ℕ), T.problem_valid →
  (∀ l, T.τ l ≤ 1) → T.k ≤ m →
  s.A ≤ m → s.ε ≤ 1 → s.N ≤ 1 → 1 ≤ m * s.N → ∀ J : ℝ, F m ≤ J → prime_factorization_property_approximation_framework T s m (F m) J
def combined_property_implication : Prop := ∀ D P : ℕ → ℕ, equidistribution_bound_property_approximation_framework D → function_satisfies_prime_property P → uniform_prime_bound_hypothesis (composite_bound_p D P)

def multivariate_polynomial_vanishing_approximation_framework (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (pl : ℕ → φ → ι) (w : ℕ → φ → ℤ) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ), J₀ ≤ J →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 < w j f ∧ w j f ∣ M ∧ iterate_F_R (w j f) ≤ J / 4) ∧
      Pairwise (fun f f' => IsCoprime (w j f) (w j f')) ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * (iterate_F_R (w j f) / J)) →
    M ≠ 0 → iterate_F_R M ≤ k * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ (y : ι → ℤ) (e : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ),
      (∀ l, e l * Real.log q ≤ τ l * J ∧ Q * (iterate_F_R (y l) - e l * Real.log q) ≤ J) →
      (∀ i, height_bound_algebraic_independence k Q J (ρ i) ∧ aeval (fun l => (y l : ℚ) / (q : ℚ) ^ e l) (ρ i) = 0) →
      (∀ j < s, ∀ f, y (pl j f) = w j f) →
      ∃ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ q * M ∧ k < p ∧
        ∀ z, congruence_modulus_condition q ((p : ℤ) ^ n) y e z → hilbert_nullstellensatz_core.modular_vanishing_criterion n s k p z ρ (fun j f => X (pl j f)) g τ γ
def function_satisfies_polynomial_property (F : ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k → multivariate_polynomial_vanishing_approximation_framework ι κ φ n s k (F k) (F k)
def exists_computable_function_with_property : Prop := ∃ F : ℕ → ℕ, Computable F ∧ finite_type_bound_property F
def property_transfer_via_composition_approximation_framework : Prop := ∀ F : ℕ → ℕ, uniform_prime_bound_hypothesis F → function_satisfies_polynomial_property (scaled_f_bound_defined_via_tower_height F)
def diophantine_approximation_main_3 : Prop := ∀ F : ℕ → ℕ, function_satisfies_polynomial_property F → finite_type_bound_property (squared_polynomial_bound F)
def diophantine_approximation_implication : Prop := ∀ n A : ℕ, diophantine_approximation_height_bounds.cone_small_valuation 1 (1 / (n + 1)) A → diophantine_approximation_height_bounds.abc_inequality (1 / (n + 1)) (3 ^ A : ℕ)

theorem main_combination_theorem_approximation_framework {D P : ℕ → ℕ} (hD : equidistribution_bound_property_approximation_framework D) (hP : function_satisfies_prime_property P) (h₁ : combined_property_implication) (h₂ : property_transfer_via_composition_approximation_framework) (h₃ : diophantine_approximation_main_3) :
    finite_type_bound_property (triple_composition_bound D P) := h₃ _ (h₂ _ (h₁ D P hD hP))

def computability_implies_main_result : Prop := ∀ (combined_degree_bound_bounded_height_framework : ℕ → ℕ) (cF : ℕ → ℕ → ℕ), Computable combined_degree_bound_bounded_height_framework → Computable₂ cF → oracle_property combined_degree_bound_bounded_height_framework → height_bound_property_height_bound_monomial_system cF →
  main_theorem_statement_height_bound_monomial_system_2 → field_structure_main_convergence → computable_solution_exists_bounded_height_framework → exists_computable_function_with_property → diophantine_approximation_height_bounds.exists_computable_approximant_two_arg
def result_to_conclusion : Prop := diophantine_approximation_height_bounds.exists_computable_approximant_two_arg → diophantine_approximation_height_bounds.effective_abc_conjecture
def computability_of_combined_function : Prop := Computable tower_double_exp_approximation_framework ∧ ∀ D P : ℕ → ℕ, Computable D → Computable P → Computable (triple_composition_bound D P)
theorem main_result_implies_final (h : diophantine_approximation_height_bounds.exists_computable_approximant_two_arg) : diophantine_approximation_height_bounds.exists_computable_approximant_one_arg :=
  let ⟨A, hA, h⟩ := h
  ⟨_, fun d => A d 0, hA.comp Computable.id (Computable.const 0), fun d => h d 0⟩

end bounded_height_framework.E
