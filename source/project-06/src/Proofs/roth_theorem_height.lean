import Proofs.hensel_lift_interpolation
import Proofs.minpoly_height_transfer
import Proofs.germ_inductive_height
import Proofs.roth_theorem_height_bound
import Proofs.roth_height_bound_3

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem
open MvPolynomial NumberField Module Matrix Height bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.algebraic_independence_bounding
open bounded_height_framework.height_bound_implications.algebraic_height_bounds_4 (choice_admissibility)
open diophantine_approximation_height_bounds (sub_fin_succ)
open Fintype (card)

def bounded_height_condition_height_bound_roth_theorem {F σ ι : Type} [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] (x : ι → F) (V : σ → ι → F) (c : ℝ) :
    Prop := ∀ (a : InfinitePlace F → σ → ι) (b : FinitePlace F → σ → ι), (∀ w, cauchy_determinant x V (a w) ≠ 0) →
  (∀ w, cauchy_determinant x V (b w) ≠ 0) → height_sum_diophantine_approximation_framework_2_2 (cauchy_determinant x V) (fun I s => x (I s)) a b ≤ Real.log |(discr F : ℝ)| + c

def valid_polynomial_system (a β : ℕ) {F σ : Type} [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] {r : ℕ}
    (R : Fin r → MvPolynomial (Option σ) ℤ) (x : σ ⊕ Fin r → F) (V : σ → σ ⊕ Fin r → F) : Prop :=
  card σ + finrank ℚ F ≤ a ∧ r ≤ 2 ^ β ∧ (∀ l, main_estimates_and_descent (2 ^ β) (R l)) ∧ (∀ l, x l ≠ 0) ∧ trivial_square_zero_spec (rename_option_to_sum R) x V

def minpoly_coefficient {F σ ν : Type} [Field F] [NumberField F] (x : σ ⊕ ν → F) (k : σ × Fin (finrank ℚ F)) : ℚ :=
  (minpoly ℚ (x (.inl k.1))).coeff k.2

def exponential_bound_height_bound_roth_theorem (a β : ℕ) : ℕ := 2 ^ ((a + 11) ^ 163 * (β + 1))

def iterate_Q (a β : ℕ) : ℕ := tower_exponent_bound_height_bound_roth_theorem 0 (exponential_bound_height_bound_roth_theorem a β) ^ 4

def depth (a β : ℕ) : ℕ := threshold_power (iterate_Q a β) 9 * wt_sum (a ^ 2 + 1) (iterate_Q a β)

def scaled_depth_bound (a β : ℕ) : ℕ := depth a β ^ (2 * a ^ 2 + 2) * iterate_Q a β

def rational_multiplicative_height_bound : Prop := ∀ (γ : Type) [Fintype γ] (g : ℕ) (P : MvPolynomial γ ℤ) (y : γ → ℚ), main_estimates_and_descent g P →
  logHeight₁ (aeval y P) ≤ g * (1 + ∑ k, logHeight₁ (y k))

def germ_transfer_property : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ ℚ) (𝒢' : Germ F) (ε : 𝒢.structure_embedding 𝒢') (a X L k : ℕ),
  Function.Surjective ε.e → 𝒢.valuation_compatibility_state_machine_expansion a X L k → 𝒢'.valuation_compatibility_state_machine_expansion a X L k

def germ_extension_existence_height_bound_roth_theorem : Prop := ∀ (F σ : Type) [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] (a β a' X L r : ℕ)
  (R : Fin r → MvPolynomial (Option σ) ℤ) (x : σ ⊕ Fin r → F) V (𝒢 : Germ ℚ) (c : σ × Fin (finrank ℚ F) → 𝒢.K),
  valid_polynomial_system a β R x V → exponential_bound_height_bound_roth_theorem a β ≤ a' → 𝒢.s ≤ a' → a' ≤ L → 2 ≤ X →
  (∀ k, 𝒢.constrained_simplex X L (c k) ∧ 𝒢.z.val (c k) = minpoly_coefficient x k) →
    ∃ (𝒢' : Germ F) (ε : 𝒢.structure_embedding 𝒢') (ξ : σ ⊕ Fin r → 𝒢'.K), Function.Surjective ε.e ∧
      𝒢'.lifting_hypotheses (exponential_bound_height_bound_roth_theorem a β) X (L + threshold_power a' 1) ξ ∧ 𝒢'.z.val ∘ ξ = x ∧ (∀ l, aeval ξ (rename_option_to_sum R l) = 0) ∧
        separated_polynomial_existence (exponential_bound_height_bound_roth_theorem a β) (ε.j ∘ c) (Fin.elim0 : Fin 0 → 𝒢'.K) ξ

def derivation_height_bound_height_bound_roth_theorem_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] (𝒢 : Germ F) (ι μ β : Type) [Fintype μ] [Fintype β]
  (n M s : ℕ) (Λ : ℝ) (ξ : ι → 𝒢.K) (f : μ → 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) (y : μ → ℚ) (U : Matrix β μ ℚ)
  (C : Matrix (Fin s) β ℚ), 2 ≤ M → 𝒢.schanuel_constants n M ξ f (Fin.elim0 : Fin 0 → _) u → (∀ l, y l ≠ 0 ∧ 𝒢.z.val (f l) = y l) →
  𝒢.row_at_label u f = U.map Rat.cast → (∀ w i, witt_coefficient_filter_condition w (Real.exp Λ) y ((C * U) i)) →
    ∃ N : ℕ, 0 < N ∧ Real.log N ≤ 4 * n ^ 2 * (finrank ℚ F + 2) * Real.log M ∧
      maximal_valuation_at N (Λ + Real.log M + 1) (𝒢.z.val ∘ ξ) (C.map Rat.cast * 𝒢.row_at_label u ξ)

def germ_implicit_variable_elimination : Prop := ∀ (F σ ν : Type) [Field F] [CharZero F] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (𝒢 : Germ F) (a X L : ℕ) (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (ξ : σ ⊕ ν → 𝒢.K) (V : Matrix σ (σ ⊕ ν) F), 𝒢.valuation_compatibility_state_machine_expansion a X L 3 →
  card σ ≤ a → (∀ l, 𝒢.constrained_simplex X L (ξ l)) → (∀ i, aeval ξ (ρ i) = 0) → trivial_square_zero_spec ρ (𝒢.z.val ∘ ξ) V →
    ∃ (s : ℕ) (e : Fin s ↪ σ) (P : σ → MvPolynomial (Option (Fin s)) ℤ) (A : Matrix (Fin s) (σ ⊕ ν) F)
      (N : Matrix (Fin 𝒢.s) (Fin s) F), AlgebraicIndependent ℚ (ξ ∘ .inl ∘ e) ∧ 𝒢.row_at_label 𝒢.D ξ = N * A ∧ N.rank = s ∧
      A = A.submatrix id .inl * V ∧ A.submatrix id (.inl ∘ e) = 1 ∧ ∀ i ∉ Set.range e,
        let c : Option (Fin s) → σ ⊕ ν := fun o => .inl (o.elim i e)
        let x := 𝒢.z.val ∘ ξ
        choice_admissibility X (size (L + threshold_power a 2)) (P i) ∧ aeval (x ∘ c) (P i) = 0 ∧ aeval (x ∘ c) (pderiv none (P i)) ≠ 0 ∧
          ∀ k, ∑ o, aeval (x ∘ c) (pderiv o (P i)) * A k (c o) = 0

def germ_height_bound_transfer : Prop := ∀ (F σ : Type) [Field F] [NumberField F] [Fintype σ] (a β X L r : ℕ) (J : ℝ)
  (𝒢 : Germ ℚ) (𝒢' : Germ F) (ε : 𝒢.structure_embedding 𝒢') (c : σ × Fin (finrank ℚ F) → 𝒢.K) (ξ : σ ⊕ Fin r → 𝒢'.K),
  card σ + finrank ℚ F ≤ a → 𝒢.germ_log_bound_nonvanishing (iterate_Q a β) X L (depth a β * L) J → (∀ k, 𝒢.T k ∈ Set.range c) →
  (∀ k, 𝒢.constrained_simplex X L (c k) ∧ logHeight₁ (𝒢.z.val (c k)) ≤ 2 * J) → Function.Surjective ε.e →
  𝒢'.lifting_hypotheses (exponential_bound_height_bound_roth_theorem a β) X (L + threshold_power (iterate_Q a β) 1) ξ →
  separated_polynomial_existence (exponential_bound_height_bound_roth_theorem a β) (ε.j ∘ c) (Fin.elim0 : Fin 0 → 𝒢'.K) ξ →
    ∃ e : Matrix (Fin 𝒢'.s) (Fin 𝒢'.s) F, e.det ≠ 0 ∧ ∀ (s : ℕ) (I : Fin s → Fin 𝒢'.s), ∃ N : ℕ,
      0 < N ∧ Real.log N ≤ J / (2 ^ (β + 3) * a ^ 2) ∧
        maximal_valuation_at N (J / (2 ^ (β + 1) * a ^ 2)) (𝒢'.z.val ∘ ξ) (e.submatrix I id * 𝒢'.row_at_label 𝒢'.D ξ)

def germ_dichotomy_with_height : Prop := ∀ (F σ : Type) [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] (a β X L r : ℕ) (J : ℝ)
  (R : Fin r → MvPolynomial (Option σ) ℤ) (x : σ ⊕ Fin r → F) V (𝒢 : Germ ℚ) (c : σ × Fin (finrank ℚ F) → 𝒢.K),
  valid_polynomial_system a β R x V → 𝒢.germ_log_bound_nonvanishing (iterate_Q a β) X L (depth a β * L) J → (∀ k, 𝒢.T k ∈ Set.range c) →
  (∀ k, 𝒢.constrained_simplex X L (c k) ∧ 𝒢.z.val (c k) = minpoly_coefficient x k ∧ logHeight₁ (minpoly_coefficient x k) ≤ 2 * J) →
    has_small_degree_annihilator (2 ^ size (depth a β * L)) (x ∘ .inl) ∨ bounded_height_condition_height_bound_roth_theorem x V (J / 2 ^ β)

def dichotomy_sum_height_bound : Prop := ∀ (F σ : Type) [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] (a β r : ℕ)
  (R : Fin r → MvPolynomial (Option σ) ℤ) (x : σ ⊕ Fin r → F) V, valid_polynomial_system a β R x V →
  (2 ^ size (scaled_depth_bound a β) : ℕ) ≤ ∑ i, logHeight₁ (x (.inl i)) →
    has_small_degree_annihilator (2 ^ size (scaled_depth_bound a β)) (x ∘ .inl) ∨ bounded_height_condition_height_bound_roth_theorem x V ((∑ i, logHeight₁ (x (.inl i))) / 2 ^ β)

def approximation_bound_unconditional : Prop := ∀ (F σ : Type) [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] (a β r : ℕ)
  (R : Fin r → MvPolynomial (Option σ) ℤ) (x : σ ⊕ Fin r → F) V, valid_polynomial_system a β R x V →
    bounded_height_condition_height_bound_roth_theorem x V (exponential_bound_height_bound_roth_theorem a β * (1 + ∑ i, logHeight₁ (x (.inl i))))

def parameter_inequality_for_approximation : Prop := ∀ a β, exponential_bound_height_bound_roth_theorem a β * (1 + 2 ^ size (scaled_depth_bound a β)) ≤ error_schedule_ab a β

def generic_polynomial_substitution : Prop := growth_hierarchy_axioms_number_field_approximation_and_witt_vectors → polynomial_l1_norm_height → (∀ a, jacobian_determinant_valuation_bounds a (tower_growth_function_number_field_approximation_and_witt_vectors a)^[81]) → germ_base_case_and_morphism_compatibility → germ_specialization_extension →
  germ_extension_existence_height_bound_roth_theorem
def padic_norm_log_bounds : Prop := adelic_transcendence_setup.weighted_family.finite_place_evaluation → One.padic_valuation_row_ops → rational_smallness_equivalence → derivation_height_bound_height_bound_roth_theorem_3
def derivation_chain_rule_and_jacobian : Prop := germ_closure_properties_height_bound_roth_theorem_2 → wit_jacobian_composition → germ_implicit_function → germ_implicit_variable_elimination
def derives_height_transfer_from_hypotheses : Prop := germ_closure_properties_height_bound_roth_theorem_2 → germ_base_case_and_morphism_compatibility → growth_function_monotonicity_and_bound_height_bound_roth_theorem_2 → rational_multiplicative_height_bound → germ_transfer_property → germ_linear_independent_polynomials → germ_linear_independence_bound →
  derivation_height_bound_height_bound_roth_theorem_3 → germ_height_bound_transfer
def diophantine_approximation_growth_bounds : Prop := polynomial_l1_norm_height → germ_closure_properties_height_bound_roth_theorem_2 → growth_function_monotonicity_and_bound_height_bound_roth_theorem_2 → germ_transfer_property → germ_extension_existence_height_bound_roth_theorem → germ_height_bound_transfer → germ_implicit_variable_elimination → main_dichotomy_result_height_bound_roth_theorem_2 →
  counting_bound_with_factorization → germ_dichotomy_with_height
def exponential_growth_bounds_3 : Prop := height_bound_framework_2.weighted_family.minpoly_coeff_height_bound_height_bounds_transfer → germ_closure_properties_height_bound_roth_theorem_2 → germ_base_case_and_morphism_compatibility → growth_function_monotonicity_and_bound_height_bound_roth_theorem_2 → rational_point_bound_property → germ_dichotomy_with_height →
  dichotomy_sum_height_bound
def option_polynomial_equiv_lemmas : Prop := growth_hierarchy_axioms_number_field_approximation_and_witt_vectors → polynomial_l1_norm_height → height_bound_algebraic_independence.weighted_height_sum_bound_height_bound_algebraic_independence_2 → induction_scheme_wrapper_number_field_approximation_and_witt_vectors height_bound_from_witness → induction_scheme_wrapper_number_field_approximation_and_witt_vectors unique_witness_height_bound →
  induction_scheme_wrapper_number_field_approximation_and_witt_vectors parametrized_height_bounds.log_height_bounds_2 → approximation_bound_unconditional
def arithmetic_power_inequalities : Prop := growth_function_monotonicity_and_bound_height_bound_roth_theorem_2 → parameter_inequality_for_approximation
def derives_final_conclusion : Prop := dichotomy_sum_height_bound → approximation_bound_unconditional → parameter_inequality_for_approximation → main_height_bound_theorem_height_bound_roth_theorem_3

end bounded_height_framework.V.height_bound_roth_theorem
