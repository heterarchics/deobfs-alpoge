module
public import Proofs.height_data_rules
public import Proofs.abc_bounded_height_conjecture
public import Proofs.homogeneous_polynomial_existence
public import Proofs.prime_factorization_bounds

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_monomial_system
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField
open entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds (ex)

abbrev Lt_relation (r : ℕ) : Type := Fin 11 ⊕ Fin 3 ⊕ Fin 3 × Fin (r ^ 2 + 1)
namespace Lt_relation
variable {r : ℕ}
abbrev symbol_over_lambda : Lt_relation r := .inl 0
abbrev diff_eighth_powers : Lt_relation r := .inl 1
abbrev index_two : Lt_relation r := .inl 2
abbrev index_three : Lt_relation r := .inl 3
abbrev a : Lt_relation r := .inl 4
abbrev b : Lt_relation r := .inl 5
abbrev c : Lt_relation r := .inl 6
abbrev m : Lt_relation r := .inl 7
abbrev s : Lt_relation r := .inl 8
abbrev t : Lt_relation r := .inl 9
abbrev teichmuller_product : Lt_relation r := .inl 10
abbrev q (i : Fin 3) : Lt_relation r := .inr (.inl i)
abbrev u (v : Fin 3) (j : Fin (r ^ 2 + 1)) : Lt_relation r := .inr (.inr (v, j))
end Lt_relation

def power_2 (r : ℕ) (v : Fin 3) : MvPolynomial (Lt_relation r) ℤ := ∏ j, X (Lt_relation.u v j) ^ ex r j
def defect_term (r : ℕ) : MvPolynomial (Lt_relation r) ℤ := ∏ v, ∏ j, X (Lt_relation.u v j) ^ (ex r j - 1)
def rel (r : ℕ) : Fin 7 → MvPolynomial (Lt_relation r) ℤ :=
  ![X Lt_relation.index_two - power_2 r 0 * (power_2 r 2 * X (Lt_relation.q 1) + X Lt_relation.diff_eighth_powers ^ r * power_2 r 1 * X (Lt_relation.q 2)),
    X Lt_relation.index_three - power_2 r 1 * (power_2 r 2 * X (Lt_relation.q 0) - X Lt_relation.symbol_over_lambda ^ r * power_2 r 0 * X (Lt_relation.q 2)),
    X Lt_relation.a - X Lt_relation.symbol_over_lambda ^ r * X Lt_relation.index_two,
    X Lt_relation.b - X Lt_relation.diff_eighth_powers ^ r * X Lt_relation.index_three,
    X Lt_relation.c - (X Lt_relation.a + X Lt_relation.b),
    X Lt_relation.m - (X Lt_relation.s * X Lt_relation.b + X Lt_relation.t * X Lt_relation.a),
    X Lt_relation.teichmuller_product - defect_term r]
def index_to_variable (r : ℕ) : ℕ → Lt_relation r
  | 0 => Lt_relation.teichmuller_product
  | _ + 1 => Lt_relation.c

def spectral_decomposition_core (m : ℕ) : ℕ := 8 * (m + 1) ^ 2
def mem_gauss_valuation_set (d κ j : ℕ) : ℕ := (8 * d) ^ j * (κ + 1)
def neg_u_ratio (d s l m κ : ℕ) : ℕ → ℕ
  | 0 => spectral_decomposition_core m * (l - (2 * s + 1))
  | j + 1 => mem_gauss_valuation_set d κ (j + 1)
def weight_function_sum_of_ratios (d r s l m κ : ℕ) (τ : Lt_relation r → ℝ) : ℕ → ℝ
  | 0 => d * spectral_decomposition_core m * ((τ Lt_relation.index_two + τ Lt_relation.index_three) * (l + s) + (τ Lt_relation.symbol_over_lambda + τ Lt_relation.diff_eighth_powers) * (l + 2 * s * r))
  | j + 1 => d * κ * max (τ Lt_relation.a) (max (τ Lt_relation.b) (τ Lt_relation.c)) +
      ((d - 1) * τ Lt_relation.c + τ Lt_relation.m) * ∑ i ∈ Finset.range (j + 1), (mem_gauss_valuation_set d κ (i + 1) : ℝ)
def threshold_k (d r s l m κ : ℕ) : ℕ := 100 * d * r ^ 4 * (spectral_decomposition_core m * (l + s + 1) + mem_gauss_valuation_set d κ (d + 1))

def existence_property_height_bound_monomial_system (s l m κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p] (r : ℕ), r < p → κ < p →
    ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
      map_stab p _ K h ∈ span_product_submodule p K m r l (8 * (m + 1) ^ 2 : ℕ) s δ

def null_submodule_family (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m k : ℕ) (τ : Lt_relation r → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ) :
    ℕ → Submodule K (computable_with_exp_bound K fun _ : Lt_relation r × Fin d => m + 1) :=
  null (κ := Fin 7 × Fin d) (φ := Unit) p K (m + 1) k
    (fun x => aeval (fun y => teichm_ller_lift p (fun _ : Lt_relation r × Fin d => m + 1) K (y, x.2)) (rel r x.1)) (fun x => τ x.1) γ
    fun j _ => (∏ i, map_stab p _ K (X (index_to_variable r j, i))) ^ g j

def main_theorem_statement_height_bound_monomial_system_2 : Prop :=
  ∀ s l m κ d r k : ℕ, existence_property_height_bound_monomial_system s l m κ → 1 ≤ d → 2 ≤ r → 2 * s + 1 ≤ l → threshold_k d r s l m κ ≤ k →
    ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ τ : Lt_relation r → ℝ, (∀ x, 0 ≤ τ x) → ∃ e e' : Fin d → ℕ,
      map_stab p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (∏ i, X (Lt_relation.c, i) ^ e i * X (Lt_relation.m, i) ^ e' i) ∈
        null_submodule_family p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r m k τ (weight_function_sum_of_ratios d r s l m κ τ) (neg_u_ratio d s l m κ) (d + 1)

section Field
variable {F : Type} [Field F] [NumberField F]
def log_house (x : 𝓞 F) : ℝ := Real.log (max 1 (house (x : F)))
def discr_log_bound_height_bound_monomial_system (F : Type) [Field F] [NumberField F] : ℝ := 1 + Real.log |(discr F : ℝ)|

structure solution_constraints (d r : ℕ) (δ h o : ℝ) (z : Lt_relation r → 𝓞 F) : Prop where
  rel : ∀ i, aeval z (rel r i) = 0
  ne : z Lt_relation.c ≠ 0 ∧ z Lt_relation.m ≠ 0
  all : ∀ x, log_house (z x) ≤ 10 * d * h
  sigma_tendsto_at_top : ∀ x ∈ ({Lt_relation.index_two, Lt_relation.index_three, Lt_relation.a, Lt_relation.b, Lt_relation.c} : Set (Lt_relation r)), log_house (z x) ≤ h + o
  unit : log_house (z Lt_relation.symbol_over_lambda) ≤ h / r + o ∧ log_house (z Lt_relation.diff_eighth_powers) ≤ h / r + o
  small : log_house (z Lt_relation.m) ≤ o
  implies_E : d * (h - o) ≤ negation_vector (Algebra.norm ℤ (z Lt_relation.c))
  lo : d * (log_house (z Lt_relation.index_two) + log_house (z Lt_relation.index_three) + h * (δ - 6 / r) - o) ≤ negation_vector (Algebra.norm ℤ (z Lt_relation.teichmuller_product))
  hi : negation_vector (Algebra.norm ℤ (z Lt_relation.teichmuller_product)) ≤ 10 * d * h
end Field

def number_field_generator_property (cF : ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d r : ℕ), Module.finrank ℚ F = d → 2 ≤ r →
    ∀ (δ : ℝ) (x : F), 0 < δ → δ ≤ 1 → x ≠ 0 → x ≠ 1 → diophantine_approximation_height_bounds.normalized_varying_places_height x ≤ (1 - δ) * diophantine_approximation_height_bounds.ht x →
      cF d r * discr_log_bound_height_bound_monomial_system F ≤ diophantine_approximation_height_bounds.ht x →
      ∃ (h : ℝ) (z : Lt_relation r → 𝓞 F), diophantine_approximation_height_bounds.ht x ≤ h ∧ solution_constraints d r (δ / 2 ^ (d + 2)) h (cF d r * discr_log_bound_height_bound_monomial_system F) z

def rank_bound_height_bound_monomial_system (d t : ℕ) : ℕ := 22 * (t + 2) * 2 ^ (d + 2)
def lam_cast_eq (s d t : ℕ) : ℕ := 40 * (s + 1) * (t + 2) * 2 ^ (d + 2)
def linear_factor_bound_expression_positivity (cF : ℕ → ℕ → ℕ) (d t J₀ Q : ℕ) : ℕ := rank_bound_height_bound_monomial_system d t * cF d (rank_bound_height_bound_monomial_system d t) + J₀ + Q + 1

def field_structure_main_convergence : Prop :=
  ∀ (cF : ℕ → ℕ → ℕ), number_field_generator_property cF → main_theorem_statement_height_bound_monomial_system_2 → ∀ s m κ d t J₀ Q : ℕ, 1 ≤ d → existence_property_height_bound_monomial_system s (lam_cast_eq s d t) m κ →
    number_field_smoothness d (Lt_relation (rank_bound_height_bound_monomial_system d t)) (Fin 7) (m + 1) (d + 1) (threshold_k d (rank_bound_height_bound_monomial_system d t) s (lam_cast_eq s d t) m κ) J₀ Q →
    diophantine_approximation_height_bounds.extended_graph_type d (1 / (t + 1)) (linear_factor_bound_expression_positivity cF d t J₀ Q)

end bounded_height_framework.height_bound_monomial_system
