module
public import Proofs.valuation_height_framework

@[expose] public section

noncomputable section
namespace bounded_height_framework.transcendence_degree_height_bounds
open diophantine_approximation_height_bounds MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.distance_completeness bounded_height_framework.height_bound_valuation_framework
open Fintype (card)

structure closure_properties_transcendence_degree_height_bounds (a : ℕ) (G : ℕ → ℕ) {K : Type} [Field K] [CharZero K] {n : ℕ} (z : Fin n → K) : Prop where
  quot : ∀ (g : ℕ) (ι : Type) [Fintype ι] (w : ι → K) (x : K), card ι ≤ (a + 2) ^ 2 → (∀ l, bounded_dependence_with_constant g z (w l)) →
    bounded_rational_expression g w x → bounded_dependence_with_constant (G g) z x
  base : ∀ (g : ℕ) (ι : Type) [Fintype ι] (y : ι → K) (x : K), AlgebraicIndependent ℚ y → (∀ l, bounded_dependence_with_constant g z (y l)) →
    bounded_dependence_with_constant g z x → IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x → bounded_dependence_with_constant (G g) y x
  det : ∀ (g : ℕ) (M : Matrix (Fin n) (Fin n) K), (∀ i j, bounded_dependence_with_constant g z (M i j)) → bounded_dependence_with_constant (G g) z M.det
  deriv : ∀ (g : ℕ) (D : Derivation ℚ K K) (x : K), (∀ i, bounded_dependence_with_constant g z (D (z i))) → bounded_dependence_with_constant g z x →
    bounded_dependence_with_constant (G g) z (D x)

structure admissible_growth (a : ℕ) (G : ℕ → ℕ) : Prop where
  mono : Monotone G
  sum_elim_reindex : ∀ b, (a + b + 2) ^ 4 ≤ G b
  height_closed_under_ring_ops : has_nat_size.inverse_and_integer_relation_preservation G
  field : ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (z : Fin n → K), IsTranscendenceBasis ℚ z → n ≤ a →
    closure_properties_transcendence_degree_height_bounds a G z
  root : parametrized_height_bounds.log_height_bounds_2 G
  height : height_bound_from_witness G

def matrix_reduction_step (a : ℕ) (G G' : ℕ → ℕ) : Prop := admissible_growth a G ∧ ∀ b, G^[99] b ≤ G' b

def transcendence_basis_extension_property_transcendence_degree_height_bounds (a g : ℕ) {K : Type} [Field K] [CharZero K] {n : ℕ} (z : Fin n → K) : Prop :=
  IsTranscendenceBasis ℚ z ∧ n ≤ a ∧ ∃ s ≤ a, ∃ w : Fin s → K, (∀ l, bounded_dependence_with_constant g z (w l)) ∧ gen w = ⊤

def pair_transcendence_condition (a : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) : Prop :=
  IsTranscendenceBasis ℚ (P.x ∘ T) ∧ P.n ≤ a ∧ P.M + 1 ≤ a

def full_reduction_structure_axioms {M ι : Type} [Field M] [CharZero M] (O : ValuationSubring M) (S : Set M) (ξ : ι → M)
    (R : Subalgebra ℚ M) : Prop :=
  R.FG ∧ (∀ r ∈ R, r ∈ O) ∧ (∀ s ∈ S, s ∈ O → s ∈ R) ∧ ∀ D : Derivation ℚ M M, (∀ j, ∃ c : ℚ, D (ξ j) = c • ξ j) →
    (∀ r ∈ R, IsIntegral R (D r)) ∧ ∀ s ∈ S, IsIntegral R (D s / s)

def triangular_predicate (s : ℕ) {M : Type} [Field M] {n : ℕ} (t α : Fin n → M) : Prop :=
  ∀ i, bounded_dependence_with_constant s (fun j : Set.Iio i => t j) (α i)

def finite_solution_bound : Prop := ∀ (K τ : Type) [Field K] [CharZero K] [Fintype τ] (g : ℕ) (y : τ → K), AlgebraicIndependent ℚ y →
  {f | bounded_dependence_with_constant g y f}.Finite ∧ {f | bounded_dependence_with_constant g y f}.ncard ≤ 2 ^ (g + 2) ^ (card τ + 3)

def derivation_nonvanishing_bound : Prop := ∀ (M : Type) [Field M] [CharZero M] (O : ValuationSubring M) (n s : ℕ) (t α : Fin n → M)
  (D : Fin n → Derivation ℚ M M), (∀ q : ℚ, (q : M) ∈ O) → AlgebraicIndependent ℚ t → dual_derivations_lift_preservation_main_theorems D t →
  triangular_predicate s t α → derivation_logarithmic_matrix.determinant_ratio D (t - α) ≠ 0 ∧ ∃ p : Fin n → MvPolynomial (Fin n) ℤ,
    (∀ i, bounded_height_number_field_structure (s * s + s) (p i)) ∧
      O.valuation (derivation_logarithmic_matrix.determinant_ratio D (t - α)) ≤ O.valuation (derivation_logarithmic_matrix.determinant_ratio D fun i => aeval t (p i))

variable (a : ℕ) (G : ℕ → ℕ)

def matroid_extension : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (n : ℕ) (z z' : Fin n → K), transcendence_basis_extension_property_transcendence_degree_height_bounds a g z →
  AlgebraicIndependent ℚ z' → (∀ l, bounded_dependence_with_constant g z (z' l)) → transcendence_basis_extension_property_transcendence_degree_height_bounds a (G g) z' ∧ ∀ h ≥ g, ∀ x,
    (bounded_dependence_with_constant h z x → bounded_dependence_with_constant (G h) z' x) ∧ (bounded_dependence_with_constant h z' x → bounded_dependence_with_constant (G h) z x)

def existence_monic_witness : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (n : ℕ) (z : Fin n → K), transcendence_basis_extension_property_transcendence_degree_height_bounds a g z →
  ∃ y W, monic_root_nondeg_deriv z y W ∧ bounded_univariate_poly_of_mv (G g) W ∧ bounded_dependence_with_constant (G g) z y

def lift_with_derivations : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K)
  (D : Fin n → Derivation ℚ K K) (i : Fin n), transcendence_basis_extension_property_transcendence_degree_height_bounds a g z → dual_derivations_lift_preservation_main_theorems D z → rationals_and_elements_in_valuation_subring O z → O.valuation (z i) < 1 →
  (∀ x ∈ O, bounded_dependence_with_constant (G g) z x → ∀ j, D j x ∈ O) → ∃ O', compatible_valuation_subring_lift_preservation_main_theorems g z D O O'

def filter_structure_shift_lift_convexity : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K)
  (D : Fin n → Derivation ℚ K K) (c : K), transcendence_basis_extension_property_transcendence_degree_height_bounds a g z → dual_derivations_lift_preservation_main_theorems D z → rationals_and_elements_in_valuation_subring O z → c ≠ 0 → bounded_dependence_with_constant g z c →
  O.valuation c < 1 → (∀ x ∈ O, bounded_dependence_with_constant (G g) z x → ∀ j, D j x ∈ O) → ∃ O', compatible_valuation_subring_lift_preservation_main_theorems g z D O O'

def inductive_step_valuation : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e s : ℕ) (t : Fin s → P.K) (b : P.K)
  (O : ValuationSubring P.K) (u : Fin P.n → P.K), pair_transcendence_condition a P T → good_configuration_height_bound_valuation_framework g P T e t b → rationals_and_elements_in_valuation_subring O t →
  base_change_fiber_data g P T u → (∀ l, O.valuation (u l) = 1) → 1 ≤ O.valuation (b * P.determinant_ratio u ^ e) ∨
    ∃ u', base_change_fiber_data (G g) P T u' ∧ (∀ l, O.valuation (u' l) = 1) ∧
      O.valuation (P.determinant_ratio u) < O.valuation (P.determinant_ratio u')

def alg_closed_kahler_algebraic : Prop := ∀ (M γ ι : Type) [Field M] [CharZero M] [Fintype γ] (O : ValuationSubring M) (n g : ℕ)
  (t : Fin n → M) (e : γ → Fin n) (ξ : ι → M) (R : Subalgebra ℚ M), (∀ q : ℚ, (q : M) ∈ O) → IsTranscendenceBasis ℚ t →
  n ≤ a → Function.Injective e → full_reduction_structure_axioms O {x | bounded_rational_expression (G g) (t ∘ e) x} ξ R →
    ∃ R', full_reduction_structure_axioms O {x | bounded_dependence_with_constant g (t ∘ e) x} ξ R'

def algebraically_closed_subalgebra_transfer : Prop := ∀ (M γ ι : Type) [Field M] [CharZero M] [IsAlgClosed M] [Fintype γ] (O : ValuationSubring M)
  (g : ℕ) (c : Option γ → M) (ξ : ι → M) (R : Subalgebra ℚ M), AlgebraicIndependent ℚ c →
  full_reduction_structure_axioms O {x | bounded_dependence_with_constant (G g) (c ∘ some) x} ξ R → ∃ α R', bounded_dependence_with_constant (G g) (c ∘ some) α ∧
    full_reduction_structure_axioms O {x | bounded_rational_expression g c x} (fun o : Option ι => o.elim (c none - α) ξ) R'

def algebraically_closed_triangular_subalgebra : Prop := ∀ (M : Type) [Field M] [CharZero M] [IsAlgClosed M] (O : ValuationSubring M) (n g : ℕ)
  (t : Fin n → M), (∀ q : ℚ, (q : M) ∈ O) → IsTranscendenceBasis ℚ t → n ≤ a →
    ∃ α R, triangular_predicate (G g) t α ∧ full_reduction_structure_axioms O {x | bounded_dependence_with_constant g t x} (t - α) R

def pair_valuation_witness_property (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e : ℕ) {s n : ℕ} (t : Fin s → P.K)
    (b : Fin n → P.K) : Prop :=
  pair_good_condition g P T ∧ constructible_set_conclusion_bundle.pair_orthogonality_condition P T ∧ e ≤ g ∧ (∀ j, bounded_dependence_with_constant g (P.x ∘ T) (t j)) ∧
    (∀ i, bounded_dependence_with_constant g (P.x ∘ T) (b i)) ∧ (∃ i, b i ≠ 0) ∧ ∀ O : ValuationSubring P.K, n_residue_valuation_subring ℚ P.n O →
      rationals_and_elements_in_valuation_subring O t → ∃ u i, 1 ≤ O.valuation (b i * P.determinant_ratio u ^ e)

def pair_valuation_transfer : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e s n : ℕ) (t : Fin s → P.K)
  (b : Fin n → P.K), pair_transcendence_condition a P T → pair_valuation_witness_property g P T e t b → ∀ O : ValuationSubring P.K, rationals_and_elements_in_valuation_subring O t →
    ∃ u i, base_change_fiber_data (G g) P T u ∧ 1 ≤ O.valuation (b i * P.determinant_ratio u ^ e)

def bounded_dependence_growth : Prop := ∀ a G G', matrix_reduction_step a G G' → matroid_extension a G'
def intermediate_field_evaluation : Prop := ∀ a G G', matrix_reduction_step a G G' → existence_monic_witness a G'
def main_lift_implication : Prop := valuation_polynomial_factorization_lift_preservation_main_theorems → integral_criterion_valuation → l_function_analytic → ramification_height → rational_scaling_and_valuation → derivation_integral_closure →
  option_polynomial_derivations → ∀ a G G', matrix_reduction_step a G G' → existence_monic_witness a G → lift_with_derivations a G'
def final_lift_implication : Prop := valuation_polynomial_factorization_lift_preservation_main_theorems → jacobian_factorization_lift_preservation_main_theorems → ∀ a G G', matrix_reduction_step a G G' → matroid_extension a G → lift_with_derivations a G → filter_structure_shift_lift_convexity a G'
def prop_chain_with_one_hypothesis : Prop := jacobian_factorization_lift_preservation_main_theorems → ∀ a G G', matrix_reduction_step a G G' → matroid_extension a G → filter_structure_shift_lift_convexity a G → inductive_step_valuation a G'
def opaque_prop_2 : Prop := (derivation_valuation_main.integral_closure_under_division fun _ _ _ _ => True) → finite_solution_bound → ∀ a G G', matrix_reduction_step a G G' →
  alg_closed_kahler_algebraic a G'
def prop_implies_of_relation : Prop := finite_solution_bound → ∀ a G G', matrix_reduction_step a G G' → algebraically_closed_subalgebra_transfer G'
def prop_with_bound_and_opaque_hypotheses : Prop := ∀ a G G', admissible_growth a G → (∀ b, G^[2 * a + 1] b ≤ G' b) → alg_closed_kahler_algebraic a G → algebraically_closed_subalgebra_transfer G →
  algebraically_closed_triangular_subalgebra a G'
def wronskian_monomial_properties : Prop := main_implication_framework.derivation_extension_to_algebraic_closure_derivation_valuation_extension_2 → jacobian_factorization_lift_preservation_main_theorems → geometric_height_bound_statements.valuation_subring_existence_statement → derivation_nonvanishing_bound → ∀ a G G', matrix_reduction_step a G G' →
  algebraically_closed_triangular_subalgebra a G → pair_valuation_transfer a G'

end bounded_height_framework.transcendence_degree_height_bounds
