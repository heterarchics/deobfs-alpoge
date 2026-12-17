import Proofs.root_separation_bounds
import Proofs.wronskian_valuation_subring

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.reduction_axioms
open MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

structure transcendence_basis_structure (d : ℕ) : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  n : ℕ
  y : Fin (d + 2) → K
  T : Fin n → Fin (d + 2)
  D : Basis (Fin n) K (Derivation ℚ K K)
  injective : Function.Injective y
  zero : y 0 = 0
  one : y 1 = 1
  top : gen y = ⊤
  basis : IsTranscendenceBasis ℚ (y ∘ T)
  dual : dual_derivations_lift_preservation_main_theorems D (y ∘ T)

attribute [instance] transcendence_basis_structure.field transcendence_basis_structure.charZero

section
variable {K : Type} [Field K] [CharZero K] {n : ℕ}

def valuation_subring_specialization (s : ℕ) (τ : Fin n → K) (O : ValuationSubring K) : Prop := ∃ z : Fin (n - 1) → K, rationals_and_elements_in_valuation_subring O z ∧
  (∀ i, bounded_dependence_with_constant s τ (z i)) ∧ ∀ P : MvPolynomial (Fin (n - 1)) ℚ, P ≠ 0 → O.valuation (aeval z P) = 1

def inverse_update_valuation_condition (τ : Fin n → K) (l : Fin n) (O : ValuationSubring K) : Prop := uniformly_small_element_all O (Function.update τ l (τ l)⁻¹) l

abbrev matrix_image {N : ℕ} (e : Fin N → K) : Submodule ℚ K := Submodule.span ℚ (Set.range e)
end

namespace transcendence_basis_structure
variable {d : ℕ} (X : transcendence_basis_structure d)

abbrev τ : Fin X.n → X.K := X.y ∘ X.T
def good_tuple_structure_truncated_gauge_approximation (s : ℕ) {N : ℕ} (e : Fin N → X.K) : Prop := N ≤ s ∧ ∀ i, bounded_dependence_with_constant s X.τ (e i)
def good_function_structure_probabilistic_independence_bounds (O : ValuationSubring X.K) : Prop := rationals_and_elements_in_valuation_subring O X.y ∧ ∀ a b, a ≠ b → O.valuation (X.y a - X.y b) = 1
def Le (O : ValuationSubring X.K) (m : ℕ) (f : X.K) (u : Fin X.n → X.K) : Prop :=
  O.valuation f ≤ O.valuation (multiplicity_limsup X.D u) ^ m
def cone_valuation_bounded_lift (m : ℕ) (f : X.K) : Prop := ∀ O, n_residue_valuation_subring X.n O → ∃ u, X.Le O m f u
def separated_uniform_bound (m : ℕ) (f : X.K) : Prop :=
  ∀ O, n_residue_valuation_subring X.n O → ∃ u, (X.good_function_structure_probabilistic_independence_bounds O → ∀ i, O.valuation (u i) = 1) ∧ X.Le O m f u
def relaxed_valuation_bound (O : ValuationSubring X.K) (L m : ℕ) (f : X.K) : Prop := ∃ u, (∀ i, O.valuation (u i) = 1) ∧
  (X.Le O m f u ∨ ∃ π ≠ (0 : X.K), O.valuation π < 1 ∧ 1 ≤ O.valuation (π ^ L * multiplicity_limsup X.D u))
def combined_valuation_property (L m j : ℕ) (f : X.K) : Prop := (∀ a, X.cone_valuation_bounded_lift m (X.y a ^ j * f)) ∧ ∀ O, X.good_function_structure_probabilistic_independence_bounds O → X.relaxed_valuation_bound O L m f
def denominator_clearing_pair_valuation_construction (s : ℕ) (b : X.K) (S : Set X.K) : Prop :=
  ∃ O l, valuation_subring_specialization s X.τ O ∧ bounded_dependence_with_constant s X.τ l ∧ b * l ∉ O ∧ ∀ f ∈ S, f * l ∈ O
end transcendence_basis_structure

def prime_valuation_integrality_lift_preservation_main_theorems_2 : Prop := ∀ (d : ℕ) (X : transcendence_basis_structure d) (O : ValuationSubring X.K),
  (∀ q : MvPolynomial (Fin X.n) ℚ, Prime q → rationals_and_elements_in_valuation_subring O X.τ → O.valuation (aeval X.τ q) < 1 →
    (∀ c : MvPolynomial (Fin X.n) ℚ, ¬ q ∣ c → O.valuation (aeval X.τ c) = 1) →
      n_residue_valuation_subring X.n O ∧ ∀ u, aeval X.τ q * multiplicity_limsup X.D u ∈ O) ∧
  ∀ l, inverse_update_valuation_condition X.τ l O → n_residue_valuation_subring X.n O ∧ ∀ u, multiplicity_limsup X.D u ∈ O

def derivation_subring_existence_lift_preservation_main_theorems : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (u : Fin n → K)
  (D : Fin n → Derivation ℚ K K), AlgebraicIndependent ℚ u → dual_derivations_lift_preservation_main_theorems D u → rationals_and_elements_in_valuation_subring O u → (∀ j, ∀ x ∈ O, D j x ∈ O) →
    ∃ I : Fin (n - 1) → Fin n, ∀ P : MvPolynomial (Fin (n - 1)) ℚ, P ≠ 0 → O.valuation (aeval (u ∘ I) P) = 1

def small_element_factorization : Prop := ∀ (d : ℕ) (X : transcendence_basis_structure d) (O : ValuationSubring X.K) (π : X.K), n_residue_valuation_subring X.n O → π ≠ 0 →
  O.valuation π < 1 → ∃ u₀, (∀ i, O.valuation (u₀ i) = 1) ∧ ∀ u, X.Le O 1 (π * multiplicity_limsup X.D u) u₀

def derivation_extension_data : Prop := ∀ (d L m j : ℕ) (X : transcendence_basis_structure d) (b : X.K) (Δ : MvPolynomial (Fin (d + 2)) ℤ), X.combined_valuation_property L m (j + 1) b →
  Δ.totalDegree ≤ L → aeval X.y Δ * b ∈ Algebra.adjoin ℚ (Set.range X.y) →
    ∀ a, X.separated_uniform_bound (m * L) (X.y a ^ (j * L) * (b ^ L * aeval X.y Δ))

variable (G : ℕ → ℕ)

def integral_element_polynomial : Prop := ∀ (g d : ℕ) (X : transcendence_basis_structure d), X.good_tuple_structure_truncated_gauge_approximation g X.y → ∃ H : MvPolynomial (Fin X.n) ℤ, H ≠ 0 ∧
  main_estimates_and_descent (G g) H ∧ ∀ O : ValuationSubring X.K, rationals_and_elements_in_valuation_subring O X.τ → O.valuation (aeval X.τ H) = 1 →
    X.good_function_structure_probabilistic_independence_bounds O ∧ ∀ x, IsIntegral (ring X.τ) x → ∀ j, X.D j x ∈ O

def integral_power_condition : Prop := ∀ (g d : ℕ) (X : transcendence_basis_structure d), X.good_tuple_structure_truncated_gauge_approximation g X.y → ∃ H : MvPolynomial (Fin X.n) ℤ, H ≠ 0 ∧
  main_estimates_and_descent (G g) H ∧ ∀ m f, X.separated_uniform_bound m f → IsIntegral (ring X.τ) (aeval X.τ H ^ m * f)

def tuple_membership_characterization : Prop := ∀ (g d : ℕ) (X : transcendence_basis_structure d), X.good_tuple_structure_truncated_gauge_approximation g X.y → ∃ (N : ℕ) (e : Fin N → X.K), X.good_tuple_structure_truncated_gauge_approximation (G g) e ∧
  ∀ x, IsIntegral (ring X.τ) x → (∀ l O, inverse_update_valuation_condition X.τ l O → x / X.τ l ^ g ∈ O) → x ∈ matrix_image e

def spanning_set_existence_lift_preservation_main_theorems : Prop := ∀ (g d m : ℕ) (X : transcendence_basis_structure d), X.good_tuple_structure_truncated_gauge_approximation g X.y → m ≤ g → ∃ (N : ℕ) (e : Fin N → X.K),
  X.good_tuple_structure_truncated_gauge_approximation (G g) e ∧ ∀ f, X.separated_uniform_bound m f → f ∈ matrix_image e

def valuation_ring_approximation_lift_preservation_main_theorems : Prop := ∀ (s d m N : ℕ) (X : transcendence_basis_structure d) (e : Fin N → X.K), X.good_tuple_structure_truncated_gauge_approximation s X.y → X.good_tuple_structure_truncated_gauge_approximation s e → m ≤ s →
  ∀ f ∈ matrix_image e, X.cone_valuation_bounded_lift m f → ∀ O : ValuationSubring X.K, (∀ q : ℚ, (q : X.K) ∈ O) → ∃ u, X.good_tuple_structure_truncated_gauge_approximation (G s) u ∧ X.Le O m f u

def valuation_ring_extension_2 : Prop := ∀ (s d N : ℕ) (X : transcendence_basis_structure d) (w : Fin N → X.K) (φ : X.K) (O : ValuationSubring X.K),
  X.good_tuple_structure_truncated_gauge_approximation s X.y → X.good_tuple_structure_truncated_gauge_approximation s w → (∀ i, X.τ i ∈ gen w) → rationals_and_elements_in_valuation_subring O w → φ ∉ O → ∃ O', valuation_subring_specialization (G s) X.τ O' ∧ rationals_and_elements_in_valuation_subring O' w ∧ φ ∉ O'

def main_sieve_estimate : Prop := ∀ (s d N : ℕ) (X : transcendence_basis_structure d) (φ : Fin N → X.K) (O : ValuationSubring X.K), X.good_tuple_structure_truncated_gauge_approximation s X.y → X.good_tuple_structure_truncated_gauge_approximation s φ →
  valuation_subring_specialization s X.τ O → (∃ l, φ l ∉ O) → ∃ a : Fin N → ℤ, a ≠ 0 ∧ (∀ i, (a i).natAbs ≤ 2 ^ G s) ∧
    ∀ c : Fin N → ℚ, ∑ i, c i • φ i ∈ O → ∑ i, c i * a i = 0

def nonmembership_witness : Prop := ∀ (s d m N : ℕ) (X : transcendence_basis_structure d) (e : Fin N → X.K) (b : X.K), X.good_tuple_structure_truncated_gauge_approximation s X.y → X.good_tuple_structure_truncated_gauge_approximation s e → m ≤ s →
  ¬ X.cone_valuation_bounded_lift m b → X.denominator_clearing_pair_valuation_construction (G s) b {f | f ∈ matrix_image e ∧ X.cone_valuation_bounded_lift m f}

def level_k_approximation_exists : Prop := ∀ (s d m : ℕ) (X : transcendence_basis_structure d) (b : X.K) (O : ValuationSubring X.K) (u : Fin X.n → X.K), X.good_tuple_structure_truncated_gauge_approximation s X.y →
  m ≤ s → bounded_dependence_with_constant s X.τ b → X.good_function_structure_probabilistic_independence_bounds O → X.good_tuple_structure_truncated_gauge_approximation s u → (∀ i, O.valuation (u i) = 1) → multiplicity_limsup X.D u ≠ 0 →
  X.Le O m b u ∨ (∃ u', X.good_tuple_structure_truncated_gauge_approximation (G s) u' ∧ (∀ i, O.valuation (u' i) = 1) ∧
    O.valuation (multiplicity_limsup X.D u) < O.valuation (multiplicity_limsup X.D u')) ∨ X.denominator_clearing_pair_valuation_construction (G s) b {f | X.separated_uniform_bound m f}

def bounded_degree_alternative : Prop := ∀ (s d L m : ℕ) (X : transcendence_basis_structure d) (b : X.K) (O : ValuationSubring X.K), X.good_tuple_structure_truncated_gauge_approximation s X.y → 0 < L →
  L ≤ s → m ≤ s → bounded_dependence_with_constant s X.τ b → X.good_function_structure_probabilistic_independence_bounds O → X.relaxed_valuation_bound O L m b ∨ X.denominator_clearing_pair_valuation_construction (G s) b {f | X.separated_uniform_bound m f}

def field_lifting_and_implicit_function : Prop := ∀ (s d L m j N : ℕ) (X : transcendence_basis_structure d) (e : Fin (N + 1) → X.K), X.good_tuple_structure_truncated_gauge_approximation s X.y → X.good_tuple_structure_truncated_gauge_approximation s e → 0 < L →
  L + m + j ≤ s → (∃ l, ¬ X.combined_valuation_property L m j (e l)) → ∃ e' : Fin N → X.K, X.good_tuple_structure_truncated_gauge_approximation (G s) e' ∧ (∀ i, e' i ∈ matrix_image e) ∧
    ∀ f ∈ matrix_image e, (∀ a, X.separated_uniform_bound m (X.y a ^ j * f)) → f ∈ matrix_image e'

def nonzero_element_with_property : Prop := ∀ (s d L m j N : ℕ) (X : transcendence_basis_structure d) (e : Fin N → X.K), X.good_tuple_structure_truncated_gauge_approximation s X.y → X.good_tuple_structure_truncated_gauge_approximation s e → 0 < L →
  L + m + j ≤ s → ∀ f ∈ matrix_image e, f ≠ 0 → (∀ a, X.separated_uniform_bound m (X.y a ^ j * f)) →
    ∃ b ∈ matrix_image e, b ≠ 0 ∧ bounded_dependence_with_constant (G s) X.τ b ∧ X.combined_valuation_property L m j b

def degree_balance_existence : Prop := ∀ (g d : ℕ) (X : transcendence_basis_structure d), X.good_tuple_structure_truncated_gauge_approximation g X.y → ∃ (m j : ℕ) (f : X.K), 0 < m ∧ m + j ≤ G g ∧
  g * m ≤ (g + 1) * j ∧ f ≠ 0 ∧ bounded_dependence_with_constant (G g) X.τ f ∧ ∀ a, X.separated_uniform_bound m (X.y a ^ j * f)

def main_implication_chain_lift_preservation_main_theorems : Prop := rational_scaling_and_valuation → derivation_valuation_transfer_lift_preservation_main_theorems → jacobian_factorization_lift_preservation_main_theorems → prime_valuation_integrality_lift_preservation_main_theorems_2
def valuation_factorization_implies_derivation_subring : Prop := valuation_polynomial_factorization_lift_preservation_main_theorems → derivation_subring_existence_lift_preservation_main_theorems
def triple_implication_lift_preservation_main_theorems : Prop := derivation_valuation_transfer_lift_preservation_main_theorems → derivation_logarithmic_matrix.existence_dual_derivations → derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3 → small_element_factorization
def downstream_implication : Prop := small_element_factorization → derivation_extension_data
def lift_invariance : Prop := integral_closure_via_monic_poly → ∀ G G', Lift G G' → size_bound_class.entropy_admissibility G → existence_monic_witness G → integral_element_polynomial G'
def height_house_integral : Prop := derivation_logarithmic_matrix.valuation_construction_from_transcendence_basis_derivation_logarithmic_matrix_3 → prime_valuation_integrality_lift_preservation_main_theorems_2 → ∀ G, integral_element_polynomial G → integral_power_condition G
def lift_preserves_property_a_lift_preservation_main_theorems : Prop := derivation_logarithmic_matrix.valuation_construction_from_transcendence_basis_derivation_logarithmic_matrix_3 → ∀ G G', Lift G G' → size_bound_class.entropy_admissibility G → existence_monic_witness G → tuple_membership_characterization G'
def lift_preserves_property_b_lift_preservation_main_theorems : Prop := prime_valuation_integrality_lift_preservation_main_theorems_2 → ∀ G G', Lift G G' → size_bound_class.entropy_admissibility G → integral_power_condition G → tuple_membership_characterization G → spanning_set_existence_lift_preservation_main_theorems G'
def property_implies_property_c : Prop := derivation_logarithmic_matrix.valuation_construction_from_transcendence_basis_derivation_logarithmic_matrix_3 → ∀ G, size_bound_class.submodule_power_decomposition G → valuation_ring_extension_2 G
def base_implies_target_d : Prop := ∀ G G', Lift G G' → size_bound_class.entropy_admissibility G → main_sieve_estimate G'
def lift_preserves_property_e_lift_preservation_main_theorems_3 : Prop := ∀ G G', Lift G G' → size_bound_class.entropy_admissibility G → finite_coefficients_bound G → valuation_ring_approximation_lift_preservation_main_theorems G → valuation_ring_extension_2 G → nonmembership_witness G'
def valuation_monomial_integrality : Prop := jacobian_factorization_lift_preservation_main_theorems → derivation_subring_existence_lift_preservation_main_theorems → ∀ G G', Lift G G' → size_bound_class.entropy_admissibility G → matroid_extension G → filter_structure_shift_lift_convexity G → level_k_approximation_exists G'
def relation_preserves_property_g_lift_preservation_main_theorems_3 : Prop := ∀ G G', level_relation 1 G G' → level_k_approximation_exists G → bounded_degree_alternative G'
def main_log_height_bound_2 : Prop := ∀ G G', Lift G G' → size_bound_class.entropy_admissibility G → main_sieve_estimate G → nonmembership_witness G → bounded_degree_alternative G → field_lifting_and_implicit_function G'
def relation_preserves_property_i : Prop := ∀ G G', level_relation 1 G G' → field_lifting_and_implicit_function G → nonzero_element_with_property G'
def lift_preserves_property_j_lift_preservation_main_theorems : Prop := valuation_bound_on_derivations_height_bound_conjectures_3_3 → derivation_extension_data → ∀ G G', Lift G G' → size_bound_class.entropy_admissibility G → spanning_set_existence_lift_preservation_main_theorems G → nonzero_element_with_property G → degree_balance_existence G'

end bounded_height_framework.height_bound_conjectures_2.reduction_axioms
