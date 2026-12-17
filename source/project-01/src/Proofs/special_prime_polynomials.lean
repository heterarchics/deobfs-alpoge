import Mathlib
import Proofs.injective_polynomial_tuple
import Proofs.homogeneous_polynomial_grading
set_option autoImplicit false
noncomputable section
namespace height_chain_conjectures.L
open MvPolynomial
open E291425

section
variable {k : Type} [Field k] {N : ℕ}
def stabilizer_of_fixed_point (f : E291425.homogeneous_injective_system k N) (q : hermitian_complex_structure k N) : Prop := ∃ c : k, f.pull q = C c * q ^ f.d
def structure_involution_properties (f : E291425.homogeneous_injective_system k N) (q : hermitian_complex_structure k N) : Prop := Prime q ∧ complex_structure_matrix q ∧ ∃ l, 0 < l ∧ stabilizer_of_fixed_point (f.pow l) q
def paired_orthogonality (f : E291425.homogeneous_injective_system k N) : Prop := ∃ q q', structure_involution_properties f q ∧ structure_involution_properties f q' ∧ ¬ Associated q q'
def linear_map_preserves_reduction (n : Fin (N + 1) → k) : hermitian_complex_structure k N := ∑ i, C (n i) * X i
def map_aeval_2 (v : Fin (N + 1) → k) (q : hermitian_complex_structure k N) : hermitian_complex_structure k N := ∑ i, C (v i) * pderiv i q
def triple_common_zero_implies_zero (A B D : hermitian_complex_structure k 2) : Prop := ∀ y, eval y A = 0 → eval y B = 0 → eval y D = 0 → y = 0
end
abbrev P (N : ℕ) := hermitian_complex_structure dual_algebraic_closure_Q N
abbrev monomial_map_structure (N : ℕ) := E291425.homogeneous_injective_system dual_algebraic_closure_Q N

def prime_divisor_correspondence : Prop := ∀ N (f : monomial_map_structure N) (p : P N), Prime p → ∃ q, Prime q ∧ ∀ a, p ∣ f.pull a ↔ q ∣ a
def fiber_cardinality_measure_bound : Prop := (∀ A B : P 1, (∀ y, eval y A = 0 → eval y B = 0 → y = 0) → IsRelPrime A B) ∧
  ∀ n : Fin 3 → dual_algebraic_closure_Q, n ≠ 0 → Prime (linear_map_preserves_reduction n) ∧ ∀ A : P 2, (eval 0 A = 0 → ∃ y, y ≠ 0 ∧ eval y (linear_map_preserves_reduction n) = 0 ∧ eval y A = 0) ∧
    ∀ p s, n = crossProduct p s → (∀ a b : dual_algebraic_closure_Q, eval (a • p + b • s) A = 0) → linear_map_preserves_reduction n ∣ A
def ideal_membership_power_cancellation : Prop := ∀ (A B D u : P 2) (n : ℕ), complex_structure_matrix A → complex_structure_matrix B → complex_structure_matrix D → 0 < A.totalDegree → 0 < B.totalDegree →
  0 < D.totalDegree → triple_common_zero_implies_zero A B D → D ^ n * u ∈ Ideal.span {A, B} → u ∈ Ideal.span {A, B}
def ideal_descent_from_base : Prop := fiber_cardinality_measure_bound → ideal_membership_power_cancellation
def projection_finite_fiber_property : Prop := ∀ N (f : monomial_map_structure N), 2 ≤ f.d → (∀ q, Prime q → stabilizer_of_fixed_point f q → q ^ (f.d - 1) ∣ f.to_matrix) ∧
  (∀ q l n, stabilizer_of_fixed_point (f.pow l) q → stabilizer_of_fixed_point (f.pow (l * n)) q) ∧
  ∀ s : Finset (P N), (∀ q ∈ s, structure_involution_properties f q) → (∀ q ∈ s, ∀ q' ∈ s, Associated q q' → q = q') → ∑ q ∈ s, q.totalDegree ≤ N + 1
def implies_degree_factorization : Prop := prime_divisor_correspondence → projection_finite_fiber_property
def self_product_condition : Prop := ∀ N (f : monomial_map_structure N) (M q : P N), complex_structure_matrix M → stabilizer_of_fixed_point f M → Prime q → q ∣ M → structure_involution_properties f q
def prime_divisor_from_factorization : Prop := prime_divisor_correspondence → self_product_condition
def no_prime_divisor_degree2 : Prop := ∀ (f : monomial_map_structure 2) (q : P 2), 2 ≤ f.d → Prime q → q.IsHomogeneous 2 → ¬ stabilizer_of_fixed_point f q
def no_prime_divisor_from_ideal_descent : Prop := fiber_cardinality_measure_bound → ideal_membership_power_cancellation → no_prime_divisor_degree2
def ranking_property : Prop := ∀ q : P 2, Prime q → q.IsHomogeneous 3 → ∃ v w n : Fin 3 → dual_algebraic_closure_Q, v ≠ 0 ∧ n ≠ 0 ∧ linear_map_preserves_reduction n ∣ map_aeval_2 v q ∧
  triple_common_zero_implies_zero (linear_map_preserves_reduction n) (map_aeval_2 w q) q
def degree3_from_base : Prop := fiber_cardinality_measure_bound → ranking_property
def no_prime_divisor_degree3 : Prop := ∀ (f : monomial_map_structure 2) (q : P 2), 2 ≤ f.d → Prime q → q.IsHomogeneous 3 → ¬ stabilizer_of_fixed_point f q
def prop_combined_hypotheses_implication : Prop := prime_divisor_correspondence → fiber_cardinality_measure_bound → ideal_membership_power_cancellation → projection_finite_fiber_property → ranking_property → no_prime_divisor_degree3
def weighted_degree_bound_aeval : Prop := ∀ (σ R : Type) [CommRing R] [Algebra dual_algebraic_closure_Q R] (g : σ → Polynomial R) (b : σ → ℕ) (φ : MvPolynomial σ dual_algebraic_closure_Q)
  (n : ℕ), (∀ i, (g i).natDegree ≤ b i) → weightedTotalDegree b φ ≤ n → (aeval g φ).natDegree ≤ n ∧
    (aeval g φ).coeff n = aeval (fun i => (g i).coeff (b i)) (weightedHomogeneousComponent b n φ)
def degree_two_bind_one_identity : Prop := ∀ (f f' : monomial_map_structure 2) (G H : Fin 3 → P 2) (e e' : ℕ), 3 ≤ f.d → f'.d = f.d → 0 < e → 0 < e' →
  (∀ i, (G i).IsHomogeneous e ∧ (H i).IsHomogeneous e') → f.F 2 = X 2 ^ f.d → f'.F 2 = X 2 ^ f.d → G 2 = X 2 ^ e →
    H 2 = X 2 ^ e' → (∃ i, ¬ X 2 ∣ G i) → (∃ i, ¬ X 2 ∣ H i) → (∀ i, bind₁ G (H i) = X 2 ^ (e * e' - 1) * X i) →
    (∀ i, bind₁ H (G i) = X 2 ^ (e * e' - 1) * X i) → (∀ i, bind₁ G (f'.F i) = f.pull (G i)) → e = 1
def level_two_hypotheses_implication : Prop := fiber_cardinality_measure_bound → weighted_degree_bound_aeval → degree_two_bind_one_identity
def good_triple_properties : Prop := ∀ N (k : ℕ) (γ : Fin (N + 1) → P N), 1 ≤ N → psi_conditions k γ → ∃ (G H : Fin (N + 1) → P N) (h M M' : P N) (e e' : ℕ),
  h ≠ 0 ∧ (∀ i, γ i = h * G i ∧ (G i).IsHomogeneous e ∧ (H i).IsHomogeneous e') ∧ complex_structure_matrix M ∧ complex_structure_matrix M' ∧
    (∀ p, Prime p → (∃ i, ¬ p ∣ G i) ∧ ∃ i, ¬ p ∣ H i) ∧ (∀ i, bind₁ G (H i) = M * X i ∧ bind₁ H (G i) = M' * X i) ∧
    M.totalDegree + 1 = e * e' ∧ bind₁ G M' = M ^ e ∧ Function.Injective (bind₁ G) ∧ (e = 1 → linear_constraints γ)
def higher_level_hypotheses_implication : Prop := fiber_cardinality_measure_bound → good_triple_properties → resultant_implies_linear_change
def parametric_bounded_length : Prop := ∀ (f f' : monomial_map_structure 2) (k : ℕ) (γ : Fin 3 → P 2), 2 ≤ f.d → f'.d = f.d → psi_conditions k γ →
  (∀ i j, f.pull (γ i) * bind₁ γ (f'.F j) = f.pull (γ j) * bind₁ γ (f'.F i)) → linear_constraints γ ∨ paired_orthogonality f ∨ paired_orthogonality f'
def main_implication_chain_two_group_action_analytic_solution : Prop := prime_divisor_correspondence → projection_finite_fiber_property → self_product_condition → no_prime_divisor_degree2 → no_prime_divisor_degree3 → degree_two_bind_one_identity → good_triple_properties → parametric_bounded_length
def power_lift_implies_trivial : Prop := ∃ c : ℕ, ∀ δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : rigid_polynomial_system K δ) (σ : K →+* dual_algebraic_closure_Q) (g : monomial_map_structure 2),
  g.d = δ → (∀ i, g.F i = map σ (f.F i)) → paired_orthogonality g → ¬ field_data (c * Module.finrank ℚ K ^ 4) {x : finsupp_zmod_p K 2 | x ≠ 0 ∧ f.exterior_clifford_module_structure x}
def density_implication : Prop := projection_finite_fiber_property → no_prime_divisor_degree2 → no_prime_divisor_degree3 → power_lift_implies_trivial
def main_theorem_first_chain : Prop := parametric_bounded_length → power_lift_implies_trivial → matrix_extension_degree_bound

end height_chain_conjectures.L
