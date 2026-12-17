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
def stabilizer_of_fixed_point (f : E291425.injective_polynomial_tuple k N) (q : mv_poly_8_vars k N) : Prop := ∃ c : k, f.pull q = C c * q ^ f.d
def involution_pairing_property (f : E291425.injective_polynomial_tuple k N) (q : mv_poly_8_vars k N) : Prop := Prime q ∧ witt_vector_height_bounds q ∧ ∃ l, 0 < l ∧ stabilizer_of_fixed_point (f.pow l) q
def paired_orthogonality (f : E291425.injective_polynomial_tuple k N) : Prop := ∃ q q', involution_pairing_property f q ∧ involution_pairing_property f q' ∧ ¬ Associated q q'
def linear_map_preserves_reduction (n : Fin (N + 1) → k) : mv_poly_8_vars k N := ∑ i, C (n i) * X i
def binomial_poly_def (v : Fin (N + 1) → k) (q : mv_poly_8_vars k N) : mv_poly_8_vars k N := ∑ i, C (v i) * pderiv i q
def triple_common_zero_implies_zero (A B D : mv_poly_8_vars k 2) : Prop := ∀ y, eval y A = 0 → eval y B = 0 → eval y D = 0 → y = 0
end
abbrev P (N : ℕ) := mv_poly_8_vars dual_algebraic_closure_Q N
abbrev finsupp_degree_m (N : ℕ) := E291425.injective_polynomial_tuple dual_algebraic_closure_Q N

def prime_factorization_property_special_prime_conditions : Prop := ∀ N (f : finsupp_degree_m N) (p : P N), Prime p → ∃ q, Prime q ∧ ∀ a, p ∣ f.pull a ↔ q ∣ a
def base_hypotheses_special_prime_conditions : Prop := (∀ A B : P 1, (∀ y, eval y A = 0 → eval y B = 0 → y = 0) → IsRelPrime A B) ∧
  ∀ n : Fin 3 → dual_algebraic_closure_Q, n ≠ 0 → Prime (linear_map_preserves_reduction n) ∧ ∀ A : P 2, (eval 0 A = 0 → ∃ y, y ≠ 0 ∧ eval y (linear_map_preserves_reduction n) = 0 ∧ eval y A = 0) ∧
    ∀ p s, n = crossProduct p s → (∀ a b : dual_algebraic_closure_Q, eval (a • p + b • s) A = 0) → linear_map_preserves_reduction n ∣ A
def ideal_membership_descent_special_prime_conditions : Prop := ∀ (A B D u : P 2) (n : ℕ), witt_vector_height_bounds A → witt_vector_height_bounds B → witt_vector_height_bounds D → 0 < A.totalDegree → 0 < B.totalDegree →
  0 < D.totalDegree → triple_common_zero_implies_zero A B D → D ^ n * u ∈ Ideal.span {A, B} → u ∈ Ideal.span {A, B}
def ideal_descent_from_base : Prop := base_hypotheses_special_prime_conditions → ideal_membership_descent_special_prime_conditions
def alg_closed_transcendence_decomposition : Prop := ∀ N (f : finsupp_degree_m N), 2 ≤ f.d → (∀ q, Prime q → stabilizer_of_fixed_point f q → q ^ (f.d - 1) ∣ f.witness_determinant) ∧
  (∀ q l n, stabilizer_of_fixed_point (f.pow l) q → stabilizer_of_fixed_point (f.pow (l * n)) q) ∧
  ∀ s : Finset (P N), (∀ q ∈ s, involution_pairing_property f q) → (∀ q ∈ s, ∀ q' ∈ s, Associated q q' → q = q') → ∑ q ∈ s, q.totalDegree ≤ N + 1
def degree_bound_from_factorization : Prop := prime_factorization_property_special_prime_conditions → alg_closed_transcendence_decomposition
def prime_divisor_transfer : Prop := ∀ N (f : finsupp_degree_m N) (M q : P N), witt_vector_height_bounds M → stabilizer_of_fixed_point f M → Prime q → q ∣ M → involution_pairing_property f q
def prime_divisor_from_factorization : Prop := prime_factorization_property_special_prime_conditions → prime_divisor_transfer
def no_prime_divisor_degree2 : Prop := ∀ (f : finsupp_degree_m 2) (q : P 2), 2 ≤ f.d → Prime q → q.IsHomogeneous 2 → ¬ stabilizer_of_fixed_point f q
def no_prime_divisor_from_ideal_descent : Prop := base_hypotheses_special_prime_conditions → ideal_membership_descent_special_prime_conditions → no_prime_divisor_degree2
def ranking_property : Prop := ∀ q : P 2, Prime q → q.IsHomogeneous 3 → ∃ v w n : Fin 3 → dual_algebraic_closure_Q, v ≠ 0 ∧ n ≠ 0 ∧ linear_map_preserves_reduction n ∣ binomial_poly_def v q ∧
  triple_common_zero_implies_zero (linear_map_preserves_reduction n) (binomial_poly_def w q) q
def degree3_from_base : Prop := base_hypotheses_special_prime_conditions → ranking_property
def no_prime_divisor_degree3 : Prop := ∀ (f : finsupp_degree_m 2) (q : P 2), 2 ≤ f.d → Prime q → q.IsHomogeneous 3 → ¬ stabilizer_of_fixed_point f q
def combined_hypotheses_implication_chain_one : Prop := prime_factorization_property_special_prime_conditions → base_hypotheses_special_prime_conditions → ideal_membership_descent_special_prime_conditions → alg_closed_transcendence_decomposition → ranking_property → no_prime_divisor_degree3
def weighted_degree_bound_aeval : Prop := ∀ (σ R : Type) [CommRing R] [Algebra dual_algebraic_closure_Q R] (g : σ → Polynomial R) (b : σ → ℕ) (φ : MvPolynomial σ dual_algebraic_closure_Q)
  (n : ℕ), (∀ i, (g i).natDegree ≤ b i) → weightedTotalDegree b φ ≤ n → (aeval g φ).natDegree ≤ n ∧
    (aeval g φ).coeff n = aeval (fun i => (g i).coeff (b i)) (weightedHomogeneousComponent b n φ)
def degree_two_bind_one_identity : Prop := ∀ (f f' : finsupp_degree_m 2) (G H : Fin 3 → P 2) (e e' : ℕ), 3 ≤ f.d → f'.d = f.d → 0 < e → 0 < e' →
  (∀ i, (G i).IsHomogeneous e ∧ (H i).IsHomogeneous e') → f.F 2 = X 2 ^ f.d → f'.F 2 = X 2 ^ f.d → G 2 = X 2 ^ e →
    H 2 = X 2 ^ e' → (∃ i, ¬ X 2 ∣ G i) → (∃ i, ¬ X 2 ∣ H i) → (∀ i, bind₁ G (H i) = X 2 ^ (e * e' - 1) * X i) →
    (∀ i, bind₁ H (G i) = X 2 ^ (e * e' - 1) * X i) → (∀ i, bind₁ G (f'.F i) = f.pull (G i)) → e = 1
def level_two_hypotheses_implication : Prop := base_hypotheses_special_prime_conditions → weighted_degree_bound_aeval → degree_two_bind_one_identity
def spanning_set_from_cardinality_bound : Prop := ∀ N (k : ℕ) (γ : Fin (N + 1) → P N), 1 ≤ N → psi_conditions k γ → ∃ (G H : Fin (N + 1) → P N) (h M M' : P N) (e e' : ℕ),
  h ≠ 0 ∧ (∀ i, γ i = h * G i ∧ (G i).IsHomogeneous e ∧ (H i).IsHomogeneous e') ∧ witt_vector_height_bounds M ∧ witt_vector_height_bounds M' ∧
    (∀ p, Prime p → (∃ i, ¬ p ∣ G i) ∧ ∃ i, ¬ p ∣ H i) ∧ (∀ i, bind₁ G (H i) = M * X i ∧ bind₁ H (G i) = M' * X i) ∧
    M.totalDegree + 1 = e * e' ∧ bind₁ G M' = M ^ e ∧ Function.Injective (bind₁ G) ∧ (e = 1 → linear_constraints γ)
def higher_level_hypotheses_implication : Prop := base_hypotheses_special_prime_conditions → spanning_set_from_cardinality_bound → resultant_implies_linear_change
def parametric_bounded_length : Prop := ∀ (f f' : finsupp_degree_m 2) (k : ℕ) (γ : Fin 3 → P 2), 2 ≤ f.d → f'.d = f.d → psi_conditions k γ →
  (∀ i j, f.pull (γ i) * bind₁ γ (f'.F j) = f.pull (γ j) * bind₁ γ (f'.F i)) → linear_constraints γ ∨ paired_orthogonality f ∨ paired_orthogonality f'
def main_implication_chain_full_special_prime_conditions : Prop := prime_factorization_property_special_prime_conditions → alg_closed_transcendence_decomposition → prime_divisor_transfer → no_prime_divisor_degree2 → no_prime_divisor_degree3 → degree_two_bind_one_identity → spanning_set_from_cardinality_bound → parametric_bounded_length
def number_field_finiteness_bound : Prop := ∃ c : ℕ, ∀ δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : homogeneous_triple_with_trivial_zero K δ) (σ : K →+* dual_algebraic_closure_Q) (g : finsupp_degree_m 2),
  g.d = δ → (∀ i, g.F i = map σ (f.F i)) → paired_orthogonality g → ¬ span_relation_weighted_sum_generators (c * Module.finrank ℚ K ^ 4) {x : finsupp_zmod_p K 2 | x ≠ 0 ∧ f.extended_structure_with_deg_bound x}
def density_implication_chain : Prop := alg_closed_transcendence_decomposition → no_prime_divisor_degree2 → no_prime_divisor_degree3 → number_field_finiteness_bound
def main_theorem_second_chain_special_prime_conditions : Prop := parametric_bounded_length → number_field_finiteness_bound → effective_linear_relations

end height_chain_conjectures.L
