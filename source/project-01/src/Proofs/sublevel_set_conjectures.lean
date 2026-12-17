import Proofs.canonical_height_annihilator
import Proofs.special_prime_polynomials
import Proofs.height_chain_conjecture
set_option autoImplicit false

namespace canonical_height_and_annihilator_conjectures
open MvPolynomial Module E291425 height_chain_conjectures height_chain_conjectures.L
noncomputable section

def sublevel_set {K : Type} [Field K] [NumberField K] {N e : ℕ} (f : height_chain_conjectures.homogeneous_injective_system K N e) (ε : ℝ) : Set (finsupp_zmod_p K N) :=
  {x | x ≠ 0 ∧ ∃ C : ℝ, ∀ n, ht (f.H_det_one^[n] x) ≤ ε * (e : ℝ) ^ n + C}
def prime_homogeneity_conjecture : Prop := ∀ N (f : monomial_map_structure N) (q : P N), 2 ≤ f.d → Prime q → complex_structure_matrix q → stabilizer_of_fixed_point f q → q.IsHomogeneous 1
def degree_two_bind_one_identity : Prop := ∀ N (f f' : monomial_map_structure N) (G H : Fin (N + 1) → P N) (l M : P N) (e e' s : ℕ) (a c : dual_algebraic_closure_Q), s < f.d →
  s + 1 = e * e' → a ≠ 0 → c ≠ 0 → Prime l → l.IsHomogeneous 1 → stabilizer_of_fixed_point f l → M.IsHomogeneous s →
  (∀ i, (G i).IsHomogeneous e ∧ (H i).IsHomogeneous e') → Function.Injective (bind₁ G) → (∃ i, ¬ l ∣ G i) →
  (∀ i, bind₁ G (H i) = C a * l ^ s * X i) → bind₁ G M = (C a * l ^ s) ^ e → (∀ i, bind₁ G (f'.F i) = C c * f.pull (G i)) → e = 1
def parametric_bounded_length : Prop := ∀ N (f f' : monomial_map_structure N) (k : ℕ) (γ : Fin (N + 1) → P N), 1 ≤ N → 2 ≤ f.d → f'.d = f.d → psi_conditions k γ →
  (∀ i j, f.pull (γ i) * bind₁ γ (f'.F j) = f.pull (γ j) * bind₁ γ (f'.F i)) → linear_constraints γ ∨ paired_orthogonality f
def main_implication_chain_two_group_action_analytic_solution : Prop := prime_homogeneity_conjecture → degree_two_bind_one_identity → parametric_bounded_length
def power_lift_implies_trivial : Prop := ∀ N, ∃ c : ℕ, ∀ δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : height_chain_conjectures.homogeneous_injective_system K N δ) (σ : K →+* dual_algebraic_closure_Q)
  (g : monomial_map_structure N) (ε : ℝ), g.d = δ → (∀ i, g.F i = map σ (f.F i)) → paired_orthogonality g → c * finrank ℚ K * ε ≤ 1 →
    ¬ field_data (c * finrank ℚ K ^ c) (sublevel_set f ε)
def density_implication : Prop := prime_homogeneity_conjecture → main_height_bound_statement_height_chain_conjectures → power_lift_implies_trivial
def omitted_set_continuity (N : ℕ) : Prop := ∀ η : ℝ, 0 < η → ∃ s₀, ∀ s ≥ s₀, ∃ b : ℕ, ∀ (K : Type) [Field K] [NumberField K] (Φ : height_chain_conjectures.homogeneous_injective_system K N s)
  (X Y : Set (finsupp_zmod_p K N)) (U : ℝ), b * (finrank ℚ K : ℝ) ^ b * (1 + log_discriminant_height_chain_conjectures K) ≤ U → Φ.rational_point_structure X Y → main_arithmetic_geometry_results U X → main_arithmetic_geometry_results U Y →
    ∃ u : GL (Fin (N + 1)) K, exists_nonvanishing_homogeneous b X fun x => ht (u.1.mulVec x) ≤ η * U
def height_shrinking_from_base : Prop := height_bound_main_conjecture_height_chain_conjectures → ∀ N, 1 ≤ N → omitted_set_continuity N
def final_contradiction : Prop := ∀ N δ, 1 ≤ N → 2 ≤ δ → ∃ c κ : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : height_chain_conjectures.homogeneous_injective_system K N δ) (ε : ℝ),
  (c * finrank ℚ K ^ κ : ℕ) * ε ≤ 1 → ¬ field_data (c * finrank ℚ K ^ κ) (sublevel_set f ε)
def symplectic_action_hypothesis_chain : Prop := main_height_bound_statement_height_chain_conjectures → (∀ N, iterated_height_bound_statement N) → parametric_bounded_length → power_lift_implies_trivial → (∀ N, 1 ≤ N → omitted_set_continuity N) → final_contradiction
def conj_prop_canonical_height_and_annihilator_conjectures_2 : Prop := final_contradiction → bounded_torsion_cardinality ∧ periodic_point_annihilator_conjecture

end
end canonical_height_and_annihilator_conjectures
