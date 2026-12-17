module
public import Proofs.germ_inductive_height

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.V.height_bound_roth_theorem
open Matrix Height bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.adelic_transcendence_setup
open Fintype (card)

def matrix_log_height {ν : Type} [Fintype ν] {m : ℕ} (B : Matrix (Fin m) ν ℚ) : ℝ :=
  logHeight fun I : Fin m → ν => (B.submatrix id I).det

def submodule_bounded_height {ν : Type} [Fintype ν] (W : Submodule ℚ (ν → ℚ)) (h : ℝ) : Prop :=
  ∃ (m : ℕ) (B : Matrix (Fin m) ν ℚ), LinearIndependent ℚ B.row ∧ Submodule.span ℚ (Set.range B.row) = W ∧
    matrix_log_height B ≤ h

def fold_derivations {K κ : Type} [Field K] [CharZero K] (v : κ → Derivation ℚ K K) (ℓ : List κ) (g : K) : K :=
  ℓ.foldr (fun i x => v i x) g

def derivation_span_submodule {K κ ν : Type} [Field K] [CharZero K] (v : κ → Derivation ℚ K K) (Ψ : ν → K) (j : ℕ) : Submodule K (ν → K) :=
  Submodule.span K {x | ∃ ℓ : List κ, ℓ.length < j ∧ x = fold_derivations v ℓ ∘ Ψ}

namespace Germ
variable (𝒢 : Germ ℚ) {ι κ ν : Type} [Fintype ν] (f : ι → 𝒢.K) (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K) (j : ℕ)

def germ_rational_submodule : Submodule ℚ (ν → ℚ) := Submodule.span ℚ {x | ∃ ℓ : List κ, ℓ.length < j ∧ x = 𝒢.z.val ∘ fold_derivations v ℓ ∘ Ψ}

def germ_basis_condition : Prop := ∀ w, ∃ (m : ℕ) (b : Matrix (Fin m) ν 𝒢.K) (Q : Matrix ν (Fin m) ℤ), m ≤ card ν ∧
  (∀ x ∈ derivation_span_submodule v Ψ j, x = (x ᵥ* Q.map ((↑) : ℤ → 𝒢.K)) ᵥ* b) ∧ (∀ i, 𝒢.z.val ∘ b i ∈ 𝒢.germ_rational_submodule v Ψ j) ∧
  (∀ i l, ∃ (k : ι) (c : ℤ), b i l + c = f k ∧ weighted_norm_adelic_transcendence_setup w (𝒢.z.val (f k)) ≤ 1) ∧ (w = none → ∀ i, ∑ l, |Q l i| ≤ 1)
end Germ

def vandermonde_nonsingular_exists_height_bound_roth_theorem_3 : Prop := ∀ (k : Type) [Field k] (m n : ℕ) (B : Matrix (Fin m) (Fin n) k), LinearIndependent k B.row →
  (∀ c : ℕ, 0 < c → c ≤ n ^ 2 → (c : k) ≠ 0) →
    ∃ i : ℕ, i ≤ n ^ 2 ∧ (B * Matrix.of fun (l : Fin n) (j : Fin m) => ((l : ℕ) : k) ^ (j : ℕ) * (i : k) ^ (l : ℕ)).det ≠ 0

def affine_cover_data_matrix_quadratic_forms : Prop := ∀ (ν : Type) [Fintype ν] (m : ℕ) (B : Matrix (Fin m) ν ℚ), LinearIndependent ℚ B.row →
  ∃ 𝒬 : Finset (Matrix ν (Fin m) ℤ), 𝒬.card ≤ 2 * card ν ^ 2 + 2 ∧
    (∀ Q ∈ 𝒬, (∀ l i, |Q l i| ≤ 2 ^ (3 * card ν ^ 2)) ∧ (B * Q.map ((↑) : ℤ → ℚ)).det ≠ 0 ∧
      ∀ i l,
      logHeight₁ (((B * Q.map ((↑) : ℤ → ℚ))⁻¹ * B) i l) ≤ matrix_log_height B + 5 * card ν ^ 3) ∧
    ∀ w, ∃ Q ∈ 𝒬, (∀ i l, weighted_norm_adelic_transcendence_setup w (((B * Q.map ((↑) : ℤ → ℚ))⁻¹ * B) i l) ≤ 1) ∧ (w = none → ∀ i, ∑ l, |Q l i| ≤ 1)

def germ_span_basis_existence : Prop := ∀ (𝒢 : Germ ℚ) (a X L j : ℕ) (κ ν : Type) [Fintype κ] [Fintype ν]
  (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K), 𝒢.valuation_compatibility_state_machine_expansion a X L 4 → card ν ≤ a → j ≤ a → 𝒢.independent_pair_structure X L v →
  (∀ l, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L (Ψ l)) → (∀ ℓ : List κ, ℓ.length ≤ j → ∀ l, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + threshold_power a 3) (fold_derivations v ℓ (Ψ l))) ∧
    ∃ (m : ℕ) (ℓ : Fin m → List κ), (∀ i, (ℓ i).length < j) ∧
      Submodule.span 𝒢.K (Set.range fun i => fold_derivations v (ℓ i) ∘ Ψ) = derivation_span_submodule v Ψ j ∧
      (LinearIndependent ℚ fun i => 𝒢.z.val ∘ fold_derivations v (ℓ i) ∘ Ψ) ∧
      Submodule.span ℚ (Set.range fun i => 𝒢.z.val ∘ fold_derivations v (ℓ i) ∘ Ψ) = 𝒢.germ_rational_submodule v Ψ j

def germ_height_controlled_elements : Prop := ∀ (𝒢 : Germ ℚ) (a X L j : ℕ) (h : ℝ) (κ ν : Type) [Fintype κ] [Fintype ν]
  (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K), 𝒢.valuation_compatibility_state_machine_expansion a X L 5 → 4 * card ν ^ 4 ≤ a → j ≤ a → 𝒢.independent_pair_structure X L v →
  (∀ l, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L (Ψ l)) → submodule_bounded_height (𝒢.germ_rational_submodule v Ψ j) h → ∃ (n : ℕ) (f : Fin n → 𝒢.K),
    𝒢.lifting_hypotheses (4 * card ν ^ 4) X (L + threshold_power a 5) f ∧ (∀ k, logHeight₁ (𝒢.z.val (f k)) ≤ h + 5 * card ν ^ 3) ∧
      𝒢.germ_basis_condition f v Ψ j

def germ_approximation_bound : Prop := ∀ (𝒢 : Germ ℚ) (j : ℕ) (ι κ ν : Type) [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype ν]
  (f : ι → 𝒢.K) (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K) (E : Matrix κ κ ℚ) (w : Option Nat.Primes) (ε M : ℝ),
  (∀ k, f k ∈ 𝒢.z.A ∧ 𝒢.z.val (f k) ≠ 0 ∧ ∀ i, v i (f k) ∈ 𝒢.z.A) →
  (∀ ℓ : List κ, ℓ.length ≤ j → ∀ l, fold_derivations v ℓ (Ψ l) ∈ 𝒢.z.A) → (∀ i ≤ j, 𝒢.germ_basis_condition f v Ψ i) → 0 ≤ ε →
  (∀ i, witt_coefficient_filter_condition w ε (𝒢.z.val ∘ f) ((E * 𝒢.row_at_label v f) i)) → (∀ l, weighted_norm_adelic_transcendence_setup w (𝒢.z.val (Ψ l)) ≤ M) →
  ∀ ℓ : List κ, ℓ.length ≤ j → ∃ x : ν → ℚ,
    x - 𝒢.z.val ∘ fold_derivations (fun i => ∑ b, (E i b : 𝒢.K) • v b) ℓ ∘ Ψ ∈ 𝒢.germ_rational_submodule v Ψ ℓ.length ∧
      ∀ l, weighted_norm_adelic_transcendence_setup w (x l) ≤ M * (w.elim (card ν * ε) fun _ => 1) ^ ℓ.length

def linear_independent_height_bound_height_bound_roth_theorem : Prop := ∀ (ν τ : Type) [Fintype ν] (x : τ → ν → ℚ) (n : τ → ℕ) (j : ℕ) (ψ : ν → ℚ) (δ : ℝ), ψ ≠ 0 →
  0 < δ → (∀ w M, (∀ l, weighted_norm_adelic_transcendence_setup w (ψ l) ≤ M) → ∀ t, n t < j → ∃ y : ν → ℚ,
    y - x t ∈ Submodule.span ℚ (x '' {t' | n t' < n t}) ∧ ∀ l, weighted_norm_adelic_transcendence_setup w (y l) ≤ M * (w.elim δ fun _ => 1) ^ n t) →
  ∃ (m : ℕ) (t : Fin m → τ), (∀ i, n (t i) < j) ∧ LinearIndependent ℚ (x ∘ t) ∧
    Submodule.span ℚ (Set.range (x ∘ t)) = Submodule.span ℚ (x '' {t' | n t' < j}) ∧
      matrix_log_height (Matrix.of (x ∘ t)) ≤ m * logHeight ψ + (∑ i, n (t i) : ℕ) * Real.log δ + card ν ^ 2

def derivation_height_bound_height_bound_roth_theorem_2 : Prop := ∀ (𝒢 : Germ ℚ) (j : ℕ) (ι κ ν : Type) [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype ν]
  (f : ι → 𝒢.K) (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K) (ε : ℝ),
  (∀ k, f k ∈ 𝒢.z.A ∧ 𝒢.z.val (f k) ≠ 0 ∧ ∀ i, v i (f k) ∈ 𝒢.z.A) →
  (∀ ℓ : List κ, ℓ.length ≤ j → ∀ l, fold_derivations v ℓ (Ψ l) ∈ 𝒢.z.A) → (∀ i ≤ j, 𝒢.germ_basis_condition f v Ψ i) → 0 < ε →
  (∀ i k, ⁅v i, v k⁆ = 0) → 𝒢.z.val ∘ Ψ ≠ 0 → bounded_independent_span_condition (𝒢.z.val ∘ f) (𝒢.row_at_label v f) ε →
    let m := Module.finrank ℚ (𝒢.germ_rational_submodule v Ψ (j + 1))
    ∃ p : ℕ, (∀ j₀, (m - j₀ ^ card κ) * j₀ ≤ p) ∧
      submodule_bounded_height (𝒢.germ_rational_submodule v Ψ (j + 1)) (m * logHeight (𝒢.z.val ∘ Ψ) + p * Real.log (card ν * ε) + card ν ^ 2)

def stable_submodule_annihilated_by_derivations_height_bound_roth_theorem_2 : Prop := ∀ (𝒢 : Germ ℚ) (a X L j : ℕ) (h : ℝ) (κ ν : Type) [Fintype κ] [Fintype ν]
  (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K), 𝒢.valuation_compatibility_state_machine_expansion a X L 5 → card ν ≤ a → 0 < j → j < a → 𝒢.independent_pair_structure X L v →
  (∀ l, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L (Ψ l)) → submodule_bounded_height (𝒢.germ_rational_submodule v Ψ j) h → 𝒢.germ_rational_submodule v Ψ j = 𝒢.germ_rational_submodule v Ψ (j + 1) → 𝒢.germ_rational_submodule v Ψ j ≠ ⊤ →
    ∃ y : ν → 𝒢.K, y ≠ 0 ∧ ∑ l, y l * Ψ l = 0 ∧
      ∀ l, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + threshold_power a 5) (y l) ∧ logHeight₁ (𝒢.z.val (y l)) ≤ h ∧ ∀ i, v i (y l) = 0

def main_dichotomy_height_bound_roth_theorem : Prop := ∀ (𝒢 : Germ ℚ) (a a' k h j₀ X L r : ℕ) (J : ℝ) (ι ν : Type) [Fintype ι] [Fintype ν] (f : ι → 𝒢.K)
  (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K), 0 < k → k ≤ a → a + 16 * card ν ^ 6 * (h + 1) ≤ a' →
  2 * j₀ ^ r ≤ card ν → 2 * h * k < j₀ → 𝒢.fundamental_strip a' X L (L + threshold_power a' 6) J → 𝒢.bounded_by_iterate_transcendence_lift_instances a X L J f → 𝒢.independent_pair_structure X L v →
  LinearIndependent ℚ (𝒢.row_at_label v f).row → (∀ i k, ⁅v i, v k⁆ = 0) → 𝒢.lifting_hypotheses a' X L Ψ →
  logHeight (𝒢.z.val ∘ Ψ) ≤ h * J → 𝒢.germ_extension_condition a' X (L + threshold_power a' 6) J f v (J / k) ∨
    ∃ y : ν → 𝒢.K, y ≠ 0 ∧ ∑ l, y l * Ψ l = 0 ∧ ∀ l, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + threshold_power a' 6) (y l) ∧
      logHeight₁ (𝒢.z.val (y l)) ≤ (card ν * h + 1 : ℕ) * J ∧ ∀ i, v i (y l) = 0

def height_bound_to_roth : Prop := modular_forms_eisenstein_galois.product_formula_axiom → general_field_invertible_submatrix → vandermonde_nonsingular_exists_height_bound_roth_theorem_3 → affine_cover_data_matrix_quadratic_forms
def germ_closure_implies_span_basis : Prop := germ_closure_properties_height_bound_roth_theorem_2 → wit_jacobian_composition → germ_span_basis_existence
def germ_height_controlled_elements_existence : Prop := germ_closure_properties_height_bound_roth_theorem_2 → wit_jacobian_composition → affine_cover_data_matrix_quadratic_forms → germ_span_basis_existence → germ_height_controlled_elements
def implication_chain_germ_approximation : Prop := modular_forms_eisenstein_galois.product_formula_axiom → rational_smallness_equivalence → germ_approximation_bound
def implication_chain_linear_independent_height : Prop := modular_forms_eisenstein_galois.product_formula_axiom → linear_independent_height_bound_height_bound_roth_theorem
def implication_chain_derivation_height : Prop := germ_approximation_bound → linear_independent_height_bound_height_bound_roth_theorem → derivation_height_bound_height_bound_roth_theorem_2
def implication_chain_stable_submodule : Prop := germ_closure_properties_height_bound_roth_theorem_2 → wit_jacobian_composition → germ_span_basis_existence → stable_submodule_annihilated_by_derivations_height_bound_roth_theorem_2
def implication_chain_main_dichotomy : Prop := main_alternative → germ_closure_properties_height_bound_roth_theorem_2 → germ_span_basis_existence → germ_height_controlled_elements → derivation_height_bound_height_bound_roth_theorem_2 → stable_submodule_annihilated_by_derivations_height_bound_roth_theorem_2 → main_dichotomy_height_bound_roth_theorem
def iterated_derivative_pairing : Prop := general_field_invertible_submatrix → germ_closure_properties_height_bound_roth_theorem_2 → wit_jacobian_composition → germ_dual_derivations → main_dichotomy_height_bound_roth_theorem → germ_inductive_step_one

end bounded_height_framework_2.V.height_bound_roth_theorem
