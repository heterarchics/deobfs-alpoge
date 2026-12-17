module
public import Proofs.hasse_derivative_valuation

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.V.height_bound_roth_theorem
open Matrix bounded_height_framework_2.V.primcodable_structure
open Fintype (card)

namespace Germ
variable {F : Type} [Field F] (𝒢 : Germ F)

def germ_hypothesis_bundle (a a' X L r : ℕ) {ι γ β : Type} [Fintype ι] [Fintype γ] [Fintype β] (ξ : ι → 𝒢.K)
    (y : γ → 𝒢.K) (I : Fin r → ι) (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) :
    Prop :=
  tower_exponent_bound_height_bound_roth_theorem r a ^ 2 ≤ a' ∧ 𝒢.s ≤ a ∧ 𝒢.valuation_compatibility_state_machine_expansion a' X L 6 ∧ 𝒢.lifting_hypotheses a X L ξ ∧ 𝒢.is_t_function_of_n X L v u ∧
    card γ ≤ a ∧ (∀ k, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L (y k) ∧ ∃ c : ℚ, 𝒢.z.val (y k) = c) ∧
    (∀ k, ∃ c : ℚ, 𝒢.z.val (ξ (I k)) = c) ∧ (∀ i k, v i (y k) = 0) ∧ wronskian_determinant_diophantine_approximation_framework_2_2 v (ξ ∘ I) ≠ 0 ∧
    LinearIndependent F (𝒢.row_at_label u y).row ∧ algebraic_over_adjoined a y (ξ ∘ I) ξ

def germ_approximation_property (b : ℕ) {γ ι μ : Type} {r : ℕ} (y : γ → 𝒢.K) (t : Fin r → 𝒢.K) (ξ : ι → 𝒢.K)
    (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (f : μ → 𝒢.K) : Prop :=
  ∀ v' : Fin r → Derivation ℚ (AlgebraicClosure 𝒢.K) (AlgebraicClosure 𝒢.K),
    (∀ i g, v' i (algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) g) = algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) (v i g)) →
    ∀ (O : ValuationSubring (AlgebraicClosure 𝒢.K)) (𝒲 : valuation_subring_structure O b)
      (D : Derivation ℚ (AlgebraicClosure 𝒢.K) (AlgebraicClosure 𝒢.K)),
      (∀ P : MvPolynomial (γ ⊕ Fin r) ℤ, bounded_height_number_field_conditions b P →
        algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) (MvPolynomial.aeval (Sum.elim y t) P) = 0 ∨
          algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) (MvPolynomial.aeval (Sum.elim y t) P) ∈ 𝒲.H) →
      (∀ l, 𝒲.witt_congruence_pair D (algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) (f l))) →
        ∃ c : Fin r → AlgebraicClosure 𝒢.K, ∀ l, 𝒲.witt_congruence_pair (D + ∑ i, c i • v' i) (algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) (ξ l))

def germ_archimedean_bound (n M : ℕ) {ι μ κ β : Type} [Fintype κ] [Fintype β] (ξ : ι → 𝒢.K) (f : μ → 𝒢.K)
    (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) : Prop :=
  ∀ (w : AbsoluteValue F ℝ) (C : β → ℚ), let a := fun l => ((Rat.cast ∘ C) ᵥ* 𝒢.row_at_label u f) l / 𝒢.z.val (f l)
    let b := fun (C' : κ → F) l => (C' ᵥ* 𝒢.row_at_label v ξ + (Rat.cast ∘ C) ᵥ* 𝒢.row_at_label u ξ) l / 𝒢.z.val (ξ l)
    (∀ d : ℕ, (∀ j : ℕ, j ≠ 0 → 1 ≤ w j * j ^ d) → (∀ l, w (a l) ≤ 1) → ∃ C', ∀ l, w (b C' l) ≤ M ^ (d + 1)) ∧
    ∀ q : ℕ, q.Prime → n < q → IsNonarchimedean w → w q < 1 → (∀ l, w (a l) ≤ 1) → ∃ C', ∀ l, w (b C' l) ≤ 1

def germ_p_adic_refinement (n : ℕ) {ι μ κ β : Type} [Fintype κ] [Fintype β] (ξ : ι → 𝒢.K) (f : μ → 𝒢.K)
    (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) : Prop :=
  ∀ (w : AbsoluteValue F ℝ) (C : β → ℚ), let a := fun l => ((Rat.cast ∘ C) ᵥ* 𝒢.row_at_label u f) l / 𝒢.z.val (f l)
    let b := fun (C' : κ → F) l => (C' ᵥ* 𝒢.row_at_label v ξ + (Rat.cast ∘ C) ᵥ* 𝒢.row_at_label u ξ) l / 𝒢.z.val (ξ l)
    ∀ q : ℕ, q.Prime → n < q → IsNonarchimedean w → w q < 1 →
      ∀ ρ : ℚ, w (q * ρ) ≤ 1 → (∀ l, ∃ e : ℤ, w (𝒢.z.val (f l)) = w q ^ e ∧ w (a l - ρ * e) ≤ 1) →
        ∃ C', ∀ l, w (q * b C' l) ≤ 1 ∧ ∀ e : ℤ, w (𝒢.z.val (ξ l)) = w q ^ e → w (q * (b C' l - ρ * e)) < 1
end Germ

def germ_main_existence : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a a' X L r : ℕ) (ι γ β : Type)
  [Fintype ι] [Fintype γ] [Fintype β] (ξ : ι → 𝒢.K) (y : γ → 𝒢.K) (I : Fin r → ι)
  (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K), 𝒢.germ_hypothesis_bundle a a' X L r ξ y I v u →
    ∃ (N : ℕ) (τ : Fin N → MvPolynomial γ ℤ), let f := fun l => MvPolynomial.aeval y (τ l)
      (∀ l, bounded_height_number_field_conditions (tower_exponent_bound_height_bound_roth_theorem r a) (τ l)) ∧ 𝒢.lifting_hypotheses (2 * tower_exponent_bound_height_bound_roth_theorem r a) X (L + threshold_power a' 1) f ∧
        LinearIndependent F (𝒢.row_at_label u f).row ∧ 𝒢.germ_approximation_property (tower_exponent_bound_height_bound_roth_theorem r a) y (ξ ∘ I) ξ v f

def germ_archimedean_consequence : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a a' X L r N : ℕ)
  (ι γ β : Type) [Fintype ι] [Fintype γ] [Fintype β] (ξ : ι → 𝒢.K) (y : γ → 𝒢.K) (I : Fin r → ι)
  (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) (τ : Fin N → MvPolynomial γ ℤ),
  𝒢.germ_hypothesis_bundle a a' X L r ξ y I v u → let f := fun l => MvPolynomial.aeval y (τ l)
    (∀ l, bounded_height_number_field_conditions (tower_exponent_bound_height_bound_roth_theorem r a) (τ l)) → 𝒢.lifting_hypotheses (2 * tower_exponent_bound_height_bound_roth_theorem r a) X (L + threshold_power a' 1) f →
    LinearIndependent F (𝒢.row_at_label u f).row → 𝒢.germ_approximation_property (tower_exponent_bound_height_bound_roth_theorem r a) y (ξ ∘ I) ξ v f →
      𝒢.germ_archimedean_bound a' (X ^ size (L + threshold_power a' 6)) ξ f v u

def germ_p_adic_consequence : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a a' X L r N : ℕ)
  (ι γ β : Type) [Fintype ι] [Fintype γ] [Fintype β] (ξ : ι → 𝒢.K) (y : γ → 𝒢.K) (I : Fin r → ι)
  (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) (τ : Fin N → MvPolynomial γ ℤ),
  𝒢.germ_hypothesis_bundle a a' X L r ξ y I v u → let f := fun l => MvPolynomial.aeval y (τ l)
    (∀ l, bounded_height_number_field_conditions (tower_exponent_bound_height_bound_roth_theorem r a) (τ l)) → 𝒢.lifting_hypotheses (2 * tower_exponent_bound_height_bound_roth_theorem r a) X (L + threshold_power a' 1) f →
    LinearIndependent F (𝒢.row_at_label u f).row → 𝒢.germ_approximation_property (tower_exponent_bound_height_bound_roth_theorem r a) y (ξ ∘ I) ξ v f →
      𝒢.germ_p_adic_refinement a' ξ f v u

def germ_existence_from_axioms_height_bound_roth_theorem_2 : Prop := main_implication_framework.derivation_extension_to_algebraic_closure_derivation_valuation_extension_2 → germ_closure_properties_height_bound_roth_theorem_2 → wit_jacobian_composition → germ_dual_derivations → bounded_ideal_membership_degree → germ_main_existence
def germ_archimedean_from_axioms_height_bound_roth_theorem_3 : Prop := main_implication_framework.derivation_extension_to_algebraic_closure_derivation_valuation_extension_2 → general_field_invertible_submatrix → germ_closure_properties_height_bound_roth_theorem_2 → wit_jacobian_composition → germ_dual_derivations →
  germ_absolute_value_bound → valuation_subring_construction_height_bound_roth_theorem → germ_archimedean_consequence
def germ_p_adic_from_axioms : Prop := main_implication_framework.derivation_extension_to_algebraic_closure_derivation_valuation_extension_2 → general_field_invertible_submatrix → germ_closure_properties_height_bound_roth_theorem_2 → wit_jacobian_composition → germ_dual_derivations →
  valuation_subring_construction_height_bound_roth_theorem → germ_p_adic_consequence
def germ_final_assembly_height_bound_roth_theorem_2 : Prop := germ_main_existence → germ_archimedean_consequence → germ_p_adic_consequence → germ_linear_independent_polynomials

end bounded_height_framework_2.V.height_bound_roth_theorem
