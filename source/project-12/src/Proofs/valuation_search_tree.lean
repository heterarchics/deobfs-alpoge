import Proofs.valuation_dichotomy_cross_terms
import Proofs.kaehler_rank_formula

noncomputable section
namespace bounded_height_framework.valuation_dichotomy_main
open bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D)

def alg_indep_data_algebraic_independence_bounding (t : F) : Prop := is_special_element_valuation_dichotomy_main S.base_valuation t ∧ ∀ g, S.base_valuation (D g * t) ≤ S.base_valuation g * S.base_valuation (D t)
def set_derivative_valuation_condition (X : Set S.Dir) : Prop := ∃ t, alg_indep_data_algebraic_independence_bounding S t ∧ D t ≠ 0 ∧ ∀ g, g ≠ 0 → S.base_valuation (D g * t) = S.base_valuation g * S.base_valuation (D t) →
  ∀ d, valuation_int_part (S.w d g) - 1 ≤ valuation_int_part (S.w d (D g)) ∧ (0 ≤ valuation_int_part (S.w d g) → 0 ≤ valuation_int_part (S.w d (D g))) ∧
    (d ∈ X → valuation_int_part (S.w d g) ≤ valuation_int_part (S.w d (D g)))
def subalgebra_stability_property (q : F → F) (base : Set F) (d : S.Dir) : Prop :=
  ∃ R : Subalgebra K F, (∀ g ∈ base, g ∈ R ∧ g⁻¹ ∈ R) ∧
    ∀ g ∈ R, D g ∈ R ∧ S.δ d g ∈ R ∧ q g ∈ R ∧ 0 ≤ valuation_int_part (S.w d g)
def valuation_direction_compatibility (q : F → F) (closure_set : Set F) (d : S.Dir) : Prop :=
  ∃ v : Valuation F Γ, theory_with_continuous_lub K v ∧ (∃ t, valuation_int_part (v t) = 1) ∧
    (∀ g, D g ≠ 0 → (0 ≤ valuation_int_part (v g) → 0 ≤ valuation_int_part (v (D g))) ∧ -1 ≤ valuation_int_part (v (D g)) - valuation_int_part (v g)) ∧
    (∀ g, v (S.δ d g) ≤ v g ∧ v (q g) ≤ v g ^ 2) ∧
    ∀ g ∈ closure_set, valuation_int_part (S.w d g) = valuation_int_part (v g) ∧ (S.w d g ≤ 1 → v g ≤ 1)

variable (D) in
structure search_tree_structure (base : Set F) (T : (F → F) → (F → F) → Set F) where
  V : Type
  finite : Finite V
  root : V
  S : V → complex_structure_derivation_valuation_complex 2 K F D
  q : ∀ x, (S x).Dir → F → F
  frob : ∀ x d, q_add_mul_structure ((S x).w d) ((S x).δ d) (q x d)
  Edge : (Σ x, (S x).Dir) → (Σ x, (S x).Dir) → Prop
  symm : ∀ e e', Edge e e' → Edge e' e
  kinds : ∀ x d, (∃ e', Edge ⟨x, d⟩ e') ∨ subalgebra_stability_property (S x) (q x d) base d ∨
    valuation_direction_compatibility (S x) (q x d) (T ((S x).δ d) (q x d)) d
  edge : ∀ e e', Edge e e' → (S e.1).δ e.2 = (S e'.1).δ e'.2 ∧ q e.1 e.2 = q e'.1 e'.2 ∧ ∃ len : ℝ, 0 < len ∧
    ∀ g ∈ T ((S e.1).δ e.2) (q e.1 e.2), valuation_int_part ((S e'.1).w e'.2 g) = -valuation_int_part ((S e.1).w e.2 g) ∧
      log_cubed_bound ((S e'.1).w e'.2 g) = log_cubed_bound ((S e.1).w e.2 g) - len * valuation_int_part ((S e.1).w e.2 g) ∧
      ((S e.1).w e.2 g ≤ 1 ↔ (S e'.1).w e'.2 g ≤ 1)
  conn : ∀ x, Relation.ReflTransGen (fun y z => ∃ d d', Edge ⟨y, d⟩ ⟨z, d'⟩) root x
  total_coefficient_gap : ∀ x, Set (S x).Dir
  height : V → ℕ
  set_deriv_val_cond : ∀ x, set_derivative_valuation_condition (S x) (total_coefficient_gap x)
  side : ∀ e e', Edge e e' → e.2 ∈ total_coefficient_gap e.1 ∨ (total_coefficient_gap e'.1 = {e'.2} ∧ height e'.1 < height e.1)
  full : ∀ g ∈ base, ∀ h ∈ base, D (g / h) ≠ 0 → ∃ x d, (S x).w d g < (S x).w d h
  marks : ∀ v, theory_with_continuous_lub K v → (∃ g ∈ base, valuation_int_part (v g) ≠ 0) →
    ∃ x d, resolution_approximation_system 2 K (T ((S x).δ d) (q x d)) ((S x).w d) ((S x).δ d) v

variable (D) in
def search_tree_exists : Prop := ∀ (base : Set F) (T : (F → F) → (F → F) → Set F), base.Finite → (∀ δ q, (T δ q).Finite) →
  Nonempty (search_tree_structure D base T)

def main_conjunction_prop_valuation_dichotomy_main : Prop := schanuel_constants fun p _ _ _ _ D => p = 2 → derivation_kernel_condition D ∧ search_tree_exists D

end bounded_height_framework.valuation_dichotomy_main
