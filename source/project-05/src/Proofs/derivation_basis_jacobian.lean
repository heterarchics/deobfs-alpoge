module
public import Proofs.gluing_data_height_bound
public import Proofs.transcendence_wronskian_heights

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivations_and_power_series_independence
open NumberField Height Module MvPolynomial

structure number_field_data_structure_derivations_and_power_series_independence (k : Type) [Field k] [NumberField k] (r : ℕ) : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  [algebra : Algebra k K]
  ξ : Fin (r + 1) → K
  o : Fin (r + 1)
  one : ξ o = 1
  adjoin : IntermediateField.adjoin k (Set.range ξ) = ⊤
  n : ℕ
  D : Basis (Fin n) K (Derivation ℚ K K)
attribute [instance] number_field_data_structure_derivations_and_power_series_independence.field number_field_data_structure_derivations_and_power_series_independence.charZero number_field_data_structure_derivations_and_power_series_independence.algebra

namespace number_field_data_structure_derivations_and_power_series_independence
variable {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : number_field_data_structure_derivations_and_power_series_independence k r)
def valuation_compatibility_condition_derivation_basis_and_jacobian (G : Finset Z.K) {F : Type} [Field F] [Algebra k F] (z : Fin (r + 1) → F) (φ : bounded_height_framework.V.pointed_stalk_hom Z.K F) : Prop :=
  z Z.o ≠ 0 ∧ (∀ g ∈ G, g ∈ φ.A) ∧ (∀ l, Z.ξ l ∈ φ.A ∧ φ.val (Z.ξ l) = z l / z Z.o) ∧
    ∀ c : k, algebraMap k Z.K c ∈ φ.A ∧ φ.val (algebraMap k Z.K c) = algebraMap k F c
def base_change_index (b : Fin (r + 1)) : Subalgebra k Z.K := Algebra.adjoin k (Set.range fun l => Z.ξ l / Z.ξ b)
def braid_vector (u : Z.K) : Fin Z.n → Z.K := fun i => Z.D i u
def span_of_derivations_submodule (b : Fin (r + 1)) : Submodule (Z.base_change_index b) (Fin Z.n → Z.K) := Submodule.span _ (Z.braid_vector '' Z.base_change_index b)
def enlarged_derivations_submodule (t : Z.K) (e : ℕ) (b : Fin (r + 1)) : Submodule (Z.base_change_index b) (Fin Z.n → Z.K) :=
  Z.span_of_derivations_submodule b ⊔ Submodule.span _ {(t / Z.ξ b ^ e)⁻¹ • Z.braid_vector (t / Z.ξ b ^ e)}
def determinant_span_condition (t : Z.K) (e κ : ℕ) (f : Z.K) : Prop := ∀ b, Z.ξ b ≠ 0 → f / Z.ξ b ^ κ ∈ Submodule.span (Z.base_change_index b)
  {y | ∃ M : Matrix (Fin Z.n) (Fin Z.n) Z.K, (∀ i, M i ∈ Z.enlarged_derivations_submodule t e b) ∧ y = M.det}
variable {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
def submodule_x (ω : gluing_data ρ) (a : Fin ω.g) (δ : Derivation ℚ Z.K Z.K) : Z.K := ∑ l, aeval Z.ξ (ω.c a Z.o l) * δ (Z.ξ l)
def cross_product_symmetry {g : ℕ} (w : Fin g → Fin Z.n → Z.K) (I : Fin Z.n → Fin g) : Z.K := (Matrix.of fun i => w (I i)).det
end number_field_data_structure_derivations_and_power_series_independence

def uniform_boundedness_property_derivations_and_power_series_independence : Prop := ∀ (k : Type) [Field k] [NumberField k] (r : ℕ)
  (P : ℝ → ∀ (F : Type) [Field F] [Algebra k F], (Fin (r + 1) → F) → Prop),
  (∀ C C' (F : Type) [Field F] [Algebra k F] (z : Fin (r + 1) → F), C ≤ C' → P C F z → P C' F z) →
  (∀ Z : number_field_data_structure_derivations_and_power_series_independence k r, ∃ (G : Finset Z.K) (C : ℝ), ∀ (F : Type) [Field F] [Algebra k F] (z : Fin (r + 1) → F) (φ : bounded_height_framework.V.pointed_stalk_hom Z.K F), Z.valuation_compatibility_condition_derivation_basis_and_jacobian G z φ → P C F z) →
  ∃ C, ∀ (F : Type) [Field F] [Algebra k F] (z : Fin (r + 1) → F), z ≠ 0 → P C F z
def height_bound_for_homogeneous_polynomial : Prop := ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (Z : number_field_data_structure_derivations_and_power_series_independence k r)
  (s : MvPolynomial (Fin (r + 1)) k) (e κ : ℕ), s.IsHomogeneous e → aeval Z.ξ s ≠ 0 → ∀ (τ : Type) [Fintype τ] (f : τ → Z.K),
  (∀ i, Z.determinant_span_condition (aeval Z.ξ s) e κ (f i)) → ∀ d, ∀ ε > (0 : ℝ), ∃ (G : Finset Z.K) (C : ℝ),
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank ℚ F = d → ∀ (z : Fin (r + 1) → F) (φ : bounded_height_framework.V.pointed_stalk_hom Z.K F), Z.valuation_compatibility_condition_derivation_basis_and_jacobian G z φ →
      logHeight (fun i => φ.val (f i)) ≤ aux_h_list_length_sum z (aeval z s) e + (κ + ε) * logHeight z + C * (1 + Real.log |(discr F : ℝ)|)
def jacobian_nondegeneracy_property : Prop := ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k)
  (deg : ι → ℕ), (∀ i, (ρ i).IsHomogeneous (deg i)) → ∀ (ω : gluing_data ρ) (Z : number_field_data_structure_derivations_and_power_series_independence k r), (∀ i, aeval Z.ξ (ρ i) = 0) →
  (∀ a b, Z.ξ b ≠ 0 → (fun i => Z.submodule_x ω a (Z.D i)) ∈ Z.span_of_derivations_submodule b) ∧
  Submodule.span Z.K (Set.range fun a i => Z.submodule_x ω a (Z.D i)) = ⊤ ∧
  (ω.ring_like_structure_on_relation → ∀ a δ δ', δ (Z.submodule_x ω a δ') - δ' (Z.submodule_x ω a δ) = Z.submodule_x ω a ⁅δ, δ'⁆)
def lower_height_bound_property : Prop := ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (Z : number_field_data_structure_derivations_and_power_series_independence k r), 0 < Z.n →
  ∀ (g : ℕ) (w : Fin g → Fin Z.n → Z.K), (∀ a b, Z.ξ b ≠ 0 → w a ∈ Z.span_of_derivations_submodule b) → Submodule.span Z.K (Set.range w) = ⊤ →
  ∀ (s : MvPolynomial (Fin (r + 1)) k) (e : ℕ), 0 < e → s.IsHomogeneous e → aeval Z.ξ s ≠ 0 →
  ∃ (N : ℕ) (f : Fin N → Z.K) (G : Finset Z.K) (c C : ℝ), 0 < c ∧ (∀ i, Z.determinant_span_condition (aeval Z.ξ s) e 1 (f i)) ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F) (φ : bounded_height_framework.V.pointed_stalk_hom Z.K F), Z.valuation_compatibility_condition_derivation_basis_and_jacobian G z φ →
      (1 + c) * logHeight z ≤ logHeight (fun i => φ.val (f i)) + C * finrank ℚ F
def height_comparison_property_derivations_and_power_series_independence : Prop := ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (Z : number_field_data_structure_derivations_and_power_series_independence k r) (τ : Type) [Fintype τ]
  (f : τ → Z.K) (i₀ : τ), f i₀ ≠ 0 →
  (∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun i => f i / f i₀)) (Z.ξ l)) →
  ∃ (G : Finset Z.K) (C : ℝ), ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F) (φ : bounded_height_framework.V.pointed_stalk_hom Z.K F), Z.valuation_compatibility_condition_derivation_basis_and_jacobian G z φ →
    logHeight z ≤ C * (logHeight (fun i => φ.val (f i)) + finrank ℚ F)
def sphere_quadruple_bounds {k : Type} [Field k] [NumberField k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (ω : gluing_data ρ) (Z : number_field_data_structure_derivations_and_power_series_independence k r) : Prop := ∃ E : IntermediateField k Z.K, 0 < finrank Z.K Ω[Z.K⁄E] ∧
  finrank E (Submodule.span E (Set.range fun a =>
    ∑ l, aeval Z.ξ (ω.c a Z.o l) • KaehlerDifferential.D E Z.K (Z.ξ l))) ≤ finrank Z.K Ω[Z.K⁄E]
def algebraic_or_kahler_dichotomy : Prop := ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k)
  (deg : ι → ℕ), (∀ i, (ρ i).IsHomogeneous (deg i)) → ∀ (ω : gluing_data ρ), ω.ring_like_structure_on_relation → ∀ Z : number_field_data_structure_derivations_and_power_series_independence k r,
  (∀ i, aeval Z.ξ (ρ i) = 0) → let f := Z.cross_product_symmetry fun a i => Z.submodule_x ω a (Z.D i); ∀ I₀, f I₀ ≠ 0 →
  (∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun I => f I / f I₀)) (Z.ξ l)) ∨ sphere_quadruple_bounds ω Z
def kahler_case_vanishing_property : Prop := ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k)
  (deg : ι → ℕ), (∀ i, (ρ i).IsHomogeneous (deg i)) → ∀ (ω : gluing_data ρ) (Z : number_field_data_structure_derivations_and_power_series_independence k r), (∀ i, aeval Z.ξ (ρ i) = 0) →
  sphere_quadruple_bounds ω Z → ∃ G : Finset Z.K, ∀ (F : Type) [Field F] [Algebra k F] (z : Fin (r + 1) → F) (φ : bounded_height_framework.V.pointed_stalk_hom Z.K F), Z.valuation_compatibility_condition_derivation_basis_and_jacobian G z φ →
    ω.schneider_transcendence_height fun l => algebraMap F (AlgebraicClosure F) (z l)
def main_theorem_path_one_derivations_and_power_series_independence : Prop := uniform_boundedness_property_derivations_and_power_series_independence → height_bound_for_homogeneous_polynomial → jacobian_nondegeneracy_property → lower_height_bound_property → height_comparison_property_derivations_and_power_series_independence → main_height_bound_statement_derivations_and_power_series_independence
def main_theorem_path_two_derivations_and_power_series_independence : Prop := uniform_boundedness_property_derivations_and_power_series_independence → height_bound_for_homogeneous_polynomial → jacobian_nondegeneracy_property → height_comparison_property_derivations_and_power_series_independence → algebraic_or_kahler_dichotomy →
  kahler_case_vanishing_property → auxiliary_height_bound_statement_derivations_and_power_series_independence
end valuation_height_bounds_4.derivations_and_power_series_independence
