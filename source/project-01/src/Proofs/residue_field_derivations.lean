module
public import Proofs.dual_valuation_props

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.Dual.residue_field_derivations
open Module Polynomial IntermediateField
open scoped NNReal

variable {F : Type} [Field F]

abbrev short_element_data (v : Valuation F ℝ≥0) : Type := IsLocalRing.ResidueField v.valuationSubring

def residue_map_dual_number_valuation (v : Valuation F ℝ≥0) (x : F) (hx : v x ≤ 1) : short_element_data v :=
  IsLocalRing.residue v.valuationSubring ⟨x, (v.mem_valuationSubring_iff x).2 hx⟩

def derivation_kernel : Prop := ∀ (κ : Type) [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p] (g : ℕ)
  (t : Fin g → κ) (D : Fin g → Derivation ℤ κ κ), (∀ i j, D i (t j) = if i = j then 1 else 0) →
  Subfield.closure (Set.range (fun y : κ => y ^ p) ∪ Set.range t) = ⊤ →
  ∀ x, (∀ j, D j x = 0) → ∃ y, y ^ p = x

def residue_subalgebra : Prop := dual_valuation_prime_power_structure → dual_universal_property_single fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F)
  (h : dual_structure_full s v T), Subfield.closure (Set.range (fun y : short_element_data v => y ^ s.p) ∪
    Set.range fun i => residue_map_dual_number_valuation v (T i) (h.frame.mem i)) = ⊤

def dual_derivations_exist_on_residue_field_residue_field_derivations_2 : Prop := dual_kaehler_jacobian_transcendence → dual_universal_property_single fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F)
  (h : matrix_submodule_retraction v T), dual_place_compatibility s v → ∃ D : Fin g → Derivation ℤ (short_element_data v) (short_element_data v),
    (∀ i j, D i (residue_map_dual_number_valuation v (T j) (h.mem j)) = if i = j then 1 else 0) ∧
    ∀ (f : F) (hf : v f ≤ 1) (a : Fin g → F) (ha : ∀ j, v (a j) ≤ 1),
      KaehlerDifferential.D dual_algebraic_closure_Q F f = ∑ j, a j • KaehlerDifferential.D dual_algebraic_closure_Q F (T j) →
        ∀ j, D j (residue_map_dual_number_valuation v f hf) = residue_map_dual_number_valuation v (a j) (ha j)

end bounded_height_framework_2.gaussian_theta_transformations.Dual.residue_field_derivations
