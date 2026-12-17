module
public import Proofs.derivation_height_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open NumberField Module MvPolynomial

def derivation_density_condition (p : ∀ {r : ℕ}, (Fin (r + 1) → Finset (Fin (r + 1))) → Prop) : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), aeval_scaling_coefficients ρ →
  ∀ (ω : gluing_data_structure_derivation_height_main ρ) (G : ω.group_structure_data), ω.derivation_vanishing_property_good_points_derivations → ω.ring_like_structure_on_relation → p ω.Λ →
  ∀ (E K : Type) [Field E] [Field K] [Algebra k E] [IsAlgClosure k E] [Algebra E K] [Algebra k K]
    [IsScalarTower k E K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.base_point_condition o ξ →
    IntermediateField.adjoin E (Set.range ξ) = ⊤ → ∀ Γ : AddSubgroup (G.pointed_stalk_hom E), Γ.FG →
    (∀ q : MvPolynomial (Fin (r + 1)) E, aeval ξ q ≠ 0 → ∃ γ ∈ Γ, ∃ x, γ.compatibility_condition_extension_data_boundedness x ∧ eval x q ≠ 0 ∧
      ∀ q' : MvPolynomial (Fin (r + 1)) E, aeval ξ q' = 0 → eval x q' = 0) →
    derivation_image_spanned_by_finite_data (fun (D : Derivation E K K) a => ω.gen_element_of_index_schanuel_main_existence a o ξ D) fun _ => True

def finite_dim_subfield_existence : Prop :=
  ∀ (k : Type) [Field k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), aeval_scaling_coefficients ρ →
  ∀ (ω : gluing_data_structure_derivation_height_main ρ) (G : ω.group_structure_data) (E : Type) [Field E] [Algebra k E] [Algebra.IsAlgebraic k E]
    (Γ : AddSubgroup (G.pointed_stalk_hom E)), Γ.FG → ∃ F : IntermediateField k E, FiniteDimensional k F ∧
      ∀ γ ∈ Γ, ∀ x b, γ.compatibility_condition_extension_data_boundedness x → x b = 1 → ∀ l, x l ∈ F

def main_induction_scheme : Prop := ∀ p : ∀ {r : ℕ}, (Fin (r + 1) → Finset (Fin (r + 1))) → Prop,
  derivation_density_condition p → tensor_product_transcendence_degree → finitely_generated_coset_decomposition_derivation_height_main_2 p

end valuation_height_bounds_4.derivation_height_main
