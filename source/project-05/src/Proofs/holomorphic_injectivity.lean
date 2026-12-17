module
public import Proofs.homogeneous_derivation_gluing

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open NumberField MvPolynomial

def gluing_data_structure_derivation_height_main.group_structure_data.valuation_transfer_property_derivation_height_main_3 {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : gluing_data_structure_derivation_height_main ρ} (G : ω.group_structure_data) : Prop :=
  ∃ T : Finset k, ∀ (L : Type) [Field L] [Algebra k L] (O : ValuationSubring L), (∀ t ∈ T, algebraMap k L t ∈ O) →
    ∀ (n : ℕ) (P : G.pointed_stalk_hom L) x y, n ≠ 0 → P.compatibility_condition_extension_data_boundedness x → (n • P).compatibility_condition_extension_data_boundedness y →
      (∃ o, ω.Λ o = ∅ ∧ y o ≠ 0 ∧ ∀ l, y l / y o ∈ O) → ∃ o, ω.Λ o = ∅ ∧ x o ≠ 0 ∧ ∀ l, x l / x o ∈ O

def finitely_generated_coset_decomposition_for_torque : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι ι' : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k),
    aeval_scaling_coefficients ρ → ∀ (ω : gluing_data_structure_derivation_height_main ρ) (G : ω.group_structure_data), ω.derivation_vanishing_property_good_points_derivations → ω.ring_like_structure_on_relation → G.valuation_transfer_property_derivation_height_main_3 →
    ∀ (E : Type) [Field E] [Algebra k E] [IsAlgClosure k E] (σ : ι' → MvPolynomial (Fin (r + 1)) E), aeval_scaling_coefficients σ →
    ∀ Γ Γ₀ : AddSubgroup (G.pointed_stalk_hom E), Γ₀.FG → (∀ γ ∈ Γ, ∃ n : ℕ, n ≠ 0 ∧ n • γ ∈ Γ₀) →
      ∃ s : Finset (G.pointed_stalk_hom E × AddSubgroup (G.pointed_stalk_hom E)), ∀ P, (P ∈ Γ ∧ P.is_pull_family σ) ↔ ∃ c ∈ s, P - c.1 ∈ c.2

end valuation_height_bounds_4.derivation_height_main
