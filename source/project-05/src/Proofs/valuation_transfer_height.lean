import Proofs.holomorphic_injectivity
import Proofs.additive_subgroup_approximation

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open NumberField Height Module MvPolynomial

def gluing_data_structure_derivation_height_main.group_structure_data.valuation_transfer_property_derivation_height_main_2 {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : gluing_data_structure_derivation_height_main ρ} (G : ω.group_structure_data) (N : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [Algebra k L] (O : ValuationSubring L), (N : L)⁻¹ ∈ O →
    ∀ (n : ℕ) (P : G.pointed_stalk_hom L) x y, n ≠ 0 → P.compatibility_condition_extension_data_boundedness x → (n • P).compatibility_condition_extension_data_boundedness y →
      (∃ o, ω.Λ o = ∅ ∧ y o ≠ 0 ∧ ∀ l, y l / y o ∈ O) → ∃ o, ω.Λ o = ∅ ∧ x o ≠ 0 ∧ ∀ l, x l / x o ∈ O

def uniform_valuation_transfer_derivation_height_main : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k) (ω : gluing_data_structure_derivation_height_main ρ)
    (G : ω.group_structure_data), G.valuation_transfer_property_derivation_height_main_3 → ∃ N₀, N₀ ≠ 0 ∧ ∀ N, N ≠ 0 → N₀ ∣ N → G.valuation_transfer_property_derivation_height_main_2 N

def bounded_height_solution_existence_derivation_height_main (A : ℕ → ℕ) : Prop :=
  ∀ (g N : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι ι' : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), aeval_scaling_coefficients ρ → ∀ (ω : gluing_data_structure_derivation_height_main ρ) (G : ω.group_structure_data), ω.derivation_vanishing_property_good_points_derivations →
    ω.ring_like_structure_on_relation → N ≠ 0 → N.primeFactors.card ≤ g → G.valuation_transfer_property_derivation_height_main_2 N → bounded_complexity_condition_derivation_height_main g θ ρ ω → G.polynomial_evaluation_condition_derivation_height_main g θ →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ζ : Fin (r + 1) → K), ω.good_point_condition_good_points_derivations o ζ →
    ∀ σ : ι' → MvPolynomial (Fin (r + 1)) k, aeval_scaling_coefficients σ → (∀ i, field_extension_data g θ (σ i)) →
    ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
      [IsScalarTower k F E] [IsAlgClosure F E] (P : G.pointed_stalk_hom E) (n : ℕ) (z : Fin (r + 1) → F), P.is_pull_family σ → n ≠ 0 →
      (n • P).compatibility_condition_extension_data_boundedness (fun l => algebraMap F E (z l)) →
      (∀ w : FinitePlace F, w N = 1 → ∃ b, ω.Λ b = ∅ ∧ ∀ l, w (z l) ≤ w (z b)) →
      ∃ (H : AddSubgroup (G.pointed_stalk_hom E)) (Q : G.pointed_stalk_hom E) (F' : IntermediateField F E) (_ : NumberField F')
        (y : Fin (r + 1) → F'), G.subgroup_transfer_condition (A (g + finrank ℚ F)) H ∧ Q.compatibility_condition_extension_data_boundedness (fun l => (y l : E)) ∧ P - Q ∈ H ∧
        (∀ b ∈ H, (Q + b).is_pull_family σ) ∧ finrank F F' ≤ A (g + finrank ℚ F) ∧
        logHeight y ≤ A (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)| + Real.log N)

end valuation_height_bounds_4.derivation_height_main
