module
public import Proofs.homogeneous_derivation_gluing

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open NumberField Height Module MvPolynomial derivations_and_power_series_independence

namespace gluing_data_structure_derivation_height_main
variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : gluing_data_structure_derivation_height_main ρ)
  {K : Type} [Field K] [Algebra k K]

def good_point_condition_good_points_derivations (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) : Prop :=
  ω.base_point_condition o ξ ∧ IntermediateField.adjoin k (Set.range ξ) = ⊤ ∧
    ∀ (L : Type) [Field L] [Algebra k L] (P : ω.pointed_stalk_hom L) (q : MvPolynomial (Fin (r + 1)) k) (m : ℕ),
      q.IsHomogeneous m → aeval ξ q = 0 → aeval P.1.rep q = 0

def derivation_valuation_condition_good_points_derivations (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (σ : ι' → MvPolynomial (Fin (r + 1)) k) : Prop :=
  ∀ (O : ValuationSubring K) (b : Fin (r + 1)), (∀ c, algebraMap k K c ∈ O) → ξ b ≠ 0 → (∀ l, ξ l / ξ b ∈ O) →
    ∃ (i : ι') (w : List (Derivation k K K)), (∀ D ∈ w, ∀ a, ω.gen_element_of_index_schanuel_main_existence a o ξ D ∈ (algebraMap k K).range) ∧
      1 ≤ O.valuation (w.foldr (fun D f => D f) (aeval (fun l => ξ l / ξ b) (σ i)))

def hermite_reduction_conditions (ξ : Fin (r + 1) → K) (s : MvPolynomial (Fin (r + 1)) k) : Prop :=
  ∀ b, ω.Λ b = ∅ → ξ b ≠ 0 → (RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) ⊔ Ideal.span {s}).IsRadical

def transcendence_degree_bound_good_points_derivations (K : Type) [Field K] [Algebra k K] (σ : ι' → MvPolynomial (Fin (r + 1)) k) : Prop :=
  ∀ (L : Type) [Field L] [Algebra k L] (b : Fin (r + 1)) (x : Fin (r + 1) → L), ω.base_point_condition b x →
    (∀ i, aeval x (σ i) = 0) → Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) + 2 ≤ Algebra.trdeg k K

end gluing_data_structure_derivation_height_main

def height_bound_single_polynomial : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) [Finite ι] (ρ : ι → MvPolynomial (Fin (r + 1)) k),
    aeval_scaling_coefficients ρ → ∀ (ω : gluing_data_structure_derivation_height_main ρ) (G : ω.group_structure_data), ω.derivation_vanishing_property_good_points_derivations → ω.ring_like_structure_on_relation →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.good_point_condition_good_points_derivations o ξ →
    ∀ (s : MvPolynomial (Fin (r + 1)) k) (e : ℕ), s.IsHomogeneous e → ω.hermite_reduction_conditions ξ s → ω.derivation_valuation_condition_good_points_derivations o ξ (fun _ : Unit => s) →
    ∀ ε > (0 : ℝ), ∃ (q : MvPolynomial (Fin (r + 1)) k) (m : ℕ) (A : ℝ) (B : ℕ → ℝ), q.IsHomogeneous m ∧ aeval ξ q ≠ 0 ∧
      ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
        [IsScalarTower k F E] [IsAlgClosure F E] (z : Fin (r + 1) → F) (P : G.pointed_stalk_hom E),
        P.compatibility_condition_extension_data_boundedness (fun l => algebraMap F E (z l)) →
        (∃ H : AddSubgroup (G.pointed_stalk_hom E), Infinite H ∧ ∀ b ∈ H, (P + b).is_pull_family fun _ : Unit => q) ∨
          (e - ε) * logHeight z ≤ aux_h_list_length_sum z (aeval z s) e + A * ω.restricted_log_height_good_points_derivations z +
            B (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def height_bound_multiple_polynomials : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) [Finite ι] (ρ : ι → MvPolynomial (Fin (r + 1)) k),
    aeval_scaling_coefficients ρ → ∀ (ω : gluing_data_structure_derivation_height_main ρ) (G : ω.group_structure_data), ω.derivation_vanishing_property_good_points_derivations → ω.ring_like_structure_on_relation →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.good_point_condition_good_points_derivations o ξ →
    ∀ (ι' : Type) [Finite ι'] (σ : ι' → MvPolynomial (Fin (r + 1)) k) (e : ℕ), (∀ i, (σ i).IsHomogeneous e) →
    ω.transcendence_degree_bound_good_points_derivations K σ → ω.derivation_valuation_condition_good_points_derivations o ξ σ →
    ∀ ε > (0 : ℝ), ∃ (q : MvPolynomial (Fin (r + 1)) k) (m : ℕ) (A : ℝ) (B : ℕ → ℝ), q.IsHomogeneous m ∧ aeval ξ q ≠ 0 ∧
      ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
        [IsScalarTower k F E] [IsAlgClosure F E] (z : Fin (r + 1) → F) (P : G.pointed_stalk_hom E),
        P.compatibility_condition_extension_data_boundedness (fun l => algebraMap F E (z l)) →
        (∃ H : AddSubgroup (G.pointed_stalk_hom E), Infinite H ∧ ∀ b ∈ H, (P + b).is_pull_family fun _ : Unit => q) ∨
          (e - ε) * logHeight z ≤ logHeight (fun i => aeval z (σ i)) + A * ω.restricted_log_height_good_points_derivations z +
            B (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def derivation_condition_holds : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) [Finite ι] (ρ : ι → MvPolynomial (Fin (r + 1)) k),
    aeval_scaling_coefficients ρ → ∀ (ω : gluing_data_structure_derivation_height_main ρ) (_ : ω.group_structure_data), ω.derivation_vanishing_property_good_points_derivations → ω.ring_like_structure_on_relation →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.good_point_condition_good_points_derivations o ξ →
    (∀ b, ω.Λ b = ∅) → ∀ (ι' : Type) (σ : ι' → MvPolynomial (Fin (r + 1)) k), aeval_scaling_coefficients σ →
      (∃ i, aeval ξ (σ i) ≠ 0) → ω.derivation_valuation_condition_good_points_derivations o ξ σ

end valuation_height_bounds_4.derivation_height_main
