import Proofs.system_prop_transfer

noncomputable section

open scoped LaurentSeries
open IsLocalRing NumberField

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting
open Cone

def integral_closure_property_integral_covering_and_lifting : Prop := ∀ (K₁ K : Type) [Field K₁] [Field K] [Algebra K₁ K] (V : ValuationSubring K) (y : K)
  (F : Polynomial K₁), IntermediateField.adjoin K₁ {y} = ⊤ → F.Monic → (∀ i, algebraMap K₁ K (F.coeff i) ∈ V) →
  Polynomial.aeval y F = 0 → V.valuation (Polynomial.aeval y F.derivative) = 1 → V.valuation (y - 1) < 1 →
    ∀ h ∈ V, ∃ a : K₁, V.valuation (h - algebraMap K₁ K a) < 1

def integral_closure_condition_integral_closure_valuation_correspondence : Prop := ∀ (L K : Type) [Field L] [Field K] (O : ValuationSubring L) (g : ℕ) (D : step_function_structure_matrix_step_filtration_foundations O g)
  [Algebra (D.map O.subtype).ring K] [IsFractionRing (D.map O.subtype).ring K], D.good_hypotheses →
  ∃ (V : ValuationSubring K) (red : V →+* (ResidueField O)⸨X⸩), (∀ h, red h = 0 ↔ V.valuation (h : K) < 1) ∧
    ∀ y : (D.map O.subtype).ring, (algebraMap _ K y ∈ V ↔ bounded_support_step O y.1) ∧
      (∀ y₀ ∈ D.ring, y₀.map O.subtype = y.1 → ∃ h : V, (h : K) = algebraMap _ K y ∧ red h = y₀.map (residue O)) ∧
      (y ≠ 0 → ∃ (a : L) (y₀ : O⸨X⸩), y₀ ∈ D.ring ∧ y₀.map (residue O) ≠ 0 ∧ y.1 = a • y₀.map O.subtype)

def discriminant_isomorphism_transfer : Prop := ∀ (L : Type) [Field L] (O : ValuationSubring L) (g : ℕ) (D : step_function_structure_matrix_step_filtration_foundations O g) (D' : step_function_structure_matrix_step_filtration_foundations L g)
  (Φ : L⸨X⸩ ≃ₐ[L] L⸨X⸩), 0 < g → IsUnit (small g : O) → D.good_hypotheses → D'.good_hypotheses → D'.sub_equiv_mapped_inductive → (D.map O.subtype).matroid_isomorphism D' 1 Φ →
    (∀ p ∈ tail_index_range g, O.valuation (D'.c p.1 p.2) < 1) → (D.map (residue O)).axiomatic_witness_structure

def unitary_approximation_setup : Prop := ∀ g S₀ Q co cell, 0 < g → system_compatibility g S₀ Q co cell → ∀ (L : Type) [Field L] [CharZero L],
  (∀ C : step_function_structure_matrix_step_filtration_foundations L g, C.period_matrix_structure S₀ → (Q.is_cone_point (C.pad_with_one co) ↔ C.discriminant_divisibility_discriminant_fiber_algebra fun _ : Unit => 1) ∧
    (∀ S : Subring L, IsUnit (small g : S) → (∀ p, C.pad_with_one co p ∈ S) → ∃ C₀ : step_function_structure_matrix_step_filtration_foundations S g, C₀.period_matrix_structure S₀ ∧ C₀.map S.subtype = C) ∧
    (Q.bounded_orbit_point (C.pad_with_one co) → ∃ (r : ℕ) (C' : Fin r → step_function_structure_matrix_step_filtration_foundations L g), C.parametrizes_all C')) ∧
  (∀ C C' : step_function_structure_matrix_step_filtration_foundations L g, C.good_hypotheses → C'.good_hypotheses → C.sub_equiv_mapped_inductive → C'.sub_equiv_mapped_inductive → C.cardinality_delta_norm_bounds = C'.cardinality_delta_norm_bounds → C.pad_with_one co = C'.pad_with_one co → C = C') ∧
  ∀ (O : ValuationSubring L) (D : step_function_structure_matrix_step_filtration_foundations L g) S, IsUnit (small g : O) → D.good_hypotheses → D.sub_equiv_mapped_inductive → D.cardinality_delta_norm_bounds = cell S →
    (∀ p, D.pad_with_one co p ∈ O) → ∃ D₀ : step_function_structure_matrix_step_filtration_foundations O g, D₀.good_hypotheses ∧ D₀.map O.subtype = D ∧
      ((∃ l, O.valuation (MvPolynomial.aeval (D.pad_with_one co) (Q.δ S l)) = 1) ↔ D₀.discriminant_divisibility_discriminant_fiber_algebra fun _ : Unit => 1)

def coherent_pair_property : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C D : step_function_structure_matrix_step_filtration_foundations R g), 0 < g → C.good_hypotheses →
  (∀ (μ : Rˣ) C' D' S b, C.scale_constraints μ C' → D.scale_constraints μ D' → C.valid_transition S b D → ∃ b', C'.valid_transition S b' D') ∧
  (∀ μ Φ, D.good_hypotheses → C.matroid_isomorphism D μ Φ → (C.discriminant_divisibility_discriminant_fiber_algebra fun _ : Unit => 1) → D.discriminant_divisibility_discriminant_fiber_algebra fun _ : Unit => 1) ∧
  ((C.discriminant_divisibility_discriminant_fiber_algebra fun _ : Unit => 1) → ∀ (L : Type) [Field L] (ρ : R →+* L), ¬ (C.map ρ).axiomatic_witness_structure)

def main_system_definition : Prop := holds_for_all_encodings System.entropy_admissibility

def derivation_integral_closure : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E]
  (w : FinitePlace F) (O : Subring F), (∀ a, a ∈ O ↔ w a ≤ 1) → ∀ v ∈ adelic_structure.gen_set_at_j E {w},
  ∃ (O' K' L : Type) (_ : CommRing O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O')
    (_ : IsAdicComplete (maximalIdeal O') O') (_ : Field K') (_ : Algebra O' K') (_ : IsFractionRing O' K') (_ : Field L)
    (ρ : O →+* O') (ρ' : F →+* K') (τ : K' →+* L) (ι : E →+* L), (algebraMap O' K').comp ρ = ρ'.comp O.subtype ∧
      τ.comp ρ' = ι.comp (algebraMap F E) ∧ ∀ (a : E) (b : K'), ι a = τ b →
        (v a ≤ 1 ↔ b ∈ (algebraMap O' K').range) ∧ ∃ c : F, v a = v (algebraMap F E c)

def local_to_global_transfer_integral_covering_and_lifting : Prop := ∀ g S₀ Q co cell, 0 < g → system_compatibility g S₀ Q co cell → ∀ (F : Type) [Field F] [NumberField F]
  (C : step_function_structure_matrix_step_filtration_foundations F g) (S : Set (FinitePlace F)), C.period_matrix_structure S₀ → (∀ w ∉ S, ∃ (O : Subring F) (D : step_function_structure_matrix_step_filtration_foundations O g) (μ : Fˣ)
    (Ψ : F⸨X⸩ ≃ₐ[F] F⸨X⸩), (∀ a, a ∈ O ↔ w a ≤ 1) ∧ D.good_hypotheses ∧ D.discriminant_divisibility_discriminant_fiber_algebra (fun _ : Unit => 1) ∧ C.matroid_isomorphism (D.map O.subtype) μ Ψ) →
    Q.cover_condition (C.pad_with_one co) S

def chart_valuation_bound_transfer : Prop := ∀ (n : ℕ) (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (U : structure_with_polynomial_data X n)
  (V : structure_with_polynomial_data Y 1) (ι : Y → X) (A : dynamical_system_data X) (ψ θ : X → ℝ), U.valid_branch_chart → V.valid_branch_chart → ContinuousOn ι V.Ω →
  Set.MapsTo ι V.Ω U.Ω → (∀ i, V.polynomial_growth_holomorphic fun y => U.p (ι y) i) → U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation ψ → U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation θ → U.Le 0 θ → A.meromorphic_order_bound U ψ →
  A.trivial_order_condition U θ → V.Le (θ ∘ ι) 0 → V.Le (ψ ∘ ι) 0 ∧ V.Le 0 (ψ ∘ ι)

def reduced_arithmetic_data : Prop := main_system_definition ∧ epsilon_bound_propagation ∧ system_property_transfer_prop ∧ prop_implication_i_statement

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting
