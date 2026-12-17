import Proofs.bounded_integral_coefficients

noncomputable section

open MvPolynomial

namespace derivation_frame_existence

def finite_homogeneous_substitution_property_derivation_frame_existence_3 : Prop := ∀ (n d : ℕ), 3 ≤ d → ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (T : Finset Ω),
  ∃ s : Finset (MvPolynomial (Fin n) Ω), ∀ F : MvPolynomial (Fin n) (Subring.closure (T : Set Ω)), F.IsHomogeneous d →
    nondegenerate_polynomial F → ∃ g : GL (Fin n) Ω, subst g.val (map (Subring.subtype _) F) ∈ s

def valuation_frame_finiteness_property : Prop := ∀ (K ι : Type) [Field K] [CharZero K] [Finite ι] (s p m : ℕ) (x : ι → K)
  (ψ : Fin s → MvPolynomial ι ℚ) (τ : Fin p → K) (f : K), IntermediateField.adjoin ℚ (Set.range x) = ⊤ →
  (∃ l, aeval x (ψ l) ≠ 0) → AlgebraicIndependent ℚ τ → f ≠ 0 → (∀ O : ValuationSubring K, Over ℚ O → ∃ ρ,
    Frame ℚ O {z | ((∀ i, x i ∈ O) ∧ ∃ l, O.valuation (aeval x (ψ l)) = 1) → O.valuation z = 1} τ ρ ∧
      ∀ i, f * one_2 τ i * ρ ^ m ∈ O) →
  ∃ (u : MvPolynomial ι ℚ) (w : Fin p → MvPolynomial ι ℚ), aeval x u ≠ 0 ∧ (∀ a, aeval x (w a) = aeval x u * τ a) ∧
    ∀ (F : Type) [Field F] [CharZero F] (T : Finset F), (⊤ : IntermediateField ℚ F).FG →
      {v : Fin p → F | ∃ y : ι → F, (∀ P : MvPolynomial ι ℚ, aeval x P = 0 → aeval y P = 0) ∧ aeval y u ≠ 0 ∧
        (∀ O : ValuationSubring F, (∀ c ∈ T, c ∈ O) → (∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (ψ l)) = 1) ∧
          ∀ a, v a = aeval y (w a) / aeval y u}.Finite

def linear_substitution_finiteness_property : Prop := ∀ (n d p : ℕ) (K : Type) [Field K] [CharZero K] (x : bounded_multi_indices n d → K) (τ : Fin p → K)
  (g : GL (Fin n) (AlgebraicClosure K)) (Q : subexponential_growth_ultrafilter_limit_independence n → Polynomial (MvPolynomial (Fin p) ℚ))
  (u₀ : MvPolynomial (bounded_multi_indices n d) ℚ) (w : Fin p → MvPolynomial (bounded_multi_indices n d) ℚ),
  IntermediateField.adjoin ℚ (Set.range x) = ⊤ → (∀ a, aeval x (w a) = aeval x u₀ * τ a) →
  (∀ α, aeval τ (Q α).leadingCoeff ≠ 0 ∧ (Q α).eval₂ ((algebraMap K (AlgebraicClosure K)).comp
    (aeval τ : MvPolynomial (Fin p) ℚ →ₐ[ℚ] K).toRingHom)
      ((subst g.val (map (algebraMap K (AlgebraicClosure K)) (degree_bounded_polynomial x))).coeff α) = 0) →
  ∃ u : MvPolynomial (bounded_multi_indices n d) ℚ, aeval x u ≠ 0 ∧ ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (v : Fin p → Ω),
    ∃ s : Finset (MvPolynomial (Fin n) Ω), ∀ y : bounded_multi_indices n d → Ω,
      (∀ P : MvPolynomial (bounded_multi_indices n d) ℚ, aeval x P = 0 → aeval y P = 0) → aeval y (u * u₀) ≠ 0 →
      (∀ a, v a = aeval y (w a) / aeval y u₀) → ∃ h : GL (Fin n) Ω, subst h.val (degree_bounded_polynomial y) ∈ s

def valuation_substitution_finiteness_property : Prop := ∀ (n d : ℕ) (K : Type) [Field K] [CharZero K] (x : bounded_multi_indices n d → K), 3 ≤ d →
  IntermediateField.adjoin ℚ (Set.range x) = ⊤ → ∃ u : MvPolynomial (bounded_multi_indices n d) ℚ, aeval x u ≠ 0 ∧
    ∀ (F Ω : Type) [Field F] [CharZero F] [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] (T : Finset F),
      (⊤ : IntermediateField ℚ F).FG → ∃ s : Finset (MvPolynomial (Fin n) Ω), ∀ y : bounded_multi_indices n d → F,
        (∀ O : ValuationSubring F, (∀ c ∈ T, c ∈ O) → ramification_condition_ramification_uniformization O (degree_bounded_polynomial y)) →
        (∀ P : MvPolynomial (bounded_multi_indices n d) ℚ, aeval x P = 0 → aeval y P = 0) → aeval y u ≠ 0 →
          ∃ h : GL (Fin n) Ω, subst h.val (map (algebraMap F Ω) (degree_bounded_polynomial y)) ∈ s

structure second_branch_implication_chain : Prop where
  implies_finite : subst_operational_identities → linear_substitution_finiteness_property
  h_valuation_finite : nullstellensatz_certificates_exist → subst_operational_identities → integral_model_coefficient_characterization → main_frame_existence_theorem → valuation_frame_finiteness_property → linear_substitution_finiteness_property → valuation_substitution_finiteness_property
  finite_homogeneous_substitution_property_homogenization_finiteness : subst_operational_identities → valuation_substitution_finiteness_property → finite_homogeneous_substitution_property_derivation_frame_existence_3

theorem main_finiteness_conclusion (l : second_branch_implication_chain) (e : nullstellensatz_certificates_exist) (s : subst_operational_identities) (g : integral_model_coefficient_characterization) (f : main_frame_existence_theorem) (x : valuation_frame_finiteness_property) :
    finite_homogeneous_substitution_property_derivation_frame_existence_3 := l.finite_homogeneous_substitution_property_homogenization_finiteness s (l.h_valuation_finite e s g f x (l.implies_finite s))

end derivation_frame_existence
