import Proofs.transcendence_valuation_bounds_4

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.N
open MvPolynomial matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds
variable {σ L : Type} [Field L] [CharZero L] (T : σ → L)

def rep_compatible_with_ring_map (𝔪 : Ideal (over_element_in_subring T)) (O : ValuationSubring L) : Prop := (∃ π, Prime π ∧ Over (eval_ring_hom_transcendence_valuation_bounds_3 T) π O) ∧
  ∀ a : over_element_in_subring T, O.valuation a < 1 → a ∈ 𝔪
def good_point_structure_analytic_rigidity_jet_transfer (𝔪 : Ideal (over_element_in_subring T)) (f : L) : Prop := ∃ a : over_element_in_subring T, a ∉ 𝔪 ∧ (a : L) ∈ IntermediateField.adjoin (kernel_sub T) {f} ∧ a * f ∈ over_element_in_subring T
def submodule_extension_structure (O : ValuationSubring L) (K : IntermediateField (kernel_sub T) L) : Prop := ∀ ι : K →ₐ[kernel_sub T] L,
  (∀ b : K, (b : L) ∈ over_element_in_subring T → O.valuation (ι b - b) < 1) → ∀ b, ι b = b
def holds_free_lattice_evaluation (P : ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L], (σ → L) → Prop) : Prop :=
  ∀ (σ L : Type) [Fintype σ] [Nonempty σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L), IsTranscendenceBasis ℚ T → P σ L T

def prime_ideal_intersection_property_analytic_structural_axioms : Prop := holds_free_lattice_evaluation fun _ _ _ _ _ T => ∀ (𝔪 : Ideal (over_element_in_subring T)) f, 𝔪.IsPrime → (∀ O, rep_compatible_with_ring_map T 𝔪 O → f ∈ O) → good_point_structure_analytic_rigidity_jet_transfer T 𝔪 f
def ring_homomorphism_transfer : Prop := holds_free_lattice_evaluation fun _ L _ _ _ T => ∀ (O : ValuationSubring L) π (K : IntermediateField (kernel_sub T) L) [FiniteDimensional (kernel_sub T) K]
  (δ : Derivation ℤ L L), Prime π → Over (eval_ring_hom_transcendence_valuation_bounds_3 T) π O → submodule_extension_structure T O K → (∀ i, δ (T i) ∈ O) → ∀ b ∈ K, b ∈ O → δ b ∈ O
def embedding_difference_integrality : Prop := holds_free_lattice_evaluation fun σ L _ _ _ T => ∀ (𝔪 : Ideal (over_element_in_subring T)) (K : IntermediateField (kernel_sub T) L) [FiniteDimensional (kernel_sub T) K]
  (ι ι' : K →ₐ[kernel_sub T] L) (η : K) (Q : Polynomial (MvPolynomial σ ℤ)) (ν : σ →₀ ℕ), 𝔪.IsPrime →
  (∀ O, rep_compatible_with_ring_map T 𝔪 O → submodule_extension_structure T O ι.fieldRange ∧ submodule_extension_structure T O ι'.fieldRange) → (η : L) ∈ over_element_in_subring T → Q.eval₂ (eval_ring_hom_transcendence_valuation_bounds_3 T) (ι η - ι' η) = 0 →
  ν.degree = (Q.coeff 0).totalDegree → (((∏ i, (ν i).factorial : ℕ) * (Q.coeff 0).coeff ν : ℤ) : over_element_in_subring T) ∉ 𝔪 →
    ∃ (b : K) (c : over_element_in_subring T), (b : L) ∈ over_element_in_subring T ∧ (c : L) = ι b - ι' b ∧ c ∉ 𝔪
def automorphism_power_factorization_analytic_structural_axioms : Prop := holds_free_lattice_evaluation fun σ L _ _ _ T => ∀ (i₀ : σ) (E : ℕ) (O : ValuationSubring L) (s : Finset L) (ι : L ≃+* L), 0 < E →
  Over (eval_ring_hom_transcendence_valuation_bounds_3 T) (X i₀) O → (∀ i, ι (T i) = T i) → (∀ b ∈ over_element_in_subring T, O.valuation (ι b - b) < 1) → ∃ κ : L ≃+* L,
    κ (T i₀ ^ E) = T i₀ ^ E ∧ (∀ i, i ≠ i₀ → κ (T i) = T i) ∧ (∀ b ∈ over_element_in_subring T, O.valuation (κ b - b) < 1) ∧ ∀ b ∈ s, ι b = (κ ^ E) b
def transfer_property_matrix_determinant_diophantine_approximation : Prop := holds_free_lattice_evaluation fun σ L _ _ _ T => ∀ (i₀ : σ) (𝔪 : Ideal (over_element_in_subring T)) (φ : L) (A : ℕ), 𝔪.IsPrime → φ ≠ 0 →
  ((A.factorial : ℕ) : over_element_in_subring T) ∉ 𝔪 → (∀ O, rep_compatible_with_ring_map T 𝔪 O → submodule_extension_structure T O (IntermediateField.adjoin (kernel_sub T) {φ})) → good_point_structure_analytic_rigidity_jet_transfer T 𝔪 φ →
  good_point_structure_analytic_rigidity_jet_transfer T 𝔪 (T i₀ ^ A / φ) → ∃ a ≤ A, good_point_structure_analytic_rigidity_jet_transfer T 𝔪 (φ / T i₀ ^ a) ∧ good_point_structure_analytic_rigidity_jet_transfer T 𝔪 (T i₀ ^ a / φ)
def main_specialization_theorem_analytic_structural_axioms : Prop := ∀ (n : ℕ) (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : Fin n → K) (Φ : Finset (over_element_in_subring x)),
  IsTranscendenceBasis ℚ x → 0 ∉ Φ → ∃ (Ψ : Finset (over_element_in_subring x)) (𝒯 : Finset (Fin n → over_element_in_subring x)) (N e : ℕ), 0 ∉ Ψ ∧ Φ ⊆ Ψ ∧ 0 < N ∧ 0 < e ∧
  (∀ t ∈ 𝒯, IsTranscendenceBasis ℚ (fun i => (t i : K)) ∧ (∀ i, t i ∈ Ψ) ∧ ∀ ψ ∈ Ψ, (N * ψ : K) ∈ over_element_in_subring fun i => (t i : K)) ∧
  ∀ (W : ValuationSubring ℂ) (p : over_element_in_subring x →+* W) (ϖ : W) (a : over_element_in_subring x → ℕ) (A E : ℕ), 0 < E → ϖ ≠ 0 → W.valuation ϖ < 1 →
    (∀ ψ ∈ Ψ, a ψ ≤ A ∧ W.valuation (p ψ) = W.valuation ϖ ^ (e * E * a ψ)) → IsUnit ((N * (e * E * A).factorial : ℕ) : W) →
    ∃ t ∈ 𝒯, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Option (Fin n) → L) (j : K →+* L) (q : over_element_in_subring T →+* W),
      IsTranscendenceBasis ℚ T → (∀ i, j (t i) = T none ^ (e * E * a (t i)) * T (some i)) → (∀ h, q ⟨T none, h⟩ = ϖ) →
      (∀ (b : over_element_in_subring x) h, q ⟨j b, h⟩ = p b) → let 𝔪 := (IsLocalRing.maximalIdeal W).comap q
      ∀ φ ∈ Φ, good_point_structure_analytic_rigidity_jet_transfer T 𝔪 (j φ / T none ^ (e * E * a φ)) ∧ good_point_structure_analytic_rigidity_jet_transfer T 𝔪 (T none ^ (e * E * a φ) / j φ) ∧
        ∀ O, rep_compatible_with_ring_map T 𝔪 O → submodule_extension_structure T O (IntermediateField.adjoin (kernel_sub T) {j φ})

def spectral_gap_data (k : IntermediateField ℚ ℂ) (S : Set ℂ) (B : ℝ) : Prop := ∃ d : ℕ, 0 < d ∧ d ≤ B ∧
  ∀ a ∈ S, a ∈ k ∧ IsIntegral ℤ (d * a) ∧ ∀ τ : ℂ ≃+* ℂ, ‖τ a‖ ≤ B
def derivation_orbit_set {n : ℕ} (φ : Fin n → MvPowerSeries (Fin n) ℂ) (M : ℕ) : Set ℂ :=
  {a | ∃ i ν, ν.degree ≤ M ∧ a = MvPowerSeries.coeff ν (φ i)}
def bounded_coefficient_growth : Prop := ∀ (n : ℕ) (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (φ z : Fin n → MvPowerSeries (Fin n) ℂ)
  (Λ : Fin n → ℂ) (c₀ : ℕ), (∀ M, spectral_gap_data k (derivation_orbit_set φ M) (2 ^ (M + 2) ^ c₀)) → (∀ i, (φ i).constantCoeff = 0) →
  (∀ i, 2 ≤ (z i - MvPowerSeries.X i).order) → (∀ i, (z i).subst φ = Λ i • z i) →
  (∀ i (ν : Fin n →₀ ℕ), 2 ≤ ν.degree → ν.prod (fun j m => Λ j ^ m) ≠ Λ i) → ∃ c : ℕ,
    ∀ (ψ : Fin n → MvPowerSeries (Fin n) ℂ) (μ : Fin n → ℂ) (H M : ℕ), spectral_gap_data k (Set.range μ) (2 ^ H) →
      (∀ i, (ψ i).constantCoeff = 0) → (∀ i, (z i).subst ψ = μ i • z i) → spectral_gap_data k (derivation_orbit_set ψ M) (2 ^ (M + H + 2) ^ c)
def eigenform_growth_bound_property : Prop := ∀ (n : ℕ) (φ : Fin n → MvPowerSeries (Fin n) ℂ) (k₀ : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k₀],
  (∀ i, ∃ P : Polynomial (MvPolynomial (Fin n) k₀), P ≠ 0 ∧
    P.eval₂ (aeval (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) ℂ)).toRingHom (φ i) = 0) →
  ∃ (k : IntermediateField ℚ ℂ) (c : ℕ), FiniteDimensional ℚ k ∧ ∀ M, spectral_gap_data k (derivation_orbit_set φ M) (2 ^ (M + 2) ^ c)
end almost_complex_lattice_automorphic.N
