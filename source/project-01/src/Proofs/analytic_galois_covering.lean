import Proofs.weighted_analytic_linearization
import Proofs.valuation_extension_poly

set_option autoImplicit false
noncomputable section
namespace analytic_galois_covering.approx_def
open Filter Topology Metric MvPolynomial reduction_valuation_roth IntermediateField

variable (S : graded_system ℂ)
def span_set : Set (S.ι → ℂ) := {x | S.is_pull_family x ∧ x ≠ 0}
def graded_submodule_family (G : (S.ι → ℂ) → ℝ) : Prop := ContinuousOn G (span_set S) ∧ ∃ C : ℝ, ∀ x ∈ span_set S, S.primrec_fst_of_tuple x ∈ span_set S ∧ G (S.primrec_fst_of_tuple x) = S.d * G x ∧
  |G x - Real.log ‖x‖| ≤ C ∧ ∀ c : ℂ, c ≠ 0 → G (c • x) = G x + Real.log ‖c‖
def standard_etale_chart_data (χ : E S.n → S.ι → ℂ) (z : E S.n) : Prop := AnalyticAt ℂ χ z ∧ Function.Bijective (fderiv ℂ (fun u => χ u ∘ Sum.inl) z) ∧
  map χ (𝓝 z) = 𝓝[span_set S] χ z
def admits_quadratic_bound : Prop := ∀ S : graded_system ℂ, (∃ G, graded_submodule_family S G) ∧ ∃ Δ ∉ S.I, IsPreconnected {x ∈ span_set S | eval x Δ ≠ 0} ∧ ∀ x ∈ span_set S, eval x Δ ≠ 0 →
  ∃ χ, χ (x ∘ Sum.inl) = x ∧ standard_etale_chart_data S χ (x ∘ Sum.inl)
structure morphism_data_spectral_diophantine_framework (h : S.R) where
  π : ℕ
  w : Fin S.n → ℝ
  A : E S.n ≃ E S.n
  ψ : E S.n → S.ι → ℂ
  reduction_map_nonvanishing_coefficient : 0 < π ∧ box_coordinate_data w A
  c_prime_is_valid : Differentiable ℂ ψ ∧ standard_etale_chart_data S ψ 0 ∧ ∀ z, ψ z ∈ span_set S ∧ S.primrec_fst_of_tuple^[π] (ψ z) = ψ (A z)
  off : ∀ j, eval (S.primrec_fst_of_tuple^[j] (ψ 0)) h ≠ 0
  den : ∀ q : E S.n → ℂ, AnalyticAt ℂ q 0 → (∀ᶠ z in 𝓝 0, (∃ i, ψ (A^[i] z) = ψ 0 ∧ standard_etale_chart_data S ψ (A^[i] z)) → q z = 0) → q =ᶠ[𝓝 0] 0
def orbit_boundedness : Prop := ∀ S : graded_system ℂ, ∀ h ∉ S.I, Nonempty (morphism_data_spectral_diophantine_framework S h)

variable {S} {Ω : Type} [Field Ω] [Algebra ℂ Ω] (y : ℤ → S.ι → Ω) {h : S.R} (l : morphism_data_spectral_diophantine_framework S h) (G : (S.ι → ℂ) → ℝ)
def adjoined_subalgebra : Subalgebra ℂ Ω := Algebra.adjoin ℂ {a | ∃ σ ∈ S.galois_group_of_sequence y, ∃ b i, a = σ (y b i)}
structure covering_data_structure_analytic_galois_covering where
  ι : adjoined_subalgebra y →ₐ[ℂ] E S.n → ℂ
  s : Ω ≃ₐ[ℂ] Ω
  r : ℕ
  β : E S.n → E r
  inj : Function.Injective ι ∧ ∀ a, Differentiable ℂ (ι a)
  h_shift_invariant : ∀ a i, a.1 = y 0 i → ι a = (l.ψ · i)
  sh : (∀ b, s ∘ y (b + l.π) = y b) ∧ ∀ a a', a'.1 = s a.1 → ι a' = ι a ∘ l.A
  sub : (∀ j, ∃ (a : ℝ) (P : MvPolynomial _ ℂ), P.IsWeightedHomogeneous l.w a ∧ ∀ z, β z j = eval z P) ∧
    (∀ z, Function.Surjective (fderiv ℂ β z)) ∧ (∀ z z', β z = β z' ↔ β (l.A z) = β (l.A z')) ∧ ∀ c, IsConnected (β ⁻¹' {c})
  monomial_real_component : sqrt_eight_lambda_eta (S.relation_data_fast_growing_bounds_algebraic y) (Set.range (y 0)) + r = S.n ∧ ∀ a a', a.1 / a'.1 ∈ S.relation_data_fast_growing_bounds_algebraic y → ∀ z z', β z = β z' → ι a z * ι a' z' = ι a z' * ι a' z
  val_compatibility : ∃ U ∈ 𝓝 (0 : E r), ∃ W, IsOpen W ∧ IsPreconnected (W ∩ span_set S) ∧ l.ψ 0 ∈ W ∧
    (∀ z, β z ∈ U → (l.ψ z ∈ W ↔ eval (l.ψ z) h ≠ 0) ∧ (l.ψ z ∈ W → standard_etale_chart_data S l.ψ z)) ∧ W ∩ span_set S ⊆ l.ψ '' (β ⁻¹' U) ∧
    IsCoveringMapOn (fun z : β ⁻¹' U => (⟨l.ψ z, (l.c_prime_is_valid.2.2 z).1⟩ : span_set S)) (Subtype.val ⁻¹' W)
def holds_free_lattice_evaluation (P : ∀ (S : graded_system ℂ) (Ω : Type) [Field Ω] [Algebra ℂ Ω], (ℤ → S.ι → Ω) → Prop) : Prop :=
  ∀ (S : graded_system ℂ) (Ω : Type) [Field Ω] [Algebra ℂ Ω] [IsAlgClosed Ω] y, S.polynomial_data_structure Ω → S.is_shift_invariant_sequence y → P S Ω y
def auxiliary_data_reduction : Prop := holds_free_lattice_evaluation fun S _ _ _ y => ∀ g ∉ S.I, ∃ h ∉ S.I, ∀ l : morphism_data_spectral_diophantine_framework S (h * g), ∃ l' : morphism_data_spectral_diophantine_framework S h, l'.ψ = l.ψ ∧ l'.A = l.A ∧ Nonempty (covering_data_structure_analytic_galois_covering y l')
variable {y l} (e : covering_data_structure_analytic_galois_covering y l)
def diagonal_structure (U : Set (E S.n)) (k : E S.n → E S.n) : Prop := DifferentiableOn ℂ k U ∧ (∀ z ∈ U, G (l.ψ (k z)) = G (l.ψ z) ∧ e.β (k z) = e.β z) ∧
  ∀ z ∈ U, ∀ᶠ p : ℂ × E S.n in 𝓝 (1, z), l.ψ p.2 = p.1 • l.ψ z → l.ψ (k p.2) = p.1 • l.ψ (k z)
def matroid_structure_entropy_decomposition_determinant_2 : Set (Equiv.Perm (E S.n)) := {k | diagonal_structure G e Set.univ k ∧ diagonal_structure G e Set.univ k.symm}
def poly_p : Subgroup (Equiv.Perm (E S.n)) := Subgroup.closure {k | ∃ φ : ℝ → Equiv.Perm (E S.n), φ 0 = 1 ∧ φ 1 = k ∧
  (∀ t, φ t ∈ matroid_structure_entropy_decomposition_determinant_2 G e ∧ ∀ t', φ (t + t') = φ t * φ t') ∧ AnalyticOnNhd ℝ (fun p : ℝ × E S.n => φ p.1 p.2) Set.univ}
def alg_closed_field_property (P : ∀ {S : graded_system ℂ} {Ω : Type} [Field Ω] [Algebra ℂ Ω] {y : ℤ → S.ι → Ω} {h : S.R} {l : morphism_data_spectral_diophantine_framework S h},
    ((S.ι → ℂ) → ℝ) → covering_data_structure_analytic_galois_covering y l → Prop) : Prop :=
  holds_free_lattice_evaluation fun S _ _ _ y => ∀ h (l : morphism_data_spectral_diophantine_framework S h) G (e : covering_data_structure_analytic_galois_covering y l), graded_submodule_family S G → P G e
def approx_symmetry : Prop := alg_closed_field_property fun {S _ _ _ _ _ l} G e => (∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ C : ℝ, ∀ k, diagonal_structure G e (ball 0 r) k → ‖k 0‖ < ρ →
    ∀ z ∈ ball (0 : E S.n) (r / 2), ‖k z‖ ≤ C) ∧ (∃ C : ℝ, ∀ k ∈ matroid_structure_entropy_decomposition_determinant_2 G e, k 0 = 0 → weight_data l.w 0 k ∧ (fderiv ℂ k 0 = 1 → k = 1) ∧
      ∀ z, ‖z‖ ≤ 1 → ‖k z‖ ≤ C) ∧ ∀ k ∈ matroid_structure_entropy_decomposition_determinant_2 G e, ∃ k₀ ∈ matroid_structure_entropy_decomposition_determinant_2 G e, k₀ 0 = 0 ∧ ∃ (s : Finset ℝ) (η : ℝ → _), (∀ a ∈ s, a < 0 ∧ weight_data l.w a (η a)) ∧
        ∀ z, k z = k₀ z + ∑ a ∈ s, η a z
def approximation_by_analytic_flow : Prop := alg_closed_field_property fun G e => ∀ r > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ k, diagonal_structure G e (ball 0 r) k → (∀ z ∈ ball 0 r, ‖k z - z‖ < δ) →
  ∃ k' ∈ poly_p G e, Set.EqOn k k' (ball 0 r) ∧ ∀ z, ‖z‖ ≤ ε⁻¹ → ‖k' z - z‖ < ε
def spectral_data_statement : Prop := alg_closed_field_property fun {S Ω _ _ y _ _} G e => ∃ T : Finset (Ω ≃ₐ[ℂ] Ω), ∀ σ ∈ S.galois_group_of_sequence y, ∃ τ ∈ T, τ ∈ S.galois_group_of_sequence y ∧ ∃ k ∈ poly_p G e,
  ∀ i a a', a.1 = σ (y 0 i) → a'.1 = τ (y 0 i) → e.ι a = e.ι a' ∘ k
def galois_characterization : Prop := holds_free_lattice_evaluation fun S Ω _ _ y => ∀ σ : Ω ≃ₐ[ℂ] Ω, (∀ a ∈ S.relation_data_fast_growing_bounds_algebraic y, σ a = a) → σ ∘ y 0 = y 0 → σ ∈ S.galois_group_of_sequence y
def main_theorem_analytic_galois_covering : Prop := admits_quadratic_bound → orbit_boundedness → auxiliary_data_reduction → approx_symmetry → approximation_by_analytic_flow → spectral_data_statement → galois_characterization
def list_extension_existence : Prop := holds_free_lattice_evaluation fun S Ω _ _ y => ∃ (π : ℕ) (s : Ω ≃ₐ[ℂ] Ω) (C : Subgroup (Ω ≃ₐ[ℂ] Ω)) (F' : IntermediateField (S.relation_data_fast_growing_bounds_algebraic y) Ω),
  0 < π ∧ (∀ b, s ∘ y (b + π) = y b) ∧ C ≤ S.galois_group_of_sequence y ∧ (∀ c, c ∈ C ↔ s * c * s⁻¹ ∈ C) ∧ ratio_in_field (y 0) ⊆ F' ∧
  0 < (adjoin (S.relation_data_fast_growing_bounds_algebraic y) (ratio_in_field (y 0))).relfinrank F' ∧ (∀ a ∈ F', s a ∈ F' ∧ ∀ c ∈ C, c a ∈ F' ∧ ∀ c' ∈ C, c (c' a) = c' (c a)) ∧
  (∀ σ : Ω ≃ₐ[ℂ] Ω, (∀ a ∈ S.relation_data_fast_growing_bounds_algebraic y, σ a = a) → σ ∘ y 0 = y 0 → ∀ c ∈ C, ∃ c' ∈ C, ∀ a ∈ F', σ a ∈ F' ∧ σ (c a) = c' (σ a)) ∧
  (sqrt_eight_lambda_eta (S.relation_data_fast_growing_bounds_algebraic y) (ratio_in_field (y 0)) ≠ 0 → ∃ a ∈ ratio_in_field (y 0), {a' | ∃ c ∈ C, a' = c a}.Infinite)
def closure_transfer_implication : Prop := admits_quadratic_bound → orbit_boundedness → auxiliary_data_reduction → approx_symmetry → group_contraction_structure → galois_characterization → list_extension_existence

end analytic_galois_covering.approx_def
