import Proofs.irreducible_component_dimension

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.G
open MvPolynomial Filter Topology
open matrix_quadratic_form_bounds (is_algebraically_dependent)

def same_vanishing_ideal {σ : Type} (K : Subfield ℂ) (x x' : σ → ℂ) : Prop := ∀ f : MvPolynomial σ K, aeval x f = 0 → aeval x' f = 0
def analytic_vector_field_flow : Prop := ∀ (ι : Type) [Fintype ι] (F : (ι → ℂ) → ι → ℂ) (v : ι → ℂ), AnalyticAt ℂ F v →
  ∃ β : ℂ → ι → ℂ, β 0 = v ∧ ∀ᶠ s in 𝓝 (0 : ℂ), HasDerivAt β (F (β s)) s
def solution_constraints : Prop := ∀ (κ : Type) [Fintype κ] (K : Subfield ℂ) (p q : κ → ℂ) (e : ℕ) (y : Fin e → ℂ), IsAlgClosed K →
  AlgebraicIndependent (IntermediateField.adjoin K (Set.range p)) y →
  (∀ i, y i ∈ IntermediateField.adjoin K (Set.range p ∪ Set.range q)) → ∃ d : MvPolynomial κ K, aeval p d ≠ 0 ∧
    ∀ p' q', aeval p' d ≠ 0 → same_vanishing_ideal K (Sum.elim p q) (Sum.elim p' q') → ∃ P : Ideal (MvPolynomial κ ℂ), P.IsPrime ∧
      e ≤ matrix_quadratic_form_bounds.F.trivial_implication_to P ∧ q' ∈ zeroLocus ℂ P ∧ ∀ q'' ∈ zeroLocus ℂ P, same_vanishing_ideal K (Sum.elim p q) (Sum.elim p' q'')
structure analytic_family_structure_analytic_derivations_and_algebraic_independence_2 {ι σ μ Λ : Type} [Fintype ι] [Fintype σ] [Fintype μ] (K : Subfield ℂ) (Ω : Set (ι → ℂ))
    (φ : Λ → (ι → ℂ) → σ → ℂ) (X : μ → (ι → ℂ) → ι → ℂ) (a : μ → σ → MvPolynomial σ K) : Prop where
  op : IsOpen Ω
  analytic : (∀ l, AnalyticOnNhd ℂ (φ l) Ω) ∧ ∀ k, AnalyticOnNhd ℂ (X k) Ω
  span : ∀ v ∈ Ω, ∀ z, ∃ c : μ → ℂ, z = ∑ k, c k • X k v
  shift_deriv : ∀ l k, ∀ v ∈ Ω, fderiv ℂ (φ l) v (X k v) = fun i => aeval (φ l v) (a k i)
  surj_onto_image : ∀ z, (∀ f : MvPolynomial σ K, (∀ l, ∀ v ∈ Ω, aeval (φ l v) f = 0) → aeval z f = 0) → ∃ l, ∃ v ∈ Ω, φ l v = z
def ultrafilter_limit_specialization : Prop := ∀ (ι σ μ Λ κ : Type) [Fintype ι] [Fintype σ] [Fintype μ] [Fintype κ] (K : Subfield ℂ) Ω
  (φ : Λ → (ι → ℂ) → σ → ℂ) (X : μ → (ι → ℂ) → ι → ℂ) a (e : κ → σ) (w : ℕ) (j : Fin (w + 1) → κ) (𝒰 : Ultrafilter ℕ)
  (l : ℕ → Λ) (s : ℕ → (Fin (w + 1) → ℂ) → ι → ℂ) (𝓔 : Set (MvPolynomial σ K)), Countable K → IsAlgClosed K → analytic_family_structure_analytic_derivations_and_algebraic_independence_2 K Ω φ X a →
  (∀ᶠ n in (𝒰 : Filter ℕ), AnalyticAt ℂ (s n) 0 ∧ s n 0 ∈ Ω ∧ ∀ᶠ τ in 𝓝 0, (∀ f ∈ 𝓔, aeval (φ (l n) (s n τ)) f = 0) ∧
    ∀ i, φ (l n) (s n τ) (e (j i)) = φ (l n) (s n 0) (e (j i)) + τ i) →
  ∃ (l₀ : Λ) (β : ℂ → ι → ℂ), ∃ t₀ ∈ Metric.ball (0 : ℂ) 1, AnalyticOnNhd ℂ β (Metric.ball 0 1) ∧
    φ l₀ (β t₀) ∘ e ≠ φ l₀ (β 0) ∘ e ∧
    (∀ t ∈ Metric.ball (0 : ℂ) 1, β t ∈ Ω ∧ ∀ f ∈ 𝓔, aeval (φ l₀ (β t)) f = 0) ∧
    ∃ b, is_algebraically_dependent b (fun t => φ l₀ (β t) ∘ e) ∧ ∀ᶠ n in (𝒰 : Filter ℕ), ∃ᶠ τ in 𝓝 0, ∃ Y : Set (κ → ℂ),
      zeroLocus ℂ (vanishingIdeal ℂ Y) = Y ∧
      (∀ q ∈ Y, same_vanishing_ideal K (Sum.elim (φ l₀ (β 0) ∘ e) (φ l₀ (β t₀) ∘ e)) (Sum.elim (φ (l n) (s n τ) ∘ e) q) ∧
        ∃ P : Ideal (MvPolynomial κ ℂ), P.IsPrime ∧ b + w ≤ matrix_quadratic_form_bounds.F.trivial_implication_to P ∧ q ∈ zeroLocus ℂ P ∧ zeroLocus ℂ P ⊆ Y) ∧
      ∀ O ∈ 𝓝 (s n τ), ∀ g : MvPolynomial (Fin (w + 1)) ℂ, (∀ v ∈ O, (∀ f ∈ 𝓔, aeval (φ (l n) v) f = 0) →
        φ (l n) v ∘ e ∈ Y → eval (φ (l n) v ∘ e ∘ j) g = 0) → g = 0
def analytic_flow_implies_ultrafilter_limit_specialization : Prop := matrix_quadratic_form_bounds.F.structural_axioms → analytic_vector_field_flow → solution_constraints → ultrafilter_limit_specialization

end almost_complex_lattice_automorphic.G
