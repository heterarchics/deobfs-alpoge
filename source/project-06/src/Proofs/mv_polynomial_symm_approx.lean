module
public import Proofs.modular_form_polynomial_approx
public import Proofs.ideal_power_congruence
public import Proofs.double_q_series_vanishing

@[expose] public section

namespace ModularForm

open UpperHalfPlane Function.Periodic
open scoped MatrixGroups

variable {A : Type*} [CommRing A] [Algebra A ℂ]

theorem mv_polynomial_symm_approximation (I : Ideal A) {ι : Type*} [Fintype ι]
    {F : ι → ℍ → ℍ → ℂ} {N a b : ℕ} {c : ι → ℕ → ℕ → A} (hN : 0 < N)
    (hF : ∀ γ δ : SL(2, ℤ), ∃ π : Equiv.Perm ι, ∀ i τ σ, F i (γ • τ) (δ • σ) = F (π i) τ σ)
    (hc : ∀ i m n, c i m n ∈ I) (he : ∀ i, hasSum_two_variable_qexp N a b (c i) (F i)) (k : ℕ) :
    ∃ P : MvPolynomial (Fin 2) A, P.degreeOf 0 ≤ k * a / N ∧ P.degreeOf 1 ≤ k * b / N ∧
      (∀ s, P.coeff s ∈ I ^ k) ∧ ∀ τ σ, (Finset.univ.val.map fun i ↦ F i τ σ).esymm k =
        MvPolynomial.aeval ![e4_cubed_over_discriminant τ, e4_cubed_over_discriminant σ] P := by
  classical
  obtain ⟨e, e_in_finite_type, exp_nilpotent_intertiner⟩ := hasSum_two_variable_qexp.esymm_ideal_power_congruence I hc he k
  have key : ∀ (γ δ : SL(2, ℤ)) τ σ, (Finset.univ.val.map fun i ↦ F i (γ • τ) (δ • σ)).esymm k =
      (Finset.univ.val.map fun i ↦ F i τ σ).esymm k := by
    intro γ δ τ σ
    obtain ⟨π, hπ⟩ := hF γ δ
    have dg_deg_bot_eq : Multiset.map π Finset.univ.val = Finset.univ.val := by
      simp
    simp only [hπ]
    rw [show (fun i ↦ F (π i) τ σ) = (fun i ↦ F i τ σ) ∘ π from rfl, ← Multiset.map_map, dg_deg_bot_eq]
  refine modular_form_polynomial_approximation (I ^ k) hN (fun γ τ σ ↦ ?_) (fun γ τ σ ↦ ?_) e_in_finite_type exp_nilpotent_intertiner
  · simpa using key γ 1 τ σ
  · simpa using key 1 γ τ σ

end ModularForm
