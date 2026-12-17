import Proofs.minimal_variety_hull

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic

def number_field_p_adic_transfer : Prop :=
  ∀ (n : ℕ) (L : structure_alt_jac n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) (M : ℕ), J₀ ∈ special_mu_set L → galois_scheme_definitions L J₀ Γ → 0 < M →
    (∀ γ, preserves_structure L J₀ γ → (∀ i j, (M : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ) →
      ∃ c : separating_tuple L J₀ Γ, ∀ S, schneider_transcendence_height L J₀ Γ S → dim L J₀ Γ S = 0 → ∀ J ∈ S, ∃ d, c.filtered_ring_structure_witt_verschiebung_filtration ∅ d J

end almost_complex_lattice_automorphic
