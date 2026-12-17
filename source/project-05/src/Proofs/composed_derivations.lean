module
public import Proofs.derivation_height_basis

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
namespace telescoping_and_valuation_sums
open MvPolynomial

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : gluing_data_structure_derivation_height_main ρ}
  {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

def compose_derivations_linear_map (Φ : ω.good_basis_structure_derivation_height_main o ξ) (w : List (Fin Φ.n)) : K →ₗ[k] K :=
  w.foldr (fun j f => (Φ.D j).toLinearMap ∘ₗ f) LinearMap.id

@[simp] theorem compose_derivations_nil_is_id (Φ : ω.good_basis_structure_derivation_height_main o ξ) (g : K) : compose_derivations_linear_map Φ [] g = g := rfl

theorem compose_derivations_cons_step (Φ : ω.good_basis_structure_derivation_height_main o ξ) (j : Fin Φ.n) (w : List (Fin Φ.n)) (g : K) :
    compose_derivations_linear_map Φ (j :: w) g = Φ.D j (compose_derivations_linear_map Φ w g) := rfl

def aeval_ratio_substitution {ι' : Type} (ξ : Fin (r + 1) → K) (σ : ι' → MvPolynomial (Fin (r + 1)) k) (b : Fin (r + 1))
    (i : ι') : K :=
  aeval (fun l => ξ l / ξ b) (σ i)

end telescoping_and_valuation_sums
end valuation_height_bounds_4.derivation_height_main
