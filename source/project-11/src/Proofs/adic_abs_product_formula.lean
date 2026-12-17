import Proofs.finite_places_derivations
import Proofs.adelic_transcendence_setup

section

noncomputable section
namespace multivariate_polynomial_homogeneous.seminorm_approximation_pairings.modular_forms_eisenstein_galois
open Module diophantine_approximation_height_bounds Filter seminorm_approximation_pairings.finite_places_bijection

def choose_witness (w : Option Nat.Primes) : AbsoluteValue ℚ ℝ :=
  w.elim Rat.AbsoluteValue.real fun q => haveI : Fact (q : ℕ).Prime :=
      ⟨q.2⟩; Rat.AbsoluteValue.padic q

def height_and_place_bounds : Prop := (∀ w x, choose_witness w x = weighted_norm_adelic_transcendence_setup w x) ∧ (∀ q, IsNonarchimedean (choose_witness (some q))) ∧
  ∀ x : ℚ, x ≠ 0 → (Function.support fun w => Real.log (weighted_norm_adelic_transcendence_setup w x)).Finite ∧ ∑ᶠ w,
    Real.log (weighted_norm_adelic_transcendence_setup w x) = 0 ∧ ∑ᶠ w, |Real.log (weighted_norm_adelic_transcendence_setup w x)| ≤ 2 * ht x

end multivariate_polynomial_homogeneous.seminorm_approximation_pairings.modular_forms_eisenstein_galois
