import Proofs.adelic_transcendence_setup
import Mathlib

section

noncomputable section
namespace bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois
open Module diophantine_approximation_height_bounds Filter

def prodLift_x {𝒮 : setup_data} (X : structure_submodule_embedding_data 𝒮) {κ : Type} (Φ : Finset X.K) (m : X.K → κ → 𝒮.𝔸.L) (i : ℕ)
    (w : Option Nat.Primes) :
    Φ → κ → ℚ := fun f a => by classical exact if X.valid_row_add_condition i w f then 𝒮.𝔸.val i (m f a) else 0

def choose_witness (w : Option Nat.Primes) : AbsoluteValue ℚ ℝ :=
  w.elim Rat.AbsoluteValue.real fun q => haveI : Fact (q : ℕ).Prime :=
      ⟨q.2⟩; Rat.AbsoluteValue.padic q

end bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois
