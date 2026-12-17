import Proofs.prime_variety_dimension

set_option autoImplicit false
namespace special_subvariety_dynamical_conjectures
open MvPolynomial
variable {k : Type} [Field k] {N d : ℕ}

def rigid_polynomial_system.primitive_vector (f : rigid_polynomial_system k N d) : Prop := ∀ (j M : ℕ) (θ : rigid_polynomial_system k M (d ^ j)) (Γ : Set (Fin (N + 1) ⊕ Fin (M + 1) → k)), 1 ≤ j → admissible_scaling_closure Γ →
  (∀ p ∈ Γ, Sum.elim (f.primrec_fst_of_tuple^[j] (p ∘ Sum.inl)) (θ.primrec_fst_of_tuple (p ∘ Sum.inr)) ∈ Γ) → (· ∘ Sum.inl) '' Γ = {x | x ≠ 0} → dim Γ = N + 2 →
    dim ((· ∘ Sum.inr) '' Γ) = 1 ∨ dim ((· ∘ Sum.inr) '' Γ) = N + 1
def rigid_polynomial_system.dynamical_irreducibility_condition (f : rigid_polynomial_system k N d) : Prop := ∀ h : MvPolynomial (Fin (N + 1)) k, h ≠ 0 → ∃ (n e : ℕ) (Q P P' : MvPolynomial (Fin (N + 1)) k),
  Q.IsHomogeneous e ∧ Irreducible Q ∧ Irreducible P ∧ Irreducible P' ∧ ¬ P ∣ h ∧ ¬ P' ∣ h ∧ P' ∣ (bind₁ f.F)^[n] Q ∧
    multiplicity P' ((bind₁ f.F)^[n] Q) < multiplicity P ((bind₁ f.F)^[n] Q)
def rigid_polynomial_system.dynamical_zariski_dense_condition (f : rigid_polynomial_system k N d) (Y : Set (Fin (N + 1) → k)) : Prop :=
  ∃ (a b : ℕ) (X : Set (Fin (N + 1) → k)), 1 ≤ b ∧ smooth_proper_scheme_over_field X ∧ dim X ≤ N ∧ f.primrec_fst_of_tuple^[b] '' X = X ∧ f.primrec_fst_of_tuple^[a] '' Y ⊆ X

def main_dynamical_conjecture : Prop := ∀ (N d : ℕ) (f : rigid_polynomial_system ℂ N d), 2 ≤ d → f.primitive_vector → f.dynamical_irreducibility_condition → ∀ Y, smooth_proper_scheme_over_field Y → dim Y ≤ N → is_dense_in f.card_bound_diophantine_height_inequalities Y → f.dynamical_zariski_dense_condition Y

end special_subvariety_dynamical_conjectures
