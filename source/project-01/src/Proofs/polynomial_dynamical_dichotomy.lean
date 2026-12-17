import Proofs.prime_variety_dimension

set_option autoImplicit false
noncomputable section
namespace special_subvariety_dynamical_conjectures
open MvPolynomial
variable {N d : ℕ}

def rigid_polynomial_system.exterior_clifford_module_structure (f : rigid_polynomial_system ℂ N d) (Y : Set (Fin (N + 1) → ℂ)) : Prop := ∃ a b : ℕ, a < b ∧ f.primrec_fst_of_tuple^[b] '' Y = f.primrec_fst_of_tuple^[a] '' Y
def base_to_add_hom (Y : Set (Fin (N + 1) → ℂ)) (x : Fin (N + 1) → ℂ) : Set (Fin (N + 1) → ℂ) :=
  {v | ∀ P : MvPolynomial (Fin (N + 1)) ℂ, (∀ y ∈ Y, eval y P = 0) → ∑ i, eval x (pderiv i P) * v i = 0}
def rigid_polynomial_system.special_tangent_set (f : rigid_polynomial_system ℂ N d) (Y : Set (Fin (N + 1) → ℂ)) : Set (Fin (N + 1) → ℂ) :=
  {x | ∃ a b : ℕ, a < b ∧ (∃ c : ℂ, f.primrec_fst_of_tuple^[b] x = c • f.primrec_fst_of_tuple^[a] x) ∧ Function.Bijective (fderiv ℂ f.primrec_fst_of_tuple^[b] x) ∧
    fderiv ℂ f.primrec_fst_of_tuple^[b] x '' base_to_add_hom Y x = fderiv ℂ f.primrec_fst_of_tuple^[a] x '' base_to_add_hom Y x}
def main_equivalence_conjecture : Prop := ∀ (N d : ℕ) (f : rigid_polynomial_system ℂ N d), 2 ≤ d → ∀ Y, smooth_proper_scheme_over_field Y →
  (is_dense_in (f.special_tangent_set Y) Y ↔ f.exterior_clifford_module_structure Y ∧ ∀ n, ∃ x ∈ Y, Function.Bijective (fderiv ℂ f.primrec_fst_of_tuple^[n] x))
def rigid_polynomial_system.embeddable_in_special_system (f : rigid_polynomial_system ℂ N d) (Y : Set (Fin (N + 1) → ℂ)) : Prop :=
  ∃ (n j M : ℕ) (θ : rigid_polynomial_system ℂ M (d ^ j)) (B : Set (Fin (M + 1) → ℂ)) (H : abelian_function_data θ B) (Γ : Set (Fin (N + 1) ⊕ Fin (M + 1) → ℂ)),
    1 ≤ j ∧ admissible_scaling_closure Γ ∧ (∀ p ∈ Γ, Sum.elim (f.primrec_fst_of_tuple^[j] (p ∘ Sum.inl)) (θ.primrec_fst_of_tuple (p ∘ Sum.inr)) ∈ Γ) ∧ (· ∘ Sum.inr) '' Γ = B ∧
    dim Γ = dim ((· ∘ Sum.inl) '' Γ) + 1 ∧ f.primrec_fst_of_tuple^[n] '' Y ⊆ (· ∘ Sum.inl) '' Γ ∧ ∀ m > 0, ∀ c : ℂ, H.φ ^ m ≠ c • 1
def main_alternative : Prop := ∀ (N d : ℕ) (f : rigid_polynomial_system ℂ N d), 2 ≤ d → ∀ Y, smooth_proper_scheme_over_field Y → is_dense_in f.card_bound_diophantine_height_inequalities Y → f.exterior_clifford_module_structure Y ∨ f.embeddable_in_special_system Y

end special_subvariety_dynamical_conjectures
