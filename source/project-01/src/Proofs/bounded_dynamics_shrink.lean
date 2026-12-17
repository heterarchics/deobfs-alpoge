import Proofs.polynomial_map_degree_bound
import Proofs.poly_automorphism_dynamics
set_option autoImplicit false
noncomputable section
namespace arithmetical_definability
open MvPolynomial special_subvariety_dynamical_conjectures
section feasible_set_def
variable {k : Type} [Field k] {ι : Type} {N d : ℕ}
def size_bound_class (σ : ℕ) (a : k) : Prop :=
  ∃ p : Polynomial ℤ, p ≠ 0 ∧ p.natDegree ≤ σ ∧ (∀ i, (p.coeff i).natAbs ≤ σ) ∧ Polynomial.aeval a p = 0
def all_coeffs_bounded_degree (σ : ℕ) (A : MvPolynomial ι k) : Prop := A.totalDegree ≤ σ ∧ ∀ m, size_bound_class σ (A.coeff m)
def conditions (σ : ℕ) (Y : Set (Fin (N + 1) → k)) : Prop := ∃ W : Set (MvPolynomial (Fin (N + 1)) k),
  (∀ A ∈ W, all_coeffs_bounded_degree σ A ∧ ∃ e, A.IsHomogeneous e) ∧ Y = {x | x ≠ 0 ∧ ∀ A ∈ W, eval x A = 0}
def bounded_dynamical_system (σ : ℕ) (f : rigid_polynomial_system k N d) : Prop := N ≤ σ ∧ 2 ≤ d ∧ ∀ i, all_coeffs_bounded_degree σ (f.F i)
def preperiodic_points_set (f : rigid_polynomial_system k N d) (n : ℕ) : Set (Fin (N + 1) → k) :=
  {x | ∃ a b : ℕ, a < b ∧ b ≤ n ∧ ∃ c : k, f.primrec_fst_of_tuple^[b] x = c • f.primrec_fst_of_tuple^[a] x}
end feasible_set_def
def field_galois_approximation : Prop := ∃ G T : ℕ → ℕ, Computable G ∧ Computable T ∧
  ∀ (σ N d : ℕ) (f : rigid_polynomial_system dual_algebraic_closure_Q N d) (Y : Set (Fin (N + 1) → dual_algebraic_closure_Q)), bounded_dynamical_system σ f → conditions σ Y →
    let Z := metric_extension_exists (G σ) (Y ∩ preperiodic_points_set f (T σ))
    conditions (G σ) Z ∧ Z ⊆ Y ∧ is_dense_in f.card_bound_diophantine_height_inequalities Z ∧ Y ∩ f.small (1 / (G σ + 1)) ⊆ Z
def good_configuration_one_point_action_gl_transform : Prop := ∃ G T : ℕ → ℕ, Computable G ∧ Computable T ∧
  ∀ (σ N d : ℕ) (f g : rigid_polynomial_system dual_algebraic_closure_Q N d) (Y : Set (Fin (N + 1) → dual_algebraic_closure_Q)), bounded_dynamical_system σ f → bounded_dynamical_system σ g → conditions σ Y →
    let Z := metric_extension_exists (G σ) (Y ∩ preperiodic_points_set f (T σ) ∩ preperiodic_points_set g (T σ))
    Z ⊆ Y ∧ is_dense_in (f.card_bound_diophantine_height_inequalities ∩ g.card_bound_diophantine_height_inequalities) Z ∧ Y ∩ f.small (1 / (G σ + 1)) ∩ g.small (1 / (G σ + 1)) ⊆ Z
def separating_polynomial_property_bounded_degree_variety_conjectures : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ (σ N d : ℕ) (f : rigid_polynomial_system ℂ N d), bounded_dynamical_system σ f → f.bounded_height_number_field_conditions σ (G σ)
def integral_data : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ (σ : ℕ) (f : bounded_complexity_predicate_closure.gamma_action_invertibility dual_algebraic_closure_Q) (P : bounded_complexity_predicate_closure.place_type_measure_minkowski_constructions dual_algebraic_closure_Q), (∀ i, all_coeffs_bounded_degree σ (f (X i))) → all_coeffs_bounded_degree σ P →
  bounded_complexity_predicate_closure.automorphism_unbounded_degree f → Irreducible P →
    (∃ (s : bounded_complexity_predicate_closure.gamma_action_invertibility dual_algebraic_closure_Q) (l : ℕ), 0 < l ∧ l ≤ G σ ∧ bounded_complexity_predicate_closure.degree_2 s ≤ G σ ∧ s * s = 1 ∧ s * f ^ l * s = (f ^ l)⁻¹ ∧
      Function.fixedPoints (bounded_complexity_predicate_closure.H_det_one s) = bounded_complexity_predicate_closure.isometry_structure P) ∨
    ∀ x ∈ bounded_complexity_predicate_closure.small f (1 / (G σ + 1)) ∩ bounded_complexity_predicate_closure.isometry_structure P, ∃ n, 0 < n ∧ n ≤ G σ ∧ (bounded_complexity_predicate_closure.H_det_one f)^[n] x = x
end arithmetical_definability
