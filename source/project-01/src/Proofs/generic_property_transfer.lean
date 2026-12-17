import Proofs.dynamical_zariski_conjecture
import Proofs.valuation_height_implication
import Proofs.sub_exponential_growth_system

set_option autoImplicit false
noncomputable section
namespace analytic_box_measure_dynamics.P
open MvPolynomial reduction_valuation_roth special_subvariety_dynamical_conjectures analytic_box_measure_dynamics.W
def forall_valid_config (P : ∀ {N d : ℕ}, rigid_polynomial_system ℂ N d → Set (Fin (N + 1) → ℂ) → ∀ W : galois_setting, W.V → Prop) : Prop := ∀ N d (f : rigid_polynomial_system ℂ N d) Y W O a b x, 2 ≤ d → smooth_proper_scheme_over_field Y → dim Y ≤ N →
  A.iterated_system_condition f Y W O a b x → (∀ e (Q : MvPolynomial (Fin (N + 1)) ℂ), Q.IsHomogeneous e → aeval x Q = 0 → Q = 0) → P f Y W O
def nonvanishing_implies_property_generic_property_transfer : Prop := ∀ N d (f : rigid_polynomial_system ℂ N d) Y W O a b x, 2 ≤ d → smooth_proper_scheme_over_field Y → A.iterated_system_condition f Y W O a b x →
  (∃ (e : ℕ) (Q : MvPolynomial (Fin (N + 1)) ℂ), Q.IsHomogeneous e ∧ aeval x Q = 0 ∧ Q ≠ 0) → f.dynamical_zariski_dense_condition Y
def property_bottom_top_generic_property_transfer_2 : Prop := forall_valid_config fun f _ W _ => f.primitive_vector → immediate_successor (⊥ : W.F) ⊤
def property_bottom_top_generic_property_transfer_3 : Prop := forall_valid_config fun f _ W _ => f.dynamical_irreducibility_condition → all_splitting_conditions (⊥ : W.F) ⊤
def negated_property : Prop := forall_valid_config fun _ _ W O => ¬ truncation_cone_approximation O (⊥ : W.F) ⊤
def uniform_property_transfer : Prop := ∀ (A : analytic_box_measure_dynamics.A.mass_structure) N d (f : rigid_polynomial_system ℂ N d) Y, 2 ≤ d → smooth_proper_scheme_over_field Y → is_dense_in f.card_bound_diophantine_height_inequalities Y → analytic_box_measure_dynamics.A.approximation_on_set A f Y

theorem exists_factor_nonzero_map (m : conclusion_property) (ex : A.height_realization_exists) (wl : A.existence_of_witness_tuple_complex_height_admissible_measure) (wo : A.witness_implies_invariant_measure) (tr : nonvanishing_implies_property_generic_property_transfer) (max_valuation : property_bottom_top_generic_property_transfer_2) (multiplication_is_invariant : property_bottom_top_generic_property_transfer_3) (st : negated_property) (sum_is_type_fn : uniform_property_transfer) : main_dynamical_conjecture := by
  intro N d f hd p u Y y n D
  obtain ⟨A, -⟩ := ex
  obtain ⟨W, O, a, b, x, w⟩ := wl N d f Y hd y
  by_contra t
  have g : ∀ e (Q : MvPolynomial (Fin (N + 1)) ℂ), Q.IsHomogeneous e → aeval x Q = 0 → Q = 0 := fun e Q h z =>
    by_contra fun q => t (tr N d f Y W O a b x hd y w ⟨e, Q, h, z, q⟩)
  exact st N d f Y W O a b x hd y n w g (m A W O (wo A N d f Y W O a b x hd y (sum_is_type_fn A N d f Y hd y D) w)
    (max_valuation N d f Y W O a b x hd y n w g p) (multiplication_is_invariant N d f Y W O a b x hd y n w g u))

end analytic_box_measure_dynamics.P
