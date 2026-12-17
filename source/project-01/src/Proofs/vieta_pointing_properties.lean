import Proofs.dynamical_height_existence

set_option autoImplicit false
noncomputable section
namespace analytic_box_measure_dynamics.A
open MvPolynomial MeasureTheory Filter Topology Classical
open scoped BoundedContinuousFunction ENNReal
open special_subvariety_dynamical_conjectures
def complex_structure_I {I Ω : Type} [Field Ω] [Algebra ℂ Ω] {d : ℕ} (C : I → homogeneous_dynamical_system d) (z : ∀ i, (C i).κ → Ω) : Set (place_type_measure_minkowski_constructions (Σ i, (C i).κ)) :=
  {P | (∃ m, P.IsWeightedHomogeneous (fun k => (Pi.single k.1 1 : I → ℕ)) m) ∧ aeval (fun k => z k.1 k.2) P = 0}
def expressible_with_equality_constraint {I Ω : Type} [Field Ω] [Algebra ℂ Ω] {d : ℕ} (C : I → homogeneous_dynamical_system d) (n : ℕ) (z : ∀ i, (C i).κ → Ω) (i : I) : (C i).κ → Ω := (fun w k => aeval w ((C i).F k))^[n] (z i)
def convexity_majorization_property : Prop := ∀ (I Ω : Type) [Fintype I] [Field Ω] [Algebra ℂ Ω] d (C : I → homogeneous_dynamical_system d) (o : ∀ i, (C i).κ) (g : place_type_measure_minkowski_constructions (Σ i, (C i).κ)), ∃ (g' : place_type_measure_minkowski_constructions (Σ i, (C i).κ)) (m : I → ℕ),
  g'.IsWeightedHomogeneous (fun k => (Pi.single k.1 1 : I → ℕ)) m ∧ ∀ z : ∀ i, (C i).κ → Ω, (∀ i, z i (o i) ≠ 0) →
    aeval (fun k : Σ i, (C i).κ => z k.1 k.2) g' = aeval (fun k : Σ i, (C i).κ => z k.1 k.2 / z k.1 (o k.1)) g * ∏ i, z i (o i) ^ m i
def property_a_reindexing_and_iteration : Prop := derivation_jacobi_bound_scheme fun A I Ω _ _ _ _ C y => (∀ (I' : Type) [Fintype I'] (f : I' → I), choice_admissibility A C y → choice_admissibility A (C ∘ f) fun i => y (f i)) ∧
  (∀ z : ∀ i, (C i).κ → Ω, (∀ i, z i ≠ 0) → complex_structure_I C z = complex_structure_I C y → choice_admissibility A C y → choice_admissibility A C z) ∧ (∀ i, choice_admissibility A C y ↔ choice_admissibility A C (Function.update y i (expressible_with_equality_constraint C 1 y i))) ∧
  ∀ x : ∀ i, (C i).κ → ℂ, (∀ i, y i = algebraMap ℂ Ω ∘ x i) → (choice_admissibility A C y ↔ ∀ i, (C i).exterior_clifford_module_structure (x i))
def property_b_union_closure : Prop := derivation_jacobi_bound_scheme fun A I _ _ _ _ _ C y => let cost_structure := fun S : Set I => choice_admissibility A (fun i : S => C i) fun i => y i; let R := fun S : Set I => ⋃ i ∈ S, reduction_valuation_roth.ratio_in_field (y i)
  ∀ S T, cost_structure S → cost_structure T → (polynomial_data_structure (R (S ∩ T)) (R S) ∨ reduction_valuation_roth.sqrt_eight_lambda_eta ℂ (R (S ∪ T)) = reduction_valuation_roth.sqrt_eight_lambda_eta ℂ (R S) + reduction_valuation_roth.sqrt_eight_lambda_eta ℂ (R T)) → cost_structure (S ∪ T)
def property_c_iterated_vanishing : Prop := derivation_jacobi_bound_scheme fun A _ _ _ _ _ _ C y => ∀ n > 0, complex_structure_I C (expressible_with_equality_constraint C n y) = complex_structure_I C y → choice_admissibility A C y
def property_d_limit_transfer : Prop := derivation_jacobi_bound_scheme fun A I Ω _ _ _ _ C y => ∀ (S : Set I) (z : ∀ i, (C i).κ → Ω), (∀ i, z i ≠ 0) → (∀ a, ⋂ n, complex_structure_I C (expressible_with_equality_constraint C (a + n) y) = complex_structure_I C z) →
  polynomial_data_structure (⋃ i ∈ S, reduction_valuation_roth.ratio_in_field (z i)) (⋃ i, reduction_valuation_roth.ratio_in_field (z i)) → (choice_admissibility A (fun i : S => C i) fun i => y i) → choice_admissibility A C y
theorem properties_abcd_imply_main (a : property_a_reindexing_and_iteration) (b : property_b_union_closure) (c : property_c_iterated_vanishing) (e : property_d_limit_transfer) : vieta_pointing_main_property := fun A I Ω _ _ _ d C y h k =>
  have a := a A I Ω d C y h k
  ⟨a.1, a.2.1, a.2.2.1, fun S T s t u => b A I Ω d C y h k S T s t (.inl u), fun S T s t u => b A I Ω d C y h k S T s t (.inr u), a.2.2.2,
    c A I Ω d C y h k, e A I Ω d C y h k⟩
def transfer_to_algebraically_closed_field : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (j : k →+* ℂ) N d (f : rigid_polynomial_system k N d) Y, smooth_proper_scheme_over_field Y → ∃ (f' : rigid_polynomial_system ℂ N d) (Y' : Set (Fin (N + 1) → ℂ)),
  (∀ x, f'.primrec_fst_of_tuple (j ∘ x) = j ∘ f.primrec_fst_of_tuple x) ∧ smooth_proper_scheme_over_field Y' ∧ (∀ P, is_dense_in P Y → is_dense_in ((j ∘ ·) '' P) Y') ∧ (is_dense_in f'.card_bound_diophantine_height_inequalities Y' → is_dense_in f.card_bound_diophantine_height_inequalities Y)
def symplectic_action_hypothesis_chain : Prop := transfer_to_algebraically_closed_field → final_contradiction
end analytic_box_measure_dynamics.A
