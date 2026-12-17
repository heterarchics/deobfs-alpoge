import Proofs.integrality_symplectic_height
import Proofs.diophantine_approx_bounds_2

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
namespace fast_growing_bounds_algebraic.irreducible_triple_structure.homogeneous_vanishing_approximation
open almost_complex_lattice_automorphic fast_growing_bounds_algebraic.K Matrix MvPolynomial
variable {σ κ ι β : Type} [Fintype σ] [Fintype κ] {Z j n w : ℕ} (z : growth_param_conditions Z) {P : MvPolynomial σ ℂ}
theorem homogeneous_component_is_homogeneous_homogeneous_vanishing_approximation [DecidableEq σ] {c : monic_weighted_homogeneous_structure σ j → ℂ} (h : ∀ μ : {μ : monic_weighted_homogeneous_structure σ j // Finsupp.weight 1 (monomial_to_poly μ) ≠ j}, c μ.1 = 0) :
    (perm_cond_apply c).IsHomogeneous j := fun μ n => by
  obtain ⟨μ, rfl⟩ : μ ∈ Set.range monomial_to_poly := by_contra fun q => n (coeff_of_truncation_vanishes _ q)
  exact by_contra fun q => n ((mv_polynomial_coeff_extraction_bounded_complex_field_properties _ _).trans (h ⟨μ, q⟩))
include z
theorem fiber_relation_step_up [derivation_basis_structure ℂ β] {S : Unit × β → Prop} (col_dot_symm : complex_invariance (A 1 Z) S) (cc : to_lex_ordering ℂ β ≤ A 1 Z) {b} (h : S ((), b)) :
    ∃ b, S ((), b) ∧ coordinate_integrality ℂ (A 4 Z) b := by
  obtain ⟨c, c1, main_result_step_three⟩ := (holds_free_lattice_evaluation.main_K_tensor_ranking_instance Unit _ (A 1 Z) ((sc_from_ack_two z).f_preserves_bound 1) (Nat.zero_le _) cc _ col_dot_symm () () b h).1
  rw [tower_additivity] at main_result_step_three
  have al : coordinate_integrality ℂ (A 1 (A 3 Z)) c := holds_free_lattice_evaluation.bounded_field_operations_property_holds.1 Unit _ _ ((sc_from_ack_two z).f_preserves_bound 3) (Nat.zero_le _) (cc.trans (ackermann_level_ordering (by omega) Z)) _ _ (·.elim) main_result_step_three
  rw [tower_additivity] at al
  exact ⟨c, c1, al⟩
theorem bounded_homogeneous_vanishing (l : Fintype.card σ ≤ Z) (l' : j ≤ Z) {x : ι → σ → ℂ} (s : ∀ y i, vanishing_ideal_cone_geometry Z (x y i)) (p : P.IsHomogeneous j) (n : P ≠ 0)
    (e : ∀ y, eval (x y) P = 0) : ∃ Q : MvPolynomial σ ℂ, Q ≠ 0 ∧ Q.IsHomogeneous j ∧ analytic_path_structure (A 4 Z) Q ∧ ∀ y, eval (x y) Q = 0 := by
  classical
  have : sc_reaches_class (iterated_ack_right_bound z) (Fintype.card σ) 0 := ⟨l⟩
  have : sc_reaches_class (iterated_ack_right_bound z) j 0 := ⟨l'⟩
  have : ∀ y, algebraic_element ℂ (iterated_ack_right_bound z) (x y) 0 := fun y => ⟨fun i => s y i.1⟩
  have proj_omega_action := truncation_inverse_of_bounded_degree p.totalDegree_le
  obtain ⟨μ₀, n₀⟩ : ∃ μ : monic_weighted_homogeneous_structure σ j, P.coeff (monomial_to_poly μ) ≠ 0 := by_contra fun q => n (proj_omega_action.symm.trans
    (Finset.sum_eq_zero fun μ _ => (congrArg (monomial (monomial_to_poly μ)) (not_not.1 fun t => q ⟨μ, t⟩)).trans (map_zero _)))
  have col_dot_symm : complex_invariance (A 1 Z) fun c : Unit × (monic_weighted_homogeneous_structure σ j → ℂ) => (∀ μ : {μ : monic_weighted_homogeneous_structure σ j // Finsupp.weight 1 (monomial_to_poly μ) ≠ j}, c.2 μ.1 = 0) ∧
      (∀ y, eval (x y) (perm_cond_apply c.2) = 0) ∧ c.2 μ₀ ≠ 0 := valuation_bound_implies_coverage z
  obtain ⟨c, ⟨c1, c2, abs_le_one_cases⟩, al⟩ := fiber_relation_step_up z col_dot_symm (ackermann_bound_index_leq_A1 z _) (b := fun μ => P.coeff (monomial_to_poly μ))
    ⟨fun μ => by_contra fun n => μ.2 (p n), fun y => (congrArg _ proj_omega_action).trans (e y), n₀⟩
  exact ⟨perm_cond_apply c, fun t => abs_le_one_cases ((mv_polynomial_coeff_extraction_bounded_complex_field_properties c μ₀).symm.trans (by rw [t]; rfl)), homogeneous_component_is_homogeneous_homogeneous_vanishing_approximation c1,
    coefficients_bounded_implies_height_bound (fun μ => al (μ, ())) ((ackermann_bound_index_leq_A1 z _).trans (ackermann_level_ordering (by omega) Z)), c2⟩
theorem homogeneous_system_bounded_coefficient_existence (l : Fintype.card σ ≤ Z ∧ j ≤ Z ∧ Fintype.card κ ≤ Z) {x x' : ι → σ → ℂ} {a b : ι → Option κ → ℂ}
    (s : ∀ y, (∀ i, vanishing_ideal_cone_geometry Z (x y i) ∧ vanishing_ideal_cone_geometry Z (x' y i)) ∧ ∀ i, vanishing_ideal_cone_geometry Z (a y i) ∧ vanishing_ideal_cone_geometry Z (b y i)) (y₀ : ι) (o : κ)
    {S : (κ → MvPolynomial σ ℂ) → ℂ → Prop} (e : ∀ Q ρ, S Q ρ ↔ (∀ y i, eval (x y) (Q i) * b y (some i) = a y (some i) * eval (x y) (Q o)) ∧
      (∀ y, eval (x' y) (Q o) * b y none = ρ * (a y none * eval (x y) (Q o))) ∧ eval (x y₀) (Q o) ≠ 0)
    {Q ρ} (p : ∀ i, (Q i).IsHomogeneous j) (h : S Q ρ) : ∃ Q ρ, (∀ i, (Q i).IsHomogeneous j ∧ analytic_path_structure (A 4 Z) (Q i)) ∧ S Q ρ := by
  classical
  have : sc_reaches_class (iterated_ack_right_bound z) (Fintype.card σ) 0 := ⟨l.1⟩
  have : sc_reaches_class (iterated_ack_right_bound z) j 0 := ⟨l.2.1⟩
  have : sc_reaches_class (iterated_ack_right_bound z) (Fintype.card κ) 0 := ⟨l.2.2⟩
  have : ∀ y, algebraic_element ℂ (iterated_ack_right_bound z) (x y) 0 := fun y => ⟨fun i => ((s y).1 i.1).1⟩
  have : ∀ y, algebraic_element ℂ (iterated_ack_right_bound z) (x' y) 0 := fun y => ⟨fun i => ((s y).1 i.1).2⟩
  have : ∀ y i, algebraic_element ℂ (iterated_ack_right_bound z) (a y i) 0 := fun y i => ⟨fun _ => ((s y).2 i).1⟩
  have : ∀ y i, algebraic_element ℂ (iterated_ack_right_bound z) (b y i) 0 := fun y i => ⟨fun _ => ((s y).2 i).2⟩
  have col_dot_symm : complex_invariance (A 1 Z) fun c : Unit × (κ → monic_weighted_homogeneous_structure σ j → ℂ) × ℂ =>
      (∀ i (μ : {μ : monic_weighted_homogeneous_structure σ j // Finsupp.weight 1 (monomial_to_poly μ) ≠ j}), c.2.1 i μ.1 = 0) ∧
      (∀ y i, eval (x y) (perm_cond_apply (c.2.1 i)) * b y (some i) = a y (some i) * eval (x y) (perm_cond_apply (c.2.1 o))) ∧
      (∀ y, eval (x' y) (perm_cond_apply (c.2.1 o)) * b y none = c.2.2 * (a y none * eval (x y) (perm_cond_apply (c.2.1 o)))) ∧
        eval (x y₀) (perm_cond_apply (c.2.1 o)) ≠ 0 := valuation_bound_implies_coverage z
  obtain ⟨c, ⟨c1, c2⟩, al⟩ := fiber_relation_step_up z col_dot_symm (ackermann_bound_index_leq_A1 z _) (b := (fun i μ => (Q i).coeff (monomial_to_poly μ), ρ)) ⟨fun i μ => by_contra fun n => μ.2 (p i n), by
    simp only [fun i => truncation_inverse_of_bounded_degree (p i).totalDegree_le]
    exact (e Q ρ).1 h⟩
  exact ⟨fun i => perm_cond_apply (c.1 i), c.2, fun i => ⟨homogeneous_component_is_homogeneous_homogeneous_vanishing_approximation (c1 i), coefficients_bounded_implies_height_bound (fun μ => al (.inl (i, μ, ()))) ((ackermann_bound_index_leq_A1 z _).trans (ackermann_level_ordering (by omega) Z))⟩,
    (e _ _).2 c2⟩
end fast_growing_bounds_algebraic.irreducible_triple_structure.homogeneous_vanishing_approximation
