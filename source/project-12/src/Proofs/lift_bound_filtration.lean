module

public import Proofs.frobenius_twist_graded

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.quotient_projection_lift
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_2

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {M : finite_strict_complete_distance.{0} (alg_closure_zmod_p_unitary_approximation_setup p)} {c : ℕ}
  {w : algebraic_cocycle_data M j c} {s : B → ℕ} {C : frobenius_data_unitary_approximation_setup w s} {r : ℝ} {Z : structure_submodule_embedding_data C.𝕄 r} {a : intertwining_operator_data Z.N j}

namespace structure_compatible_triple
variable (ha : structure_compatible_triple C Z a)
include ha

theorem taylor_coeff_in_submodule {d : B → ℕ} {y : Z.N.tomatroid_structure_entropy_decomposition_determinant_2.W} (hy : (fun _ : Unit => y) ∈ (a.G.sub_2 {d}).1) (I) :
    (fun _ : Unit => Z.rep y I) ∈ (w.G.sub_2 {h | frobenius_index_computation I h = d}).1 := by
  have fixed : (a.G.π d).1 y = y := by rwa [mem_sub_eval, a.G.indicator_singleton_x] at hy
  rw [← fixed, ha.partition_of_unity_cell_measure_stabilizer, evaluation_on_fiber_set]
  exact projected_constant_map_in_component _ _ _

theorem singleton_lift_bound {t : ℕ} (ht : ∀ β, s β + c * p ^ j β ≤ t) (d : B → ℕ) :
    a.G.sub_2 {d} ≤ Z.lift (w.G.sub_2 {h | ∀ β, h β * p ^ j β ≤ d β ∧ d β ≤ h β * p ^ j β + t}) := fun y hy => by
  refine (Z.mem_lift _ y).2 fun I => w.G.fixed_points_monotone ?_ (ha.taylor_coeff_in_submodule hy I)
  rintro h rfl - β
  exact ⟨(valuation_bounds_quotient_projection_lift I h β).1, (valuation_bounds_quotient_projection_lift I h β).2.trans (Nat.add_le_add_left (ht β) _)⟩

theorem lift_of_set_bound {t : ℕ} (ht : ∀ β, s β + c * p ^ j β ≤ t) (H : Set (B → ℕ)) : Z.lift (w.G.sub_2 H) ≤
    a.G.sub_2 {d | ∃ h ∈ H, ∀ β, h β * p ^ j β ≤ d β ∧ d β ≤ h β * p ^ j β + t} := fun y hy => by
  refine vanishing_outside_support_implies_membership a.G (v := y ()) fun d hd => Z.inj (funext fun I => ?_)
  have empty : {h | frobenius_index_computation I h = d} ∩ H = ∅ := Set.eq_empty_of_forall_notMem fun h ⟨e, hh⟩ =>
    hd ⟨h, hh, fun β => e ▸ ⟨(valuation_bounds_quotient_projection_lift I h β).1, (valuation_bounds_quotient_projection_lift I h β).2.trans (Nat.add_le_add_left (ht β) _)⟩⟩
  rw [ha.partition_of_unity_cell_measure_stabilizer, evaluation_on_fiber_set, ← (mem_sub_eval w.G).1 ((Z.mem_lift _ y).1 hy I), projection_idempotent_intersection, empty, idempotent_empty_set_is_zero, map_zero]
  rfl

theorem move (ε : graded_ideal_witt_constructions.main_hypothesis_structure_valuation_geometric_conditions_2 p B (alg_closure_zmod_p_unitary_approximation_setup p)) (d : B → ℕ) : (a.G.sub_2 {d}).map_algEndo (triple_from_xy a.T ε) ≤
    Z.lift ((w.G.sub_2 {h | ∀ β, h β * p ^ j β ≤ d β + c * p ^ j β}).map_algEndo (w.U ε).1) := by
  rintro _ ⟨y, hy, rfl⟩
  have low : ∀ I, (fun _ : Unit => Z.rep (y ()) I) ∈ (w.G.sub_2 {h | ∀ β, h β * p ^ j β ≤ d β}).1 := fun I => by
    refine w.G.fixed_points_monotone ?_ (ha.taylor_coeff_in_submodule hy I)
    rintro h rfl - β
    exact (valuation_bounds_quotient_projection_lift I h β).1
  have values : ∀ ξ : graded_ideal_witt_constructions.main_hypothesis_structure_valuation_geometric_conditions_2 p B (alg_closure_zmod_p_unitary_approximation_setup p),
      (fun _ : Unit => evaluate_bounded_monomials ξ fun I => (w.U ε)⁻¹.1.1 (Z.rep ((triple_from_xy a.T ε).1 (y ())) I)) ∈
        (w.G.sub_2 {h | ∀ β, h β * p ^ j β ≤ d β + c * p ^ j β}).1 := fun ξ => by
    rw [frobenius_twist_linear_map_compat, ha.val]
    refine endomorphism_preserves_component w.G (f := ((w.U ε)⁻¹ * (w.U ξ)⁻¹ * w.U (ξ + ε)).1) (fun h hh h' hh' => ?_)
      (frobenius_twist_preserves_sub low (ξ + ε))
    obtain ⟨β, hβ⟩ := not_forall.1 hh'
    refine w.conjugation_element_witt_ring_over_predicate_3 ξ ε h h' β (Nat.lt_of_mul_lt_mul_right (a := p ^ j β) ?_)
    have := hh β
    rw [add_mul]
    omega
  refine (Z.mem_lift _ _).2 fun I => ⟨_, frobenius_twist_grading_membership w.G values I, funext fun _ => ?_⟩
  exact LinearMap.congr_fun (congrArg Subtype.val (w.U ε).mul_inv) _
end structure_compatible_triple

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.quotient_projection_lift
