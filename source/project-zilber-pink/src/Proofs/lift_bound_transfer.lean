module

public import Proofs.evaluation_filtration_shift

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.quotient_projection_lift
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_4

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
  {M : finite_strict_complete_distance.{0} (peirce_condition p)} {c : ℕ}
  {w : algebraic_cocycle_data M j c} {s : B → ℕ} {C : filtered_module_data w s} {r : ℝ} {Z : structure_quotient_projection_lift C.𝕄 r} {a : intertwining_operator_data Z.N j}

namespace structure_compatible_triple
variable (ha : structure_compatible_triple C Z a)
include ha

theorem finsupp_eval_mem_submodule {d : B → ℕ} {y : Z.N.tomatroid_structure_entropy_decomposition_determinant_4.W} (hy : (fun _ : Unit => y) ∈ (a.G.sub_2 {d}).1) (I) :
    (fun _ : Unit => Z.rep y I) ∈ (w.G.sub_2 {h | degree_shift_function I h = d}).1 := by
  rw [← (mem_iff_ev_mem a.G).1 hy, orthogonal_idempotent_decomposition_spectral_decomposition_core.singleton_indicator_eq_pi, ha.diag_weight_shift, filtration_component_identity]
  exact projected_constant_map_in_component w.G _ _

theorem lift_lower_bound_lift_bound_transfer {t : ℕ} (ht : ∀ β, s β + c * p ^ j β ≤ t) (d : B → ℕ) :
    a.G.sub_2 {d} ≤ Z.lift (w.G.sub_2 {h | ∀ β, h β * p ^ j β ≤ d β ∧ d β ≤ h β * p ^ j β + t}) := by
  intro y hy
  refine (Z.mem_lift _ y).2 fun I =>
    w.G.indicator_submodule_mono (fun h (hh : degree_shift_function I h = d) _ => ?_) (ha.finsupp_eval_mem_submodule (y := y ()) hy I)
  subst hh
  exact fun β => ⟨(degree_shift_bounds I h β).1, (degree_shift_bounds I h β).2.trans (Nat.add_le_add_left (ht β) _)⟩

theorem lift_upper_bound_lift_bound_transfer {t : ℕ} (ht : ∀ β, s β + c * p ^ j β ≤ t) (H : Set (B → ℕ)) : Z.lift (w.G.sub_2 H) ≤
    a.G.sub_2 {d | ∃ h ∈ H, ∀ β, h β * p ^ j β ≤ d β ∧ d β ≤ h β * p ^ j β + t} := by
  intro y hy
  refine annihilated_outside_s_implies_fixed a.G (v := y ()) fun d hd => Z.inj ?_
  rw [ha.diag_weight_shift, map_zero]
  funext I
  have hI := (mem_iff_ev_mem w.G).1 ((Z.mem_lift _ y).1 hy I)
  have e : {h | degree_shift_function I h = d} ∩ H = ∅ := Set.subset_empty_iff.1 fun h ⟨(hh : degree_shift_function I h = d), hH⟩ =>
    hd ⟨h, hH, fun β => hh ▸ ⟨(degree_shift_bounds I h β).1,
      (degree_shift_bounds I h β).2.trans (Nat.add_le_add_left (ht β) _)⟩⟩
  rw [filtration_component_identity, ← hI, graded_component_composition, e, indicator_empty_set_is_zero]
  rfl

theorem move (ε : graded_ideal_witt_constructions.triplet_structure p B (peirce_condition p)) (d : B → ℕ) : (a.G.sub_2 {d}).sub_map_by_endomorphism (predicate_from_base_condition a.T ε) ≤
    Z.lift ((w.G.sub_2 {h | ∀ β, h β * p ^ j β ≤ d β + c * p ^ j β}).sub_map_by_endomorphism (w.U ε).1) := by
  rintro _ ⟨y, hy, rfl⟩
  refine (Z.mem_lift _ _).2 fun k => ⟨_, evaluation_membership_from_universal w.G
    (x := fun I => (w.U ε)⁻¹.1.1 (Z.rep ((predicate_from_base_condition a.T ε).1 (y ())) I)) (fun ξ => ?_) k,
    funext fun _ => LinearMap.congr_fun (congrArg Subtype.val (w.U ε).mul_inv) _⟩
  rw [evaluation_commutes_with_morphism_quotient_projection_lift, ha.val]
  refine cross_projection_vanishing_transfer w.G (f := ((w.U ε)⁻¹ * (w.U ξ)⁻¹ * w.U (ξ + ε)).1) (fun h hh h' hh' => ?_)
    (evaluation_preserves_subobject (fun I => w.G.indicator_submodule_mono (s' := {h | ∀ β, h β * p ^ j β ≤ d β})
      (fun h (hh : degree_shift_function I h = d) _ β => hh ▸ (degree_shift_bounds I h β).1)
      (ha.finsupp_eval_mem_submodule (y := y ()) hy I)) _)
  obtain ⟨β, hβ⟩ := not_forall.1 hh'
  refine w.cocycle_property ξ ε h h' β (Nat.lt_of_mul_lt_mul_right (?_ : (h β + c) * p ^ j β < _))
  have := hh β
  rw [add_mul]; omega
end structure_compatible_triple

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.quotient_projection_lift
