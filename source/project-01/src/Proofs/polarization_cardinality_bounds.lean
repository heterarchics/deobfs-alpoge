import Proofs.tower_equidistribution_conjectures
import Proofs.polarization_cardinality
import Proofs.simplex_volume_bounds
import Proofs.lift_bound_filtration

open scoped NNReal
noncomputable section
namespace bounded_height_framework_2.power_of_two_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.finite_strict_complete_distance entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_2
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime]

private theorem matrix_box_cardinality (j s : B → ℕ) : Fintype.card (polarization_compatibility_structure p j s) =
    {I : module_map_teichmuller.graded_ideal_witt_constructions.spanning_communicator_condition (shifted_j j) |
      ∀ β, module_map_teichmuller.graded_ideal_witt_constructions.iterated_power_tower_bounded_height_finiteness p I β ≤ s β}.ncard :=
  Nat.card_eq_fintype_card.symm.trans (Nat.card_coe_set_eq _)

private theorem card_positive_power_of_two_bounds (j s : B → ℕ) : 0 < Fintype.card (polarization_compatibility_structure p j s) :=
  Fintype.card_pos_iff.2 ⟨⟨0, fun β => by simp [module_map_teichmuller.graded_ideal_witt_constructions.iterated_power_tower_bounded_height_finiteness]⟩⟩

private theorem sub_module_index_bound {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {ι : Type}
    (G : lie_algebra_compatibility M ι) {S : M.Sub Unit} (hS : G.filtration_data_structure_module_map_teichmuller S) (H : Set ι) : S.map_algEndo (G.probability_x H) ≤ S := by
  classical
  unfold lie_algebra_compatibility.probability_x Finsupp.sum
  refine Finset.sum_induction _ (fun f => S.map_algEndo f ≤ S)
    (fun f g hf hg => (Sub.map_algEndo_add_le f g S).trans (sup_le hf hg))
    ((Sub.map_algEndo_zero S).trans_le bot_le) fun i _ => ?_
  dsimp only
  split_ifs
  · exact hS i
  · exact (Sub.map_algEndo_zero S).trans_le bot_le

theorem instance_power_of_two_bounds : equidistribution_conjecture := by
  intro p _ B _ _ j c η hη
  obtain ⟨s, from_good⟩ := exists_degree_bound_with_small_ratio p (Fact.out : p.Prime).pos j (fun β => c * p ^ j β) hη
  rw [← matrix_box_cardinality j s, ← matrix_box_cardinality j fun β => s β + c * p ^ j β] at from_good
  refine ⟨Finset.univ.sup fun β => s β + c * p ^ j β, fun M w => ?_⟩
  have bound : ∀ β, s β + c * p ^ j β ≤ Finset.univ.sup fun β => s β + c * p ^ j β := fun β =>
    Finset.le_sup (f := fun β => s β + c * p ^ j β) (Finset.mem_univ β)
  have pos : (0 : ℝ) < Fintype.card (polarization_compatibility_structure p j s) := Nat.cast_pos.2 (card_positive_power_of_two_bounds j s)
  obtain ⟨C⟩ := exists_equiv_of_measurable w s
  obtain ⟨Z⟩ : Nonempty (quotient_projection_lift.structure_submodule_embedding_data C.𝕄 (Fintype.card (polarization_compatibility_structure p j s) : ℝ)⁻¹) :=
    quotient_projection_lift.nonempty_lift_construction C.𝕄 (Fintype.card (polarization_compatibility_structure p j s) : ℝ≥0)⁻¹
      (inv_ne_zero (Nat.cast_ne_zero.2 (card_positive_power_of_two_bounds j s).ne'))
  obtain ⟨a, ha⟩ := quotient_projection_lift.exists_compatible_triple_instance C Z
  have mono : Monotone Z.lift := fun S S' h => by
    have meet := Z.lift_inf_2 S S'
    rw [inf_eq_left.2 h] at meet
    rw [meet]
    exact inf_le_right
  refine ⟨{ N := Z.N
            a := a
            lift := Z.lift
            lift_inf := Z.lift_inf_2
            lift_top := Z.lift_top_2
            length := fun S => ⟨?_, ?_⟩
            adjusted_value := fun S hS => ?_
            le_lift := fun d => ?_
            lift_le := fun H => ?_
            move := fun ε d => ?_ }⟩
  ·
    let incl : polarization_compatibility_structure p j s → polarization_compatibility_structure p j fun β => s β + c * p ^ j β :=
      fun I => ⟨I.1, fun β => (I.2 β).trans le_self_add⟩
    have inj : Function.Injective incl := fun _ _ e => Subtype.ext (Subtype.mk.inj e)
    have low := Z.norm_lift_lower_bound (inv_pos.2 pos).le inj
      (fun x hx => C.base x fun I hI => hx I fun ⟨I', e⟩ => hI (e ▸ I'.2)) S
    rwa [inv_mul_cancel_left₀ pos.ne'] at low
  ·
    have nonneg : 0 ≤ r_log_bound S := ENNReal.toReal_nonneg
    refine (Z.norm_lift_upper_bound (inv_pos.2 pos).le S).trans ?_
    rw [← mul_assoc, inv_mul_eq_div]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ pos).2 from_good) nonneg
  ·
    intro d
    rintro _ ⟨y, hy, rfl⟩
    refine (Z.mem_lift _ _).2 fun I => ?_
    have coeff := (Z.mem_lift S y).1 hy I
    change (fun _ : Unit => Z.rep ((a.G.π d).1 (y ())) I) ∈ S.1
    rw [ha.partition_of_unity_cell_measure_stabilizer, quotient_projection_lift.evaluation_on_fiber_set]
    exact sub_module_index_bound w.G hS _ ⟨_, coeff, rfl⟩
  · exact (ha.singleton_lift_bound bound d).trans
      (mono (w.G.fixed_points_monotone fun h hh _ β => ⟨(hh β).1.trans (Nat.le_add_right _ _), (hh β).2⟩))
  · exact (ha.lift_of_set_bound bound H).trans (a.G.fixed_points_monotone fun d ⟨h, hH, hh⟩ _ =>
      ⟨h, hH, fun β => ⟨(hh β).1.trans (Nat.le_add_right _ _), (hh β).2⟩⟩)
  · refine (ha.move ε d).trans
      (mono ((Sub.gc_map_comap_algEndo _).monotone_l (w.G.fixed_points_monotone fun h hh _ β => ?_)))
    have := bound β
    have := hh β
    omega

end bounded_height_framework_2.power_of_two_bounds_2
