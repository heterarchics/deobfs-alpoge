module

public import Proofs.bounded_monomial_eval
import Proofs.lift_bound_filtration

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_2

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime]

private theorem card_fintype_eq_ncard_filter (j s : B → ℕ) :
    Fintype.card (polarization_compatibility_structure p j s) = {I : graded_ideal_witt_constructions.spanning_communicator_condition (shifted_j j) | ∀ β, graded_ideal_witt_constructions.iterated_power_tower_bounded_height_finiteness p I β ≤ s β}.ncard :=
  Nat.card_eq_fintype_card.symm.trans (Nat.card_coe_set_eq _)

private theorem card_fintype_positive (j s : B → ℕ) : 0 < Fintype.card (polarization_compatibility_structure p j s) :=
  Fintype.card_pos_iff.2 ⟨⟨0, fun β => by simp [graded_ideal_witt_constructions.iterated_power_tower_bounded_height_finiteness]⟩⟩

theorem exists_s_nonempty (j : B → ℕ) (c : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ s : ℕ, ∀ (M : finite_strict_complete_distance.{0} (peirce_condition p)) (w : algebraic_cocycle_data M j c), Nonempty (lifting_data_unitary_approximation_setup w s η) := by
  obtain ⟨s, from_good⟩ := exists_degree_bound_with_small_ratio p (Fact.out : p.Prime).pos j (fun β => c * p ^ j β) hη
  rw [← card_fintype_eq_ncard_filter j s, ← card_fintype_eq_ncard_filter j fun β => s β + c * p ^ j β] at from_good
  refine ⟨Finset.univ.sup fun β => s β + c * p ^ j β, fun M w => ?_⟩
  have bound : ∀ β, s β + c * p ^ j β ≤ Finset.univ.sup fun β => s β + c * p ^ j β := fun β =>
    Finset.le_sup (f := fun β => s β + c * p ^ j β) (Finset.mem_univ β)
  have pos : (0 : ℝ) < Fintype.card (polarization_compatibility_structure p j s) := Nat.cast_pos.2 (card_fintype_positive j s)
  obtain ⟨C⟩ := exists_equiv_of_measurable w s
  obtain ⟨Z⟩ : Nonempty (quotient_projection_lift.structure_submodule_embedding_data C.𝕄 (Fintype.card (polarization_compatibility_structure p j s) : ℝ)⁻¹) :=
    quotient_projection_lift.nonempty_lift_construction C.𝕄 (Fintype.card (polarization_compatibility_structure p j s) : ℝ≥0)⁻¹ (inv_ne_zero (Nat.cast_ne_zero.2 (card_fintype_positive j s).ne'))
  obtain ⟨a, ha⟩ := quotient_projection_lift.exists_compatible_triple_instance C Z
  refine ⟨{ N := Z.N, a := a, lift := Z.lift, lift_inf := Z.lift_inf_2, lift_top := Z.lift_top_2
            lift_bound_3 S := ?_, valuation_linear_upper_bound S := ?_, singleton_lift_bound := ha.singleton_lift_bound bound, lift_of_set_bound := ha.lift_of_set_bound bound, move := ha.move }⟩
  ·
    let incl : polarization_compatibility_structure p j s → polarization_compatibility_structure p j fun β => s β + c * p ^ j β := fun I => ⟨I.1, fun β => (I.2 β).trans le_self_add⟩
    have inj : Function.Injective incl := fun _ _ e => Subtype.ext (Subtype.mk.inj e)
    have low := Z.norm_lift_lower_bound (inv_pos.2 pos).le inj
      (fun x hx => C.base x fun I hI => hx I fun ⟨I', e⟩ => hI (e ▸ I'.2)) S
    rwa [inv_mul_cancel_left₀ pos.ne'] at low
  ·
    have nonneg : 0 ≤ r_log_bound S := ENNReal.toReal_nonneg
    refine (Z.norm_lift_upper_bound (inv_pos.2 pos).le S).trans ?_
    rw [← mul_assoc, inv_mul_eq_div]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ pos).2 from_good) nonneg

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
