module

public import Proofs.bounded_monomial_evaluation
import Proofs.lift_bound_transfer

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_4

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime]

private theorem fintype_card_as_ncard (j s : B → ℕ) :
    Fintype.card (bounded_strip_region p j s) =
      {I : graded_ideal_witt_constructions.spanning_communicator_condition (shifted_j j) | ∀ β, graded_ideal_witt_constructions.iterated_power_tower_bounded_height_finiteness p I β ≤ s β}.ncard := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
  rfl

private theorem card_fintype_positive (j s : B → ℕ) : 0 < Fintype.card (bounded_strip_region p j s) :=
  Fintype.card_pos_iff.2 ⟨⟨0, fun β => by simp [graded_ideal_witt_constructions.iterated_power_tower_bounded_height_finiteness]⟩⟩

theorem existence_of_bound_witness (j : B → ℕ) (c : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ s : ℕ, ∀ (M : finite_strict_complete_distance.{0} (peirce_condition p)) (w : algebraic_cocycle_data M j c), Nonempty (lifting_data_unitary_approximation_setup w s η) := by
  obtain ⟨s₀, from_good⟩ := sieve_card_ratio_bound p (Fact.out : p.Prime).pos j (fun β => c * p ^ j β) hη
  refine ⟨Finset.univ.sup fun β => s₀ β + c * p ^ j β, fun M w => ?_⟩
  have ht : ∀ β, s₀ β + c * p ^ j β ≤ Finset.univ.sup fun β => s₀ β + c * p ^ j β :=
    fun β => Finset.le_sup (f := fun β => s₀ β + c * p ^ j β) (Finset.mem_univ β)
  have pos : (0 : ℝ) < Fintype.card (bounded_strip_region p j s₀) := by exact_mod_cast card_fintype_positive j s₀
  obtain ⟨C⟩ := equiv_basis_exists w s₀
  obtain ⟨Z⟩ := quotient_projection_lift.structure_nonempty_quotient_projection_lift C.𝕄 (Fintype.card (bounded_strip_region p j s₀) : ℝ≥0)⁻¹
    (inv_ne_zero (Nat.cast_ne_zero.2 (card_fintype_positive j s₀).ne'))
  obtain ⟨a, ha⟩ := quotient_projection_lift.exists_valid_element C Z
  have hr : (((Fintype.card (bounded_strip_region p j s₀) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) =
      (Fintype.card (bounded_strip_region p j s₀) : ℝ)⁻¹ := by simp
  refine ⟨{
    N := Z.N
    a := a
    lift := Z.lift
    lift_inf := Z.lift_preserves_inf_product_matroid_lift
    lift_top := Z.lift_top_2
    lift_bound_2 := fun S => ?_
    log_bound_by_cubic := fun S => ?_
    lift_lower_bound_lift_bound_transfer := ha.lift_lower_bound_lift_bound_transfer ht
    lift_upper_bound_lift_bound_transfer := ha.lift_upper_bound_lift_bound_transfer ht
    move := ha.move }⟩
  · have := Z.lift_card_bound (ι := bounded_strip_region p j s₀) (NNReal.coe_nonneg _)
      (f := fun I => ⟨I.1, fun β => (I.2 β).trans (Nat.le_add_right _ _)⟩)
      (fun _ _ e => Subtype.ext (Subtype.mk.inj e))
      (fun x hx => C.base x fun I hI => hx I fun ⟨I', e⟩ => hI (by rw [← e]; exact I'.2)) S
    refine le_of_eq_of_le ?_ this
    rw [hr, ← mul_assoc, inv_mul_cancel₀ pos.ne', one_mul]
  · have := Z.norm_lift_upper_bound (NNReal.coe_nonneg _) S
    refine this.trans ?_
    rw [hr, ← mul_assoc, ← div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
    rw [div_le_iff₀ pos, fintype_card_as_ncard, fintype_card_as_ncard]
    exact from_good

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
