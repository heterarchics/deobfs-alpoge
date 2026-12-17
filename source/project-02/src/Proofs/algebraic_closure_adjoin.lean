import Proofs.localization_subalgebra
import Proofs.valuation_transfer_chains

noncomputable section

namespace bounded_height_framework.height_valuation_transfer

open bounded_height_framework.V.extended_scheme_height_properties

namespace algebraic_closure_adjoin

variable {L K : Type} [Field L] [Field K] [Algebra L K]

def lift_to_extended_index {p : ℕ} (τ : Fin p → K) : IntermediateField L K :=
  (algebraicClosure (IntermediateField.adjoin L (Set.range τ)) K).restrictScalars L

theorem mem_algebraic_closure_iff_is_algebraic_algebraic_closure_adjoin {p : ℕ} (τ : Fin p → K) (x : K) :
    x ∈ lift_to_extended_index (L := L) τ ↔ IsAlgebraic (IntermediateField.adjoin L (Set.range τ)) x := by
  rw [lift_to_extended_index, IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]

theorem shift_flow_instance {p : ℕ} (τ : Fin p → K) (x : K) (hx : IsAlgebraic (lift_to_extended_index (L := L) τ) x) :
    x ∈ lift_to_extended_index (L := L) τ := by
  set F' := IntermediateField.adjoin L (Set.range τ)
  have h1 : IsAlgebraic (algebraicClosure F' K) x := hx
  have h2 : x ∈ algebraicClosure (algebraicClosure F' K) K := mem_algebraicClosure_iff.2 h1
  rw [algebraicClosure.algebraicClosure_eq_bot, IntermediateField.mem_bot] at h2
  obtain ⟨a, rfl⟩ := h2
  exact a.2

theorem tau_a_mem {p : ℕ} (τ : Fin p → K) (a : Fin p) : τ a ∈ lift_to_extended_index (L := L) τ :=
  (mem_algebraic_closure_iff_is_algebraic_algebraic_closure_adjoin τ _).2 (isAlgebraic_algebraMap (R := IntermediateField.adjoin L (Set.range τ))
    (⟨τ a, IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩⟩ :
      IntermediateField.adjoin L (Set.range τ)))

theorem pair_gives_transcendence_basis {p : ℕ} (τ : Fin p → K) (hτ : AlgebraicIndependent L τ) :
    IsTranscendenceBasis L (fun a => (⟨τ a, tau_a_mem τ a⟩ : lift_to_extended_index (L := L) τ)) := by
  set E := lift_to_extended_index (L := L) τ
  set τ₀ : Fin p → E := fun a => ⟨τ a, tau_a_mem τ a⟩
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
  refine ⟨AlgebraicIndependent.of_comp E.val hτ, ⟨fun e => ?_⟩⟩
  set Rx := Algebra.adjoin L (Set.range τ₀)
  have is_unit_preserved_under_ring_map : Rx.map E.val = Algebra.adjoin L (Set.range τ) := by
    rw [AlgHom.map_adjoin, ← Set.range_comp]
    rfl
  let φ : Rx ≃+* Algebra.adjoin L (Set.range τ) :=
    (Rx.equivMapOfInjective E.val Subtype.val_injective).toRingEquiv.trans
      (Subalgebra.equivOfEq _ _ is_unit_preserved_under_ring_map).toRingEquiv
  have he : IsAlgebraic (Algebra.adjoin L (Set.range τ)) (E.val e) :=
    (IntermediateField.isAlgebraic_adjoin_iff).1 ((mem_algebraic_closure_iff_is_algebraic_algebraic_closure_adjoin τ _).1 e.2)
  exact (isAlgebraic_ringHom_iff_of_comp_eq φ E.val.toRingHom Subtype.val_injective
    (by ext r; rfl)).1 he

end algebraic_closure_adjoin

theorem algebraic_closure_adjoin : implication_main_valuation_to_lift_intermediate_field := by
  intro h_subalgebra_le hSub L K _ _ _ _ X Δ p m τ f last_component_3
  obtain ⟨hτ, hf, -⟩ := h_subalgebra_le L K X Δ p m τ f last_component_3
  exact ⟨algebraic_closure_adjoin.lift_to_extended_index τ, fun a => ⟨τ a, algebraic_closure_adjoin.tau_a_mem τ a⟩,
    fun i => ⟨f i, (algebraic_closure_adjoin.mem_algebraic_closure_iff_is_algebraic_algebraic_closure_adjoin τ _).2 (hf i)⟩, hSub L K _ ⟨X⟩,
    algebraic_closure_adjoin.shift_flow_instance τ, algebraic_closure_adjoin.pair_gives_transcendence_basis τ hτ, fun _ => rfl,
    fun _ => rfl⟩

end bounded_height_framework.height_valuation_transfer
