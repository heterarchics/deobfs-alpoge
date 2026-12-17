import Proofs.valuation_wronskian_implications

namespace bounded_height_framework.schneider_transcendence_height.valuation_subring_indicator

variable {K : Type} [Field K]

def is_valuation_subring_indicator (f : K → Bool) : Prop :=
  f 0 = true ∧ f 1 = true ∧ (∀ x y, f x = true → f y = true → f (x + y) = true) ∧
    (∀ x y, f x = true → f y = true → f (x * y) = true) ∧ (∀ x, f x = true → f (-x) = true) ∧
      ∀ x, f x = true ∨ f x⁻¹ = true

def valuation_subring_of_indicator (f : K → Bool) (hf : is_valuation_subring_indicator f) : ValuationSubring K where
  carrier := {x | f x = true}
  zero_mem' := hf.1
  one_mem' := hf.2.1
  add_mem' := fun {a b} ha hb => hf.2.2.1 a b ha hb
  mul_mem' := fun {a b} ha hb => hf.2.2.2.1 a b ha hb
  neg_mem' := fun {a} ha => hf.2.2.2.2.1 a ha
  mem_or_inv_mem' := hf.2.2.2.2.2

theorem mem_valuation_subring_iff_indicator (f : K → Bool) (hf : is_valuation_subring_indicator f) (x : K) :
    x ∈ valuation_subring_of_indicator f hf ↔ f x = true :=
  Iff.rfl

noncomputable def admissible_indicator (O : ValuationSubring K) : K → Bool := fun x => @decide (x ∈ O) (Classical.dec _)

theorem indicator_true_iff_mem (O : ValuationSubring K) (x : K) : admissible_indicator O x = true ↔ x ∈ O := by
  simp [admissible_indicator]

theorem indicator_false_iff_not_mem (O : ValuationSubring K) (x : K) : admissible_indicator O x = false ↔ x ∉ O := by
  simp [admissible_indicator]

theorem valuation_subring_is_integral (O : ValuationSubring K) : is_valuation_subring_indicator (admissible_indicator O) := by
  simp only [is_valuation_subring_indicator, indicator_true_iff_mem]
  exact ⟨O.zero_mem, O.one_mem, fun x y => O.add_mem x y, fun x y => O.mul_mem x y, fun x => O.neg_mem x, O.mem_or_inv_mem⟩

theorem valuation_lt_one_iff_valuation_subring_indicator (O : ValuationSubring K) (b : K) : O.valuation b < 1 ↔ b = 0 ∨ b⁻¹ ∉ O := by
  by_cases hb : b = 0
  · simp [hb]
  rw [← O.valuation_le_one_iff, map_inv₀]
  have h0 : 0 < O.valuation b := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hb)
  simp only [hb, false_or, inv_le_one₀ h0, not_le]

theorem is_closed_integral_set : IsClosed {f : K → Bool | is_valuation_subring_indicator f} := by
  have hc : ∀ x : K, Continuous fun f : K → Bool => f x := fun x => continuous_apply x
  simp only [is_valuation_subring_indicator, Set.ofPred_and, Set.ofPred_forall, Set.ofPred_or]
  refine (isClosed_discrete {true} |>.preimage (hc 0)).inter
    ((isClosed_discrete {true} |>.preimage (hc 1)).inter
    ((isClosed_iInter fun x => isClosed_iInter fun y => ?_).inter
    ((isClosed_iInter fun x => isClosed_iInter fun y => ?_).inter
    ((isClosed_iInter fun x => ?_).inter (isClosed_iInter fun x => ?_)))))
  · exact (isClosed_discrete {t : Bool × Bool × Bool | t.1 = true → t.2.1 = true → t.2.2 = true}).preimage
      ((hc x).prodMk ((hc y).prodMk (hc (x + y))))
  · exact (isClosed_discrete {t : Bool × Bool × Bool | t.1 = true → t.2.1 = true → t.2.2 = true}).preimage
      ((hc x).prodMk ((hc y).prodMk (hc (x * y))))
  · exact (isClosed_discrete {t : Bool × Bool | t.1 = true → t.2 = true}).preimage ((hc x).prodMk (hc (-x)))
  · exact ((isClosed_discrete {true}).preimage (hc x)).union ((isClosed_discrete {true}).preimage (hc x⁻¹))

end bounded_height_framework.schneider_transcendence_height.valuation_subring_indicator

namespace bounded_height_framework.schneider_transcendence_height

open valuation_subring_indicator in
theorem ax_finite_valuation_cover_proved : ax_finite_valuation_cover := by
  intro K ι _ A B h
  let U : ι → Set (K → Bool) := fun i =>
    (⋂ a ∈ A i, {f | f a = true}) ∩ ⋂ b ∈ B i, {f | b = 0 ∨ f b⁻¹ = false}
  have hc : ∀ x : K, Continuous fun f : K → Bool => f x := fun x => continuous_apply x
  have hU : ∀ i, IsOpen (U i) := fun i =>
    (isOpen_biInter_finset fun a _ => (isOpen_discrete {true}).preimage (hc a)).inter
      (isOpen_biInter_finset fun b _ => (isOpen_discrete {t : Bool | b = 0 ∨ t = false}).preimage (hc b⁻¹))
  have hcov : {f : K → Bool | is_valuation_subring_indicator f} ⊆ ⋃ i, U i := by
    intro f hf
    obtain ⟨i, hA, hB⟩ := h (valuation_subring_of_indicator f hf)
    refine Set.mem_iUnion.2 ⟨i, Set.mem_iInter₂.2 fun a ha => hA a ha, Set.mem_iInter₂.2 fun b hb => ?_⟩
    have := (valuation_lt_one_iff_valuation_subring_indicator _ b).1 (hB b hb)
    simpa [mem_valuation_subring_iff_indicator] using this
  obtain ⟨s, hs⟩ := is_closed_integral_set.isCompact.elim_finite_subcover U hU hcov
  refine ⟨s, fun O => ?_⟩
  obtain ⟨i, hi, hf⟩ := Set.mem_iUnion₂.1 (hs (valuation_subring_is_integral O))
  refine ⟨i, hi, fun a ha => (indicator_true_iff_mem O a).1 (Set.mem_iInter₂.1 hf.1 a ha), fun b hb => ?_⟩
  rw [valuation_lt_one_iff_valuation_subring_indicator]
  have := Set.mem_iInter₂.1 hf.2 b hb
  simpa [indicator_false_iff_not_mem] using this

end bounded_height_framework.schneider_transcendence_height
