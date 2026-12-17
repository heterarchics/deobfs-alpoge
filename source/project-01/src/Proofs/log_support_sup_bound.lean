import Proofs.valuation_wronskian_implications

noncomputable section

open NumberField

namespace bounded_height_framework_2.schneider_transcendence_height.valuation_ring_hom_properties

open Classical in
theorem log_support_finite_valuation_ring_hom_properties_7 {F B ι : Type} [Field F] [NumberField F] [Finite B] [Finite ι] (J : B → F)
    (U : B → ι → F) (left_kernel_of_one_minus_eps : ∀ β, J β ≠ 0) (hU : ∀ β i, U β i ≠ 0) (b : FinitePlace F → B) :
    (fun w : FinitePlace F => Real.log (w (J (b w))) -
      if ∃ i, w (U (b w) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0).support.Finite := by
  classical
  have hfin : (⋃ β, ((fun w : FinitePlace F => w (J β)).mulSupport ∪
      ⋃ i, (fun w : FinitePlace F => w (U β i)).mulSupport)).Finite :=
    Set.finite_iUnion fun β => Set.Finite.union (FinitePlace.hasFiniteMulSupport (left_kernel_of_one_minus_eps β))
      (Set.finite_iUnion fun i => FinitePlace.hasFiniteMulSupport (hU β i))
  refine hfin.subset fun w hw => ?_
  by_contra hns
  apply hw
  simp only [Set.mem_iUnion, Set.mem_union, Function.mem_mulSupport, not_exists, not_or, not_not] at hns
  obtain ⟨h1, h2⟩ := hns (b w)
  simp [h1, h2]

theorem log_sup_bound_by_B {F : Type} [Field F] (w : AbsoluteValue F ℝ) {n : ℕ} (integrated_slice_measure : Fin (n + 1) → F) (hf : integrated_slice_measure 0 ≠ 0)
    {a C J : ℝ} (ha : 0 < a) (hC : 0 < C) (left_kernel_of_one_minus_eps : 0 < J) (m : ℕ) (h : ∀ i, a * w (integrated_slice_measure i) ≤ C * J ^ m) :
    Real.log (⨆ i, w (integrated_slice_measure i)) ≤ Real.log C + m * Real.log J - Real.log a := by
  have hbdd : BddAbove (Set.range fun i => w (integrated_slice_measure i)) := (Set.finite_range _).bddAbove
  have hpos : 0 < ⨆ i, w (integrated_slice_measure i) := lt_of_lt_of_le (w.pos hf) (le_ciSup hbdd 0)
  have hle : ⨆ i, w (integrated_slice_measure i) ≤ C * J ^ m / a :=
    ciSup_le fun i => (le_div_iff₀ ha).2 (by rw [mul_comm]; exact h i)
  calc Real.log (⨆ i, w (integrated_slice_measure i)) ≤ Real.log (C * J ^ m / a) := Real.log_le_log hpos hle
    _ = Real.log C + m * Real.log J - Real.log a := by
      rw [Real.log_div (by positivity) ha.ne', Real.log_mul hC.ne' (by positivity), Real.log_pow]

end bounded_height_framework_2.schneider_transcendence_height.valuation_ring_hom_properties
