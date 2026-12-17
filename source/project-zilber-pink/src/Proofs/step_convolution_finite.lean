module

public import Proofs.step_function_operations

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.step_convolution_cross_integrals
variable {L : Type*} [valued_complete_lattice L]

theorem antitone_iInf_sup_le {ι : Type*} [LinearOrder ι] [Nonempty ι] {u v : ι → L}
    (hu : Antitone u) (boolean_component_weight : Antitone v) : ⨅ c, u c ⊔ v c ≤ (⨅ c, u c) ⊔ ⨅ c, v c := by
  have h1 : ⨅ c, u c ⊔ v c ≤ ⨅ c, ⨅ d, u c ⊔ v d :=
    le_iInf₂ fun c d => (iInf_le _ (max c d)).trans
      (sup_le_sup (hu (le_max_left c d)) (boolean_component_weight (le_max_right c d)))
  refine h1.trans (le_of_eq ?_)
  simp_rw [← valued_complete_lattice.sup_distrib_iInf_codirected boolean_component_weight.directed_ge, sup_comm _ (⨅ d, v d)]
  exact (valued_complete_lattice.sup_distrib_iInf_codirected hu.directed_ge _).symm

theorem antitone_iInf_finset_sup_le {ι κ : Type*} [LinearOrder ι] [Nonempty ι] {u : κ → ι → L}
    (hu : ∀ k, Antitone (u k)) (s : Finset κ) :
    ⨅ c, s.sup (u · c) ≤ s.sup fun k => ⨅ c, u k c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    simp only [Finset.sup_insert]
    have hs : Antitone fun c => s.sup (u · c) := fun a b h =>
      Finset.sup_mono_fun fun j _ => hu j h
    exact (antitone_iInf_sup_le (hu k) hs).trans (sup_le_sup_left ih _)

structure iterative_sequence_structure (x : step_function_structure_entropy_decomposition_determinant L) {n : ℕ} (β : Fin (n + 1) → ℝ) : Prop where
  strict : StrictMono β
  top : x.step (β 0) = ⊤
  next : ∀ a, x.step a = ⊥ ∨ ∃ i, a ≤ β i ∧ x.step a = x.step (β i)
  high : ∀ a, β (Fin.last n) < a → x.step a = ⊥

theorem nonempty_lift_structure {x : step_function_structure_entropy_decomposition_determinant L} (hx : (range x.step).Finite) :
    ∃ (n : ℕ) (β : Fin (n + 1) → ℝ), iterative_sequence_structure x β := by
  classical
  obtain ⟨n, β, hβ, h0, hx⟩ := finite_step_strictly_monic_decomposition hx
  refine ⟨n, β, hβ, h0, fun a => ?_, fun a ha => ?_⟩
  · by_cases h : ∃ i, a ≤ β i
    · right
      set t := Finset.univ.filter fun i => a ≤ β i
      have ht : t.Nonempty := let ⟨i, hi⟩ := h; ⟨i, by simp [t, hi]⟩
      have hm := (Finset.mem_filter.1 (t.min'_mem ht)).2
      refine ⟨t.min' ht, hm, le_antisymm ?_ (x.anti hm)⟩
      rw [hx a]
      refine iSup₂_le fun j hj => x.anti (hβ.monotone (t.min'_le j ?_))
      simp [t, hj]
    · left
      push Not at h
      rw [hx a]
      exact le_bot_iff.1 (iSup₂_le fun j hj => absurd hj (not_le.2 (h j)))
  · rw [hx a]
    refine le_bot_iff.1 (iSup₂_le fun j hj => absurd hj (not_le.2 ?_))
    exact lt_of_le_of_lt (hβ.monotone (Fin.le_last j)) ha

theorem iterative_sequence_structure.bot_2 {x : step_function_structure_entropy_decomposition_determinant L} {n : ℕ} {β : Fin (n + 1) → ℝ} (h : iterative_sequence_structure x β) :
    ∃ a, x.step a = ⊥ :=
  ⟨β (Fin.last n) + 1, h.high _ (lt_add_one _)⟩

theorem iterative_sequence_structure.convolution_finite {x : step_function_structure_entropy_decomposition_determinant L} {n : ℕ} {β : Fin (n + 1) → ℝ} (h : iterative_sequence_structure x β) (y : step_function_structure_entropy_decomposition_determinant L)
    (c : ℝ) : ⨆ a, x.step a ⊓ y.step (c - a) =
      Finset.univ.sup fun i => x.step (β i) ⊓ y.step (c - β i) := by
  refine le_antisymm (iSup_le fun a => ?_)
    (Finset.sup_le fun i _ => le_iSup (fun a => x.step a ⊓ y.step (c - a)) (β i))
  rcases h.next a with h0 | ⟨i, hi, he⟩
  · simp [h0]
  · rw [he]
    refine le_trans (inf_le_inf_left _ (y.anti ?_)) 
      (Finset.le_sup (f := fun i => x.step (β i) ⊓ y.step (c - β i)) (Finset.mem_univ i))
    linarith

theorem step_iio_le_step (y : step_function_structure_entropy_decomposition_determinant L) (c b : ℝ) : ⨅ c' : Iio c, y.step (c' - b) ≤ y.step (c - b) := by
  rw [y.left (c - b)]
  refine le_iInf₂ fun d hd => (iInf_le _ ⟨d + b, ?_⟩).trans (by simp)
  simp only [mem_Iio] at hd ⊢
  linarith

theorem convolution_step_formula_step_convolution_cross_integrals_3 {x : step_function_structure_entropy_decomposition_determinant L} (hx : (range x.step).Finite) (y : step_function_structure_entropy_decomposition_determinant L) (c : ℝ) :
    (height_sum_le_bounded_arithmetic_instances_3 x y).step c = ⨆ a, x.step a ⊓ y.step (c - a) := by
  obtain ⟨n, β, h⟩ := nonempty_lift_structure hx
  rw [sum_decomposition_sum_elim]
  refine le_antisymm ?_ (le_iInf₂ fun c' hc' => iSup_mono fun a =>
    inf_le_inf_left _ (y.anti (by simp only [mem_Iio] at hc'; linarith)))
  rw [h.convolution_finite, iInf_subtype']
  simp_rw [h.convolution_finite]
  have : Nonempty (Iio c) := ⟨⟨c - 1, by simp⟩⟩
  refine (antitone_iInf_finset_sup_le (u := fun i (c' : Iio c) => x.step (β i) ⊓ y.step (c' - β i))
    (fun i a b hab => inf_le_inf_left _ (y.anti (by
      have : (a : ℝ) ≤ b := hab
      linarith))) _).trans (Finset.sup_mono_fun fun i _ => ?_)
  exact le_inf (iInf_le_of_le ⟨c - 1, by simp⟩ inf_le_left)
    ((iInf_mono fun _ => inf_le_right).trans (step_iio_le_step y c (β i)))

theorem sum_in_sublattice {S : Sublattice L} {x y : step_function_structure_entropy_decomposition_determinant L} (hx : (range x.step).Finite)
    (hxS : ∀ a, x.step a ∈ S) (hyS : ∀ a, y.step a ∈ S) (c : ℝ) : (height_sum_le_bounded_arithmetic_instances_3 x y).step c ∈ S := by
  obtain ⟨n, β, h⟩ := nonempty_lift_structure hx
  rw [convolution_step_formula_step_convolution_cross_integrals_3 hx, h.convolution_finite]
  exact S.supClosed.finsetSup_mem Finset.univ_nonempty fun i _ => S.infClosed (hxS _) (hyS _)

private theorem convolution_step_symmetric_inequality (x y : step_function_structure_entropy_decomposition_determinant L) (c : ℝ) :
    ⨆ a, x.step a ⊓ y.step (c - a) ≤ ⨆ a, y.step a ⊓ x.step (c - a) :=
  iSup_le fun a => le_iSup_of_le (c - a) (by rw [sub_sub_cancel, inf_comm])

theorem lattice_op_symmetric (x y : step_function_structure_entropy_decomposition_determinant L) : height_sum_le_bounded_arithmetic_instances_3 x y = height_sum_le_bounded_arithmetic_instances_3 y x := by
  ext c
  simp only [sum_decomposition_sum_elim]
  exact le_antisymm (iInf₂_mono fun c' _ => convolution_step_symmetric_inequality x y c')
    (iInf₂_mono fun c' _ => convolution_step_symmetric_inequality y x c')

end entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.step_convolution_cross_integrals
