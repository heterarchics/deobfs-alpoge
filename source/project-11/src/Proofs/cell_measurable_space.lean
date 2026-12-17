module

public import Proofs.distinguished_subset
public import Proofs.measure_cell_lattice

@[expose] public section

open MeasureTheory
noncomputable section
namespace entropy_decomposition_determinant
variable {L : Type*} [valued_complete_lattice L] {𝒟 : Set L} {Ω : Type*} [mΩ : MeasurableSpace Ω]

theorem step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.measurable_set_nonempty_entropy_decomposition_determinant {x x' : step_function_structure_entropy_decomposition_determinant L} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x x') : distinguished_subset {S | step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level x x' S} :=
  let ⟨bot, top, sup, inf, lim⟩ := h.mirror_set_closure_properties
  ⟨top, bot, fun _ ha _ hb => sup ha hb, fun _ ha _ hb => inf ha hb, fun _ ha => lim ha⟩

namespace distinguished_subset
variable (h : distinguished_subset 𝒟) (C : measure_cell_structure Ω L)

@[reducible] def cell_measurable_space : MeasurableSpace Ω where
  MeasurableSet' E := MeasurableSet E ∧ C.cell E ∈ 𝒟 ∧ C.cell Eᶜ ∈ 𝒟
  measurableSet_empty := ⟨.empty, C.cell_empty_eq_bot ▸ h.bot, by rw [Set.compl_empty, C.cell_univ_eq_top]; exact h.top⟩
  measurableSet_compl E hE := ⟨hE.1.compl, hE.2.2, by rw [compl_compl]; exact hE.2.1⟩
  measurableSet_iUnion E hE := by
    refine ⟨.iUnion fun i => (hE i).1, ?_, ?_⟩
    · rw [C.cell_countable_union fun i => (hE i).1]
      exact h.distinguished_subset_closed_under_iSup fun i => (hE i).2.1
    · rw [Set.compl_iUnion, C.cell_countable_inter fun i => (hE i).1.compl]
      exact h.iInf_mem_D fun i => (hE i).2.2

theorem measurable_from_cell_upper_sets {g : Ω → ℝ} (hg : Measurable g) (up : ∀ a, C.cell {ω | a ≤ g ω} ∈ 𝒟)
    (eval_composed_with_w_nonzero : ∀ a, C.cell {ω | a ≤ -g ω} ∈ 𝒟) : Measurable[h.cell_measurable_space C] g := by
  refine @measurable_of_Ici _ _ _ _ _ (h.cell_measurable_space C) _ _ _ g fun a => ⟨hg measurableSet_Ici, up a, ?_⟩
  have below : (g ⁻¹' Set.Ici a)ᶜ = ⋃ n : ℕ, {ω | -a + 1 / (n + 1) ≤ -g ω} := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_Ici, not_le, Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨fun lt => ?_, fun ⟨n, le⟩ => ?_⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 lt)
      exact ⟨n, by linarith⟩
    · linarith [(Nat.one_div_pos_of_nat : (0 : ℝ) < 1 / (n + 1))]
  rw [below, C.cell_countable_union fun n => measurableSet_le measurable_const hg.fun_neg]
  exact h.distinguished_subset_closed_under_iSup fun n => eval_composed_with_w_nonzero _

include h in
theorem preimage_cell_membership {J : Type*} {g : Ω → J → ℝ} (hg : Measurable g)
    (up : ∀ i a, C.cell {ω | a ≤ g ω i} ∈ 𝒟) (eval_composed_with_w_nonzero : ∀ i a, C.cell {ω | a ≤ -g ω i} ∈ 𝒟) {F : Set (J → ℝ)}
    (hF : MeasurableSet F) : C.cell (g ⁻¹' F) ∈ 𝒟 := by
  have lp_element_measurable : Measurable[h.cell_measurable_space C] g := @Measurable.of_eval _ _ _ (h.cell_measurable_space C) _ g fun i =>
    h.measurable_from_cell_upper_sets C ((measurable_pi_apply i).comp hg) (up i) (eval_composed_with_w_nonzero i)
  exact (lp_element_measurable hF).2.1
end distinguished_subset

end entropy_decomposition_determinant
