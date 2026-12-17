module

public import Proofs.distinguished_subset_steps
public import Proofs.measure_cell_lattice

@[expose] public section

open MeasureTheory
noncomputable section
namespace entropy_decomposition_determinant
variable {L : Type*} [valued_complete_lattice L] {𝒟 : Set L} {Ω : Type*} [mΩ : MeasurableSpace Ω]

theorem step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.measurable_set_from_relation {x x' : step_function_structure_entropy_decomposition_determinant L} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x x') :
    distinguished_subset {S | step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level x x' S} := by
  obtain ⟨hb, ht, hs, hi, hc⟩ := h.sublattice_structure
  exact ⟨ht, hb, fun a ha b hb => hs ha hb, fun a ha b hb => hi ha hb, fun a ha => hc ha⟩

namespace distinguished_subset
variable (h : distinguished_subset 𝒟) (C : measure_cell_structure Ω L)

@[reducible] def refined_measurable_space : MeasurableSpace Ω where
  MeasurableSet' E := MeasurableSet E ∧ C.cell E ∈ 𝒟 ∧ C.cell Eᶜ ∈ 𝒟
  measurableSet_empty := ⟨MeasurableSet.empty, by rw [C.cell_empty_is_bot]; exact h.bot,
    by rw [Set.compl_empty, C.cell_univ_eq_top]; exact h.top⟩
  measurableSet_compl E hE := ⟨hE.1.compl, hE.2.2, by rw [compl_compl]; exact hE.2.1⟩
  measurableSet_iUnion E hE := ⟨MeasurableSet.iUnion fun n => (hE n).1,
    by rw [C.cell_union_eq_iSup fun n => (hE n).1]; exact h.sup_of_D_members_in_D fun n => (hE n).2.1,
    by rw [Set.compl_iUnion, C.cell_inter_eq_iInf fun n => (hE n).1.compl]
       exact h.iInf_in_D fun n => (hE n).2.2⟩

theorem measurable_in_refined_space {g : Ω → ℝ} (hg : Measurable g) (up : ∀ a, C.cell {ω | a ≤ g ω} ∈ 𝒟)
    (bounded_of_succ : ∀ a, C.cell {ω | a ≤ -g ω} ∈ 𝒟) : Measurable[h.refined_measurable_space C] g := by
  refine @measurable_of_Ici ℝ Ω _ _ _ (h.refined_measurable_space C) _ _ _ g fun a => ?_
  have hlt : {ω | a ≤ g ω}ᶜ = ⋃ n : ℕ, {ω | -(a - 1 / (n + 1)) ≤ -g ω} := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, Set.mem_iUnion, neg_le_neg_iff]
    constructor
    · intro hω
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hω)
      exact ⟨n, by linarith⟩
    · rintro ⟨n, hn⟩
      have : (0 : ℝ) < 1 / (n + 1) := by positivity
      linarith
  change MeasurableSet {ω | a ≤ g ω} ∧ C.cell {ω | a ≤ g ω} ∈ 𝒟 ∧ C.cell {ω | a ≤ g ω}ᶜ ∈ 𝒟
  refine ⟨measurableSet_le measurable_const hg, up a, ?_⟩
  rw [hlt, C.cell_union_eq_iSup (E := fun n : ℕ => {ω | -(a - 1 / (n + 1)) ≤ -g ω})
    fun n => measurableSet_le measurable_const hg.neg]
  exact h.sup_of_D_members_in_D fun n => bounded_of_succ _

include h in
theorem preimage_cell_measurable {J : Type*} {g : Ω → J → ℝ} (hg : Measurable g)
    (up : ∀ i a, C.cell {ω | a ≤ g ω i} ∈ 𝒟) (bounded_of_succ : ∀ i a, C.cell {ω | a ≤ -g ω i} ∈ 𝒟)
    {F : Set (J → ℝ)}
    (hF : MeasurableSet F) : C.cell (g ⁻¹' F) ∈ 𝒟 := by
  have hm : Measurable[h.refined_measurable_space C] g :=
    (@measurable_pi_iff Ω J (fun _ => ℝ) (h.refined_measurable_space C) _ g).2 fun i =>
      h.measurable_in_refined_space C (measurable_pi_iff.1 hg i) (up i) (bounded_of_succ i)
  obtain ⟨-, hc, -⟩ := hm hF
  exact hc
end distinguished_subset

end entropy_decomposition_determinant
