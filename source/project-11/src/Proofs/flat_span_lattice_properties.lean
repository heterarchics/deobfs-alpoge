module

public import Proofs.flat_structure_representations
public import Proofs.orthogonal_pair_congruence

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant
open normed_smul_metric_space
namespace Flat
variable {L : Type*} [valued_complete_lattice L] {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {Φ : Flat L ν}
  {f g : Ω → ℝ} {x y z : step_function_structure_entropy_decomposition_determinant L} {A B : Set Ω} {S T : L}

theorem set_indicator_representation.unique_2 (hS : Φ.set_indicator_representation A S) (hT : Φ.set_indicator_representation A T) : S = T := le_antisymm (hS.mono hT subset_rfl) (hT.mono hS subset_rfl)

theorem set_indicator_representation.congr (hS : Φ.set_indicator_representation A S) (h : A = B) : Φ.set_indicator_representation B S := h ▸ hS

theorem H_dominates_image (hx : Φ.Rep f x) (hy : Φ.Rep (fun ω => -f ω) y) : is_orthogonal_pair x y := by
  have := Φ.add hx hy
  simp only [add_neg_cancel] at this
  exact unique_2 this Φ.zero_2

theorem step_bound_transfer (hx : Φ.Rep f x) (hy : Φ.Rep (fun ω => -f ω) y) (hz : Φ.Rep g z) : is_orthogonal_all_levels x y z := by
  rw [(H_dominates_image hx hy).step_decomposition_iff, Φ.up_n_eq_low_iff hz hx, Φ.up_n_eq_low_iff hz hy]
  simp only [mul_neg, integral_neg, add_neg_cancel]

theorem is_difference_neg (hx : Φ.Rep f x) (hy : Φ.Rep g y) (h : is_orthogonal_pair x y) : Φ.Rep (fun ω => -f ω) y := by
  obtain ⟨u, hu⟩ := Φ.ex (Φ.lp_element_measurable hx).neg (Φ.memLp hx).neg
  rwa [(H_dominates_image hx hu).relation_unique_step h (step_bound_transfer hx hu hy)]

variable [IsFiniteMeasure ν]
theorem flat_span_empty_is_bot (Φ : Flat L ν) : Φ.set_indicator_representation ∅ ⊥ := by
  obtain ⟨S, hS⟩ := Φ.flat_step_exists .empty
  rwa [← valued_complete_lattice.val_nonpos_eq_bot (a := S) (by rw [hS.basic_pair_val_eq_real, measureReal_empty])]

theorem flat_span_univ_is_top (Φ : Flat L ν) : Φ.set_indicator_representation univ ⊤ := by
  obtain ⟨S, hS⟩ := Φ.flat_step_exists .univ
  rwa [← valued_complete_lattice.val_ge_diameter_eq_top (a := S) (by rw [hS.basic_pair_val_eq_real, Φ.measure_univ_equals_volume])]

theorem set_indicator_representation.covered_sup {J : Type*} (s : Finset J) {E : J → Set Ω} {U : J → L} (h : ∀ j ∈ s, Φ.set_indicator_representation (E j) (U j)) :
    Φ.set_indicator_representation (⋃ j ∈ s, E j) (s.sup U) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.flat_span_empty_is_bot
  | insert j s _ ih =>
    rw [Finset.set_biUnion_insert, Finset.sup_insert]
    exact (h j (Finset.mem_insert_self j s)).sup_2 (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem set_indicator_representation.ker_range_is_compl (hS : Φ.set_indicator_representation A S) (hT : Φ.set_indicator_representation Aᶜ T) : IsCompl S T :=
  ⟨disjoint_iff.2 (((hS.combine_x hT).congr (inter_compl_self A)).unique_2 Φ.flat_span_empty_is_bot),
    codisjoint_iff.2 (((hS.sup_2 hT).congr (union_compl_self A)).unique_2 Φ.flat_span_univ_is_top)⟩

theorem set_indicator_representation.split {U : L} (hS : Φ.set_indicator_representation A S) (hT : Φ.set_indicator_representation Aᶜ T) (hU : Φ.set_indicator_representation B U) : U = (U ⊓ S) ⊔ (U ⊓ T) :=
  hU.unique_2 (((hU.combine_x hS).sup_2 (hU.combine_x hT)).congr (inter_union_compl B A))

theorem rep_from_level_sets (hf : Measurable f) (h2 : MemLp f 2 ν) (h : ∀ a, Φ.set_indicator_representation (f ⁻¹' Ici a) (x.step a)) : Φ.Rep f x := by
  obtain ⟨u, hu⟩ := Φ.ex hf h2
  rwa [show x = u from step_function_structure_entropy_decomposition_determinant.ext (funext fun a => (h a).unique_2 (flat_step_preimage_Ici hu a))]

theorem bounded_shift (hx : Φ.Rep f x) (c : ℝ) : Φ.Rep (fun ω => f ω + c) (x.bounded_shift c) :=
  rep_from_level_sets ((Φ.lp_element_measurable hx).add_const c) ((Φ.memLp hx).add (memLp_const c)) fun a =>
    (flat_step_preimage_Ici hx (a - c)).congr (by ext ω; simp)
end Flat

theorem pairwise_orthogonality.pair_rep_existence {L : Type*} [valued_complete_lattice L] {J : Type} [Fintype J] {x x' : J → step_function_structure_entropy_decomposition_determinant L} (h : pairwise_orthogonality x x') :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ν : Measure Ω) (_ : IsFiniteMeasure ν) (Φ : Flat L ν) (f : J → Ω → ℝ),
      ∀ j, Φ.Rep (f j) (x j) ∧ Φ.Rep (fun ω => -f j ω) (x' j) := by
  have H : pairwise_orthogonality (Sum.elim x x') (Sum.elim x' x) := by
    refine ⟨fun j => ?_, fun i j => ?_⟩
    · cases j with
      | inl j => exact h.H_dominates_image j
      | inr j => exact (h.H_dominates_image j).symm
    · rcases i with i | i <;> rcases j with j | j
      exacts [h.step_bound_transfer i j, (h.step_bound_transfer i j).symm, (h.step_bound_transfer i j).imp is_orthogonal_all_levels.symm is_orthogonal_all_levels.symm,
        (h.step_bound_transfer i j).symm.imp is_orthogonal_all_levels.symm is_orthogonal_all_levels.symm]
  obtain ⟨ν, fin, Φ, rep⟩ := H.exists_bounded_finite_set
  exact ⟨_, _, ν, fin, Φ, fun j ω => ω (.inl j), fun j =>
    ⟨rep (.inl j), Flat.is_difference_neg (rep (.inl j)) (rep (.inr j)) (h.H_dominates_image j)⟩⟩

end entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant
