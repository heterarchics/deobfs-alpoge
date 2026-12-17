module

public import Proofs.submodule_transfer_iso

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal

noncomputable section

namespace spectral_character_approximation.matroid_extension.step_function_measurable

open entropy_decomposition_determinant

variable {𝔏 : Type} [valued_complete_lattice 𝔏] (v : theory_with_continuous_lub 𝔏)

theorem step_eventually_top {y : step_function_structure_entropy_decomposition_determinant 𝔏} (hy : (Set.range y.step).Finite) :
    ∃ a, ∀ β ≤ a, y.step β = ⊤ := by
  classical
  have hex : ∀ S : hy.toFinset, ∃ a, y.step a = S := fun S => hy.mem_toFinset.1 S.2
  choose f hf using hex
  obtain ⟨a, ha⟩ : BddBelow (Set.range f) := (Set.finite_range f).bddBelow
  refine ⟨a, fun β hβ => top_unique ?_⟩
  rw [← y.step_preserves_path_property.top]
  refine iSup_le fun c => ?_
  have hc : y.step c ∈ hy.toFinset := hy.mem_toFinset.2 ⟨c, rfl⟩
  calc y.step c = y.step (f ⟨_, hc⟩) := (hf ⟨_, hc⟩).symm
    _ ≤ y.step β := y.step_preserves_path_property.anti (hβ.trans (ha ⟨⟨_, hc⟩, rfl⟩))

theorem finite_range_step_attains_bot {y : step_function_structure_entropy_decomposition_determinant 𝔏} (hy : (Set.range y.step).Finite) :
    ∃ b, ∀ β ≥ b, y.step β = ⊥ := by
  classical
  have hex : ∀ S : hy.toFinset, ∃ a, y.step a = S := fun S => hy.mem_toFinset.1 S.2
  choose f hf using hex
  obtain ⟨b, hb⟩ : BddAbove (Set.range f) := (Set.finite_range f).bddAbove
  refine ⟨b, fun β hβ => bot_unique ?_⟩
  rw [← y.step_preserves_path_property.bot]
  refine le_iInf fun c => ?_
  have hc : y.step c ∈ hy.toFinset := hy.mem_toFinset.2 ⟨c, rfl⟩
  calc y.step β ≤ y.step (f ⟨_, hc⟩) := y.step_preserves_path_property.anti ((hb ⟨⟨_, hc⟩, rfl⟩).trans hβ)
    _ = y.step c := hf ⟨_, hc⟩

theorem step_preimage_measurable (y : step_function_structure_entropy_decomposition_determinant 𝔏) (S : 𝔏) : MeasurableSet (y.step ⁻¹' {S}) := by
  refine Set.OrdConnected.measurableSet ⟨fun x hx z hz c hc => ?_⟩
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hx hz ⊢
  have h1 : y.step c ≤ y.step x := y.step_preserves_path_property.anti hc.1
  have h2 : y.step z ≤ y.step c := y.step_preserves_path_property.anti hc.2
  rw [hx] at h1
  rw [hz] at h2
  exact le_antisymm h1 h2

theorem measurable_comp_step_finite_range {y : step_function_structure_entropy_decomposition_determinant 𝔏} (hy : (Set.range y.step).Finite) (g : 𝔏 → ℝ) :
    Measurable fun β : ℝ => g (y.step β) := by
  intro s _
  have h_set_eq_singleton : (fun β : ℝ => g (y.step β)) ⁻¹' s =
      ⋃ S ∈ Set.range y.step ∩ g ⁻¹' s, y.step ⁻¹' {S} := by
    ext β
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_range,
      Set.mem_singleton_iff, exists_prop]
    constructor
    · intro h
      exact ⟨_, ⟨⟨β, rfl⟩, h⟩, rfl⟩
    · rintro ⟨S, ⟨-, hS⟩, rfl⟩
      exact hS
  rw [h_set_eq_singleton]
  exact (hy.subset Set.inter_subset_left).measurableSet_biUnion fun S _ =>
    step_preimage_measurable y S

theorem integrable_comp_step_finite_range {y : step_function_structure_entropy_decomposition_determinant 𝔏} (hy : (Set.range y.step).Finite) {k : v.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X}
    (hk : v.lub_value k = 0) : Integrable fun β : ℝ => v.T.limit_under_at_top_def (v.stab_preserved_under (y.step β)) k.pt.1 := by
  have transition_matrix_existence : v.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value k.pt.1 = 0 := hk
  have adjoin_composition_surjective_valuation_comap_integrality : v.T.limit_under_at_top_def (v.stab_preserved_under ⊤) k.pt.1 = 0 := by
    have h := ring_like_structure_on_relation.height_of_full_pow (T := v.T) (ι := Unit) k.pt.2
    rw [ring_like_structure_on_relation.sub_pow_unit_eq_id, transition_matrix_existence, mul_zero] at h
    rw [v.top_equals_T_o]
    exact h
  have h_limit_zero : v.T.limit_under_at_top_def (v.stab_preserved_under ⊥) k.pt.1 = 0 := by
    rw [v.bot_eq_bot]
    exact ring_like_structure_on_relation.height_of_bot_is_zero k.pt.2
  obtain ⟨a, ha⟩ := step_eventually_top hy
  obtain ⟨b, hb⟩ := finite_range_step_attains_bot hy
  obtain ⟨C, hC⟩ := (hy.image fun S => |v.T.limit_under_at_top_def (v.stab_preserved_under S) k.pt.1|).bddAbove
  have hmeas := measurable_comp_step_finite_range hy fun S => v.T.limit_under_at_top_def (v.stab_preserved_under S) k.pt.1
  refine Integrable.mono' (((continuous_const (y := C)).integrableOn_Icc (a := a) (b := b)).integrable_indicator
    measurableSet_Icc) hmeas.aestronglyMeasurable (Eventually.of_forall fun β => ?_)
  rw [Real.norm_eq_abs]
  by_cases hβ : β ∈ Set.Icc a b
  · rw [Set.indicator_of_mem hβ]
    exact hC ⟨y.step β, ⟨β, rfl⟩, rfl⟩
  · rw [Set.indicator_of_notMem hβ]
    rcases not_and_or.1 hβ with h | h
    · rw [ha β (le_of_lt (not_le.1 h)), adjoin_composition_surjective_valuation_comap_integrality, abs_zero]
    · rw [hb β (le_of_lt (not_le.1 h)), h_limit_zero, abs_zero]

end spectral_character_approximation.matroid_extension.step_function_measurable

