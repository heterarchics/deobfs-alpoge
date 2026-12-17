module

public import Proofs.coupling_measure_bounds

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.step_convolution_cross_integrals
variable {L : Type*} [valued_complete_lattice L]

theorem measure_union_antitone_step {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (z : step_function_structure_entropy_decomposition_determinant L) (w : L)
    {s : ℝ → Set Ω} (hs : Antitone s) (h : ∀ a, μ.real (s a) = val (w ⊓ z.step a)) {U : Set ℝ}
    (hU : U.OrdConnected) : μ.real (⋃ a ∈ U, s a) = val (w ⊓ ⨆ a ∈ U, z.step a) := by
  rcases U.eq_empty_or_nonempty with rfl | ne
  · simp [valued_complete_lattice.val_bot]
  have : Nonempty U := ne.to_subtype
  have anti : Antitone fun a : U => z.step a := fun a b l => z.anti l
  rw [biUnion_eq_iUnion, iSup_subtype', valued_complete_lattice.inf_iSup_distrib anti.directed_le]
  exact measure_of_union_of_monotone_sequences (ι := Uᵒᵈ) (fun a b l => hs l) (fun a b l => inf_le_inf_left w (anti l)) fun a => h _

theorem union_icI_upper_set {U : Set ℝ} (hU : IsUpperSet U) : ⋃ a ∈ U, Ici a = U :=
  Subset.antisymm (iUnion₂_subset fun _ ha => hU.Ici_subset ha) fun _ ha => mem_biUnion ha self_mem_Ici

theorem product_measure_step_formula (x y : step_function_structure_entropy_decomposition_determinant L) {U V : Set ℝ} (hU : IsUpperSet U) (hV : IsUpperSet V) :
    (joint_step_measure x y).real (U ×ˢ V) = val ((⨆ a ∈ U, x.step a) ⊓ ⨆ b ∈ V, y.step b) := by
  have first : ∀ b, (joint_step_measure x y).real (U ×ˢ Ici b) = val ((⨆ a ∈ U, x.step a) ⊓ y.step b) := fun b => by
    rw [inf_comm, ← measure_union_antitone_step (μ := joint_step_measure x y) x (y.step b) (s := fun a => Ici a ×ˢ Ici b)
      (fun _ _ l => prod_mono (Ici_subset_Ici.2 l) le_rfl) (fun a => by rw [pair_measure_quadrant_formula, inf_comm]) hU.ordConnected,
      ← iUnion₂_prod_const, union_icI_upper_set hU]
  rw [← measure_union_antitone_step y _ (fun _ _ l => prod_mono le_rfl (Ici_subset_Ici.2 l)) first hV.ordConnected,
    ← prod_iUnion₂, union_icI_upper_set hV]

theorem pair_map_composition (φ ψ : ℝ → ℝ) (hφ : chain_threshold_structure φ) (hψ : chain_threshold_structure ψ) (x y : step_function_structure_entropy_decomposition_determinant L) :
    joint_step_measure (comp φ hφ x) (comp ψ hψ y) = (joint_step_measure x y).map fun p => (φ p.1, ψ p.2) :=
  pair_measure_unique _ _ fun a b => by
    have image_measurable_set : Measurable fun p : ℝ × ℝ => (φ p.1, ψ p.2) :=
      (hφ.mono.measurable.comp measurable_fst).prodMk (hψ.mono.measurable.comp measurable_snd)
    rw [map_measureReal_apply image_measurable_set (measurableSet_Ici.prod measurableSet_Ici), comp_step_formula, comp_step_formula,
      ← product_measure_step_formula x y (fun _ _ l h => h.trans (hφ.mono l)) fun _ _ l h => h.trans (hψ.mono l)]
    rfl

theorem pair_diagonal (x : step_function_structure_entropy_decomposition_determinant L) : joint_step_measure x x = x.ad_equiv_t_scalar_action.map fun a => (a, a) :=
  pair_measure_unique _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), ← x.anti.map_sup, ← real_icI_eq_val_step,
      ← Ici_inter_Ici]
    rfl

theorem step_sup_from_icI (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) : ⨆ b ∈ Ici a, x.step b = x.step a :=
  le_antisymm (iSup₂_le fun _ h => x.anti h) (le_iSup₂_of_le a self_mem_Ici le_rfl)

theorem prefix_sum_scalar_mul (t : ℝ≥0) : chain_threshold_structure fun a => (t : ℝ) * a where
  mono _ _ h := mul_le_mul_of_nonneg_left h t.coe_nonneg
  function_growth_bounds := ⟨t, fun a => by
    rw [abs_mul, abs_of_nonneg t.coe_nonneg]
    exact mul_le_mul_of_nonneg_left (by linarith) t.coe_nonneg⟩

theorem scale_eq_comp (t : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L) : loc_scale t x = comp _ (prefix_sum_scalar_mul t) x := by
  ext a
  rw [comp_step_formula]
  rcases eq_or_ne t 0 with rfl | ht
  · rw [scale_step_eq_div, ite_eq_left rfl, const_step_eq_ite]
    split_ifs with h <;> simp [h, x.top]
  · have pos : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
    rw [scale_step_nonzero_eq_div ht, ← step_sup_from_icI]
    simp only [mem_Ici, div_le_iff₀' pos, mem_ofPred_eq]

theorem scaled_product_measure (s t : ℝ≥0) (x y : step_function_structure_entropy_decomposition_determinant L) :
    joint_step_measure (loc_scale s x) (loc_scale t y) = (joint_step_measure x y).map fun p => ((s : ℝ) * p.1, (t : ℝ) * p.2) := by
  rw [scale_eq_comp, scale_eq_comp, pair_map_composition]

theorem identity_satisfies_property_ultrafilter_limit_structure_3 : chain_threshold_structure id := ⟨monotone_id, 1, fun a => by simp⟩

theorem comp_id_eq_self_orthogonal_pair_lattice_steps (x : step_function_structure_entropy_decomposition_determinant L) : comp id identity_satisfies_property_ultrafilter_limit_structure_3 x = x := step_function_structure_entropy_decomposition_determinant.ext (funext fun a => step_sup_from_icI x a)

theorem upper_set_indicator_monotone {U : Set ℝ} (hU : IsUpperSet U) : chain_threshold_structure (U.indicator 1) where
  mono a b h := by
    by_cases ha : a ∈ U
    · simp [ha, hU h ha]
    · rw [indicator_of_notMem ha]
      exact indicator_nonneg (by simp) b
  function_growth_bounds := ⟨1, fun a => by
    by_cases h : a ∈ U <;> simp [h, add_nonneg]⟩

theorem sup_step_eq_comp_upper_set (x : step_function_structure_entropy_decomposition_determinant L) {U : Set ℝ} (hU : IsUpperSet U) :
    is_unit_of_is_unit_submodule (⨆ b ∈ U, x.step b) = comp _ (upper_set_indicator_monotone hU) x := by
  ext a
  rw [comp_step_formula]
  rcases le_or_gt a 0 with h₀ | h₀
  · have all : ∀ b, a ≤ U.indicator (1 : ℝ → ℝ) b := fun b => h₀.trans (indicator_nonneg (by simp) b)
    simp [scaling_step_eq_top_nonpos _ h₀, all, x.top]
  rcases le_or_gt a 1 with h₁ | h₁
  · have some : ∀ b, a ≤ U.indicator (1 : ℝ → ℝ) b ↔ b ∈ U := fun b => by
      by_cases h : b ∈ U <;> simp [h, h₁, h₀]
    simp only [scaling_step_eq_self_unit _ h₀ h₁, mem_ofPred_eq, some]
  · have none : ∀ b, ¬ a ≤ U.indicator (1 : ℝ → ℝ) b := fun b => by
      by_cases h : b ∈ U <;> simp [h, h₁, h₀]
    simp [scaling_step_eq_bot_gt_one _ h₁, none]

end entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.step_convolution_cross_integrals
