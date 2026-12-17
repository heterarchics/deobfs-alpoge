module

public import Proofs.measure_coupling_quadrants

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.step_convolution_cross_integrals
variable {L : Type*} [valued_complete_lattice L]

private theorem exists_antitone_sequence_cofinal_in_set {U : Set ℝ} (kernel_nonzero : U.Nonempty) :
    ∃ a : ℕ → ℝ, Antitone a ∧ (∀ n, a n ∈ U) ∧ ∀ b ∈ U, ∃ n, a n ≤ b := by
  by_cases exists_orthogonal_nilpotent_element : ∃ m ∈ U, ∀ b ∈ U, m ≤ b
  · obtain ⟨m, hm, hle⟩ := exists_orthogonal_nilpotent_element
    exact ⟨fun _ => m, antitone_const, fun _ => hm, fun b hb => ⟨0, hle b hb⟩⟩
  push Not at exists_orthogonal_nilpotent_element
  obtain ⟨u, hu, -, hlim, hmem⟩ :=
    (isGLB_sInf (((↑) : ℝ → EReal) '' U)).exists_seq_antitone_tendsto (kernel_nonzero.image _)
  choose a haU hau using hmem
  refine ⟨a, fun m n h => by simpa [← hau] using hu h, haU, fun b hb => ?_⟩
  obtain ⟨c, hc, hcb⟩ := exists_orthogonal_nilpotent_element b hb
  have hlt := (sInf_le (mem_image_of_mem _ hc)).trans_lt (EReal.coe_lt_coe_iff.2 hcb)
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hlt)).exists
  exact ⟨n, by simpa [← hau] using hn.le⟩

private theorem sup_of_antitone_function_over_cofinal_sequence {α : Type*} [CompleteLattice α] {f : ℝ → α} (hf : Antitone f)
    {U : Set ℝ} {a : ℕ → ℝ} (haU : ∀ n, a n ∈ U) (h_product_bound_2 : ∀ b ∈ U, ∃ n, a n ≤ b) :
    ⨆ b ∈ U, f b = ⨆ n, f (a n) :=
  le_antisymm (iSup₂_le fun b hb => (h_product_bound_2 b hb).elim fun n hn => (hf hn).trans (le_iSup (f ∘ a) n))
    (iSup_le fun n => le_iSup₂_of_le (a n) (haU n) le_rfl)

theorem measure_of_union_from_step_function {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (z : step_function_structure_entropy_decomposition_determinant L) (w : L)
    {s : ℝ → Set Ω} (hs : Antitone s) (h : ∀ a, μ.real (s a) = val (w ⊓ z.step a)) {U : Set ℝ}
    (hU : U.OrdConnected) : μ.real (⋃ a ∈ U, s a) = val (w ⊓ ⨆ a ∈ U, z.step a) := by
  rcases U.eq_empty_or_nonempty with rfl | kernel_nonzero
  · simp [valued_complete_lattice.val_bot]
  obtain ⟨a, ha, haU, h_product_bound_2⟩ := exists_antitone_sequence_cofinal_in_set kernel_nonzero
  have hmono : Monotone fun n => z.step (a n) := Antitone.comp z.anti ha
  rw [show ⋃ b ∈ U, s b = _ from sup_of_antitone_function_over_cofinal_sequence hs haU h_product_bound_2,
    sup_of_antitone_function_over_cofinal_sequence z.anti haU h_product_bound_2, valued_complete_lattice.inf_distrib_iSup_directed hmono.directed_le]
  exact measure_of_monotone_union (Antitone.comp hs ha) (monotone_const.inf hmono) fun n => h (a n)

theorem union_of_upper_intervals_equals_upper_set {U : Set ℝ} (hU : IsUpperSet U) : ⋃ a ∈ U, Ici a = U :=
  Subset.antisymm (iUnion₂_subset fun _ ha _ hat => hU hat ha) fun _ ht => mem_biUnion ht le_rfl

theorem product_measure_via_sup_inf (x y : step_function_structure_entropy_decomposition_determinant L) {U V : Set ℝ} (hU : IsUpperSet U) (hV : IsUpperSet V) :
    (joint_step_measure x y).real (U ×ˢ V) = val ((⨆ a ∈ U, x.step a) ⊓ ⨆ b ∈ V, y.step b) := by
  have height_bound_bilinear : ∀ a, (joint_step_measure x y).real (Ici a ×ˢ V) = val (x.step a ⊓ ⨆ b ∈ V, y.step b) := fun a => by
    rw [← measure_of_union_from_step_function (s := fun b => Ici a ×ˢ Ici b) y (x.step a)
      (fun b c h => prod_mono subset_rfl (Ici_subset_Ici.2 h)) (joint_cdf_quadrant_formula x y a) hV.ordConnected,
      ← prod_iUnion₂, union_of_upper_intervals_equals_upper_set hV]
  rw [inf_comm, ← measure_of_union_from_step_function (s := fun a => Ici a ×ˢ V) x _
    (fun a c h => prod_mono (Ici_subset_Ici.2 h) subset_rfl) (fun a => by rw [height_bound_bilinear, inf_comm])
    hU.ordConnected, ← iUnion₂_prod_const, union_of_upper_intervals_equals_upper_set hU]

theorem joint_measure_map_under_composition (φ ψ : ℝ → ℝ) (hφ : chain_threshold_structure φ) (hψ : chain_threshold_structure ψ) (x y : step_function_structure_entropy_decomposition_determinant L) :
    joint_step_measure (comp φ hφ x) (comp ψ hψ y) = (joint_step_measure x y).map fun p => (φ p.1, ψ p.2) := by
  have := hφ.mono.measurable
  have := hψ.mono.measurable
  refine joint_measure_uniqueness _ _ fun a b => ?_
  rw [measureReal_def, Measure.map_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici),
    ← measureReal_def, comp_step_formula, comp_step_formula]
  exact product_measure_via_sup_inf x y (U := {t | a ≤ φ t}) (V := {t | b ≤ ψ t})
    (fun _ _ h h' => h'.trans (hφ.mono h)) fun _ _ h h' => h'.trans (hψ.mono h)

theorem joint_measure_diagonal (x : step_function_structure_entropy_decomposition_determinant L) : joint_step_measure x x = x.measure_m_equals_opaque_constant.map fun a => (a, a) := by
  refine joint_measure_uniqueness _ _ fun a b => ?_
  have hpre : (fun t : ℝ => (t, t)) ⁻¹' (Ici a ×ˢ Ici b) = Ici (max a b) := by ext; simp
  rw [measureReal_def, Measure.map_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici),
    ← measureReal_def, hpre, real_icI_eq_val_step]
  rcases le_total a b with h | h <;> simp [h, x.anti h]

theorem step_sup_eq_at_lower_bound (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) : ⨆ b ∈ Ici a, x.step b = x.step a :=
  le_antisymm (iSup₂_le fun _ hb => x.anti hb) (le_iSup₂_of_le a le_rfl le_rfl)

theorem tail_sum_scalar_mul (t : ℝ≥0) : chain_threshold_structure fun a => (t : ℝ) * a :=
  ⟨fun a b hab => by gcongr, t, fun a => by rw [abs_mul, NNReal.abs_eq]; gcongr; linarith⟩

theorem comp_scalar_mul_eq (t : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L) : scaling t x = comp _ (tail_sum_scalar_mul t) x := by
  refine step_function_structure_entropy_decomposition_determinant.ext (funext fun a => ?_)
  rw [comp_step_formula]
  rcases eq_or_ne t 0 with rfl | ht
  · by_cases ha : a ≤ 0 <;> simp [scale_step_eq_div, const_step_eq_ite, ha, x.top]
  · have h_set_eq_singleton : {b : ℝ | a ≤ (t : ℝ) * b} = Ici (a / t) := by
      ext b
      simp [div_le_iff₀' (NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht))]
    rw [h_set_eq_singleton, step_sup_eq_at_lower_bound, scaling_step_value ht]

theorem scaled_product_measure (s t : ℝ≥0) (x y : step_function_structure_entropy_decomposition_determinant L) :
    joint_step_measure (scaling s x) (scaling t y) = (joint_step_measure x y).map fun p => ((s : ℝ) * p.1, (t : ℝ) * p.2) := by
  rw [comp_scalar_mul_eq, comp_scalar_mul_eq, joint_measure_map_under_composition]

theorem identity_satisfies_ultrafilter_limit_structure_3 : chain_threshold_structure id :=
  ⟨monotone_id, ⟨1, fun a => by simp only [id, one_mul]; linarith [abs_nonneg a]⟩⟩

theorem comp_identity (x : step_function_structure_entropy_decomposition_determinant L) : comp id identity_satisfies_ultrafilter_limit_structure_3 x = x :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun a => by rw [comp_step_formula]; exact step_sup_eq_at_lower_bound x a)

theorem upper_set_indicator_is_monotone_map {U : Set ℝ} (hU : IsUpperSet U) : chain_threshold_structure (U.indicator 1) :=
  ⟨fun a b hab => by by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;> simp_all [hU hab],
    1, fun a => by by_cases ha : a ∈ U <;> simp [ha]; positivity⟩

theorem sup_over_upper_set_eq_comp_indicator (x : step_function_structure_entropy_decomposition_determinant L) {U : Set ℝ} (hU : IsUpperSet U) :
    lift_equiv (⨆ b ∈ U, x.step b) = comp _ (upper_set_indicator_is_monotone_map hU) x := by
  refine step_function_structure_entropy_decomposition_determinant.ext (funext fun a => ?_)
  rw [indicator_step_value, comp_step_formula]
  have h_set_eq_singleton : {b | a ≤ U.indicator 1 b} = if a ≤ 0 then univ else if a ≤ 1 then U else ∅ := by
    ext b
    by_cases b ∈ U <;> split_ifs <;> simp [*]
    linarith
  split_ifs at h_set_eq_singleton ⊢ <;> simp [h_set_eq_singleton, x.top]

end entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.step_convolution_cross_integrals
