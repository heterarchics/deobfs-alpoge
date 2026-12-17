module

public import Proofs.lattice_step_integral_identity

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace step_function_structure_entropy_decomposition_determinant.inner_product_integral_identities
variable {L : Type*} [valued_complete_lattice L]

theorem step_inf_le_step_sum_inner_product_integral_identities (x y : step_function_structure_entropy_decomposition_determinant L) (a b : ℝ) : x.step a ⊓ y.step b ≤ (eval_finset_sum_valuation_height_bounds_5 x y).step (a + b) := by
  rw [sum_decomposition_fintype]
  exact le_iInf₂ fun c hc => le_iSup_of_le a (inf_le_inf_left _ (y.anti (by linarith [mem_Iio.1 hc])))

theorem max_coeff_sum_le {x y z : step_function_structure_entropy_decomposition_determinant L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b)) : eval_finset_sum_valuation_height_bounds_5 x y ≤ z := fun c => by
  rw [sum_decomposition_fintype, z.left c]
  refine iInf₂_mono fun c' _ => iSup_le fun a => ?_
  simpa using h a (c' - a)

theorem convolution_monotone {x x' y y' : step_function_structure_entropy_decomposition_determinant L} (h : x ≤ x') (h' : y ≤ y') : eval_finset_sum_valuation_height_bounds_5 x y ≤ eval_finset_sum_valuation_height_bounds_5 x' y' :=
  max_coeff_sum_le fun a b => (inf_le_inf (h a) (h' b)).trans (step_inf_le_step_sum_inner_product_integral_identities x' y' a b)

theorem const_step_eq_add (x : step_function_structure_entropy_decomposition_determinant L) (c : ℝ) : eval_finset_sum_valuation_height_bounds_5 x (const c) = x.is_unit_translation c := by
  refine le_antisymm (max_coeff_sum_le fun a b => ?_) fun a => ?_
  · rcases le_or_gt b c with h | h
    · exact inf_le_left.trans (x.anti (by linarith))
    · rw [const_step_eq_bot_gt h, inf_bot_eq]; exact bot_le
  · have := step_inf_le_step_sum_inner_product_integral_identities x (const c) (a - c) c
    rwa [const_step_eq_top_le le_rfl, inf_top_eq, sub_add_cancel] at this

theorem step_const_le_shift (x y : step_function_structure_entropy_decomposition_determinant L) (c : ℝ) : eval_finset_sum_valuation_height_bounds_5 (x.is_unit_translation c) y ≤ (eval_finset_sum_valuation_height_bounds_5 x y).is_unit_translation c :=
  max_coeff_sum_le fun a b => by
    rw [shift_step_eq_translate, shift_step_eq_translate, ← sub_add_eq_add_sub]
    exact step_inf_le_step_sum_inner_product_integral_identities x y (a - c) b

theorem step_const_eq_shift (x y : step_function_structure_entropy_decomposition_determinant L) (c : ℝ) : eval_finset_sum_valuation_height_bounds_5 (x.is_unit_translation c) y = (eval_finset_sum_valuation_height_bounds_5 x y).is_unit_translation c := by
  refine le_antisymm (step_const_le_shift x y c) fun a => ?_
  have := step_const_le_shift (x.is_unit_translation c) y (-c) (a - c)
  rwa [shift_add_compose_orthogonal_pair_lattice_steps, add_neg_cancel, shift_zero_eq_id_orthogonal_pair_lattice_steps, shift_step_eq_translate, sub_neg_eq_add, sub_add_cancel] at this

section Comp
variable {φ : ℝ → ℝ} (h : chain_threshold_structure φ) (x : step_function_structure_entropy_decomposition_determinant L) {a : ℝ}

theorem comp_step_bound {b : ℝ} (hb : a ≤ φ b) : x.step b ≤ (comp φ h x).step a :=
  le_iSup₂ (f := fun b (_ : b ∈ {b | a ≤ φ b}) => x.step b) b hb

theorem comp_step_iff_eq {c : ℝ} (hc : ∀ b, a ≤ φ b ↔ c ≤ b) : (comp φ h x).step a = x.step c :=
  le_antisymm (iSup₂_le fun b hb => x.anti ((hc b).1 hb)) (comp_step_bound h x ((hc c).2 le_rfl))

theorem comp_step_top (ha : ∀ b, a ≤ φ b) : (comp φ h x).step a = ⊤ :=
  top_le_iff.1 (x.top ▸ iSup_le fun b => comp_step_bound h x (ha b))

theorem comp_step_bot (ha : ∀ b, φ b < a) : (comp φ h x).step a = ⊥ :=
  le_bot_iff.1 (iSup₂_le fun b hb => absurd hb (ha b).not_ge)

theorem comp_step_inf_le_inner_product_integral_identities_2 {S T : L} (hS : ∀ b, a ≤ φ b → x.step b ⊓ S ≤ T) : (comp φ h x).step a ⊓ S ≤ T := by
  rw [comp_step_formula, iSup_subtype']
  rcases isEmpty_or_nonempty {b // b ∈ {b | a ≤ φ b}} with he | kernel_nonzero
  · simp
  · have dir : Directed (· ≤ ·) fun b : {b // b ∈ {b | a ≤ φ b}} => x.step b :=
      (x.anti.comp_monotone (Subtype.mono_coe _)).directed_le
    rw [inf_comm, valued_complete_lattice.inf_iSup_distrib dir]
    exact iSup_le fun b => (inf_comm S _).trans_le (hS b b.2)

end Comp

theorem comp_id_eq_self_orthogonal_pair_lattice_steps (h : chain_threshold_structure id) (x : step_function_structure_entropy_decomposition_determinant L) : comp id h x = x := by
  ext a; exact comp_step_iff_eq h x fun _ => Iff.rfl

theorem scale_eq_comp (t : ℝ≥0) (h : chain_threshold_structure fun a => t * a) (x : step_function_structure_entropy_decomposition_determinant L) : loc_scale t x = comp _ h x := by
  ext a
  rcases eq_or_ne t 0 with rfl | ht
  · rw [scale_step_eq_div, ite_eq_left rfl]
    rcases le_or_gt a 0 with ha | ha
    · rw [const_step_eq_top_le ha, comp_step_top h x fun b => by simpa using ha]
    · rw [const_step_eq_bot_gt ha, comp_step_bot h x fun b => by simpa using ha]
  · have pos : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
    rw [scale_step_nonzero_eq_div ht, comp_step_iff_eq h x fun b => (div_le_iff₀' pos).symm]

theorem clamp_eq_comp (A : ℝ≥0) (h : chain_threshold_structure fun a => max (-A) (min A a)) (x : step_function_structure_entropy_decomposition_determinant L) : is_unit_dilation A x = comp _ h x := by
  ext a
  rw [restrict_step_eq_ite]
  split_ifs with h₁ h₂
  · rw [comp_step_top h x fun b => h₁.trans (le_max_left _ _)]
  · rw [comp_step_iff_eq h x (c := a) fun b => by simp [h₁, h₂]]
  · rw [comp_step_bot h x fun b =>
      max_lt (not_le.1 h₁) ((min_le_left _ _).trans_lt (not_le.1 h₂))]

theorem quantize_eq_comp {δ θ : ℝ} (hδ : 0 < δ) (h : chain_threshold_structure fun a => θ + δ * ⌊(a - θ) / δ⌋) (x : step_function_structure_entropy_decomposition_determinant L) :
    is_unit_modulation δ θ hδ x = comp _ h x := by
  ext a
  rw [ceil_shift_step_eq, comp_step_iff_eq h x fun b => ?_]
  rw [← sub_le_iff_le_add', ← div_le_iff₀' hδ, ← Int.ceil_le, Int.le_floor, le_div_iff₀' hδ, le_sub_iff_add_le']

theorem pair_ae_le_add_delta {x y : step_function_structure_entropy_decomposition_determinant L} {δ : ℝ} (h : x ≤ y.is_unit_translation δ) : ∀ᵐ p ∂joint_step_measure x y, p.1 ≤ p.2 + δ := by
  have null : ∀ a : ℚ, ∀ᵐ p ∂joint_step_measure x y, p ∉ Ici (a : ℝ) ×ˢ univ \ Ici (a : ℝ) ×ˢ Ici (a - δ) := fun a => by
    refine measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 ?_)
    rw [measureReal_sdiff (prod_mono le_rfl (subset_univ _)) (measurableSet_Ici.prod measurableSet_Ici),
      pair_measure_half_line, pair_measure_quadrant_formula, ← shift_step_eq_translate, inf_eq_left.2 (h a), sub_self]
  filter_upwards [ae_all_iff.2 null] with p hp
  by_contra hlt
  obtain ⟨a, h₂, h₁⟩ := exists_rat_btwn (not_le.1 hlt)
  exact hp a ⟨⟨h₁.le, mem_univ _⟩, fun hmem => h₂.not_ge (sub_le_iff_le_add.1 hmem.2)⟩

theorem pair_fst_integrable (x y : step_function_structure_entropy_decomposition_determinant L) : Integrable (fun p : ℝ × ℝ => p.1) (joint_step_measure x y) :=
  (fst_memLp2_coupling x y).integrable one_le_two

theorem pair_snd_integrable (x y : step_function_structure_entropy_decomposition_determinant L) : Integrable (fun p : ℝ × ℝ => p.2) (joint_step_measure x y) :=
  (snd_memLp2_coupling x y).integrable one_le_two

theorem x_mean_via_measure (x y : step_function_structure_entropy_decomposition_determinant L) : x.step_mean = ∫ p, p.1 ∂joint_step_measure x y := by
  rw [step_mean, ← coupling_fst_map_eq x y, integral_map measurable_fst.aemeasurable (by fun_prop)]

theorem y_mean_via_measure (x y : step_function_structure_entropy_decomposition_determinant L) : y.step_mean = ∫ p, p.2 ∂joint_step_measure x y := by
  rw [step_mean, ← coupling_snd_map_eq x y, integral_map measurable_snd.aemeasurable (by fun_prop)]

theorem le_antisymm_via_norm {x y : step_function_structure_entropy_decomposition_determinant L} (h : x ≤ y) (hm : y.step_mean ≤ x.step_mean) : x = y := by
  have le : ∀ᵐ p ∂joint_step_measure x y, p.1 ≤ p.2 := by
    simpa using pair_ae_le_add_delta (δ := 0) (by rwa [shift_zero_eq_id_orthogonal_pair_lattice_steps])
  have eq : (fun p : ℝ × ℝ => p.1) =ᵐ[joint_step_measure x y] fun p => p.2 := by
    rw [← integral_eq_iff_of_ae_le (pair_fst_integrable x y) (pair_snd_integrable x y) le]
    refine le_antisymm (integral_mono_ae (pair_fst_integrable x y) (pair_snd_integrable x y) le) ?_
    rwa [← x_mean_via_measure, ← y_mean_via_measure]
  have f_is_additive : x.C_measure_equals = y.C_measure_equals := by
    rw [← coupling_fst_map_eq x y, ← coupling_snd_map_eq x y]
    exact Measure.map_congr eq
  ext a
  exact valued_lattice.val_antisymm (h a) (by rw [← real_icI_eq_val_step, ← real_icI_eq_val_step, f_is_additive])

theorem add_hom_first_component (x y : step_function_structure_entropy_decomposition_determinant L) : (eval_finset_sum_valuation_height_bounds_5 x y).step_mean = x.step_mean + y.step_mean := by
  rw [step_mean, eq_map_sum, integral_map (by fun_prop) (by fun_prop),
    integral_add (pair_fst_integrable x y) (pair_snd_integrable x y), ← x_mean_via_measure, ← y_mean_via_measure]

theorem comp_measure_map_ultrafilter_limit_structure_3 {φ : ℝ → ℝ} (h : chain_threshold_structure φ) (x : step_function_structure_entropy_decomposition_determinant L) : (comp φ h x).C_measure_equals = x.C_measure_equals.map φ := by
  have m := h.mono.measurable
  rw [C_measure_equals, pair_map_composition, C_measure_equals, Measure.map_map measurable_fst (by fun_prop), Measure.map_map m measurable_fst]
  rfl

theorem step_function_kernel_integrable {φ : ℝ → ℝ} (h : chain_threshold_structure φ) (x : step_function_structure_entropy_decomposition_determinant L) : Integrable φ x.C_measure_equals := by
  have := (identity_memLp2 (comp φ h x)).integrable one_le_two
  rw [comp_measure_map_ultrafilter_limit_structure_3] at this
  exact this.comp_measurable h.mono.measurable

theorem expectation_via_fibers {φ : ℝ → ℝ} (h : chain_threshold_structure φ) (x : step_function_structure_entropy_decomposition_determinant L) : (comp φ h x).step_mean = ∫ a, φ a ∂x.C_measure_equals := by
  rw [step_mean, comp_measure_map_ultrafilter_limit_structure_3, integral_map h.mono.measurable.aemeasurable (by fun_prop)]

theorem comp_add_shifted (φ ψ : ℝ → ℝ) (hφ : chain_threshold_structure φ) (hψ : chain_threshold_structure ψ) (h : chain_threshold_structure (φ + ψ)) (V x : step_function_structure_entropy_decomposition_determinant L) :
    eval_finset_sum_valuation_height_bounds_5 (comp φ hφ V) (eval_finset_sum_valuation_height_bounds_5 (comp ψ hψ V) x) = eval_finset_sum_valuation_height_bounds_5 (comp (φ + ψ) h V) x := by
  refine (le_antisymm_via_norm (max_coeff_sum_le fun u v => comp_step_inf_le_inner_product_integral_identities_2 h V fun b hb => ?_) (le_of_eq ?_)).symm
  · calc V.step b ⊓ x.step v = V.step b ⊓ (V.step b ⊓ x.step v) := by rw [← inf_assoc, inf_idem]
      _ ≤ (comp φ hφ V).step (φ b) ⊓ ((comp ψ hψ V).step (ψ b) ⊓ x.step v) :=
        inf_le_inf (comp_step_bound hφ V le_rfl) (inf_le_inf_right _ (comp_step_bound  hψ V le_rfl))
      _ ≤ (comp φ hφ V).step (φ b) ⊓ (eval_finset_sum_valuation_height_bounds_5 (comp ψ hψ V) x).step (ψ b + v) := inf_le_inf_left _ (step_inf_le_step_sum_inner_product_integral_identities ..)
      _ ≤ (eval_finset_sum_valuation_height_bounds_5 (comp φ hφ V) (eval_finset_sum_valuation_height_bounds_5 (comp ψ hψ V) x)).step (φ b + (ψ b + v)) := step_inf_le_step_sum_inner_product_integral_identities ..
      _ ≤ (eval_finset_sum_valuation_height_bounds_5 (comp φ hφ V) (eval_finset_sum_valuation_height_bounds_5 (comp ψ hψ V) x)).step (u + v) :=
        step_function_structure_entropy_decomposition_determinant.anti _ (by rw [Pi.add_apply] at hb; linarith)
  · simp only [add_hom_first_component, expectation_via_fibers, Pi.add_apply]
    rw [integral_add (step_function_kernel_integrable hφ V) (step_function_kernel_integrable hψ V), add_assoc]

theorem comp_add_distributive_inner_product_integral_identities (φ ψ : ℝ → ℝ) (hφ : chain_threshold_structure φ) (hψ : chain_threshold_structure ψ) (h : chain_threshold_structure (φ + ψ)) (x : step_function_structure_entropy_decomposition_determinant L) :
    eval_finset_sum_valuation_height_bounds_5 (comp φ hφ x) (comp ψ hψ x) = comp (φ + ψ) h x := by
  simpa only [const_step_eq_add, shift_zero_eq_id_orthogonal_pair_lattice_steps] using comp_add_shifted φ ψ hφ hψ h x (const 0)

end step_function_structure_entropy_decomposition_determinant.inner_product_integral_identities
end entropy_decomposition_determinant
