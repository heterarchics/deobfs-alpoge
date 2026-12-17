module

public import Proofs.measure_valuation_moments

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.Flat
open normed_smul_metric_space
variable {L : Type*} [valued_complete_lattice L] {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {Φ : Flat L ν}
  {f g h : Ω → ℝ} {x y z : step_function_structure_entropy_decomposition_determinant L} {A B : Set Ω} {S T : L}

theorem rep_norm_squared (hx : Φ.Rep f x) : poly_resultant x ^ 2 = ∫ ω, f ω ^ 2 ∂ν := by
  rw [← dist_self_eq_norm_sq, Φ.up_n_eq_low_iff hx hx]
  simp only [sq]

theorem rep_distance_squared (hx : Φ.Rep f x) (hy : Φ.Rep g y) : dist x y ^ 2 = ∫ ω, (f ω - g ω) ^ 2 ∂ν := by
  have i₁ := (Φ.memLp hx).integrable_sq
  have i₂ := (Φ.memLp hy).integrable_sq
  have i₃ : Integrable (fun ω => 2 * (f ω * g ω)) ν := ((Φ.memLp hx).integrable_mul (Φ.memLp hy)).const_mul 2
  have i₄ : Integrable (fun ω => f ω ^ 2 + g ω ^ 2) ν := i₁.add i₂
  rw [dist_sq_formula_geodesic_square_embedding, rep_norm_squared hx, rep_norm_squared hy, Φ.up_n_eq_low_iff hx hy, ← integral_add i₁ i₂, ← integral_const_mul,
    ← integral_sub i₄ i₃]
  congr 1
  ext ω
  ring

theorem unique_2 (hx : Φ.Rep f x) (hy : Φ.Rep f y) : x = y := by
  simpa using rep_distance_squared hx hy

theorem zero_2 (Φ : Flat L ν) : Φ.Rep (fun _ => 0) 0 := by
  obtain ⟨x, hx⟩ := Φ.ex (f := fun _ => 0) measurable_const MemLp.zero'
  simpa using Φ.smul 0 hx

theorem measure_univ_equals_volume (Φ : Flat L ν) : ν.real univ = top_val L := by
  rw [← real_univ_eq_total 0, Φ.law Φ.zero_2, map_measureReal_apply measurable_const .univ, preimage_univ]

theorem val_bound_insert_index (hx : Φ.Rep f x) (a : ℝ) : val (x.step a) = ν.real (f ⁻¹' Ici a) := by
  rw [← real_icI_eq_val_step, Φ.law hx, map_measureReal_apply (Φ.lp_element_measurable hx) measurableSet_Ici]

theorem integral_product_formula (hx : Φ.Rep f x) {F : ℝ → ℝ} (hF : Measurable F) : ∫ t, F t ∂x.C_measure_equals = ∫ ω, F (f ω) ∂ν := by
  rw [Φ.law hx, integral_map (Φ.lp_element_measurable hx).aemeasurable hF.aestronglyMeasurable]

theorem rep_integrability_equivalence (hx : Φ.Rep f x) {F : ℝ → ℝ} (hF : Measurable F) :
    Integrable F x.C_measure_equals ↔ Integrable (fun ω => F (f ω)) ν := by
  rw [Φ.law hx, integrable_map_measure hF.aestronglyMeasurable (Φ.lp_element_measurable hx).aemeasurable]
  rfl

structure set_indicator_representation (Φ : Flat L ν) (A : Set Ω) (S : L) : Prop where
  lp_element_measurable : MeasurableSet A
  rep : Φ.Rep (A.indicator 1) (is_unit_of_is_unit_submodule S)

theorem set_indicator_representation.up_n_eq_low_iff (hS : Φ.set_indicator_representation A S) (hx : Φ.Rep f x) : inner_product_form (is_unit_of_is_unit_submodule S) x = ∫ ω in A, f ω ∂ν := by
  rw [Φ.up_n_eq_low_iff hS.rep hx, ← integral_indicator hS.lp_element_measurable]
  simp only [← indicator_mul_left, Pi.one_apply, one_mul]

theorem set_indicator_representation.inf_val_equals_intersection_measure (hS : Φ.set_indicator_representation A S) (hT : Φ.set_indicator_representation B T) : val (S ⊓ T) = ν.real (A ∩ B) := by
  rw [← pairing_of_L_eq_inf_val, hS.up_n_eq_low_iff hT.rep, integral_indicator_one hT.lp_element_measurable, measureReal_restrict_apply hT.lp_element_measurable, inter_comm]

theorem set_indicator_representation.basic_pair_val_eq_real (hS : Φ.set_indicator_representation A S) : val S = ν.real A := by simpa using hS.inf_val_equals_intersection_measure hS

theorem set_indicator_representation.mono (hS : Φ.set_indicator_representation A S) (hT : Φ.set_indicator_representation B T) (h : A ⊆ B) : S ≤ T :=
  inf_eq_left.1 (valued_lattice.val_antisymm inf_le_left (by rw [hS.inf_val_equals_intersection_measure hT, inter_eq_left.2 h, hS.basic_pair_val_eq_real]))

variable [IsFiniteMeasure ν]
theorem flat_step_exists (Φ : Flat L ν) (hA : MeasurableSet A) : ∃ S, Φ.set_indicator_representation A S := by
  obtain ⟨x, hx⟩ := Φ.ex (measurable_one.indicator hA) ((memLp_const (1 : ℝ)).indicator hA)
  refine ⟨x.step 1, hA, ?_⟩
  have one : ∀ {a : ℝ}, 0 < a → a ≤ 1 → A.indicator (1 : Ω → ℝ) ⁻¹' Ici a = A := fun h₀ h₁ => by
    ext ω
    by_cases hω : ω ∈ A <;> simp [hω, h₀, h₁]
  have range : ∀ ω, A.indicator (1 : Ω → ℝ) ω ∈ Icc (0 : ℝ) 1 := fun ω => by by_cases hω : ω ∈ A <;> simp [hω]
  convert hx
  ext1
  funext a
  rcases le_or_gt a 0 with h₀ | h₀
  · rw [scaling_step_eq_top_nonpos _ h₀, eq_comm]
    refine valued_complete_lattice.val_ge_diameter_eq_top ?_
    rw [val_bound_insert_index hx, eq_univ_of_forall (s := _ ⁻¹' Ici a) fun ω => h₀.trans (range ω).1, Φ.measure_univ_equals_volume]
  rcases le_or_gt a 1 with h₁ | h₁
  · rw [scaling_step_eq_self_unit _ h₀ h₁]
    exact valued_lattice.val_antisymm (x.anti h₁) (by rw [val_bound_insert_index hx, val_bound_insert_index hx, one h₀ h₁, one one_pos le_rfl])
  · rw [scaling_step_eq_bot_gt_one _ h₁, eq_comm]
    refine valued_complete_lattice.val_nonpos_eq_bot ?_
    rw [val_bound_insert_index hx, eq_empty_of_forall_notMem (s := _ ⁻¹' Ici a) fun ω hω => ((range ω).2.trans_lt h₁).not_ge hω,
      measureReal_empty]

theorem set_indicator_representation.combine_x (hS : Φ.set_indicator_representation A S) (hT : Φ.set_indicator_representation B T) : Φ.set_indicator_representation (A ∩ B) (S ⊓ T) := by
  obtain ⟨U, hU⟩ := Φ.flat_step_exists (hS.lp_element_measurable.inter hT.lp_element_measurable)
  rwa [← valued_lattice.val_antisymm (le_inf (hU.mono hS inter_subset_left) (hU.mono hT inter_subset_right))
    (by rw [hS.inf_val_equals_intersection_measure hT, hU.basic_pair_val_eq_real])]

theorem set_indicator_representation.sup_2 (hS : Φ.set_indicator_representation A S) (hT : Φ.set_indicator_representation B T) : Φ.set_indicator_representation (A ∪ B) (S ⊔ T) := by
  obtain ⟨U, hU⟩ := Φ.flat_step_exists (hS.lp_element_measurable.union hT.lp_element_measurable)
  have val_add_lattice := valued_lattice.val_add_lattice S T
  rw [hS.inf_val_equals_intersection_measure hT, hS.basic_pair_val_eq_real, hT.basic_pair_val_eq_real, ← measureReal_union_add_inter hT.lp_element_measurable, ← hU.basic_pair_val_eq_real] at val_add_lattice
  rwa [valued_lattice.val_antisymm (sup_le (hS.mono hU subset_union_left) (hT.mono hU subset_union_right))
    (by linarith)]

theorem flat_step_preimage_Ici (hx : Φ.Rep f x) (a : ℝ) : Φ.set_indicator_representation (f ⁻¹' Ici a) (x.step a) := by
  obtain ⟨S, hS⟩ := Φ.flat_step_exists (Φ.lp_element_measurable hx measurableSet_Ici)
  have int : Integrable f ν := (Φ.memLp hx).integrable one_le_two
  have i₁ : Integrable (fun p : ℝ × ℝ => max (p.2 - a) 0) (joint_step_measure (is_unit_of_is_unit_submodule S) x) :=
    ((pair_snd_integrable _ _).sub (integrable_const a)).pos_part
  have i₂ : Integrable (fun p : ℝ × ℝ => a * p.1) (joint_step_measure (is_unit_of_is_unit_submodule S) x) := (pair_fst_integrable _ _).const_mul a
  have i₃ : Integrable (fun p : ℝ × ℝ => p.1 * p.2 - a * p.1) (joint_step_measure (is_unit_of_is_unit_submodule S) x) :=
    (product_coord_integrable _ _).sub i₂
  have e₁ : ∫ p, max (p.2 - a) 0 ∂joint_step_measure (is_unit_of_is_unit_submodule S) x = ∫ ω in f ⁻¹' Ici a, (f ω - a) ∂ν := by
    rw [← integral_map (f := fun t => max (t - a) 0) measurable_snd.aemeasurable (by fun_prop), coupling_snd_map_eq,
      integral_product_formula hx (by fun_prop), ← integral_indicator hS.lp_element_measurable]
    congr 1
    ext ω
    by_cases hω : a ≤ f ω
    · rw [indicator_of_mem (s := f ⁻¹' Ici a) hω, max_eq_left (sub_nonneg.2 hω)]
    · rw [indicator_of_notMem (s := f ⁻¹' Ici a) hω, max_eq_right (sub_nonpos.2 (not_le.1 hω).le)]
  have e₂ : ∫ p, (p.1 * p.2 - a * p.1) ∂joint_step_measure (is_unit_of_is_unit_submodule S) x = ∫ ω in f ⁻¹' Ici a, (f ω - a) ∂ν := by
    rw [integral_sub (product_coord_integrable _ _) i₂, integral_const_mul, ← step_function_structure_entropy_decomposition_determinant.up_n_eq_low_iff, ← x_mean_via_measure, mass_of_L_eq_val,
      hS.up_n_eq_low_iff hx, hS.basic_pair_val_eq_real, integral_sub int.integrableOn (integrable_const a).integrableOn, setIntegral_const,
      smul_eq_mul, mul_comm]
  have range : ∀ᵐ p ∂joint_step_measure (is_unit_of_is_unit_submodule S) x, p.1 ∈ Icc (0 : ℝ) 1 := by
    refine ae_of_ae_map measurable_fst.aemeasurable ?_
    rw [coupling_fst_map_eq, Φ.law hS.rep]
    refine (ae_map_iff (Φ.lp_element_measurable hS.rep).aemeasurable measurableSet_Icc).2 (ae_of_all _ fun ω => ?_)
    by_cases hω : ω ∈ f ⁻¹' Ici a <;> simp only [hω, indicator_of_mem, indicator_of_notMem, not_false_eq_true] <;> simp
  have le : (fun p : ℝ × ℝ => p.1 * p.2 - a * p.1) ≤ᵐ[joint_step_measure (is_unit_of_is_unit_submodule S) x] fun p => max (p.2 - a) 0 :=
    range.mono fun p hp => by
      nlinarith [mul_nonneg hp.1 (sub_nonneg.2 (le_max_left (p.2 - a) 0)),
        mul_nonneg (sub_nonneg.2 hp.2) (le_max_right (p.2 - a) 0)]
  have sub : Ici (1 : ℝ) ×ˢ (univ : Set ℝ) ≤ᵐ[joint_step_measure (is_unit_of_is_unit_submodule S) x] Ici (1 : ℝ) ×ˢ Ici a := by
    filter_upwards [range, (integral_eq_iff_of_ae_le i₃ i₁ le).1 (e₂.trans e₁.symm)] with p hp eq mem
    have one : p.1 = 1 := le_antisymm hp.2 mem.1
    rw [one] at eq
    exact ⟨mem.1, mem_Ici.2 (by linarith [le_max_right (p.2 - a) 0])⟩
  have below : S ≤ x.step a := inf_eq_left.1 (valued_lattice.val_antisymm inf_le_left (by
    have := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae sub)
    rwa [← Measure.real, ← Measure.real, pair_measure_quadrant_formula, pair_measure_half_line, step_one_recovers] at this))
  rwa [← valued_lattice.val_antisymm below (by rw [val_bound_insert_index hx, hS.basic_pair_val_eq_real])]

theorem flat_pair_map_eq (hx : Φ.Rep f x) (hy : Φ.Rep g y) : joint_step_measure x y = ν.map fun ω => (f ω, g ω) :=
  pair_measure_unique _ _ fun a b => by
    rw [map_measureReal_apply ((Φ.lp_element_measurable hx).prodMk (Φ.lp_element_measurable hy)) (measurableSet_Ici.prod measurableSet_Ici),
      (flat_step_preimage_Ici hx a).inf_val_equals_intersection_measure (flat_step_preimage_Ici hy b)]
    rfl

theorem orthogonal_integral_vanishes (hx : Φ.Rep f x) (hy : Φ.Rep g y) (hz : Φ.Rep h z)
    (inf : ∀ a b, 0 ≤ inner_product_form (is_unit_of_is_unit_submodule (y.step a ⊓ z.step b)) x) (sup : ∀ a b, 0 ≤ inner_product_form (is_unit_of_is_unit_submodule (y.step a ⊔ z.step b)) x)
    (hy0 : ∀ a, inner_product_form (is_unit_of_is_unit_submodule (y.step a)) x = 0) (norm_nonneg_z : ∀ b, inner_product_form (is_unit_of_is_unit_submodule (z.step b)) x = 0) {F : ℝ × ℝ → ℝ}
    (hF : Measurable F) (pair_snd_has_int_bound : Integrable (fun ω => f ω * F (g ω, h ω)) ν) : ∫ ω, f ω * F (g ω, h ω) ∂ν = 0 := by
  have int : Integrable f ν := (Φ.memLp hx).integrable one_le_two
  refine integral_product_zero_on_quadrant (Φ.lp_element_measurable hx) int ((Φ.lp_element_measurable hy).prodMk (Φ.lp_element_measurable hz)) (fun a b => ?_) hF pair_snd_has_int_bound
  have property_B_monotone_in_R := flat_step_preimage_Ici hy a
  have eval_sum_poly := flat_step_preimage_Ici hz b
  have h₁ := inf a b
  have h₂ := sup a b
  have h₃ := hy0 a
  have h₄ := norm_nonneg_z b
  rw [(property_B_monotone_in_R.combine_x eval_sum_poly).up_n_eq_low_iff hx] at h₁
  rw [(property_B_monotone_in_R.sup_2 eval_sum_poly).up_n_eq_low_iff hx] at h₂
  rw [property_B_monotone_in_R.up_n_eq_low_iff hx] at h₃
  rw [eval_sum_poly.up_n_eq_low_iff hx] at h₄
  have val_add_lattice := Measure.restrict_union_add_inter (μ := ν) (g ⁻¹' Ici a) eval_sum_poly.lp_element_measurable
  have := congrArg (fun m => ∫ ω, f ω ∂m) val_add_lattice
  simp only [integral_add_measure int.integrableOn int.integrableOn] at this
  change ∫ ω in g ⁻¹' Ici a ∩ h ⁻¹' Ici b, f ω ∂ν = 0
  linarith

theorem flat_energy_eq_integral (hx : Φ.Rep f x) (hy : Φ.Rep g y) (a : ℝ) : second_moment_above_threshold x y a = ∫ ω in g ⁻¹' Ici a, f ω ^ 2 ∂ν := by
  rw [second_moment_above_threshold, flat_pair_map_eq hx hy, setIntegral_map (MeasurableSet.univ.prod measurableSet_Ici) (by fun_prop)
    ((Φ.lp_element_measurable hx).prodMk (Φ.lp_element_measurable hy)).aemeasurable]
  simp [mk_preimage_prod]

theorem flat_energy_smul (hx : Φ.Rep f x) (hy : Φ.Rep g y) (c : ℝ≥0) (a : ℝ) : second_moment_above_threshold (c • x) y a = c ^ 2 * second_moment_above_threshold x y a := by
  simp only [flat_energy_eq_integral (Φ.smul c hx) hy, flat_energy_eq_integral hx hy, mul_pow, integral_const_mul]

theorem flat_energy_additivity (hx : Φ.Rep f x) (hy : Φ.Rep g y) (hz : Φ.Rep h z) (a : ℝ)
    (h0 : ∫ ω in h ⁻¹' Ici a, f ω * g ω ∂ν = 0) : second_moment_above_threshold (x ⊞₂ y) z a = second_moment_above_threshold x z a + second_moment_above_threshold y z a := by
  have i₁ := (Φ.memLp hx).integrable_sq.integrableOn (s := h ⁻¹' Ici a)
  have i₂ := (Φ.memLp hy).integrable_sq.integrableOn (s := h ⁻¹' Ici a)
  have i₃ : Integrable (fun ω => 2 * (f ω * g ω)) ν := ((Φ.memLp hx).integrable_mul (Φ.memLp hy)).const_mul 2
  have i₄ : IntegrableOn (fun ω => f ω ^ 2 + g ω ^ 2) (h ⁻¹' Ici a) ν := i₁.add i₂
  have e : ∀ ω, (f ω + g ω) ^ 2 = f ω ^ 2 + g ω ^ 2 + 2 * (f ω * g ω) := fun ω => by ring
  simp only [flat_energy_eq_integral (Φ.add hx hy) hz, flat_energy_eq_integral hx hz, flat_energy_eq_integral hy hz, e]
  rw [integral_add i₄ i₃.integrableOn, integral_add i₁ i₂, integral_const_mul, h0, mul_zero, add_zero]

theorem flat_energy_sqrt_lipschitz (hx : Φ.Rep f x) (hy : Φ.Rep g y) (hz : Φ.Rep h z) (a : ℝ) :
    |√(second_moment_above_threshold x z a) - √(second_moment_above_threshold y z a)| ≤ dist x y := by
  have hA : MeasurableSet (h ⁻¹' Ici a) := Φ.lp_element_measurable hz measurableSet_Ici
  have cut : ∀ {f x}, Φ.Rep f x → ∃ u, Φ.Rep ((h ⁻¹' Ici a).indicator f) u ∧ √(second_moment_above_threshold x z a) = poly_resultant u := fun hx => by
    obtain ⟨u, hu⟩ := Φ.ex ((Φ.lp_element_measurable hx).indicator hA) ((Φ.memLp hx).indicator hA)
    refine ⟨u, hu, ?_⟩
    rw [← Real.sqrt_sq (norm_nonneg_normed_cone_structure_2 u), rep_norm_squared hu, flat_energy_eq_integral hx hz, ← integral_indicator hA]
    simp only [sq, ← indicator_mul_left, ← indicator_mul_right, indicator_indicator, inter_self]
  obtain ⟨u, hu, exists_derivative_operator⟩ := cut hx
  obtain ⟨v, boolean_component_weight, ev⟩ := cut hy
  rw [exists_derivative_operator, ev]
  refine (abs_dist_sub_le u v 0).trans ((sq_le_sq₀ dist_nonneg dist_nonneg).1 ?_)
  rw [rep_distance_squared hu boolean_component_weight, rep_distance_squared hx hy]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) ((Φ.memLp hx).sub (Φ.memLp hy)).integrable_sq
    (ae_of_all _ fun ω => ?_)
  by_cases hω : ω ∈ h ⁻¹' Ici a
  · simp only [indicator_of_mem hω, le_refl]
  · simpa only [indicator_of_notMem hω, sub_self, zero_pow two_ne_zero] using sq_nonneg _

theorem flat_conditional_factor (hx : Φ.Rep f x) (hy : Φ.Rep g y) {c : ℝ} (hc : ∀ a, second_moment_above_threshold x y a = val (y.step a) * c)
    {F : ℝ → ℝ} (hF : Measurable F) (i₁ : Integrable (fun ω => f ω ^ 2 * F (g ω)) ν)
    (i₂ : Integrable (fun ω => F (g ω)) ν) : ∫ ω, f ω ^ 2 * F (g ω) ∂ν = c * ∫ ω, F (g ω) ∂ν := by
  have int := (Φ.memLp hx).integrable_sq
  have := integral_product_zero_on_quadrant (f := fun ω => f ω ^ 2 - c) (G := fun ω => (g ω, g ω))
    (((Φ.lp_element_measurable hx).pow_const 2).sub_const c) (int.sub (integrable_const c)) ((Φ.lp_element_measurable hy).prodMk (Φ.lp_element_measurable hy))
    (fun a b => ?_) (hF.comp measurable_fst) (by simp only [sub_mul]; exact i₁.sub (i₂.const_mul c))
  · simp only [sub_mul, Function.comp_apply] at this
    rwa [integral_sub i₁ (i₂.const_mul c), integral_const_mul, sub_eq_zero] at this
  · rw [mk_preimage_prod, ← preimage_inter, Ici_inter_Ici,
      integral_sub int.integrableOn (integrable_const c).integrableOn, ← flat_energy_eq_integral hx hy, hc, setIntegral_const,
      val_bound_insert_index hy, smul_eq_mul, sub_self]

end entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.Flat
