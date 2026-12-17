module

public import Proofs.orthogonal_pair_moments

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.Flat
open normed_smul_metric_space
open valued_lattice (antisymmetry_of_val)
variable {L : Type*} [valued_complete_lattice L] {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {Φ : Flat L ν}
  {f g h : Ω → ℝ} {x y z : step_function_structure_entropy_decomposition_determinant L} {A B : Set Ω} {S T : L}

private theorem rep_sq_integrable (hx : Φ.Rep f x) : Integrable (fun ω => f ω ^ 2) ν :=
  (Φ.memLp hx).integrable_sq

private theorem rep_mul_integrable (hx : Φ.Rep f x) (hy : Φ.Rep g y) :
    Integrable (fun ω => f ω * g ω) ν :=
  (Φ.memLp hx).integrable_mul (Φ.memLp hy)

theorem sq_norm_eq_integral_sq (hx : Φ.Rep f x) : norm_from_origin x ^ 2 = ∫ ω, f ω ^ 2 ∂ν := by
  rw [← norm_sq_eq_sq_norm, Φ.invariant_x hx hx]; simp only [sq]

theorem dist_squared_integral (hx : Φ.Rep f x) (hy : Φ.Rep g y) : dist x y ^ 2 = ∫ ω, (f ω - g ω) ^ 2 ∂ν := by
  rw [dist_sq_expansion_normed_cone_structure, sq_norm_eq_integral_sq hx, sq_norm_eq_integral_sq hy, Φ.invariant_x hx hy, ← integral_add (rep_sq_integrable hx) (rep_sq_integrable hy),
    ← integral_const_mul, ← integral_sub (f := fun ω => f ω ^ 2 + g ω ^ 2)
    ((rep_sq_integrable hx).add (rep_sq_integrable hy)) ((rep_mul_integrable hx hy).const_mul 2)]
  congr 1; funext ω; ring

theorem unique_2 (hx : Φ.Rep f x) (hy : Φ.Rep f y) : x = y := by
  simpa using dist_squared_integral hx hy

theorem zero_2 (Φ : Flat L ν) : Φ.Rep (fun _ => 0) 0 := by
  obtain ⟨x, hx⟩ := Φ.ex (f := fun _ => (0 : ℝ)) measurable_const MemLp.zero'
  have : norm_from_origin x ^ 2 = 0 := by simpa using sq_norm_eq_integral_sq hx
  rwa [norm_eq_zero_iff_normed_cone_structure.1 (pow_eq_zero_iff two_ne_zero |>.1 this)] at hx

theorem total_measure_eq (Φ : Flat L ν) : ν.real univ = top_val L := by
  have h := marginal_total_mass (0 : step_function_structure_entropy_decomposition_determinant L)
  rw [Φ.law (zero_2 Φ), measureReal_def, Measure.map_apply measurable_const MeasurableSet.univ,
    preimage_univ] at h
  rw [measureReal_def, h]

theorem log_bound_extended_sum (hx : Φ.Rep f x) (a : ℝ) : val (x.step a) = ν.real (f ⁻¹' Ici a) := by
  rw [← real_icI_eq_val_step, Φ.law hx, measureReal_def, measureReal_def,
    Measure.map_apply (Φ.measurable_coe_x hx) measurableSet_Ici]

theorem integral_mul_equals_interval_integral_product (hx : Φ.Rep f x) {F : ℝ → ℝ} (hF : Measurable F) :
    ∫ t, F t ∂x.pushforward_measure = ∫ ω, F (f ω) ∂ν := by
  rw [Φ.law hx, integral_map (Φ.measurable_coe_x hx).aemeasurable hF.aestronglyMeasurable]

theorem integrable_iff_comp_integrable (hx : Φ.Rep f x) {F : ℝ → ℝ} (hF : Measurable F) :
    Integrable F x.pushforward_measure ↔ Integrable (fun ω => F (f ω)) ν := by
  rw [Φ.law hx]
  exact integrable_map_measure hF.aestronglyMeasurable (Φ.measurable_coe_x hx).aemeasurable

structure set_indicator_representation (Φ : Flat L ν) (A : Set Ω) (S : L) : Prop where
  measurable_coe_x : MeasurableSet A
  rep : Φ.Rep (A.indicator 1) (of_submodule S)

theorem set_indicator_representation.invariant_x (hS : Φ.set_indicator_representation A S) (hx : Φ.Rep f x) : inner_product_form (of_submodule S) x = ∫ ω in A, f ω ∂ν := by
  rw [Φ.invariant_x hS.rep hx, ← integral_indicator hS.measurable_coe_x]
  congr 1; funext ω
  by_cases hω : ω ∈ A <;> simp [hω]

theorem set_indicator_representation.inf_val_eq_measure_inter (hS : Φ.set_indicator_representation A S) (hT : Φ.set_indicator_representation B T) : val (S ⊓ T) = ν.real (A ∩ B) := by
  rw [← pairing_of_L_eq_inf_val, Φ.invariant_x hS.rep hT.rep, ← integral_indicator_one (hS.measurable_coe_x.inter hT.measurable_coe_x)]
  rw [inter_indicator_one]; rfl

theorem set_indicator_representation.val_eq_real (hS : Φ.set_indicator_representation A S) : val S = ν.real A := by
  simpa using hS.inf_val_eq_measure_inter hS

theorem set_indicator_representation.mono (hS : Φ.set_indicator_representation A S) (hT : Φ.set_indicator_representation B T) (h : A ⊆ B) : S ≤ T :=
  inf_eq_left.1 <| antisymmetry_of_val inf_le_left <| le_of_eq <| by
    rw [hS.inf_val_eq_measure_inter hT, inter_eq_left.2 h, hS.val_eq_real]

variable [IsFiniteMeasure ν]
theorem flat_relation_exists (Φ : Flat L ν) (hA : MeasurableSet A) : ∃ S, Φ.set_indicator_representation A S := by
  obtain ⟨x, hx⟩ := Φ.ex (measurable_one.indicator hA) ((memLp_const (1 : ℝ)).indicator hA)
  refine ⟨x.step 1, hA, ?_⟩
  have pre : ∀ a, A.indicator (1 : Ω → ℝ) ⁻¹' Ici a =
      if a ≤ 0 then univ else if a ≤ 1 then A else ∅ := fun a => by
    ext ω; by_cases hω : ω ∈ A <;> split_ifs <;> simp [hω] <;> linarith
  have hx' : x = of_submodule (x.step 1) := by
    ext a
    have boolean_component_weight := log_bound_extended_sum hx a
    rw [pre] at boolean_component_weight
    rw [indicator_step_value]
    split_ifs at boolean_component_weight ⊢ with h0 h1
    · exact antisymmetry_of_val le_top (by rw [boolean_component_weight, total_measure_eq Φ]; rfl)
    · refine (antisymmetry_of_val (x.anti h1) ?_).symm
      rw [boolean_component_weight, log_bound_extended_sum hx 1, pre]; norm_num
    · exact (antisymmetry_of_val bot_le (by simp [boolean_component_weight, valued_complete_lattice.val_bot (L := L)])).symm
  exact hx' ▸ hx

theorem set_indicator_representation.inf_2 (hS : Φ.set_indicator_representation A S) (hT : Φ.set_indicator_representation B T) : Φ.set_indicator_representation (A ∩ B) (S ⊓ T) := by
  obtain ⟨U, hU⟩ := flat_relation_exists Φ (hS.measurable_coe_x.inter hT.measurable_coe_x)
  have hle : U ≤ S ⊓ T := le_inf (hU.mono hS inter_subset_left) (hU.mono hT inter_subset_right)
  exact antisymmetry_of_val hle (le_of_eq (by rw [hS.inf_val_eq_measure_inter hT, hU.val_eq_real])) ▸ hU

theorem set_indicator_representation.sup_2 (hS : Φ.set_indicator_representation A S) (hT : Φ.set_indicator_representation B T) : Φ.set_indicator_representation (A ∪ B) (S ⊔ T) := by
  obtain ⟨U, hU⟩ := flat_relation_exists Φ (hS.measurable_coe_x.union hT.measurable_coe_x)
  have hle : S ⊔ T ≤ U := sup_le (hS.mono hU subset_union_left) (hT.mono hU subset_union_right)
  have boolean_component_weight : val U ≤ val (S ⊔ T) := by
    linarith [valued_lattice.val_add_modular S T, measureReal_union_add_inter (μ := ν) (s := A) hT.measurable_coe_x,
      hS.inf_val_eq_measure_inter hT, hS.val_eq_real, hT.val_eq_real, hU.val_eq_real]
  exact (antisymmetry_of_val hle boolean_component_weight).symm ▸ hU

private theorem flat_diag_self (x : step_function_structure_entropy_decomposition_determinant L) : joint_step_measure x x = x.pushforward_measure.map fun t => (t, t) := by
  refine (joint_measure_uniqueness (μ := x.pushforward_measure.map fun t => (t, t)) x x fun a b => ?_)
  rw [measureReal_def, Measure.map_apply (measurable_id'.prodMk measurable_id')
    (measurableSet_Ici.prod measurableSet_Ici), ← measureReal_def]
  have e : (fun t : ℝ => (t, t)) ⁻¹' (Ici a ×ˢ Ici b) = Ici (max a b) := by ext t; simp
  rw [e, real_icI_eq_val_step]
  rcases le_total a b with hab | hab <;> simp [hab, x.anti hab]

private theorem flat_step_integral (hx : Φ.Rep f x) (a : ℝ) :
    inner_product_form (of_submodule (x.step a)) x = ∫ ω in f ⁻¹' Ici a, f ω ∂ν := by
  have hm : Measurable fun t : ℝ => if a ≤ t then t else 0 :=
    Measurable.ite measurableSet_Ici measurable_id measurable_const
  have exponential_inverse_for_level_two : Measurable fun p : ℝ × ℝ => if a ≤ p.1 then p.2 else 0 :=
    Measurable.ite (measurableSet_Ici.preimage measurable_fst) measurable_snd measurable_const
  rw [pairing_step_integral_formula, flat_diag_self, integral_map (measurable_id'.prodMk measurable_id').aemeasurable
    exponential_inverse_for_level_two.aestronglyMeasurable]
  dsimp only
  rw [integral_mul_equals_interval_integral_product hx hm, ← integral_indicator (measurableSet_Ici.preimage (Φ.measurable_coe_x hx))]
  congr 1

theorem flat_step_relation (hx : Φ.Rep f x) (a : ℝ) : Φ.set_indicator_representation (f ⁻¹' Ici a) (x.step a) := by
  obtain ⟨U, hU⟩ := flat_relation_exists Φ (measurableSet_Ici.preimage (Φ.measurable_coe_x hx))
  have hvU : val U = val (x.step a) := by rw [hU.val_eq_real, log_bound_extended_sum hx]
  have hip := sub_eq_zero.2 ((flat_step_integral hx a).trans (hU.invariant_x hx).symm)
  rw [inner_product_step_of_set, inner_product_step_of_set,
    ← integral_sub (lattice_meet_integrable _ x) (lattice_meet_integrable _ x)] at hip
  have hnn : ∀ b, 0 ≤ (val (x.step a ⊓ x.step b) - if b ≤ 0 then val (x.step a) else 0) -
      (val (U ⊓ x.step b) - if b ≤ 0 then val U else 0) := fun b => by
    rw [hvU, sub_sub_sub_cancel_right, sub_nonneg]
    rcases le_or_gt b a with hb | hb
    · rw [inf_eq_left.2 (x.anti hb), ← hvU]; exact val_monotone_orthogonal_pair_lattice_steps_3 inf_le_left
    · rw [inf_eq_right.2 (x.anti hb.le)]; exact val_monotone_orthogonal_pair_lattice_steps_3 inf_le_right
  have hae := (integral_eq_zero_iff_of_nonneg hnn
    ((lattice_meet_integrable _ x).sub (lattice_meet_integrable _ x))).1 hip
  have hle : U ≤ x.step a := by
    rw [x.left a]
    refine le_iInf₂ fun b hb => ?_
    have kernel_nonzero_2 : (ae (volume.restrict (Ioo b a))).NeBot := by
      rw [ae_neBot]; simpa using hb
    obtain ⟨t, ht, h_diff_det⟩ := ((ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Ioo b a))).and
      (ae_restrict_of_ae hae)).exists
    have e : val (U ⊓ x.step t) = val U := by
      simp only [Pi.zero_apply, hvU, sub_sub_sub_cancel_right, inf_eq_left.2 (x.anti ht.2.le)]
        at h_diff_det
      linarith
    exact (inf_eq_left.1 (antisymmetry_of_val inf_le_left e.ge)).trans (x.anti ht.1.le)
  exact antisymmetry_of_val hle hvU.ge ▸ hU

theorem flat_pair_map (hx : Φ.Rep f x) (hy : Φ.Rep g y) : joint_step_measure x y = ν.map fun ω => (f ω, g ω) := by
  refine joint_measure_uniqueness x y fun a b => ?_
  rw [measureReal_def, Measure.map_apply ((Φ.measurable_coe_x hx).prodMk (Φ.measurable_coe_x hy))
    (measurableSet_Ici.prod measurableSet_Ici), mk_preimage_prod, ← measureReal_def,
    (flat_step_relation hx a).inf_val_eq_measure_inter (flat_step_relation hy b)]

theorem flat_independent_product_zero (hx : Φ.Rep f x) (hy : Φ.Rep g y) (hz : Φ.Rep h z)
    (inf : ∀ a b, 0 ≤ inner_product_form (of_submodule (y.step a ⊓ z.step b)) x)
    (sup : ∀ a b, 0 ≤ inner_product_form (of_submodule (y.step a ⊔ z.step b)) x)
    (hy0 : ∀ a, inner_product_form (of_submodule (y.step a)) x = 0) (norm_nonneg_z : ∀ b, inner_product_form (of_submodule (z.step b)) x = 0) {F : ℝ × ℝ → ℝ}
    (hF : Measurable F) (pair_snd_has_int_bound : Integrable (fun ω => f ω * F (g ω, h ω)) ν) :
    ∫ ω, f ω * F (g ω, h ω) ∂ν = 0 := by
  have hf := (Φ.memLp hx).integrable one_le_two
  refine integral_vanishes_on_upper_level_sets (G := fun ω => (g ω, h ω)) (Φ.measurable_coe_x hx) hf
    ((Φ.measurable_coe_x hy).prodMk (Φ.measurable_coe_x hz)) (fun a b => ?_) hF pair_snd_has_int_bound
  have hA := flat_step_relation hy a
  have hB := flat_step_relation hz b
  have key : inner_product_form (of_submodule (y.step a ⊔ z.step b)) x + inner_product_form (of_submodule (y.step a ⊓ z.step b)) x
      = inner_product_form (of_submodule (y.step a)) x + inner_product_form (of_submodule (z.step b)) x := by
    rw [(hA.sup_2 hB).invariant_x hx, (hA.inf_2 hB).invariant_x hx, hA.invariant_x hx, hB.invariant_x hx,
      ← integral_indicator (hA.measurable_coe_x.union hB.measurable_coe_x), ← integral_indicator (hA.measurable_coe_x.inter hB.measurable_coe_x),
      ← integral_indicator hA.measurable_coe_x, ← integral_indicator hB.measurable_coe_x,
      ← integral_add (hf.indicator (hA.measurable_coe_x.union hB.measurable_coe_x)) (hf.indicator (hA.measurable_coe_x.inter hB.measurable_coe_x)),
      ← integral_add (hf.indicator hA.measurable_coe_x) (hf.indicator hB.measurable_coe_x)]
    simp only [indicator_union_add_inter_apply]
  rw [mk_preimage_prod, ← (hA.inf_2 hB).invariant_x hx]
  linarith [inf a b, sup a b, hy0 a, norm_nonneg_z b]

theorem flat_cross_energy (hx : Φ.Rep f x) (hy : Φ.Rep g y) (a : ℝ) :
    second_moment_above_threshold x y a = ∫ ω in g ⁻¹' Ici a, f ω ^ 2 ∂ν := by
  have hG := (Φ.measurable_coe_x hx).prodMk (Φ.measurable_coe_x hy)
  rw [second_moment_above_threshold, flat_pair_map hx hy, setIntegral_map (MeasurableSet.univ.prod measurableSet_Ici)
    (measurable_fst.pow_const 2).aestronglyMeasurable hG.aemeasurable, mk_preimage_prod,
    preimage_univ, univ_inter]

theorem flat_cross_energy_smul (hx : Φ.Rep f x) (hy : Φ.Rep g y) (c : ℝ≥0) (a : ℝ) :
    second_moment_above_threshold (c • x) y a = c ^ 2 * second_moment_above_threshold x y a := by
  rw [flat_cross_energy (Φ.smul c hx) hy, flat_cross_energy hx hy, ← integral_const_mul]
  congr 1; funext ω; ring

theorem flat_cross_energy_add (hx : Φ.Rep f x) (hy : Φ.Rep g y) (hz : Φ.Rep h z) (a : ℝ)
    (h0 : ∫ ω in h ⁻¹' Ici a, f ω * g ω ∂ν = 0) :
    second_moment_above_threshold (x ⊞₂ y) z a = second_moment_above_threshold x z a + second_moment_above_threshold y z a := by
  rw [flat_cross_energy (Φ.add hx hy) hz, flat_cross_energy hx hz, flat_cross_energy hy hz]
  simp only [add_sq', mul_assoc]
  have i_two_ge_one := (rep_sq_integrable hx).restrict (s := h ⁻¹' Ici a)
  have alpha_plus_three_le_two_pow_i_two := (rep_sq_integrable hy).restrict (s := h ⁻¹' Ici a)
  rw [integral_add (f := fun ω => f ω ^ 2 + g ω ^ 2) (i_two_ge_one.add alpha_plus_three_le_two_pow_i_two)
    (((rep_mul_integrable hx hy).restrict).const_mul 2), integral_add i_two_ge_one alpha_plus_three_le_two_pow_i_two, integral_const_mul, h0,
    mul_zero, add_zero]

theorem flat_cross_energy_lipschitz (hx : Φ.Rep f x) (hy : Φ.Rep g y) (hz : Φ.Rep h z) (a : ℝ) :
    |√(second_moment_above_threshold x z a) - √(second_moment_above_threshold y z a)| ≤ dist x y := by
  have hB : MeasurableSet (h ⁻¹' Ici a) := measurableSet_Ici.preimage (Φ.measurable_coe_x hz)
  obtain ⟨x', hx'⟩ := Φ.ex ((Φ.measurable_coe_x hx).indicator hB) ((Φ.memLp hx).indicator hB)
  obtain ⟨y', hy'⟩ := Φ.ex ((Φ.measurable_coe_x hy).indicator hB) ((Φ.memLp hy).indicator hB)
  have e : ∀ {k : Ω → ℝ} {w w' : step_function_structure_entropy_decomposition_determinant L}, Φ.Rep k w → Φ.Rep ((h ⁻¹' Ici a).indicator k) w' →
      second_moment_above_threshold w z a = norm_from_origin w' ^ 2 := fun hw hw' => by
    rw [flat_cross_energy hw hz, sq_norm_eq_integral_sq hw', ← integral_indicator hB]
    congr 1; funext ω
    by_cases hω : ω ∈ h ⁻¹' Ici a <;> simp [hω]
  have hd : dist x' y' ^ 2 ≤ dist x y ^ 2 := by
    rw [dist_squared_integral hx' hy', dist_squared_integral hx hy]
    refine integral_mono_of_nonneg (Eventually.of_forall fun ω => sq_nonneg _)
      ((Φ.memLp hx).sub (Φ.memLp hy)).integrable_sq (Eventually.of_forall fun ω => ?_)
    by_cases hω : ω ∈ h ⁻¹' Ici a <;> simp [hω, sq_nonneg]
  rw [e hx hx', e hy hy', Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 _), Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 _)]
  exact (abs_dist_sub_le x' y' 0).trans
    ((pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 hd)

theorem flat_integral_factor (hx : Φ.Rep f x) (hy : Φ.Rep g y) {c : ℝ}
    (hc : ∀ a, second_moment_above_threshold x y a = val (y.step a) * c) {F : ℝ → ℝ} (hF : Measurable F)
    (i₁ : Integrable (fun ω => f ω ^ 2 * F (g ω)) ν) (i₂ : Integrable (fun ω => F (g ω)) ν) :
    ∫ ω, f ω ^ 2 * F (g ω) ∂ν = c * ∫ ω, F (g ω) ∂ν := by
  rcases lt_or_ge c 0 with hc0 | hc0
  · have boolean_component_weight : ∀ a, val (y.step a) = 0 := fun a => le_antisymm
      (by nlinarith [val_nonneg_orthogonal_pair_lattice_steps_3 (y.step a), nonneg_orthogonal_pair_lattice_steps_3 x y a, hc a]) (val_nonneg_orthogonal_pair_lattice_steps_3 _)
    have r := total_measure_eq Φ
    rw [← (by simpa [boolean_component_weight] using step_neg_n_tends_to_total y : 0 = top_val L), measureReal_eq_zero_iff] at r
    simp [Measure.measure_univ_eq_zero.1 r]
  · have hg := Φ.measurable_coe_x hy
    have fin : IsFiniteMeasure (ν.withDensity fun ω => ENNReal.ofReal (f ω ^ 2)) :=
      isFiniteMeasure_withDensity (rep_sq_integrable hx).lintegral_lt_top.ne
    have hmeas : (ν.withDensity fun ω => ENNReal.ofReal (f ω ^ 2)).map g =
        ENNReal.ofReal c • ν.map g := by
      refine Measure.ext_of_Ici _ _ fun a => ?_
      rw [Measure.map_apply hg measurableSet_Ici,
        withDensity_apply _ (measurableSet_Ici.preimage hg), Measure.smul_apply,
        Measure.map_apply hg measurableSet_Ici, smul_eq_mul,
        ← ofReal_integral_eq_lintegral_ofReal (rep_sq_integrable hx).integrableOn
          (Eventually.of_forall fun ω => sq_nonneg (f ω)), ← flat_cross_energy hx hy, hc a, log_bound_extended_sum hy,
        ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal, mul_comm]
    have e1 : ∫ t, F t ∂((ν.withDensity fun ω => ENNReal.ofReal (f ω ^ 2)).map g) =
        ∫ ω, f ω ^ 2 * F (g ω) ∂ν := by
      rw [integral_map hg.aemeasurable hF.aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul
          ((Φ.measurable_coe_x hx).pow_const 2).ennreal_ofReal
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      congr 1; funext ω; simp [sq_nonneg]
    rw [← e1, hmeas, integral_smul_measure, integral_map hg.aemeasurable hF.aestronglyMeasurable,
      ENNReal.toReal_ofReal hc0, smul_eq_mul]

end entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.Flat
