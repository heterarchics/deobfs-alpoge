module

public import Proofs.affine_fiber_count_bounds
public import Proofs.empty_module_10
public import Proofs.lattice_val_pair_ineq
public import Proofs.stepwise_coupling_mass

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.gaussian_measure_step_approximation

section len
variable {M : strict_complete_distance.{0} ℚ}

theorem rel_modular_law_pair {A B K : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit} (hA : K ≤ A) (hB : K ≤ B) :
    M.rel (A ⊔ B) K + M.rel (A ⊓ B) K = M.rel A K + M.rel B K := by
  rw [M.rel_add hB le_sup_right, M.rel_add (le_inf hA hB) (inf_le_left : A ⊓ B ≤ A), M.rel_sup_right, M.rel_inf_eq_rel]
  ring

theorem rel_join_le_add (A B S : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit) : M.rel (A ⊔ B) S ≤ M.rel A S + M.rel B S := by
  refine (M.rel_triangle_inequality_modular_lattice_metric_3 _ (S ⊔ B) _).trans (add_le_add (M.rel_join_le A S B) ?_)
  rw [M.rel_join_left]

variable {A B S T : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit} (W : algebraic_cocycle_data M A B)

theorem read_preserves_rel (hS : B ≤ S) (hS' : S ≤ A) (hT : B ≤ T) (hT' : T ≤ A) :
    W.N.rel (W.read Unit S) (W.read Unit T) = M.rel S T :=
  W.read_preserves_rel Unit S T (by rwa [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_unit_eq_id]) (by rwa [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_unit_eq_id]) (by rwa [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_unit_eq_id])
    (by rwa [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_unit_eq_id])

theorem read_preserves_meet (hS : B ≤ S) (hS' : S ≤ A) (hT : B ≤ T) (hT' : T ≤ A) :
    W.read Unit (S ⊓ T) = W.read Unit S ⊓ W.read Unit T :=
  W.read_preserves_meet Unit S T (by rwa [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_unit_eq_id]) (by rwa [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_unit_eq_id]) (by rwa [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_unit_eq_id])
    (by rwa [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_unit_eq_id])

theorem read_val_equals_rel_toReal (hS : B ≤ S) (hS' : S ≤ A) : val (W.read Unit S) = (M.rel S B).toReal := by
  have bot : W.read Unit B = ⊥ := by simpa only [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_unit_eq_id] using W.read_pow_eq_bot Unit
  rw [finite_strict_complete_distance.val_unfold, finite_strict_complete_distance.log_cubed_bound, ← bot, read_preserves_rel W hS hS' le_rfl (hS.trans hS')]

theorem norm_sub_equals_rel_toReal (h : B ≤ A) : top_val (W.N.Sub Unit) = (M.rel A B).toReal := by
  have top : W.read Unit A = ⊤ := by simpa only [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_unit_eq_id] using W.read_pow_is_top Unit
  rw [top_val, ← top, read_val_equals_rel_toReal W h le_rfl]

theorem read_order_reflecting (hS : B ≤ S) (hS' : S ≤ A) (hT : B ≤ T) (hT' : T ≤ A)
    (h : W.read Unit S ≤ W.read Unit T) : S ≤ T :=
  M.strict (by rw [← read_preserves_rel W hS hS' hT hT', W.N.rel_eq_zero_of_le_modular_lattice_metric h])

end len

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : tagged_rmk E E}

section order
variable (ρ : relation_data_indexed_norm_entropy_fiber r)

theorem lower_bound_gaussian_measure_step_approximation (e : E) (b : ℝ) (a : Tag E) : ρ.K ⟨0, 0⟩ ≤ ρ.color_indicator e b a :=
  (ρ.is_glb_fiber_count_bounds _ _ _ _).2 (by rintro _ ⟨y, -, rfl⟩; exact le_sup_right)

theorem upper_bound_scaled (e : E) (b c : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    ρ.color_indicator e b ⟨0, c⟩ ≤ ρ.U ⟨y • e, c - y * b⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  simpa [upper_set] using (ρ.is_glb_fiber_count_bounds ⟨0, 0⟩ (upper_set 0 e) c b).1 ⟨y, hy, rfl⟩

theorem fiber_count_zero_upper_bound (e : E) (b c : ℝ) : ρ.color_indicator e b ⟨0, c⟩ ≤ ρ.U ⟨0, c⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  simpa using upper_bound_scaled ρ e b c le_rfl

theorem fiber_count_shifted_upper_bound (e : E) (b c : ℝ) : ρ.color_indicator e b ⟨0, c + b⟩ ≤ ρ.U ⟨e, c⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  simpa using upper_bound_scaled ρ e b (c + b) zero_le_one

theorem gaussian_integral_antitone_in_interval (e : E) {b b' c c' : ℝ} (hc : c ≤ c') (hb : b' ≤ b) : ρ.color_indicator e b ⟨0, c⟩ ≤ ρ.color_indicator e b' ⟨0, c'⟩ :=
  ρ.monotone_fiber_count_bounds _ _ hc hb

theorem gaussian_integral_scale_invariant (e : E) {y : ℝ} (hy : 0 < y) (b c : ℝ) : ρ.color_indicator (y • e) (y * b) ⟨0, c⟩ = ρ.color_indicator e b ⟨0, c⟩ := by
  refine (ρ.is_glb_fiber_count_bounds _ _ _ _).unique ?_
  convert ρ.is_glb_fiber_count_bounds ⟨0, 0⟩ (upper_set 0 e) c b using 1
  ext A
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z * y, mul_nonneg hz hy.le, by simp only [upper_set, smul_smul, mul_assoc]⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z / y, div_nonneg hz hy.le, ?_⟩
    simp only [upper_set, smul_smul, ← mul_assoc, div_mul_cancel₀ z hy.ne']

def computable_list_tail (e : E) (b : ℝ) : ℝ := (ρ.M.rel (ρ.color_indicator e b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩)).toReal

theorem gaussian_rel_value_nonneg (e : E) (b : ℝ) : 0 ≤ computable_list_tail ρ e b := ENNReal.toReal_nonneg

abbrev parameter_conditions : Type 1 := algebraic_cocycle_data ρ.M (ρ.U ⟨0, 0⟩ ⊔ ρ.K ⟨0, 0⟩) (ρ.K ⟨0, 0⟩)

end order

variable (h : gaussian_space_structure r) (ρ : relation_data_indexed_norm_entropy_fiber r)
include h

theorem rel_measure_exp_formula_gaussian_measure_step_approximation (ξ : E) (c : ℝ) :
    ρ.M.rel (ρ.U ⟨ξ, c⟩ ⊔ ρ.K ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) = ENNReal.ofReal (Real.exp (c + ‖ξ‖ ^ 2 / 2)) := by
  rw [ρ.M.rel_sup_right, ρ.rel_U_K_eq, h.exp_formula, sub_zero, sub_zero]

theorem rel_measure_origin_eq_one : ρ.M.rel (ρ.U ⟨0, 0⟩ ⊔ ρ.K ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) = 1 := by simp [rel_measure_exp_formula_gaussian_measure_step_approximation h]

theorem gaussian_measure_type_nonempty : Nonempty (parameter_conditions ρ) := exists_sup_shift _ _ _ le_sup_right (by simp [rel_measure_origin_eq_one h])

theorem rel_finite (e : E) (b c : ℝ) : ρ.M.rel (ρ.color_indicator e b ⟨0, c⟩) (ρ.K ⟨0, 0⟩) ≠ ∞ :=
  ne_top_of_le_ne_top (by rw [rel_measure_exp_formula_gaussian_measure_step_approximation h]; exact ENNReal.ofReal_ne_top) (ρ.M.rel_mono_left_modular_lattice_metric_2 (fiber_count_zero_upper_bound ρ e b c) _)

theorem rel_measure_of_real_eq (e : E) (b : ℝ) : ENNReal.ofReal (computable_list_tail ρ e b) = ρ.M.rel (ρ.color_indicator e b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) :=
  ENNReal.ofReal_toReal (rel_finite h ρ e b 0)

theorem gaussian_rel_value_antitone (e : E) : Antitone (computable_list_tail ρ e) := fun _ _ hb =>
  ENNReal.toReal_mono (rel_finite h ρ e _ 0) (ρ.M.rel_mono_left_modular_lattice_metric_2 (gaussian_integral_antitone_in_interval ρ e le_rfl hb) _)

theorem gaussian_rel_value_le_one (e : E) (b : ℝ) : computable_list_tail ρ e b ≤ 1 := by
  refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
  rw [ENNReal.ofReal_one, ← rel_measure_origin_eq_one h ρ]
  exact ρ.M.rel_mono_left_modular_lattice_metric_2 (fiber_count_zero_upper_bound ρ _ _ _) _

theorem gaussian_rel_value_exp_bound (e : E) (b : ℝ) : computable_list_tail ρ e b ≤ Real.exp (‖e‖ ^ 2 / 2) * Real.exp (-b) := by
  have := ρ.M.rel_mono_left_modular_lattice_metric_2 (fiber_count_shifted_upper_bound ρ e b (-b)) (ρ.K ⟨0, 0⟩)
  rw [neg_add_cancel, rel_measure_exp_formula_gaussian_measure_step_approximation h, add_comm, Real.exp_add] at this
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) this

private theorem gaussian_rel_value_sup_inf_decomp (e : E) (b b' : ℝ) : computable_list_tail ρ e b + computable_list_tail ρ (-e) b' =
    (ρ.M.rel (ρ.color_indicator e b ⟨0, 0⟩ ⊔ ρ.color_indicator (-e) b' ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) +
      ρ.M.rel (ρ.color_indicator e b ⟨0, 0⟩ ⊓ ρ.color_indicator (-e) b' ⟨0, 0⟩) (ρ.K ⟨0, 0⟩)).toReal := by
  rw [rel_modular_law_pair (lower_bound_gaussian_measure_step_approximation ρ _ _ _) (lower_bound_gaussian_measure_step_approximation ρ _ _ _),
    ENNReal.toReal_add (rel_finite h ρ _ _ _) (rel_finite h ρ _ _ _), computable_list_tail, computable_list_tail]

theorem gaussian_rel_value_symmetric_lower_bound (e : E) (b : ℝ) : 1 ≤ computable_list_tail ρ e b + computable_list_tail ρ (-e) (-b) := by
  rw [gaussian_rel_value_sup_inf_decomp h, h.sub_sup_eq_or, rel_measure_origin_eq_one h, ENNReal.toReal_add ENNReal.one_ne_top
    (ne_top_of_le_ne_top (rel_finite h ρ _ _ _) (ρ.M.rel_mono_left_modular_lattice_metric_2 inf_le_left _))]
  simp

theorem gaussian_rel_value_strict_upper_bound (e : E) {b b' : ℝ} (hb : b' < b) : computable_list_tail ρ e b + computable_list_tail ρ (-e) (-b') ≤ 1 := by
  have indep : ρ.color_indicator e b ⟨0, 0⟩ ⊓ ρ.color_indicator (-e) (-b') ⟨0, 0⟩ ≤ ρ.K ⟨0, 0⟩ := by
    simpa using h.inf_sup_opposite_le_K_zero ρ e hb (fun _ : Unit => ⟨0, 0⟩) (fun _ : Unit => ⟨0, 0⟩)
  rw [gaussian_rel_value_sup_inf_decomp h, ρ.M.rel_eq_zero_of_le_modular_lattice_metric indep, add_zero]
  refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
  rw [ENNReal.ofReal_one, ← rel_measure_origin_eq_one h ρ]
  exact ρ.M.rel_mono_left_modular_lattice_metric_2 (sup_le (fiber_count_zero_upper_bound ρ _ _ _) (fiber_count_zero_upper_bound ρ _ _ _)) _

theorem one_minus_le_exp_mul_exp (e : E) (b : ℝ) : 1 - computable_list_tail ρ e b ≤ Real.exp (‖e‖ ^ 2 / 2) * Real.exp b := by
  have h₁ := gaussian_rel_value_symmetric_lower_bound h ρ e b
  have h₂ := gaussian_rel_value_exp_bound h ρ (-e) (-b)
  rw [norm_neg, neg_neg] at h₂
  linarith

variable {ρ} (W : parameter_conditions ρ)

theorem sub_unit_measure_total_is_one : top_val (W.N.Sub Unit) = 1 := by rw [norm_sub_equals_rel_toReal W le_sup_right, rel_measure_origin_eq_one h, ENNReal.toReal_one]

omit h in
theorem read_unit_equals (e : E) (b : ℝ) : val (W.read Unit (ρ.color_indicator e b ⟨0, 0⟩)) = computable_list_tail ρ e b :=
  read_val_equals_rel_toReal W (lower_bound_gaussian_measure_step_approximation ρ _ _ _) (fiber_count_zero_upper_bound ρ _ _ _)

omit h in
private theorem read_unit_antitone_in_b (e : E) : Antitone fun b => W.read Unit (ρ.color_indicator e b ⟨0, 0⟩) :=
  fun _ _ hb => (W.read Unit).mono (gaussian_integral_antitone_in_interval ρ e le_rfl hb)

private theorem read_unit_equals_iInf_Iio (e : E) (b : ℝ) :
    W.read Unit (ρ.color_indicator e b ⟨0, 0⟩) = ⨅ b' ∈ Iio b, W.read Unit (ρ.color_indicator e b' ⟨0, 0⟩) := by
  refine le_antisymm (le_iInf₂ fun b' hb => read_unit_antitone_in_b W e (le_of_lt hb)) ?_
  obtain ⟨S, hS, hS', eq⟩ := W.surj Unit (⨅ b' ∈ Iio b, W.read Unit (ρ.color_indicator e b' ⟨0, 0⟩))
  rw [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_unit_eq_id] at hS hS'
  refine eq ▸ (W.read Unit).mono ((ρ.glb_limit_from_below h.commutation_preserves_relation _ _ _ _).2 ?_)
  rintro _ ⟨b', hb, rfl⟩
  exact read_order_reflecting W hS hS' (lower_bound_gaussian_measure_step_approximation ρ e b' ⟨0, 0⟩) (fiber_count_zero_upper_bound ρ _ _ _) (eq ▸ iInf₂_le b' hb)

private theorem read_unit_sup_is_top_gaussian_measure_step_approximation_2 (e : E) : ⨆ b, W.read Unit (ρ.color_indicator e b ⟨0, 0⟩) = ⊤ := by
  refine valued_complete_lattice.val_ge_max_implies_top ?_
  have lim : Tendsto (fun b => 1 - Real.exp (‖e‖ ^ 2 / 2) * Real.exp b) atBot (𝓝 1) := by
    simpa using (Real.tendsto_exp_atBot.const_mul (Real.exp (‖e‖ ^ 2 / 2))).const_sub 1
  rw [sub_unit_measure_total_is_one h]
  refine le_of_tendsto' lim fun b => le_trans ?_ (valued_lattice.val_monotone_modular_lattice_metric_3 (le_iSup _ b))
  rw [read_unit_equals]
  linarith [one_minus_le_exp_mul_exp h ρ e b]

private theorem read_unit_iInf_is_bot_gaussian_measure_step_approximation_2 (e : E) : ⨅ b, W.read Unit (ρ.color_indicator e b ⟨0, 0⟩) = ⊥ := by
  refine valued_complete_lattice.val_nonpos_implies_bot_valued_lattice_interval_properties_2 ?_
  have lim : Tendsto (fun b => Real.exp (‖e‖ ^ 2 / 2) * Real.exp (-b)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (Real.exp (‖e‖ ^ 2 / 2))
  refine ge_of_tendsto' lim fun b => le_trans (valued_lattice.val_monotone_modular_lattice_metric_3 (iInf_le _ b)) ?_
  rw [read_unit_equals]
  exact gaussian_rel_value_exp_bound h ρ e b

omit h in
private theorem integrable_a_times_C_exp_neg_a_on_Ioi (C : ℝ) : IntegrableOn (fun a : ℝ => a * (C * Real.exp (-a))) (Ioi 0) := by
  have := (Real.GammaIntegral_convergent (s := 2) two_pos).const_mul C
  refine IntegrableOn.congr_fun this (fun a _ => ?_) measurableSet_Ioi
  norm_num
  ring

private theorem integrable_a_times_on_Ioi (e : E) : IntegrableOn (fun a => a * computable_list_tail ρ e a) (Ioi 0) := by
  refine Integrable.mono' (integrable_a_times_C_exp_neg_a_on_Ioi (Real.exp (‖e‖ ^ 2 / 2)))
    (measurable_id.mul (gaussian_rel_value_antitone h ρ e).measurable).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt ha) (gaussian_rel_value_nonneg ρ e a))]
  exact mul_le_mul_of_nonneg_left (gaussian_rel_value_exp_bound h ρ e a) (le_of_lt ha)

private theorem integrable_a_times_one_minus_on_Iio (e : E) : IntegrableOn (fun a => a * (1 - computable_list_tail ρ e a)) (Iio 0) := by
  have int : IntegrableOn (fun a : ℝ => -a * (Real.exp (‖e‖ ^ 2 / 2) * Real.exp a)) (Iio 0) := by
    simpa using (integrable_a_times_C_exp_neg_a_on_Ioi (Real.exp (‖e‖ ^ 2 / 2))).comp_neg
  refine Integrable.mono' int
    (measurable_id.mul ((gaussian_rel_value_antitone h ρ e).measurable.const_sub 1)).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Iio fun a ha => ?_)
  rw [norm_mul, Real.norm_of_nonpos (le_of_lt ha), Real.norm_of_nonneg (sub_nonneg.2 (gaussian_rel_value_le_one h ρ e a))]
  exact mul_le_mul_of_nonneg_left (one_minus_le_exp_mul_exp h ρ e a) (neg_nonneg.2 (le_of_lt ha))

theorem read_unit_antitone_structured (e : E) : step_function_props fun b => W.read Unit (ρ.color_indicator e b ⟨0, 0⟩) where
  anti := read_unit_antitone_in_b W e
  left := read_unit_equals_iInf_Iio h W e
  top := read_unit_sup_is_top_gaussian_measure_step_approximation_2 h W e
  bot := read_unit_iInf_is_bot_gaussian_measure_step_approximation_2 h W e
  h_integrable_on := by simpa only [read_unit_equals] using integrable_a_times_on_Ioi h e
  h_integrable_2 := by simpa only [read_unit_equals, sub_unit_measure_total_is_one h] using integrable_a_times_one_minus_on_Iio h e

def step_three (e : E) : step_function_structure_entropy_decomposition_determinant (W.N.Sub Unit) := step_function_structure_entropy_decomposition_determinant.of_fintype_sum _ (read_unit_antitone_structured h W e)

theorem step_equals_read (e : E) (b : ℝ) : (step_three h W e).step b = W.read Unit (ρ.color_indicator e b ⟨0, 0⟩) := rfl

theorem real_Ici_equals (e : E) (b : ℝ) : (step_three h W e).C_measure_equals.real (Ici b) = computable_list_tail ρ e b := by
  rw [step_function_structure_entropy_decomposition_determinant.real_icI_eq_val_step, step_equals_read, read_unit_equals]

instance (e : E) : IsProbabilityMeasure (step_three h W e).C_measure_equals :=
  isProbabilityMeasure_iff_real.2 (by rw [step_function_structure_entropy_decomposition_determinant.real_univ_eq_total, sub_unit_measure_total_is_one h])

instance (ξ η : E) : IsProbabilityMeasure (step_function_structure_entropy_decomposition_determinant.joint_step_measure (step_three h W ξ) (step_three h W η)) :=
  isProbabilityMeasure_iff_real.2 (by rw [step_function_structure_entropy_decomposition_determinant.coupling_real_univ_eq_total, sub_unit_measure_total_is_one h])

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.gaussian_measure_step_approximation
