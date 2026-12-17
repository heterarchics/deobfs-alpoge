module

public import Proofs.lattice_val_measure
public import Proofs.sup_convolution_lattice

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant

namespace step_function_structure_entropy_decomposition_determinant
open normed_smul_metric_space
variable {L : Type*} [valued_complete_lattice L]

theorem shift_measure_translation (x y : step_function_structure_entropy_decomposition_determinant L) (c : ℝ) :
    joint_step_measure (x.is_unit_translation c) y = (joint_step_measure x y).map fun p => (p.1 + c, p.2) :=
  pair_measure_unique _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), shift_step_eq_translate, ← pair_measure_quadrant_formula]
    congr 1
    ext p
    simp [Prod.le_def]

private theorem measurable_if_else (a : ℝ) {f g : ℝ × ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun p : ℝ × ℝ => if a ≤ p.1 then f p else g p :=
  Measurable.ite (measurableSet_le measurable_const measurable_fst) hf hg

theorem step_measure_transform (x y : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) :
    joint_step_measure (is_unit_of_is_unit_submodule (x.step a)) y = (joint_step_measure x y).map fun p => (if a ≤ p.1 then 1 else 0, p.2) :=
  pair_measure_unique _ _ fun c b => by
    rw [map_measureReal_apply ((measurable_if_else a measurable_const measurable_const).prodMk measurable_snd)
      (measurableSet_Ici.prod measurableSet_Ici)]
    rcases le_or_gt c 0 with h₀ | h₀
    · rw [scaling_step_eq_top_nonpos _ h₀, top_inf_eq, ← coupling_real_univ_prod_icI_eq_val_step x y]
      congr 1
      ext p
      by_cases h : a ≤ p.1 <;> simp [h, h₀, h₀.trans zero_le_one]
    rcases le_or_gt c 1 with h₁ | h₁
    · rw [scaling_step_eq_self_unit _ h₀ h₁, ← pair_measure_quadrant_formula]
      congr 1
      ext p
      by_cases h : a ≤ p.1 <;> simp [h, h₀.not_ge, h₁, Prod.le_def]
    · rw [scaling_step_eq_bot_gt_one _ h₁, bot_inf_eq, valued_complete_lattice.val_bot, ← measureReal_empty (μ := joint_step_measure x y)]
      congr 1
      ext p
      by_cases h : a ≤ p.1 <;> simp [h, h₀.not_ge, h₁.not_ge]

theorem x_mean_via_measure (x y : step_function_structure_entropy_decomposition_determinant L) : x.step_mean = ∫ p, p.1 ∂joint_step_measure x y := by
  rw [step_mean, ← coupling_fst_map_eq x y, integral_map measurable_fst.aemeasurable (by fun_prop)]

theorem y_mean_via_measure (x y : step_function_structure_entropy_decomposition_determinant L) : y.step_mean = ∫ p, p.2 ∂joint_step_measure x y := by
  rw [step_mean, ← coupling_snd_map_eq x y, integral_map measurable_snd.aemeasurable (by fun_prop)]

theorem pair_fst_integrable (x y : step_function_structure_entropy_decomposition_determinant L) : Integrable (fun p : ℝ × ℝ => p.1) (joint_step_measure x y) :=
  (fst_memLp2_coupling x y).integrable one_le_two
theorem pair_snd_integrable (x y : step_function_structure_entropy_decomposition_determinant L) : Integrable (fun p : ℝ × ℝ => p.2) (joint_step_measure x y) :=
  (snd_memLp2_coupling x y).integrable one_le_two
theorem product_coord_integrable (x y : step_function_structure_entropy_decomposition_determinant L) : Integrable (fun p : ℝ × ℝ => p.1 * p.2) (joint_step_measure x y) :=
  (fst_memLp2_coupling x y).integrable_mul (snd_memLp2_coupling x y)

theorem pairing_add_const_right (x y : step_function_structure_entropy_decomposition_determinant L) (c : ℝ) : inner_product_form (x.is_unit_translation c) y = inner_product_form x y + c * y.step_mean := by
  rw [up_n_eq_low_iff, up_n_eq_low_iff, shift_measure_translation, integral_map (by fun_prop) (by fun_prop), y_mean_via_measure x y, ← integral_const_mul,
    ← integral_add (product_coord_integrable x y) ((pair_snd_integrable x y).const_mul c)]
  simp only [add_mul]

theorem pairing_add_const_left (x y : step_function_structure_entropy_decomposition_determinant L) (c : ℝ) : inner_product_form x (y.is_unit_translation c) = inner_product_form x y + c * x.step_mean := by
  rw [dist_symm_normed_cone_structure, pairing_add_const_right, dist_symm_normed_cone_structure]

theorem zero_add_const_eq_const (c : ℝ) : (0 : step_function_structure_entropy_decomposition_determinant L).is_unit_translation c = const c := by
  ext a; simp [zero_step_eq_ite, const_step_eq_ite]

theorem pairing_const_left (c : ℝ) (y : step_function_structure_entropy_decomposition_determinant L) : inner_product_form (const c) y = c * y.step_mean := by
  rw [← zero_add_const_eq_const, pairing_add_const_right, inner_zero_right_normed_cone_structure_2, zero_add]

theorem mass_add_const (x : step_function_structure_entropy_decomposition_determinant L) (c : ℝ) : (x.is_unit_translation c).step_mean = x.step_mean + c * top_val L := by
  rw [x_mean_via_measure _ x, shift_measure_translation, integral_map (by fun_prop) (by fun_prop), x_mean_via_measure x x,
    integral_add (pair_fst_integrable x x) (integrable_const c), integral_const, coupling_real_univ_eq_total, smul_eq_mul, mul_comm]

theorem mass_zero : (0 : step_function_structure_entropy_decomposition_determinant L).step_mean = 0 := by
  simpa [inner_zero_left_normed_cone_structure_2] using (pairing_const_left (L := L) 1 0).symm

theorem mass_const (c : ℝ) : (const c : step_function_structure_entropy_decomposition_determinant L).step_mean = c * top_val L := by
  rw [← zero_add_const_eq_const, mass_add_const, mass_zero, zero_add]

theorem mass_smul (t : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L) : (t • x).step_mean = t * x.step_mean := by
  simpa [pairing_const_left] using bregman_smul_right t (const 1) x

theorem pairing_step_integral (x y : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) : inner_product_form (is_unit_of_is_unit_submodule (x.step a)) y = ∫ p, (if a ≤ p.1 then p.2 else 0) ∂joint_step_measure x y := by
  rw [up_n_eq_low_iff, step_measure_transform, integral_map
    ((measurable_if_else a measurable_const measurable_const).prodMk measurable_snd).aemeasurable (by fun_prop)]
  simp only [ite_mul, one_mul, zero_mul]

theorem step_one_recovers (S : L) : (is_unit_of_is_unit_submodule S).step 1 = S := scaling_step_eq_self_unit S one_pos le_rfl

theorem pairing_step_eq_inf_val (x y : step_function_structure_entropy_decomposition_determinant L) (a b : ℝ) :
    inner_product_form (is_unit_of_is_unit_submodule (x.step a)) (is_unit_of_is_unit_submodule (y.step b)) = val (x.step a ⊓ y.step b) := by
  have hm : Measurable fun p : ℝ × ℝ => (p.2, if a ≤ p.1 then (1 : ℝ) else 0) :=
    measurable_snd.prodMk (measurable_if_else a measurable_const measurable_const)
  have law : joint_step_measure y (is_unit_of_is_unit_submodule (x.step a)) = (joint_step_measure x y).map fun p => (p.2, if a ≤ p.1 then 1 else 0) := by
    rw [pair_measure_swap, step_measure_transform, Measure.map_map measurable_swap
      ((measurable_if_else a measurable_const measurable_const).prodMk measurable_snd)]
    rfl
  rw [dist_symm_normed_cone_structure, pairing_step_integral, law, integral_map hm.aemeasurable
    (measurable_if_else b measurable_snd measurable_const).aestronglyMeasurable, ← pair_measure_quadrant_formula,
    ← integral_indicator_one (measurableSet_Ici.prod measurableSet_Ici)]
  congr 1
  ext p
  by_cases h : a ≤ p.1 <;> by_cases h' : b ≤ p.2 <;> simp [indicator, h, h', Prod.le_def]

theorem pairing_of_L_eq_inf_val (S T : L) : inner_product_form (is_unit_of_is_unit_submodule S) (is_unit_of_is_unit_submodule T) = val (S ⊓ T) := by
  simpa only [step_one_recovers] using pairing_step_eq_inf_val (is_unit_of_is_unit_submodule S) (is_unit_of_is_unit_submodule T) 1 1

theorem step_fun_top_equals_const_one : is_unit_of_is_unit_submodule (⊤ : L) = const 1 := by
  ext a; simp only [indicator_step_eq_ite, const_step_eq_ite]; split_ifs with h h' <;> first | rfl | linarith

theorem step_fun_bot_equals_zero : is_unit_of_is_unit_submodule (⊥ : L) = 0 := by
  ext a; simp only [indicator_step_eq_ite, zero_step_eq_ite, ite_self]

theorem mass_of_L_eq_val (S : L) : (is_unit_of_is_unit_submodule S).step_mean = val S := by
  simpa [step_fun_top_equals_const_one, pairing_const_left] using pairing_of_L_eq_inf_val ⊤ S

theorem norm_sq_of_L_eq_val (S : L) : norm_from_origin (is_unit_of_is_unit_submodule S) ^ 2 = val S := by rw [← dist_self_eq_norm_sq, pairing_of_L_eq_inf_val, inf_idem]

theorem second_moment_eq_integral_sq (x : step_function_structure_entropy_decomposition_determinant L) : norm_from_origin x ^ 2 = ∫ a, a ^ 2 ∂x.C_measure_equals := by
  have diag : joint_step_measure x x = x.C_measure_equals.map fun a => (a, a) := pair_measure_unique _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), ← x.anti.map_sup, ← real_icI_eq_val_step]
    congr 1
    ext p
    simp
  rw [← dist_self_eq_norm_sq, up_n_eq_low_iff, diag, integral_map (by fun_prop) (by fun_prop)]
  simp only [sq]

theorem map_measure_preserved {L' : Type*} [valued_complete_lattice L'] (f : L →o L') (frame_derivative_formula) (ht) (x : step_function_structure_entropy_decomposition_determinant L) : (ball_map f frame_derivative_formula ht x).C_measure_equals = x.C_measure_equals :=
  unique_by_step _ fun a => by rw [real_icI_eq_val_step, map_step_eq_apply, frame_derivative_formula]

theorem map_mean_preserved {L' : Type*} [valued_complete_lattice L'] (f : L →o L') (frame_derivative_formula) (ht) (x : step_function_structure_entropy_decomposition_determinant L) :
    (ball_map f frame_derivative_formula ht x).step_mean = x.step_mean := by rw [step_mean, map_measure_preserved, step_mean]

theorem map_preserves_distance_orthogonal_pair_lattice_steps_2 {L' : Type*} [valued_complete_lattice L'] (f : L →o L') (frame_derivative_formula) (ht) (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
    (x y : step_function_structure_entropy_decomposition_determinant L) : dist (ball_map f frame_derivative_formula ht x) (ball_map f frame_derivative_formula ht y) = dist x y := by
  simp only [dist_integral_formula, cross_rel, valued_lattice.rel, map_step_eq_apply, ← hi, frame_derivative_formula]

theorem shift_preserves_distance_orthogonal_pair_lattice_steps (x y : step_function_structure_entropy_decomposition_determinant L) (c : ℝ) : dist (x.is_unit_translation c) (y.is_unit_translation c) = dist x y := by
  have shift : ∀ (x y : step_function_structure_entropy_decomposition_determinant L) r, cross_rel (x.is_unit_translation c) (y.is_unit_translation c) r = cross_rel x y r := fun x y r => by
    rw [cross_rel, cross_rel, ← integral_sub_right_eq_self (fun a => valued_lattice.rel (x.step a) (y.step (a - r))) c]
    simp only [shift_step_eq_translate, sub_right_comm]
  simp only [dist_integral_formula, shift]

theorem support_in_interval_ae {x : step_function_structure_entropy_decomposition_determinant L} {R : ℝ} (h₁ : x.step (-R) = ⊤) (h₂ : ∀ a > R, x.step a = ⊥) :
    ∀ᵐ a ∂x.C_measure_equals, a ∈ Icc (-R) R := by
  have low : ∀ᵐ a ∂x.C_measure_equals, a ∉ Iio (-R) := by
    refine measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 ?_)
    rw [real_iio_eq_total_minus_step, h₁, top_val, sub_self]
  have high : ∀ᵐ a ∂x.C_measure_equals, ∀ q : ℚ, R < q → a ∉ Ici (q : ℝ) := by
    refine ae_all_iff.2 fun q => ?_
    by_cases hq : R < q
    · have : x.C_measure_equals (Ici (q : ℝ)) = 0 := (measureReal_eq_zero_iff).1 (by rw [real_icI_eq_val_step, h₂ _ hq, valued_complete_lattice.val_bot])
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 this] with a ha _ using ha
    · exact ae_of_all _ fun a h => absurd h hq
  filter_upwards [low, high] with a ha hb
  refine ⟨not_lt.1 ha, not_lt.1 fun h => ?_⟩
  obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn h
  exact hb q h₁ h₂.le

theorem second_moment_bound_by_R {x : step_function_structure_entropy_decomposition_determinant L} {R : ℝ} (h₁ : x.step (-R) = ⊤) (h₂ : ∀ a > R, x.step a = ⊥) :
    norm_from_origin x ^ 2 ≤ R ^ 2 * top_val L := by
  rw [second_moment_eq_integral_sq, ← real_univ_eq_total x, mul_comm, ← smul_eq_mul, ← integral_const]
  refine integral_mono_ae (identity_memLp2 x).integrable_sq (integrable_const _) ?_
  filter_upwards [support_in_interval_ae h₁ h₂] with a ha using sq_le_sq' ha.1 ha.2

private theorem integrable_prod_x (x y : step_function_structure_entropy_decomposition_determinant L) (a b : ℝ) :
    Integrable (fun q : ℝ × ℝ × ℝ => if q.1 ≤ q.2.1 then q.2.2 else 0)
      ((volume.restrict (Ioc a b)).prod (joint_step_measure x y)) := by
  have bound : Integrable (fun q : ℝ × ℝ × ℝ => q.2.2) ((volume.restrict (Ioc a b)).prod (joint_step_measure x y)) :=
    (pair_snd_integrable x y).comp_snd _
  refine bound.mono (Measurable.aestronglyMeasurable ?_) (ae_of_all _ fun q => ?_)
  · exact Measurable.ite (measurableSet_le measurable_fst (by fun_prop)) (by fun_prop) measurable_const
  · split_ifs <;> simp

theorem interval_integrable_step_composition_orthogonal_pair_lattice_steps_2 (x y : step_function_structure_entropy_decomposition_determinant L) (a b : ℝ) :
    IntervalIntegrable (fun c => inner_product_form (is_unit_of_is_unit_submodule (x.step c)) y) volume a b := by
  simp only [pairing_step_integral]
  exact ⟨(integrable_prod_x x y a b).integral_prod_left, (integrable_prod_x x y b a).integral_prod_left⟩

theorem integration_by_parts_step {x : step_function_structure_entropy_decomposition_determinant L} {R : ℝ} (hR : 0 ≤ R) (h₁ : x.step (-R) = ⊤) (h₂ : ∀ a > R, x.step a = ⊥)
    (y : step_function_structure_entropy_decomposition_determinant L) : inner_product_form x y = -R * y.step_mean + ∫ a in -R..R, inner_product_form (is_unit_of_is_unit_submodule (x.step a)) y := by
  have range : ∀ᵐ p ∂joint_step_measure x y, p.1 ∈ Icc (-R) R :=
    ae_of_ae_map measurable_fst.aemeasurable (by rw [coupling_fst_map_eq]; exact support_in_interval_ae h₁ h₂)
  have inner : ∀ᵐ p ∂joint_step_measure x y, ∫ a in Ioc (-R) R, (if a ≤ p.1 then p.2 else 0) = p.1 * p.2 + R * p.2 := by
    filter_upwards [range] with p hp
    have : (fun a => if a ≤ p.1 then p.2 else 0) = (Iic p.1).indicator fun _ => p.2 := by
      ext a; simp [indicator]
    rw [this, setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, min_eq_right hp.2, setIntegral_const,
      Real.volume_real_Ioc_of_le hp.1, smul_eq_mul]
    ring
  simp only [pairing_step_integral]
  rw [intervalIntegral.integral_of_le (by linarith), integral_integral_swap (integrable_prod_x x y (-R) R),
    integral_congr_ae inner, integral_add (product_coord_integrable x y) ((pair_snd_integrable x y).const_mul R),
    integral_const_mul, ← y_mean_via_measure, ← up_n_eq_low_iff]
  ring

end step_function_structure_entropy_decomposition_determinant

end entropy_decomposition_determinant
