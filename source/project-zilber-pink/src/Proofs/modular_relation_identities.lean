module

public import Proofs.affine_fiber_count_bounds
public import Proofs.empty_module_7
public import Proofs.modular_lattice_metric_2
public import Proofs.step_coupling_identity
import Proofs.submodule_relation_properties

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.gaussian_measure_step_approximation

section len
variable {M : strict_complete_distance.{0} ℚ}

theorem rel_modular_identity_submodule_relation_properties {A B K : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit} (hA : K ≤ A) (hB : K ≤ B) :
    M.rel (A ⊔ B) K + M.rel (A ⊓ B) K = M.rel A K + M.rel B K := by
  rw [M.rel_add hA le_sup_left, M.rel_add (le_inf hA hB) inf_le_right (A := B), M.rel_sup_left_eq,
    inf_comm, M.rel_inf_eq_rel]
  ring

theorem rel_subadditive (A B S : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit) : M.rel (A ⊔ B) S ≤ M.rel A S + M.rel B S := by
  simpa using M.rel_sup_add_le A S B S

variable {A B S T : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit} (W : algebraic_cocycle_data M A B)

theorem read_rel_eq_M_rel (hS : B ≤ S) (hS' : S ≤ A) (hT : B ≤ T) (hT' : T ≤ A) :
    W.N.rel (W.read Unit S) (W.read Unit T) = M.rel S T := by
  simpa [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_unit_eq_id, hS, hS', hT, hT'] using W.read_rel_eq_M_rel Unit S T

theorem read_inf_distributes (hS : B ≤ S) (hS' : S ≤ A) (hT : B ≤ T) (hT' : T ≤ A) :
    W.read Unit (S ⊓ T) = W.read Unit S ⊓ W.read Unit T := by
  simpa [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_unit_eq_id, hS, hS', hT, hT'] using W.read_inf_distributes Unit S T

theorem read_val_eq_rel_toReal (hS : B ≤ S) (hS' : S ≤ A) : val (W.read Unit S) = (M.rel S B).toReal := by
  have hB := W.read_pow_eq_bot Unit
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_unit_eq_id] at hB
  rw [finite_strict_complete_distance.val_unfold, finite_strict_complete_distance.theta_log_map, ← hB, read_rel_eq_M_rel W hS hS' le_rfl (hS.trans hS')]

theorem sub_val_eq_rel_toReal (h : B ≤ A) : lift_sum_formula (W.N.Sub Unit) = (M.rel A B).toReal := by
  have hA := W.read_pow_is_top Unit
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_unit_eq_id] at hA
  rw [entropy_decomposition_determinant.lift_sum_formula, ← hA, read_val_eq_rel_toReal W h le_rfl]

theorem read_order_reflects (hS : B ≤ S) (hS' : S ≤ A) (hT : B ≤ T) (hT' : T ≤ A)
    (h : W.read Unit S ≤ W.read Unit T) : S ≤ T :=
  M.strict (by rw [← read_rel_eq_M_rel W hS hS' hT hT']; exact W.N.rel_zero_of_le h)

end len

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : finite_generation_bound E E}

section order
variable (ρ : relation_data_indexed_norm_entropy_fiber r)

theorem lower_bound_K (e : E) (b : ℝ) (a : Tag E) : ρ.K ⟨0, 0⟩ ≤ ρ.index_var e b a :=
  (ρ.glb_characterization_of _ _ _ _).2 fun _ ⟨_, _, hX⟩ => hX ▸ le_sup_right

theorem upper_bound_U_join_K (e : E) (b c : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    ρ.index_var e b ⟨0, c⟩ ≤ ρ.U ⟨y • e, c - y * b⟩ ⊔ ρ.K ⟨0, 0⟩ :=
  (ρ.glb_characterization_of _ _ _ _).1 ⟨y, hy, by simp [zero_t]⟩

theorem fiber_count_zero_upper_bound (e : E) (b c : ℝ) : ρ.index_var e b ⟨0, c⟩ ≤ ρ.U ⟨0, c⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  simpa using upper_bound_U_join_K ρ e b c le_rfl

theorem fiber_count_shifted_upper_bound (e : E) (b c : ℝ) : ρ.index_var e b ⟨0, c + b⟩ ≤ ρ.U ⟨e, c⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  simpa using upper_bound_U_join_K ρ e b (c + b) zero_le_one

theorem antitone_bc (e : E) {b b' c c' : ℝ} (hc : c ≤ c') (hb : b' ≤ b) :
    ρ.index_var e b ⟨0, c⟩ ≤ ρ.index_var e b' ⟨0, c'⟩ :=
  ρ.monotonicity_of_fiber_count_bounds _ _ hc hb

theorem scalar_mult_homogeneity (e : E) {y : ℝ} (hy : 0 < y) (b c : ℝ) :
    ρ.index_var (y • e) (y * b) ⟨0, c⟩ = ρ.index_var e b ⟨0, c⟩ := by
  refine (ρ.glb_characterization_of _ _ _ _).unique ?_
  convert ρ.glb_characterization_of ⟨0, 0⟩ (zero_t 0 e) c b using 1
  ext X
  simp only [Set.mem_ofPred_eq, zero_t, zero_add, smul_smul]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z * y, mul_nonneg hz hy.le, by rw [mul_assoc]⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z / y, div_nonneg hz hy.le, ?_⟩
    rw [div_mul_cancel₀ _ hy.ne', ← mul_assoc, div_mul_cancel₀ _ hy.ne']

def computable_list_tail (e : E) (b : ℝ) : ℝ := (ρ.M.rel (ρ.index_var e b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩)).toReal

theorem nonneg_gaussian_measure_step_approximation (e : E) (b : ℝ) : 0 ≤ computable_list_tail ρ e b :=
  ENNReal.toReal_nonneg

abbrev parameter_conditions : Type 1 := algebraic_cocycle_data ρ.M (ρ.U ⟨0, 0⟩ ⊔ ρ.K ⟨0, 0⟩) (ρ.K ⟨0, 0⟩)

end order

variable (h : gaussian_convexity_structure r) (ρ : relation_data_indexed_norm_entropy_fiber r)
include h

theorem rel_U_join_K_formula (ξ : E) (c : ℝ) :
    ρ.M.rel (ρ.U ⟨ξ, c⟩ ⊔ ρ.K ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) =
      ENNReal.ofReal (Real.exp (c + ‖ξ‖ ^ 2 / 2)) := by
  rw [ρ.M.rel_sup_right_eq_submodule_relation_properties, ρ.rel_U_K_eq_n, h.ev_z_ratio_formula, sub_zero, sub_zero]

theorem rel_U_zero_join_K_eq_one : ρ.M.rel (ρ.U ⟨0, 0⟩ ⊔ ρ.K ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) = 1 := by
  simpa using rel_U_join_K_formula h ρ 0 0

theorem nonempty_gaussian_measure_step_approximation : Nonempty (parameter_conditions ρ) :=
  exists_b_join ρ.M _ _ le_sup_right (by rw [rel_U_zero_join_K_eq_one h ρ]; exact ENNReal.one_ne_top)

theorem rel_finite (e : E) (b c : ℝ) : ρ.M.rel (ρ.index_var e b ⟨0, c⟩) (ρ.K ⟨0, 0⟩) ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_ (ρ.M.rel_mono_left_modular_lattice_metric_3 (fiber_count_zero_upper_bound ρ e b c) _)
  rw [rel_U_join_K_formula h ρ]
  exact ENNReal.ofReal_ne_top

theorem eq_rel_ENNReal (e : E) (b : ℝ) :
    ENNReal.ofReal (computable_list_tail ρ e b) = ρ.M.rel (ρ.index_var e b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) :=
  ENNReal.ofReal_toReal (rel_finite h ρ e b 0)

theorem antitone_in_e_gaussian_measure_step_approximation (e : E) : Antitone (computable_list_tail ρ e) := by
  exact fun _ _ hb => ENNReal.toReal_mono (rel_finite h ρ e _ 0)
    (ρ.M.rel_mono_left_modular_lattice_metric_3 (antitone_bc ρ e le_rfl hb) _)

theorem le_one_gaussian_measure_step_approximation (e : E) (b : ℝ) : computable_list_tail ρ e b ≤ 1 := by
  have := ENNReal.toReal_mono ENNReal.one_ne_top
    ((ρ.M.rel_mono_left_modular_lattice_metric_3 (fiber_count_zero_upper_bound ρ e b 0) _).trans (rel_U_zero_join_K_eq_one h ρ).le)
  simpa [computable_list_tail] using this

theorem partial_sum_bounded_by_C (e : E) (b : ℝ) : computable_list_tail ρ e b ≤ Real.exp (‖e‖ ^ 2 / 2) * Real.exp (-b) := by
  have hp := fiber_count_shifted_upper_bound ρ e b (-b)
  rw [neg_add_cancel] at hp
  refine le_of_le_of_eq (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((ρ.M.rel_mono_left_modular_lattice_metric_3 hp _).trans (rel_U_join_K_formula h ρ e (-b)).le)) ?_
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, ← Real.exp_add, add_comm]

private theorem tail_sum_additive_cone_pairing_decomposition (e : E) (b b' : ℝ) : computable_list_tail ρ e b + computable_list_tail ρ (-e) b' =
    (ρ.M.rel (ρ.index_var e b ⟨0, 0⟩ ⊔ ρ.index_var (-e) b' ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) +
      ρ.M.rel (ρ.index_var e b ⟨0, 0⟩ ⊓ ρ.index_var (-e) b' ⟨0, 0⟩) (ρ.K ⟨0, 0⟩)).toReal := by
  unfold computable_list_tail
  rw [rel_modular_identity_submodule_relation_properties (lower_bound_K ρ e b _) (lower_bound_K ρ (-e) b' _),
    ENNReal.toReal_add (rel_finite h ρ e b 0) (rel_finite h ρ _ _ 0)]

theorem symmetric_lower_bound (e : E) (b : ℝ) : 1 ≤ computable_list_tail ρ e b + computable_list_tail ρ (-e) (-b) := by
  rw [tail_sum_additive_cone_pairing_decomposition h ρ, h.symmetric_join_eq_U_K ρ, rel_U_zero_join_K_eq_one h ρ, ENNReal.toReal_add ENNReal.one_ne_top
    (ne_top_of_le_ne_top (rel_finite h ρ e b 0) (ρ.M.rel_mono_left_modular_lattice_metric_3 inf_le_left _)),
    ENNReal.toReal_one]
  exact le_add_of_nonneg_right ENNReal.toReal_nonneg

theorem shifted_sum_le_one (e : E) {b b' : ℝ} (hb : b' < b) : computable_list_tail ρ e b + computable_list_tail ρ (-e) (-b') ≤ 1 := by
  have hi : ρ.index_var e b ⟨0, 0⟩ ⊓ ρ.index_var (-e) (-b') ⟨0, 0⟩ ≤ ρ.K ⟨0, 0⟩ := by
    simpa using h.inf_sup_opposite_le_K_zero ρ e hb (fun _ : Unit => ⟨0, 0⟩) fun _ : Unit => ⟨0, 0⟩
  rw [tail_sum_additive_cone_pairing_decomposition h ρ, ρ.M.rel_zero_of_le hi, add_zero]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one ((ρ.M.rel_mono_left_modular_lattice_metric_3 (sup_le
    (fiber_count_zero_upper_bound ρ e b 0) (fiber_count_zero_upper_bound ρ _ _ 0)) _).trans_eq (rel_U_zero_join_K_eq_one h ρ) |>.trans
    ENNReal.ofReal_one.ge)

theorem one_minus_le_exp (e : E) (b : ℝ) : 1 - computable_list_tail ρ e b ≤ Real.exp (‖e‖ ^ 2 / 2) * Real.exp b := by
  have := partial_sum_bounded_by_C h ρ (-e) (-b)
  rw [norm_neg, neg_neg] at this
  linarith [symmetric_lower_bound h ρ e b]

variable {ρ} (W : parameter_conditions ρ)

theorem sub_unit_eq_one_gaussian_measure_step_approximation : lift_sum_formula (W.N.Sub Unit) = 1 := by
  simp [sub_val_eq_rel_toReal W le_sup_right, rel_U_zero_join_K_eq_one h ρ]

omit h in
theorem read_unit_val_equals (e : E) (b : ℝ) : val (W.read Unit (ρ.index_var e b ⟨0, 0⟩)) = computable_list_tail ρ e b :=
  read_val_eq_rel_toReal W (lower_bound_K ρ e b _) (fiber_count_zero_upper_bound ρ e b 0)

omit h in
private theorem read_unit_antitone_in_b (e : E) : Antitone fun b => W.read Unit (ρ.index_var e b ⟨0, 0⟩) :=
  fun _ _ hb => (W.read Unit).mono (antitone_bc ρ e le_rfl hb)

private theorem read_unit_iInf_below (e : E) (b : ℝ) :
    W.read Unit (ρ.index_var e b ⟨0, 0⟩) = ⨅ b' ∈ Iio b, W.read Unit (ρ.index_var e b' ⟨0, 0⟩) := by
  refine le_antisymm (le_iInf₂ fun b' hb' => read_unit_antitone_in_b W e hb'.le) ?_
  obtain ⟨S, hS, hS', h_dvd_div⟩ := W.surj Unit (⨅ b' ∈ Iio b, W.read Unit (ρ.index_var e b' ⟨0, 0⟩))
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_unit_eq_id] at hS hS'
  rw [← h_dvd_div]
  refine (W.read Unit).mono ((ρ.glb_of_strictly_smaller_b h.integral_scaling_preserves_relation _ _ _ b).2 ?_)
  rintro _ ⟨b', hb', rfl⟩
  exact read_order_reflects W hS hS' (lower_bound_K ρ e b' _) (fiber_count_zero_upper_bound ρ e b' 0)
    (h_dvd_div.trans_le (iInf₂_le b' hb'))

private theorem read_unit_sup_is_top_gaussian_measure_step_approximation_3 (e : E) : ⨆ b, W.read Unit (ρ.index_var e b ⟨0, 0⟩) = ⊤ := by
  refine valued_complete_lattice.val_ge_bound_implies_top (le_of_forall_pos_le_add fun ε hε => ?_)
  have h1 := one_minus_le_exp h ρ e (Real.log ε - ‖e‖ ^ 2 / 2)
  rw [← Real.exp_add, add_sub_cancel, Real.exp_log hε] at h1
  have := (read_unit_val_equals W e (Real.log ε - ‖e‖ ^ 2 / 2)).symm.trans_le
    (valued_lattice.val_monotone_modular_lattice_metric_4 (le_iSup (fun b => W.read Unit (ρ.index_var e b ⟨0, 0⟩)) _))
  rw [sub_unit_eq_one_gaussian_measure_step_approximation h]
  linarith

private theorem read_unit_iInf_is_bot_gaussian_measure_step_approximation_3 (e : E) : ⨅ b, W.read Unit (ρ.index_var e b ⟨0, 0⟩) = ⊥ := by
  refine valued_complete_lattice.val_nonpos_implies_bot_valued_lattice_interval_properties_3 (le_of_forall_pos_le_add fun ε hε => ?_)
  have h1 := partial_sum_bounded_by_C h ρ e (‖e‖ ^ 2 / 2 - Real.log ε)
  rw [neg_sub, ← Real.exp_add, add_sub_cancel, Real.exp_log hε] at h1
  have := (valued_lattice.val_monotone_modular_lattice_metric_4 (iInf_le (fun b => W.read Unit (ρ.index_var e b ⟨0, 0⟩))
    (‖e‖ ^ 2 / 2 - Real.log ε))).trans_eq (read_unit_val_equals W e _)
  linarith

omit h in
private theorem integrable_t_times_exp_neg (C : ℝ) :
    IntegrableOn (fun a : ℝ => a * (C * Real.exp (-a))) (Ioi 0) := by
  refine IntegrableOn.congr_fun ((Real.GammaIntegral_convergent two_pos).const_mul C)
    (fun a _ => ?_) measurableSet_Ioi
  simp only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  ring

private theorem integrable_a_times (e : E) : IntegrableOn (fun a => a * computable_list_tail ρ e a) (Ioi 0) := by
  refine Integrable.mono' (integrable_t_times_exp_neg (Real.exp (‖e‖ ^ 2 / 2)))
    (measurable_id.mul (antitone_in_e_gaussian_measure_step_approximation h ρ e).measurable).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
  have ha' : 0 ≤ a := le_of_lt ha
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha' (nonneg_gaussian_measure_step_approximation ρ e a))]
  exact mul_le_mul_of_nonneg_left (partial_sum_bounded_by_C h ρ e a) ha'

private theorem integrable_a_times_one_minus (e : E) : IntegrableOn (fun a => a * (1 - computable_list_tail ρ e a)) (Iio 0) := by
  refine Integrable.mono' (IntegrableOn.comp_neg_Iio (c := 0)
    (by simpa using integrable_t_times_exp_neg (Real.exp (‖e‖ ^ 2 / 2))))
    (measurable_id.mul (measurable_const.sub (antitone_in_e_gaussian_measure_step_approximation h ρ e).measurable)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Iio] with a ha
  have ha' : a ≤ 0 := le_of_lt ha
  rw [Real.norm_eq_abs, abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg ha'
    (sub_nonneg.2 (le_one_gaussian_measure_step_approximation h ρ e a))), neg_neg, ← neg_mul]
  exact mul_le_mul_of_nonneg_left (one_minus_le_exp h ρ e a) (neg_nonneg.2 ha')

theorem read_unit_is_measurable_or_integrable (e : E) : step_function_props fun b => W.read Unit (ρ.index_var e b ⟨0, 0⟩) := by
  exact ⟨read_unit_antitone_in_b W e, read_unit_iInf_below h W e, read_unit_sup_is_top_gaussian_measure_step_approximation_3 h W e, read_unit_iInf_is_bot_gaussian_measure_step_approximation_3 h W e,
    by simp only [read_unit_val_equals W]; exact integrable_a_times h e,
    by simp only [read_unit_val_equals W, sub_unit_eq_one_gaussian_measure_step_approximation h W]; exact integrable_a_times_one_minus h e⟩

def threshold_time (e : E) : step_function_structure_entropy_decomposition_determinant (W.N.Sub Unit) := step_function_structure_entropy_decomposition_determinant.of_exists_and_bound _ (read_unit_is_measurable_or_integrable h W e)

theorem step_equals_read (e : E) (b : ℝ) : (threshold_time h W e).step b = W.read Unit (ρ.index_var e b ⟨0, 0⟩) := rfl

theorem real_on_Ici_equals (e : E) (b : ℝ) : (threshold_time h W e).measure_m_equals_opaque_constant.real (Ici b) = computable_list_tail ρ e b :=
  (step_function_structure_entropy_decomposition_determinant.real_icI_eq_val_step _ b).trans (read_unit_val_equals W e b)

instance (e : E) : IsProbabilityMeasure (threshold_time h W e).measure_m_equals_opaque_constant :=
  isProbabilityMeasure_iff_real.2 (by rw [step_function_structure_entropy_decomposition_determinant.marginal_total_mass, sub_unit_eq_one_gaussian_measure_step_approximation h])

instance (ξ η : E) : IsProbabilityMeasure (step_function_structure_entropy_decomposition_determinant.joint_step_measure (threshold_time h W ξ) (threshold_time h W η)) :=
  isProbabilityMeasure_iff_real.2 (by rw [step_function_structure_entropy_decomposition_determinant.product_measure_real_univ_eq_base, sub_unit_eq_one_gaussian_measure_step_approximation h])

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.gaussian_measure_step_approximation
