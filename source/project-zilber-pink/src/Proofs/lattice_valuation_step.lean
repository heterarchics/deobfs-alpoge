module

public import Proofs.step_coupling_integral_bounds

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.dual_step_coupling_integrals
open normed_smul_metric_space
variable {L : Type*} [valued_complete_lattice L]

private theorem val_monotone_dual_step_coupling_integrals {M : Type*} [Lattice M] [valued_lattice M] {a b : M} (h : a ≤ b) : val a ≤ val b :=
  valued_lattice.strict.monotone h

section h_section_33
variable {L' : Type*} [valued_complete_lattice L'] (f : L →o L') (boolean_component_weight : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)

include boolean_component_weight in
private theorem f_bounded_by_threshold (S : L) (y : step_function_structure_entropy_decomposition_determinant L) (b : ℝ) :
    val (S ⊓ y.step b) - (if b ≤ 0 then val S else 0) ≤
    val (f S ⊓ f (y.step b)) - if b ≤ 0 then val (f S) else 0 := by
  have := val_monotone_dual_step_coupling_integrals (le_inf (f.mono inf_le_left) (f.mono inf_le_right) : f (S ⊓ y.step b) ≤ _)
  split_ifs <;> linarith [boolean_component_weight S, boolean_component_weight (S ⊓ y.step b)]

private theorem map_preserves_mean (y : step_function_structure_entropy_decomposition_determinant L) : (map_step_function f boolean_component_weight ht y).step_mean = y.step_mean := by
  have htop : val (⊤ : L') = val (⊤ : L) := by rw [← ht, boolean_component_weight]
  rw [← eval_top_equals_norm, ← eval_top_equals_norm, inner_product_step_of_set, inner_product_step_of_set]
  simp only [map_step_eq_apply, top_inf_eq, boolean_component_weight, htop]

private theorem distance_step_inequality (x y : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) :
    fin_sum_inclusion (lift_equiv (x.step a)) y - (if a ≤ 0 then y.step_mean else 0) ≤
    fin_sum_inclusion (lift_equiv (f (x.step a))) (map_step_function f boolean_component_weight ht y) - if a ≤ 0 then (map_step_function f boolean_component_weight ht y).step_mean else 0 := by
  have : fin_sum_inclusion (lift_equiv (x.step a)) y ≤ fin_sum_inclusion (lift_equiv (f (x.step a))) (map_step_function f boolean_component_weight ht y) := by
    rw [inner_product_step_of_set, inner_product_step_of_set]
    refine integral_mono (lattice_meet_integrable _ _) (lattice_meet_integrable _ _) fun b => ?_
    exact f_bounded_by_threshold f boolean_component_weight _ y b
  rw [map_preserves_mean]
  split_ifs <;> linarith

include boolean_component_weight in
private theorem val_meet_step_commutes (x : step_function_structure_entropy_decomposition_determinant L) (a b : ℝ) :
    val (f (x.step a) ⊓ f (x.step b)) = val (x.step a ⊓ x.step b) := by
  rcases le_total a b with h | h <;> simp [x.anti h, f.mono (x.anti h), boolean_component_weight]

theorem map_distance_and_norm_preserved (x y : step_function_structure_entropy_decomposition_determinant L) :
    fin_sum_inclusion x y ≤ fin_sum_inclusion (map_step_function f boolean_component_weight ht x) (map_step_function f boolean_component_weight ht y) ∧ p_adic_norm_formula (map_step_function f boolean_component_weight ht x) = p_adic_norm_formula x := by
  refine ⟨?_, ?_⟩
  · rw [pairing_integral_formula_orthogonal_pair_lattice_steps x y, pairing_integral_formula_orthogonal_pair_lattice_steps (map_step_function f boolean_component_weight ht x)]
    refine integral_mono (inner_product_step_integrable _ _) (inner_product_step_integrable _ _) fun a => ?_
    exact distance_step_inequality f boolean_component_weight ht x y a
  · have homogeneous_component_id : fin_sum_inclusion (map_step_function f boolean_component_weight ht x) (map_step_function f boolean_component_weight ht x) = fin_sum_inclusion x x := by
      rw [pairing_integral_formula_orthogonal_pair_lattice_steps, pairing_integral_formula_orthogonal_pair_lattice_steps x x]
      simp only [inner_product_step_of_set, map_step_eq_apply, map_preserves_mean, val_meet_step_commutes f boolean_component_weight x, boolean_component_weight]
    simpa [norm_sq_eq_sq_norm, norm_nonneg_normed_cone_structure_3] using homogeneous_component_id

private theorem val_inf_step_eq {S : L} {y : step_function_structure_entropy_decomposition_determinant L}
    (h : fin_sum_inclusion (lift_equiv (f S)) (map_step_function f boolean_component_weight ht y) ≤ fin_sum_inclusion (lift_equiv S) y) (b : ℝ) :
    val (S ⊓ y.step b) = val (f S ⊓ f (y.step b)) := by
  rw [inner_product_step_of_set, inner_product_step_of_set] at h
  have hae := integrable_ae_eq_of_integral_le (lattice_meet_integrable S y)
    (lattice_meet_integrable (f S) (map_step_function f boolean_component_weight ht y))
    (Eventually.of_forall fun b => f_bounded_by_threshold f boolean_component_weight S y b) h
  have ae_prod_measure : (fun b => val (S ⊓ y.step b)) =ᵐ[volume]
      fun b => val (f S ⊓ (map_step_function f boolean_component_weight ht y).step b) := by
    filter_upwards [hae] with c hc
    rw [boolean_component_weight] at hc
    split_ifs at hc <;> linarith
  exact ae_eq_of_left_continuous ae_prod_measure (val_meet_step_left_continuous S y b)
    (val_meet_step_left_continuous (f S) (map_step_function f boolean_component_weight ht y) b)

theorem norm_le_implies_eq {x y : step_function_structure_entropy_decomposition_determinant L} (h : fin_sum_inclusion (map_step_function f boolean_component_weight ht x) (map_step_function f boolean_component_weight ht y) ≤ fin_sum_inclusion x y) :
    joint_step_measure (map_step_function f boolean_component_weight ht x) (map_step_function f boolean_component_weight ht y) = joint_step_measure x y := by
  rw [pairing_integral_formula_orthogonal_pair_lattice_steps x y, pairing_integral_formula_orthogonal_pair_lattice_steps (map_step_function f boolean_component_weight ht x)] at h
  have hae := integrable_ae_eq_of_integral_le (inner_product_step_integrable x y) (inner_product_step_integrable _ _)
    (Eventually.of_forall fun a => by simpa only [map_step_eq_apply] using distance_step_inequality f boolean_component_weight ht x y a) h
  have ae_prod_measure : (fun a => fin_sum_inclusion (lift_equiv (x.step a)) y) =ᵐ[volume]
      fun a => fin_sum_inclusion (lift_equiv ((map_step_function f boolean_component_weight ht x).step a)) (map_step_function f boolean_component_weight ht y) := by
    filter_upwards [hae] with a ha
    rw [map_preserves_mean] at ha
    split_ifs at ha <;> linarith
  refine (joint_measure_uniqueness x y fun a b => ?_).symm
  rw [joint_cdf_quadrant_formula]
  exact (val_inf_step_eq f boolean_component_weight ht (ae_eq_of_left_continuous ae_prod_measure (inner_product_step_left_continuous x y a)
    (inner_product_step_left_continuous _ _ a)).ge b).symm

variable (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
include hi in
theorem range_characterization_dual_step_coupling_integrals : range (map_step_function f boolean_component_weight ht) = {y | ∀ a, y.step a ∈ range f} := by
  refine Set.ext fun y => ⟨fun ⟨x, hx⟩ a => ⟨x.step a, by rw [← hx, map_step_eq_apply]⟩, fun hy => ?_⟩
  choose g hg using hy
  have complex_sign_to_zmod2 : ∀ a, val (g a) = val (y.step a) := fun a => by rw [← hg, boolean_component_weight]
  have anti : Antitone g := fun a b hab => inf_eq_left.1 <| valued_lattice.antisymmetry_of_val inf_le_left
    (by rw [complex_sign_to_zmod2, ← boolean_component_weight (g b ⊓ g a), hi, hg, hg, inf_eq_left.2 (y.anti hab)])
  have top_val_eq : lift_sum_formula L = lift_sum_formula L' := by rw [lift_sum_formula, lift_sum_formula, ← ht, boolean_component_weight]
  refine ⟨step_function_structure_entropy_decomposition_determinant.of_exists_and_bound g ⟨anti, fun a => ?_, ?_, ?_, ?_, ?_⟩, step_function_structure_entropy_decomposition_determinant.ext (funext hg)⟩
  · refine valued_lattice.antisymmetry_of_val (le_iInf₂ fun b hb => anti hb.le) ?_
    rw [complex_sign_to_zmod2]
    exact ge_of_tendsto (step_val_left_continuous_dual_step_coupling_integrals y a)
      (eventually_nhdsWithin_of_forall fun b hb => complex_sign_to_zmod2 b ▸ val_monotone_dual_step_coupling_integrals (iInf₂_le b hb))
  · refine valued_complete_lattice.val_ge_diameter_eq_top (top_val_eq ▸ le_of_tendsto (step_neg_n_tends_to_total y) (.of_forall fun n => ?_))
    exact complex_sign_to_zmod2 (-n) ▸ val_monotone_dual_step_coupling_integrals (le_iSup g _)
  · have hlim := valued_complete_lattice.antitone_val_tendsto_iInf y.anti
    rw [y.bot, valued_complete_lattice.val_bot] at hlim
    exact valued_complete_lattice.nonpositive_implies_bot <|
      ge_of_tendsto hlim (.of_forall fun c => complex_sign_to_zmod2 c ▸ val_monotone_dual_step_coupling_integrals (iInf_le g c))
  · simpa only [complex_sign_to_zmod2] using y.h_integrable_on
  · simpa only [complex_sign_to_zmod2, top_val_eq] using y.h_integrable_4
end h_section_33

section section_name_9
variable {L' : Type*} [valued_complete_lattice L'] (f : L →o L') (C : ℝ)
  (boolean_component_weight : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ C * (val a - val b)) (ht : f ⊤ = ⊤) (hb : f ⊥ = ⊥)

include boolean_component_weight in
private theorem rel_monotone_map_le (S T : L) : valued_lattice.rel (f S) (f T) ≤ C * valued_lattice.rel S T := by
  unfold valued_lattice.rel
  linarith [val_monotone_dual_step_coupling_integrals (le_inf (f.mono inf_le_left) (f.mono inf_le_right) : f (S ⊓ T) ≤ _),
    boolean_component_weight S (S ⊓ T) inf_le_left]

private theorem ball_measure_lipschitz (x y : step_function_structure_entropy_decomposition_determinant L) {r : ℝ} (hr : 0 ≤ r) :
    cross_rel (lipschitz_map_step_function f C boolean_component_weight ht hb x) (lipschitz_map_step_function f C boolean_component_weight ht hb y) r ≤ C * cross_rel x y r := by
  unfold cross_rel
  rw [← integral_const_mul]
  exact integral_mono (step_function_structure_entropy_decomposition_determinant.integrable_rel_step _ _ r hr) ((step_function_structure_entropy_decomposition_determinant.integrable_rel_step x y r hr).const_mul C)
    fun a => rel_monotone_map_le f C boolean_component_weight (x.step a) (y.step (a - r))

theorem dist_lipschitz_sqrt (x y : step_function_structure_entropy_decomposition_determinant L) :
    dist (lipschitz_map_step_function f C boolean_component_weight ht hb x) (lipschitz_map_step_function f C boolean_component_weight ht hb y) ≤ √C * dist x y := by
  have hI0 : 0 ≤ ∫ r in Ioi (0:ℝ), (cross_rel x y r + cross_rel y x r) :=
    setIntegral_nonneg measurableSet_Ioi fun r _ =>
      add_nonneg (integral_nonneg fun _ => valued_lattice.rel_nonneg_modular_lattice_metric_3 _ _)
        (integral_nonneg fun _ => valued_lattice.rel_nonneg_modular_lattice_metric_3 _ _)
  rw [dist_eq_integral_sqrt, dist_eq_integral_sqrt, ← Real.sqrt_mul' C (by positivity), mul_left_comm C,
    ← integral_const_mul C]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (setIntegral_mono_on
    ((integrable_on _ _).add (integrable_on _ _))
    (((integrable_on x y).add (integrable_on y x)).const_mul C) measurableSet_Ioi
    fun r hr => ?_) zero_le_two)
  linarith [ball_measure_lipschitz f C boolean_component_weight ht hb x y hr.le, ball_measure_lipschitz f C boolean_component_weight ht hb y x hr.le]

end section_name_9

end entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.dual_step_coupling_integrals
