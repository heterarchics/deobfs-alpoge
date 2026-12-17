module

public import Proofs.height_function_configured
public import Proofs.character_integral_properties

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space valued_lattice
namespace matrix_step_filtration_foundations
namespace height_function_weighted_sum_integrability
variable {K : Type} [Field K] [Infinite K] {Λ : chain_threshold_structure K} {M : finite_strict_complete_distance.{0} K}
variable (N : Finset (OnePoint K)) (z : OnePoint K → M.F) {x y : type_c Λ M} {ε δ : ℝ}

def degree_function_def_height_function_weighted_sum_integrability (x : type_c Λ M) : ℝ := ∑ v ∈ N, type_c.congruence_bound v (z v) x - x.sup_value.toReal

theorem local_degree_bot_eq_zero (s : OnePoint K) (y : M.F) : type_c.congruence_bound s y (⊥ : type_c Λ M) = 0 := by
  rw [← type_c.unit_submodule_map_bot, type_c.lipschitz_extension_on_trivial_submodule, step_function_structure_entropy_decomposition_determinant.step_fun_bot_equals_zero, inner_zero_right_normed_cone_structure_2]
theorem local_degree_top_eq_value (s : OnePoint K) (y : M.F) : type_c.congruence_bound s y (⊤ : type_c Λ M) = y.step_mean := by
  rw [← type_c.unit_submodule_map_top, type_c.lipschitz_extension_on_trivial_submodule, step_function_structure_entropy_decomposition_determinant.inner_top_eq]
theorem degree_component_bot_eq_zero : type_c.sup_value (⊥ : type_c Λ M) = 0 := by rw [← type_c.unit_submodule_map_bot, type_c.norm_of_trivial_submodule]
theorem degree_component_top_eq_zero : type_c.sup_value (⊤ : type_c Λ M) = 0 := by rw [← type_c.unit_submodule_map_top, type_c.norm_of_trivial_submodule]
theorem degree_function_bot_eq_zero : degree_function_def_height_function_weighted_sum_integrability N z (⊥ : type_c Λ M) = 0 := by simp [degree_function_def_height_function_weighted_sum_integrability, local_degree_bot_eq_zero, degree_component_bot_eq_zero]
theorem degree_function_top_eq_sum : degree_function_def_height_function_weighted_sum_integrability N z (⊤ : type_c Λ M) = ∑ v ∈ N, (z v).step_mean := by simp [degree_function_def_height_function_weighted_sum_integrability, local_degree_top_eq_value, degree_component_top_eq_zero]

theorem gen_val_ne_infty (f : ℕ) (𝔟 : integral_element_structure M) (h : 𝔟.bdd_above_condition) : (type_c.gen Λ f 𝔟 h).sup_value ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (type_c.norm_of_generated_bounded f 𝔟 h)

theorem sup_inf_val_ne_infty (hx : x.sup_value ≠ ∞) (hy : y.sup_value ≠ ∞) : (x ⊔ y).sup_value ≠ ∞ ∧ (x ⊓ y).sup_value ≠ ∞ :=
  ENNReal.add_ne_top.1 (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hx, hy⟩) (type_c.norm_submodular_inequality_complete_lattice_valuation_rank_2 x y))

theorem le_gen (f : ℕ) {𝔟 : integral_element_structure M} (h : 𝔟.bdd_above_condition) : weighted_sum_def_height_function_weighted_sum_integrability Λ N z f 𝔟 ≤ degree_function_def_height_function_weighted_sum_integrability N z (type_c.gen Λ f 𝔟 h) := by
  simp only [weighted_sum_def_height_function_weighted_sum_integrability, degree_function_def_height_function_weighted_sum_integrability, type_c.lipschitz_extension_eval]
  exact sub_le_sub_left (ENNReal.toReal_le_of_le_ofReal (div_nonneg 𝔟.density_nonneg_filtration_winding_number_lattice (Λ.Q f).coe_nonneg)
    (type_c.norm_of_generated_bounded f 𝔟 h)) _

theorem sum_continuous (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : type_c Λ M, join_meet_val_diff x y ≤ δ → ∑ v ∈ N, type_c.congruence_bound v (z v) x ≤ ∑ v ∈ N, type_c.congruence_bound v (z v) y + ε := by
  have hC : 0 ≤ ∑ v ∈ N, norm_from_origin (z v) := Finset.sum_nonneg fun v _ => norm_nonneg_normed_cone_structure_2 _
  refine ⟨(ε / (∑ v ∈ N, norm_from_origin (z v) + 1)) ^ 2, by positivity, fun x y h => ?_⟩
  have h₁ : ∑ v ∈ N, (type_c.congruence_bound v (z v) x - type_c.congruence_bound v (z v) y) ≤ ∑ v ∈ N, norm_from_origin (z v) * √(join_meet_val_diff x y) :=
    Finset.sum_le_sum fun v _ => type_c.valuation_bound_extended v (z v) x y
  have h₂ : √(join_meet_val_diff x y) ≤ ε / (∑ v ∈ N, norm_from_origin (z v) + 1) := Real.sqrt_le_iff.2 ⟨by positivity, h⟩
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at h₁
  rw [le_div_iff₀ (by positivity)] at h₂
  nlinarith [Real.sqrt_nonneg (join_meet_val_diff x y)]

theorem toReal_approx_continuous (y : type_c Λ M) (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : type_c Λ M, x.sup_value ≠ ∞ → join_meet_val_diff x y ≤ δ → y.sup_value.toReal ≤ x.sup_value.toReal + ε := by
  by_contra! option_condition
  choose x fin of_target lt using fun n : ℕ => option_condition (1 / (n + 1)) Nat.one_div_pos_of_nat
  have le : y.sup_value ≤ ENNReal.ofReal (y.sup_value.toReal - ε) :=
    type_c.limit_bound x y _ (squeeze_zero (fun _ => symmetric_rel_nonneg _ _) of_target tendsto_one_div_add_atTop_nhds_zero_nat)
      fun n => (ENNReal.le_ofReal_iff_toReal_le (fin n) (by linarith [lt n, ENNReal.toReal_nonneg (a := (x n).sup_value)])).2
        (by linarith [lt n])
  have := ENNReal.toReal_le_of_le_ofReal (by linarith [lt 0, ENNReal.toReal_nonneg (a := (x 0).sup_value)]) le
  linarith

theorem continuous_height_function_weighted_sum_integrability (y : type_c Λ M) (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : type_c Λ M, x.sup_value ≠ ∞ → join_meet_val_diff x y ≤ δ → degree_function_def_height_function_weighted_sum_integrability N z x ≤ degree_function_def_height_function_weighted_sum_integrability N z y + ε := by
  obtain ⟨δ₁, h₁, con⟩ := sum_continuous (Λ := Λ) N z (half_pos hε)
  obtain ⟨δ₂, h₂, dg⟩ := toReal_approx_continuous y (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min h₁ h₂, fun x hx h => ?_⟩
  have := con x y (h.trans (min_le_left _ _))
  have := dg x hx (h.trans (min_le_right _ _))
  simp only [degree_function_def_height_function_weighted_sum_integrability]
  linarith

theorem gen_approximates_val_and_height (hx : x.sup_value ≠ ∞) (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ (𝔟 : integral_element_structure M) (h : 𝔟.bdd_above_condition),
    join_meet_val_diff (type_c.gen Λ f 𝔟 h) x ≤ ε ∧ 𝔟.sup_value / Λ.Q f ≤ x.sup_value.toReal + ε := by
  obtain ⟨f₀, -, 𝔟, of_target, main_theorem_assembly_3⟩ := x.approximation_by_integral_element_gaussian_theta_transformations hx hε 0
  refine eventually_atTop.2 ⟨f₀, Nat.le_induction
    ⟨𝔟, of_target.1, dist_comm_modular_lattice_metric_2 x _ ▸ (type_c.dist_le_iff_pointwise _ _ ε).2 of_target.2, main_theorem_assembly_3⟩ ?_⟩
  rintro f - ⟨𝔠, h, of_target, main_theorem_assembly_3⟩
  refine ⟨𝔠.pull Λ, (𝔠.pull_scales Λ).2.1.2 h, by rwa [type_c.gen_succ_pull_eq_gen_complete_lattice_valuation_rank_2], main_theorem_assembly_3.trans_eq' ?_⟩
  have hq : (Λ.q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Λ.q_pos.ne'
  rw [(𝔠.pull_scales Λ).2.2, Q_succ_recurrence, NNReal.coe_mul, NNReal.coe_natCast, mul_div_mul_left _ _ hq]

theorem gen_approximates (hx : x.sup_value ≠ ∞) (hε : 0 < ε) (hδ : 0 < δ) : ∀ᶠ f in atTop, ∃ (𝔟 : integral_element_structure M) (h : 𝔟.bdd_above_condition),
    join_meet_val_diff (type_c.gen Λ f 𝔟 h) x ≤ δ ∧ degree_function_def_height_function_weighted_sum_integrability N z x ≤ weighted_sum_def_height_function_weighted_sum_integrability Λ N z f 𝔟 + ε := by
  obtain ⟨δ₁, h₁, con⟩ := sum_continuous (Λ := Λ) N z (half_pos hε)
  filter_upwards [gen_approximates_val_and_height hx (lt_min (lt_min hδ h₁) (half_pos hε))] with f ⟨𝔟, h, of_target, main_theorem_assembly_3⟩
  refine ⟨𝔟, h, of_target.trans ((min_le_left _ _).trans (min_le_left _ _)), ?_⟩
  have := con x _ (dist_comm_modular_lattice_metric_2 x _ ▸ of_target.trans ((min_le_left _ _).trans (min_le_right _ _)))
  simp only [type_c.lipschitz_extension_eval] at this
  simp only [degree_function_def_height_function_weighted_sum_integrability, weighted_sum_def_height_function_weighted_sum_integrability]
  linarith [min_le_right (min δ δ₁) (ε / 2)]

section Bounded
variable {z} {R : ℝ} (hz : ∀ v, (z v).bounded_support_step R)
include hz

theorem submodular_height_function_weighted_sum_integrability (hx : x.sup_value ≠ ∞) (hy : y.sup_value ≠ ∞) :
    degree_function_def_height_function_weighted_sum_integrability N z x + degree_function_def_height_function_weighted_sum_integrability N z y ≤ degree_function_def_height_function_weighted_sum_integrability N z (x ⊔ y) + degree_function_def_height_function_weighted_sum_integrability N z (x ⊓ y) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε' : 0 < ε / 4 := by positivity
  obtain ⟨δ₁, h₁, sup⟩ := continuous_height_function_weighted_sum_integrability N z (x ⊔ y) hε'
  obtain ⟨δ₂, h₂, inf⟩ := continuous_height_function_weighted_sum_integrability N z (x ⊓ y) hε'
  have hδ := half_pos (lt_min h₁ h₂)
  obtain ⟨f, ⟨𝔟, h, of_target, low⟩, approx_extension, h', valuation_inequality_via_constant_substitution, ring_hom_vanishing_coefficient⟩ :=
    ((gen_approximates N z hx hε' hδ).and (gen_approximates N z hy hε' hδ)).exists
  have realized_L_lipschitz := val_pair_four_element_ineq (type_c.gen Λ f 𝔟 h) x (type_c.gen Λ f approx_extension h') y
  rw [← type_c.gen_sup_distributes, ← type_c.gen_inf_distributes] at realized_L_lipschitz
  have := sup _ (gen_val_ne_infty f _ (h.merge_two_families h'))
    (by linarith [min_le_left δ₁ δ₂, symmetric_rel_nonneg (type_c.gen Λ f _ (h.combine_x h')) (x ⊓ y)])
  have := inf _ (gen_val_ne_infty f _ (h.combine_x h'))
    (by linarith [min_le_right δ₁ δ₂, symmetric_rel_nonneg (type_c.gen Λ f _ (h.merge_two_families h')) (x ⊔ y)])
  linarith [weighted_sum_submodular Λ (N := N) hz f h h', le_gen (Λ := Λ) N z f (h.merge_two_families h'),
    le_gen (Λ := Λ) N z f (h.combine_x h')]

theorem monotone_under_map_height_function_weighted_sum_integrability_2 {M' : finite_strict_complete_distance.{0} K} (d : finite_strict_complete_distance.submodule_morphism M M') (hx : x.sup_value ≠ ∞) :
    degree_function_def_height_function_weighted_sum_integrability N z x ≤ degree_function_def_height_function_weighted_sum_integrability N (fun v => d.to_module_map (z v)) (type_c.map_gen_x d x) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, projection_image_open_perturbation⟩ := continuous_height_function_weighted_sum_integrability N (fun v => d.to_module_map (z v)) (type_c.map_gen_x d x) (half_pos hε)
  obtain ⟨f, 𝔟, h, of_target, low⟩ := (gen_approximates N z hx (half_pos hε) hδ).exists
  have realized_L_lipschitz := sub_map_distance_le (type_c.map_gen_x (Λ := Λ) d).monotone (type_c.chosen_map_preserves_val d) (type_c.gen Λ f 𝔟 h) x
  rw [type_c.chosen_map_commutes_with_gen] at realized_L_lipschitz
  linarith [projection_image_open_perturbation _ (gen_val_ne_infty f _ _) (realized_L_lipschitz.trans of_target), weighted_sum_monotone_under_embedding Λ (N := N) d hz f h,
    le_gen (Λ := Λ) N (fun v => d.to_module_map (z v)) f (𝔟.dilation_properties d h).1]
end Bounded

theorem evaluation_meets_submodule (s : OnePoint K) (y : M.F) (x : type_c Λ M) : transcendental_extension_transcendental_valuation_approximation_2.congruence_bound s y (step_function_structure_entropy_decomposition_determinant.ite_one_zero x) = type_c.congruence_bound s y x :=
  step_function_structure_entropy_decomposition_determinant.integral_of_bottom_zero_eq_eval (local_degree_bot_eq_zero s y) x

theorem continuous_in_y (s : OnePoint K) (x : type_c Λ M) : Continuous fun y : M.F => type_c.congruence_bound s y x := by
  refine (LipschitzWith.of_le_add_mul' (norm_from_origin (step_function_structure_entropy_decomposition_determinant.ite_one_zero x)) fun y y' => ?_).continuous
  have := transcendental_extension_transcendental_valuation_approximation_2.difference_bound_sqrt (step_function_structure_entropy_decomposition_determinant.ite_one_zero x) s y y'
  rw [evaluation_meets_submodule, evaluation_meets_submodule] at this
  linarith

theorem tendsto_atTop_height_function_weighted_sum_integrability (x : type_c Λ M) :
    Tendsto (fun A : ℝ≥0 => degree_function_def_height_function_weighted_sum_integrability N (fun v => (z v).truncate_step A) x) atTop (𝓝 (degree_function_def_height_function_weighted_sum_integrability N z x)) :=
  (tendsto_finsetSum N fun v _ => ((continuous_in_y v x).tendsto _).comp (z v).truncation_tendsto_self).sub_const _

theorem submodular_v2 (hx : x.sup_value ≠ ∞) (hy : y.sup_value ≠ ∞) :
    degree_function_def_height_function_weighted_sum_integrability N z x + degree_function_def_height_function_weighted_sum_integrability N z y ≤ degree_function_def_height_function_weighted_sum_integrability N z (x ⊔ y) + degree_function_def_height_function_weighted_sum_integrability N z (x ⊓ y) :=
  le_of_tendsto_of_tendsto' ((tendsto_atTop_height_function_weighted_sum_integrability N z x).add (tendsto_atTop_height_function_weighted_sum_integrability N z y))
    ((tendsto_atTop_height_function_weighted_sum_integrability N z _).add (tendsto_atTop_height_function_weighted_sum_integrability N z _))
    fun A => submodular_height_function_weighted_sum_integrability N (fun v => (z v).truncation_has_bounded_support A) hx hy

theorem monotone_under_map_v2 {M' : finite_strict_complete_distance.{0} K} (d : finite_strict_complete_distance.submodule_morphism M M') (hx : x.sup_value ≠ ∞) :
    degree_function_def_height_function_weighted_sum_integrability N z x ≤ degree_function_def_height_function_weighted_sum_integrability N (fun v => d.to_module_map (z v)) (type_c.map_gen_x d x) := by
  refine le_of_tendsto_of_tendsto' (tendsto_atTop_height_function_weighted_sum_integrability N z x) (tendsto_atTop_height_function_weighted_sum_integrability N _ _) fun A => ?_
  simpa only [finite_strict_complete_distance.submodule_morphism.to_module_map, step_function_structure_entropy_decomposition_determinant.map_commutes_with_orthogonal_pair_lattice_steps_4] using
    monotone_under_map_height_function_weighted_sum_integrability_2 N (fun v => (z v).truncation_has_bounded_support A) d hx

end height_function_weighted_sum_integrability
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
