module
public import Proofs.one_point_height_construction
public import Proofs.step_integral_lattice

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space valued_lattice
namespace matrix_step_filtration_foundations
namespace height_function_weighted_sum_integrability
variable {K : Type} [Field K] [Infinite K] {Λ : chain_threshold_structure K} {M : finite_strict_complete_distance.{0} K}
variable (N : Finset (OnePoint K)) (z : OnePoint K → M.F) {x y : transfer_structure_embedding_tower_proportionality Λ M} {ε δ : ℝ}

def degree_function_def_height_function_weighted_sum_integrability (x : transfer_structure_embedding_tower_proportionality Λ M) : ℝ := ∑ v ∈ N, transfer_structure_embedding_tower_proportionality.derivation_image v (z v) x - x.digit_weighted_with_piecewise_gamma.toReal

theorem local_degree_bot_eq_zero (s : OnePoint K) (y : M.F) : transfer_structure_embedding_tower_proportionality.derivation_image s y (⊥ : transfer_structure_embedding_tower_proportionality Λ M) = 0 := by
  rw [← transfer_structure_embedding_tower_proportionality.map_sub_bot_eq_bot, transfer_structure_embedding_tower_proportionality.eval_eq_integral_on_sub, step_function_structure_entropy_decomposition_determinant.step_bot_eq_zero, zero_cone_shift_subtraction_properties]
theorem local_degree_top_eq_value (s : OnePoint K) (y : M.F) : transfer_structure_embedding_tower_proportionality.derivation_image s y (⊤ : transfer_structure_embedding_tower_proportionality Λ M) = y.step_mean := by
  rw [← transfer_structure_embedding_tower_proportionality.map_sub_top_eq_top, transfer_structure_embedding_tower_proportionality.eval_eq_integral_on_sub, step_function_structure_entropy_decomposition_determinant.eval_top_equals_norm]
theorem bottom_generator_is_zero : transfer_structure_embedding_tower_proportionality.digit_weighted_with_piecewise_gamma (⊥ : transfer_structure_embedding_tower_proportionality Λ M) = 0 := by rw [← transfer_structure_embedding_tower_proportionality.map_sub_bot_eq_bot]; exact transfer_structure_embedding_tower_proportionality.degree_zero_membership _
theorem top_generator_is_zero : transfer_structure_embedding_tower_proportionality.digit_weighted_with_piecewise_gamma (⊤ : transfer_structure_embedding_tower_proportionality Λ M) = 0 := by rw [← transfer_structure_embedding_tower_proportionality.map_sub_top_eq_top]; exact transfer_structure_embedding_tower_proportionality.degree_zero_membership _
theorem degree_function_bot_eq_zero : degree_function_def_height_function_weighted_sum_integrability N z (⊥ : transfer_structure_embedding_tower_proportionality Λ M) = 0 := by simp [degree_function_def_height_function_weighted_sum_integrability, local_degree_bot_eq_zero, bottom_generator_is_zero]
theorem degree_function_top_eq_sum : degree_function_def_height_function_weighted_sum_integrability N z (⊤ : transfer_structure_embedding_tower_proportionality Λ M) = ∑ v ∈ N, (z v).step_mean := by simp [degree_function_def_height_function_weighted_sum_integrability, local_degree_top_eq_value, top_generator_is_zero]

theorem gen_val_ne_infty (f : ℕ) (𝔟 : integral_element_structure M) (h : 𝔟.bdd_above_condition) : (transfer_structure_embedding_tower_proportionality.gen Λ f 𝔟 h).digit_weighted_with_piecewise_gamma ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (transfer_structure_embedding_tower_proportionality.norm_of_generator_bound f 𝔟 h)

theorem sup_inf_val_ne_infty (hx : x.digit_weighted_with_piecewise_gamma ≠ ∞) (hy : y.digit_weighted_with_piecewise_gamma ≠ ∞) : (x ⊔ y).digit_weighted_with_piecewise_gamma ≠ ∞ ∧ (x ⊓ y).digit_weighted_with_piecewise_gamma ≠ ∞ :=
  ENNReal.add_ne_top.1 (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hx, hy⟩) (transfer_structure_embedding_tower_proportionality.norm_submodular_inequality_complete_lattice_valuation_rank_3 x y))

theorem basis_bound_by_generated_element (f : ℕ) {𝔟 : integral_element_structure M} (h : 𝔟.bdd_above_condition) : normalized_degree Λ N z f 𝔟 ≤ degree_function_def_height_function_weighted_sum_integrability N z (transfer_structure_embedding_tower_proportionality.gen Λ f 𝔟 h) := by
  simp only [normalized_degree, degree_function_def_height_function_weighted_sum_integrability, transfer_structure_embedding_tower_proportionality.evaluation_agrees_on_generators]
  linarith [ENNReal.toReal_le_of_le_ofReal (div_nonneg 𝔟.digit_extraction_is_nonnegative (Λ.Q f).coe_nonneg)
    (transfer_structure_embedding_tower_proportionality.norm_of_generator_bound (Λ := Λ) f 𝔟 h)]

theorem continuity_approximate_inequality (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : transfer_structure_embedding_tower_proportionality Λ M, D1_lt_d x y ≤ δ → ∑ v ∈ N, transfer_structure_embedding_tower_proportionality.derivation_image v (z v) x ≤ ∑ v ∈ N, transfer_structure_embedding_tower_proportionality.derivation_image v (z v) y + ε := by
  set S := ∑ v ∈ N, p_adic_norm_formula (z v)
  have hS : 0 ≤ S := Finset.sum_nonneg fun v _ => norm_nonneg_normed_cone_structure_3 _
  refine ⟨(ε / (S + 1)) ^ 2, by positivity, fun x y hxy => ?_⟩
  have hr : √(D1_lt_d x y) ≤ ε / (S + 1) := (Real.sqrt_le_sqrt hxy).trans_eq
      (Real.sqrt_sq (by positivity))
  have key := Finset.sum_le_sum fun v (_ : v ∈ N) =>
    (transfer_structure_embedding_tower_proportionality.quotient_distance_bound v (z v) x y).trans (mul_le_mul_of_nonneg_left hr (norm_nonneg_normed_cone_structure_3 _))
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, mul_div_assoc', le_div_iff₀ (by positivity)] at key
  nlinarith

theorem height_upper_bound_near_point (y : transfer_structure_embedding_tower_proportionality Λ M) (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : transfer_structure_embedding_tower_proportionality Λ M, x.digit_weighted_with_piecewise_gamma ≠ ∞ → D1_lt_d x y ≤ δ → y.digit_weighted_with_piecewise_gamma.toReal ≤ x.digit_weighted_with_piecewise_gamma.toReal + ε := by
  by_contra hno
  push Not at hno
  choose u hu using fun n : ℕ => hno (1 / (n + 1)) Nat.one_div_pos_of_nat
  have pos : 0 ≤ y.digit_weighted_with_piecewise_gamma.toReal - ε := by linarith [(hu 0).2.2, ENNReal.toReal_nonneg (a := (u 0).digit_weighted_with_piecewise_gamma)]
  have hle := transfer_structure_embedding_tower_proportionality.volume_le_of_limit u y (ENNReal.ofReal (y.digit_weighted_with_piecewise_gamma.toReal - ε))
    (squeeze_zero (fun n => dist_nonneg_modular_lattice_metric _ _) (fun n => (hu n).2.1)
      tendsto_one_div_add_atTop_nhds_zero_nat) fun n => by
    rw [← ENNReal.ofReal_toReal (hu n).1]
    exact ENNReal.ofReal_le_ofReal (by linarith [(hu n).2.2])
  linarith [ENNReal.toReal_le_of_le_ofReal pos hle]

theorem height_function_upper_semi_continuity (y : transfer_structure_embedding_tower_proportionality Λ M) (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : transfer_structure_embedding_tower_proportionality Λ M, x.digit_weighted_with_piecewise_gamma ≠ ∞ → D1_lt_d x y ≤ δ → degree_function_def_height_function_weighted_sum_integrability N z x ≤ degree_function_def_height_function_weighted_sum_integrability N z y + ε := by
  obtain ⟨δ₁, h₁, H₁⟩ := continuity_approximate_inequality N z (half_pos hε)
  obtain ⟨δ₂, h₂, H₂⟩ := height_upper_bound_near_point y (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min h₁ h₂, fun x hx hxy => ?_⟩
  simp only [degree_function_def_height_function_weighted_sum_integrability]
  linarith [H₁ x y (hxy.trans (min_le_left _ _)), H₂ x hx (hxy.trans (min_le_right _ _))]

private theorem zmod_lift_decomposition (f n : ℕ) (𝔟 : integral_element_structure M) (h : 𝔟.bdd_above_condition) : ∃ (𝔠 : integral_element_structure M) (hc : 𝔠.bdd_above_condition),
    transfer_structure_embedding_tower_proportionality.gen Λ (f + n) 𝔠 hc = transfer_structure_embedding_tower_proportionality.gen Λ f 𝔟 h ∧ 𝔠.digit_weighted_with_piecewise_gamma / Λ.Q (f + n) = 𝔟.digit_weighted_with_piecewise_gamma / Λ.Q f := by
  induction n with
  | zero => exact ⟨𝔟, h, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨𝔠, hc, e, d⟩ := ih
    refine ⟨𝔠.pull Λ, (𝔠.pull_scales_by_q Λ).2.1.2 hc, (transfer_structure_embedding_tower_proportionality.gen_succ_pull_eq_gen_complete_lattice_valuation_rank_3 (f + n) hc).trans e, ?_⟩
    rw [← d, (𝔠.pull_scales_by_q Λ).2.2, ← add_assoc, q_succ_eq_q_mul_qf, NNReal.coe_mul, NNReal.coe_natCast,
      mul_div_mul_left _ _ (Nat.cast_ne_zero.2 Λ.q_pos.ne')]

theorem eventually_close_generator_exists (hx : x.digit_weighted_with_piecewise_gamma ≠ ∞) (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ (𝔟 : integral_element_structure M) (h : 𝔟.bdd_above_condition),
    D1_lt_d (transfer_structure_embedding_tower_proportionality.gen Λ f 𝔟 h) x ≤ ε ∧ 𝔟.digit_weighted_with_piecewise_gamma / Λ.Q f ≤ x.digit_weighted_with_piecewise_gamma.toReal + ε := by
  obtain ⟨f₀, -, 𝔟, ⟨h, Z_satisfies_relation⟩, hd⟩ := transfer_structure_embedding_tower_proportionality.approximation_by_reals x hx hε 0
  refine eventually_atTop.2 ⟨f₀, fun f hf => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hf
  obtain ⟨𝔠, hc, e, d⟩ := zmod_lift_decomposition f₀ n 𝔟 h
  refine ⟨𝔠, hc, ?_, d.le.trans hd⟩
  rw [e, dist_comm_modular_lattice_metric_3]
  exact (transfer_structure_embedding_tower_proportionality.sup_dist_char_pointwise _ _ _).2 Z_satisfies_relation

theorem eventually_generator_height_bound (hx : x.digit_weighted_with_piecewise_gamma ≠ ∞) (hε : 0 < ε) (hδ : 0 < δ) : ∀ᶠ f in atTop, ∃ (𝔟 : integral_element_structure M) (h : 𝔟.bdd_above_condition),
    D1_lt_d (transfer_structure_embedding_tower_proportionality.gen Λ f 𝔟 h) x ≤ δ ∧ degree_function_def_height_function_weighted_sum_integrability N z x ≤ normalized_degree Λ N z f 𝔟 + ε := by
  obtain ⟨η, hη, H⟩ := continuity_approximate_inequality N z (half_pos hε)
  have m := min_le_right δ (min η (ε / 2))
  filter_upwards [eventually_close_generator_exists hx (lt_min hδ (lt_min hη (half_pos hε)))] with f ⟨𝔟, h, Z_satisfies_relation, hd⟩
  refine ⟨𝔟, h, Z_satisfies_relation.trans (min_le_left _ _), ?_⟩
  have c := H x _ ((dist_comm_modular_lattice_metric_3 _ _).le.trans (Z_satisfies_relation.trans (m.trans (min_le_left _ _))))
  simp only [degree_function_def_height_function_weighted_sum_integrability, normalized_degree, transfer_structure_embedding_tower_proportionality.evaluation_agrees_on_generators] at c ⊢
  linarith [m.trans (min_le_right η (ε / 2))]

private theorem distance_nonincreasing_under_map {M' : finite_strict_complete_distance.{0} K} (d : finite_strict_complete_distance.chain_transfer_class M M') (a b : transfer_structure_embedding_tower_proportionality Λ M) :
    D1_lt_d (transfer_structure_embedding_tower_proportionality.map_gen_x d a) (transfer_structure_embedding_tower_proportionality.map_gen_x d b) ≤ D1_lt_d a b := by
  have h₁ := valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 ((transfer_structure_embedding_tower_proportionality.map_gen_x d).mono.le_map_sup a b)
  have h₂ := valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 ((transfer_structure_embedding_tower_proportionality.map_gen_x d).mono.map_inf_le a b)
  rw [transfer_structure_embedding_tower_proportionality.preserves_val_complete_lattice_valuation_rank] at h₁ h₂
  simp only [valued_lattice.D1_lt_d]
  linarith

section Bounded
variable {z} {R : ℝ} (hz : ∀ v, (z v).bounded_support_step R)
include hz

theorem height_function_submodularity (hx : x.digit_weighted_with_piecewise_gamma ≠ ∞) (hy : y.digit_weighted_with_piecewise_gamma ≠ ∞) :
    degree_function_def_height_function_weighted_sum_integrability N z x + degree_function_def_height_function_weighted_sum_integrability N z y ≤ degree_function_def_height_function_weighted_sum_integrability N z (x ⊔ y) + degree_function_def_height_function_weighted_sum_integrability N z (x ⊓ y) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h_eps_quarter_pos : 0 < ε / 4 := by positivity
  obtain ⟨δ₁, h₁, H₁⟩ := height_function_upper_semi_continuity N z (x ⊔ y) h_eps_quarter_pos
  obtain ⟨δ₂, h₂, H₂⟩ := height_function_upper_semi_continuity N z (x ⊓ y) h_eps_quarter_pos
  have hδ : 0 < min δ₁ δ₂ / 2 := by positivity
  obtain ⟨f, ⟨𝔞, ha, le_add_dup, derivation_of_cross_ratio_formula_derivation_elliptic_curve_identities⟩, ⟨𝔟, hb, nb, fourier_transform_sum_b_identity⟩⟩ :=
    ((eventually_generator_height_bound N z hx h_eps_quarter_pos hδ).and (eventually_generator_height_bound N z hy h_eps_quarter_pos hδ)).exists
  have j := transfer_structure_embedding_tower_proportionality.gen_preserves_join f ha hb ▸ basis_bound_by_generated_element (Λ := Λ) N z f (ha.min_add_x hb)
  have i := transfer_structure_embedding_tower_proportionality.gen_preserves_meet f ha hb ▸ basis_bound_by_generated_element (Λ := Λ) N z f (ha.good_map_inter hb)
  set a := transfer_structure_embedding_tower_proportionality.gen Λ f 𝔞 ha
  set b := transfer_structure_embedding_tower_proportionality.gen Λ f 𝔟 hb
  have Z_satisfies_relation := four_element_inequality a x b y
  have := dist_nonneg_modular_lattice_metric (a ⊔ b) (x ⊔ y)
  have := dist_nonneg_modular_lattice_metric (a ⊓ b) (x ⊓ y)
  have := min_le_left δ₁ δ₂
  have := min_le_right δ₁ δ₂
  have fab := sup_inf_val_ne_infty (gen_val_ne_infty (Λ := Λ) f 𝔞 ha) (gen_val_ne_infty (Λ := Λ) f 𝔟 hb)
  linarith [submodular_inequality_height_function_weighted_sum_integrability_3 Λ (N := N) hz f ha hb, H₁ _ fab.1 (by linarith),
    H₂ _ fab.2 (by linarith)]

theorem height_function_monotone_under_morphism {M' : finite_strict_complete_distance.{0} K} (d : finite_strict_complete_distance.chain_transfer_class M M') (hx : x.digit_weighted_with_piecewise_gamma ≠ ∞) :
    degree_function_def_height_function_weighted_sum_integrability N z x ≤ degree_function_def_height_function_weighted_sum_integrability N (fun v => d.to_module_map (z v)) (transfer_structure_embedding_tower_proportionality.map_gen_x d x) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, H⟩ := height_function_upper_semi_continuity N (fun v => d.to_module_map (z v)) (transfer_structure_embedding_tower_proportionality.map_gen_x d x) (half_pos hε)
  obtain ⟨f, 𝔟, h, Z_satisfies_relation, hd⟩ := (eventually_generator_height_bound N z hx (half_pos hε) hδ).exists
  have indicator_vec := monotone_under_morphism_height_function_weighted_sum_integrability_3 Λ (N := N) d hz f h
  have le := transfer_structure_embedding_tower_proportionality.chosen_map_commutes_with_gen d f h ▸
    basis_bound_by_generated_element (Λ := Λ) N (fun v => d.to_module_map (z v)) f (𝔟.restriction_properties d h).1
  linarith [H _ (ne_top_of_le_ne_top (gen_val_ne_infty f 𝔟 h) (transfer_structure_embedding_tower_proportionality.valuation_of_transform_le_original d _))
    ((distance_nonincreasing_under_map d _ _).trans Z_satisfies_relation)]
end Bounded

theorem eval_one_point_sub_mul_eq_val_inf (s : OnePoint K) (y : M.F) (x : transfer_structure_embedding_tower_proportionality Λ M) : martingale_type_via_monotone_linear_growth.derivation_image s y (step_function_structure_entropy_decomposition_determinant.lift_equiv x) = transfer_structure_embedding_tower_proportionality.derivation_image s y x :=
  step_function_structure_entropy_decomposition_determinant.step_integral_eq_f (local_degree_bot_eq_zero s y) x

theorem continuous_in_second_arg (s : OnePoint K) (x : transfer_structure_embedding_tower_proportionality Λ M) : Continuous fun y : M.F => transfer_structure_embedding_tower_proportionality.derivation_image s y x := by
  refine (LipschitzWith.of_le_add_mul' (p_adic_norm_formula (step_function_structure_entropy_decomposition_determinant.lift_equiv x : martingale_type_via_monotone_linear_growth Λ M)) fun y y' => ?_).continuous
  rw [← eval_one_point_sub_mul_eq_val_inf, ← eval_one_point_sub_mul_eq_val_inf]
  linarith [martingale_type_via_monotone_linear_growth.sup_norm_lipschitz_z (step_function_structure_entropy_decomposition_determinant.lift_equiv x) s y y']

theorem height_tendsto_at_top (x : transfer_structure_embedding_tower_proportionality Λ M) :
    Tendsto (fun A : ℝ≥0 => degree_function_def_height_function_weighted_sum_integrability N (fun v => (z v).is_rat_trunc A) x) atTop (𝓝 (degree_function_def_height_function_weighted_sum_integrability N z x)) := by
  simp only [degree_function_def_height_function_weighted_sum_integrability]
  exact (tendsto_finsetSum _ fun v _ => ((continuous_in_second_arg v x).tendsto (z v)).comp
      (step_function_structure_entropy_decomposition_determinant.scale_tendsto_identity (z v))).sub_const _

theorem height_submodularity_repeat (hx : x.digit_weighted_with_piecewise_gamma ≠ ∞) (hy : y.digit_weighted_with_piecewise_gamma ≠ ∞) :
    degree_function_def_height_function_weighted_sum_integrability N z x + degree_function_def_height_function_weighted_sum_integrability N z y ≤ degree_function_def_height_function_weighted_sum_integrability N z (x ⊔ y) + degree_function_def_height_function_weighted_sum_integrability N z (x ⊓ y) :=
  le_of_tendsto_of_tendsto' ((height_tendsto_at_top N z x).add (height_tendsto_at_top N z y))
    ((height_tendsto_at_top N z _).add (height_tendsto_at_top N z _))
    fun A => height_function_submodularity N (fun v => step_function_structure_entropy_decomposition_determinant.shift_preserves_orthogonal_pair_lattice_steps (z v) A) hx hy

theorem height_monotone_under_morphism_repeat {M' : finite_strict_complete_distance.{0} K} (d : finite_strict_complete_distance.chain_transfer_class M M') (hx : x.digit_weighted_with_piecewise_gamma ≠ ∞) :
    degree_function_def_height_function_weighted_sum_integrability N z x ≤ degree_function_def_height_function_weighted_sum_integrability N (fun v => d.to_module_map (z v)) (transfer_structure_embedding_tower_proportionality.map_gen_x d x) := by
  have clip (A : ℝ≥0) (y : M.F) : d.to_module_map (y.is_rat_trunc A) = (d.to_module_map y).is_rat_trunc A := step_function_structure_entropy_decomposition_determinant.f_commutes_with _ _ _ A y
  refine le_of_tendsto_of_tendsto' (height_tendsto_at_top N z x) ?_
    fun A => height_function_monotone_under_morphism N (fun v => step_function_structure_entropy_decomposition_determinant.shift_preserves_orthogonal_pair_lattice_steps (z v) A) d hx
  simpa only [clip] using height_tendsto_at_top N (fun v => d.to_module_map (z v)) (transfer_structure_embedding_tower_proportionality.map_gen_x d x)

end height_function_weighted_sum_integrability
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
