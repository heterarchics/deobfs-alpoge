import Proofs.conjugation_equivalence_preservation

set_option autoImplicit false

noncomputable section
namespace theta_series_lie_algebra.B
open Matrix Complex matrix_quadratic_form_bounds Filter Topology

variable {g r M : ℕ}

theorem norm_equality_via_permutation {ι : Type} [Fintype ι] (e : ι ≃ ι) {x y : ι → ℂ} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ i, ‖y (e i)‖ = a * ‖x i‖) : ‖y‖ = a * ‖x‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_) ?_
  · rw [← e.apply_symm_apply i, h]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x _) ha
  · rw [← Real.norm_of_nonneg ha, ← norm_smul]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg ha, ← h]
    exact norm_le_pi_norm y _

theorem log_lower_bound_theta_series_quadratic_forms {Y : ℝ} (hY : 2 ≤ Y) : 1 / 2 ≤ Real.log Y := by
  linarith [Real.log_le_log two_pos hY, Real.log_two_gt_d9]

theorem implicit_function_weighted_bound {a b Y t : ℝ} (ha : 0 < a) (hb : 0 < b) (hY : 2 ≤ Y) (h : a ≤ Y * (b * Real.exp (-t))) :
    t ≤ (1 + 2 * |Real.log b - Real.log a|) * Real.log Y := by
  have h1 := Real.log_le_log ha h
  rw [Real.log_mul (by linarith) (by positivity), Real.log_mul hb.ne' (Real.exp_ne_zero _), Real.log_exp] at h1
  nlinarith [le_abs_self (Real.log b - Real.log a),
    mul_le_mul_of_nonneg_left (log_lower_bound_theta_series_quadratic_forms hY) (abs_nonneg (Real.log b - Real.log a))]

def lie_submodule_congruence_data (𝒯 : Finset (Finset (separating_model_data g M))) (Y : ℝ) (x : coefficient_sum_type g r M → ℂ) : Prop :=
  (∃ U ∈ 𝒯, ‖x‖ ^ 4 ^ g ≤ Y * ‖∏ c ∈ U, x (none, c)‖) ∧ ∀ o, ‖x‖ ≤ Y * ‖fun c => x (o, c)‖

variable {c₀ Y : ℝ} {𝒯 : Finset (Finset (separating_model_data g M))}

theorem norm_comparison_transfer {x y : coefficient_sum_type g r M → ℂ} {a : ℝ} (ha : 0 ≤ a) (h1 : ‖y‖ = a * ‖x‖)
    (h2 : ∀ o, ‖fun c => y (o, c)‖ = a * ‖fun c => x (o, c)‖)
    (h3 : ∀ U ∈ 𝒯, ∃ U' ∈ 𝒯, ‖∏ c ∈ U', y (none, c)‖ = a ^ 4 ^ g * ‖∏ c ∈ U, x (none, c)‖) (h : lie_submodule_congruence_data 𝒯 Y x) :
    lie_submodule_congruence_data 𝒯 Y y := by
  obtain ⟨⟨U, hU, matrix_right_inverse⟩, matrix_left_inverse⟩ := h
  obtain ⟨U', hU', e⟩ := h3 U hU
  refine ⟨⟨U', hU', ?_⟩, fun o => ?_⟩
  · rw [h1, e, mul_pow, mul_left_comm]
    exact mul_le_mul_of_nonneg_left matrix_right_inverse (by positivity)
  · rw [h1, h2, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (matrix_left_inverse o) ha

theorem scalar_multiple_preserves_property_theta_series_quadratic_forms (hc : ∀ U ∈ 𝒯, U.card = 4 ^ g) (s : ℂ) {x : coefficient_sum_type g r M → ℂ} (h : lie_submodule_congruence_data 𝒯 Y x) : lie_submodule_congruence_data 𝒯 Y (s • x) :=
  norm_comparison_transfer (norm_nonneg s) (norm_smul _ _) (fun o => norm_smul s fun c => x (o, c)) (fun U hU => ⟨U, hU, by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, hc U hU, norm_mul, norm_pow]⟩) h

theorem compact_uniform_bound_theta_series_quadratic_forms {K : Set (coefficient_sum_type g r M → ℂ)} (hK : IsCompact K) (h : ∀ x ∈ K, bounded_prime_predicate 𝒯 x) :
    ∃ Y, 2 ≤ Y ∧ ∀ x ∈ K, lie_submodule_congruence_data 𝒯 Y x := by
  have mono : ∀ {Y Y' : ℝ} {x : coefficient_sum_type g r M → ℂ}, Y ≤ Y' → lie_submodule_congruence_data 𝒯 Y x → lie_submodule_congruence_data 𝒯 Y' x := fun l ⟨⟨U, hU, matrix_right_inverse⟩, matrix_left_inverse⟩ =>
    ⟨⟨U, hU, matrix_right_inverse.trans (mul_le_mul_of_nonneg_right l (norm_nonneg _))⟩,
      fun o => (matrix_left_inverse o).trans (mul_le_mul_of_nonneg_right l (norm_nonneg _))⟩
  refine hK.induction_on (p := fun S => ∃ Y, 2 ≤ Y ∧ ∀ x ∈ S, lie_submodule_congruence_data 𝒯 Y x) ⟨2, le_rfl, fun _ h => h.elim⟩
    (fun S S' l ⟨Y, h1, h2⟩ => ⟨Y, h1, fun x hx => h2 x (l hx)⟩)
    (fun S S' ⟨Y, h1, h2⟩ ⟨Y', _, h2'⟩ => ⟨max Y Y', le_max_of_le_left h1, fun x hx =>
      hx.elim (fun hx => mono (le_max_left _ _) (h2 x hx)) fun hx => mono (le_max_right _ _) (h2' x hx)⟩)
    fun x hx => ?_
  obtain ⟨⟨U, hU, matrix_right_inverse⟩, matrix_left_inverse⟩ := h x hx
  have ev : ∀ a b : ℝ, 0 < b → ∀ᶠ Y : ℝ in atTop, a < Y * b := fun a b hb =>
    (tendsto_id.atTop_mul_const hb).eventually_gt_atTop a
  obtain ⟨Y, one_le_y_x, y2, h_zero_set_cover⟩ := ((eventually_ge_atTop (2 : ℝ)).and ((ev (‖x‖ ^ 4 ^ g) _ (norm_pos_iff.2 matrix_right_inverse)).and
    (eventually_all.2 fun o => ev ‖x‖ ‖fun c => x (o, c)‖ (norm_pos_iff.2 (Function.ne_iff.2 (matrix_left_inverse o)))))).exists
  have e1 : ∀ᶠ y in 𝓝 x, ‖y‖ ^ 4 ^ g < Y * ‖∏ c ∈ U, y (none, c)‖ :=
    ContinuousAt.eventually_lt (continuous_norm.pow _).continuousAt
      (continuous_const.mul (continuous_finset_prod U fun c _ => continuous_apply (none, c)).norm).continuousAt y2
  have e2 : ∀ᶠ y in 𝓝 x, ∀ o, ‖y‖ < Y * ‖fun c => y (o, c)‖ := eventually_all.2 fun o =>
    ContinuousAt.eventually_lt continuous_norm.continuousAt
      (continuous_const.mul (continuous_pi fun c => continuous_apply (o, c)).norm).continuousAt (h_zero_set_cover o)
  exact ⟨_, mem_nhdsWithin_of_mem_nhds (e1.and e2), Y, one_le_y_x, fun y hy => ⟨⟨U, hU, hy.1.le⟩, fun o => (hy.2 o).le⟩⟩

namespace growth_data_sorting_network_permutation_bounds
variable (X : growth_data_sorting_network_permutation_bounds)
include X

theorem co_map_galois_invariance (hG : good_function_structure_probabilistic_independence_bounds g M c₀ 𝒯) {γ : multiplicative_submultiplicative (g + r)} (h : fixes_low_vectors γ) {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r)
    (hy : lie_submodule_congruence_data 𝒯 Y (co M T)) : lie_submodule_congruence_data 𝒯 Y (co M (multiplicative_action_instance γ.1 T)) := by
  have hM := hG.compatible_structure_canonical_family.1
  obtain ⟨e, he, H⟩ := X.mono (r := r) hG
  obtain ⟨π, ζ, z, -, H⟩ := H γ h
  obtain ⟨s, -, twisted_eval_hom⟩ := H T hT
  have hk : ∀ k, ‖co M (multiplicative_action_instance γ.1 T) (k.1, π k.1 k.2)‖ = ‖s‖ * ‖co M T k‖ := fun k => by
    rw [twisted_eval_hom, norm_mul, norm_mul, norm_eq_one_of_pow_eq_one (z k) he.ne', mul_one]
  have h2 : ∀ o, ‖fun c => co M (multiplicative_action_instance γ.1 T) (o, c)‖ = ‖s‖ * ‖fun c => co M T (o, c)‖ := fun o =>
    norm_equality_via_permutation (π o) (norm_nonneg _) fun c => hk (o, c)
  refine norm_comparison_transfer (norm_nonneg s) (norm_equality_via_permutation (Equiv.prodCongrRight π) (norm_nonneg _) hk) h2 (fun U hU => ?_) hy
  obtain ⟨-, γ₀, b, c, -, e'⟩ := (X.double_poly_map g r).2.2.1 γ h
  obtain ⟨π', ζ', z', hU', H'⟩ := hG.base.mono γ₀
  obtain ⟨s', -, es'⟩ := H' (delta_i T) hT.2
  have hk' : ∀ i, ‖rational_theta_series M (multiplicative_action_instance γ₀.1 (delta_i T)) (π' i)‖ = ‖s'‖ * ‖rational_theta_series M (delta_i T) i‖ := fun i => by
    rw [es', norm_mul, norm_mul, norm_eq_one_of_pow_eq_one (z' i) (by positivity), mul_one]
  have h3 := h2 none
  simp only [co_none_eq (X.group_action_preserves_subset h hT).1, co_none_eq hT.1, (X.transformed_coordinate_relations h e' hT).1] at h3 ⊢
  have h4 : ‖s'‖ = ‖s‖ := mul_right_cancel₀ (norm_ne_zero_iff.2 ((X.a2 g M 𝒯 hG.compatible_structure_canonical_family).2.2.2.1 (delta_i T) hT.2))
    ((norm_equality_via_permutation π' (norm_nonneg _) hk').symm.trans h3)
  refine ⟨_, hU' U hU, ?_⟩
  simp only [Finset.prod_map, Equiv.coe_toEmbedding, norm_prod, hk', Finset.prod_mul_distrib, Finset.prod_const,
    hG.base.card U hU, h4]

theorem logarithmic_upper_bound_galois_action_height_bounds (hG : good_function_structure_probabilistic_independence_bounds g M c₀ 𝒯) : ∃ C : ℝ, ∀ T ∈ extended_siegel_domain g r, hermite_reduction_conditions c₀ (delta_i T) → ∀ Y, 2 ≤ Y →
    lie_submodule_congruence_data 𝒯 Y (co M T) → sum_of_diagonal_imaginary_parts (delta_i T) ≤ C * Real.log Y ∧ ∀ i j, |(at_5 T i j).im| ≤ C * Real.log Y := by
  obtain ⟨C₁, δ, hδ, hd⟩ := hG.base.decay
  obtain ⟨C₂, hC₂, hl⟩ := hG.low
  obtain ⟨K₁, e₁⟩ : ∃ K, K = (1 + 2 * |Real.log C₁ - Real.log (δ ^ 4 ^ g)|) / δ := ⟨_, rfl⟩
  obtain ⟨K₂, e₂⟩ : ∃ K, K = 1 + 2 * |Real.log C₂ - Real.log δ| := ⟨_, rfl⟩
  obtain ⟨K₃, e₃⟩ : ∃ K, K = 1 + 2 * |Real.log C₁ - Real.log 1| := ⟨_, rfl⟩
  refine ⟨K₁ + 2 * (K₂ + K₃ + C₂ * (2 + K₁)), fun T hT hr Y hY ⟨⟨U, hU, matrix_right_inverse⟩, matrix_left_inverse⟩ => ?_⟩
  obtain ⟨⟨i₀, d1⟩, d2, d3⟩ := hd _ hr
  have hC₁ : 0 < C₁ := hδ.trans_le (d1.trans (d2 i₀))
  have log_height_nonneg_2 : 0 ≤ Y := by linarith
  have hL := log_lower_bound_theta_series_quadratic_forms hY
  have n1 : δ ≤ ‖co M T‖ := d1.trans (co_none_eq hT.1 i₀ ▸ norm_le_pi_norm (co M T) (none, i₀))
  have shift_two : ‖co M T‖ ≤ Y * C₁ := (matrix_left_inverse none).trans (mul_le_mul_of_nonneg_left
    ((pi_norm_le_iff_of_nonneg hC₁.le).2 fun c => by rw [co_none_eq hT.1]; exact d2 c) log_height_nonneg_2)
  simp only [co_none_eq hT.1] at matrix_right_inverse
  have t1 : sum_of_diagonal_imaginary_parts (delta_i T) ≤ K₁ * Real.log Y := by
    rw [e₁, div_mul_eq_mul_div, le_div_iff₀' hδ]
    exact implicit_function_weighted_bound (pow_pos hδ _) hC₁ hY
      ((pow_le_pow_left₀ hδ.le n1 _).trans (matrix_right_inverse.trans (mul_le_mul_of_nonneg_left (d3 U hU) log_height_nonneg_2)))
  have p1 : 0 ≤ K₁ * Real.log Y := mul_nonneg (by rw [e₁]; positivity) (by linarith)
  have p2 : 0 ≤ K₂ * Real.log Y := mul_nonneg (by rw [e₂]; positivity) (by linarith)
  have two_pow_le_ack_three : 0 ≤ K₃ * Real.log Y := mul_nonneg (by rw [e₃]; positivity) (by linarith)
  have pow_four_le_two_pow : 0 ≤ C₂ * (2 * Real.log Y + K₁ * Real.log Y) := mul_nonneg hC₂.le (by linarith)
  have hI : ∀ o, |(weighted_matrix_sum (at_5 T) o).im| ≤ (K₂ + K₃ + C₂ * (2 + K₁)) * Real.log Y := fun o => by
    have hb : ‖fun c => co M T (o, c)‖ =
        Real.exp (-(Real.pi * (weighted_matrix_sum (at_5 T) o).im)) * ‖box_sum_over_finite_set M (delta_i T) (abs_ev T *ᵥ monomial_to_poly o)‖ :=
      norm_equality_via_permutation (Equiv.refl _) (Real.exp_pos _).le fun c => by
        rw [Equiv.refl_apply, coefficient_formula_theta_series_quadratic_forms hT, norm_mul, norm_exp_lam_k, mul_comm, div_ofNat_im]
        congr 3; ring
    have hb' : ‖fun c => co M T (o, c)‖ ≤ ‖co M T‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun c => norm_le_pi_norm _ _
    obtain ⟨l1, choice_q_H_pi_bound⟩ := hl _ hr (abs_ev T *ᵥ monomial_to_poly o)
    generalize (weighted_matrix_sum (at_5 T) o).im = w at hb ⊢
    have u1 := implicit_function_weighted_bound (t := Real.pi * w) hδ hC₂ hY (n1.trans ((matrix_left_inverse o).trans (mul_le_mul_of_nonneg_left (by
      rw [hb, mul_comm]; exact mul_le_mul_of_nonneg_right choice_q_H_pi_bound (Real.exp_pos _).le) log_height_nonneg_2)))
    have double_submodule_via_product := implicit_function_weighted_bound (t := -(Real.pi * w) + -(C₂ * (1 + sum_of_diagonal_imaginary_parts (delta_i T)))) one_pos hC₁ hY (by
      rw [Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv, one_le_div (Real.exp_pos _), Real.exp_add]
      exact (mul_le_mul_of_nonneg_left l1 (Real.exp_pos _).le).trans (hb.ge.trans (hb'.trans shift_two)))
    rw [← e₂] at u1
    rw [← e₃] at double_submodule_via_product
    have triple_product_of_t_minus_one_is_zero : C₂ * (1 + sum_of_diagonal_imaginary_parts (delta_i T)) ≤ C₂ * (2 * Real.log Y + K₁ * Real.log Y) :=
      mul_le_mul_of_nonneg_left (by linarith) hC₂.le
    have u4 : |Real.pi * w| ≤ (K₂ + K₃ + C₂ * (2 + K₁)) * Real.log Y := abs_le.2 ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_pos Real.pi_pos] at u4
    exact (le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three])).trans u4
  refine ⟨by linarith, fun i j => ?_⟩
  rcases prime_divisibility_matrix ((X.ad_J_is_idempotent_cubed g r).1 T hT).2.1 i j with h | ⟨o, h⟩
  · rw [h]; linarith [hI (digit_weighted_with_piecewise_gamma i)]
  · have h1 := congrArg im h
    simp only [mul_im, re_ofNat, im_ofNat, zero_mul, add_zero, sub_im] at h1
    have a1 := abs_le.1 (hI o)
    have a2 := abs_le.1 (hI (digit_weighted_with_piecewise_gamma i))
    have a3 := abs_le.1 (hI (digit_weighted_with_piecewise_gamma j))
    exact abs_le.2 ⟨by linarith [a1.1, a2.2, a3.2], by linarith [a1.2, a2.1, a3.1]⟩

theorem path_continuous {γ : multiplicative_submultiplicative (g + r)} (h : fixes_low_vectors γ) : ContinuousOn (multiplicative_action_instance γ.1) (extended_siegel_domain g r) := by
  obtain ⟨-, γ₀, b, c, -, e⟩ := (X.double_poly_map g r).2.2.1 γ h
  obtain ⟨-, -, -, c1, c2, abs_le_one_cases, -⟩ := X.ad_J_is_idempotent_cubed g r
  have c0 : ContinuousOn (fun T : triplet_structure (g + r) => multiplicative_action_instance γ₀.1 (delta_i T)) (extended_siegel_domain g r) := by
    simp only [(X.choice_q_H_pi_bound g).1]
    exact ((X.choice_q_H_pi_bound g).2.2.2 _ ((X.choice_q_H_pi_bound g).2.1 γ₀).1).1.comp (continuous_id.matrix_submatrix _ _).continuousOn
      fun T hT => hT.2
  refine ContinuousOn.congr ?_ fun T hT => X.action_via_norm h e hT
  generalize toR (omega_is_good γ₀.1) = A
  generalize map_to_real_x (b.map Int.cast) = B
  generalize map_to_real_x ((2 : ℚ)⁻¹ • c.map Int.cast) = C
  have main_result_step_three : Continuous fun v : is_product_function g r ℝ => A * v := continuous_const.matrix_mul continuous_id
  have main_classification_result : Continuous fun v : is_product_function g r ℝ => (A * v)ᵀ * J (Fin g) ℝ * B - Bᵀ * J (Fin g) ℝ * (A * v) :=
    ((main_result_step_three.matrix_transpose.matrix_mul continuous_const).matrix_mul continuous_const).sub
      (continuous_const.matrix_mul main_result_step_three)
  have secondary_classification_result : Continuous fun v : is_product_function g r ℝ => (2 : ℝ)⁻¹ • make_tuple B (A * v) := main_classification_result.const_smul (2 : ℝ)⁻¹
  have main_result_final : Continuous fun v : is_product_function g r ℝ => C + (2 : ℝ)⁻¹ • make_tuple B (A * v) := continuous_const.add secondary_classification_result
  have linear_bound_coefficient : Continuous fun v : is_product_function g r ℝ => real_cast_bound_at_level (C + (2 : ℝ)⁻¹ • make_tuple B (A * v)) := main_result_final.matrix_map continuous_ofReal
  exact abs_le_one_cases.comp_continuousOn (c0.prodMk (((main_result_step_three.comp_continuousOn c1).add continuousOn_const).prodMk
    (c2.add (linear_bound_coefficient.comp_continuousOn c1))))

theorem compact_preimage_extraction (hG : good_function_structure_probabilistic_independence_bounds g M c₀ 𝒯) (K : Set (coefficient_sum_type g r M → ℂ)) (hK : IsCompact K) (hO : ∀ x ∈ K, bounded_prime_predicate 𝒯 x) :
    ∃ K' ⊆ extended_siegel_domain g r, IsCompact K' ∧ ∀ T ∈ extended_siegel_domain g r, ∀ s : ℂ, s • co M T ∈ K → T ∈ jet_universe_contains_special_set (star_preserves_lie_bracket g r M) K' := by
  classical
  obtain ⟨Y, hY, y_hyp⟩ := compact_uniform_bound_theta_series_quadratic_forms hK hO
  obtain ⟨C, hC⟩ := X.logarithmic_upper_bound_galois_action_height_bounds (r := r) hG
  obtain ⟨G, hGf⟩ := X.finite_conjugation_cover (g := g) (r := r) hG.compatible_structure_canonical_family.1 (dvd_trans ⟨2, rfl⟩ hG.compatible_structure_canonical_family.2.1)
  have kappa_injective : IsCompact ((fun p : triplet_structure g × is_product_function g r ℝ × triplet_structure r => scaled_y0 p.1 p.2.1 p.2.2) ''
      ({τ | hermite_reduction_conditions c₀ τ ∧ sum_of_diagonal_imaginary_parts τ ≤ C * Real.log Y} ×ˢ (Metric.closedBall (0 : ℝ) 1).matrix ×ˢ
        ((Metric.closedBall (0 : ℂ) (1 + C * Real.log Y)).matrix ∩ {s | sᵀ = s}))) :=
    (((X.e7_weight_finset g).2.2.1 _ _ hG.red.1).prod ((isCompact_closedBall _ _).matrix.prod
      ((isCompact_closedBall _ _).matrix.inter_right (isClosed_eq continuous_id.matrix_transpose continuous_id)))).image
      (X.ad_J_is_idempotent_cubed g r).2.2.2.2.2.1
  generalize hK₀ : (fun p : triplet_structure g × is_product_function g r ℝ × triplet_structure r => scaled_y0 p.1 p.2.1 p.2.2) '' _ = K₀ at kappa_injective
  have matrix_right_inverse : K₀ ⊆ extended_siegel_domain g r := by
    rw [← hK₀]
    rintro _ ⟨p, hp, rfl⟩
    exact ((X.ad_J_is_idempotent_cubed g r).2.1 _ hp.1.1.1 _ _ hp.2.2.2).1
  refine ⟨⋃ γ ∈ G.filter fixes_low_vectors, multiplicative_action_instance γ.1 '' K₀, Set.iUnion₂_subset fun γ hγ => ?_, (G.filter fixes_low_vectors).isCompact_biUnion
    fun γ hγ => kappa_injective.image_of_continuousOn ((X.path_continuous (Finset.mem_filter.1 hγ).2).mono matrix_right_inverse), fun T hT s hs => ?_⟩
  · rintro _ ⟨S, hS, rfl⟩
    exact X.group_action_preserves_subset (Finset.mem_filter.1 hγ).2 (matrix_right_inverse hS)
  have s0 : s ≠ 0 := fun e => by
    obtain ⟨c, hc⟩ := (hO _ hs).2 none
    exact hc (by rw [e, zero_smul]; rfl)
  have hy := scalar_multiple_preserves_property_theta_series_quadratic_forms hG.base.card s⁻¹ (y_hyp _ hs)
  rw [inv_smul_smul₀ s0] at hy
  obtain ⟨γ, h, m1, double_poly_map, ad_J_is_idempotent_cubed, galois_division_valuation⟩ := (X.ad_J_is_idempotent_cubed g r).2.2.2.2.2.2 c₀ hG.red.2 T hT
  obtain ⟨bound_iterated, k_leq_R_bound⟩ := hC _ m1 double_poly_map Y hY (X.co_map_galois_invariance hG h hT hy)
  obtain ⟨γ', g1, g2, eta2_over_eta3_cubed⟩ := (hGf _ (X.units_inv h)).2
  have analytic_zeta_polynomial_dependence_result := (hGf γ' g2).1 _ eta2_over_eta3_cubed
  have integer_null_vector_existence_result := ((X.membership_characterization_galois_action_height_bounds _).1 analytic_zeta_polynomial_dependence_result).1
  refine ⟨_, analytic_zeta_polynomial_dependence_result, multiplicative_action_instance γ'.1 (multiplicative_action_instance γ.1 T), Set.mem_biUnion (Finset.mem_filter.2 ⟨g1, g2⟩) ⟨_, ?_, rfl⟩, ?_⟩
  · rw [← hK₀]
    exact ⟨(_, _, _), ⟨⟨double_poly_map, bound_iterated⟩, fun i j => mem_closedBall_zero_iff.2 (ad_J_is_idempotent_cubed i j), fun i j => mem_closedBall_zero_iff.2
      ((norm_le_abs_re_add_abs_im _).trans (add_le_add (galois_division_valuation i j) (k_leq_R_bound i j))), ((X.ad_J_is_idempotent_cubed g r).1 _ m1).2.1⟩,
      ((X.ad_J_is_idempotent_cubed g r).1 _ m1).1⟩
  · rw [← X.action_composition_group_action_height_bounds_2 integer_null_vector_existence_result g2 m1, ← X.action_composition_group_action_height_bounds_2 (X.units_mul integer_null_vector_existence_result g2) h hT,
      show γ' * (γ'⁻¹ * γ⁻¹) * γ'⁻¹ * γ' * γ = 1 by group, X.gl_rep_one]

theorem graded_alg_hom_iterated : measurable_bounded_measurable_bounded_integrability := by
  intro g r M c 𝒯 hG
  have h2 : 2 ∣ M := dvd_trans ⟨2, rfl⟩ hG.compatible_structure_canonical_family.2.1
  refine ⟨fun T hT => ⟨?_, fun o => ?_⟩, X.mono hG, X.membership_characterization_galois_action_height_bounds, X.finite_conjugation_cover hG.compatible_structure_canonical_family.1 h2, X.gamma_component_divisibility hG, X.inst_mem_setOf hG, X.derivative_injectivity hG, ?_,
    X.compact_preimage_extraction hG⟩
  · simp only [co_none_eq hT.1]
    exact hG.base.Z_F_family _ hT.2
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 ((X.hf g M hG.compatible_structure_canonical_family.1 h2 (delta_i T) hT.2).1 (abs_ev T *ᵥ monomial_to_poly o))
    exact ⟨i, by rw [coefficient_formula_theta_series_quadratic_forms hT]; exact mul_ne_zero hi (complex_exp_ne_zero_torus_fourier_theta_series _)⟩
  · obtain ⟨C, hC⟩ := X.logarithmic_upper_bound_galois_action_height_bounds (r := r) hG
    refine ⟨C, fun T hT U hU Y hY matrix_right_inverse matrix_left_inverse i j => ?_⟩
    obtain ⟨γ, h, m1, double_poly_map, -⟩ := (X.ad_J_is_idempotent_cubed g r).2.2.2.2.2.2 c hG.red.2 T hT
    obtain ⟨-, γ₀, b, c', -, e⟩ := (X.double_poly_map g r).2.2.1 γ h
    have := (hC _ m1 double_poly_map Y hY (X.co_map_galois_invariance hG h hT ⟨⟨U, hU, matrix_right_inverse⟩, matrix_left_inverse⟩)).2 i j
    rwa [(X.transformed_coordinate_relations h e hT).2.2, Matrix.add_apply, add_im, real_cast_bound_at_level, Matrix.map_apply, ofReal_im, add_zero] at this

end growth_data_sorting_network_permutation_bounds

theorem main_result_with_hypotheses_theta_series_quadratic_forms (choice_q_H_pi_bound : symplectic_action_axiom) (a2 : differential_order) (e7_weight_finset : integral_closure_valuation_2) (m1 : seminorm_axioms) (double_poly_map : symplectic_embedding_axioms) (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) (galois_division_valuation : complex_conjugation_axioms) (hf : pushout_property) (bound_iterated : germ_valuation_axioms)
    (law : character_eigenvalue_prop) : measurable_bounded_measurable_bounded_integrability := growth_data_sorting_network_permutation_bounds.graded_alg_hom_iterated ⟨choice_q_H_pi_bound, a2, e7_weight_finset, m1, double_poly_map, ad_J_is_idempotent_cubed, galois_division_valuation, hf, bound_iterated, law⟩

end theta_series_lie_algebra.B
