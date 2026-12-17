import Proofs.fiber_analytic_section
import Proofs.theta_approximation_bounds
import Proofs.gauss_sum_valuation_bounds

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bound_and_fiber_analysis
open Filter Topology Matrix Complex matrix_quadratic_form_bounds theta_series_lie_algebra.height_bounds_and_theta_series_approximation
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function sym restrict_upper extend_action transcendence_flatness_framework)
open matrix_quadratic_form_bounds.number_theoretic_transfer (covering_set_property shift_le_out)
open matrix_quadratic_form_bounds.number_theoretic_transfer.R (sym_is_symm_inv)
variable {g r M m G : ℕ}

def antisym_to_sym_linear (G : ℕ) : upper_triangle_function G →L[ℂ] Fin G → Fin G → ℂ := LinearMap.toContinuousLinearMap
  { toFun := fun v i j => sym v i j
    map_add' := fun v w => funext₂ fun i j => by
      simp only [sym, of_apply, Pi.add_apply]; split_ifs <;> rfl
    map_smul' := fun c v => funext₂ fun i j => by
      simp only [sym, of_apply, Pi.smul_apply]; split_ifs <;> rfl }

theorem sym_analytic_at (v : upper_triangle_function G) (i j) : AnalyticAt ℂ (fun v => sym v i j) v :=
  analyticAt_pi_iff.1 (analyticAt_pi_iff.1 ((antisym_to_sym_linear G).analyticAt v) i) j

theorem submatrix_sym_continuous {G' : ℕ} (f : Fin G' → Fin G) : Continuous fun v : upper_triangle_function G => restrict_upper ((sym v).submatrix f f) :=
  continuous_pi fun _ => continuous_iff_continuousAt.2 fun v => (sym_analytic_at v _ _).continuousAt

theorem action_preserves_structure (choice_q_H_pi_bound : symplectic_action_axiom) (double_poly_map : symplectic_embedding_axioms) (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) {γ : multiplicative_submultiplicative (g + r)} (hγ : fixes_low_vectors γ) {T} (h : T ∈ extended_siegel_domain g r) :
    (den γ.1 T).det ≠ 0 ∧ multiplicative_action_instance γ.1 T ∈ extended_siegel_domain g r ∧ (∃ γ₀ : multiplicative_submultiplicative g, delta_i (multiplicative_action_instance γ.1 T) = multiplicative_action_instance γ₀.1 (delta_i T)) ∧
      ∀ i j, (at_5 (multiplicative_action_instance γ.1 T) i j).im = (at_5 T i j).im := by
  obtain ⟨a1, -, a2, -⟩ := double_poly_map g r
  obtain ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T, -⟩ := ad_J_is_idempotent_cubed g r
  obtain ⟨p, γ₀, -, -, e, -⟩ := a2 γ hγ
  obtain ⟨α, hα, b, c, hc, e'⟩ := ((a1 ℚ).1 _).1 p
  obtain rfl : omega_is_good γ₀.1 = α := by rw [← ((a1 ℚ).2.2 α hα b c).1, ← e', e]; rfl
  have k := (k_leq_R_bound _ h.2 (abs_ev T) _ (bound_iterated T h).2.1).2.2.2.2 _ hα b c hc
  rw [show scaled_y0 (submatrix T _ _) _ _ = T from (bound_iterated T h).1, ← e', ← (choice_q_H_pi_bound _).1, ← (choice_q_H_pi_bound _).1] at k
  obtain ⟨c1, c2, -, abs_le_one_cases, -⟩ := k_leq_R_bound _ (torus_fourier_theta_series.integral_conj_preserves_set_and_commutation choice_q_H_pi_bound γ₀ h.2).1 (toR (omega_is_good γ₀.1) * abs_ev T + map_to_real_x b) (at_5 T + real_cast_bound_at_level (map_to_real_x c +
    (2 : ℝ)⁻¹ • make_tuple (map_to_real_x b) (toR (omega_is_good γ₀.1) * abs_ev T))) ((bound_iterated T h).2.1.add (((hc.map _).add (IsSymm.smul (by
      simp [IsSymm, make_tuple, transpose_sub, transpose_mul, Matrix.mul_assoc, neg_add_eq_sub]) _)).map _))
  rw [← k] at c1 c2 abs_le_one_cases
  exact ⟨by rw [card_le_two_pow_T γ hγ, ← e]; exact (((choice_q_H_pi_bound g).2.1 γ₀).2 _ h.2).1, c1, ⟨γ₀, c2⟩, fun i j => by simp [abs_le_one_cases, real_cast_bound_at_level]⟩

theorem teichm_ller_lift (choice_q_H_pi_bound : symplectic_action_axiom) (delta_eq_difference : good_uniformization_hypotheses.s_unit_equation_bound) (h_main_implication : good_uniformization_hypotheses.strip_domain_existence) (double_poly_map : symplectic_embedding_axioms) (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) (bound_iterated : germ_valuation_axioms) {𝒯} (b : main_structural_conditions_theta_series_lie_algebra g r M 𝒯) :
    good_action_structure (star_preserves_lie_bracket g r M) {v | sym v ∈ extended_siegel_domain g r} fun v => theta_series_lie_algebra.co M (sym v) := by
  have analytic : AnalyticOnNhd ℂ (fun v => theta_series_lie_algebra.co M (sym v)) {v : upper_triangle_function (g + r) | sym v ∈ extended_siegel_domain g r} := fun v boolean_component_weight =>
    analyticAt_pi_iff.2 fun k => (((bound_iterated g r).1 _ boolean_component_weight).2.2.1 _).comp_of_eq ((antisym_to_sym_linear _).analyticAt v) rfl
  have cs := fun v => ((delta_eq_difference (g + r)).2.1 v).1
  have witt_trunc_lift := fun v => ((delta_eq_difference (g + r)).2.1 v).2
  refine ⟨?_, analytic, fun v boolean_component_weight h => ((b.off _ boolean_component_weight).2 none).elim fun c hc => hc (congrFun h _), fun γ hγ v boolean_component_weight => ?_,
    fun v boolean_component_weight v' hv' p => (b.sep _ boolean_component_weight _ hv' p).imp fun γ h => ⟨h.1, (cs v').symm.trans (congrArg restrict_upper h.2)⟩,
    fun v boolean_component_weight w s e => (cs w).symm.trans (congrArg restrict_upper (b.derivative_injectivity _ boolean_component_weight _ s (witt_trunc_lift w) fun k => ?_)), ?_⟩
  · convert (h_main_implication g).1.preimage (submatrix_sym_continuous (Fin.castAdd r)) using 1
    ext v
    simp only [Set.mem_preimage, transcendence_flatness_framework, extended_siegel_domain, Set.mem_ofPred_eq, witt_trunc_lift, true_and, sym_is_symm_inv ((witt_trunc_lift v).submatrix _)]
  · obtain ⟨p, q⟩ := (b.mem γ).1 hγ
    obtain ⟨a1, a2, -⟩ := action_preserves_structure choice_q_H_pi_bound double_poly_map ad_J_is_idempotent_cubed p boolean_component_weight
    simp only [Set.mem_ofPred_eq, extend_action, sym_is_symm_inv a2.1]
    exact ⟨a1, a2, q _ boolean_component_weight⟩
  · have := (hasDerivAt_pi.1 ((analytic v boolean_component_weight).differentiableAt.hasFDerivAt.hasLineDerivAt w) k).deriv
    simp only [show ∀ t : ℂ, sym (v + t • w) = sym v + t • sym w from fun t =>
      ((antisym_to_sym_linear _).map_add _ _).trans (congrArg _ ((antisym_to_sym_linear _).map_smul t w)), e] at this
    exact this
  · rintro v boolean_component_weight _ ⟨s, s0, rfl⟩
    obtain ⟨⟨U, hU, h1⟩, h2⟩ := b.off _ boolean_component_weight
    choose c hc using h2
    obtain ⟨K, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := local_compact_nhds (eventually_all.2 fun k : {k // theta_series_lie_algebra.co M (sym v) k ≠ 0} =>
      (continuousAt_apply k.1 (s • theta_series_lie_algebra.co M (sym v))).eventually_ne (mul_ne_zero s0 k.2))
    obtain ⟨K', a1, a2, a3⟩ := b.proper K unit_shift_lemma fun x hx => ⟨⟨U, hU, Finset.prod_ne_zero_iff.2 fun c hc =>
      matrix_left_inverse hx ⟨_, Finset.prod_ne_zero_iff.1 h1 c hc⟩⟩, fun o => ⟨c o, matrix_left_inverse hx ⟨_, hc o⟩⟩⟩
    refine ⟨restrict_upper '' K', Set.forall_mem_image.2 fun T hT => show sym (restrict_upper T) ∈ _ from (sym_is_symm_inv (a1 hT).1).symm ▸ a1 hT,
      a2.image (continuous_pi fun p => by unfold restrict_upper; fun_prop), mem_of_superset matrix_right_inverse ?_⟩
    rintro _ hy v' hv' ⟨t, -, rfl⟩
    obtain ⟨γ, hγ, T, hT, e⟩ := a3 _ hv' t hy
    exact ⟨γ, hγ, _, ⟨T, hT, rfl⟩, by rw [extend_action, sym_is_symm_inv (a1 hT).1, ← e, cs]⟩

def matrix_update_algebra_hom (v : Bool → upper_triangle_function (g + r)) : upper_triangle_function (exists_renaming_subgroup g r) := restrict_upper (combine_integrals (sym (v false)) (sym (v true)))

theorem bool_pair_to_sym_unfold (delta_eq_difference : good_uniformization_hypotheses.s_unit_equation_bound) (v : Bool → upper_triangle_function (g + r)) : sym (matrix_update_algebra_hom v) = combine_integrals (sym (v false)) (sym (v true)) :=
  sym_is_symm_inv ((IsSymm.fromBlocks ((delta_eq_difference _).2.1 _).2 transpose_zero ((delta_eq_difference _).2.1 _).2).submatrix _)

theorem bool_pair_to_sym_projection (delta_eq_difference : good_uniformization_hypotheses.s_unit_equation_bound) (v : Bool → upper_triangle_function (g + r)) (j) : coordinate_growth_bound j (matrix_update_algebra_hom v) = sym (v j) := by
  rw [coordinate_growth_bound, bool_pair_to_sym_unfold delta_eq_difference]
  ext a b
  cases j <;> simp [fintype_index, combine_integrals]

theorem bool_pair_to_sym_analytic (v : Bool → upper_triangle_function (g + r)) : AnalyticAt ℂ matrix_update_algebra_hom v := analyticAt_pi_iff.2 fun p => by
  have := fun j a b => (sym_analytic_at (v j) a b).comp_of_eq (analyticAt_pi_iff.1 (analyticAt_id (z := v)) j) rfl
  change AnalyticAt ℂ (fun v : Bool → upper_triangle_function (g + r) => fromBlocks (sym (v false)) 0 0 (sym (v true))
    ((box_add_rearrangement g r g r).symm p.1.1) ((box_add_rearrangement g r g r).symm p.1.2)) v
  generalize (box_add_rearrangement g r g r).symm p.1.1 = a, (box_add_rearrangement g r g r).symm p.1.2 = b
  cases a <;> cases b
  exacts [this _ _ _, analyticAt_const, analyticAt_const, this _ _ _]

theorem coprime_components_of_pair {N : ℕ} {A B : matrix_over (g + r) ℤ} (h : approx_mod_integer N (map_finset_sum_matrix A B) 1) :
    approx_mod_integer N (submatrix_top_left_sum_type A) 1 ∧ approx_mod_integer N (submatrix_top_left_sum_type B) 1 := by
  let e : fin_g_coproduct (g + r) ⊕ fin_g_coproduct (g + r) ≃ fin_g_coproduct (exists_renaming_subgroup g r) :=
    (Equiv.sumSumSumComm _ _ _ _).trans ((box_add_rearrangement g r g r).sumCongr (box_add_rearrangement g r g r))
  have k : ∀ i j, (N : ℤ) ∣ fromBlocks A 0 0 B i j - fromBlocks 1 0 0 1 i j := fun i j => by
    have : (N : ℤ) ∣ fromBlocks A 0 0 B (e.symm (e i)) (e.symm (e j)) - (1 : matrix_over _ ℤ).submatrix e e i j := h _ _
    rwa [e.symm_apply_apply, e.symm_apply_apply, submatrix_one_equiv, ← fromBlocks_one] at this
  rw [← submatrix_one (α := ℤ) _ (Sum.map_injective.2 ⟨Fin.castAdd_injective g r, Fin.castAdd_injective g r⟩)]
  exact ⟨fun i j => k (.inl _) (.inl _), fun i j => k (.inr _) (.inr _)⟩

theorem bound_two_a (choice_q_H_pi_bound : symplectic_action_axiom) (delta_eq_difference : good_uniformization_hypotheses.s_unit_equation_bound) (double_poly_map : symplectic_embedding_axioms) (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) (card_bound_2 : pair_product_compatibility_axioms) {Γ : Subgroup (multiplicative_submultiplicative (g + r))}
    (h : ∀ γ ∈ Γ, fixes_low_vectors γ) : ∃ φ : (Bool → Γ) →* multiplicative_submultiplicative (exists_renaming_subgroup g r), Function.Injective φ ∧
      (∀ γ, (φ γ).1 = map_finset_sum_matrix (γ false).1.1 (γ true).1.1) ∧ ∀ γ (v : Bool → upper_triangle_function (g + r)), (∀ j, sym (v j) ∈ extended_siegel_domain g r) →
        (den (φ γ).1 (sym (matrix_update_algebra_hom v))).det ≠ 0 ∧ extend_action (φ γ) (matrix_update_algebra_hom v) = matrix_update_algebra_hom fun j => extend_action (γ j) (v j) := by
  choose δ d1 d2 d3 using fun γ : Bool → Γ => (card_bound_2 g r g r).2.1 _ _ (h _ (γ false).2) (h _ (γ true).2)
  refine ⟨MonoidHom.mk' δ fun a b => Subtype.ext ?_, fun a b e => ?_, d2, fun γ v boolean_component_weight => ⟨?_, ?_⟩⟩
  · change _ = (δ a).1 * (δ b).1
    simp only [d2, map_finset_sum_matrix, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add]
    rfl
  · have := fromBlocks_inj.1 ((reindex _ _).injective ((d2 a).symm.trans ((congrArg Subtype.val e).trans (d2 b))))
    exact funext fun j => Subtype.ext (Subtype.ext (j.rec this.1 this.2.2.2))
  · rw [bool_pair_to_sym_unfold delta_eq_difference]
    exact (action_preserves_structure choice_q_H_pi_bound double_poly_map ad_J_is_idempotent_cubed (d1 γ) (((card_bound_2 g r g r).1 _ _).1.2 ⟨boolean_component_weight _, boolean_component_weight _⟩)).1
  · have := fun j => sym_is_symm_inv (action_preserves_structure choice_q_H_pi_bound double_poly_map ad_J_is_idempotent_cubed (h _ (γ j).2) (boolean_component_weight j)).2.1.1
    simp only [extend_action, bool_pair_to_sym_unfold delta_eq_difference, MonoidHom.mk'_apply, d3 γ _ (boolean_component_weight _) _ (boolean_component_weight _)]
    simp only [matrix_update_algebra_hom, this]

theorem grow_function {𝒯} (b : main_structural_conditions_theta_series_lie_algebra g r M 𝒯) (hT : ∀ U ∈ 𝒯, U.card = 4 ^ g) : ∃ C : ℕ, ∀ T ∈ extended_siegel_domain g r,
    ∀ (P : coefficient_sum_type g r M → Prop) (β : ℝ), 1 ≤ β → (∃ U ∈ 𝒯, ∀ c ∈ U, P (none, c)) → (∀ o, ∃ c, P (o, c)) →
    (∀ c, P c → ∀ c', ‖theta_series_lie_algebra.co M T c'‖ ≤ Real.exp β * ‖theta_series_lie_algebra.co M T c‖) → ∀ i j, |(at_5 T i j).im| ≤ C * β := by
  obtain ⟨C, H⟩ := b.grow_function
  obtain ⟨k, hk⟩ := exists_nat_ge C
  refine ⟨k * 4 ^ g, fun T h P β hβ ⟨U, hU, h1⟩ h2 h3 i j => ?_⟩
  replace h3 := fun c hc => (pi_norm_le_iff_of_nonneg (by positivity)).2 (h3 c hc)
  have e := le_self_pow₀ (Real.one_le_exp (zero_le_one.trans hβ)) (show 4 ^ g ≠ 0 by positivity)
  refine (H T h U hU (Real.exp β ^ 4 ^ g) (le_trans (by linarith [Real.add_one_le_exp β]) e) ?_
    (fun o => (h2 o).elim fun c hc => (h3 _ hc).trans (mul_le_mul e (norm_le_pi_norm (fun c => theta_series_lie_algebra.co M T (o, c)) c)
      (norm_nonneg _) (by positivity))) i j).trans ?_
  · rw [← hT U hU, norm_prod, ← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun c hc => h3 _ (h1 c hc)
  · rw [Real.log_pow, Real.log_exp, Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right hk (by positivity)

theorem to_nat_primrec {A : Matrix (Fin r) (Fin r) ℝ} (h : A.IsSymm) {b t : ℝ} (hb : ∀ i j, |A i j| ≤ b) (ht : r * b < t) :
    (A + t • (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef := by
  refine .of_dotProduct_mulVec_pos (h.add (isSymm_one.smul t)) fun x hx => ?_
  have h1 : 0 < x ⬝ᵥ x := dotProduct_star_self_pos_iff.2 hx
  have h2 : -(r * b * (x ⬝ᵥ x)) ≤ x ⬝ᵥ A *ᵥ x := by
    have : -(r * b * (x ⬝ᵥ x)) = ∑ i, ∑ j, (-(b / 2) * (x i * x i) + -(b / 2) * (x j * x j)) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, dotProduct]
      ring
    rw [this]
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    obtain ⟨a1, a2⟩ := abs_le.1 (hb i j)
    nlinarith [mul_nonneg (sub_nonneg.2 a1) (sq_nonneg (x i + x j)), mul_nonneg (sub_nonneg.2 a2) (sq_nonneg (x i - x j))]
  rw [star_trivial, add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  nlinarith [mul_pos (sub_pos.2 ht) h1]

theorem degree_threshold_bound {I : extended_configuration_data g r M m} {C X : ℕ} {t} {s : Fin m → ℂ} (h : Is I C X s t) (hC : 0 < C) (hz : s I.z ≠ 0) {β : ℝ}
    (hβ : 0 ≤ β) (hs : ∀ i, ‖s i‖ ≤ Real.exp β) (j : Bool) : ∃ (U : Finset (coefficient_sum_type g r M)) (μ : ℝ), is_valid_cover U ∧ 0 ≤ μ ∧
      (∀ c ∈ U, s (cond j I.u' I.u c) ≠ 0 ∧ -((Fintype.card (coefficient_sum_type g r M) + 1) * β + μ / C) ≤
        Real.log ‖s (cond j I.u' I.u c)‖ + μ * (fin_enum_to_poly_ring c.1 ⬝ᵥ fin_enum_to_poly_ring c.1 : ℚ) ∧ -((Fintype.card (coefficient_sum_type g r M) + 1) * β +
          X * |Real.log ‖s I.z‖|) ≤ Real.log ‖s (cond j I.u' I.u c)‖) ∧ ∀ c, s (cond j I.u' I.u c) ≠ 0 →
      Real.log ‖s (cond j I.u' I.u c)‖ + μ * (fin_enum_to_poly_ring c.1 ⬝ᵥ fin_enum_to_poly_ring c.1 : ℚ) ≤ (Fintype.card (coefficient_sum_type g r M) + 1) * β + μ / C := by
  classical
  have l : ∀ i, s i ≠ 0 → Real.log ‖s i‖ ≤ β := fun i h => (Real.log_le_iff_le_exp (norm_pos_iff.2 h)).2 (hs i)
  have lm : ∀ {a b : ℂ}, a ≠ 0 → b ≠ 0 → Real.log ‖a * b‖ = Real.log ‖a‖ + Real.log ‖b‖ := fun a b => by
    rw [norm_mul, Real.log_mul (norm_ne_zero_iff.2 a) (norm_ne_zero_iff.2 b)]
  have K := mul_nonneg (Fintype.card (coefficient_sum_type g r M)).cast_nonneg hβ
  have K' := mul_nonneg X.cast_nonneg (abs_nonneg (Real.log ‖s I.z‖))
  obtain ⟨U, c₁⟩ | ⟨Z, a, c₁⟩ := t
  · obtain ⟨i, e⟩ : ∃ i, s i * ∏ c ∈ U, s (cond j I.u' I.u c) = 1 := j.rec ⟨_, h.2.1⟩ ⟨_, h.2.2.1⟩
    have n := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul_eq_one e)
    refine ⟨U, 0, h.1, le_rfl, fun c hc => ⟨n c hc, ?_⟩, fun c hc => by linarith [l _ hc, zero_div (C : ℝ)]⟩
    have e1 := lm (left_ne_zero_of_mul_eq_one e) (right_ne_zero_of_mul_eq_one e)
    rw [e, norm_one, Real.log_one, norm_prod, Real.log_prod fun c hc => norm_ne_zero_iff.2 (n c hc),
      ← Finset.add_sum_erase _ _ hc] at e1
    have e2 := ((Finset.sum_le_card_nsmul (U.erase c) _ _ fun c hc => l _ (n c (Finset.mem_of_mem_erase hc))).trans
      (nsmul_le_nsmul_left hβ (Finset.card_le_univ _))).trans_eq (nsmul_eq_mul _ _)
    constructor <;> linarith [l _ (left_ne_zero_of_mul_eq_one e), zero_div (C : ℝ)]
  · obtain ⟨-, h1, hX, -, h2, h3, h4, ⟨U, h5, reduction_coordinate_height_dichotomy⟩, -, N, h7⟩ := h
    simp only [show ∀ c, s (cond j I.u' I.u c) = s (I.u c) from fun c => j.rec rfl (h2 c)]
    have a1 : (1 : ℝ) ≤ a (none, c₁) := Nat.one_le_cast.2 h1
    have k : ∀ c ∉ Z, s (I.u c) ≠ 0 ∧ |a (none, c₁) * Real.log ‖s (I.u c)‖ - a c * Real.log ‖s I.z‖| ≤ β :=
      fun c hc => by
        obtain ⟨e1, e2⟩ := h4 c hc
        have n1 := left_ne_zero_of_mul_eq_one e2
        have shift_two := right_ne_zero_of_mul_eq_one e2
        have g_inverse_lipschitz := lm (pow_ne_zero (a c) hz) n1
        have eventually_property_c_at_top := lm n1 shift_two
        rw [← e1, norm_pow, norm_pow, Real.log_pow, Real.log_pow] at g_inverse_lipschitz
        rw [e2, norm_one, Real.log_one] at eventually_property_c_at_top
        exact ⟨ne_zero_pow h1.ne' (e1 ▸ mul_ne_zero (pow_ne_zero _ hz) n1),
          abs_le.2 ⟨by linarith [l _ shift_two], by linarith [l _ n1]⟩⟩
    have d := fun c (hc : c ∈ U) => Finset.disjoint_left.1 reduction_coordinate_height_dichotomy hc
    obtain z | z := le_total 0 (Real.log ‖s I.z‖)
    · refine ⟨U, 0, h5, le_rfl, fun c hc => ⟨(k c (d c hc)).1, ?_⟩, fun c hc => by linarith [l _ hc, zero_div (C : ℝ)]⟩
      have := le_of_mul_le_mul_left (a := (a (none, c₁) : ℝ)) (b := -β) (c := Real.log ‖s (I.u c)‖) (by
        nlinarith [(abs_le.1 (k c (d c hc)).2).1, mul_nonneg (a c).cast_nonneg z]) (by linarith)
      constructor <;> linarith [zero_div (C : ℝ)]
    · have C0 : (0 : ℝ) < C := Nat.cast_pos.2 hC
      have k' : ∀ c ∉ Z, |Real.log ‖s (I.u c)‖ + N * -Real.log ‖s I.z‖ * (fin_enum_to_poly_ring c.1 ⬝ᵥ fin_enum_to_poly_ring c.1 : ℚ)| ≤
          β + N * -Real.log ‖s I.z‖ / C := fun c hc => by
        have e : |(a c : ℝ) - N * a (none, c₁) * (fin_enum_to_poly_ring c.1 ⬝ᵥ fin_enum_to_poly_ring c.1 : ℚ)| ≤ N / C :=
          (le_div_iff₀' C0).2 (by exact_mod_cast h7 c hc)
        refine (le_mul_of_one_le_left (abs_nonneg _) (a1.trans (le_abs_self _))).trans ?_
        refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add (k c hc).2 (((abs_mul _ _).trans_le
          (mul_le_mul_of_nonneg_right e (abs_nonneg _))).trans_eq (by rw [abs_of_nonpos z, div_mul_eq_mul_div]))))
        rw [← abs_mul]
        congr 1
        ring
      exact ⟨U, _, h5, mul_nonneg N.cast_nonneg (neg_nonneg.2 z), fun c hc => ⟨(k c (d c hc)).1, by
        linarith [(abs_le.1 (k' c (d c hc))).1], le_trans (by linarith) (le_of_mul_le_mul_left
          (a := (a (none, c₁) : ℝ)) (b := -(β + X * |Real.log ‖s I.z‖|)) (by
            have := mul_le_mul_of_nonpos_right (Nat.cast_le.2 (hX c)) z
            have := mul_nonneg (sub_nonneg.2 a1) (add_nonneg hβ K')
            rw [abs_of_nonpos z] at this ⊢
            linarith [(abs_le.1 (k c (d c hc)).2).1]) (by linarith))⟩, fun c hc => by linarith [(abs_le.1 (k' c fun h => hc (h3 c h))).2]⟩

theorem congr_ae_exp (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) (bound_iterated : germ_valuation_axioms) {𝒯} (b : main_structural_conditions_theta_series_lie_algebra g r M 𝒯) (hT : ∀ U, U ∈ 𝒯 ↔ covering_set_property U) : ∃ C C' : ℕ, 0 < C ∧
    ∀ (I : extended_configuration_data g r M m) X t (s : Fin m → ℂ) (β t' : ℝ) (j : Bool) c₀, ∀ T ∈ extended_siegel_domain g r, Is I C X s t → s I.z ≠ 0 → 1 ≤ β →
      (∀ i, ‖s i‖ ≤ Real.exp β) → theta_series_lie_algebra.co M T c₀ ≠ 0 → F.proportional_entries_from (theta_series_lie_algebra.co M) c₀ T = s ∘ cond j I.u' I.u → C' * β ≤ t' →
      ((at_5 T).map im + t' • (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef := by
  obtain ⟨C, H⟩ := grow_function b fun U hU => ((hT U).1 hU).1
  refine ⟨8 * (r * C) + 1, 2 * (r * C) * (Fintype.card (coefficient_sum_type g r M) + 1) + 1, Nat.succ_pos _,
    fun I X t s β t' j c₀ T h hI hz hβ hs h0 e ht => ?_⟩
  obtain ⟨U, μ, ⟨⟨U₀, u1, double_submodule_via_product⟩, triple_product_of_t_minus_one_is_zero⟩, hμ, u4, h_snd_bound⟩ := degree_threshold_bound hI (Nat.succ_pos _) hz (zero_le_one.trans hβ) hs j
  have witt_trunc_lift := ((ad_J_is_idempotent_cubed g r).1 T h).2.1.add (isSymm_one.smul (-(Complex.I * (μ / Real.pi : ℝ))))
  obtain ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, -⟩ := (ad_J_is_idempotent_cubed g r).2.1 (delta_i T) h.2 (abs_ev T) _ witt_trunc_lift
  generalize scaled_y0 _ _ _ = T' at a1 a2 a3 a_le_t_minus_invR_times_J_with_Q
  have n : ∀ c, ‖theta_series_lie_algebra.co M T' c‖ = ‖theta_series_lie_algebra.co M T c₀‖ * (‖s (cond j I.u' I.u c)‖ *
      Real.exp (μ * (fin_enum_to_poly_ring c.1 ⬝ᵥ fin_enum_to_poly_ring c.1 : ℚ))) := fun c => by
    rw [← mul_assoc, ← norm_mul, ← show _ = s (cond j I.u' I.u c) from congrFun e c, F.proportional_entries_from, mul_div_cancel₀ _ h0,
      (((bound_iterated g r).1 T h).2.2.2 M c).1, (((bound_iterated g r).1 T' a1).2.2.2 M c).1, a2, a3, a_le_t_minus_invR_times_J_with_Q, add_mulVec, dotProduct_add,
      add_div, torus_fourier_theta_series.exp_addition_formula, ← mul_assoc, norm_mul, torus_fourier_theta_series.norm_exp_lam_k, smul_mulVec, one_mulVec, dotProduct_smul,
      show (fun j => (fin_enum_to_poly_ring c.1 j : ℂ)) ⬝ᵥ (fun j => (fin_enum_to_poly_ring c.1 j : ℂ)) = (((fin_enum_to_poly_ring c.1 ⬝ᵥ fin_enum_to_poly_ring c.1 : ℚ) : ℝ) : ℂ) by
        simp [dotProduct]]
    congr 2
    simp only [smul_eq_mul, neg_mul, mul_assoc, ← ofReal_mul, div_ofNat_im, neg_im, I_mul_im, ofReal_re]
    field_simp
  obtain ⟨γ, hγ⟩ : ∃ γ, (Fintype.card (coefficient_sum_type g r M) + 1) * β + μ / (8 * (r * C) + 1 : ℕ) = γ := ⟨_, rfl⟩
  have q : 0 ≤ μ / (8 * (r * C) + 1 : ℕ) := by positivity
  have K := mul_nonneg (Fintype.card (coefficient_sum_type g r M)).cast_nonneg (zero_le_one.trans hβ)
  have := to_nat_primrec (witt_trunc_lift.map im) (t := μ / Real.pi + t') (a_le_t_minus_invR_times_J_with_Q ▸ H T' a1 (· ∈ U) (γ + γ) (by linarith) ⟨U₀, (hT _).2 u1, double_submodule_via_product⟩ triple_product_of_t_minus_one_is_zero
    fun c hc c' => by
      rw [n, n, mul_left_comm (Real.exp _)]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      by_cases h' : s (cond j I.u' I.u c') = 0
      · rw [h', norm_zero, zero_mul]; positivity
      rw [← Real.exp_log (norm_pos_iff.2 h'), ← Real.exp_log (norm_pos_iff.2 (u4 c hc).1)]
      simp only [← Real.exp_add, Real.exp_le_exp]
      linarith [(u4 c hc).2.1, h_snd_bound c' h']) (by
      have q_bracket_bound : μ / 4 ≤ μ / Real.pi := div_le_div_of_nonneg_left hμ Real.pi_pos Real.pi_le_four
      have pm_identity := mul_div_cancel₀ μ (show ((8 * (r * C) + 1 : ℕ) : ℝ) ≠ 0 by positivity)
      rw [← hγ]
      generalize μ / (8 * (r * C) + 1 : ℕ) = y at q pm_identity
      push_cast at ht pm_identity
      linarith)
  convert this using 1
  ext a b
  simp only [Matrix.add_apply, map_apply, Matrix.smul_apply, one_apply, add_im]
  split_ifs <;> simp [-ofReal_div]

theorem both {𝒯} (b : main_structural_conditions_theta_series_lie_algebra g r M 𝒯) (hT : ∀ U, U ∈ 𝒯 ↔ covering_set_property U) : ∃ C' : ℝ,
    ∀ (I : extended_configuration_data g r M m) C X t (s : Fin m → ℂ) (β β' : ℝ) (j : Bool) c₀, ∀ T ∈ extended_siegel_domain g r, Is I C X s t → 0 < C →
      s I.z ≠ 0 → 1 ≤ β → (∀ i, ‖s i‖ ≤ Real.exp β) → theta_series_lie_algebra.co M T c₀ ≠ 0 →
      F.proportional_entries_from (theta_series_lie_algebra.co M) c₀ T = s ∘ cond j I.u' I.u → |Real.log ‖s I.z‖| ≤ β' →
      ∀ i i', |(at_5 T i i').im| ≤ C' * (β + X * β') := by
  obtain ⟨C', H⟩ := grow_function b fun U hU => ((hT U).1 hU).1
  refine ⟨C' * (Fintype.card (coefficient_sum_type g r M) + 2), fun I C X t s β β' j c₀ T h hI hC hz hβ hs h0 e hl => ?_⟩
  obtain ⟨U, μ, ⟨⟨U₀, u1, double_submodule_via_product⟩, triple_product_of_t_minus_one_is_zero⟩, -, u4, -⟩ := degree_threshold_bound hI hC hz (zero_le_one.trans hβ) hs j
  have n : ∀ c, ‖theta_series_lie_algebra.co M T c‖ = ‖theta_series_lie_algebra.co M T c₀‖ * ‖s (cond j I.u' I.u c)‖ := fun c => by
    rw [← norm_mul, ← show _ = s (cond j I.u' I.u c) from congrFun e c, F.proportional_entries_from, mul_div_cancel₀ _ h0]
  have K := mul_nonneg (Fintype.card (coefficient_sum_type g r M)).cast_nonneg (zero_le_one.trans hβ)
  have K1 := mul_le_mul_of_nonneg_left hl X.cast_nonneg
  have K2 := mul_nonneg X.cast_nonneg ((abs_nonneg _).trans hl)
  have base_case_prop := mul_nonneg (Fintype.card (coefficient_sum_type g r M)).cast_nonneg K2
  rw [mul_assoc]
  refine H T h (· ∈ U) _ (by linarith) ⟨U₀, (hT _).2 u1, double_submodule_via_product⟩ triple_product_of_t_minus_one_is_zero fun c hc c' => ?_
  rw [n c, n c', mul_left_comm (Real.exp _), ← Real.exp_log (norm_pos_iff.2 (u4 c hc).1), ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left ((hs _).trans (Real.exp_le_exp.2 (by linarith [(u4 c hc).2.2])))
    (norm_nonneg _)

end theta_series_lie_algebra.height_bound_and_fiber_analysis
