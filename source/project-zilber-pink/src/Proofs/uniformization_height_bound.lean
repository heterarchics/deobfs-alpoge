import Mathlib
import Proofs.support_extraction_hypothesis
import Proofs.analytic_zariski_dense
import Proofs.directional_derivative_cocycle
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace theta_series_lie_algebra.good_uniformization_hypotheses
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds matrix_quadratic_form_bounds.good_uniformization_hypotheses
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem height_bound_for_finite_family {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ} {𝒰 : Finset κ} {c₀ : κ} (hc : c₀ ∈ 𝒰) {T : A}
    (hT : T ∈ nonvanishing_product_set X θ 𝒰) : ‖θ T‖ ≤ (2 + ‖dx_ratio_eq_co_ratio θ c₀ 𝒰 T‖) * ‖θ T c₀‖ ∧
      ∀ k ∈ 𝒰, ‖θ T‖ ≤ (2 + ‖dx_ratio_eq_co_ratio θ c₀ 𝒰 T‖) ^ (𝒰.card + 1) * ‖θ T k‖ := by
  classical
  set R := 2 + ‖dx_ratio_eq_co_ratio θ c₀ 𝒰 T‖ with hR
  have r_nonneg : 0 < R := by positivity
  have h0 : 0 < ‖θ T c₀‖ := norm_pos_iff.2 (Finset.prod_ne_zero_iff.1 hT.2 c₀ hc)
  have hle : ∀ j, ‖dx_ratio_eq_co_ratio θ c₀ 𝒰 T j‖ ≤ R := fun j => (norm_le_pi_norm _ j).trans (by linarith)
  have h1 : ∀ k, ‖θ T k‖ ≤ R * ‖θ T c₀‖ := fun k => by
    have := hle (some k)
    rwa [show dx_ratio_eq_co_ratio θ c₀ 𝒰 T (some k) = θ T k / θ T c₀ from rfl, norm_div, div_le_iff₀ h0] at this
  have h2 : ‖θ T‖ ≤ R * ‖θ T c₀‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 h1
  refine ⟨h2, fun k hk => h2.trans ?_⟩
  have h3 := hle none
  rw [show dx_ratio_eq_co_ratio θ c₀ 𝒰 T none = θ T c₀ ^ 𝒰.card / ∏ k ∈ 𝒰, θ T k from rfl, norm_div,
    div_le_iff₀ (norm_pos_iff.2 hT.2), norm_pow, norm_prod, ← Finset.mul_prod_erase _ _ hk] at h3
  have h4 : ∏ j ∈ 𝒰.erase k, ‖θ T j‖ ≤ (R * ‖θ T c₀‖) ^ (𝒰.erase k).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => h1 j
  rw [← Finset.card_erase_add_one hk] at h3 ⊢
  set n := (𝒰.erase k).card
  have h5 : ‖θ T c₀‖ ^ n * ‖θ T c₀‖ ≤ ‖θ T c₀‖ ^ n * (R ^ (n + 1) * ‖θ T k‖) := by
    calc _ = ‖θ T c₀‖ ^ (n + 1) := (pow_succ _ _).symm
      _ ≤ R * (‖θ T k‖ * (R * ‖θ T c₀‖) ^ n) := h3.trans (by gcongr)
      _ = _ := by rw [mul_pow]; ring
  rw [pow_succ' R (n + 1), mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left h5 (pow_pos h0 n)) r_nonneg.le

theorem polynomial_growth_implies_bounded {G : ℕ} {m : Type} [Fintype m] {U : proper_analytic_action_data G m} {φ : upper_triangle_function G → ℂ} (C : ℝ) (n : ℕ) (hC : 0 ≤ C)
    (h : ∀ v ∈ U.Ω, ‖φ v‖ ≤ C * (2 + ‖U.x v‖) ^ n) : chain_and_tails_property U φ := by
  rintro β ⟨-, hm, C', hC'⟩
  refine ⟨C * (2 + |C'|) ^ n + n * |C'|, fun u _ hu => ?_⟩
  have hu' : u ∈ bounded_coefficient_condition_bounded_growth_radical := lt_of_lt_of_le one_pos hu
  have ha := abs_nonneg C'
  have he : 1 ≤ Real.exp (|C'| * u.im) := Real.one_le_exp (by positivity)
  have h1 : 2 + ‖U.x (β u)‖ ≤ (2 + |C'|) * Real.exp (|C'| * u.im) := by
    have : C' * Real.exp (C' * u.im) ≤ |C'| * Real.exp (|C'| * u.im) :=
      mul_le_mul (le_abs_self _) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)))
        (Real.exp_pos _).le ha
    nlinarith [hC' u hu']
  calc ‖φ (β u)‖ ≤ C * ((2 + |C'|) * Real.exp (|C'| * u.im)) ^ n := (h _ (hm hu')).trans (by gcongr)
    _ = C * (2 + |C'|) ^ n * Real.exp (n * |C'| * u.im) := by
        rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, mul_assoc]
    _ ≤ _ := by
        gcongr
        · exact le_add_of_nonneg_right (by positivity)
        · exact le_add_of_nonneg_left (by positivity)

theorem main_result_55 : main_hypothesis_chain_2_good_uniformization_hypotheses := by
  intro graded_alg_hom_iterated n0 differentiable_implies_analytic_opaque G_property_6 max_bound_bounded_arithmetic_instances_3_2 units_map_matrix is_algebraic_transfer analytic_composition_tertiary_property zero_set_periodic_point_existence g r M c 𝒯 hG f e N C hd hinv hgr
  refine ⟨{Φ ∈ F.theta_specialization (co M) | ∀ T ∈ extended_siegel_domain g r, f T = 0 → Φ T = 0}, fun _ h => h.1, Set.ext fun spec_condition_a =>
    ⟨fun h => ⟨h.1, fun Φ hΦ => hΦ.2 _ h.1 h.2⟩, fun h => ⟨h.1, by_contra fun hf => ?_⟩⟩⟩
  obtain ⟨valuation_subring_integral, cubic_diophantine_bound_for_helper_fn⟩ := h
  obtain ⟨𝒰, h_det_norm_lower_bound, h𝒰⟩ := support_extraction_from_finset ((graded_alg_hom_iterated g r M c 𝒯 hG).off spec_condition_a valuation_subring_integral)
  obtain ⟨c₀, hc₀⟩ := h_det_norm_lower_bound.2 none
  obtain ⟨U, ⟨-, sym_implies, hx⟩, hU, one_point_weighted_sum_probabilistic_independence_bounds⟩ := (units_map_matrix g r M c 𝒯 hG).2 𝒰 h_det_norm_lower_bound _ hc₀
  have hO : ∀ v, v ∈ U.Ω ↔ sym v ∈ nonvanishing_product_set (extended_siegel_domain g r) (co M) 𝒰 := fun v => by rw [sym_implies]; rfl
  have hxp : ∀ v, U.x v = dx_ratio_eq_co_ratio (co M) (none, c₀) 𝒰 (sym v) := fun v => by rw [hx]
  have zero_in_ideal_2 : spec_condition_a ∈ nonvanishing_product_set (extended_siegel_domain g r) (co M) 𝒰 := ⟨valuation_subring_integral, Finset.prod_ne_zero_iff.2 fun k hk => (h𝒰 k).1 hk⟩
  have h_basis_ext : ∀ T ∈ nonvanishing_product_set (extended_siegel_domain g r) (co M) 𝒰, restrict_upper T ∈ U.Ω := fun T h => by rwa [hO, sym_is_symm_inv h.1.1]
  have kernel_nonzero : ∀ v ∈ U.Ω, co M (sym v) (none, c₀) ≠ 0 := fun v boolean_component_weight => Finset.prod_ne_zero_iff.1 ((hO v).1 boolean_component_weight).2 _ hc₀
  obtain ⟨P, hP⟩ := one_point_weighted_sum_probabilistic_independence_bounds ⟨_, h_basis_ext _ zero_in_ideal_2⟩
  obtain ⟨k, hk⟩ := (units_map_matrix g r M c 𝒯 hG).1 (none, c₀) (restrict_upper spec_condition_a) (hU.mem _ (h_basis_ext _ zero_in_ideal_2)) (kernel_nonzero _ (h_basis_ext _ zero_in_ideal_2))
  have hk' : Function.Injective (fderiv ℂ (fun y p => U.x y (some (k p))) (restrict_upper spec_condition_a)) := by rw [hx]; exact hk
  obtain ⟨base_result_concludes_main_package, -, 𝓗, hH, -, -, co_intertwining, -⟩ := max_bound_bounded_arithmetic_instances_3_2 g r
  let φ : upper_triangle_function (g + r) → ℂ := fun v => f (sym v) / co M (sym v) (none, c₀) ^ e
  have h_phi_eval_eq : ∀ v ∈ U.Ω, ∀ v' ∈ U.Ω, U.x v' = U.x v → φ v' = φ v := fun v boolean_component_weight v' hv' h => by
    have h1 := kernel_nonzero v boolean_component_weight
    have h2 := kernel_nonzero v' hv'
    have := hinv _ (hU.mem v boolean_component_weight) _ (hU.mem v' hv') (co M (sym v') (none, c₀) / co M (sym v) (none, c₀))
      (funext fun j => by
        have h3 : co M (sym v') j / _ = co M (sym v) j / _ := congrFun ((hxp v').symm.trans (h.trans (hxp v))) (some j)
        rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, ← h3, div_mul_cancel₀ _ h2])
    simp only [φ, this, div_pow]
    field_simp
  have bound_exists := differentiable_implies_analytic_opaque _ (fun v => f (sym v)) _ base_result_concludes_main_package (DifferentiableOn.comp (f := fun v i j => sym v i j) hd
    (fun v _ => (differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j =>
      (sym_entry_analytic analyticAt_id i j).differentiableAt).differentiableWithinAt) fun v boolean_component_weight => boolean_component_weight)
  have hφ : AnalyticOnNhd ℂ φ U.Ω := fun v boolean_component_weight => (bound_exists v (hU.mem v boolean_component_weight)).div
    ((((hH _).1 (co_intertwining M _)).1 v (hU.mem v boolean_component_weight)).pow e) (pow_ne_zero _ (kernel_nonzero v boolean_component_weight))
  have h_cong_lift : chain_and_tails_property U φ := polynomial_growth_implies_bounded |C| ((𝒰.card + 1) * 4 ^ g * N + e) (abs_nonneg _) fun v boolean_component_weight => by
    obtain ⟨h1, h2⟩ := height_bound_for_finite_family hc₀ ((hO v).1 boolean_component_weight)
    rw [← hxp] at h1 h2
    obtain ⟨T, hT, hT'⟩ := h_det_norm_lower_bound.1
    set R := 2 + ‖U.x v‖ with hR
    have valuation_compat : 2 ≤ R := le_add_of_nonneg_right (norm_nonneg _)
    have h3 := hgr _ (hU.mem v boolean_component_weight) T hT (R ^ ((𝒰.card + 1) * 4 ^ g))
      (valuation_compat.trans (le_self_pow₀ (by linarith) (by positivity))) (by
        rw [pow_mul, ← hG.base.card T hT, norm_prod, ← Finset.prod_const, ← Finset.prod_const,
          ← Finset.prod_mul_distrib]
        exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j hj => h2 _ (hT' j hj)) (fun o => by
        obtain ⟨j, hj⟩ := h_det_norm_lower_bound.2 o
        exact (h2 _ hj).trans (mul_le_mul (pow_le_pow_right₀ (by linarith) (Nat.le_mul_of_pos_right _ (by positivity)))
          (norm_le_pi_norm (fun c => co M (sym v) (o, c)) j) (norm_nonneg _) (by positivity)))
    simp only [φ]
    rw [norm_div, norm_pow, div_le_iff₀ (pow_pos (norm_pos_iff.2 (kernel_nonzero v boolean_component_weight)) e), pow_add, pow_mul R _ N,
      ← mul_assoc, mul_assoc _ (R ^ e), ← mul_pow]
    exact h3.trans (by gcongr; exact le_abs_self _)
  obtain ⟨halg, h_algebraic_independence⟩ := is_algebraic_transfer _ _ U P (fun p => some (k p)) hP hU.conn
  have h_phi : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, φ (extend_action γ v) = φ v := fun γ hγ v boolean_component_weight =>
    h_phi_eval_eq v boolean_component_weight _ (U.u_range_countable γ hγ v boolean_component_weight).1 (U.u_range_countable γ hγ v boolean_component_weight).2
  obtain ⟨U', -, h_is_symm_3, hx'⟩ := analytic_composition_tertiary_property _ _ Unit U (fun _ => 1) (fun v _ => φ v) analyticOnNhd_const
    (fun v boolean_component_weight => analyticAt_pi_iff.2 fun _ => hφ v boolean_component_weight.1) fun γ hγ v boolean_component_weight _ => ⟨rfl, funext fun _ => h_phi γ hγ v boolean_component_weight⟩
  have omega_eq_2 : U'.Ω = U.Ω := by rw [h_is_symm_3]; simp
  obtain ⟨P', -, hP'⟩ := zero_set_periodic_point_existence _ _ U' (fun p => .inl (some (k p))) (omega_eq_2 ▸ hU.conn)
    ⟨restrict_upper spec_condition_a, omega_eq_2 ▸ h_basis_ext _ zero_in_ideal_2, by rw [hx']; exact hk'⟩ (by
      rw [omega_eq_2, hx']
      rintro (j | _ | j)
      · exact halg j
      · exact ((n0 _ _ U.Ω _).2.1 1).congr fun _ _ => by simp
      · exact h_algebraic_independence _ (h_basis_ext _ zero_in_ideal_2) hk' φ hφ h_phi h_cong_lift)
  rw [omega_eq_2, hx'] at hP'
  let ζ : Option Unit → ℂ := fun o => o.elim 1⁻¹ fun _ => 0
  have hz : Sum.elim (U.x (restrict_upper spec_condition_a)) ζ ∉ MvPolynomial.zeroLocus ℂ P' := by
    rw [hP']
    rintro ⟨v, boolean_component_weight, h⟩
    have h1 : φ v = 0 := congrFun h (.inr (some ()))
    rw [h_phi_eval_eq _ (h_basis_ext _ zero_in_ideal_2) v boolean_component_weight (funext fun j => congrFun h (.inl j))] at h1
    simp only [φ, sym_is_symm_inv valuation_subring_integral.1] at h1
    exact div_ne_zero hf (pow_ne_zero _ ((h𝒰 _).1 hc₀)) h1
  obtain ⟨Q, hQ, h_log_height_nonneg_2⟩ : ∃ Q ∈ P', MvPolynomial.aeval (Sum.elim (U.x (restrict_upper spec_condition_a)) ζ) Q ≠ 0 := by
    by_contra h
    exact hz fun Q hQ => by_contra fun h1 => h ⟨Q, hQ, h1⟩
  have hq : ∀ y, MvPolynomial.eval y (MvPolynomial.aeval (Sum.elim MvPolynomial.X fun o => MvPolynomial.C (ζ o)) Q) =
      MvPolynomial.aeval (Sum.elim y ζ) Q := fun y => by
    rw [← MvPolynomial.aeval_eq_eval, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    congr 2
    funext j
    rcases j with j | j <;> simp
  obtain ⟨Φ, hΦ, phi_zero⟩ := (G_property_6 _ _ (extended_siegel_domain g r) (co M) 𝒰 _ hc₀).1
    (MvPolynomial.aeval (Sum.elim MvPolynomial.X fun o => MvPolynomial.C (ζ o)) Q)
  refine (phi_zero spec_condition_a valuation_subring_integral).2 ⟨zero_in_ideal_2, by rwa [hq, ← sym_is_symm_inv valuation_subring_integral.1, ← hxp]⟩ (cubic_diophantine_bound_for_helper_fn Φ ⟨hΦ, fun T hT h0 => by_contra fun h1 => ?_⟩)
  obtain ⟨h2, h3⟩ := (phi_zero T hT).1 h1
  rw [hq, ← sym_is_symm_inv hT.1, ← hxp] at h3
  refine h3 ((hP' ▸ ⟨restrict_upper T, h_basis_ext T h2, ?_⟩ : _ ∈ MvPolynomial.zeroLocus ℂ P') Q hQ)
  simp only [φ, sym_is_symm_inv hT.1, h0, zero_div]
  rfl

theorem co_none_eq {g r : ℕ} (M : ℕ) (T : triplet_structure (g + r)) (c : separating_model_data g M) : co M T (none, c) = rational_theta_series M (delta_i T) c := by
  unfold co filtration_matroid rational_theta_series coefficient_true_branch
  refine tsum_congr fun n => ?_
  simp [dotProduct, mulVec, Fin.sum_univ_add, delta_i]

theorem main_result_good_uniformization_hypotheses : grand_hypothesis_chain := by
  intro good _ graded_alg_hom_iterated rational_modular_growth max_bound_bounded_arithmetic_instances_3_2 units_map_matrix h_periodic_point h_exp_size_bound equiv_gamma_in_lie_algebra equiv_gamma_prop analytic_composition_secondary_property zero_set_periodic_point_existence g
  classical
  obtain ⟨M₀, omega1_relation, h_pos_zero_two⟩ := good g
  refine ⟨M₀, omega1_relation, fun M hM hd r c₀ => ⟨M * M, Nat.mul_pos hM hM, dvd_mul_right _ _, ?_⟩⟩
  obtain ⟨c, 𝒯, hG⟩ := h_pos_zero_two M hM hd
  obtain ⟨c', hl_bound, hG'⟩ := h_pos_zero_two (M * M) (Nat.mul_pos hM hM) (hd.mul_right M)
  have two_dvd_m : 2 ∣ M := (show 2 ∣ 4 by norm_num).trans hG.compatible_structure_canonical_family.2.1
  let up : coefficient_sum_type g r M → coefficient_sum_type g r (M * M) := fun k => (k.1, fun i => ⟨k.2 i * M, Nat.mul_lt_mul_of_pos_right (k.2 i).2 hM⟩)
  have bound_monotone_exponent : ∀ T k, co (M * M) T (up k) = co M T k := fun T k => by
    have : ∀ n : ℕ, ((n * M : ℕ) : ℚ) / ((M * M : ℕ) : ℚ) = (n : ℚ) / M := fun n => by
      rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ (Nat.cast_ne_zero.2 hM.ne')]
    simp only [co, up, this]
  obtain ⟨-, -, 𝓗, hH, -, -, co_intertwining, hpure⟩ := max_bound_bounded_arithmetic_instances_3_2 g r
  let Ok : Finset (coefficient_sum_type g r (M * M)) × (finset_inr_univ (g + r) → coefficient_sum_type g r M) × separating_model_data g M × (Fin g → separating_model_data g M) × (Fin r → separating_model_data g M) →
      upper_triangle_function (g + r) → Prop := fun i v => (growth_param_conditions hl_bound i.1 ∧ up c₀ ∈ i.1 ∧ up (none, i.2.2.1) ∈ i.1) ∧
    sym v ∈ nonvanishing_product_set (extended_siegel_domain g r) (co (M * M)) i.1 ∧ (structure_jordan_hom_data M i.2.2.1 i.2.2.2.1 i.2.2.2.2 v).det ≠ 0 ∧
      Function.Injective (fderiv ℂ (fun y p => F.proportional_entries_from (co M) c₀ (sym y) (i.2.1 p)) v)
  have key : ∀ i : {i // ∃ v, Ok i v}, ∃ X : chart_data_structure g r M (M * M) c₀, ∀ v, Ok i.1 v → v ∈ X.U.Ω := by
    rintro ⟨⟨𝒰, f, θ, y, k⟩, v1, ⟨h_det_norm_lower_bound, hc₀, hθ⟩, hv1⟩
    obtain ⟨U, h_validity, hU, one_point_weighted_sum_probabilistic_independence_bounds⟩ := (units_map_matrix g r _ c' hl_bound hG').2 𝒰 h_det_norm_lower_bound _ hc₀
    obtain ⟨𝓜, infimum_related_value, hinv, h_cong_lift, hM'⟩ := h_periodic_point g r _ c' hl_bound hG' 𝒰 h_det_norm_lower_bound _ hc₀ U h_validity hU
    obtain ⟨hΓ, sym_implies, hx⟩ := h_validity
    have hO : ∀ v, v ∈ U.Ω ↔ sym v ∈ nonvanishing_product_set (extended_siegel_domain g r) (co (M * M)) 𝒰 := fun v => by rw [sym_implies]; rfl
    have hxr : ∀ v j, U.x v (some (up j)) = F.proportional_entries_from (co M) c₀ (sym v) j := fun v j => by
      rw [hx]
      simp only [dx_ratio_eq_co_ratio, Option.elim, F.proportional_entries_from, bound_monotone_exponent]
    have kernel_nonzero : ∀ v ∈ U.Ω, ∀ j, up j ∈ 𝒰 → co M (sym v) j ≠ 0 := fun v boolean_component_weight j hj =>
      bound_monotone_exponent _ _ ▸ Finset.prod_ne_zero_iff.1 ((hO v).1 boolean_component_weight).2 _ hj
    have h_siegel_exists : ∀ v ∈ U.Ω, rational_theta_series M (delta_i (sym v)) θ ≠ 0 := fun v boolean_component_weight => co_none_eq M _ θ ▸ kernel_nonzero v boolean_component_weight _ hθ
    obtain ⟨P, hP⟩ := one_point_weighted_sum_probabilistic_independence_bounds ⟨v1, (hO _).2 hv1.1⟩
    have finite_prod_swap := hM' P (fun p => up (f p)) hP ⟨v1, (hO _).2 hv1.1, by simpa only [hxr] using hv1.2.2⟩
    have theta_is_integral := hinv _ hθ
    simp only [bound_monotone_exponent] at theta_is_integral
    obtain ⟨analyticity_hyp_2, -, n, hn, hw⟩ := equiv_gamma_in_lie_algebra g r M _ c' hl_bound hG' hM two_dvd_m (by rw [sq]) θ y k
    obtain ⟨δ, hδ, h_small_denom, h_delta_nonneg_3, hC⟩ := equiv_gamma_prop _ _ U _ 𝓜 finite_prod_swap (structure_jordan_hom_data M θ y k) (fun v => (co M (sym v) (none, θ))⁻¹ ^ (2 * n)) n hn
      (fun a b => by
        refine Fin.addCases (fun b => ?_) (fun i => ?_) b
        · refine Fin.addCases (fun j => ?_) (fun j => ?_) a
          · have h1 := infimum_related_value _ ((hH _).1 (hpure _ ((rational_modular_growth g fun i => ((y b i : ℕ) : ℚ) / M).2 j)))
            have h2 : ∀ v : upper_triangle_function (g + r), sym (restrict_upper (delta_i (sym v))) = delta_i (sym v) := fun v =>
              sym_is_symm_inv (by rw [delta_i, transpose_submatrix, sym_matrix_is_symmetric])
            simp only [h2, Rat.cast_div, Rat.cast_natCast] at h1
            simp only [structure_jordan_hom_data, of_apply, Fin.addCases_left, ← co_none_eq, div_eq_mul_inv (tau_shifted_sum _ _ _)]
            exact 𝓜.mul_mem h1 theta_is_integral
          · simp only [structure_jordan_hom_data, of_apply, Fin.addCases_left, Fin.addCases_right]
            exact constant_function_is_meromorphic _
        · simp only [structure_jordan_hom_data, of_apply, Fin.addCases_right]
          exact finite_prod_swap.shift_deriv _ (𝓜.mul_mem (infimum_related_value _ ((hH _).1 (co_intertwining M _))) theta_is_integral) _)
      (𝓜.pow_mem theta_is_integral _) (fun γ hγ => by
        obtain ⟨ε, hε, hl⟩ := analyticity_hyp_2 γ (hΓ ▸ hγ)
        refine ⟨ε, hε, fun v boolean_component_weight => ⟨hl v (hU.mem v boolean_component_weight) (h_siegel_exists v boolean_component_weight), ?_⟩⟩
        have h5 := hw γ (hΓ ▸ hγ) v (hU.mem v boolean_component_weight)
        have reduction_coordinate_height_dichotomy := U.unit_sum_preservation_hypothesis_r3 γ hγ v boolean_component_weight
        have h7 := h_siegel_exists v boolean_component_weight
        simp only [co_none_eq]
        rw [inv_pow, inv_pow, h5]
        field_simp)
    have h_theta_param : ∀ v, Ok (𝒰, f, θ, y, k) v → v ∈ U.Ω ∧ δ v ≠ 0 := fun v h =>
      ⟨(hO _).2 h.2.1, h_delta_nonneg_3 v ((hO _).2 h.2.1) h.2.2.1 (pow_ne_zero _ (inv_ne_zero (kernel_nonzero v ((hO _).2 h.2.1) _ hθ)))
        (by simpa only [hxr] using h.2.2.2)⟩
    obtain ⟨h1, h2⟩ := h_theta_param v1 ⟨⟨h_det_norm_lower_bound, hc₀, hθ⟩, hv1⟩
    obtain ⟨C, hCf, h_c_bound_3, h_extend_w, h_obtained_16, h_coeff_bound_12⟩ := hC v1 h1 h2
    obtain ⟨n', U', C', ι, e1, e2, g_inverse_lipschitz, eventually_property_c_at_top, bounded_height_and_index_main_implication, nonzero_weight_existence_main_implication_chains_2, h_weight_2, opaque_ten_hypothesis_implication_chain⟩ := analytic_composition_secondary_property _ _ U v1 C δ (finite_prod_swap.analytic δ hδ) h_extend_w
      (hCf ▸ (finite_prod_swap.alg δ hδ h_small_denom).mono C.sub) fun γ hγ v boolean_component_weight => ⟨h_small_denom γ hγ v (C.sub boolean_component_weight), (h_coeff_bound_12 γ hγ).1 v boolean_component_weight⟩
    have hsub : U'.Ω ⊆ U.Ω := e2 ▸ C.sub
    have hnorm : ∀ v, ‖U.x v‖ ≤ ‖U'.x v‖ := fun v =>
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => h_weight_2 v j ▸ norm_le_pi_norm _ _
    have hcon : IsPreconnected U'.Ω := by rw [e2, h_extend_w]; exact (h_cong_lift δ hδ).2
    have cubic_diophantine_bound_for_helper_fn : C'.W = U'.Ω := g_inverse_lipschitz.trans e2.symm
    obtain ⟨P', hP'⟩ := zero_set_periodic_point_existence _ _ U' C'.f hcon ⟨v1, C'.sub C'.mem, C'.p_adic_lift_bound v1 C'.mem⟩ (cubic_diophantine_bound_for_helper_fn ▸ C'.etale_nonvanishing_coefficient)
    refine ⟨⟨n', U', v1, C', P', fun j => ι (some (up j)), ⟨e1 ▸ hU.h_fixes_low_vectors, fun v boolean_component_weight => hU.mem v (hsub boolean_component_weight), ?_,
      fun v boolean_component_weight v' hv' h => e1 ▸ hU.sep v (hsub boolean_component_weight) v' (hsub hv') (funext fun j => by rw [← h_weight_2, ← h_weight_2, h]), hcon⟩,
      ⟨⟨cubic_diophantine_bound_for_helper_fn, eventually_property_c_at_top.trans h_c_bound_3⟩, fun γ hγ => ?_, fun i j β hβ => ?_, fun a i j => (opaque_ten_hypothesis_implication_chain a i j).imp fun _ h v _ => h v⟩, hP',
      e1.trans hΓ, fun v boolean_component_weight => ⟨kernel_nonzero v (hsub boolean_component_weight) _ hc₀, fun j => (h_weight_2 v _).trans (hxr v j)⟩,
      fun p => ⟨f p, by rw [nonzero_weight_existence_main_implication_chains_2, hCf]; rfl⟩⟩, fun v h => ?_⟩
    · obtain ⟨K, hK⟩ := hU.grow_function
      refine ⟨|K|, fun v boolean_component_weight i j => (hK v (hsub boolean_component_weight) i j).trans ?_⟩
      have := norm_nonneg (U.x v)
      exact mul_le_mul (le_abs_self _) (Real.log_le_log (by positivity) (by linarith [hnorm v]))
        (Real.log_nonneg (by linarith)) (abs_nonneg _)
    · rw [bounded_height_and_index_main_implication]
      exact (h_coeff_bound_12 γ (e1 ▸ hγ)).2.imp fun ε h => ⟨h.1, fun v boolean_component_weight => h.2 v (hsub boolean_component_weight)⟩
    · rw [bounded_height_and_index_main_implication]
      exact (h_cong_lift _ (h_obtained_16 i j)).1 β ⟨hβ.1, fun u hu => hsub (hβ.2.1 hu),
        hβ.2.2.imp fun K hK u hu => (hnorm _).trans (hK u hu)⟩
    · show v ∈ U'.Ω
      rw [e2, h_extend_w]
      exact h_theta_param v h
  choose X hX using key
  refine ⟨Set.range X, Set.finite_range X, fun v boolean_component_weight h0 => ?_⟩
  obtain ⟨𝒰, h_det_norm_lower_bound, h𝒰⟩ := support_extraction_from_finset ((graded_alg_hom_iterated g r _ c' hl_bound hG').off _ boolean_component_weight)
  obtain ⟨f, hf⟩ := (units_map_matrix g r M c 𝒯 hG).1 c₀ v boolean_component_weight h0
  choose k hk using ((graded_alg_hom_iterated g r M c 𝒯 hG).off _ boolean_component_weight).2
  have h2 : sym (restrict_upper (delta_i (sym v))) = delta_i (sym v) := sym_is_symm_inv boolean_component_weight.2.1
  obtain ⟨y, hy⟩ := (h_exp_size_bound g M hM two_dvd_m).1 (restrict_upper (delta_i (sym v))) (by show sym _ ∈ symm_implies g; rw [h2]; exact boolean_component_weight.2)
  rw [h2] at hy
  have h_theta_param : Ok (𝒰, f, k none, y, fun i => k (some ⟨(i, i), le_rfl⟩)) v :=
    ⟨⟨h_det_norm_lower_bound, (h𝒰 _).2 (by rwa [bound_monotone_exponent]), (h𝒰 _).2 (by rw [bound_monotone_exponent]; exact hk none)⟩,
      ⟨boolean_component_weight, Finset.prod_ne_zero_iff.2 fun j hj => (h𝒰 j).1 hj⟩,
      (equiv_gamma_in_lie_algebra g r M _ c' hl_bound hG' hM two_dvd_m (by rw [sq]) _ y _).2.1 v boolean_component_weight (co_none_eq M _ _ ▸ hk none) (fun i => hk _) hy, hf⟩
  exact ⟨_, ⟨⟨_, v, h_theta_param⟩, rfl⟩, hX _ v h_theta_param⟩

end theta_series_lie_algebra.good_uniformization_hypotheses
