import Proofs.hahn_series_algebra_map
import Proofs.germ_structure_implications

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.germ_structure_main_theorem

open coefficient_bundle (pair_with_step_bound)
open root_continuation_monodromy (root_continuity_axiom puiseux_root_resolution)
open coefficient_bundle (pair_with_step_bound)
open root_continuation_monodromy (root_continuity_axiom puiseux_root_resolution)
open Set Filter Topology Metric IsLocalRing Cone
open scoped LaurentSeries

namespace valuation_power_properties

section Maps

variable {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ}

theorem map_mul' (ρ : R →+* R') (x y : R⸨X⸩) : (x * y).map ρ = x.map ρ * y.map ρ :=
  HahnSeries.map_mul (ρ : R →ₙ+* R')

theorem map_preserves_span_valuation_power_approximation (C : step_function_structure_matrix_step_filtration_foundations R g) (ρ : R →+* R') {y : R⸨X⸩}
    (hy : y ∈ Submodule.span R (Set.range C.f)) :
    y.map ρ ∈ Submodule.span R' (Set.range (C.map ρ).f) := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact Submodule.subset_span ⟨j, rfl⟩
  | zero =>
    have h : (0 : R⸨X⸩).map ρ = 0 := by ext n; simp
    rw [h]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    have h : (x + y).map ρ = x.map ρ + y.map ρ := by ext n; simp
    rw [h]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    have h : (a • x).map ρ = ρ a • x.map ρ := by ext n; simp
    rw [h]; exact Submodule.smul_mem _ _ hx

theorem map_preserves_surjectivity {C : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.good_hypotheses) (ρ : R →+* R') : (C.map ρ).good_hypotheses where
  card := hC.card
  range := hC.range
  one := by
    show (C.f 0).map ρ = 1
    rw [hC.one]; ext n
    show ρ ((1 : R⸨X⸩).coeff n) = _
    rw [HahnSeries.coeff_one, HahnSeries.coeff_one]
    split_ifs <;> simp
  zero j hj := by
    show (C.f j).map ρ = 0
    rw [hC.zero j hj]; ext n; simp
  valuation_subring_span_decomposition j hj i hi := by
    show ρ ((C.f j).coeff _) = _
    rw [hC.valuation_subring_span_decomposition j hj i hi]; split_ifs <;> simp
  mul i j := by
    show (C.f i).map ρ * (C.f j).map ρ ∈ _
    rw [← map_mul']
    exact map_preserves_span_valuation_power_approximation C ρ (hC.mul i j)

theorem matrix_map_preserves_support {S₀ : Finset ℕ} {C : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.period_matrix_structure S₀) (ρ : R →+* R') :
    (C.map ρ).period_matrix_structure S₀ := by
  refine ⟨map_preserves_surjectivity hC.1 ρ, ?_, ⟨?_, ?_⟩, hC.2.2.2⟩
  · intro j w hw
    show ρ (C.c j w) = 0
    rw [hC.2.1 j w hw, map_zero]
  · ext n
    show ρ ((C.f (2 * g)).coeff n) = _
    rw [hC.2.2.1.1, HahnSeries.coeff_single, HahnSeries.coeff_single]
    split_ifs <;> simp
  · intro h hh hgp
    show ρ ((C.f (C.top + 2 * g - h)).coeff (-(C.top : ℤ))) = 0
    rw [hC.2.2.1.2 h hh hgp, map_zero]

end Maps

theorem small_is_unit_char_zero {K : Type} [Field K] [CharZero K] (g : ℕ) : IsUnit (small g : K) :=
  isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

section Values

variable {K : Type} [Field K] (O : ValuationSubring K) (s : Kˣ)

theorem valuation_of_power_valuation_power_properties (n : ℤ) : O.valuation ((s ^ n : Kˣ) : K) = O.valuation (s : K) ^ n := by
  rw [Units.val_zpow_eq_zpow_val, map_zpow₀]

theorem valuation_s_positive : 0 < O.valuation (s : K) :=
  zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 s.ne_zero)

variable {O s}

theorem valuation_power_ineq_iff (hs : O.valuation (s : K) < 1) (a b : ℤ) :
    O.valuation (s : K) ^ a ≤ O.valuation (s : K) ^ b ↔ b ≤ a :=
  zpow_le_zpow_iff_right_of_lt_one₀ (valuation_s_positive O s) hs

theorem valuation_power_injective (hs : O.valuation (s : K) < 1) {a b : ℤ}
    (h : O.valuation (s : K) ^ a = O.valuation (s : K) ^ b) : a = b :=
  le_antisymm ((valuation_power_ineq_iff hs b a).1 h.ge) ((valuation_power_ineq_iff hs a b).1 h.le)

theorem valuation_bound_comparison (hs : O.valuation (s : K) < 1) {ι ι' : Type} {a : ι → K} {b : ι' → K}
    {n n' : ℤ} (ha : valuation_attains_power O s a n) (hb : valuation_attains_power O s b n')
    (h : ∀ l, ∃ l', O.valuation (a l) ≤ O.valuation (b l')) : n' ≤ n := by
  obtain ⟨l, hl⟩ := ha.2
  obtain ⟨l', hl'⟩ := h l
  have h1 := (hl.symm.le.trans hl').trans (hb.1 l')
  rw [valuation_of_power_valuation_power_properties, valuation_of_power_valuation_power_properties] at h1
  exact (valuation_power_ineq_iff hs n n').1 h1

theorem valuation_scaled_family_iff (hs : O.valuation (s : K) < 1) {ι₀ ι₁ : Type} {a₀ : ι₀ → K} {a₁ : ι₁ → K}
    {n₀ n₁ : ℤ} (h₀ : valuation_attains_power O s a₀ n₀) (h₁ : valuation_attains_power O s a₁ n₁) (j : ℤ) (m : ℕ) :
    (∀ l', ∃ l, O.valuation (((s ^ j : Kˣ) : K) ^ m * a₁ l') ≤ O.valuation (a₀ l)) ↔
      n₀ ≤ j * m + n₁ := by
  have frame_derivative_formula : ∀ x, O.valuation (((s ^ j : Kˣ) : K) ^ m * x) =
      O.valuation (s : K) ^ (j * m) * O.valuation x := by
    intro x
    rw [map_mul, map_pow, valuation_of_power_valuation_power_properties, ← zpow_natCast, ← zpow_mul]
  rw [← valuation_power_ineq_iff hs (j * m + n₁) n₀, zpow_add₀ (valuation_s_positive O s).ne']
  constructor
  · intro h
    obtain ⟨l', hl'⟩ := h₁.2
    obtain ⟨l, hl⟩ := h l'
    rw [frame_derivative_formula, hl', valuation_of_power_valuation_power_properties] at hl
    exact hl.trans ((h₀.1 l).trans_eq (valuation_of_power_valuation_power_properties O s n₀))
  · intro h l'
    obtain ⟨l, hl⟩ := h₀.2
    refine ⟨l, ?_⟩
    rw [frame_derivative_formula, hl, valuation_of_power_valuation_power_properties]
    refine le_trans ?_ h
    have h2 := h₁.1 l'
    rw [valuation_of_power_valuation_power_properties] at h2
    exact mul_le_mul_right h2 _

theorem ring_endo_valuation_divisibility (hs : O.valuation (s : K) < 1) {τ : K →+* K} {M : ℕ}
    (hτ : ∀ a, O.valuation (τ a) = O.valuation a ^ M)
    (hd : ∀ a ≠ (0 : K), ∃ n : ℤ, O.valuation a = O.valuation ((s ^ n : Kˣ) : K))
    {ι : Type} {b : ι → K} {n : ℤ} (h : valuation_attains_power O s (τ ∘ b) n) : (M : ℤ) ∣ n := by
  obtain ⟨l, hl⟩ := h.2
  simp only [Function.comp_apply] at hl
  have hb : b l ≠ 0 := by
    intro h0
    rw [h0, map_zero, map_zero, valuation_of_power_valuation_power_properties] at hl
    exact (zpow_ne_zero n (valuation_s_positive O s).ne') hl.symm
  obtain ⟨k, hk⟩ := hd (b l) hb
  rw [hτ, hk, valuation_of_power_valuation_power_properties, valuation_of_power_valuation_power_properties, ← zpow_natCast, ← zpow_mul] at hl
  exact ⟨k, by rw [← valuation_power_injective hs hl]; ring⟩

theorem ring_endo_power_q_valuation {τ : K →+* K} {m q : ℕ} (hτ : ∀ a, O.valuation (τ a) = O.valuation a ^ (m * q))
    (hd : ∀ a ≠ (0 : K), ∃ n : ℤ, O.valuation a = O.valuation ((s ^ n : Kˣ) : K))
    (c : K) (hc : τ c ≠ 0) :
    ∃ n : ℤ, O.valuation (τ c) = O.valuation ((s ^ n : Kˣ) : K) ^ q := by
  have hc' : c ≠ 0 := by
    rintro rfl
    exact hc (map_zero τ)
  obtain ⟨k, hk⟩ := hd c hc'
  refine ⟨k * m, ?_⟩
  rw [hτ, hk, valuation_of_power_valuation_power_properties, valuation_of_power_valuation_power_properties, zpow_mul, zpow_natCast, ← pow_mul]

end Values

section l_function_analytic

variable {X : Type} {σ : ℂ → X} {φ φ' : X → ℝ} {a b : ℝ}

theorem approx_sub_valuation_power_properties (h : log_growth_condition_height_bound_conjectures_3 σ φ a) (h' : log_growth_condition_height_bound_conjectures_3 σ φ' b) :
    log_growth_condition_height_bound_conjectures_3 σ (φ - φ') (a - b) := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨c + c', ?_⟩
  filter_upwards [hc, hc'] with s h1 h2
  have e : (φ - φ') (σ s) - (a - b) * Real.log (‖s‖ ^ 2) =
      (φ (σ s) - a * Real.log (‖s‖ ^ 2)) - (φ' (σ s) - b * Real.log (‖s‖ ^ 2)) := by
    simp only [Pi.sub_apply]; ring
  rw [e]
  exact (abs_sub _ _).trans (add_le_add h1 h2)

theorem approx_smul_valuation_power_properties (k : ℝ) (h : log_growth_condition_height_bound_conjectures_3 σ φ a) : log_growth_condition_height_bound_conjectures_3 σ (k • φ) (k * a) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨|k| * c, ?_⟩
  filter_upwards [hc] with s h1
  have e : (k • φ) (σ s) - k * a * Real.log (‖s‖ ^ 2) =
      k * (φ (σ s) - a * Real.log (‖s‖ ^ 2)) := by
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [e, abs_mul]
  exact mul_le_mul_of_nonneg_left h1 (abs_nonneg k)

theorem log_norm_eventually_bounded_near_zero (B : ℝ) : ∀ᶠ s in 𝓝[≠] (0 : ℂ), Real.log (‖s‖ ^ 2) < B := by
  have hr : 0 < min 1 (Real.exp B) := lt_min one_pos (Real.exp_pos B)
  have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ ball (0 : ℂ) (min 1 (Real.exp B)) :=
    nhdsWithin_le_nhds (ball_mem_nhds 0 hr)
  filter_upwards [h1, self_mem_nhdsWithin] with s hs hs0
  rw [mem_ball, dist_zero_right] at hs
  have hpos : 0 < ‖s‖ := norm_pos_iff.2 (by simpa using hs0)
  have h_valuation_bound_8 : ‖s‖ < 1 := hs.trans_le (min_le_left _ _)
  have h_norm_lt_exp : ‖s‖ < Real.exp B := hs.trans_le (min_le_right _ _)
  rw [Real.log_lt_iff_lt_exp (by positivity)]
  nlinarith

theorem section_uniqueness (h : log_growth_condition_height_bound_conjectures_3 σ φ a) (h' : log_growth_condition_height_bound_conjectures_3 σ φ b) : a = b := by
  by_contra hab
  obtain ⟨c, hc⟩ := approx_sub_valuation_power_properties h h'
  have hd : 0 < |a - b| := abs_pos.2 (sub_ne_zero.2 hab)
  obtain ⟨s, hs1, pfaffian_as_determinant_of_submatrix⟩ := (hc.and (log_norm_eventually_bounded_near_zero (-((|c| + 1) / |a - b|)))).exists
  simp only [Pi.sub_apply, sub_self, zero_sub, abs_neg, abs_mul] at hs1
  have hq : 0 < (|c| + 1) / |a - b| := div_pos (by positivity) hd
  have hneg : Real.log (‖s‖ ^ 2) < 0 := by linarith
  rw [abs_of_neg hneg] at hs1
  have h3 : (|c| + 1) / |a - b| * |a - b| = |c| + 1 := div_mul_cancel₀ _ hd.ne'
  nlinarith [le_abs_self c]

end l_function_analytic

end valuation_power_properties

open valuation_power_properties

theorem valuation_power_properties : long_implication_chain_to_analytic_continuation_bound_germ_structure_main_theorem := by
  intro h_min_bound_2 h_intro_17 hGE bound_result_2 alg_map_in_oval h_intro_var_3 h_intro_var h_intro_11 h_size_param h_dichotomy_2 h_bounded_4 g S₀ Q co cell hg hD R _ _ _
    C len m n w X _ U ρ hC hm hR hU infimum_related_value σ hσ
  obtain ⟨G⟩ := hGE
  obtain ⟨h_field_embedding, hs1, hdisc, house_pow_le_pow_house, h_meromorphic_on⟩ := bound_result_2 G
  obtain ⟨product_triple_homomorphism, h_delta_bound_3⟩ := h_meromorphic_on R (ρ ∘ σ) fun a => ((h_min_bound_2 n X U hU).1 σ hσ).1 _ (infimum_related_value a)
  have aeval_homogeneous_scaling_span_integrality_transcendence : 0 < m * small g := Nat.mul_pos hm (Nat.pos_of_ne_zero (Nat.factorial_ne_zero _))
  obtain ⟨sc_inv_lam_pow_le_one, hτ1, h_pow_le_7⟩ := house_pow_le_pow_house (m * small g) aeval_homogeneous_scaling_span_integrality_transcendence
  have valuation_compat_4 : (C.map product_triple_homomorphism).good_hypotheses := map_preserves_surjectivity hC.1 product_triple_homomorphism
  obtain ⟨valuation_bound_submodule, valuation_bound_submodule_2, h_intro_64, r, C', g_nonzero_tau, h_submodule_result⟩ := (h_intro_var g hg).2 G (C.map product_triple_homomorphism) valuation_compat_4
  set ρ' : R →+* G.K := sc_inv_lam_pow_le_one.comp (h_intro_64.comp product_triple_homomorphism) with h_one_le_rho
  have hN : 0 < m * small g * valuation_bound_submodule := Nat.mul_pos aeval_homogeneous_scaling_span_integrality_transcendence valuation_bound_submodule_2
  have h_section_bundle_quotient_2 : G.structure_equivalence_section_bundle_quotient (ρ ∘ σ) (m * small g * valuation_bound_submodule) ρ' := by
    intro a
    show G.ι (sc_inv_lam_pow_le_one (h_intro_64 (product_triple_homomorphism a))) = _
    rw [hτ1 _ _ (g_nonzero_tau _ _ (h_delta_bound_3 a))]
    congr 1
    funext s
    simp only [Function.comp, pow_one, ← pow_mul]
  have h_measurable_2 : (C.map ρ').period_matrix_structure S₀ := matrix_map_preserves_support hC ρ'
  obtain ⟨h_bound_56, kernel_nonzero, h_o_exists⟩ := hR G.K ρ'
  have valuation_eq : Q.is_cone_point ((C.map ρ').pad_with_one co) := h_bound_56
  have h_smooth_number_bound : (C.map ρ').parametrizes_all fun a => (C' a).map sc_inv_lam_pow_le_one :=
    (h_intro_var g hg).1 G.K G.K (Fin r) sc_inv_lam_pow_le_one ((C.map product_triple_homomorphism).map h_intro_64) C' (small_is_unit_char_zero g)
      (map_preserves_surjectivity valuation_compat_4 h_intro_64) h_submodule_result
  obtain ⟨h_obtain_result_3, -, -, -⟩ := h_intro_11 g S₀ Q co cell hg hD G.K r (C.map ρ') _ h_measurable_2 valuation_eq h_smooth_number_bound
  obtain ⟨e, hb_component, hS1, hS2⟩ := h_size_param g S₀ Q co cell hg hD G.K r (C.map ρ') _ h_measurable_2 valuation_eq h_smooth_number_bound
    G.O G.s hs1 fun a j w' h => ring_endo_power_q_valuation h_pow_le_7 hdisc ((C' a).c j w') h
  obtain ⟨n0, l_pos, zero_in_ideal⟩ := alg_map_in_oval G R X ρ σ _ len ρ' (w 0) hN h_section_bundle_quotient_2 (kernel_nonzero 0)
  obtain ⟨n1, complexification_tensor_lift, h_comap_over⟩ := alg_map_in_oval G R X ρ σ _ len ρ' (w 1) hN h_section_bundle_quotient_2 (kernel_nonzero 1)
  obtain ⟨shift_two_2, hL2, h_extra_hypothesis_2⟩ := alg_map_in_oval G R X ρ σ _ len ρ' (w 2) hN h_section_bundle_quotient_2 (kernel_nonzero 2)
  obtain ⟨degree_triple, pade_approx_main, h_last_hypothesis⟩ := alg_map_in_oval G R X ρ σ _ len ρ' (w 3) hN h_section_bundle_quotient_2 (kernel_nonzero 3)
  have h_forall_k_j : ∀ {k : ℤ} {i : Fin 5}, valuation_attains_power G.O G.s (ρ' ∘ w i) k → (m : ℤ) ∣ k := by
    intro k i h
    have h' := ring_endo_valuation_divisibility (b := fun l => h_intro_64 (product_triple_homomorphism (w i l))) hs1 h_pow_le_7 hdisc h
    exact dvd_trans ⟨(small g : ℤ), by push_cast; ring⟩ h'
  have h_subalgebra_le := ((h_o_exists G.O).2 h_obtain_result_3).1
  have key : ∀ j : ℤ, -e ≤ j ↔ n0 ≤ j * m + n1 := fun j =>
    (hb_component j).symm.trans ((h_subalgebra_le _).trans (valuation_scaled_family_iff hs1 l_pos complexification_tensor_lift j m))
  have from_membership := (key (-e)).1 le_rfl
  have transfer_prop_a : ¬ n0 ≤ (-e - 1) * m + n1 := fun h => by
    have := (key _).2 h
    omega
  obtain ⟨a0, rfl⟩ := h_forall_k_j l_pos
  obtain ⟨a1, rfl⟩ := h_forall_k_j complexification_tensor_lift
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have t1 : a0 - a1 + e ≤ 0 := by
    by_contra hc
    have : (m : ℤ) * 1 ≤ m * (a0 - a1 + e) := mul_le_mul_of_nonneg_left (by omega) hm'.le
    nlinarith
  have t2 : 0 ≤ a0 - a1 + e := by
    by_contra hc
    have : (m : ℤ) * (a0 - a1 + e + 1) ≤ m * 0 := mul_le_mul_of_nonneg_left (by omega) hm'.le
    apply transfer_prop_a
    nlinarith
  have hdiff : (m : ℤ) * a0 - m * a1 = -e * m := by
    have : a0 - a1 = -e := by omega
    linear_combination (m : ℤ) * this
  have hψ : log_growth_condition_height_bound_conjectures_3 σ ((m : ℝ)⁻¹ • (masked_perturbed_ratio_flat_main_constructions ρ (w 0) - masked_perturbed_ratio_flat_main_constructions ρ (w 1)))
      ((m : ℝ)⁻¹ * (((m : ℤ) * a0 : ℤ) / ((m * small g * valuation_bound_submodule : ℕ) : ℝ) -
        ((m : ℤ) * a1 : ℤ) / ((m * small g * valuation_bound_submodule : ℕ) : ℝ))) :=
    approx_smul_valuation_power_properties _ (approx_sub_valuation_power_properties zero_in_ideal h_comap_over)
  refine ⟨?_, ?_⟩
  · obtain ⟨D, Φ, h_etale_chart_2, h_clearable_product, poly_eval_hypothesis, volume_zero, cell_bound⟩ := h_dichotomy_2 g S₀ Q co cell hg hD G.K r (C.map ρ') _
      h_measurable_2 valuation_eq h_smooth_number_bound G.O G.ev (G.s ^ e) h_field_embedding hS1 hS2
    obtain ⟨C'', hMod, h0⟩ := h_intro_var_3 G g _ e R C (ρ ∘ σ) ρ' D Φ hg hN hC.1 h_section_bundle_quotient_2 h_etale_chart_2 h_clearable_product poly_eval_hypothesis
    refine ⟨_, e, C'', hMod, by rw [h0]; exact volume_zero, ?_, ?_⟩
    · convert hψ using 1
      have hd' : ((m : ℤ) * a0 : ℝ) - (m : ℤ) * a1 = -e * m := by exact_mod_cast hdiff
      rw [← sub_div]
      push_cast at hd' ⊢
      rw [hd']
      field_simp
    · intro he destructured_hyp
      subst he
      have h_log_height_bound_15 := cell_bound (zpow_zero _) (h0 ▸ destructured_hyp)
      obtain ⟨l', hl'⟩ := ((h_o_exists G.O).2 h_obtain_result_3).2.1 h_log_height_bound_15
      have h23 : shift_two_2 = degree_triple :=
        le_antisymm (valuation_bound_comparison hs1 pade_approx_main hL2 (h_o_exists G.O).1) (valuation_bound_comparison hs1 hL2 pade_approx_main fun l => ⟨l', hl' l⟩)
      have h := approx_sub_valuation_power_properties h_extra_hypothesis_2 h_last_hypothesis
      rw [h23, sub_self] at h
      exact h
  · intro hθ
    have h23 : shift_two_2 = degree_triple := by
      have h := section_uniqueness (approx_sub_valuation_power_properties h_extra_hypothesis_2 h_last_hypothesis) hθ
      rw [← sub_div, div_eq_zero_iff] at h
      rcases h with h | h
      · exact_mod_cast sub_eq_zero.1 h
      · exact absurd h (Nat.cast_ne_zero.2 hN.ne')
    have h_log_height_bound_15 : Q.good_function_structure_probabilistic_independence_bounds ((C.map ρ').pad_with_one co) G.O := by
      apply ((h_o_exists G.O).2 h_obtain_result_3).2.2
      obtain ⟨l', hl'⟩ := pade_approx_main.2
      exact ⟨l', fun l => (hL2.1 l).trans (le_of_eq (by rw [h23]; exact hl'.symm))⟩
    obtain ⟨D, Φ, h_etale_chart_2, h_clearable_product, poly_eval_hypothesis, destructured_hyp⟩ := h_bounded_4 g S₀ Q co cell hg hD G.K r (C.map ρ') _
      h_measurable_2 valuation_eq h_smooth_number_bound G.O G.ev h_field_embedding h_log_height_bound_15
    have matroid_iso_2 : (C.map ρ').matroid_isomorphism (D.map G.O.subtype) (G.s ^ (0 : ℤ)) Φ := by
      rw [zpow_zero]; exact poly_eval_hypothesis
    obtain ⟨C'', hMod, h0⟩ := h_intro_var_3 G g _ 0 R C (ρ ∘ σ) ρ' D Φ hg hN hC.1 h_section_bundle_quotient_2 h_etale_chart_2 h_clearable_product matroid_iso_2
    exact ⟨_, C'', hMod, by rw [h0]; exact destructured_hyp⟩

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.germ_structure_main_theorem
