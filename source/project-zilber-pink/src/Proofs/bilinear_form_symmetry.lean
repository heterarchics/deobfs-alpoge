import Proofs.analytic_equiv_bounds

set_option autoImplicit false

open Complex Filter Topology Metric Function Function.Periodic Matrix
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function finset_inr_univ sym transcendence_flatness_framework bounded_coefficient_condition_bounded_growth_radical)

namespace matrix_quadratic_form_bounds.number_theoretic_transfer

local notation "I∞" => comap Complex.im atTop

theorem periodic_function_limit_upper_half_plane (h : ℝ) (hh : 0 < h) (w : ℂ → ℂ) (h_periodic : Periodic w h)
    (h_diff_on_upper_half : ∀ u : ℂ, 0 < u.im → DifferentiableAt ℂ w u) (h_im_positive : ∀ u : ℂ, 0 < u.im → 0 < (w u).im)
    (h_vanishing : ∀ u : ℂ, u.im ≤ 0 → w u = 0) : ∃ L : ℂ, 0 < L.im ∧ Tendsto w I∞ (𝓝 L) := by
  have kernel_nonzero : ∀ u : ℂ, w u + I ≠ 0 := fun u => by
    by_cases hu : 0 < u.im
    · intro h0
      have := h_im_positive u hu
      have h1 : (w u + I).im = 0 := by rw [h0]; simp
      simp at h1; linarith
    · rw [h_vanishing u (not_lt.1 hu)]; simp
  set c : ℂ → ℂ := fun u => (w u - I) / (w u + I) with hc
  have h_periodic_3 : Periodic c h := fun u => by simp only [hc, h_periodic u]
  have c_norm_lt_one : ∀ u : ℂ, 0 < u.im → ‖c u‖ < 1 := fun u hu => by
    have hasFDeriv_im_of_hasDerivAt := h_im_positive u hu
    rw [hc, norm_div, div_lt_one (norm_pos_iff.2 (kernel_nonzero u))]
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [sub_re, add_re, sub_im, add_im, I_re, I_im]
    nlinarith
  have hc_le : ∀ u : ℂ, ‖c u‖ ≤ 1 := fun u => by
    by_cases hu : 0 < u.im
    · exact (c_norm_lt_one u hu).le
    · simp [hc, h_vanishing u (not_lt.1 hu)]
  have h_diff_at : ∀ u : ℂ, 0 < u.im → DifferentiableAt ℂ c u := fun u hu =>
    ((h_diff_on_upper_half u hu).sub_const I).div ((h_diff_on_upper_half u hu).add_const I) (kernel_nonzero u)
  have h_hol : ∀ᶠ z in I∞, DifferentiableAt ℂ c z := by
    have : ∀ᶠ z : ℂ in I∞, 0 < z.im := tendsto_comap.eventually (eventually_gt_atTop 0)
    exact this.mono fun z hz => h_diff_at z hz
  have h_bd : BoundedAtFilter I∞ c := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun u => ?_)
    simpa using hc_le u
  have hnb : (comap Complex.im atTop).NeBot :=
    Filter.NeBot.comap_of_surj atTop_neBot (fun y => ⟨(y : ℂ) * I, by simp⟩)
  set G := cuspFunction h c with hG
  have h_min_spec : DifferentiableAt ℂ G 0 := differentiableAt_cuspFunction_zero hh h_periodic_3 h_hol h_bd
  have hlim : Tendsto c I∞ (𝓝 (G 0)) := tendsto_at_I_inf hh h_periodic_3 h_hol h_bd
  have h_g_bound : ∀ q : ℂ, q ∈ ball (0 : ℂ) 1 → q ≠ 0 → 0 < (invQParam h q).im ∧ G q = c (invQParam h q) := by
    intro q hq zero_character_bounded_denominator
    have integral_valued_implies_bounded_denominator : ‖q‖ < 1 := by simpa using hq
    refine ⟨?_, ?_⟩
    · rw [im_invQParam]
      have : Real.log ‖q‖ < 0 := Real.log_neg (norm_pos_iff.2 zero_character_bounded_denominator) integral_valued_implies_bounded_denominator
      have h2 : 0 < 2 * Real.pi := by positivity
      have : -h / (2 * Real.pi) < 0 := div_neg_of_neg_of_pos (by linarith) h2
      nlinarith
    · rw [hG, cuspFunction_eq_of_nonzero _ _ zero_character_bounded_denominator]
  have h_diff_on_2 : DifferentiableOn ℂ G (ball 0 1) := fun q hq => by
    by_cases zero_character_bounded_denominator : q = 0
    · subst zero_character_bounded_denominator; exact h_min_spec.differentiableWithinAt
    · obtain ⟨hasFDeriv_im_of_hasDerivAt, -⟩ := h_g_bound q hq zero_character_bounded_denominator
      have := differentiableAt_cuspFunction hh.ne' h_periodic_3 (h_diff_at _ hasFDeriv_im_of_hasDerivAt)
      rw [qParam_right_inv hh.ne' zero_character_bounded_denominator] at this
      exact this.differentiableWithinAt
  have h_g_zero_norm_lt_one : ‖G 0‖ < 1 := by
    have hle : ‖G 0‖ ≤ 1 := by
      have := hlim.norm
      exact le_of_tendsto this (Eventually.of_forall fun u => hc_le u)
    by_contra hnot
    have h1 : ‖G 0‖ = 1 := le_antisymm hle (not_lt.1 hnot)
    have hmax : IsMaxOn (norm ∘ G) (ball 0 1) 0 := fun q hq => by
      show ‖G q‖ ≤ ‖G 0‖
      rw [h1]
      by_cases zero_character_bounded_denominator : q = 0
      · rw [zero_character_bounded_denominator, h1]
      · obtain ⟨hasFDeriv_im_of_hasDerivAt, he⟩ := h_g_bound q hq zero_character_bounded_denominator; rw [he]; exact (c_norm_lt_one _ hasFDeriv_im_of_hasDerivAt).le
    have heq := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) 1).isPreconnected
      isOpen_ball h_diff_on_2 (mem_ball_self one_pos) hmax
    have hq : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by simp [mem_ball]; norm_num
    obtain ⟨hasFDeriv_im_of_hasDerivAt, he⟩ := h_g_bound _ hq (by norm_num)
    have := heq hq
    simp only [Function.const_apply] at this
    have h2 := c_norm_lt_one _ hasFDeriv_im_of_hasDerivAt
    rw [← he, this, h1] at h2
    exact lt_irrefl _ h2
  have h_one_minus_nonzero : (1 : ℂ) - G 0 ≠ 0 := fun h0 => by
    have : G 0 = 1 := by linear_combination -h0
    rw [this, norm_one] at h_g_zero_norm_lt_one; exact lt_irrefl _ h_g_zero_norm_lt_one
  refine ⟨I * ((1 + G 0) / (1 - G 0)), ?_, ?_⟩
  ·
    have hns : 0 < Complex.normSq (1 - G 0) := Complex.normSq_pos.2 h_one_minus_nonzero
    have hsq : Complex.normSq (G 0) < 1 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg (G 0)]
    have key : (I * ((1 + G 0) / (1 - G 0))).im = (1 - Complex.normSq (G 0)) / Complex.normSq (1 - G 0) := by
      rw [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, Complex.div_re, ← add_div]
      congr 1
      simp only [add_re, add_im, sub_re, sub_im, one_re, one_im, Complex.normSq_apply]
      ring
    rw [key]
    exact div_pos (sub_pos.2 hsq) hns
  · have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ u in I∞, w u = I * ((1 + c u) / (1 - c u)) := by
      have : ∀ᶠ z : ℂ in I∞, 0 < z.im := tendsto_comap.eventually (eventually_gt_atTop 0)
      refine this.mono fun u hu => ?_
      have h2 : (1 : ℂ) - c u ≠ 0 := fun h0 => by
        have : c u = 1 := by linear_combination -h0
        have := c_norm_lt_one u hu; rw [‹c u = 1›, norm_one] at this; exact lt_irrefl _ this
      rw [← mul_div_assoc, eq_div_iff h2, hc]
      field_simp [kernel_nonzero u]
      ring
    refine Tendsto.congr' (EventuallyEq.symm homogeneous_form_eval_diophantine_approximation_main_2) ?_
    exact tendsto_const_nhds.mul ((tendsto_const_nhds.add hlim).div (tendsto_const_nhds.sub hlim) h_one_minus_nonzero)


def unordered_pair_from_indices {g : ℕ} (k l : Fin g) : finset_inr_univ g :=
  if h : k ≤ l then ⟨(k, l), h⟩ else ⟨(l, k), le_of_not_ge h⟩

theorem sym_via_unordered_pair {g : ℕ} (x : upper_triangle_function g) (k l : Fin g) : sym x k l = x (unordered_pair_from_indices k l) := by
  unfold sym unordered_pair_from_indices; simp only [Matrix.of_apply]; split_ifs <;> rfl

theorem sym_is_symmetric_number_theoretic_transfer_3 {g : ℕ} (x : upper_triangle_function g) (k l : Fin g) : sym x k l = sym x l k := by
  rw [sym_via_unordered_pair, sym_via_unordered_pair]
  unfold unordered_pair_from_indices
  by_cases h1 : k ≤ l <;> by_cases h2 : l ≤ k
  · have : k = l := le_antisymm h1 h2
    subst this; rfl
  · simp [h1, h2]
  · simp [h1, h2]
  · exact absurd (le_of_not_ge h1) h2

def bilinear_form_sym {g : ℕ} (a b : Fin g → ℝ) (x : upper_triangle_function g) : ℂ := ∑ k, ∑ l, ((a k * b l : ℝ) : ℂ) * sym x k l

theorem bilinear_form_expansion_number_theoretic_transfer {g : ℕ} (a b : Fin g → ℝ) (x : upper_triangle_function g) :
    bilinear_form_sym (a + b) (a + b) x = bilinear_form_sym a a x + bilinear_form_sym b b x + 2 * bilinear_form_sym a b x := by
  have hs : bilinear_form_sym b a x = bilinear_form_sym a b x := by
    unfold bilinear_form_sym
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [sym_is_symmetric_number_theoretic_transfer_3 x l k]; push_cast; ring
  have e : bilinear_form_sym (a + b) (a + b) x = bilinear_form_sym a a x + bilinear_form_sym a b x + bilinear_form_sym b a x + bilinear_form_sym b b x := by
    unfold bilinear_form_sym
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    push_cast; ring
  rw [e, hs]; ring

theorem bilinear_form_single_index {g : ℕ} (x : upper_triangle_function g) (i j : Fin g) :
    bilinear_form_sym (Pi.single i 1) (Pi.single j 1) x = sym x i j := by
  unfold bilinear_form_sym
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [Pi.single_apply, hk]) (by simp)]
  rw [Finset.sum_eq_single j (fun l _ hl => by simp [Pi.single_apply, hl]) (by simp)]
  simp

theorem recover_sym_from_bilinear_form {g : ℕ} (x : upper_triangle_function g) (p : finset_inr_univ g) :
    x p = (bilinear_form_sym (Pi.single p.1.1 1 + Pi.single p.1.2 1) (Pi.single p.1.1 1 + Pi.single p.1.2 1) x -
      bilinear_form_sym (Pi.single p.1.1 1) (Pi.single p.1.1 1) x - bilinear_form_sym (Pi.single p.1.2 1) (Pi.single p.1.2 1) x) / 2 := by
  rw [bilinear_form_expansion_number_theoretic_transfer, bilinear_form_single_index x p.1.1 p.1.2]
  have : x p = sym x p.1.1 p.1.2 := by
    rw [sym_via_unordered_pair]; unfold unordered_pair_from_indices; rw [dif_pos p.2]
  rw [this]; ring

theorem bilinear_form_imaginary_part {g : ℕ} (x : upper_triangle_function g) (v : Fin g → ℝ) :
    (bilinear_form_sym v v x).im = star v ⬝ᵥ ((sym x).map im *ᵥ v) := by
  unfold bilinear_form_sym
  simp only [Complex.im_sum, star_trivial, dotProduct, Matrix.mulVec, Matrix.map_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [Complex.im_ofReal_mul]; ring

theorem bilinear_form_imaginary_positive {g : ℕ} (x : upper_triangle_function g) (hx : x ∈ transcendence_flatness_framework g) (v : Fin g → ℝ) (boolean_component_weight : v ≠ 0) : 0 < (bilinear_form_sym v v x).im := by
  rw [bilinear_form_imaginary_part]; exact (Matrix.posDef_iff_dotProduct_mulVec.1 hx.2).2 boolean_component_weight

theorem continuous_bilinear_form_on_function_space {g : ℕ} (v : Fin g → ℝ) : Continuous (fun x : upper_triangle_function g => bilinear_form_sym v v x) := by
  simp only [bilinear_form_sym, sym_via_unordered_pair]
  fun_prop

theorem sum_of_distinct_single_ne_zero {g : ℕ} (i j : Fin g) : (Pi.single i (1 : ℝ) + Pi.single j 1 : Fin g → ℝ) ≠ 0 := by
  intro h0
  have h1 := congrFun h0 i
  by_cases hij : j = i
  · subst hij; norm_num at h1
  · norm_num [Pi.single_apply, hij, Ne.symm hij] at h1

theorem exp_ratio_bounds {m : ℕ} (hm : 0 < m) (e : ℝ) (he : e = Real.exp (-2 * Real.pi * 1 / m)) :
    0 < 1 - e ∧ 1 ≤ (1 + e) / (1 - e) ∧ (1 + e) / (1 - e) ≤ 4 * m := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  set a : ℝ := 2 * Real.pi / m with ha
  have ha0 : 0 < a := by positivity
  have h_remainder_9 : e = Real.exp (-a) := by rw [he, ha]; congr 1; ring
  have he0 : 0 < e := by rw [h_remainder_9]; exact Real.exp_pos _
  have he1 : e < 1 := by
    have h := Real.exp_lt_exp.2 (show -a < 0 by linarith)
    rw [Real.exp_zero] at h
    rw [h_remainder_9]; exact h
  have h_idempotent_prop_2 : e * (1 + a) ≤ 1 := by
    have h1 : 1 + a ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
    have h2 : Real.exp (-a) * Real.exp a = 1 := by rw [← Real.exp_add]; simp
    rw [h_remainder_9]; nlinarith [Real.exp_pos (-a)]
  have integrality_from_condition : a * m = 2 * Real.pi := by rw [ha]; field_simp
  have hpi : 3 < Real.pi := Real.pi_gt_three
  refine ⟨by linarith, ?_, ?_⟩
  · rw [le_div_iff₀ (by linarith)]; linarith
  · rw [div_le_iff₀ (by linarith)]
    by_cases h_j_bound_2 : e ≤ 1 / 2
    · nlinarith
    · have h3 : e * m + 2 * Real.pi * e ≤ m := by nlinarith [h_idempotent_prop_2, integrality_from_condition, hm0]
      push_neg at h_j_bound_2
      nlinarith


theorem affine_transform : analytic_periodic_implication := by
  intro h_intro_48 intro_g g m β hβ hmaps hm hper
  have hh : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  let β' : ℂ → upper_triangle_function g := fun u => if 0 < u.im then β u else 0
  have beta_eq_on_upper : ∀ u : ℂ, 0 < u.im → β' u = β u := fun u hu => if_pos hu
  have beta_vanishes : ∀ u : ℂ, u.im ≤ 0 → β' u = 0 := fun u hu => if_neg (not_lt.2 hu)
  have h_periodic_2 : Periodic β' (m : ℝ) := fun u => by
    have e : ((m : ℝ) : ℂ) = (m : ℂ) := Complex.ofReal_natCast m
    by_cases hu : 0 < u.im
    · have hu' : 0 < (u + ((m : ℝ) : ℂ)).im := by simpa using hu
      rw [beta_eq_on_upper _ hu', beta_eq_on_upper _ hu, e]; exact hper u hu
    · have hu' : ¬ 0 < (u + ((m : ℝ) : ℂ)).im := by simpa using hu
      simp only [β', if_neg hu, if_neg hu']
  have h_le_min : ∀ u : ℂ, 0 < u.im → DifferentiableAt ℂ β' u := fun u hu => by
    have homogeneous_form_eval_diophantine_approximation_main_2 : β' =ᶠ[𝓝 u] β := by
      filter_upwards [(Complex.continuous_im.isOpen_preimage _ isOpen_Ioi).mem_nhds hu] with z hz
      exact beta_eq_on_upper z hz
    exact ((hβ u hu).differentiableAt).congr_of_eventuallyEq homogeneous_form_eval_diophantine_approximation_main_2
  have hw : ∀ v : Fin g → ℝ, v ≠ 0 → ∃ L : ℂ, 0 < L.im ∧ Tendsto (fun u => bilinear_form_sym v v (β' u)) I∞ (𝓝 L) :=
    fun v boolean_component_weight => periodic_function_limit_upper_half_plane (m : ℝ) hh _ (fun u => by simp only [h_periodic_2 u])
      (fun u hu => by
        have hd := h_le_min u hu
        have e : (fun u => bilinear_form_sym v v (β' u)) =
            fun u => ∑ k : Fin g, ∑ l : Fin g, ((v k * v l : ℝ) : ℂ) * β' u (unordered_pair_from_indices k l) := by
          funext u; simp only [bilinear_form_sym, sym_via_unordered_pair]
        rw [e]
        first
        | (apply DifferentiableAt.sum; intro k _; apply DifferentiableAt.sum; intro l _
           exact (differentiableAt_pi.1 hd _).const_mul _)
        | fun_prop)
      (fun u hu => by rw [beta_eq_on_upper u hu]; exact bilinear_form_imaginary_positive _ (hmaps hu) v boolean_component_weight)
      (fun u hu => by rw [beta_vanishes u hu]; simp [bilinear_form_sym, sym_via_unordered_pair])
  have hypothesis_name : ∀ p : finset_inr_univ g, ∃ ℓ : ℂ, Tendsto (fun u => β' u p) I∞ (𝓝 ℓ) := fun p => by
    obtain ⟨L1, -, h1⟩ := hw _ (sum_of_distinct_single_ne_zero p.1.1 p.1.2)
    obtain ⟨L2, -, h2⟩ := hw (Pi.single p.1.1 1) (by simp)
    obtain ⟨pade_approximation_main, -, h3⟩ := hw (Pi.single p.1.2 1) (by simp)
    refine ⟨(L1 - L2 - pade_approximation_main) / 2, ?_⟩
    have e : (fun u => β' u p) = fun u => (bilinear_form_sym (Pi.single p.1.1 1 + Pi.single p.1.2 1)
        (Pi.single p.1.1 1 + Pi.single p.1.2 1) (β' u) - bilinear_form_sym (Pi.single p.1.1 1) (Pi.single p.1.1 1) (β' u) -
        bilinear_form_sym (Pi.single p.1.2 1) (Pi.single p.1.2 1) (β' u)) / 2 := funext fun u => recover_sym_from_bilinear_form (β' u) p
    rw [e]; exact ((h1.sub h2).sub h3).div_const 2
  choose ℓ hℓ using hypothesis_name
  have h_ball_bound_3 : Tendsto β' I∞ (𝓝 ℓ) := tendsto_pi_nhds.2 hℓ
  have hnb : (comap Complex.im atTop).NeBot :=
    Filter.NeBot.comap_of_surj atTop_neBot (fun y => ⟨(y : ℂ) * I, by simp⟩)
  have h_mem_transcendence : ℓ ∈ transcendence_flatness_framework g := by
    refine ⟨Matrix.IsSymm.ext fun i j => sym_is_symmetric_number_theoretic_transfer_3 ℓ j i, Matrix.posDef_iff_dotProduct_mulVec.2 ⟨?_, fun ⦃x⦄ hx => ?_⟩⟩
    · exact Matrix.IsHermitian.ext fun i j => by simp [sym_is_symmetric_number_theoretic_transfer_3 ℓ i j]
    · obtain ⟨L, hL, hT⟩ := hw x hx
      have hT' : Tendsto (fun u => bilinear_form_sym x x (β' u)) I∞ (𝓝 (bilinear_form_sym x x ℓ)) :=
        ((continuous_bilinear_form_on_function_space x).tendsto ℓ).comp h_ball_bound_3
      have := tendsto_nhds_unique hT' hT
      rw [← bilinear_form_imaginary_part, this]; exact hL
  have h_intro_122 : structure_good_function β ℓ := by
    refine ⟨h_mem_transcendence, ?_⟩
    have h1 : Tendsto (fun y : ℝ => (y : ℂ) * I) atTop I∞ := by
      rw [tendsto_comap_iff]
      have : (Complex.im ∘ fun y : ℝ => (y : ℂ) * I) = id := funext fun y => by simp
      rw [this]; exact tendsto_id
    refine (h_ball_bound_3.comp h1).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    simp only [Function.comp_apply]
    rw [beta_eq_on_upper _ (by simpa using hy)]
  have h_vanishing_ext : ∀ p : finset_inr_univ g, Periodic (fun u => β' u p) (m : ℝ) := fun p u => congrFun (h_periodic_2 u) p
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ z : ℂ in I∞, 0 < z.im := tendsto_comap.eventually (eventually_gt_atTop 0)
  have non_splitting_chain : ∀ p : finset_inr_univ g, ∀ᶠ z in I∞, DifferentiableAt ℂ (fun u => β' u p) z := fun p =>
    homogeneous_form_eval_diophantine_approximation_main_2.mono fun z hz => differentiableAt_pi.1 (h_le_min z hz) p
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ p : finset_inr_univ g, BoundedAtFilter I∞ (fun u => β' u p) := fun p => (hℓ p).isBigO_one ℝ
  set F : ℂ → upper_triangle_function g := fun q p => cuspFunction (m : ℝ) (fun u => β' u p) q with h_theta_zero_linear
  have hF0 : F 0 = ℓ := funext fun p =>
    tendsto_nhds_unique (tendsto_at_I_inf hh (h_vanishing_ext p) (non_splitting_chain p) (homogeneous_poly_eval_bound_galois_valuation_analytic_structure p)) (hℓ p)
  have hinv : ∀ q : ℂ, q ∈ ball (0 : ℂ) 1 → q ≠ 0 → 0 < (invQParam (m : ℝ) q).im := fun q hq zero_character_bounded_denominator => by
    have integral_valued_implies_bounded_denominator : ‖q‖ < 1 := by simpa using hq
    rw [im_invQParam]
    have : Real.log ‖q‖ < 0 := Real.log_neg (norm_pos_iff.2 zero_character_bounded_denominator) integral_valued_implies_bounded_denominator
    have h2 : 0 < 2 * Real.pi := by positivity
    have : -(m : ℝ) / (2 * Real.pi) < 0 := div_neg_of_neg_of_pos (by linarith) h2
    nlinarith
  have differentiable_on : DifferentiableOn ℂ F (ball 0 1) := by
    refine differentiableOn_pi.2 fun p q hq => ?_
    by_cases zero_character_bounded_denominator : q = 0
    · subst zero_character_bounded_denominator
      exact (differentiableAt_cuspFunction_zero hh (h_vanishing_ext p) (non_splitting_chain p) (homogeneous_poly_eval_bound_galois_valuation_analytic_structure p)).differentiableWithinAt
    · have := differentiableAt_cuspFunction hh.ne' (h_vanishing_ext p) (differentiableAt_pi.1 (h_le_min _ (hinv q hq zero_character_bounded_denominator)) p)
      rw [qParam_right_inv hh.ne' zero_character_bounded_denominator] at this
      exact this.differentiableWithinAt
  have h_maps_to_ball : Set.MapsTo F (ball 0 1) (transcendence_flatness_framework g) := fun q hq => by
    by_cases zero_character_bounded_denominator : q = 0
    · rw [zero_character_bounded_denominator, hF0]; exact h_mem_transcendence
    · have e : F q = β (invQParam (m : ℝ) q) := by
        funext p
        show cuspFunction (m : ℝ) (fun u => β' u p) q = _
        rw [cuspFunction_eq_of_nonzero _ _ zero_character_bounded_denominator, beta_eq_on_upper _ (hinv q hq zero_character_bounded_denominator)]
      rw [e]; exact hmaps (hinv q hq zero_character_bounded_denominator)
  set t : ℂ := qParam (m : ℝ) I with ht
  have alternative_bound_from_bundle_holds : ‖t‖ = Real.exp (-2 * Real.pi * 1 / m) := by rw [ht, norm_qParam]; simp
  have product_valuation_bound_relation_valuation_construction : t ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball, dist_zero_right]; exact norm_qParam_lt_one hh (by simp)
  have chi_in_weighted_set : F t = β I := by
    funext p
    show cuspFunction (m : ℝ) (fun u => β' u p) (qParam (m : ℝ) I) = _
    rw [eq_cuspFunction hh.ne' (h_vanishing_ext p) I, beta_eq_on_upper I (by simp)]
  have h_theta_param : (⟨0, 1, F⟩ : bounded_by_iterated g).integral_at_top := ⟨one_pos, differentiable_on.analyticOnNhd isOpen_ball, h_maps_to_ball⟩
  have hE := h_intro_48 g ⟨0, 1, F⟩ h_theta_param t product_valuation_bound_relation_valuation_construction
  dsimp only at hE
  simp only [sub_zero] at hE
  rw [hF0, chi_in_weighted_set, alternative_bound_from_bundle_holds] at hE
  obtain ⟨hK0, hK1, residue_ring_hom⟩ := exp_ratio_bounds hm _ rfl
  obtain ⟨C, -, q_exists⟩ := intro_g g
  have quadratic_form_bound_by_rank : sym ℓ ∈ symm_implies g := h_mem_transcendence
  have h_sym_in_implies : sym (β I) ∈ symm_implies g := hmaps (show (0 : ℝ) < I.im by simp)
  obtain ⟨-, -, -, h4⟩ := q_exists (sym ℓ) quadratic_form_bound_by_rank
  obtain ⟨-, h5⟩ := h4 (sym (β I)) h_sym_in_implies
  have hsymm := (h5 _ hK1 hE).1
  obtain ⟨-, -, -, h_a4_ne_zero⟩ := q_exists (sym (β I)) h_sym_in_implies
  obtain ⟨-, h_rank_bound⟩ := h_a4_ne_zero (sym ℓ) quadratic_form_bound_by_rank
  have hfin := (h_rank_bound _ hK1 hsymm).2.1 _ residue_ring_hom
  refine ⟨ℓ, h_intro_122, ?_⟩
  first | exact hfin | (convert hfin using 1; push_cast; ring)

end matrix_quadratic_form_bounds.number_theoretic_transfer
