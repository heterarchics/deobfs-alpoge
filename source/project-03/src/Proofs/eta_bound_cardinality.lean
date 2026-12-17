module
public import Proofs.uniform_approximation_chain
public import Proofs.cardinality_log_bound
public import Proofs.measure_mutual_info
public import Proofs.embed_product_distribution

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.growth_bound_monotonicity
open Finset Real NumberField
open scoped Pointwise Classical

def eta_c_bound_expression (c η : ℝ) : ℝ :=
  1 / (η / 210) + 4 / (η * (η / 210) * Real.log 2) + 2 * Real.log (c + 1) / ((η / 210) * Real.log 2) +
    8 / (η / 210) + (max ((32 / (η / 210)) ^ 2) 1) / Real.log 2

theorem eta_bound_inequality (c η : ℝ) (hc : 0 < c) (hη : 0 < η) (eta_le_one_2 : η ≤ 1) :
    0 < eta_c_bound_expression c η ∧ ∀ (d r : ℕ) (m : ℝ), r ≤ d → eta_c_bound_expression c η * (d + 1) * Real.log (2 * d + 2) ≤ m →
      Real.log 2 + r * Real.log (c * m ^ 2 + 1) + (d + 1) * Real.exp (-(η / 4 * m)) * m ≤ η / 70 * m := by
  unfold eta_c_bound_expression
  set ε : ℝ := η / 210 with hε
  have hε0 : 0 < ε := by positivity
  have linear_le_tower : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set T : ℝ := (32 / ε) ^ 2 with ht_def
  have hT : ∀ b : ℝ, T ≤ b → ‖Real.log b‖ ≤ ε / 16 * ‖id b‖ := by
    intro b hb
    have h32 : 1 ≤ 32 / ε := by rw [le_div_iff₀ hε0, hε]; linarith
    have analytic_approx : 1 ≤ T := by rw [ht_def]; nlinarith
    have hb1 : 1 ≤ b := analytic_approx.trans hb
    have corollary_Q : 0 < b := by linarith
    simp only [id, Real.norm_eq_abs]
    rw [abs_of_nonneg (Real.log_nonneg hb1), abs_of_nonneg corollary_Q.le]
    have hs : 0 < Real.sqrt b := Real.sqrt_pos.mpr corollary_Q
    have nonvanishing_log_representation : Real.log b ≤ 2 * Real.sqrt b := by
      have h1 := Real.log_le_sub_one_of_pos hs
      have h2 : Real.log (Real.sqrt b) = Real.log b / 2 := Real.log_sqrt corollary_Q.le
      linarith
    have h_mul_le_13 : Real.sqrt T = 32 / ε := by rw [ht_def]; exact Real.sqrt_sq (by positivity)
    have quadratic_form_bound_by_rank : 32 / ε ≤ Real.sqrt b := h_mul_le_13 ▸ Real.sqrt_le_sqrt hb
    have h_eps_sqrt_bound : 32 ≤ ε * Real.sqrt b := by rwa [div_le_iff₀' hε0] at quadratic_form_bound_by_rank
    have h_corollary_q : Real.sqrt b * Real.sqrt b = b := Real.mul_self_sqrt corollary_Q.le
    nlinarith
  set L : ℝ := Real.log (c + 1) with hL
  have l_pos : 0 ≤ L := Real.log_nonneg (by linarith)
  set C₀ : ℝ := 1 / ε + 4 / (η * ε * Real.log 2) + 2 * L / (ε * Real.log 2) + 8 / ε + (max T 1) / Real.log 2
    with hC₀
  have h1 : 1 / ε ≤ C₀ := by
    have : 0 ≤ 4 / (η * ε * Real.log 2) := by positivity
    have : 0 ≤ 2 * L / (ε * Real.log 2) := by positivity
    have : 0 ≤ 8 / ε := by positivity
    have : 0 ≤ (max T 1) / Real.log 2 := div_nonneg (le_max_of_le_right zero_le_one) linear_le_tower.le
    linarith
  have h2 : 4 / (η * ε * Real.log 2) ≤ C₀ := by
    have : 0 ≤ 1 / ε := by positivity
    have : 0 ≤ 2 * L / (ε * Real.log 2) := by positivity
    have : 0 ≤ 8 / ε := by positivity
    have : 0 ≤ (max T 1) / Real.log 2 := div_nonneg (le_max_of_le_right zero_le_one) linear_le_tower.le
    linarith
  have h3 : 2 * L / (ε * Real.log 2) ≤ C₀ := by
    have : 0 ≤ 1 / ε := by positivity
    have : 0 ≤ 4 / (η * ε * Real.log 2) := by positivity
    have : 0 ≤ 8 / ε := by positivity
    have : 0 ≤ (max T 1) / Real.log 2 := div_nonneg (le_max_of_le_right zero_le_one) linear_le_tower.le
    linarith
  have h4 : 8 / ε ≤ C₀ := by
    have : 0 ≤ 1 / ε := by positivity
    have : 0 ≤ 4 / (η * ε * Real.log 2) := by positivity
    have : 0 ≤ 2 * L / (ε * Real.log 2) := by positivity
    have : 0 ≤ (max T 1) / Real.log 2 := div_nonneg (le_max_of_le_right zero_le_one) linear_le_tower.le
    linarith
  have h5 : (max T 1) / Real.log 2 ≤ C₀ := by
    have : 0 ≤ 1 / ε := by positivity
    have : 0 ≤ 4 / (η * ε * Real.log 2) := by positivity
    have : 0 ≤ 2 * L / (ε * Real.log 2) := by positivity
    have : 0 ≤ 8 / ε := by positivity
    linarith
  have valuation_compat_3 : 0 < C₀ := lt_of_lt_of_le (by positivity) h1
  refine ⟨valuation_compat_3, fun d r m hrd hm => ?_⟩
  have hd : (r : ℝ) ≤ d := by exact_mod_cast hrd
  have hr0 : (0 : ℝ) ≤ r := r.cast_nonneg
  have h_log_neg : Real.log (2 * r + 2) ≤ Real.log (2 * d + 2) :=
    Real.log_le_log (by positivity) (by linarith)
  have log_two_le : Real.log 2 ≤ Real.log (2 * r + 2) := Real.log_le_log (by norm_num) (by linarith)
  have h_m_le_n : C₀ * (r + 1) * Real.log (2 * r + 2) ≤ m := by
    refine le_trans ?_ hm
    have : (r + 1 : ℝ) * Real.log (2 * r + 2) ≤ (d + 1) * Real.log (2 * d + 2) :=
      mul_le_mul (by linarith) h_log_neg (linear_le_tower.le.trans log_two_le) (by positivity)
    calc C₀ * (r + 1) * Real.log (2 * r + 2) = C₀ * ((r + 1) * Real.log (2 * r + 2)) := by ring
      _ ≤ C₀ * ((d + 1) * Real.log (2 * d + 2)) := mul_le_mul_of_nonneg_left this valuation_compat_3.le
      _ = C₀ * (d + 1) * Real.log (2 * d + 2) := by ring
  have log_bound_le_m : C₀ * (d + 1) * Real.log 2 ≤ m := by
    refine le_trans ?_ hm
    have : Real.log 2 ≤ Real.log (2 * d + 2) :=
      Real.log_le_log (by norm_num) (by linarith [(d.cast_nonneg : (0 : ℝ) ≤ d)])
    have : 0 ≤ C₀ * (d + 1) := by positivity
    exact mul_le_mul_of_nonneg_left ‹_› this
  have moller_character_formula : (0 : ℝ) ≤ d := d.cast_nonneg
  have h_pos_expr : C₀ * Real.log 2 ≤ m := by
    refine le_trans ?_ log_bound_le_m
    have : C₀ * Real.log 2 * 1 ≤ C₀ * Real.log 2 * (d + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hm0 : 0 ≤ m := le_trans (by positivity) h_pos_expr
  have ha : Real.log 2 ≤ ε * m := by
    have : 1 / ε * Real.log 2 ≤ m := le_trans (mul_le_mul_of_nonneg_right h1 linear_le_tower.le) h_pos_expr
    have h' : Real.log 2 = ε * (1 / ε * Real.log 2) := by field_simp
    rw [h']
    exact mul_le_mul_of_nonneg_left this hε0.le
  have hb : (d + 1) * Real.exp (-(η / 4 * m)) * m ≤ ε * m := by
    refine mul_le_mul_of_nonneg_right ?_ hm0
    have hx : (d + 1) / ε ≤ η / 4 * m := by
      have : 4 / (η * ε * Real.log 2) * (d + 1) * Real.log 2 ≤ m :=
        le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by positivity)) linear_le_tower.le) log_bound_le_m
      have e : 4 / (η * ε * Real.log 2) * (d + 1) * Real.log 2 = 4 / η * ((d + 1) / ε) := by
        field_simp
      rw [e] at this
      have := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ η / 4 by positivity)
      have e2 : η / 4 * (4 / η * ((d + 1) / ε)) = (d + 1) / ε := by field_simp
      linarith
    have exp_nilpotent_intertiner : η / 4 * m < Real.exp (η / 4 * m) := by
      linarith [Real.add_one_le_exp (η / 4 * m)]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have : d + 1 ≤ ε * (η / 4 * m) := by
      rw [div_le_iff₀ hε0] at hx; linarith
    calc (d : ℝ) + 1 ≤ ε * (η / 4 * m) := this
      _ ≤ ε * Real.exp (η / 4 * m) := mul_le_mul_of_nonneg_left exp_nilpotent_intertiner.le hε0.le
  have hc' : r * Real.log (c * m ^ 2 + 1) ≤ ε * m := by
    rcases Nat.eq_zero_or_pos r with hr | hr
    · simp [hr]; positivity
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    set t : ℝ := m / (r + 1) with ht
    have h_rprime_le_card : (0 : ℝ) < r + 1 := by positivity
    have hmt : m = (r + 1) * t := by rw [ht]; field_simp
    have height_of_finite_family_nonneg : 0 ≤ t := by positivity
    have h_log_eq_t : C₀ * Real.log (2 * r + 2) ≤ t := by
      rw [ht, le_div_iff₀ h_rprime_le_card]; linarith
    have h_log_nonneg_12 : Real.log (c * m ^ 2 + 1) ≤ L + 2 * Real.log (m + 1) := by
      rw [hL, ← Real.log_rpow (by linarith) 2, ← Real.log_mul (by positivity) (by positivity)]
      refine Real.log_le_log (by positivity) ?_
      rw [show ((m + 1) ^ (2 : ℝ)) = (m + 1) ^ 2 by norm_cast]
      have : 0 ≤ 2 * c * m + c + m ^ 2 + 2 * m := by positivity
      linarith
    have h_log_decomposition : Real.log (m + 1) ≤ Real.log (r + 1) + Real.log (t + 1) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      refine Real.log_le_log (by positivity) ?_
      rw [hmt]
      have : 0 ≤ r * 1 := by positivity
      linarith
    have hlr : Real.log (r + 1) ≤ ε / 8 * t := by
      have e1 : Real.log (r + 1) ≤ Real.log (2 * r + 2) := Real.log_le_log (by positivity) (by linarith)
      have : 8 / ε * Real.log (2 * r + 2) ≤ t :=
        le_trans (mul_le_mul_of_nonneg_right h4 (linear_le_tower.le.trans log_two_le)) h_log_eq_t
      have e2 : ε / 8 * (8 / ε * Real.log (2 * r + 2)) = Real.log (2 * r + 2) := by field_simp
      have := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ ε / 8 by positivity)
      linarith
    have hlt : Real.log (t + 1) ≤ ε / 8 * t := by
      have htT : max T 1 ≤ t := by
        have : max T 1 / Real.log 2 * Real.log 2 ≤ t :=
          le_trans (mul_le_mul_of_nonneg_right h5 linear_le_tower.le)
            (le_trans (mul_le_mul_of_nonneg_left log_two_le valuation_compat_3.le) h_log_eq_t)
        rwa [div_mul_cancel₀ _ linear_le_tower.ne'] at this
      have analytic_approx : T ≤ t + 1 := by linarith [le_max_left T 1]
      have height_eq_one_when_in_ring : 1 ≤ t := le_trans (le_max_right T 1) htT
      have := hT (t + 1) analytic_approx
      simp only [id, Real.norm_eq_abs] at this
      rw [abs_of_nonneg (Real.log_nonneg (by linarith)), abs_of_nonneg (by linarith)] at this
      have : ε * 1 ≤ ε * t := mul_le_mul_of_nonneg_left height_eq_one_when_in_ring hε0.le
      linarith
    have h_r_in_l : r * L ≤ ε / 2 * m := by
      have : 2 * L / (ε * Real.log 2) * (r + 1) * Real.log 2 ≤ m := by
        refine le_trans ?_ h_m_le_n
        have := mul_le_mul_of_nonneg_right h3 (show (0 : ℝ) ≤ r + 1 by positivity)
        exact mul_le_mul this log_two_le linear_le_tower.le (by positivity)
      have e : 2 * L / (ε * Real.log 2) * (r + 1) * Real.log 2 = 2 / ε * (L * (r + 1)) := by
        field_simp
      rw [e] at this
      have := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ ε / 2 by positivity)
      have e2 : ε / 2 * (2 / ε * (L * (r + 1))) = L * (r + 1) := by field_simp
      rw [e2] at this
      linarith
    have hrm : r * (2 * Real.log (m + 1)) ≤ ε / 2 * m := by
      have : 2 * Real.log (m + 1) ≤ ε / 2 * t := by linarith
      calc r * (2 * Real.log (m + 1)) ≤ r * (ε / 2 * t) := mul_le_mul_of_nonneg_left this hr0
        _ ≤ (r + 1) * (ε / 2 * t) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ε / 2 * m := by rw [hmt]; ring
    calc r * Real.log (c * m ^ 2 + 1) ≤ r * (L + 2 * Real.log (m + 1)) :=
          mul_le_mul_of_nonneg_left h_log_nonneg_12 hr0
      _ ≤ ε * m := by rw [mul_add]; linarith
  have : η / 70 * m = 3 * (ε * m) := by rw [hε]; ring
  rw [this]
  linarith


open embed_product_distribution in
private theorem quotient_image_cardinality_bound (hD : good_scale_cardinality_bound) {K : Type} [Field K] [NumberField K] (θ : ℝ) (hθ : 0 < θ)
    (h_theta_4 : θ < 1 / 4) (A B C : Finset K) (N : ℕ) (hAN : #A ≤ N) (hBN : #B ≤ N) (h_c0_le_n : #C ≤ N) (y : K × K) :
    #(((A ×ˢ B ×ˢ C).filter fun ω => log_floor_in_set_condition θ A B C ω.1 ω.2.1 ω.2.2 ∧ (ω.1 * ω.2.2, ω.2.1) = y).image
      fun ω => Quotient.mk (log_height_setoid K) ω.2.2) ≤
      (⌊50 * Real.log N ^ 2 / θ ^ 2⌋₊ + 1) ^ Fintype.card (InfinitePlace K) := by
  set s := (A ×ˢ B ×ˢ C).filter fun ω => log_floor_in_set_condition θ A B C ω.1 ω.2.1 ω.2.2 ∧ (ω.1 * ω.2.2, ω.2.1) = y
  rcases s.eq_empty_or_nonempty with hs | ⟨omega_singleton, h_extra_50⟩
  · rw [hs]; simp
  obtain ⟨h_mem_filter_8, -, hy₀⟩ := (mem_filter.1 h_extra_50)
  obtain ⟨ha₀, hb₀, hc₀⟩ : omega_singleton.1 ∈ A ∧ omega_singleton.2.1 ∈ B ∧ omega_singleton.2.2 ∈ C := by simpa [mem_product] using h_mem_filter_8
  have hfin := fun w => log_set_cardinality_bound hD θ hθ h_theta_4 A B C N hAN hBN h_c0_le_n w ha₀ hb₀ hc₀
  let F : K → InfinitePlace K → ℤ := fun c w => ⌊Real.logb 2 (w c)⌋
  have h1 : #(s.image fun ω => Quotient.mk (log_height_setoid K) ω.2.2) ≤ #(s.image fun ω => F ω.2.2) := by
    refine Finset.card_le_card_of_injOn (fun q => F q.out) ?_ ?_
    · intro q hq
      obtain ⟨ω, hω, rfl⟩ := mem_image.1 hq
      exact mem_image.2 ⟨ω, hω, (Quotient.mk_out (s := log_height_setoid K) ω.2.2).symm⟩
    · intro q _ q' _ h
      rw [← Quotient.out_eq q, ← Quotient.out_eq q']
      exact Quotient.sound h
  have h2 : (s.image fun ω => F ω.2.2) ⊆ Fintype.piFinset fun w => (hfin w).1.toFinset := by
    intro f hf
    obtain ⟨ω, hω, rfl⟩ := mem_image.1 hf
    obtain ⟨-, hG, hy⟩ := mem_filter.1 hω
    have e := hy.trans hy₀.symm
    have e1 : ω.1 * ω.2.2 = omega_singleton.1 * omega_singleton.2.2 := congrArg Prod.fst e
    have e2 : ω.2.1 = omega_singleton.2.1 := congrArg Prod.snd e
    rw [Fintype.mem_piFinset]
    intro w
    rw [Set.Finite.mem_toFinset]
    have := hG w
    unfold log_difference_set at this ⊢
    rwa [e1, e2] at this
  have h3 : ∀ w, (hfin w).1.toFinset.card ≤ ⌊50 * Real.log N ^ 2 / θ ^ 2⌋₊ + 1 := by
    intro w
    rw [← Set.ncard_eq_toFinset_card _ (hfin w).1]
    exact (Nat.le_floor (hfin w).2).trans (Nat.le_succ _)
  calc #(s.image fun ω => Quotient.mk (log_height_setoid K) ω.2.2) ≤ #(s.image fun ω => F ω.2.2) := h1
    _ ≤ #(Fintype.piFinset fun w => (hfin w).1.toFinset) := card_le_card h2
    _ = ∏ w, (hfin w).1.toFinset.card := Fintype.card_piFinset _
    _ ≤ (⌊50 * Real.log N ^ 2 / θ ^ 2⌋₊ + 1) ^ (Finset.univ : Finset (InfinitePlace K)).card :=
      Finset.prod_le_pow_card _ _ _ (fun w _ => h3 w)
    _ = (⌊50 * Real.log N ^ 2 / θ ^ 2⌋₊ + 1) ^ Fintype.card (InfinitePlace K) := by
      rw [Finset.card_univ]

theorem exp_log_bound_le_poly (s : ℕ) (η : ℝ) (eta_le_one_2 : η ≤ 1) (h_theta_bound_9 : 1 ≤ η * s) :
    eta_c_bound_expression (50 / (Real.exp (-(60 * Real.log 36 / η)) / 2) ^ 2) η ≤ 10 ^ 8 * (s : ℝ) ^ 2 := by
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hη : 0 < η := by
    rcases lt_or_ge 0 η with h | h
    · exact h
    · nlinarith
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 1 / η := ⟨_, rfl⟩
  have hu1 : 1 ≤ u := by rw [hu, le_div_iff₀ hη]; linarith
  have hus : u ≤ s := by rw [hu, div_le_iff₀ hη]; linarith
  have linear_le_tower := Real.log_two_gt_d9
  have h_log_two_pos : 0 < Real.log 2 := by linarith
  have h_log36_le35 : Real.log 36 ≤ 35 := by have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 36); linarith
  have log_36_nonneg : 0 ≤ Real.log 36 := Real.log_nonneg (by norm_num)
  have h_log_bound_42 : Real.log 201 ≤ 200 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 201); linarith
  set a := 60 * Real.log 36 / η with ha
  have ha0 : 0 ≤ a := by positivity
  have hau : a ≤ 2100 * u := by
    have e : a = 60 * Real.log 36 * u := by rw [ha, hu]; ring
    rw [e]; nlinarith
  have a_expand_series : 1 ≤ Real.exp a := Real.one_le_exp ha0
  have e0 : 50 / (Real.exp (-a) / 2) ^ 2 = 200 * Real.exp a ^ 2 := by
    rw [Real.exp_neg]; field_simp; ring
  have hL : Real.log (50 / (Real.exp (-a) / 2) ^ 2 + 1) ≤ 4400 * u := by
    rw [e0]
    have h1 : Real.log (200 * Real.exp a ^ 2 + 1) ≤ Real.log (201 * Real.exp a ^ 2) :=
      Real.log_le_log (by positivity) (by nlinarith)
    have h2 : Real.log (201 * Real.exp a ^ 2) = Real.log 201 + 2 * a := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_exp]; push_cast; ring
    linarith
  have l_pos : 0 ≤ Real.log (50 / (Real.exp (-a) / 2) ^ 2 + 1) := Real.log_nonneg (by
    have : 0 ≤ 50 / (Real.exp (-a) / 2) ^ 2 := by positivity
    linarith)
  set L := Real.log (50 / (Real.exp (-a) / 2) ^ 2 + 1) with hessian_def
  unfold eta_c_bound_expression
  rw [← hessian_def]
  have e1 : 1 / (η / 210) = 210 * u := by rw [hu]; field_simp
  have e2 : 4 / (η * (η / 210) * Real.log 2) = 840 * u ^ 2 / Real.log 2 := by rw [hu]; field_simp; ring
  have eval_rename_sum_inr_eq_aeval_map : 2 * L / (η / 210 * Real.log 2) = 420 * u * L / Real.log 2 := by rw [hu]; field_simp; ring
  have bounded_rational_projection_from_linear_map : 8 / (η / 210) = 1680 * u := by rw [hu]; field_simp; ring
  have bounded_height_and_index_main_implication : 32 / (η / 210) = 6720 * u := by rw [hu]; field_simp; ring
  rw [e1, e2, eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_from_linear_map, bounded_height_and_index_main_implication]
  have hmax : max ((6720 * u) ^ 2) 1 = (6720 * u) ^ 2 := max_eq_left (by nlinarith)
  rw [hmax]
  have hnum : 840 * u ^ 2 + 420 * u * L + (6720 * u) ^ 2 ≤ 47007240 * (s : ℝ) ^ 2 := by
    have h1 : u * L ≤ s * (4400 * s) := mul_le_mul hus (hL.trans (by linarith)) l_pos hs0
    have h2 : u ^ 2 ≤ (s : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hus 2
    nlinarith
  have log_height_division_bound : (840 * u ^ 2 + 420 * u * L + (6720 * u) ^ 2) / Real.log 2 ≤ 4700724000 / 69 * (s : ℝ) ^ 2 := by
    calc (840 * u ^ 2 + 420 * u * L + (6720 * u) ^ 2) / Real.log 2 ≤ 47007240 * (s : ℝ) ^ 2 / Real.log 2 :=
          div_le_div_of_nonneg_right hnum h_log_two_pos.le
      _ ≤ 47007240 * (s : ℝ) ^ 2 / (69 / 100) := div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
      _ = 4700724000 / 69 * (s : ℝ) ^ 2 := by ring
  have hsum : 210 * u + 840 * u ^ 2 / Real.log 2 + 420 * u * L / Real.log 2 + 1680 * u +
      (6720 * u) ^ 2 / Real.log 2 = 1890 * u + (840 * u ^ 2 + 420 * u * L + (6720 * u) ^ 2) / Real.log 2 := by ring
  rw [hsum]
  have hss : (s : ℝ) ≤ (s : ℝ) ^ 2 := by nlinarith
  have pfaffian_as_determinant_of_submatrix : (0 : ℝ) ≤ (s : ℝ) ^ 2 := by positivity
  linarith

open embed_product_distribution neg_mul_log_and_mutual_info_bounds in
theorem scale_constraints_instance : scale_constraints := by
  intro s η eta_le_one_2 h_theta_bound_9 K _ _ A B C N hA hB hC h_intro_75 valuation_compat_3 hAN hBN h_c0_le_n nonvanishing_log_representation hsum
  have hD : good_scale_cardinality_bound := good_scale_cardinality_bound_holds
  have hη : 0 < η := by
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    rcases lt_or_ge 0 η with h | h
    · exact h
    · nlinarith
  set θ : ℝ := Real.exp (-(60 * Real.log 36 / η)) / 2 with h_theta_def
  have h_siegel_exists : 0 < θ := by positivity
  have h_log36_le35 : 0 < Real.log 36 := Real.log_pos (by norm_num)
  have h_log_bound : θ < 1 / 4 := by
    have : Real.exp (-(60 * Real.log 36 / η)) < 1 / 2 := by
      rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num]
      refine Real.exp_lt_exp.2 (neg_lt_neg ?_)
      have h1 : Real.log 2 < Real.log 36 := Real.log_lt_log (by norm_num) (by norm_num)
      have h2 : Real.log 36 ≤ 60 * Real.log 36 / η := by
        rw [le_div_iff₀ hη]; nlinarith
      linarith
    rw [h_theta_def]; linarith
  have h_log_eq_3 : Real.log (1 / (2 * θ)) = 60 * Real.log 36 / η := by
    rw [h_theta_def, show 2 * (Real.exp (-(60 * Real.log 36 / η)) / 2) = Real.exp (-(60 * Real.log 36 / η)) by ring,
      one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  obtain ⟨-, hbound⟩ := eta_bound_inequality (50 / θ ^ 2) η (by positivity) hη eta_le_one_2
  have imaginary_part_lower : eta_c_bound_expression (50 / θ ^ 2) η * (Module.finrank ℚ K + 1) * Real.log (2 * Module.finrank ℚ K + 2) ≤
      Real.log N := by
    refine le_trans ?_ nonvanishing_log_representation
    have hd : (0 : ℝ) ≤ Module.finrank ℚ K + 1 := by positivity
    have hl : 0 ≤ Real.log (2 * Module.finrank ℚ K + 2) := Real.log_nonneg (by linarith)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (exp_log_bound_le_poly s η eta_le_one_2 h_theta_bound_9) hd) hl
  have hN1 : 1 ≤ N := Nat.succ_le_of_lt (hA.card_pos.trans_le hAN)
  have h_pos_n : (0 : ℝ) < N := by exact_mod_cast hN1
  have hm0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
  have card_sum_bound : (36 : ℝ) ^ (15 * Real.log N / Real.log (1 / (2 * θ))) ≤ (N : ℝ) ^ (η / 4) := by
    rw [h_log_eq_3, Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos h_pos_n]
    apply le_of_eq
    congr 1
    field_simp
    ring
  set μ := finitely_supported_weighted_measure.uniformly_bounded_finite_collection (A ×ˢ B ×ˢ C) with hμ
  have h_norm_sq_bound := sumset_triple_bound hD η θ hη h_siegel_exists h_log_bound A B C N hA hB hC valuation_compat_3 hAN hBN h_c0_le_n hsum card_sum_bound
  set k := ⌊50 * Real.log N ^ 2 / θ ^ 2⌋₊ with hk
  set r := Fintype.card (InfinitePlace K) with hr
  have cubic_diophantine_bound_for_helper_fn : #(μ.supp.image fun ω => Quotient.mk (log_height_setoid K) ω.2.2) ≤ N := by
    refine le_trans ?_ h_c0_le_n
    refine le_trans (card_le_card ?_) (card_image_le (s := C) (f := Quotient.mk (log_height_setoid K)))
    intro q hq
    obtain ⟨ω, hω, rfl⟩ := mem_image.1 hq
    exact mem_image_of_mem _ (mem_product.1 (mem_product.1 hω).2).2
  have log_bound := mutual_information_bound μ (finite_measure_probability _ (hA.product (hB.product hC)))
    (fun ω => Quotient.mk (log_height_setoid K) ω.2.2) (fun ω => (ω.1 * ω.2.2, ω.2.1))
    (fun ω => log_floor_in_set_condition θ A B C ω.1 ω.2.1 ω.2.2) ((k + 1) ^ r) N (Nat.one_le_pow _ _ k.succ_pos)
    (fun y => by convert quotient_image_cardinality_bound hD θ h_siegel_exists h_log_bound A B C N hAN hBN h_c0_le_n y; rfl) (by convert cubic_diophantine_bound_for_helper_fn)
  have hind := mutual_info_product_fiber A B C hA hB hC (fun p => Quotient.mk (log_height_setoid K) p.2)
    (fun p => p.1 * p.2)
  have hrd : r ≤ Module.finrank ℚ K := by
    rw [hr, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      ← InfinitePlace.card_add_two_mul_card_eq_rank]
    omega
  have hfin := hbound (Module.finrank ℚ K) r (Real.log N) hrd imaginary_part_lower
  have from_membership : ((k + 1 : ℕ) : ℝ) ≤ 50 / θ ^ 2 * Real.log N ^ 2 + 1 := by
    push_cast
    have : (k : ℝ) ≤ 50 * Real.log N ^ 2 / θ ^ 2 := Nat.floor_le (by positivity)
    rw [show 50 / θ ^ 2 * Real.log N ^ 2 = 50 * Real.log N ^ 2 / θ ^ 2 by ring]
    linarith
  have h_log_nonneg_3 : Real.log (((k + 1) ^ r : ℕ) : ℝ) ≤ r * Real.log (50 / θ ^ 2 * Real.log N ^ 2 + 1) := by
    rw [Nat.cast_pow, Real.log_pow]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) from_membership) (Nat.cast_nonneg _)
  have hP : μ.measure_of_event (fun ω => ¬ log_floor_in_set_condition θ A B C ω.1 ω.2.1 ω.2.2) * Real.log N ≤
      (Module.finrank ℚ K + 1) * Real.exp (-(η / 4 * Real.log N)) * Real.log N := by
    refine mul_le_mul_of_nonneg_right (h_norm_sq_bound.trans ?_) hm0
    rw [Real.rpow_def_of_pos h_pos_n, show Real.log N * -(η / 4) = -(η / 4 * Real.log N) by ring]
    have : (r : ℝ) ≤ Module.finrank ℚ K := by exact_mod_cast hrd
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  calc μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => Quotient.mk (log_height_setoid K) ω.2.2) (fun ω => ω.1 * ω.2.2)
      = μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => Quotient.mk (log_height_setoid K) ω.2.2) (fun ω => (ω.1 * ω.2.2, ω.2.1)) := hind.symm
    _ ≤ Real.log 2 + Real.log (((k + 1) ^ r : ℕ) : ℝ) +
        μ.measure_of_event (fun ω => ¬ log_floor_in_set_condition θ A B C ω.1 ω.2.1 ω.2.2) * Real.log N := log_bound
    _ ≤ η / 70 * Real.log N := by linarith

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.growth_bound_monotonicity
