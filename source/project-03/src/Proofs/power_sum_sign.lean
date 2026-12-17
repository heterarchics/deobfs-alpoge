module
public import Proofs.torsion_height_sign_consistency
public import Proofs.number_field_embedding_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField

private theorem power_sum_split_by_norm {n : ℕ} (e z : Fin n → ℂ) (R : ℝ) (m : ℕ) :
    weighted_power_sum_height_and_lattice_definitions e z m = restricted_weighted_power_sum e z R m +
      ∑ s ∈ Finset.univ.filter (fun s => ¬ ‖z s‖ = R), e s * z s ^ m := by
  unfold weighted_power_sum_height_and_lattice_definitions restricted_weighted_power_sum
  rw [Finset.sum_filter_add_sum_filter_not]

private theorem real_part_sign_when_close {a b : ℂ} (hb : b.im = 0) (hab : ‖a - b‖ < ‖b‖) :
    (0 < a.re ∧ 0 < b.re) ∨ (a.re < 0 ∧ b.re < 0) := by
  have h_re_pos : b = (b.re : ℂ) := Complex.ext rfl (by simp [hb])
  have hb' : ‖b‖ = |b.re| := by
    conv_lhs => rw [h_re_pos]
    rw [Complex.norm_real, Real.norm_eq_abs]
  have h1 : |a.re - b.re| < |b.re| := by
    calc |a.re - b.re| = |(a - b).re| := by rw [Complex.sub_re]
      _ ≤ ‖a - b‖ := Complex.abs_re_le_norm _
      _ < ‖b‖ := hab
      _ = |b.re| := hb'
  rcases lt_trichotomy b.re 0 with h | h | h
  · rw [abs_of_neg h] at h1
    have := (abs_lt.mp h1).2
    exact Or.inr ⟨by linarith, h⟩
  · rw [h, abs_zero] at h1
    exact absurd h1 (not_lt.mpr (abs_nonneg _))
  · rw [abs_of_pos h] at h1
    have := (abs_lt.mp h1).1
    exact Or.inl ⟨by linarith, h⟩

private theorem denominator_bound_at_least_two (d h : ℕ) : 2 ≤ bound_d_h d h := by
  unfold bound_d_h
  have := Nat.one_le_pow (d * (4 * h + 1)) 3 (by norm_num)
  omega

variable {K : Type} [Field K] [NumberField K]

private theorem non_dominant_power_sum_bound (h_step_bound : height_ratio_bound_height_and_lattice_definitions_2) (h_tower_var : height_axioms_height_and_lattice_definitions_3)
    (σ : K →+* ℂ) (τ : K →+* K) (hστ : ∀ x, σ (τ x) = starRingEnd ℂ (σ x)) {n h : ℕ}
    (α e : Fin n → K) (hα0 : ∀ s, α s ≠ 0) (log_height_bound : ∀ s, log_height_single_element (α s) ≤ h)
    (h_approx_main : ∀ s, log_height_single_element (e s) ≤ h) {R : ℝ} (s₀ : Fin n) (hs₀ : ‖σ (α s₀)‖ = R)
    (hR : ∀ s, ‖σ (α s)‖ ≤ R) (m : ℕ) :
    ‖∑ s ∈ Finset.univ.filter (fun s => ¬ ‖σ (α s)‖ = R), σ (e s) * σ (α s) ^ m‖ ≤
      n * (Real.exp ((Module.finrank ℚ K : ℝ) * h) *
        ((1 - 1 / (bound_d_h (Module.finrank ℚ K) h : ℝ)) * R) ^ m) := by
  have hG : (1 : ℝ) ≤ bound_d_h (Module.finrank ℚ K) h := by
    exact_mod_cast Nat.le_of_succ_le (denominator_bound_at_least_two _ h)
  have h_min_spec : 0 ≤ 1 - 1 / (bound_d_h (Module.finrank ℚ K) h : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]
    exact hG
  have r_nonneg : 0 ≤ R := hs₀ ▸ norm_nonneg _
  have log_height_bound_2 : ∀ s ∈ Finset.univ.filter (fun s => ¬ ‖σ (α s)‖ = R),
      ‖σ (e s) * σ (α s) ^ m‖ ≤ Real.exp ((Module.finrank ℚ K : ℝ) * h) *
        ((1 - 1 / (bound_d_h (Module.finrank ℚ K) h : ℝ)) * R) ^ m := by
    intro s hs
    have hs' : ¬ ‖σ (α s)‖ = R := (Finset.mem_filter.mp hs).2
    have hlt : ‖σ (α s)‖ < ‖σ (α s₀)‖ := hs₀ ▸ lt_of_le_of_ne (hR s) hs'
    have sieve_nonzero_cond := h_step_bound K σ τ hστ (α s) (α s₀) h (hα0 s) (hα0 s₀) (log_height_bound s) (log_height_bound s₀) hlt
    rw [hs₀] at sieve_nonzero_cond
    rw [norm_mul, norm_pow]
    refine mul_le_mul ?_ (pow_le_pow_left₀ (norm_nonneg _) sieve_nonzero_cond m) (by positivity)
      (Real.exp_pos _).le
    exact ((h_tower_var K).2.2.2.2.2 σ (e s)).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h_approx_main s) (Nat.cast_nonneg _)))
  have hcard : ((Finset.univ.filter (fun s => ¬ ‖σ (α s)‖ = R)).card : ℝ) ≤ n := by
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  calc _ ≤ ∑ s ∈ Finset.univ.filter (fun s => ¬ ‖σ (α s)‖ = R), ‖σ (e s) * σ (α s) ^ m‖ :=
        norm_sum_le _ _
    _ ≤ (Finset.univ.filter (fun s => ¬ ‖σ (α s)‖ = R)).card •
          (Real.exp ((Module.finrank ℚ K : ℝ) * h) *
            ((1 - 1 / (bound_d_h (Module.finrank ℚ K) h : ℝ)) * R) ^ m) :=
        Finset.sum_le_card_nsmul _ _ _ log_height_bound_2
    _ ≤ _ := by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (by positivity)

private theorem dominant_power_sum_lower_bound (A : ℕ → ℕ → ℕ → ℕ → ℕ) (h_log_norm_identity : height_sum_inequality_height_and_lattice_definitions)
    (h_main_8 : infinite_place_bound_uniform A) (σ : K →+* ℂ) {n h D : ℕ} (α e : Fin n → K)
    (hα : multiplicative_independence_height_and_lattice_definitions α) (he0 : ∀ s, e s ≠ 0) (log_height_bound : ∀ s, log_height_single_element (α s) ≤ h)
    (h_approx_main : ∀ s, log_height_single_element (e s) ≤ h) (hD : Real.log |(discr K : ℝ)| ≤ D) {R : ℝ}
    (s₀ : Fin n) (hs₀ : ‖σ (α s₀)‖ = R) (t A' : ℕ)
    (hA' : ∀ k ≤ n, A k 0 (Module.finrank ℚ K) t ≤ A') (m : ℕ)
    (hm : (A' : ℝ) * (1 + 2 * n * h + D) ≤ m) :
    R ^ m * Real.exp (-((Module.finrank ℚ K : ℝ) * h + m * ((n * h : ℝ) / (t + 1)))) ≤
      ‖restricted_weighted_power_sum (fun s => σ (e s)) (fun s => σ (α s)) R m‖ := by
  have r_nonneg : 0 ≤ R := hs₀ ▸ norm_nonneg _
  have hmem : s₀ ∈ Finset.univ.filter (fun s => ‖σ (α s)‖ = R) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₀⟩
  have hcard : 1 ≤ (Finset.univ.filter (fun s => ‖σ (α s)‖ = R)).card :=
    Finset.card_pos.mpr ⟨s₀, hmem⟩
  have h_card_le_n : (Finset.univ.filter (fun s => ‖σ (α s)‖ = R)).card ≤ n :=
    (Finset.card_filter_le _ _).trans (by simp)
  rcases Nat.lt_or_ge 1 (Finset.univ.filter (fun s => ‖σ (α s)‖ = R)).card with h2 | h1
  ·
    obtain ⟨ι, hι, hsum, i₀, hi₀⟩ : ∃ ι : Fin (Finset.univ.filter
        (fun s => ‖σ (α s)‖ = R)).card → Fin n, Function.Injective ι ∧
        (∀ f : Fin n → ℂ, ∑ j, f (ι j) = ∑ s ∈ Finset.univ.filter
          (fun s => ‖σ (α s)‖ = R), f s) ∧ ∃ i₀, ι i₀ = s₀ := by
      refine ⟨fun j => ((Finset.univ.filter (fun s => ‖σ (α s)‖ = R)).equivFin.symm j : Fin n),
        fun i j hij => (Finset.equivFin _).symm.injective (Subtype.ext hij), fun f => ?_,
        (Finset.univ.filter (fun s => ‖σ (α s)‖ = R)).equivFin ⟨s₀, hmem⟩, by simp⟩
      rw [← Finset.sum_coe_sort (Finset.univ.filter (fun s => ‖σ (α s)‖ = R)) f]
      exact Equiv.sum_comp (Finset.equivFin _).symm (fun x => f x.1)
    have hnr : multiplicative_independence_height_and_lattice_definitions (fun j => α (ι j)) :=
      ⟨fun j => hα.1 _, fun i j hij => hα.2 _ _ (hι.ne hij)⟩
    have total_coeff_degree : ∀ j, (Polynomial.C (e (ι j))).natDegree ≤ 0 :=
      fun j => (Polynomial.natDegree_C _).le
    have hP : ∀ j, height_with_unity_prepended (fun i : Fin (0 + 1) => (Polynomial.C (e (ι j))).coeff i) =
        log_height_single_element (e (ι j)) := by
      intro j
      unfold log_height_single_element
      congr 1
      funext i
      fin_cases i
      simp
    have h_exists_map : ∀ x : Fin (Finset.univ.filter (fun s => ‖σ (α s)‖ = R)).card → K,
        (∀ j, log_height_single_element (x j) ≤ h) → ∑ j, log_height_single_element (x j) ≤ n * h := by
      intro x hx
      calc ∑ j, log_height_single_element (x j) ≤ ∑ _j : Fin (Finset.univ.filter
            (fun s => ‖σ (α s)‖ = R)).card, (h : ℝ) := Finset.sum_le_sum fun j _ => hx j
        _ = (Finset.univ.filter (fun s => ‖σ (α s)‖ = R)).card * h := by simp
        _ ≤ n * h := mul_le_mul_of_nonneg_right (by exact_mod_cast h_card_le_n) (Nat.cast_nonneg _)
    obtain ⟨hF, hg⟩ := h_log_norm_identity K _ (fun j => α (ι j))
    have h_coeff_ne_zero_2 := hF.trans (h_exists_map _ fun j => log_height_bound _)
    have hrec : combined_height 0 (fun j => α (ι j)) (fun j => Polynomial.C (e (ι j))) =
        height_with_unity_prepended (fun j => α (ι j)) + ∑ j, log_height_single_element (e (ι j)) := by
      unfold combined_height
      congr 1
      exact Finset.sum_congr rfl fun j _ => hP j
    have h_height_error_eq : (A (Finset.univ.filter (fun s => ‖σ (α s)‖ = R)).card 0
        (Module.finrank ℚ K) t : ℝ) *
          (1 + combined_height 0 (fun j => α (ι j)) (fun j => Polynomial.C (e (ι j))) +
            Real.log |(discr K : ℝ)|) ≤ m := by
      have hX : 1 + combined_height 0 (fun j => α (ι j)) (fun j => Polynomial.C (e (ι j))) +
          Real.log |(discr K : ℝ)| ≤ 1 + 2 * n * h + D := by
        rw [hrec]
        linarith [h_exists_map _ fun j => h_approx_main (ι j)]
      calc _ ≤ (A (Finset.univ.filter (fun s => ‖σ (α s)‖ = R)).card 0 (Module.finrank ℚ K) t : ℝ) *
            (1 + 2 * n * h + D) :=
            mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg _)
        _ ≤ (A' : ℝ) * (1 + 2 * n * h + D) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hA' _ h_card_le_n) (by positivity)
        _ ≤ m := hm
    have h_extra_49 := h_main_8 _ 0 (Module.finrank ℚ K) t h2 K rfl (fun j => α (ι j))
      (fun j => Polynomial.C (e (ι j))) hnr total_coeff_degree m h_height_error_eq (InfinitePlace.mk σ) i₀
      (by rw [Polynomial.eval_C]; exact he0 _)
    have hV : ∑ j, σ (e (ι j)) * σ (α (ι j)) ^ m =
        restricted_weighted_power_sum (fun s => σ (e s)) (fun s => σ (α s)) R m := by
      unfold restricted_weighted_power_sum
      exact hsum fun s => σ (e s) * σ (α s) ^ m
    simp only [InfinitePlace.apply, Polynomial.eval_C, map_sum, map_mul, map_pow] at h_extra_49
    rw [hV, hi₀, hs₀] at h_extra_49
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg r_nonneg _)) h_extra_49
    have hgn : degree_weight_finsupp (fun j => α (ι j)) ≤ n * h := hg.trans h_coeff_ne_zero_2
    have h3 : 1 / ((t : ℝ) + 1) * m * degree_weight_finsupp (fun j => α (ι j)) ≤ 1 / ((t : ℝ) + 1) * m * (n * h) :=
      mul_le_mul_of_nonneg_left hgn (by positivity)
    have h4 : 1 / ((t : ℝ) + 1) * m * (n * h) = m * ((n * h : ℝ) / (t + 1)) := by ring
    have h5 : (0 : ℝ) ≤ (Module.finrank ℚ K : ℝ) * h := by positivity
    linarith
  ·
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (le_antisymm h1 hcard)
    have map_4 : a = s₀ := by
      rw [ha] at hmem
      exact (Finset.mem_singleton.mp hmem).symm
    subst map_4
    have hV : restricted_weighted_power_sum (fun s => σ (e s)) (fun s => σ (α s)) R m = σ (e a) * σ (α a) ^ m := by
      unfold restricted_weighted_power_sum
      rw [ha, Finset.sum_singleton]
    rw [hV, norm_mul, norm_pow, hs₀, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg r_nonneg _)
    refine le_trans (Real.exp_le_exp.mpr ?_) (number_field_embedding_lower_bound_instance K σ (e a) (he0 a))
    have h3 : (Module.finrank ℚ K : ℝ) * height_with_unity_prepended ![e a] ≤ (Module.finrank ℚ K : ℝ) * h :=
      mul_le_mul_of_nonneg_left (h_approx_main a) (Nat.cast_nonneg _)
    have h4 : (0 : ℝ) ≤ m * ((n * h : ℝ) / (t + 1)) := by positivity
    linarith

theorem sign_consistency_main : main_sign_consistency_theorem := by
  intro A h_step_bound h_intro_var_6 h_tower_var h_log_norm_identity h_main_8 K _ _ σ τ hστ n h D α e hα he0 log_height_bound h_approx_main hD hE R h_intro_var_19 h_eventually_bound
    m hm
  obtain ⟨s₀, hs₀⟩ := h_intro_var_19
  have hz : Function.Injective fun s => σ (α s) := by
    intro i j hij
    by_contra kernel_nonzero
    have hij' : α i = α j := σ.injective hij
    apply hα.2 i j kernel_nonzero 1 one_pos
    rw [hij', div_self (hα.1 j), one_pow]
  have h_applied_lemma_2 := h_intro_var_6 n _ _ hz hE R m
  refine ⟨h_applied_lemma_2, ?_⟩
  apply real_part_sign_when_close h_applied_lemma_2
  rw [power_sum_split_by_norm _ _ R m, add_sub_cancel_left]
  have r_nonneg : 0 < R := hs₀ ▸ norm_pos_iff.mpr ((map_ne_zero σ).mpr (hα.1 s₀))
  have g_le_n := denominator_bound_at_least_two (Module.finrank ℚ K) h
  obtain ⟨G, h_zero⟩ : ∃ G : ℝ, G = bound_d_h (Module.finrank ℚ K) h := ⟨_, rfl⟩
  have term_juztjx : 2 ≤ G := by rw [h_zero]; exact_mod_cast g_le_n
  have hA' : ∀ k ≤ n, A k 0 (Module.finrank ℚ K)
      (2 * bound_d_h (Module.finrank ℚ K) h * n * h) ≤ (Finset.range (n + 1)).sup
        (fun n' => A n' 0 (Module.finrank ℚ K)
          (2 * bound_d_h (Module.finrank ℚ K) h * n * h)) :=
    fun k hk => Finset.le_sup (f := fun n' => A n' 0 (Module.finrank ℚ K)
      (2 * bound_d_h (Module.finrank ℚ K) h * n * h))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have hm1 : (Finset.range (n + 1)).sup (fun n' => A n' 0 (Module.finrank ℚ K)
      (2 * bound_d_h (Module.finrank ℚ K) h * n * h)) * (1 + 2 * n * h + D) ≤ m :=
    le_trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) hm
  have exponential_inverse_for_level_two : 2 * bound_d_h (Module.finrank ℚ K) h * (n + 2 * Module.finrank ℚ K * h) + 1
      ≤ m := le_trans (Nat.add_le_add_right (Nat.le_add_left _ _) 1) hm
  set S := (Finset.range (n + 1)).sup (fun n' => A n' 0 (Module.finrank ℚ K)
      (2 * bound_d_h (Module.finrank ℚ K) h * n * h)) with hS
  clear_value S
  have h_bound_m : (S : ℝ) * (1 + 2 * n * h + D) ≤ m := by
    exact_mod_cast hm1
  have h_m_lower_bound : 2 * G * (n + 2 * (Module.finrank ℚ K : ℝ) * h) + 1 ≤ m := by
    rw [h_zero]
    exact_mod_cast exponential_inverse_for_level_two
  have ideal_restriction_norm_bound := dominant_power_sum_lower_bound A h_log_norm_identity h_main_8 σ α e hα he0 log_height_bound h_approx_main hD s₀ hs₀ _ _ hA' m h_bound_m
  have bound_monotone_exponent := non_dominant_power_sum_bound h_step_bound h_tower_var σ τ hστ α e hα.1 log_height_bound h_approx_main s₀ hs₀ h_eventually_bound m
  rw [← h_zero] at bound_monotone_exponent
  have ht : (((2 * bound_d_h (Module.finrank ℚ K) h * n * h : ℕ) : ℝ)) = 2 * G * n * h := by
    rw [h_zero]
    push_cast
    ring
  rw [ht] at ideal_restriction_norm_bound
  refine lt_of_le_of_lt bound_monotone_exponent (lt_of_lt_of_le ?_ ideal_restriction_norm_bound)
  have h_min_spec : 0 < G := by linarith
  have hn1 : (1 : ℝ) ≤ n := by
    have : 0 < n := Fin.pos s₀
    exact_mod_cast this
  have hq : (n * h : ℝ) / (2 * G * n * h + 1) ≤ 1 / (2 * G) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have integrality_iff_real_cast : (m : ℝ) * ((n * h : ℝ) / (2 * G * n * h + 1)) ≤ m / (2 * G) := by
    calc (m : ℝ) * ((n * h : ℝ) / (2 * G * n * h + 1)) ≤ m * (1 / (2 * G)) :=
          mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)
      _ = m / (2 * G) := by ring
  have subgroup_index_finite : (n : ℝ) + 2 * ((Module.finrank ℚ K : ℝ) * h) < m / (2 * G) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have half_r_s_eq : (m : ℝ) / G = m / (2 * G) + m / (2 * G) := by
    field_simp
    ring
  have v_le_bound_expr : (n : ℝ) + (Module.finrank ℚ K : ℝ) * h - m / G <
      -((Module.finrank ℚ K : ℝ) * h + m * ((n * h : ℝ) / (2 * G * n * h + 1))) := by
    linarith
  have h_one_minus_nonzero : 0 ≤ 1 - 1 / G := by
    rw [sub_nonneg, div_le_one h_min_spec]
    linarith
  have house_pow_le_pow_house : (1 - 1 / G) ^ m ≤ Real.exp (-(m / G)) := by
    calc (1 - 1 / G) ^ m ≤ Real.exp (-(1 / G)) ^ m :=
          pow_le_pow_left₀ h_one_minus_nonzero (Real.one_sub_le_exp_neg _) m
      _ = Real.exp (-(m / G)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
  have hn : (n : ℝ) ≤ Real.exp n := by linarith [Real.add_one_le_exp (n : ℝ)]
  calc (n : ℝ) * (Real.exp ((Module.finrank ℚ K : ℝ) * h) * ((1 - 1 / G) * R) ^ m)
      ≤ Real.exp n * (Real.exp ((Module.finrank ℚ K : ℝ) * h) *
          (Real.exp (-(m / G)) * R ^ m)) := by
        rw [mul_pow]
        refine mul_le_mul hn (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right house_pow_le_pow_house (pow_nonneg r_nonneg.le _)) (Real.exp_pos _).le)
          (by positivity) (Real.exp_pos _).le
    _ = R ^ m * Real.exp (n + (Module.finrank ℚ K : ℝ) * h - m / G) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_add]
        ring
    _ < R ^ m * Real.exp (-((Module.finrank ℚ K : ℝ) * h +
          m * ((n * h : ℝ) / (2 * G * n * h + 1)))) :=
        mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr v_le_bound_expr) (pow_pos r_nonneg m)

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
