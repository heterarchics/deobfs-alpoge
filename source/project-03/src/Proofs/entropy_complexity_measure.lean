module
public import Proofs.entropy_sumset_balance

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.complexity_tail_measure
open Finset Real entropy_sumset_definitions
open scoped Classical

variable {Ω Ω₁ Ω₂ α β : Type}

private theorem measure_decomposition_by_label_complexity_tail_measure (μ : finitely_supported_weighted_measure Ω) (lam : Ω → α) (E : Ω → Prop) :
    μ.measure_of_event E = ∑ l ∈ μ.supp.image lam, μ.measure_of_event (fun ω => lam ω = l ∧ E ω) := by
  unfold finitely_supported_weighted_measure.measure_of_event
  rw [← Finset.sum_fiberwise_of_maps_to (s := μ.supp.filter E) (t := μ.supp.image lam) (g := lam)
    (fun ω hω => Finset.mem_image_of_mem lam (Finset.mem_filter.mp hω).1)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.filter_filter]
  congr 1
  ext ω
  simp only [Finset.mem_filter]
  tauto

private theorem measure_monotone_event (μ : finitely_supported_weighted_measure Ω) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.measure_of_event E ≤ μ.measure_of_event F :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.monotone_filter_right _ fun ω _ hω => h ω hω)
    fun ω _ _ => hμ.1 ω

private theorem measure_nonneg_entropy_measure_bound (μ : finitely_supported_weighted_measure Ω) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) (E : Ω → Prop) : 0 ≤ μ.measure_of_event E :=
  Finset.sum_nonneg fun ω _ => hμ.1 ω

private theorem bound_a_by_m_times_function {a m : ℝ} (ha : 0 ≤ a) (ham : a ≤ m) :
    a ≤ m * entropy_like_function (a / m) := by
  rcases (ha.trans ham).eq_or_lt with hm | hm
  · subst hm; linarith
  have zero_character_bounded_denominator : 0 ≤ a / m := div_nonneg ha hm.le
  have integral_valued_implies_bounded_denominator : a / m ≤ 1 := (div_le_one hm).mpr ham
  have nonvanishing_log_representation : a / m * Real.log (a / m) ≤ 0 := Real.mul_log_nonpos zero_character_bounded_denominator integral_valued_implies_bounded_denominator
  have : m * (a / m) = a := by field_simp
  unfold entropy_like_function
  nlinarith

private theorem upper_bound_by_one {q : ℝ} (hq : 0 ≤ q) : entropy_like_function q ≤ 1 := by
  unfold entropy_like_function
  rcases hq.eq_or_lt with h | h
  · subst h; simp
  have := Real.one_sub_inv_le_log_of_pos h
  have h2 : q * (1 - q⁻¹) ≤ q * Real.log q := mul_le_mul_of_nonneg_left this h.le
  have h3 : q * (1 - q⁻¹) = q - 1 := by field_simp
  linarith

private theorem complexity_bounded_by_two (μ : finitely_supported_weighted_measure Ω) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) (X : Ω → ℤ) (lam : Ω → α) (R : ℝ) :
    conditional_entropy_sum μ X lam R ≤ 2 := by
  have house_one_le_one_house_function_and_theta_polynomials : ∑ l ∈ μ.supp.image lam, μ.measure_of_event (fun ω => lam ω = l) = 1 := by
    have := measure_decomposition_by_label_complexity_tail_measure μ lam (fun _ => True)
    simp only [and_true] at this
    rw [← this]
    unfold finitely_supported_weighted_measure.measure_of_event
    simpa using hμ.2
  have side : ∀ s : ℤ, ∑ l ∈ μ.supp.image lam, μ.measure_of_event (fun ω => lam ω = l) *
      entropy_like_function (μ.measure_of_event (fun ω => lam ω = l ∧ R < ((s * X ω : ℤ) : ℝ)) / μ.measure_of_event (fun ω => lam ω = l))
        ≤ 1 := by
    intro s
    calc _ ≤ ∑ l ∈ μ.supp.image lam, μ.measure_of_event (fun ω => lam ω = l) * 1 := by
          refine Finset.sum_le_sum fun l _ => ?_
          have hm := measure_nonneg_entropy_measure_bound μ hμ (fun ω => lam ω = l)
          have ha := measure_nonneg_entropy_measure_bound μ hμ (fun ω => lam ω = l ∧ R < ((s * X ω : ℤ) : ℝ))
          exact mul_le_mul_of_nonneg_left (upper_bound_by_one (div_nonneg ha hm)) hm
      _ = 1 := by simpa using house_one_le_one_house_function_and_theta_polynomials
  unfold conditional_entropy_sum
  rw [Finset.sum_pair (by norm_num : (1 : ℤ) ≠ -1)]
  linarith [side 1, side (-1)]

private theorem tail_measure_le_complexity (μ : finitely_supported_weighted_measure Ω) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) (X : Ω → ℤ) (lam : Ω → α) {t : ℝ}
    (ht : 0 ≤ t) : μ.measure_of_event (fun ω => t < |(X ω : ℝ)|) ≤ conditional_entropy_sum μ X lam t := by
  have split : μ.measure_of_event (fun ω => t < |(X ω : ℝ)|) =
      μ.measure_of_event (fun ω => t < ((1 * X ω : ℤ) : ℝ)) + μ.measure_of_event (fun ω => t < ((-1 * X ω : ℤ) : ℝ)) := by
    unfold finitely_supported_weighted_measure.measure_of_event
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    push_cast
    simp only [one_mul, neg_one_mul, lt_abs]
    by_cases h1 : t < (X ω : ℝ) <;> by_cases h2 : t < -(X ω : ℝ)
    · exfalso; linarith
    all_goals simp [h1, h2]
  have side : ∀ s : ℤ, μ.measure_of_event (fun ω => t < ((s * X ω : ℤ) : ℝ)) ≤
      ∑ l ∈ μ.supp.image lam, μ.measure_of_event (fun ω => lam ω = l) *
        entropy_like_function (μ.measure_of_event (fun ω => lam ω = l ∧ t < ((s * X ω : ℤ) : ℝ)) / μ.measure_of_event (fun ω => lam ω = l)) := by
    intro s
    rw [measure_decomposition_by_label_complexity_tail_measure μ lam]
    refine Finset.sum_le_sum fun l _ => bound_a_by_m_times_function (measure_nonneg_entropy_measure_bound μ hμ _) ?_
    exact measure_monotone_event μ hμ fun ω h => h.1
  rw [split]
  unfold conditional_entropy_sum
  rw [Finset.sum_pair (by norm_num : (1 : ℤ) ≠ -1)]
  exact add_le_add (side 1) (side (-1))

private theorem abs_int_eq_natAbs (n : ℤ) : |(n : ℝ)| = (n.natAbs : ℝ) := by
  rw [Nat.cast_natAbs, Int.cast_abs]

private theorem measure_zero_beyond_bound (μ : finitely_supported_weighted_measure Ω) (X : Ω → ℤ) (T : ℕ)
    (hT : ∀ ω ∈ μ.supp, (X ω).natAbs ≤ T) : μ.measure_of_event (fun ω => (T : ℝ) < |(X ω : ℝ)|) = 0 := by
  unfold finitely_supported_weighted_measure.measure_of_event
  refine Finset.sum_eq_zero fun ω hω => ?_
  rw [Finset.mem_filter] at hω
  have h1 := hT ω hω.1
  have h3 : (T : ℝ) < |(X ω : ℝ)| := hω.2
  rw [abs_int_eq_natAbs] at h3
  have h2 : T < (X ω).natAbs := by exact_mod_cast h3
  omega

private theorem expected_abs_as_tail_sum (μ : finitely_supported_weighted_measure Ω) (X : Ω → ℤ) (T : ℕ)
    (hT : ∀ ω ∈ μ.supp, (X ω).natAbs ≤ T) :
    μ.expected_value (fun ω => |(X ω : ℝ)|) = ∑ t ∈ range T, μ.measure_of_event (fun ω => (t : ℝ) < |(X ω : ℝ)|) := by
  unfold finitely_supported_weighted_measure.expected_value finitely_supported_weighted_measure.measure_of_event
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω hω => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have h_set_eq_singleton : (range T).filter (fun t : ℕ => (t : ℝ) < |(X ω : ℝ)|) = range (X ω).natAbs := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, abs_int_eq_natAbs, Nat.cast_lt]
    have := hT ω hω
    omega
  rw [h_set_eq_singleton, Finset.card_range, abs_int_eq_natAbs, mul_comm]

private def max_abs_int_pair (μ : finitely_supported_weighted_measure Ω) (X : Ω → ℤ) : ℕ := μ.supp.sup fun ω => (X ω).natAbs

private theorem natAbs_le_sup_on_support (μ : finitely_supported_weighted_measure Ω) (X : Ω → ℤ) {ω : Ω} (hω : ω ∈ μ.supp) :
    (X ω).natAbs ≤ max_abs_int_pair μ X :=
  Finset.le_sup (f := fun ω => (X ω).natAbs) hω

theorem exists_zero_coupling_measure (μ₁ : finitely_supported_weighted_measure Ω₁) (μ₂ : finitely_supported_weighted_measure Ω₂) (X : Ω₁ → ℤ) (Y : Ω₂ → ℤ) :
    ∃ T : ℕ, tail_measure_sum μ₁ μ₂ X Y T = 0 := by
  refine ⟨max_abs_int_pair μ₁ X + max_abs_int_pair μ₂ Y, ?_⟩
  unfold tail_measure_sum
  rw [measure_zero_beyond_bound μ₁ X _ fun ω hω => (natAbs_le_sup_on_support μ₁ X hω).trans (Nat.le_add_right _ _),
    measure_zero_beyond_bound μ₂ Y _ fun ω hω => (natAbs_le_sup_on_support μ₂ Y hω).trans (Nat.le_add_left _ _), add_zero]

private theorem antitone_sum_bound (u g : ℕ → ℝ) (R₁ : ℕ) (hanti : Antitone u)
    (hu2 : ∀ t, u t ≤ 2) (h_valuation_bounds : ∀ t, u t ≤ g t) (h_g4_le_a : g R₁ ≤ 4)
    (decay : ∀ R, R₁ ≤ R → g (4 * R) ≤ g R / 8) (n : ℕ) :
    ∑ t ∈ range (4 ^ n * R₁), u t ≤ 26 * R₁ - 24 * R₁ / 2 ^ n := by
  have hg : ∀ n : ℕ, g (4 ^ n * R₁) ≤ 4 / 8 ^ n := by
    intro n
    induction n with
    | zero => simpa using h_g4_le_a
    | succ n ih =>
      have hle : R₁ ≤ 4 ^ n * R₁ := Nat.le_mul_of_pos_left _ (by positivity)
      have h := decay _ hle
      rw [show 4 ^ (n + 1) * R₁ = 4 * (4 ^ n * R₁) by ring]
      calc g (4 * (4 ^ n * R₁)) ≤ g (4 ^ n * R₁) / 8 := h
        _ ≤ 4 / 8 ^ n / 8 := by linarith
        _ = 4 / 8 ^ (n + 1) := by rw [pow_succ]; field_simp
  induction n with
  | zero =>
    simp only [pow_zero, one_mul, div_one]
    calc ∑ t ∈ range R₁, u t ≤ ∑ t ∈ range R₁, (2 : ℝ) := Finset.sum_le_sum fun t _ => hu2 t
      _ = 26 * R₁ - 24 * R₁ := by simp; ring
  | succ n ih =>
    have hmono : 4 ^ n * R₁ ≤ 4 ^ (n + 1) * R₁ :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n))
    rw [← Finset.sum_range_add_sum_Ico _ hmono]
    have h_coeff_sum_eq : ∑ t ∈ Ico (4 ^ n * R₁) (4 ^ (n + 1) * R₁), u t ≤ 12 * R₁ / 2 ^ n := by
      calc ∑ t ∈ Ico (4 ^ n * R₁) (4 ^ (n + 1) * R₁), u t
          ≤ ∑ t ∈ Ico (4 ^ n * R₁) (4 ^ (n + 1) * R₁), (4 / 8 ^ n : ℝ) :=
            Finset.sum_le_sum fun t ht =>
              (hanti (Finset.mem_Ico.mp ht).1).trans ((h_valuation_bounds _).trans (hg n))
        _ = 12 * R₁ / 2 ^ n := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hmono]
          have z_sub_x_ne_zero : (8 : ℝ) ^ n = 4 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
          push_cast
          rw [z_sub_x_ne_zero, pow_succ]
          field_simp
          ring
    have h2 : (24 : ℝ) * R₁ / 2 ^ (n + 1) = 12 * R₁ / 2 ^ n := by rw [pow_succ]; field_simp; ring
    have h3 : (24 : ℝ) * R₁ / 2 ^ n = 2 * (12 * R₁ / 2 ^ n) := by ring
    linarith

theorem decay_implies_integral_bound (μ₁ : finitely_supported_weighted_measure Ω₁) (μ₂ : finitely_supported_weighted_measure Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ)
    (mu : Ω₂ → β) (h₁ : μ₁.is_probability_measure_entropy_mutual_information_fundamentals) (h₂ : μ₂.is_probability_measure_entropy_mutual_information_fundamentals) (R₁ : ℕ) (hR₁ : 1 ≤ R₁)
    (decay : ∀ R : ℕ, R₁ ≤ R → conditional_entropy_sum μ₁ X lam (4 * R) + conditional_entropy_sum μ₂ Y mu (4 * R) ≤
        (conditional_entropy_sum μ₁ X lam R + conditional_entropy_sum μ₂ Y mu R) / 8) :
    μ₁.expected_value (fun ω => |(X ω : ℝ)|) + μ₂.expected_value (fun ω => |(Y ω : ℝ)|) ≤ 26 * R₁ := by
  set T := max_abs_int_pair μ₁ X + max_abs_int_pair μ₂ Y
  have hX : ∀ ω ∈ μ₁.supp, (X ω).natAbs ≤ T := fun ω hω =>
    (natAbs_le_sup_on_support μ₁ X hω).trans (Nat.le_add_right _ _)
  have hY : ∀ ω ∈ μ₂.supp, (Y ω).natAbs ≤ T := fun ω hω =>
    (natAbs_le_sup_on_support μ₂ Y hω).trans (Nat.le_add_left _ _)
  set u : ℕ → ℝ := fun t => tail_measure_sum μ₁ μ₂ X Y t with hu
  set g : ℕ → ℝ := fun R => conditional_entropy_sum μ₁ X lam R + conditional_entropy_sum μ₂ Y mu R with hg
  have hsum : μ₁.expected_value (fun ω => |(X ω : ℝ)|) + μ₂.expected_value (fun ω => |(Y ω : ℝ)|) = ∑ t ∈ range T, u t := by
    rw [expected_abs_as_tail_sum μ₁ X T hX, expected_abs_as_tail_sum μ₂ Y T hY, ← Finset.sum_add_distrib]
    rfl
  have hu0 : ∀ t, 0 ≤ u t := fun t => add_nonneg (measure_nonneg_entropy_measure_bound μ₁ h₁ _) (measure_nonneg_entropy_measure_bound μ₂ h₂ _)
  have hanti : Antitone u := by
    intro t t' htt'
    have hc : (t : ℝ) ≤ t' := by exact_mod_cast htt'
    exact add_le_add (measure_monotone_event μ₁ h₁ fun ω h => lt_of_le_of_lt hc h)
      (measure_monotone_event μ₂ h₂ fun ω h => lt_of_le_of_lt hc h)
  have house_one_le_one_house_function_and_theta_polynomials : ∀ (Ω : Type) (μ : finitely_supported_weighted_measure Ω), μ.is_probability_measure_entropy_mutual_information_fundamentals → ∀ E : Ω → Prop, μ.measure_of_event E ≤ 1 := by
    intro Ω μ hμ E
    calc μ.measure_of_event E ≤ μ.measure_of_event (fun _ => True) := measure_monotone_event μ hμ fun _ _ => trivial
      _ = 1 := by unfold finitely_supported_weighted_measure.measure_of_event; simpa using hμ.2
  have hu2 : ∀ t, u t ≤ 2 := fun t => by
    have := house_one_le_one_house_function_and_theta_polynomials _ μ₁ h₁ (fun ω => (t : ℝ) < |(X ω : ℝ)|)
    have := house_one_le_one_house_function_and_theta_polynomials _ μ₂ h₂ (fun ω => (t : ℝ) < |(Y ω : ℝ)|)
    simp only [hu, tail_measure_sum]
    linarith
  have h_valuation_bounds : ∀ t, u t ≤ g t := fun t =>
    add_le_add (tail_measure_le_complexity μ₁ h₁ X lam (Nat.cast_nonneg t))
      (tail_measure_le_complexity μ₂ h₂ Y mu (Nat.cast_nonneg t))
  have h_g4_le_a : g R₁ ≤ 4 := by
    have := complexity_bounded_by_two μ₁ h₁ X lam R₁
    have := complexity_bounded_by_two μ₂ h₂ Y mu R₁
    simp only [hg]
    linarith
  have h_cont : ∀ R, R₁ ≤ R → g (4 * R) ≤ g R / 8 := fun R hR => by
    have := decay R hR
    simp only [hg]
    push_cast
    exact this
  have hT : T ≤ 4 ^ T * R₁ :=
    (Nat.lt_pow_self (by norm_num : 1 < 4)).le.trans (Nat.le_mul_of_pos_right _ hR₁)
  have log_bound := antitone_sum_bound u g R₁ hanti hu2 h_valuation_bounds h_g4_le_a h_cont T
  have hsub : ∑ t ∈ range T, u t ≤ ∑ t ∈ range (4 ^ T * R₁), u t :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hT) fun t _ _ => hu0 t
  have hpos : 0 ≤ (24 : ℝ) * R₁ / 2 ^ T := by positivity
  linarith

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.complexity_tail_measure
