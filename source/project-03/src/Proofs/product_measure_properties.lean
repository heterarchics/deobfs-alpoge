module
public import Proofs.conditional_entropy_decomposition

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.product_multiplicativity_entropy_decomposition_determinant
open Finset Real entropy_sumset_definitions neg_mul_log_estimates conditional_expectation_and_entropy_decomposition
open scoped Classical

variable {Ω Ω₁ Ω₂ α β : Type}

private theorem measure_nonneg_conditional_expectation_and_entropy_decomposition (μ : finitely_supported_weighted_measure Ω) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) (E : Ω → Prop) : 0 ≤ μ.measure_of_event E :=
  Finset.sum_nonneg fun ω _ => hμ.1 ω

private theorem measure_monotone_conditional_expectation_and_entropy_decomposition (μ : finitely_supported_weighted_measure Ω) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.measure_of_event E ≤ μ.measure_of_event F := by
  unfold finitely_supported_weighted_measure.measure_of_event
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun ω hω => by simp only [Finset.mem_filter] at hω ⊢; exact ⟨hω.1, h ω hω.2⟩) (fun ω _ _ => hμ.1 ω)

private theorem measure_of_trivial_set_is_one (μ : finitely_supported_weighted_measure Ω) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) : μ.measure_of_event (fun _ => True) = 1 := by
  unfold finitely_supported_weighted_measure.measure_of_event
  simpa using hμ.2

private theorem measure_support_nonempty (μ : finitely_supported_weighted_measure Ω) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) : μ.supp.Nonempty :=
  Finset.nonempty_of_sum_ne_zero (by rw [hμ.2]; exact one_ne_zero)

theorem prod_measure_of_pair_event (μ₁ : finitely_supported_weighted_measure Ω₁) (μ₂ : finitely_supported_weighted_measure Ω₂) (E : Ω₁ → Prop) (F : Ω₂ → Prop) :
    (μ₁.finset_prod_x μ₂).measure_of_event (fun ω => E ω.1 ∧ F ω.2) = μ₁.measure_of_event E * μ₂.measure_of_event F := by
  simp only [finitely_supported_weighted_measure.measure_of_event, finitely_supported_weighted_measure.finset_prod_x]
  rw [Finset.filter_product, Finset.sum_product, Finset.sum_mul_sum]

theorem product_measure_first_projection (μ₁ : finitely_supported_weighted_measure Ω₁) (μ₂ : finitely_supported_weighted_measure Ω₂) (h₂ : μ₂.is_probability_measure_entropy_mutual_information_fundamentals) (E : Ω₁ → Prop) :
    (μ₁.finset_prod_x μ₂).measure_of_event (fun ω => E ω.1) = μ₁.measure_of_event E := by
  have h := prod_measure_of_pair_event μ₁ μ₂ E (fun _ => True)
  simp only [and_true] at h
  rw [h, measure_of_trivial_set_is_one μ₂ h₂, mul_one]

theorem product_measure_fiber_measure (μ₁ : finitely_supported_weighted_measure Ω₁) (μ₂ : finitely_supported_weighted_measure Ω₂) (h₁ : μ₁.is_probability_measure_entropy_mutual_information_fundamentals) (F : Ω₂ → Prop) :
    (μ₁.finset_prod_x μ₂).measure_of_event (fun ω => F ω.2) = μ₂.measure_of_event F := by
  have h := prod_measure_of_pair_event μ₁ μ₂ (fun _ => True) F
  simp only [true_and] at h
  rw [h, measure_of_trivial_set_is_one μ₁ h₁, one_mul]

theorem prod_measure_is_probability (μ₁ : finitely_supported_weighted_measure Ω₁) (μ₂ : finitely_supported_weighted_measure Ω₂) (h₁ : μ₁.is_probability_measure_entropy_mutual_information_fundamentals) (h₂ : μ₂.is_probability_measure_entropy_mutual_information_fundamentals) : (μ₁.finset_prod_x μ₂).is_probability_measure_entropy_mutual_information_fundamentals := by
  refine ⟨fun ω => mul_nonneg (h₁.1 ω.1) (h₂.1 ω.2), ?_⟩
  simp only [finitely_supported_weighted_measure.finset_prod_x]
  rw [Finset.sum_product, ← Finset.sum_mul_sum, h₁.2, h₂.2, one_mul]

private theorem prod_finset_image_fst {δ : Type} (s : Finset Ω₁) (t : Finset Ω₂) (ht : t.Nonempty) (h : Ω₁ → δ) :
    (s ×ˢ t).image (fun ω => h ω.1) = s.image h := by
  ext x
  simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, -⟩, rfl⟩
    exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨b, hb⟩ := ht
    exact ⟨a, b, ⟨ha, hb⟩, rfl⟩

private theorem prod_finset_image_snd {δ : Type} (s : Finset Ω₁) (t : Finset Ω₂) (hs : s.Nonempty) (h : Ω₂ → δ) :
    (s ×ˢ t).image (fun ω => h ω.2) = t.image h := by
  ext x
  simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨-, hb⟩, rfl⟩
    exact ⟨b, hb, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨a, ha⟩ := hs
    exact ⟨a, b, ⟨ha, hb⟩, rfl⟩

private theorem prod_expectation_fst (μ₁ : finitely_supported_weighted_measure Ω₁) (μ₂ : finitely_supported_weighted_measure Ω₂) (h₂ : μ₂.is_probability_measure_entropy_mutual_information_fundamentals) {δ : Type} (h : Ω₁ → δ) :
    (μ₁.finset_prod_x μ₂).entropy_of_map (fun ω => h ω.1) = μ₁.entropy_of_map h := by
  have hsupp : (μ₁.finset_prod_x μ₂).supp = μ₁.supp ×ˢ μ₂.supp := rfl
  simp only [finitely_supported_weighted_measure.entropy_of_map]
  rw [hsupp, prod_finset_image_fst _ _ (measure_support_nonempty μ₂ h₂)]
  exact Finset.sum_congr rfl fun x _ => congrArg negMulLog (product_measure_first_projection μ₁ μ₂ h₂ (fun a => h a = x))

private theorem prod_expectation_snd (μ₁ : finitely_supported_weighted_measure Ω₁) (μ₂ : finitely_supported_weighted_measure Ω₂) (h₁ : μ₁.is_probability_measure_entropy_mutual_information_fundamentals) {δ : Type} (h : Ω₂ → δ) :
    (μ₁.finset_prod_x μ₂).entropy_of_map (fun ω => h ω.2) = μ₂.entropy_of_map h := by
  have hsupp : (μ₁.finset_prod_x μ₂).supp = μ₁.supp ×ˢ μ₂.supp := rfl
  simp only [finitely_supported_weighted_measure.entropy_of_map]
  rw [hsupp, prod_finset_image_snd _ _ (measure_support_nonempty μ₁ h₁)]
  exact Finset.sum_congr rfl fun x _ => congrArg negMulLog (product_measure_fiber_measure μ₁ μ₂ h₁ (fun a => h a = x))

theorem prod_covariance_fst (μ₁ : finitely_supported_weighted_measure Ω₁) (μ₂ : finitely_supported_weighted_measure Ω₂) (h₂ : μ₂.is_probability_measure_entropy_mutual_information_fundamentals) (f : Ω₁ → α) (g : Ω₁ → β) :
    (μ₁.finset_prod_x μ₂).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => f ω.1) (fun ω => g ω.1) = μ₁.conditional_entropy_entropy_mutual_information_fundamentals f g := by
  unfold finitely_supported_weighted_measure.conditional_entropy_entropy_mutual_information_fundamentals
  exact congrArg₂ (· - ·) (prod_expectation_fst μ₁ μ₂ h₂ (fun x => (f x, g x))) (prod_expectation_fst μ₁ μ₂ h₂ g)

theorem prod_covariance_snd (μ₁ : finitely_supported_weighted_measure Ω₁) (μ₂ : finitely_supported_weighted_measure Ω₂) (h₁ : μ₁.is_probability_measure_entropy_mutual_information_fundamentals) (f : Ω₂ → α) (g : Ω₂ → β) :
    (μ₁.finset_prod_x μ₂).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => f ω.2) (fun ω => g ω.2) = μ₂.conditional_entropy_entropy_mutual_information_fundamentals f g := by
  unfold finitely_supported_weighted_measure.conditional_entropy_entropy_mutual_information_fundamentals
  exact congrArg₂ (· - ·) (prod_expectation_snd μ₁ μ₂ h₁ (fun x => (f x, g x))) (prod_expectation_snd μ₁ μ₂ h₁ g)

theorem prod_mgf_fst (μ₁ : finitely_supported_weighted_measure Ω₁) (μ₂ : finitely_supported_weighted_measure Ω₂) (h₂ : μ₂.is_probability_measure_entropy_mutual_information_fundamentals) (Z : Ω₁ → ℤ) (lam : Ω₁ → α)
    (t : ℝ) : conditional_expectation_def (μ₁.finset_prod_x μ₂) (fun ω => Z ω.1) (fun ω => lam ω.1) t = conditional_expectation_def μ₁ Z lam t := by
  have hsupp : (μ₁.finset_prod_x μ₂).supp = μ₁.supp ×ˢ μ₂.supp := rfl
  unfold conditional_expectation_def
  rw [hsupp, prod_finset_image_fst _ _ (measure_support_nonempty μ₂ h₂)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [show ((μ₁.finset_prod_x μ₂).measure_of_event fun ω => lam ω.1 = l) = μ₁.measure_of_event fun ω => lam ω = l from
      product_measure_first_projection μ₁ μ₂ h₂ (fun a => lam a = l),
    show ((μ₁.finset_prod_x μ₂).measure_of_event fun ω => lam ω.1 = l ∧ t < (Z ω.1 : ℝ)) = μ₁.measure_of_event fun ω => lam ω = l ∧ t < (Z ω : ℝ)
      from product_measure_first_projection μ₁ μ₂ h₂ (fun a => lam a = l ∧ t < (Z a : ℝ))]

theorem prod_mgf_snd (μ₁ : finitely_supported_weighted_measure Ω₁) (μ₂ : finitely_supported_weighted_measure Ω₂) (h₁ : μ₁.is_probability_measure_entropy_mutual_information_fundamentals) (Z : Ω₂ → ℤ) (lam : Ω₂ → α)
    (t : ℝ) : conditional_expectation_def (μ₁.finset_prod_x μ₂) (fun ω => Z ω.2) (fun ω => lam ω.2) t = conditional_expectation_def μ₂ Z lam t := by
  have hsupp : (μ₁.finset_prod_x μ₂).supp = μ₁.supp ×ˢ μ₂.supp := rfl
  unfold conditional_expectation_def
  rw [hsupp, prod_finset_image_snd _ _ (measure_support_nonempty μ₁ h₁)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [show ((μ₁.finset_prod_x μ₂).measure_of_event fun ω => lam ω.2 = l) = μ₂.measure_of_event fun ω => lam ω = l from
      product_measure_fiber_measure μ₁ μ₂ h₁ (fun a => lam a = l),
    show ((μ₁.finset_prod_x μ₂).measure_of_event fun ω => lam ω.2 = l ∧ t < (Z ω.2 : ℝ)) = μ₂.measure_of_event fun ω => lam ω = l ∧ t < (Z ω : ℝ)
      from product_measure_fiber_measure μ₁ μ₂ h₁ (fun a => lam a = l ∧ t < (Z a : ℝ))]

private theorem bound_a_by_m_times_entropy_ratio {a m : ℝ} (ha : 0 ≤ a) (ham : a ≤ m) :
    a ≤ m * entropy_like_function (a / m) := by
  rcases eq_or_lt_of_le (ha.trans ham) with hm | hm
  · have : a = 0 := le_antisymm (hm ▸ ham) ha
    rw [this, ← hm]
    simp
  · have h1 : a / m ≤ 1 := (div_le_one hm).mpr ham
    have h2 := conditional_entropy_decomposition.lower_bound_on_unit_interval (div_nonneg ha hm.le) h1
    calc a = m * (a / m) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hm.le

theorem probability_bound_by_mgf_quantity (μ : finitely_supported_weighted_measure Ω) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) (Z : Ω → ℤ) (lam : Ω → α) (t : ℝ) :
    μ.measure_of_event (fun ω => t < (Z ω : ℝ)) ≤ conditional_expectation_def μ Z lam t := by
  unfold conditional_expectation_def
  calc μ.measure_of_event (fun ω => t < (Z ω : ℝ))
      = ∑ l ∈ μ.supp.image lam, μ.measure_of_event (fun ω => lam ω = l ∧ t < (Z ω : ℝ)) := by
        rw [← conditional_entropy_decomposition.measure_partition_by_map μ (fun ω => t < (Z ω : ℝ)) lam]
        refine Finset.sum_congr rfl fun l _ => ?_
        congr 1
        funext ω
        exact propext and_comm
    _ ≤ _ := Finset.sum_le_sum fun l _ =>
        bound_a_by_m_times_entropy_ratio (measure_nonneg_conditional_expectation_and_entropy_decomposition μ hμ _) (measure_monotone_conditional_expectation_and_entropy_decomposition μ hμ fun ω h => h.1)

theorem mgf_quantity_antitone_in_threshold (μ : finitely_supported_weighted_measure Ω) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) (Z : Ω → ℤ) (lam : Ω → α) {t t' : ℝ} (h : t ≤ t') :
    conditional_expectation_def μ Z lam t' ≤ conditional_expectation_def μ Z lam t := by
  unfold conditional_expectation_def
  refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (measure_nonneg_conditional_expectation_and_entropy_decomposition μ hμ _)
  have hm := measure_nonneg_conditional_expectation_and_entropy_decomposition μ hμ (fun ω => lam ω = l)
  exact conditional_entropy_decomposition.monotone_on_unit_interval (div_nonneg (measure_nonneg_conditional_expectation_and_entropy_decomposition μ hμ _) hm)
    (div_le_div_of_nonneg_right (measure_monotone_conditional_expectation_and_entropy_decomposition μ hμ fun ω hω => ⟨hω.1, lt_of_le_of_lt h hω.2⟩) hm)
    (div_le_one_of_le₀ (measure_monotone_conditional_expectation_and_entropy_decomposition μ hμ fun ω hω => hω.1) hm)

theorem entropy_function_bounded_by_sqrt {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    entropy_like_function x ≤ 3 * Real.sqrt x := by
  rcases eq_or_lt_of_le h0 with hx0 | hxpos
  · rw [← hx0]
    simp [entropy_like_function]
  have hsq := Real.sqrt_pos.mpr hxpos
  have hss : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt h0
  have padic_val_bound : Real.sqrt x ≤ 1 := by
    have := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_one] at this
  have nonvanishing_log_representation : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt h0
  have v_le_bound_expr : Real.sqrt x * (-Real.log (Real.sqrt x)) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hsq)
    rw [Real.log_inv] at h
    have e : Real.sqrt x * (Real.sqrt x)⁻¹ = 1 := mul_inv_cancel₀ hsq.ne'
    nlinarith
  have hneg : -(x * Real.log x) ≤ 2 * Real.sqrt x := by
    have e : -(x * Real.log x) = 2 * Real.sqrt x * (Real.sqrt x * (-Real.log (Real.sqrt x))) := by
      rw [nonvanishing_log_representation]
      calc -(x * Real.log x) = -((Real.sqrt x * Real.sqrt x) * Real.log x) := by rw [hss]
        _ = _ := by ring
    rw [e]
    nlinarith
  have hxs : x ≤ Real.sqrt x := by nlinarith
  unfold entropy_like_function
  linarith

theorem exists_theta_for_positive_epsilon {ε : ℝ} (hε : 0 < ε) (epsilon_minus_one_mem : ε ≤ 1) : ∃ θ : ℝ, epsilon_theta_condition ε θ := by
  have l_pos : 0 ≤ Real.log (256 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  set τ := Real.exp (-(256 / ε) * Real.log (256 / ε)) with hτ
  have g_nonzero_tau : 0 < τ := Real.exp_pos _
  have hτ1 : τ ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [show (0 : ℝ) ≤ 256 / ε by positivity])
  set c := (ε / 9216) ^ 2 / 3 with hc
  have hc0 : 0 < c := by positivity
  have norm_bound_4 : 3 * c = (ε / 9216) ^ 2 := by rw [hc]; ring
  have hε' : ε / 9216 ≤ 1 / 9216 := by linarith
  have hc1 : 3 * c ≤ 1 / 1000 := by
    rw [norm_bound_4]
    have : 0 ≤ ε / 9216 := by positivity
    nlinarith
  have hφ : entropy_like_function (3 * c) ≤ ε / 3072 := by
    calc entropy_like_function (3 * c) ≤ 3 * Real.sqrt (3 * c) :=
          entropy_function_bounded_by_sqrt (by positivity) (by linarith)
      _ = ε / 3072 := by rw [norm_bound_4, Real.sqrt_sq (by positivity)]; ring
  have hmono : ∀ y, 0 ≤ y → y ≤ 3 * c → entropy_like_function y ≤ ε / 3072 := fun y hy h =>
    (conditional_entropy_decomposition.monotone_on_unit_interval hy h (by linarith)).trans hφ
  have log_height_division_bound : τ * c / τ = c := by field_simp
  refine ⟨τ * c, ?_⟩
  unfold epsilon_theta_condition
  refine ⟨by positivity, by nlinarith, ?_, τ, g_nonzero_tau, hτ1, ?_, ?_, ?_⟩
  · have := hmono (2 * (τ * c)) (by positivity) (by nlinarith)
    linarith
  · rw [one_div, Real.log_inv, hτ, Real.log_exp]
    apply le_of_eq
    field_simp
  · rw [log_height_division_bound]
    nlinarith
  · rw [log_height_division_bound]
    have := hmono (c + 2 * (τ * c)) (by positivity) (by nlinarith)
    linarith

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.product_multiplicativity_entropy_decomposition_determinant
