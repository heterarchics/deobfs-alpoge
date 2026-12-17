module
public import Proofs.pushforward_disagreement_bound

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.measure_concentration_and_tail_bounds
open Finset Real entropy_sumset_definitions conditional_entropy_decomposition pushforward_disagreement
open scoped Classical

variable {Ω γ : Type}

theorem half_shift_integer_ineq (j a : ℤ) : ((j : ℝ) + 1 / 2 < a) ↔ j < a := by
  constructor
  · intro h
    have : (j : ℝ) < a := by linarith
    exact_mod_cast this
  · intro h
    have : (j : ℝ) + 1 ≤ a := by exact_mod_cast Int.add_one_le_iff.mpr h
    linarith

theorem filter_card_bound_by_abs_diff (a b : ℤ) (r : ℕ) :
    (((Finset.range r).filter fun j : ℕ => ¬ (((j : ℝ) + 1 / 2 < a) ↔ ((j : ℝ) + 1 / 2 < b))).card : ℤ) ≤
      |a - b| := by
  have hsub := Finset.card_le_card_of_injOn (s := (Finset.range r).filter fun j : ℕ =>
      ¬ (((j : ℝ) + 1 / 2 < a) ↔ ((j : ℝ) + 1 / 2 < b)))
    (t := Finset.Ico (min a b) (max a b)) (fun j : ℕ => (j : ℤ)) (by
      intro j hj
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hj
      have h := hj.2
      have e1 := half_shift_integer_ineq j a
      have e2 := half_shift_integer_ineq j b
      push_cast at e1 e2
      rw [e1, e2] at h
      simp only [Finset.coe_Ico, Set.mem_Ico, min_le_iff, lt_max_iff]
      omega)
    (fun x _ y _ hxy => by simpa using hxy)
  rw [Int.card_Ico] at hsub
  have h0 : 0 ≤ max a b - min a b := by omega
  have : ((max a b - min a b).toNat : ℤ) = |a - b| := by
    rw [Int.toNat_of_nonneg h0, max_sub_min_eq_abs, abs_sub_comm]
  omega

theorem measure_nonneg_on_pair (ν : finitely_supported_weighted_measure Ω) (hν : ν.is_probability_measure_entropy_mutual_information_fundamentals) (W : Ω → γ) (p : Ω × Ω) : 0 ≤ (ν.indicator_embed W).w p :=
  div_nonneg (mul_nonneg (hν.1 _) (hν.1 _)) (Finset.sum_nonneg fun ω _ => hν.1 ω)

theorem measure_concentration_bound_measure_concentration_and_tail_bounds (ν : finitely_supported_weighted_measure Ω) (hν : ν.is_probability_measure_entropy_mutual_information_fundamentals) (W : Ω → γ) (D : Ω → ℤ) (r : ℕ) (hr : 1 ≤ r)
    (κ c : ℝ) (hκ : 0 < κ) (h_kappa_ge_one : 2 * κ ≤ 1) (hc : entropy_like_function (2 * κ) ≤ c)
    (fiber_ratio_result : ∀ j < r, c < ν.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => (j : ℝ) + 1 / 2 < D ω) W) :
    κ ≤ (ν.indicator_embed W).measure_of_event (fun p => (⌈κ * r⌉₊ : ℤ) ≤ |D p.1 - D p.2|) := by
  set frobenius_composition := ν.indicator_embed W with hcop
  set Δ : ℕ := ⌈κ * r⌉₊ with hΔ
  set E : ℕ → Ω × Ω → Prop := fun j p => ¬ (((j : ℝ) + 1 / 2 < D p.1) ↔ ((j : ℝ) + 1 / 2 < D p.2)) with hE
  set q : ℕ → ℝ := fun j => frobenius_composition.measure_of_event (E j) with h_def_q
  have hw : ∀ p, 0 ≤ frobenius_composition.w p := measure_nonneg_on_pair ν hν W
  have hq : ∀ j ∈ Finset.range r, c < entropy_like_function (q j) := fun j hj =>
    (fiber_ratio_result j (Finset.mem_range.mp hj)).trans_le (disagreement_bound_pushforward_disagreement ν hν _ W)
  have zero_character_bounded_denominator : ∀ j, 0 ≤ q j := fun j => Finset.sum_nonneg fun p _ => hw p
  by_contra hlt
  push Not at hlt
  have finrank_pos_12 : (0 : ℝ) < r := by exact_mod_cast hr
  have hsum : ∑ j ∈ Finset.range r, q j ≤ r * frobenius_composition.measure_of_event (fun p => (Δ : ℤ) ≤ |D p.1 - D p.2|) + κ * r := by
    have h1 : ∑ j ∈ Finset.range r, q j =
        ∑ p ∈ frobenius_composition.supp, frobenius_composition.w p * ((Finset.range r).filter fun j => E j p).card := by
      simp only [h_def_q, finitely_supported_weighted_measure.measure_of_event, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp [Finset.sum_ite, mul_comm]
      left
      congr
    have h_sum_bound_11 : ∑ p ∈ frobenius_composition.supp, frobenius_composition.w p = 1 := by
      have := pushforward_total_measure_one ν hν W
      simpa [finitely_supported_weighted_measure.measure_of_event] using this
    have h2 : ∀ p ∈ frobenius_composition.supp, frobenius_composition.w p * (((Finset.range r).filter fun j => E j p).card : ℝ) ≤
        r * (if (Δ : ℤ) ≤ |D p.1 - D p.2| then frobenius_composition.w p else 0) + κ * r * frobenius_composition.w p := by
      intro p _
      have hN := filter_card_bound_by_abs_diff (D p.1) (D p.2) r
      have term_effcmk : (((Finset.range r).filter fun j => E j p).card : ℝ) ≤ r := by
        exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_range r).le
      have h_eval_eq_one := mul_le_mul_of_nonneg_left term_effcmk (hw p)
      have mul_le_scaled_5 : 0 ≤ κ * r * frobenius_composition.w p := by have := hw p; positivity
      split_ifs with h
      · nlinarith [hw p]
      · push Not at h
        have hN' : (((Finset.range r).filter fun j => E j p).card : ℝ) ≤ Δ - 1 := by
          have : (((Finset.range r).filter fun j => E j p).card : ℤ) ≤ Δ - 1 := by
            simp only [hE] at hN ⊢; omega
          exact_mod_cast this
        have h_delta_lt : (Δ : ℝ) < κ * r + 1 := Nat.ceil_lt_add_one (by positivity)
        have := mul_le_mul_of_nonneg_left hN' (hw p)
        nlinarith [hw p]
    rw [h1]
    calc ∑ p ∈ frobenius_composition.supp, frobenius_composition.w p * (((Finset.range r).filter fun j => E j p).card : ℝ)
        ≤ ∑ p ∈ frobenius_composition.supp, (r * (if (Δ : ℤ) ≤ |D p.1 - D p.2| then frobenius_composition.w p else 0) + κ * r * frobenius_composition.w p) :=
          Finset.sum_le_sum h2
      _ = r * frobenius_composition.measure_of_event (fun p => (Δ : ℤ) ≤ |D p.1 - D p.2|) + κ * r := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h_sum_bound_11, ← Finset.sum_filter]
          simp [finitely_supported_weighted_measure.measure_of_event]
  have h_sum_range_eq_one : ∑ _j ∈ Finset.range r, (1 / (r : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
  have left_kernel_of_one_minus_eps := concave_on_nonneg_reals.le_map_sum (t := Finset.range r) (w := fun _ => 1 / (r : ℝ)) (p := q)
    (fun _ _ => by positivity) h_sum_range_eq_one (fun j _ => Set.mem_Ici.mpr (zero_character_bounded_denominator j))
  simp only [smul_eq_mul] at left_kernel_of_one_minus_eps
  have ideal_restriction_norm_bound : c < ∑ j ∈ Finset.range r, 1 / (r : ℝ) * entropy_like_function (q j) := by
    have := Finset.sum_lt_sum_of_nonempty (s := Finset.range r) (f := fun _ => 1 / (r : ℝ) * c)
      (g := fun j => 1 / (r : ℝ) * entropy_like_function (q j)) (Finset.nonempty_range_iff.mpr (by omega))
      (fun j hj => mul_lt_mul_of_pos_left (hq j hj) (by positivity))
    rwa [← Finset.sum_mul, h_sum_range_eq_one, one_mul] at this
  have h_sieve_weight : ∑ j ∈ Finset.range r, 1 / (r : ℝ) * q j ≤ 2 * κ := by
    rw [← Finset.mul_sum]
    have : 1 / (r : ℝ) * ∑ j ∈ Finset.range r, q j ≤ 1 / (r : ℝ) * (r * frobenius_composition.measure_of_event (fun p => (Δ : ℤ) ≤ |D p.1 - D p.2|) + κ * r) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    have e : 1 / (r : ℝ) * (r * frobenius_composition.measure_of_event (fun p => (Δ : ℤ) ≤ |D p.1 - D p.2|) + κ * r) =
        frobenius_composition.measure_of_event (fun p => (Δ : ℤ) ≤ |D p.1 - D p.2|) + κ := by field_simp
    linarith
  have hm0 : 0 ≤ ∑ j ∈ Finset.range r, 1 / (r : ℝ) * q j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (zero_character_bounded_denominator j)
  have := monotone_on_unit_interval hm0 h_sieve_weight h_kappa_ge_one
  linarith

section scale_params
variable {Ω₁ Ω₂ α β : Type}

theorem measure_monotone_event {Ω' : Type} (ν : finitely_supported_weighted_measure Ω') (hw : ∀ ω, 0 ≤ ν.w ω) {E F : Ω' → Prop}
    (h : ∀ ω ∈ ν.supp, E ω → F ω) : ν.measure_of_event E ≤ ν.measure_of_event F := by
  unfold finitely_supported_weighted_measure.measure_of_event
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => hw ω
  intro ω hω
  simp only [Finset.mem_filter] at hω ⊢
  exact ⟨hω.1, h ω hω.1 hω.2⟩

theorem measure_subadditive {Ω' : Type} (ν : finitely_supported_weighted_measure Ω') (hw : ∀ ω, 0 ≤ ν.w ω) {E F G : Ω' → Prop}
    (h : ∀ ω ∈ ν.supp, G ω → E ω ∨ F ω) : ν.measure_of_event G ≤ ν.measure_of_event E + ν.measure_of_event F := by
  unfold finitely_supported_weighted_measure.measure_of_event
  calc ∑ ω ∈ ν.supp.filter G, ν.w ω ≤ ∑ ω ∈ ν.supp.filter E ∪ ν.supp.filter F, ν.w ω := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => hw ω
        intro ω hω
        simp only [Finset.mem_filter, Finset.mem_union] at hω ⊢
        rcases h ω hω.1 hω.2 with h' | h'
        · exact Or.inl ⟨hω.1, h'⟩
        · exact Or.inr ⟨hω.1, h'⟩
    _ ≤ _ := by
        rw [← Finset.sum_union_inter]
        linarith [Finset.sum_nonneg fun ω (_ : ω ∈ ν.supp.filter E ∩ ν.supp.filter F) => hw ω]

theorem sqrt_bound_quadratic {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : entropy_like_function (t ^ 2) ≤ 3 * t := by
  rcases eq_or_lt_of_le h0 with rfl | ht
  · simp [entropy_like_function]
  have hl : 1 - t⁻¹ ≤ Real.log t := Real.one_sub_inv_le_log_of_pos ht
  have linear_le_tower : Real.log (t ^ 2) = 2 * Real.log t := by rw [Real.log_pow]; norm_num
  have : t ^ 2 * (1 - t⁻¹) ≤ t ^ 2 * Real.log t := mul_le_mul_of_nonneg_left hl (by positivity)
  have e : t ^ 2 * (1 - t⁻¹) = t ^ 2 - t := by field_simp
  simp only [entropy_like_function, linear_le_tower]
  nlinarith

theorem measure_tail_bound_by_label (μ : finitely_supported_weighted_measure Ω₁) (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) (Z : Ω₁ → ℤ) (lam : Ω₁ → α)
    (h_norm_inequality : ∀ l, 2 * μ.measure_of_event (fun ω => lam ω = l ∧ 0 < Z ω) ≤ μ.measure_of_event fun ω => lam ω = l) (ρ : ℝ) (hρ : 0 < ρ) :
    μ.measure_of_event (fun ω => ρ < (Z ω : ℝ)) ≤ 2 * μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ρ < (Z ω : ℝ)) lam := by
  refine measure_B_le_twice_conditional_entropy μ hμ _ lam fun l => le_trans ?_ (h_norm_inequality l)
  have := measure_monotone_event μ hμ.1 (E := fun ω => ρ < (Z ω : ℝ) ∧ lam ω = l) (F := fun ω => lam ω = l ∧ 0 < Z ω)
    (fun ω _ h => ⟨h.2, by have : (0 : ℝ) < Z ω := hρ.trans h.1; exact_mod_cast this⟩)
  linarith

theorem loc_scale (ε θ : ℝ) (hε : 0 < ε) (epsilon_minus_one_mem : ε ≤ 1) (hθ : 0 < θ) (h_theta_bound_2 : θ ≤ 1 / 2) :
    ∃ κ₁ : ℝ, 0 < κ₁ ∧ κ₁ ≤ 1 ∧
    ∀ {Ω₁ Ω₂ α β γ : Type} (μ₁ : finitely_supported_weighted_measure Ω₁) (μ₂ : finitely_supported_weighted_measure Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β)
      (W : Ω₁ × Ω₂ → γ), sumset_balance_condition ε μ₁ μ₂ X lam Y mu W → ∀ r : ℕ, 1 ≤ r → θ < tail_measure_sum μ₁ μ₂ X Y (r - 1 : ℕ) →
      κ₁ ≤ ((μ₁.finset_prod_x μ₂).indicator_embed W).measure_of_event (fun p => (⌈κ₁ * r⌉₊ : ℤ) ≤ |Y p.1.2 - Y p.2.2|) := by
  set t := ε * θ / 24 with ht
  have height_of_finite_family_nonneg : 0 < t := by positivity
  have height_eq_one_when_in_ring : t ≤ 1 := by rw [ht]; nlinarith
  refine ⟨t ^ 2 / 2, by positivity, by nlinarith, ?_⟩
  intro Ω₁ Ω₂ α β γ μ₁ μ₂ X lam Y mu W H r hr h_theta_eq
  obtain ⟨h₁, h₂, hm₁, hm₂, hW, hn₁, hn₂⟩ := H
  set ν := μ₁.finset_prod_x μ₂ with h_nu_def
  have hν : ν.is_probability_measure_entropy_mutual_information_fundamentals := by
    refine ⟨fun ω => mul_nonneg (h₁.1 _) (h₂.1 _), ?_⟩
    show ∑ ω ∈ μ₁.supp ×ˢ μ₂.supp, μ₁.w ω.1 * μ₂.w ω.2 = 1
    rw [Finset.sum_product, ← Finset.sum_mul_sum, h₁.2, h₂.2, one_mul]
  set c := ε * θ / 8 with h_c_def
  have h_kappa_ge_one : 2 * (t ^ 2 / 2) ≤ 1 := by nlinarith
  have h_card_bound_14 : entropy_like_function (2 * (t ^ 2 / 2)) ≤ c := by
    rw [show 2 * (t ^ 2 / 2) = t ^ 2 by ring]
    have := sqrt_bound_quadratic height_of_finite_family_nonneg.le height_eq_one_when_in_ring
    rw [h_c_def]; rw [ht] at this; linarith
  have h_r_le_r_prime : ((r - 1 : ℕ) : ℝ) = r - 1 := by rw [Nat.cast_sub hr]; simp
  have hsupp : ∀ p ∈ (ν.indicator_embed W).supp, X p.1.1 + Y p.1.2 = X p.2.1 + Y p.2.2 := by
    intro p hp
    simp only [finitely_supported_weighted_measure.indicator_embed, Finset.mem_filter, Finset.mem_product] at hp
    have := hW p.1 hp.1.1 p.2 hp.1.2 hp.2
    simp only [Prod.mk.injEq] at this
    exact this.2.2
  have h_aeval_eq_submodule := measure_nonneg_on_pair ν hν W
  have h_card_eq_min : μ₁.measure_of_event (fun ω => ((r - 1 : ℕ) : ℝ) < |(X ω : ℝ)|) ≤
      μ₁.measure_of_event (fun ω => (r : ℝ) - 1 / 2 < ((1 * X ω : ℤ) : ℝ)) +
        μ₁.measure_of_event (fun ω => (r : ℝ) - 1 / 2 < ((-1 * X ω : ℤ) : ℝ)) := by
    refine measure_subadditive μ₁ h₁.1 fun ω _ h => ?_
    rw [h_r_le_r_prime] at h
    have hr' : (r : ℤ) - 1 < |X ω| := by exact_mod_cast h
    push_cast
    rcases le_or_gt 0 (X ω) with hx | hx
    · left; rw [abs_of_nonneg hx] at hr'; have : (r : ℝ) ≤ X ω := by exact_mod_cast (by omega : (r : ℤ) ≤ X ω)
      linarith
    · right; rw [abs_of_neg hx] at hr'; have : (r : ℝ) ≤ -X ω := by exact_mod_cast (by omega : (r : ℤ) ≤ -X ω)
      linarith
  have h_norm_sq_bound_3 : μ₂.measure_of_event (fun ω => ((r - 1 : ℕ) : ℝ) < |(Y ω : ℝ)|) ≤
      μ₂.measure_of_event (fun ω => (r : ℝ) - 1 / 2 < ((1 * Y ω : ℤ) : ℝ)) +
        μ₂.measure_of_event (fun ω => (r : ℝ) - 1 / 2 < ((-1 * Y ω : ℤ) : ℝ)) := by
    refine measure_subadditive μ₂ h₂.1 fun ω _ h => ?_
    rw [h_r_le_r_prime] at h
    have hr' : (r : ℤ) - 1 < |Y ω| := by exact_mod_cast h
    push_cast
    rcases le_or_gt 0 (Y ω) with hx | hx
    · left; rw [abs_of_nonneg hx] at hr'; have : (r : ℝ) ≤ Y ω := by exact_mod_cast (by omega : (r : ℤ) ≤ Y ω)
      linarith
    · right; rw [abs_of_neg hx] at hr'; have : (r : ℝ) ≤ -Y ω := by exact_mod_cast (by omega : (r : ℤ) ≤ -Y ω)
      linarith
  have side : ∀ {Ω' δ : Type} (μ : finitely_supported_weighted_measure Ω') (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) (Z : Ω' → ℤ) (cl : Ω' → δ) (D : Ω₁ × Ω₂ → ℤ),
      (∀ l, 2 * μ.measure_of_event (fun ω => cl ω = l ∧ 0 < Z ω) ≤ μ.measure_of_event fun ω => cl ω = l) →
      (∀ ρ : ℝ, 0 < ρ → μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ρ < (Z ω : ℝ)) cl = 0 ∨
        ε * μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ρ < (Z ω : ℝ)) cl < ν.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ρ < (D ω : ℝ)) W) →
      θ / 4 < μ.measure_of_event (fun ω => (r : ℝ) - 1 / 2 < (Z ω : ℝ)) →
      t ^ 2 / 2 ≤ (ν.indicator_embed W).measure_of_event (fun p => (⌈t ^ 2 / 2 * r⌉₊ : ℤ) ≤ |D p.1 - D p.2|) := by
    intro Ω' δ μ hμ Z cl D h_norm_inequality hnc h_det_norm_lower_bound
    refine measure_concentration_bound_measure_concentration_and_tail_bounds ν hν W D r hr (t ^ 2 / 2) c (by positivity) h_kappa_ge_one h_card_bound_14 fun j hj => ?_
    have hρ : (0 : ℝ) < j + 1 / 2 := by positivity
    have iterated_ratio_eq_g : (j : ℝ) + 1 / 2 ≤ r - 1 / 2 := by
      have : (j : ℝ) + 1 ≤ r := by exact_mod_cast hj
      linarith
    have hP := measure_tail_bound_by_label μ hμ Z cl h_norm_inequality _ hρ
    have hmono := measure_monotone_event μ hμ.1 (E := fun ω => (r : ℝ) - 1 / 2 < (Z ω : ℝ))
      (F := fun ω => (j : ℝ) + 1 / 2 < (Z ω : ℝ)) (fun ω _ h => lt_of_le_of_lt iterated_ratio_eq_g h)
    have hH : θ / 8 < μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => (j : ℝ) + 1 / 2 < (Z ω : ℝ)) cl := by linarith
    rcases hnc _ hρ with h0 | hlt
    · linarith
    · have : c < ε * μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => (j : ℝ) + 1 / 2 < (Z ω : ℝ)) cl := by
        rw [h_c_def]; nlinarith
      linarith
  have h_forall_d : ∀ (D : Ω₁ × Ω₂ → ℤ),
      (∀ p ∈ (ν.indicator_embed W).supp, |D p.1 - D p.2| = |Y p.1.2 - Y p.2.2|) →
      t ^ 2 / 2 ≤ (ν.indicator_embed W).measure_of_event (fun p => (⌈t ^ 2 / 2 * r⌉₊ : ℤ) ≤ |D p.1 - D p.2|) →
      t ^ 2 / 2 ≤ (ν.indicator_embed W).measure_of_event (fun p => (⌈t ^ 2 / 2 * r⌉₊ : ℤ) ≤ |Y p.1.2 - Y p.2.2|) := by
    intro D hD h
    exact h.trans (measure_monotone_event _ h_aeval_eq_submodule fun p hp hle => (hD p hp) ▸ hle)
  have h_sign_condition : ∀ s : ℤ, s = 1 ∨ s = -1 → ∀ p ∈ (ν.indicator_embed W).supp,
      |s * X p.1.1 - s * X p.2.1| = |Y p.1.2 - Y p.2.2| := by
    intro s hs p hp
    have := hsupp p hp
    rw [← mul_sub, abs_mul, show X p.1.1 - X p.2.1 = Y p.2.2 - Y p.1.2 by linarith, abs_sub_comm]
    rcases hs with rfl | rfl <;> simp
  have supp_indicator_embed : ∀ s : ℤ, s = 1 ∨ s = -1 → ∀ p ∈ (ν.indicator_embed W).supp,
      |s * Y p.1.2 - s * Y p.2.2| = |Y p.1.2 - Y p.2.2| := by
    intro s hs p _
    rw [← mul_sub, abs_mul]
    rcases hs with rfl | rfl <;> simp
  have h_quotient_lam_unit : ∀ s : ℤ, s = 1 ∨ s = -1 →
      ∀ l, 2 * μ₁.measure_of_event (fun ω => lam ω = l ∧ 0 < s * X ω) ≤ μ₁.measure_of_event fun ω => lam ω = l :=
    fun s hs l => hm₁ l s hs
  have h_unit_constraint : ∀ s : ℤ, s = 1 ∨ s = -1 →
      ∀ l, 2 * μ₂.measure_of_event (fun ω => mu ω = l ∧ 0 < s * Y ω) ≤ μ₂.measure_of_event fun ω => mu ω = l :=
    fun s hs l => hm₂ l s hs
  have h_house_bound : θ / 4 < μ₁.measure_of_event (fun ω => (r : ℝ) - 1 / 2 < ((1 * X ω : ℤ) : ℝ)) ∨
      θ / 4 < μ₁.measure_of_event (fun ω => (r : ℝ) - 1 / 2 < ((-1 * X ω : ℤ) : ℝ)) ∨
      θ / 4 < μ₂.measure_of_event (fun ω => (r : ℝ) - 1 / 2 < ((1 * Y ω : ℤ) : ℝ)) ∨
      θ / 4 < μ₂.measure_of_event (fun ω => (r : ℝ) - 1 / 2 < ((-1 * Y ω : ℤ) : ℝ)) := by
    unfold tail_measure_sum at h_theta_eq
    by_contra hno
    push Not at hno
    linarith [hno.1, hno.2.1, hno.2.2.1, hno.2.2.2]
  rcases h_house_bound with h | h | h | h
  · exact h_forall_d (fun ω => 1 * X ω.1) (h_sign_condition 1 (Or.inl rfl))
      (side μ₁ h₁ (fun ω => 1 * X ω) lam (fun ω => 1 * X ω.1) (h_quotient_lam_unit 1 (Or.inl rfl))
        (fun ρ hρ => hn₁ 1 ρ (Or.inl rfl) hρ) h)
  · exact h_forall_d (fun ω => -1 * X ω.1) (h_sign_condition (-1) (Or.inr rfl))
      (side μ₁ h₁ (fun ω => -1 * X ω) lam (fun ω => -1 * X ω.1) (h_quotient_lam_unit (-1) (Or.inr rfl))
        (fun ρ hρ => hn₁ (-1) ρ (Or.inr rfl) hρ) h)
  · exact h_forall_d (fun ω => 1 * Y ω.2) (supp_indicator_embed 1 (Or.inl rfl))
      (side μ₂ h₂ (fun ω => 1 * Y ω) mu (fun ω => 1 * Y ω.2) (h_unit_constraint 1 (Or.inl rfl))
        (fun ρ hρ => hn₂ 1 ρ (Or.inl rfl) hρ) h)
  · exact h_forall_d (fun ω => -1 * Y ω.2) (supp_indicator_embed (-1) (Or.inr rfl))
      (side μ₂ h₂ (fun ω => -1 * Y ω) mu (fun ω => -1 * Y ω.2) (h_unit_constraint (-1) (Or.inr rfl))
        (fun ρ hρ => hn₂ (-1) ρ (Or.inr rfl) hρ) h)

end scale_params

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.measure_concentration_and_tail_bounds
