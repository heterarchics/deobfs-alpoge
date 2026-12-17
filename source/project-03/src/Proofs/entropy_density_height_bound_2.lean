module
public import Proofs.uniform_approximation_chain
public import Proofs.entropy_density_shifted_bounds_2
public import Proofs.entropy_complexity_measure
public import Proofs.measure_concentration_bounds
public import Proofs.entropy_mutual_information_2

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.growth_bound_monotonicity
open Finset Real entropy_sumset_definitions conditional_entropy_decomposition pushforward_disagreement measure_concentration_and_tail_bounds
open scoped Classical

theorem product_measure_separation_bound (ε θ : ℝ) (hε : 0 < ε) (epsilon_minus_one_mem : ε ≤ 1) (hθ : 0 < θ) (h_theta_bound_2 : θ ≤ 1 / 2) :
    0 < (ε * θ / 24) ^ 2 / 2 ∧ (ε * θ / 24) ^ 2 / 2 ≤ 1 ∧
    ∀ {Ω₁ Ω₂ α β γ : Type} (μ₁ : finitely_supported_weighted_measure Ω₁) (μ₂ : finitely_supported_weighted_measure Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β)
      (W : Ω₁ × Ω₂ → γ), sumset_balance_condition ε μ₁ μ₂ X lam Y mu W → ∀ r : ℕ, 1 ≤ r → θ < tail_measure_sum μ₁ μ₂ X Y (r - 1 : ℕ) →
      (ε * θ / 24) ^ 2 / 2 ≤ ((μ₁.finset_prod_x μ₂).indicator_embed W).measure_of_event (fun p =>
          (⌈(ε * θ / 24) ^ 2 / 2 * r⌉₊ : ℤ) ≤ |Y p.1.2 - Y p.2.2|) := by
  set t := ε * θ / 24 with ht
  have height_of_finite_family_nonneg : 0 < t := by positivity
  have height_eq_one_when_in_ring : t ≤ 1 := by rw [ht]; nlinarith
  refine ⟨by positivity, by nlinarith, ?_⟩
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


theorem construction_entropy_density_shifted_bounds (f_is_additive : entropy_axioms) (ε : ℝ) (hε : 0 < ε) (epsilon_minus_one_mem : ε ≤ 1) (θ : ℝ) (hθ : 0 < θ)
    (h_log_bound : θ ≤ 1 / 4) (hW : log_integral_bound_property ε θ) :
    sumset_product_measure_condition ε ((ε * θ / 24) ^ 2 / 2) (52 / (θ * ((ε * θ / 24) ^ 2 / 2))) := by
  have decay := @main_combined_result_entropy_density_shifted_bounds f_is_additive ε hε θ hθ h_log_bound hW
  obtain ⟨hκ, h_kappa_ge_one, sc⟩ := product_measure_separation_bound ε θ hε epsilon_minus_one_mem hθ (by linarith)
  set κ₁ := (ε * θ / 24) ^ 2 / 2 with hκ₁
  intro Ω₁ Ω₂ α β γ μ₁ μ₂ X lam Y mu W h₁ h₂ hm₁ hm₂ hW hn₁ hn₂
  have H : sumset_balance_condition ε μ₁ μ₂ X lam Y mu W := ⟨h₁, h₂, hm₁, hm₂, hW, hn₁, hn₂⟩
  obtain ⟨d0, derivative_of_twist_at_zero⟩ := decay μ₁ μ₂ X lam Y mu W H
  have ex : ∃ r : ℕ, tail_measure_sum μ₁ μ₂ X Y r ≤ θ := by
    obtain ⟨T, hT⟩ := complexity_tail_measure.exists_zero_coupling_measure μ₁ μ₂ X Y
    exact ⟨T, hT ▸ hθ.le⟩
  by_cases hr : Nat.find ex = 0
  · left
    apply d0
    have := Nat.find_spec ex
    rwa [hr, Nat.cast_zero] at this
  · right
    set r := Nat.find ex with h_r_def
    have r1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr
    have hrR : (1 : ℝ) ≤ r := by exact_mod_cast r1
    have hlt : θ < tail_measure_sum μ₁ μ₂ X Y ((r - 1 : ℕ) : ℝ) :=
      lt_of_not_ge (Nat.find_min ex (by omega))
    have hs := sc μ₁ μ₂ X lam Y mu W H r r1 hlt
    set R₁ := ⌈(r : ℝ) / θ⌉₊ with hR₁
    have r_one_le : 1 ≤ R₁ := Nat.one_le_iff_ne_zero.mpr (by
      rw [hR₁]; exact (Nat.ceil_pos.mpr (by positivity)).ne')
    have hE := complexity_tail_measure.decay_implies_integral_bound μ₁ μ₂ X lam Y mu h₁ h₂ R₁ r_one_le (fun R hR => by
      apply derivative_of_twist_at_zero r R r1 (Nat.find_spec ex)
      have h1 : (r : ℝ) / θ ≤ R := (Nat.le_ceil _).trans (by exact_mod_cast hR)
      rw [div_le_iff₀ hθ] at h1
      linarith)
    refine ⟨⌈κ₁ * r⌉₊, Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne', hs, ?_⟩
    have hc1 : (R₁ : ℝ) ≤ r / θ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h_bound_111 : 1 ≤ (r : ℝ) / θ := by rw [le_div_iff₀ hθ]; linarith
    have hΔ : κ₁ * r ≤ (⌈κ₁ * r⌉₊ : ℝ) := Nat.le_ceil _
    have key : 26 * (R₁ : ℝ) ≤ 52 / (θ * κ₁) * ⌈κ₁ * r⌉₊ := by
      have : 52 / (θ * κ₁) * (κ₁ * r) = 52 * (r / θ) := by field_simp
      have h3 : 52 / (θ * κ₁) * (κ₁ * r) ≤ 52 / (θ * κ₁) * ⌈κ₁ * r⌉₊ :=
        mul_le_mul_of_nonneg_left hΔ (by positivity)
      linarith
    linarith


theorem sumset_product_measure_condition.mono {ε κ₁ K₁ h_key_2 K₁' : ℝ} (h : sumset_product_measure_condition ε κ₁ K₁) (hκ : h_key_2 ≤ κ₁) (hK : K₁ ≤ K₁') :
    sumset_product_measure_condition ε h_key_2 K₁' := by
  intro Ω₁ Ω₂ α β γ μ₁ μ₂ X lam Y mu W h₁ h₂ hm₁ hm₂ hW hn₁ hn₂
  rcases h μ₁ μ₂ X lam Y mu W h₁ h₂ hm₁ hm₂ hW hn₁ hn₂ with h0 | ⟨Δ, hΔ, hp, hE⟩
  · exact Or.inl h0
  · refine Or.inr ⟨Δ, hΔ, hκ.trans hp, hE.trans ?_⟩
    have : (0 : ℝ) ≤ Δ := Nat.cast_nonneg Δ
    nlinarith

theorem secondary_height_lower_bound_holds : ultraproduct_transfer_framework := by
  intro s ε epsilon_minus_one_mem w_nhds_subset
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hε0 : 0 < ε := by
    rcases lt_or_ge 0 ε with h | h
    · exact h
    · nlinarith
  have hs1 : (1 : ℝ) ≤ s := by nlinarith
  have h_one_le_s : 1 ≤ s := by exact_mod_cast hs1
  have hinv : 1 / (s : ℝ) ≤ ε := by rw [div_le_iff₀ (by linarith)]; linarith
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2 ^ (5000 * s ^ 2) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 2 ^ (1000 * s ^ 2) := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by rw [hM]; exact one_le_pow₀ (by norm_num)
  have h_sym : 2 ^ 16 * s ^ 2 ≤ 2 ^ (1000 * s ^ 2) := by
    have pfaffian_as_determinant_of_submatrix : 1 ≤ s ^ 2 := Nat.one_le_pow _ _ h_one_le_s
    calc 2 ^ 16 * s ^ 2 ≤ 2 ^ 16 * 2 ^ (s ^ 2) := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
      _ = 2 ^ (16 + s ^ 2) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (1000 * s ^ 2) := Nat.pow_le_pow_right (by norm_num) (by linarith)
  have h_pow_bound_10 : (2 : ℝ) ^ 16 * (s : ℝ) ^ 2 ≤ E := by rw [hE]; exact_mod_cast h_sym
  have h_det_norm_lower_bound : (2 : ℝ) ^ (16000 * s ^ 2) = M ^ 3 * E := by
    rw [hM, hE, ← pow_mul, ← pow_add]; congr 1; ring
  have h_log_bound : 1 / M ≤ 1 / 4 := by
    have h4 : (4 : ℝ) ≤ M := by
      rw [hM]
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (5000 * s ^ 2) := pow_le_pow_right₀ (by norm_num) (by nlinarith)
    exact one_div_le_one_div_of_le (by norm_num) h4
  have h_siegel_exists : 0 < 1 / M := by positivity
  have hW : log_integral_bound_property ε (1 / M) := by
    have h := (theta_choice_satisfies_bound ε hε0 epsilon_minus_one_mem).2.2
    refine h.mono ?_
    rw [hM]
    exact theta_choice_lower_bound s ε epsilon_minus_one_mem w_nhds_subset
  have hB : sumset_product_measure_condition ε ((ε * (1 / M) / 24) ^ 2 / 2) (52 / (1 / M * ((ε * (1 / M) / 24) ^ 2 / 2))) :=
    construction_entropy_density_shifted_bounds main_entropy_theorem ε hε0 epsilon_minus_one_mem (1 / M) h_siegel_exists h_log_bound hW
  have hκ : 1 / (1152 * (s : ℝ) ^ 2 * M ^ 2) ≤ (ε * (1 / M) / 24) ^ 2 / 2 := by
    have e1 : ε * (1 / M) / 24 = ε / (24 * M) := by field_simp
    have e2 : (1 : ℝ) / (1152 * (s : ℝ) ^ 2 * M ^ 2) = (1 / (s : ℝ) / (24 * M)) ^ 2 / 2 := by
      field_simp; ring
    rw [e1, e2]
    gcongr
  have h_one_le_max : 1152 * (s : ℝ) ^ 2 * M ^ 2 ≤ M ^ 3 * E := by
    have h1 : 1152 * (s : ℝ) ^ 2 ≤ M * E := by nlinarith
    calc 1152 * (s : ℝ) ^ 2 * M ^ 2 = (1152 * (s : ℝ) ^ 2) * M ^ 2 := by ring
      _ ≤ (M * E) * M ^ 2 := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = M ^ 3 * E := by ring
  have h1 : 1 / (2 : ℝ) ^ (16000 * s ^ 2) ≤ (ε * (1 / M) / 24) ^ 2 / 2 := by
    rw [h_det_norm_lower_bound]
    exact (one_div_le_one_div_of_le (by positivity) h_one_le_max).trans hκ
  have h2 : 52 / (1 / M * ((ε * (1 / M) / 24) ^ 2 / 2)) ≤ (2 : ℝ) ^ (16000 * s ^ 2) := by
    rw [h_det_norm_lower_bound]
    have hpos : 0 < 1 / M * (1 / (1152 * (s : ℝ) ^ 2 * M ^ 2)) := by positivity
    calc 52 / (1 / M * ((ε * (1 / M) / 24) ^ 2 / 2)) ≤ 52 / (1 / M * (1 / (1152 * (s : ℝ) ^ 2 * M ^ 2))) :=
          div_le_div_of_nonneg_left (by norm_num) hpos (mul_le_mul_of_nonneg_left hκ (by positivity))
      _ = 59904 * (s : ℝ) ^ 2 * M ^ 3 := by field_simp; ring
      _ ≤ M ^ 3 * E := by nlinarith [pow_pos (lt_of_lt_of_le one_pos hM1) 3]
  exact @sumset_product_measure_condition.mono ε _ _ _ _ hB h1 h2

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.growth_bound_monotonicity
