module
public import Proofs.derivation_height_basis

@[expose] public section

noncomputable section
namespace bounded_height_framework.valuation_transcendence_main.derivation_height_bounds_2.slack_variable_bounds

variable {W : Type} [Fintype W] (wt : W → ℝ)

theorem bounded_element_bound {M : Type} [Fintype M] (X : M → ℝ) {E lo : ℝ} (hlo : 0 ≤ lo) (hX : ∑ i, X i ≤ E)
    (hX' : ∀ i, -lo ≤ X i) (i : M) : X i ≤ E + Fintype.card M * lo := by
  have h := Finset.single_le_sum (f := fun l => X l + lo) (fun l _ => by linarith [hX' l]) (Finset.mem_univ i)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  linarith

theorem weighted_sum_min_max_bound {M : Type} [Fintype M] (hwt : ∀ w, 0 ≤ wt w) (lF h_lin_indep_5 : M → W → ℝ) {E lo : ℝ} (hlo : 0 ≤ lo)
    (hF : ∑ i, ∑ w, wt w * lF i w ≤ E) (hB : ∑ i, ∑ w, wt w * h_lin_indep_5 i w ≤ E)
    (exists_orthogonal_nilpotent_element : ∀ i, -lo ≤ ∑ w, wt w * min (lF i w) (h_lin_indep_5 i w)) (i : M) :
    ∑ w, wt w * lF i w ≤ E + Fintype.card M * lo ∧
      ∑ w, wt w * max (lF i w) (h_lin_indep_5 i w) ≤ 2 * E + (2 * Fintype.card M + 1) * lo := by
  have hF' : ∀ i, -lo ≤ ∑ w, wt w * lF i w := fun i => (exists_orthogonal_nilpotent_element i).trans
    (Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (hwt w))
  have hB' : ∀ i, -lo ≤ ∑ w, wt w * h_lin_indep_5 i w := fun i => (exists_orthogonal_nilpotent_element i).trans
    (Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (min_le_right _ _) (hwt w))
  have h1 := bounded_element_bound (fun i => ∑ w, wt w * lF i w) hlo hF hF' i
  have h2 := bounded_element_bound (fun i => ∑ w, wt w * h_lin_indep_5 i w) hlo hB hB' i
  refine ⟨h1, ?_⟩
  have hmax : ∑ w, wt w * max (lF i w) (h_lin_indep_5 i w) =
      ∑ w, wt w * lF i w + ∑ w, wt w * h_lin_indep_5 i w - ∑ w, wt w * min (lF i w) (h_lin_indep_5 i w) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    have := min_add_max (lF i w) (h_lin_indep_5 i w)
    linear_combination (wt w) * this
  rw [hmax]
  linarith [exists_orthogonal_nilpotent_element i]

theorem linear_combination_bound_slack_variable_bounds {A : Type} [Fintype A] (r ℓ : W → ℝ) (lam : A → W → ℝ)
    (e : A → ℝ) (m η ρ U V : ℝ) (hr : ∑ w, wt w * r w = ρ) (hρ : 0 ≤ ρ) (hm : 1 ≤ m) (hη : 0 ≤ η)
    (he : ∀ b, 0 ≤ e b ∧ e b ≤ 2 ^ Fintype.card A * m) (hU : 0 ≤ U) (is_homogeneous_2 : ∀ b, ∑ w, wt w * lam b w ≤ U)
    (hℓ : ∑ w, wt w * ℓ w ≤ V) :
    (∑ w, wt w * (r w + ∑ b, e b * lam b w + η * m * ℓ w)) / m ≤
      ρ + Fintype.card A * 2 ^ Fintype.card A * U + η * V := by
  have hsum : ∑ w, wt w * (r w + ∑ b, e b * lam b w + η * m * ℓ w) =
      ρ + ∑ b, e b * ∑ w, wt w * lam b w + η * m * ∑ w, wt w * ℓ w := by
    simp only [mul_add, Finset.sum_add_distrib, hr, Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun w _ => by ring
    · exact Finset.sum_congr rfl fun w _ => by ring
  have hb : ∑ b, e b * ∑ w, wt w * lam b w ≤ Fintype.card A * (2 ^ Fintype.card A * m * U) := by
    calc ∑ b, e b * ∑ w, wt w * lam b w ≤ ∑ _b : A, 2 ^ Fintype.card A * m * U :=
          Finset.sum_le_sum fun b _ => (mul_le_mul_of_nonneg_left (is_homogeneous_2 b) (he b).1).trans
            (mul_le_mul_of_nonneg_right (he b).2 hU)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hm0 : 0 < m := zero_lt_one.trans_le hm
  rw [hsum, div_le_iff₀ hm0]
  have h3 : η * m * ∑ w, wt w * ℓ w ≤ η * m * V := mul_le_mul_of_nonneg_left hℓ (by positivity)
  nlinarith

theorem ratio_bounded_by_two (h_ratio_in_oval : normalized_surplus_bounds) (hwt : ∀ w, 0 ≤ wt w) {A I : Type} [Fintype A] [Fintype I]
    (L : A → I → W → ℝ) (lam : I → W → ℝ) (c R : A → W → ℝ) (m : A → ℝ) (Q U : ℝ) (hm : ∀ a, 0 < m a)
    (hc : ∀ a, ∑ w, wt w * c a w = 0) (hL : ∀ a i, ∑ w, wt w * L a i w = 0)
    (hloc : ∀ a i w, c a w + m a * (L a i w - lam i w) ≤ R a w) (hQ : ∀ a, (∑ w, wt w * R a w) / m a ≤ Q)
    (hU : ∀ i, ∑ w, wt w * lam i w ≤ U) (a a₀ : A) (i o : I) :
    ∑ w, wt w * max 0 (L a i w - L a o w - L a₀ i w + L a₀ o w) ≤ 2 * Q + 2 * U := by
  have := h_ratio_in_oval W A I wt L lam c R m hwt hm hc hL hloc a a₀ i o
  linarith [hQ a, hQ a₀, hU i, hU o]

omit [Fintype W] in
def slack_variable {A I : Type} (L : A → I → W → ℝ) (lam : I → W → ℝ) (c R : A → W → ℝ) (m : A → ℝ) (a : A) (i : I)
    (w : W) : ℝ :=
  (R a w - c a w) / m a - (L a i w - lam i w)

omit [Fintype W] in
theorem slack_nonneg {A I : Type} {L : A → I → W → ℝ} {lam : I → W → ℝ} {c R : A → W → ℝ} {m : A → ℝ} {a : A}
    {i : I} {w : W} (hm : 0 < m a) (h : c a w + m a * (L a i w - lam i w) ≤ R a w) : 0 ≤ slack_variable L lam c R m a i w := by
  unfold slack_variable
  rw [sub_nonneg, le_div_iff₀ hm]
  linarith

theorem slack_weighted_sum_identity {A I : Type} (L : A → I → W → ℝ) (lam : I → W → ℝ) (c R : A → W → ℝ)
    (m : A → ℝ) (a : A) (i : I) (hc : ∑ w, wt w * c a w = 0) (hL : ∑ w, wt w * L a i w = 0) :
    ∑ w, wt w * slack_variable L lam c R m a i w = (∑ w, wt w * R a w) / m a + ∑ w, wt w * lam i w := by
  have h : ∀ w, wt w * slack_variable L lam c R m a i w =
      (wt w * R a w) / m a - (wt w * c a w) / m a - wt w * L a i w + wt w * lam i w := fun w => by
    unfold slack_variable; ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, hL, hc]
  ring

omit [Fintype W] in
theorem pointwise_slack_bound {A I : Type} {L : A → I → W → ℝ} {lam : I → W → ℝ} {c R : A → W → ℝ} {m : A → ℝ}
    {a₀ a₁ : A} {o i : I} {w : W} {Ω : ℝ} (hm : ∀ a, 0 < m a)
    (hloc : ∀ a i, c a w + m a * (L a i w - lam i w) ≤ R a w)
    (h : Ω ≤ lam i w + L a₁ i w - L a₁ o w - 2 * L a₀ i w + L a₀ o w ∨
      Ω ≤ L a₀ o w - L a₁ o w + (R a₀ w - c a₀ w) / m a₀ + (R a₁ w - c a₁ w) / m a₁ + 3 * lam i w -
        3 * L a₀ i w) :
    Ω + (R a₀ w - c a₀ w) / m a₀ ≤ 3 * slack_variable L lam c R m a₀ i w + slack_variable L lam c R m a₁ o w := by
  have g1 := slack_nonneg (hm a₁) (hloc a₁ i)
  have g2 := slack_nonneg (hm a₀) (hloc a₀ o)
  have eta2_over_eta3_cubed := slack_nonneg (hm a₀) (hloc a₀ i)
  unfold slack_variable at g1 g2 eta2_over_eta3_cubed ⊢
  rcases h with h | h <;> linarith

theorem max_difference_of_two_omegas_bound (eventually_near_zero_2 : max_zero_difference_bound) (hwt : ∀ w, 0 ≤ wt w) {A I : Type} (L : A → I → W → ℝ) (lam : I → W → ℝ)
    (c R : A → W → ℝ) (m : A → ℝ) (Q U : ℝ) (a₀ a₁ : A) (o i i' : I) (Ω Ω' : W → ℝ) (hm : ∀ a, 0 < m a)
    (hc : ∀ a, ∑ w, wt w * c a w = 0) (hL : ∀ a i, ∑ w, wt w * L a i w = 0)
    (hloc : ∀ a i w, c a w + m a * (L a i w - lam i w) ≤ R a w) (hQ : ∀ a, (∑ w, wt w * R a w) / m a ≤ Q)
    (hU : ∀ i, ∑ w, wt w * lam i w ≤ U) (sym_implies : ∑ w, wt w * Ω w = 0) (h_is_symm : ∑ w, wt w * Ω' w = 0)
    (group_action_jet_smoothness : ∀ w, Ω w ≤ lam i w + L a₁ i w - L a₁ o w - 2 * L a₀ i w + L a₀ o w ∨
      Ω w ≤ L a₀ o w - L a₁ o w + (R a₀ w - c a₀ w) / m a₀ + (R a₁ w - c a₁ w) / m a₁ + 3 * lam i w -
        3 * L a₀ i w)
    (hsl' : ∀ w, Ω' w ≤ lam i' w + L a₁ i' w - L a₁ o w - 2 * L a₀ i' w + L a₀ o w ∨
      Ω' w ≤ L a₀ o w - L a₁ o w + (R a₀ w - c a₀ w) / m a₀ + (R a₁ w - c a₁ w) / m a₁ + 3 * lam i' w -
        3 * L a₀ i' w) :
    ∑ w, wt w * max 0 (Ω w - Ω' w) ≤ 8 * (Q + U) + U := by
  set g := slack_variable L lam c R m
  have hg : ∀ a i w, 0 ≤ g a i w := fun a i w => slack_nonneg (hm a) (hloc a i w)
  have hsg : ∀ a i, ∑ w, wt w * g a i w ≤ Q + U := fun a i => by
    rw [slack_weighted_sum_identity wt L lam c R m a i (hc a) (hL a i)]
    linarith [hQ a, hU i]
  have hε : -U ≤ ∑ w, wt w * ((R a₀ w - c a₀ w) / m a₀) := by
    have heq : ∀ w, (R a₀ w - c a₀ w) / m a₀ = g a₀ o w + (L a₀ o w - lam o w) := fun w => by
      simp only [g, slack_variable]; ring
    simp only [heq, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, hL]
    have h0 : 0 ≤ ∑ w, wt w * g a₀ o w := Finset.sum_nonneg fun w _ => mul_nonneg (hwt w) (hg a₀ o w)
    linarith [hU o]
  have log_bound := eventually_near_zero_2 W wt Ω Ω' (fun w => (R a₀ w - c a₀ w) / m a₀)
    (fun w => 3 * g a₀ i w + g a₁ o w) (fun w => 3 * g a₀ i' w + g a₁ o w) U hwt sym_implies h_is_symm
    (fun w => pointwise_slack_bound hm (fun a i => hloc a i w) (group_action_jet_smoothness w))
    (fun w => pointwise_slack_bound hm (fun a i => hloc a i w) (hsl' w))
    (fun w => by linarith [hg a₀ i w, hg a₁ o w]) (fun w => by linarith [hg a₀ i' w, hg a₁ o w]) hε
  have hs : ∀ i, ∑ w, wt w * (3 * g a₀ i w + g a₁ o w) ≤ 4 * (Q + U) := fun i => by
    simp only [mul_add, Finset.sum_add_distrib]
    have : ∑ w, wt w * (3 * g a₀ i w) = 3 * ∑ w, wt w * g a₀ i w := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ => by ring
    rw [this]
    linarith [hsg a₀ i, hsg a₁ o]
  linarith [hs i, hs i']

theorem final_cost_bound {height_bound_exponent_core_height_inequality g₂ G E η H ρ n V U Q : ℝ} (combined_geometry_hyp : 0 ≤ height_bound_exponent_core_height_inequality) (hg : 0 ≤ g₂) (hG : 0 ≤ G) (hE : 0 ≤ E)
    (hη : 0 ≤ η) (hH : 0 ≤ H) (hρ : 0 ≤ ρ) (hn : 0 < n) (hV : V ≤ G * H) (hV0 : 0 ≤ V)
    (hU : U = 2 * E + (2 * height_bound_exponent_core_height_inequality + 1) * (η * V + ρ / n)) (hQ : Q = ρ + g₂ * U + η * V) :
    8 * (Q + U) + U ≤ (16 + (8 * g₂ + 9) * (2 * height_bound_exponent_core_height_inequality + 2)) * (1 + G) * (E + η * H) +
      (16 + (8 * g₂ + 9) * (2 * height_bound_exponent_core_height_inequality + 2)) * (ρ + ρ / n) := by
  set Y := E + η * (G * H) + ρ + ρ / n with hY
  have rho_pow_pos : 0 ≤ ρ / n := div_nonneg hρ hn.le
  have h_eta_in_v : η * V ≤ η * (G * H) := mul_le_mul_of_nonneg_left hV hη
  have eta_v_nonneg : 0 ≤ η * V := mul_nonneg hη hV0
  have hlo : η * V + ρ / n ≤ Y - E := by rw [hY]; linarith
  have h_lo_nonneg_2 : 0 ≤ η * V + ρ / n := by positivity
  have hUle : U ≤ (2 * height_bound_exponent_core_height_inequality + 2) * Y := by
    rw [hU]
    have h1 : (2 * height_bound_exponent_core_height_inequality + 1) * (η * V + ρ / n) ≤ (2 * height_bound_exponent_core_height_inequality + 1) * (Y - E) :=
      mul_le_mul_of_nonneg_left hlo (by positivity)
    nlinarith [mul_nonneg combined_geometry_hyp hE]
  have h_bound_31 : 0 ≤ U := by rw [hU]; positivity
  have log_height_nonneg_2 : E ≤ Y := by rw [hY]; nlinarith [mul_nonneg hη (mul_nonneg hG hH)]
  have prime_le_pb : Q ≤ (2 + g₂ * (2 * height_bound_exponent_core_height_inequality + 2)) * Y := by
    rw [hQ]
    have h1 : g₂ * U ≤ g₂ * ((2 * height_bound_exponent_core_height_inequality + 2) * Y) := mul_le_mul_of_nonneg_left hUle hg
    have h2 : ρ ≤ Y := by rw [hY]; nlinarith [mul_nonneg hη (mul_nonneg hG hH)]
    have h3 : η * V ≤ Y := by rw [hY]; linarith
    nlinarith
  have log_bound : 8 * (Q + U) + U ≤ (16 + (8 * g₂ + 9) * (2 * height_bound_exponent_core_height_inequality + 2)) * Y := by nlinarith
  have h_card_sum_bound : Y ≤ (1 + G) * (E + η * H) + (ρ + ρ / n) := by
    rw [hY]; nlinarith [mul_nonneg hG hE, mul_nonneg hη (mul_nonneg hG hH)]
  have hκ : 0 ≤ 16 + (8 * g₂ + 9) * (2 * height_bound_exponent_core_height_inequality + 2) := by positivity
  calc 8 * (Q + U) + U ≤ (16 + (8 * g₂ + 9) * (2 * height_bound_exponent_core_height_inequality + 2)) * Y := log_bound
    _ ≤ (16 + (8 * g₂ + 9) * (2 * height_bound_exponent_core_height_inequality + 2)) * ((1 + G) * (E + η * H) + (ρ + ρ / n)) :=
      mul_le_mul_of_nonneg_left h_card_sum_bound hκ
    _ = _ := by ring

end bounded_height_framework.valuation_transcendence_main.derivation_height_bounds_2.slack_variable_bounds
