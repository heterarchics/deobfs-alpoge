module
public import Proofs.hasse_derivative_valuation

namespace bounded_height_framework.V.height_bound_roth_theorem

variable {Ω : Type} [Field Ω] {O : ValuationSubring Ω}

private theorem valuation_product_lt_one_height_bound_roth_theorem {y z : Ω} (hy : O.valuation y < 1) (hz : O.valuation z ≤ 1) :
    O.valuation (y * z) < 1 := by
  rw [map_mul]
  exact (mul_le_of_le_one_right' hz).trans_lt hy

private theorem valuation_difference_lt_one {y z : Ω} (hy : O.valuation y < 1) (hz : O.valuation z < 1) :
    O.valuation (y - z) < 1 := by
  rw [sub_eq_add_neg]
  exact O.valuation.map_add_lt hy (by rwa [Valuation.map_neg])

private theorem valuation_nonzero_on_units_height_bound_algebraic_independence_2 {y : Ω} (hy : y ≠ 0) : O.valuation y ≠ 0 :=
  fun h => hy ((Valuation.zero_iff _).1 h)

private theorem inverse_small_times_bounded_lt_one {t c : Ω} (ht : O.valuation t ≤ 1) (hc : 1 < O.valuation c) :
    O.valuation (c⁻¹ * t) < 1 := by
  have hc0 : O.valuation c ≠ 0 := ne_of_gt (zero_lt_one.trans hc)
  rw [map_mul, map_inv₀]
  by_contra h
  have h2 := mul_le_mul_right (not_lt.1 h) (O.valuation c)
  rw [mul_one, mul_inv_cancel_left₀ hc0] at h2
  exact absurd (h2.trans ht) (not_le.2 hc)

variable [CharZero Ω]

private theorem derivation_quotient_bounded {N : ℕ} {𝒲 : valuation_subring_structure O N} {D : Derivation ℚ Ω Ω} {y : Ω}
    (h : 𝒲.witt_congruence_pair D y) : O.valuation (D y / y) ≤ 1 := by
  rcases h with rfl | ⟨hy, hd⟩
  · simp
  · have hc : O.valuation (𝒲.ch y) ≤ 1 := (O.valuation_le_one_iff _).2 (𝒲.integral y hy)
    calc O.valuation (D y / y) = O.valuation ((D y / y - 𝒲.ch y) + 𝒲.ch y) := by
          rw [sub_add_cancel]
      _ ≤ max _ _ := O.valuation.map_add _ _
      _ ≤ 1 := max_le hd.le hc

private theorem derivation_property_at_one {N : ℕ} (𝒲 : valuation_subring_structure O N) (D : Derivation ℚ Ω Ω) : 𝒲.witt_congruence_pair D 1 := by
  have h := 𝒲.unit 1 (map_one _)
  refine Or.inr ⟨h.1, ?_⟩
  rw [Derivation.map_one_eq_zero, zero_div, zero_sub, Valuation.map_neg]
  exact h.2

private theorem derivation_product_membership {N : ℕ} {𝒲 : valuation_subring_structure O N} {D : Derivation ℚ Ω Ω} {ρ σ η : Ω}
    (hρ : ρ ≠ 0) (hσ : O.valuation σ = 1) (hη : O.valuation η < 1)
    (hq : 𝒲.witt_congruence_pair D (ρ * (σ + η))) : ρ ∈ 𝒲.H := by
  have hu : O.valuation (σ + η) = 1 := by
    rw [O.valuation.map_add_eq_of_lt_left (by rwa [hσ]), hσ]
  have hu0 : σ + η ≠ 0 := by
    intro h
    rw [h, map_zero] at hu
    exact zero_ne_one hu
  have huH := (𝒲.unit _ hu).1
  rcases hq with hq | ⟨h_remainder_bound, -⟩
  · exact absurd hq (mul_ne_zero hρ hu0)
  · have := (𝒲.mul _ h_remainder_bound _ (𝒲.inv _ huH)).1
    rwa [mul_inv_cancel_right₀ hu0] at this

private theorem derivation_sigma_valuation_bound (hL : derivation_closure_property_height_bound_roth_theorem) {N : ℕ} {𝒲 : valuation_subring_structure O N}
    {D : Derivation ℚ Ω Ω} {ρ σ η : Ω} (hρ : ρ ≠ 0) (rho_in_w : ρ ∈ 𝒲.H)
    (h_valuation_bound_6 : O.valuation (D ρ / ρ) ≤ 1) (hσ : O.valuation σ ≤ 1) (hη : O.valuation η < 1)
    (h_val_lt_one_7 : O.valuation (D η) < 1) (hq : 𝒲.witt_congruence_pair D (ρ * (σ + η))) :
    O.valuation (D σ + σ * (D ρ / ρ - 𝒲.ch ρ)) < 1 := by
  have hd : O.valuation (D ρ / ρ - 𝒲.ch ρ) ≤ 1 := by
    have hc : O.valuation (𝒲.ch ρ) ≤ 1 := (O.valuation_le_one_iff _).2 (𝒲.integral ρ rho_in_w)
    exact (O.valuation.map_sub _ _).trans (max_le h_valuation_bound_6 hc)
  have hu : O.valuation (σ + η) ≤ 1 := (O.valuation.map_add _ _).trans (max_le hσ hη.le)
  have key : D σ + σ * (D ρ / ρ - 𝒲.ch ρ) =
      (D (σ + η) + (σ + η) * (D ρ / ρ - 𝒲.ch ρ)) - D η - η * (D ρ / ρ - 𝒲.ch ρ) := by
    rw [map_add]
    ring
  rw [key]
  refine valuation_difference_lt_one (valuation_difference_lt_one ?_ h_val_lt_one_7) (valuation_product_lt_one_height_bound_roth_theorem hη hd)
  generalize σ + η = u at hu hq
  rcases hq with hq | ⟨h_remainder_bound, h_fourth_component_2⟩
  · have hu0 : u = 0 := (mul_eq_zero.1 hq).resolve_left hρ
    rw [hu0, map_zero, zero_mul, add_zero, map_zero]
    exact zero_lt_one
  · have hu0 : u ≠ 0 := right_ne_zero_of_mul fun h => 𝒲.ne_zero (h ▸ h_remainder_bound)
    have huH : u ∈ 𝒲.H := by
      have := (𝒲.mul _ h_remainder_bound _ (𝒲.inv _ rho_in_w)).1
      rwa [mul_comm ρ u, mul_inv_cancel_right₀ hρ] at this
    have hch := (𝒲.mul u huH ρ rho_in_w).2
    have h3 := (hL Ω O N 𝒲 D).2.2.1 u huH ((O.valuation_le_one_iff _).1 hu)
    have nonvanishing_log_representation : D (ρ * u) / (ρ * u) = D u / u + D ρ / ρ := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      field_simp
    have graded_eigenvector_fixed : D u + u * (D ρ / ρ - 𝒲.ch ρ) = (D u - u * (D u / u - 𝒲.ch u)) +
        u * ((D (ρ * u) / (ρ * u) - 𝒲.ch (ρ * u)) + (𝒲.ch (u * ρ) - 𝒲.ch u - 𝒲.ch ρ)) := by
      rw [nonvanishing_log_representation, mul_comm ρ u]
      field_simp
      ring
    rw [graded_eigenvector_fixed]
    refine O.valuation.map_add_lt h3 ?_
    rw [mul_comm]
    exact valuation_product_lt_one_height_bound_roth_theorem (O.valuation.map_add_lt h_fourth_component_2 hch) hu

private theorem derivation_sum_existence (hL : derivation_closure_property_height_bound_roth_theorem) (hE : derivation_valuation_ideal_2) {N n m : ℕ}
    (𝒲 : valuation_subring_structure O N) (D : Derivation ℚ Ω Ω) {a ρ : Ω} {x : Fin n → Ω} {U : Finset (Fin n)}
    {l : Fin n} (ha : a ≠ 0) (hρ : ρ ≠ 0) (hna : 𝒲.witt_congruence_pair D a) (hw : 𝒲.witt_congruence_pair D (hasse_derivative_evaluation a x m l))
    (hU : ∀ k, k ∈ U ↔ O.valuation (x l - x k) ≤ O.valuation ρ) (hcard : U.card = m + 1)
    (h_integrable_3 : ∀ k ∉ U, 𝒲.witt_congruence_pair D (x l - x k)) (h_valuation_bound_6 : D ρ / ρ ∈ O)
    (hD : ∀ k, D (x l - x k) / (x l - x k) ∈ O) :
    ∃ η, O.valuation η < 1 ∧ O.valuation (D η) < 1 ∧
      𝒲.witt_congruence_pair D (ρ * (∑ k ∈ U, (x l - x k) / ρ + η)) := by
  obtain ⟨h1, h2⟩ := hE Ω O n m a ρ x U l ha hρ hU hcard
  refine ⟨_, h1, h2 D h_valuation_bound_6 hD, ?_⟩
  have h_pow_nonneg_2 : ∀ k ∈ Uᶜ, x l - x k ≠ 0 := by
    intro k hk h
    have := (hU k).not.1 (Finset.mem_compl.1 hk)
    rw [h, map_zero] at this
    exact this zero_le
  have H_product_rule : ∏ k ∈ Uᶜ, (x l - x k) ≠ 0 := Finset.prod_ne_zero_iff.2 h_pow_nonneg_2
  have hmul : ∀ y y', 𝒲.witt_congruence_pair D y → 𝒲.witt_congruence_pair D y' → 𝒲.witt_congruence_pair D (y * y') :=
    fun y y' hy hy' => ((hL Ω O N 𝒲 D).1 y y' hy hy').1
  have hP : 𝒲.witt_congruence_pair D (a * ∏ k ∈ Uᶜ, (x l - x k)) :=
    hmul _ _ hna (Finset.prod_induction _ _ hmul (derivation_property_at_one 𝒲 D)
      fun k hk => h_integrable_3 k (Finset.mem_compl.1 hk))
  have hq : 𝒲.witt_congruence_pair D (hasse_derivative_evaluation a x m l * (a * ∏ k ∈ Uᶜ, (x l - x k))⁻¹) :=
    hmul _ _ hw ((hL Ω O N 𝒲 D).1 _ _ hP hP).2.1
  convert hq using 1
  rw [add_sub_cancel]
  field_simp

private theorem derivatives_of_differences_in_ideal (hL : derivation_closure_property_height_bound_roth_theorem) (hE : derivation_valuation_ideal_2) {N n : ℕ}
    (𝒲 : valuation_subring_structure O N) (D : Derivation ℚ Ω Ω) {a : Ω} {x : Fin n → Ω} (hn : n ≤ N) (ha : a ≠ 0)
    (hna : 𝒲.witt_congruence_pair D a) (hw : ∀ (m i : Fin n), 𝒲.witt_congruence_pair D (hasse_derivative_evaluation a x m i))
    (hD : ∀ i k, D (x i - x k) / (x i - x k) ∈ O) : ∀ i k, 𝒲.witt_congruence_pair D (x i - x k) := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨i₀, k₀, h₀⟩ := hcon
  let S := (Finset.univ : Finset (Fin n × Fin n)).filter fun p => ¬ 𝒲.witt_congruence_pair D (x p.1 - x p.2)
  have nonempty_set : S.Nonempty := ⟨(i₀, k₀), by simpa [S] using h₀⟩
  obtain ⟨⟨i, k⟩, hp, hmax⟩ := S.exists_max_image (fun p => O.valuation (x p.1 - x p.2)) nonempty_set
  have hnot : ¬ 𝒲.witt_congruence_pair D (x i - x k) := by simpa [S] using hp
  have h_det_norm_lower_bound : ∀ l k', O.valuation (x i - x k) < O.valuation (x l - x k') →
      𝒲.witt_congruence_pair D (x l - x k') := by
    intro l k' hlt
    by_contra h
    exact absurd (hmax (l, k') (by simpa [S] using h)) (not_le.2 hlt)
  have hρ : x i - x k ≠ 0 := fun h => hnot (Or.inl h)
  let U := (Finset.univ : Finset (Fin n)).filter
    fun l => O.valuation (x i - x l) ≤ O.valuation (x i - x k)
  have h_indep_subset_2 : ∀ l, l ∈ U ↔ O.valuation (x i - x l) ≤ O.valuation (x i - x k) := by
    intro l
    simp [U]
  have h_upper_bound_3 : ∀ l, l ∈ U ↔ O.valuation (x k - x l) ≤ O.valuation (x i - x k) := by
    intro l
    rw [h_indep_subset_2]
    constructor
    · intro h
      have e : x k - x l = (x i - x l) + -(x i - x k) := by ring
      rw [e]
      exact (O.valuation.map_add _ _).trans (max_le h (by rw [Valuation.map_neg]))
    · intro h
      have e : x i - x l = (x k - x l) + (x i - x k) := by ring
      rw [e]
      exact (O.valuation.map_add _ _).trans (max_le h le_rfl)
  have hik : i ≠ k := fun h => hρ (by rw [h, sub_self])
  have hiU : i ∈ U := (h_indep_subset_2 i).2 (by rw [sub_self, map_zero]; exact zero_le)
  have k_in_u : k ∈ U := (h_indep_subset_2 k).2 le_rfl
  have card_ge_two : 2 ≤ U.card := by
    have := Finset.card_le_card (Finset.insert_subset hiU (Finset.singleton_subset_iff.2 k_in_u))
    rwa [Finset.card_pair hik] at this
  have h_card_le_n : U.card ≤ n := (Finset.card_le_univ U).trans_eq (Fintype.card_fin n)
  obtain ⟨m, hm⟩ : ∃ m, U.card = m + 1 := ⟨U.card - 1, by omega⟩
  have hmn : m < n := by omega
  have h_integrable_3 : ∀ l, (∀ k', k' ∈ U ↔ O.valuation (x l - x k') ≤ O.valuation (x i - x k)) →
      ∀ k' ∉ U, 𝒲.witt_congruence_pair D (x l - x k') :=
    fun l hl k' hk' => h_det_norm_lower_bound l k' (not_le.1 fun h => hk' ((hl k').2 h))
  have h_sigma_le : ∀ l, (∀ k', k' ∈ U ↔ O.valuation (x l - x k') ≤ O.valuation (x i - x k)) →
      O.valuation (∑ k' ∈ U, (x l - x k') / (x i - x k)) ≤ 1 := by
    intro l hl
    refine O.valuation.map_sum_le fun k' hk' => ?_
    rw [div_eq_inv_mul, map_mul, map_inv₀]
    calc (O.valuation (x i - x k))⁻¹ * O.valuation (x l - x k')
        ≤ (O.valuation (x i - x k))⁻¹ * O.valuation (x i - x k) :=
          mul_le_mul_right ((hl k').1 hk') _
      _ = 1 := inv_mul_cancel₀ (valuation_nonzero_on_units_height_bound_algebraic_independence_2 hρ)
  obtain ⟨derivation_witness, h_sum_existence, derivation_component, h_inv_ge_one⟩ := derivation_sum_existence hL hE 𝒲 D ha hρ hna (hw ⟨m, hmn⟩ i) h_indep_subset_2 hm
    (h_integrable_3 i h_indep_subset_2) (hD i k) (hD i)
  obtain ⟨h_derivation_witness, h_deriv_sum, h_derivation_sum, q_in_weight_submodule⟩ := derivation_sum_existence hL hE 𝒲 D ha hρ hna (hw ⟨m, hmn⟩ k) h_upper_bound_3 hm
    (h_integrable_3 k h_upper_bound_3) (hD i k) (hD k)
  have hdiff : ∑ l ∈ U, (x i - x l) / (x i - x k) - ∑ l ∈ U, (x k - x l) / (x i - x k) =
      (U.card : Ω) := by
    rw [← Finset.sum_sub_distrib, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← sub_div, sub_sub_sub_cancel_right, div_self hρ]
  have h_s_c_ne_zero : O.valuation (U.card : Ω) = 1 := 𝒲.nat _ (by omega) (h_card_le_n.trans hn)
  have rho_in_w : x i - x k ∈ 𝒲.H := by
    rcases (h_sigma_le i h_indep_subset_2).lt_or_eq with hi | hi
    · rcases (h_sigma_le k h_upper_bound_3).lt_or_eq with hk | hk
      · have := valuation_difference_lt_one hi hk
        rw [hdiff, h_s_c_ne_zero] at this
        exact absurd this (lt_irrefl 1)
      · exact derivation_product_membership hρ hk h_deriv_sum q_in_weight_submodule
    · exact derivation_product_membership hρ hi h_sum_existence h_inv_ge_one
  have h_valuation_bound_6 := (O.valuation_le_one_iff _).2 (hD i k)
  have hsub := valuation_difference_lt_one (derivation_sigma_valuation_bound hL hρ rho_in_w h_valuation_bound_6 (h_sigma_le i h_indep_subset_2) h_sum_existence derivation_component h_inv_ge_one)
    (derivation_sigma_valuation_bound hL hρ rho_in_w h_valuation_bound_6 (h_sigma_le k h_upper_bound_3) h_deriv_sum h_derivation_sum q_in_weight_submodule)
  have e : ∀ s t d : Ω, D s + s * d - (D t + t * d) = D (s - t) + (s - t) * d := by
    intro s t d
    rw [map_sub]
    ring
  rw [e, hdiff, Derivation.map_natCast, zero_add, map_mul, h_s_c_ne_zero, one_mul] at hsub
  exact hnot (Or.inr ⟨rho_in_w, hsub⟩)

public theorem main_result_72 : implies_difference_pair_valuation := by
  classical
  intro hL hE Ω _ _ O N n 𝒲 D a x hn ha hna hw
  have hD : ∀ i k, D (x i - x k) / (x i - x k) ∈ O := by
    by_contra hcon
    push Not at hcon
    obtain ⟨i₀, k₀, h₀⟩ := hcon
    let T := (Finset.univ : Finset (Fin n × Fin n)).image
      fun p => D (x p.1 - x p.2) / (x p.1 - x p.2)
    have hT₀ : D (x i₀ - x k₀) / (x i₀ - x k₀) ∈ T :=
      Finset.mem_image_of_mem _ (Finset.mem_univ (i₀, k₀))
    obtain ⟨c, h_case, h_max_image⟩ := T.exists_max_image O.valuation ⟨_, hT₀⟩
    obtain ⟨⟨i, k⟩, -, h_pair_elim⟩ := Finset.mem_image.1 h_case
    have hc1 : 1 < O.valuation c :=
      (not_le.1 fun h => h₀ ((O.valuation_le_one_iff _).1 h)).trans_le (h_max_image _ hT₀)
    have hc0 : c ≠ 0 := fun h => by rw [h, map_zero] at hc1; exact not_lt.2 zero_le hc1
    let subring_valuation : valuation_subring_structure O N :=
      { H := {y | y ≠ 0}
        ch := fun _ => 0
        ne_zero := fun h => h rfl
        unit := fun y hy => ⟨fun h => by rw [h, map_zero] at hy; exact zero_ne_one hy, by simp⟩
        mul := fun y hy y' hy' => ⟨mul_ne_zero hy hy', by simp⟩
        inv := fun y hy => inv_ne_zero hy
        root := fun y j hj _ h hy => h (by rw [hy, zero_pow hj.ne'])
        integral := fun _ _ => O.zero_mem
        nat := 𝒲.nat }
    have h_witt_congruence_2 : ∀ y, 𝒲.witt_congruence_pair D y → subring_valuation.witt_congruence_pair (c⁻¹ • D) y := by
      intro y hy
      by_cases hy0 : y = 0
      · exact Or.inl hy0
      · refine Or.inr ⟨hy0, ?_⟩
        change O.valuation ((c⁻¹ • D) y / y - 0) < 1
        rw [Derivation.smul_apply, smul_eq_mul, mul_div_assoc, sub_zero]
        exact inverse_small_times_bounded_lt_one (derivation_quotient_bounded hy) hc1
    have hD' : ∀ i' k', (c⁻¹ • D) (x i' - x k') / (x i' - x k') ∈ O := by
      intro i' k'
      rw [← O.valuation_le_one_iff, Derivation.smul_apply, smul_eq_mul, mul_div_assoc, map_mul,
        map_inv₀]
      calc (O.valuation c)⁻¹ * O.valuation (D (x i' - x k') / (x i' - x k'))
          ≤ (O.valuation c)⁻¹ * O.valuation c :=
            mul_le_mul_right (h_max_image _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i', k')))) _
        _ = 1 := inv_mul_cancel₀ (valuation_nonzero_on_units_height_bound_algebraic_independence_2 hc0)
    rcases derivatives_of_differences_in_ideal hL hE subring_valuation (c⁻¹ • D) hn ha (h_witt_congruence_2 a hna)
      (fun m i => h_witt_congruence_2 _ (hw m i)) hD' i k with h | ⟨-, h⟩
    · rw [h, map_zero, zero_div] at h_pair_elim
      exact hc0 h_pair_elim.symm
    · change O.valuation ((c⁻¹ • D) (x i - x k) / (x i - x k) - 0) < 1 at h
      rw [Derivation.smul_apply, smul_eq_mul, mul_div_assoc, sub_zero, h_pair_elim,
        inv_mul_cancel₀ hc0, map_one] at h
      exact lt_irrefl _ h
  exact derivatives_of_differences_in_ideal hL hE 𝒲 D hn ha hna hw hD

end bounded_height_framework.V.height_bound_roth_theorem
