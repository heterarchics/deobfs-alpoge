import Proofs.analytic_family_bounds
import Proofs.power_series_bounds

namespace multivariable_power_series_bounds

variable {σ α β γ δ S : Type} [Fintype σ] [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype S] {k m : ℕ}
  (X : analytic_family_structure_multivariable_power_series_bounds σ α β δ S k m) {χ : γ → α} {e n : ℕ}

private theorem mult_dihedral_nonvanishing (d : σ →₀ ℕ) (ξ : σ → ℂ) : multivariable_exponential_character d ξ ≠ 0 := Complex.exp_ne_zero _

private theorem exp_pi_le_48 : Real.exp Real.pi ≤ 48 := by
  refine le_of_sq_le_sq ?_ (by norm_num)
  calc _ = Real.exp (2 * Real.pi) := by rw [← Real.exp_nat_mul, Nat.cast_ofNat]
    _ ≤ Real.exp 1 ^ 7 := by
      rw [Real.exp_one_pow]
      exact Real.exp_le_exp.2 (by push_cast; linarith [Real.pi_lt_d2])
    _ ≤ 3 ^ 7 := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
    _ ≤ _ := by norm_num

private theorem lower_bound_on_exponential_bound (A k m e : ℕ) : (A + 1) * (2 * ((k + m + 1) * e + 5)) ≤ exponential_bound_multivariable_power_series_bounds A k m e := by
  rw [exponential_bound_multivariable_power_series_bounds, mul_pow, mul_comm]
  refine Nat.mul_le_mul ?_ (Nat.le_self_pow (by omega) _)
  generalize hN : (k + m + 1) * e + 5 = N
  calc 2 * N ≤ 2 ^ N * 2 ^ N := Nat.mul_le_mul (Nat.le_self_pow (by omega) _) Nat.lt_two_pow_self.le
    _ ≤ _ := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (le_trans (by norm_num) (Nat.le_self_pow A.succ_ne_zero 48)) _

private theorem dihedral_perturbation_bound (d : σ →₀ ℕ) (ξ : σ → ℂ) {B : ℕ} (hB : 0 < B) {t : ℂ} (ht : t.im = -1 / B) :
    ‖multivariable_exponential_character d fun j => ξ j + t‖ ≤ ‖multivariable_exponential_character d ξ‖ * Real.exp Real.pi ^ d.degree := by
  have b : (1 : ℝ) ≤ B := by exact_mod_cast hB
  rw [borel_sum_shift, norm_mul, norm_pow, Complex.norm_exp]
  gcongr
  have : (Real.pi * Complex.I * t).re = Real.pi / B := by simp [ht]; ring
  rw [this]
  exact div_le_self Real.pi_pos.le b

private theorem analytic_family_structure_multivariable_power_series_bounds.value_is_in_system {A : ℕ} (hA : X.conditions A) (hn : Fintype.card γ + n = k * e) (s : S)
    (o) : bounded_order_power_series_expansion X.domain (exponential_bound_multivariable_power_series_bounds A k m e) fun ξ => X.dual_span_set χ e n s ξ o := by
  obtain ⟨t, a, b⟩ := o
  have h₁ := hA.base s a
  have h₂ := hA.fibre s b
  have hσ := hA.card.1
  have bound : ∀ i, (i + 1) * (A + Fintype.card σ) ≤ (i + 1) * (2 * A) := fun i => Nat.mul_le_mul_left _ (by omega)
  refine bounded_order_power_series_expansion.mono ?_ (lower_bound_on_exponential_bound A k m e)
  rcases t with (_ | _) | j
  · refine (((h₁.mul h₂).mul ((h₁.pow (k * e)).mul (h₂.pow (m * e)))).congr fun ξ _ => by
      simp only [analytic_family_structure_multivariable_power_series_bounds.dual_span_set, Sum.elim_inl, Bool.cond_false]; ring).mono ?_
    nlinarith [bound (k * e + m * e + 2), Nat.zero_le (A * e), Nat.zero_le ((k + m + 1) * e)]
  · have h₃ := bounded_order_power_series_expansion.prod_2 (s := Finset.univ) fun c _ => hA.base s (χ c)
    refine (((h₁.mul h₂).mul ((h₃.mul (h₁.pow n)).mul (h₂.pow (m * e)))).congr fun ξ _ => by
      simp only [analytic_family_structure_multivariable_power_series_bounds.dual_span_set, Sum.elim_inl, Bool.cond_true]; ring).mono ?_
    rw [Finset.card_univ, ← add_mul, hn]
    nlinarith [bound (k * e + m * e + 3), Nat.zero_le (A * e), Nat.zero_le ((k + m + 1) * e)]
  · refine (((h₁.mul h₂).mul ((hA.form s j).pow e)).congr fun ξ _ => by
      simp only [analytic_family_structure_multivariable_power_series_bounds.dual_span_set, Sum.elim_inr]; ring).mono ?_
    nlinarith [bound (e + 1), Nat.zero_le (A * (k * e)), Nat.zero_le (A * (m * e)), Nat.zero_le ((k + m + 1) * e)]

omit [Fintype α] [Fintype β] [Fintype δ] [Fintype S] in
private theorem analytic_family_structure_multivariable_power_series_bounds.scaling_preserves_value_proportionality (hn : Fintype.card γ + n = k * e) {s s' : S} {ξ index_map_x : σ → ℂ}
    (h : ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧ X.base s ξ = c • X.base s' index_map_x ∧ X.fibre s ξ = d • X.fibre s' index_map_x ∧
      X.form s ξ = (c ^ k * d ^ m) • X.form s' index_map_x) :
    ∃ c : ℂ, c ≠ 0 ∧ X.dual_span_set χ e n s ξ = c • X.dual_span_set χ e n s' index_map_x := by
  obtain ⟨c, d, hc, hd, h₁, h₂, h₃⟩ := h
  have n₁ := mult_dihedral_nonvanishing X.denominator ξ
  have n₂ := mult_dihedral_nonvanishing X.denominator index_map_x
  refine ⟨(multivariable_exponential_character X.denominator ξ / multivariable_exponential_character X.denominator index_map_x) ^ (m * e + 1) *
    (c * c ^ (k * e)) * (d * d ^ (m * e)), by positivity, funext fun ⟨t, a, b⟩ => ?_⟩
  have hk : c ^ (k * e) = c ^ Fintype.card γ * c ^ n := by rw [← hn, pow_add]
  rcases t with (_ | _) | j <;>
    simp only [analytic_family_structure_multivariable_power_series_bounds.dual_span_set, h₁, h₂, h₃, Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false, Pi.smul_apply,
      smul_eq_mul, mul_pow, div_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← pow_mul]
  · field_simp
  · rw [hk]
    field_simp
  · field_simp

omit [Fintype S] in
private theorem analytic_family_structure_multivariable_power_series_bounds.fiber_norm_bound (hn : Fintype.card γ + n = k * e) (s : S) {ξ : σ → ℂ} {C : ℝ}
    (hC : 1 ≤ C) (h₁ : ∀ a, ‖X.base s ξ a‖ ≤ C) (h₂ : ∀ b, ‖X.fibre s ξ b‖ ≤ C) (h₃ : ∀ j, ‖X.form s ξ j‖ ≤ C) :
    ‖X.dual_span_set χ e n s ξ‖ ≤ ‖multivariable_exponential_character X.denominator ξ‖ ^ (m * e + 1) * (C * C * C ^ (k * e + m * e + e)) := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ⟨t, a, b⟩ => ?_
  rw [analytic_family_structure_multivariable_power_series_bounds.dual_span_set, norm_mul, norm_pow, norm_mul, norm_mul]
  gcongr
  · exact h₁ a
  · exact h₂ b
  rcases t with (_ | _) | j
  · rw [Sum.elim_inl, Bool.cond_false, norm_mul, norm_pow, norm_pow]
    calc _ ≤ C ^ (k * e) * C ^ (m * e) := by gcongr <;> simp [h₁, h₂]
      _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ hC (by omega)
  · rw [Sum.elim_inl, Bool.cond_true, norm_mul, norm_mul, norm_pow, norm_pow, norm_prod]
    calc _ ≤ (∏ _c : γ, C) * C ^ n * C ^ (m * e) := by gcongr <;> simp [h₁, h₂]
      _ ≤ _ := by
        rw [Finset.prod_const, Finset.card_univ, ← pow_add, ← pow_add]
        exact pow_le_pow_right₀ hC (by omega)
  · rw [Sum.elim_inr, norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (h₃ j) e).trans (pow_le_pow_right₀ hC (by omega))

omit [Fintype S] in
private theorem analytic_family_structure_multivariable_power_series_bounds.denominator_lower_bound_by_value (χ : γ → α) (e n : ℕ) (s : S) {ξ : σ → ℂ} (hξ : ξ ∈ X.reduced) :
    ‖multivariable_exponential_character X.denominator ξ‖ ^ (m * e + 1) ≤ 2 ^ (2 + k * e + m * e) * ‖X.dual_span_set χ e n s ξ‖ := by
  obtain ⟨⟨a, ha⟩, b, hb⟩ := X.lower s ξ hξ
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ (.inl false, a, b)) (by positivity))
  simp only [analytic_family_structure_multivariable_power_series_bounds.dual_span_set, Sum.elim_inl, Bool.cond_false, norm_mul, norm_pow]
  calc _ = 2 ^ (2 + k * e + m * e) * (‖multivariable_exponential_character X.denominator ξ‖ ^ (m * e + 1) *
        (1 / 2 * (1 / 2) * ((1 / 2) ^ (k * e) * (1 / 2) ^ (m * e)))) := by
        rw [← pow_two, ← mul_assoc (_ ^ 2), ← pow_add, ← pow_add, mul_left_comm, ← mul_pow]
        simp
    _ ≤ _ := by gcongr

theorem analytic_family_structure_multivariable_power_series_bounds.constructs_abelian_scheme_from_data {A : ℕ} (hA : X.conditions A) (hn : Fintype.card γ + n = k * e) :
    ∃ Y : System σ _ S (exponential_bound_multivariable_power_series_bounds A k m e),
      Y.domain = X.domain ∧ Y.reduced = X.reduced ∧ Y.value = X.dual_span_set χ e n := by
  have cubic_growth_dominance : A + 1 ≤ exponential_bound_multivariable_power_series_bounds A k m e := (Nat.le_mul_of_pos_right _ (by omega)).trans (lower_bound_on_exponential_bound A k m e)
  have hσ := hA.card.1
  have hS := hA.card.2.2.2.2
  refine ⟨
    { domain := X.domain
      reduced := X.reduced
      value := X.dual_span_set χ e n
      pos := by omega
      sym2_card_le_succ_sq := by omega
      finite_cardinality_bound_twist_data_group_structure := by omega
      isOpen := X.isOpen
      isPreconnected := X.isPreconnected
      h_reduced_subset := X.h_reduced_subset
      lattice_shift_membership := X.lattice_shift_membership
      bounded_by_system_construction := X.value_is_in_system hA hn
      conjugate := fun s s' ξ hξ => (X.conjugate s s' ξ hξ).imp fun _ h => ⟨h.1, X.scaling_preserves_value_proportionality hn h.2⟩
      reduce := fun s ξ hξ => (X.reduce s ξ hξ).imp fun _ h => h.imp fun _ h => ⟨h.1, X.scaling_preserves_value_proportionality hn h.2⟩
      lower := fun ξ hξ t ht => ?_ }, rfl, rfl, rfl⟩
  obtain ⟨mem, hC⟩ := hA.upper ξ hξ _ (by omega) t ht
  refine ⟨mem, fun s => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := hC s
  have one : (1 : ℝ) ≤ A + 1 := le_add_of_nonneg_left A.cast_nonneg
  have succ : (A : ℝ) ≤ A + 1 := (lt_add_one _).le
  have l₁ := X.fiber_norm_bound (χ := χ) hn s one (fun a => (h₁ a).trans succ) (fun b => (h₂ b).trans succ)
    fun j => (h₃ j).trans succ
  have l₂ : ‖multivariable_exponential_character X.denominator fun j => ξ j + t‖ ≤ ‖multivariable_exponential_character X.denominator ξ‖ * 48 ^ A :=
    (dihedral_perturbation_bound X.denominator ξ (by omega) ht).trans (mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (Real.exp_pos _).le exp_pi_le_48 _).trans (pow_le_pow_right₀ (by norm_num) hA.degree))
      (norm_nonneg _))
  have l₃ := X.denominator_lower_bound_by_value χ e n s hξ
  have split : (k + m + 1) * e = k * e + m * e + e := by ring
  calc _ ≤ (‖multivariable_exponential_character X.denominator ξ‖ * 48 ^ A) ^ (m * e + 1) *
        ((A + 1) * (A + 1) * (A + 1) ^ (k * e + m * e + e)) := l₁.trans (by gcongr)
    _ ≤ 2 ^ (2 + k * e + m * e) * ‖X.dual_span_set χ e n s ξ‖ * (48 ^ A) ^ (m * e + 1) *
        (A + 1) ^ (2 + (k * e + m * e + e)) := by
      rw [mul_pow, ← pow_two, ← pow_add]
      gcongr
    _ ≤ 48 ^ ((k + m + 1) * e + 5) * ‖X.dual_span_set χ e n s ξ‖ * (48 ^ A) ^ ((k + m + 1) * e + 5) *
        (A + 1) ^ ((k + m + 1) * e + 5) := by
      gcongr ?_ * _ * ?_ * ?_
      · exact (pow_le_pow_left₀ zero_le_two (by norm_num) _).trans (pow_le_pow_right₀ (by norm_num) (by omega))
      · exact pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by omega)
      · exact pow_le_pow_right₀ one (by omega)
    _ = _ := by
      simp only [exponential_bound_multivariable_power_series_bounds, Nat.cast_pow, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, pow_succ 48 A,
        mul_pow]
      ring

end multivariable_power_series_bounds
