import Proofs.ideal_sheaf_implication_chain

noncomputable section

open MvPolynomial bounded_height_framework.V.extended_scheme_height_properties Filter Topology

namespace bounded_height_framework.main_multivariable_approximation

namespace approximation_ratio_set

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

variable (k) in
def approximation_ratio_set_2 {N : ℕ} (x : Fin N → K) (ξ : Fin n → K) : Set ℝ :=
  {q | ∃ (m j : ℕ) (s : K), 0 < m ∧ s ≠ 0 ∧ weighted_homogeneous_algebra k x ξ ((n + 2) * m) j s ∧ q = j / m}

theorem approximation_ratio_ge_one {N : ℕ} {x : Fin N → K} {ξ : Fin n → K}
    (hno : ∀ (m j : ℕ) (s : K), j < m → s ≠ 0 → ¬ weighted_homogeneous_algebra k x ξ ((n + 2) * m) j s) {q : ℝ}
    (hq : q ∈ approximation_ratio_set_2 k x ξ) : 1 ≤ q := by
  obtain ⟨m, j, s, hm, hs, cone_witt_cond, rfl⟩ := hq
  have h_m_le_j : m ≤ j := not_lt.1 fun h => hno m j s h hs cone_witt_cond
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [le_div_iff₀ hm', one_mul]
  exact_mod_cast h_m_le_j

theorem below_infimum_not_approximable {N : ℕ} {x : Fin N → K} {ξ : Fin n → K} {m j : ℕ} {s : K} (hm : 0 < m)
    (hj : (j : ℝ) < m * sInf (approximation_ratio_set_2 k x ξ)) (hs : s ≠ 0) :
    ¬ weighted_homogeneous_algebra k x ξ ((n + 2) * m) j s := by
  intro cone_witt_cond
  have hbdd : BddBelow (approximation_ratio_set_2 k x ξ) := ⟨0, fun q hq => by
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hq
    positivity⟩
  have hle := csInf_le hbdd (⟨m, j, s, hm, hs, cone_witt_cond, rfl⟩ : (j : ℝ) / m ∈ approximation_ratio_set_2 k x ξ)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [le_div_iff₀ hm'] at hle
  linarith [mul_comm (sInf (approximation_ratio_set_2 k x ξ)) (m : ℝ)]

theorem ceiling_inequalities {a τ : ℝ} {m E : ℕ} (ha : 1 ≤ a) (g_nonzero_tau : 0 < τ) (hτ1 : τ ≤ 1)
    (hm : (E + 2 : ℝ) ≤ m * τ) :
    ⌈(m : ℝ) * a⌉₊ - 1 ≤ ⌈(m : ℝ) * (a + τ)⌉₊ + E ∧
      ((⌈(m : ℝ) * (a + τ)⌉₊ + E - (⌈(m : ℝ) * a⌉₊ - 1) : ℕ) : ℝ) ≤ 2 * m * τ ∧
      ((⌈(m : ℝ) * (a + τ)⌉₊ + E + 1 : ℕ) : ℝ) ≤ m * (a + 2) ∧
      ((⌈(m : ℝ) * a⌉₊ - 1 : ℕ) : ℝ) < m * a := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hE : (0 : ℝ) ≤ E := Nat.cast_nonneg E
  have h_mul_le : (m : ℝ) * τ ≤ m := mul_le_of_le_one_right hm0 hτ1
  have hpos : 0 < (m : ℝ) * a := by nlinarith
  have hc1 : 1 ≤ ⌈(m : ℝ) * a⌉₊ := Nat.ceil_pos.2 hpos
  have hmono : ⌈(m : ℝ) * a⌉₊ ≤ ⌈(m : ℝ) * (a + τ)⌉₊ := Nat.ceil_mono (by nlinarith)
  have hle : ⌈(m : ℝ) * a⌉₊ - 1 ≤ ⌈(m : ℝ) * (a + τ)⌉₊ + E := by omega
  have h1 : (m : ℝ) * a ≤ ⌈(m : ℝ) * a⌉₊ := Nat.le_ceil _
  have h2 : (⌈(m : ℝ) * (a + τ)⌉₊ : ℝ) < m * (a + τ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have h3 : (⌈(m : ℝ) * a⌉₊ : ℝ) < m * a + 1 := Nat.ceil_lt_add_one hpos.le
  have exp_nilpotent_intertiner : (m : ℝ) * (a + τ) = m * a + m * τ := by ring
  refine ⟨hle, ?_, ?_, ?_⟩
  · rw [Nat.cast_sub hle, Nat.cast_sub hc1]
    push_cast
    linarith
  · push_cast
    linarith
  · rw [Nat.cast_sub hc1]
    push_cast
    linarith

end approximation_ratio_set

open approximation_ratio_set in
theorem prop_implication_chain_b_holds_main_multivariable_approximation : main_implication_chain_b_main_multivariable_approximation := by
  intro cone_hypothesis subordinate_pair_2 hSC h_bound_48 h_witness_37 h_sigma_eval_sub h_meromorphic_entries bounded_lie_approx k K _ _ _ _ n Y C h hn pred_trace hcone hh hbound
  have : CharZero k := (algebraMap k ℂ).charZero
  obtain ⟨ξ, D, l, ζ, hN⟩ := cone_hypothesis k K n Y pred_trace
  obtain ⟨t, Δ, Z, u, h_special_eigenvector, existence_special_eigenvector⟩ := h_bound_48 k K n Y C ξ D l ζ h hcone hN hh
  by_contra hnot
  have hno : ∀ (m j : ℕ) (s : K), j < m → s ≠ 0 → ¬ weighted_homogeneous_algebra k Y.x ξ ((n + 2) * m) j s :=
    fun m j s hjm hs cone_witt_cond => hnot (subordinate_pair_2 k K n Y ξ D l ζ hN m j s hjm hs cone_witt_cond)
  obtain ⟨hex, C', hC'⟩ := hSC k K n Y ξ hn hN.1
  have kernel_nonzero : (approximation_ratio_set_2 k Y.x ξ).Nonempty := by
    obtain ⟨j, s, hs, cone_witt_cond⟩ := hex ((n + 2) * 1)
    exact ⟨_, 1, j, s, one_pos, hs, cone_witt_cond, rfl⟩
  set a := sInf (approximation_ratio_set_2 k Y.x ξ)
  have imaginary_part_inequality : 1 ≤ a := le_csInf kernel_nonzero fun q hq => approximation_ratio_ge_one hno hq
  have ideal_restriction_norm_bound : ∀ δ' > a - 1, ∃ g : MvPolynomial (Fin n) ℂ, g ≠ 0 ∧
      ∀ p ∈ Z.cone_set, MvPolynomial.eval p.1 g ≠ 0 → C.circle_average_bound δ' (u.evaluation_2 p) := by
    intro δ' h_delta_prime_bound
    obtain ⟨q, ⟨m, j, s, hm, hs, cone_witt_cond, rfl⟩, hq⟩ :=
      exists_lt_of_csInf_lt kernel_nonzero (show a < 1 + δ' by linarith)
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hj : (j : ℝ) ≤ (1 + δ') * m := by
      rw [div_lt_iff₀ hm'] at hq
      exact hq.le
    exact h_witness_37 k K n Y C ξ t Δ Z u m j s δ' hcone h_special_eigenvector hm hj hs cone_witt_cond
  have hderiv : ∀ p ∈ Z.cone_set, ∃ D, ∀ᶠ x in 𝓝 (u.evaluation_2 p), C.derivative_bound x D :=
    fun p hp => hbound _ (u.frame p hp).1 (existence_special_eigenvector p hp)
  obtain ⟨w, A, hw, h_bound_36⟩ := h_meromorphic_entries Y.M n C Z u (a - 1) hn (by linarith) hderiv ideal_restriction_norm_bound
  have h_weight_bound_5 : ∀ p ∈ Z.cone_set, w p ≤ A + a * Real.log (1 + squared_norm_sum_main_multivariable_approximation p.1) -
      ((n + 2 : ℕ) : ℝ) * Real.log (squared_norm_sum_main_multivariable_approximation (Z.ratio_def (u.num 0) u.e p)) := fun p hp => by
    have hp' := h_bound_36 p hp
    rwa [show 1 + (a - 1) = a by ring] at hp'
  have valuation_compat_3 : (0 : ℝ) ≤ 2 * C' * (a + 2) ^ (n - 1) + 1 := by positivity
  obtain ⟨τ, ⟨g_nonzero_tau, hτ1⟩, E, homogeneous_form_eval_diophantine_approximation_main_2⟩ := bounded_lie_approx n Y.M u.e (n + 2) Z (u.num 0) w a A hn (by linarith)
    u.num_zero hw h_weight_bound_5 (2 * C' * (a + 2) ^ (n - 1) + 1).toNNReal
  obtain ⟨m, ⟨r, S, hr, hS, h_remainder_15⟩, hmN⟩ :=
    (homogeneous_form_eval_diophantine_approximation_main_2.and (eventually_ge_atTop ⌈((E : ℝ) + 2) / τ⌉₊)).exists
  have h_mul_le : ((E : ℝ) + 2) ≤ m * τ := by
    have h_ceil_le := Nat.ceil_le.1 hmN
    rwa [div_le_iff₀ g_nonzero_tau] at h_ceil_le
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, Nat.cast_zero, zero_mul] at h_mul_le
    linarith [(Nat.cast_nonneg E : (0 : ℝ) ≤ E)]
  obtain ⟨s, h_s_bound_2, h_result_2⟩ := h_sigma_eval_sub k K n Y.M Y.x C ξ t Δ Z u ((n + 2) * m)
    (⌈(m : ℝ) * (a + τ)⌉₊ + E) r S h_special_eigenvector hS h_remainder_15
  obtain ⟨hle, hi, hj1, hj0⟩ := ceiling_inequalities imaginary_part_inequality g_nonzero_tau hτ1 h_mul_le
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ t', weighted_homogeneous_algebra k Y.x ξ ((n + 2) * m) (⌈(m : ℝ) * a⌉₊ - 1) t' → t' = 0 := by
    intro t' ht'
    by_contra height_of_finite_family_nonneg
    exact below_infimum_not_approximable hm0 hj0 height_of_finite_family_nonneg ht'
  have h_factorization_4 := hC' ((n + 2) * m) (⌈(m : ℝ) * a⌉₊ - 1)
    (⌈(m : ℝ) * (a + τ)⌉₊ + E - (⌈(m : ℝ) * a⌉₊ - 1)) r s house_zero_eq_zero_house_function_and_theta_polynomials h_s_bound_2
    (by rw [Nat.add_sub_of_le hle]; exact h_result_2)
  rw [Nat.add_sub_of_le hle] at h_factorization_4
  have h1 : (r : ℝ) ≤ (C' : ℝ) * ((⌈(m : ℝ) * (a + τ)⌉₊ + E - (⌈(m : ℝ) * a⌉₊ - 1) : ℕ) : ℝ) *
      ((⌈(m : ℝ) * (a + τ)⌉₊ + E + 1 : ℕ) : ℝ) ^ (n - 1) := by exact_mod_cast h_factorization_4
  have h2 : (r : ℝ) ≤ C' * (2 * m * τ) * (m * (a + 2)) ^ (n - 1) :=
    h1.trans (by gcongr)
  have hmn : (m : ℝ) ^ n = m * m ^ (n - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [Real.coe_toNNReal _ valuation_compat_3] at hr
  have result_component : 0 < τ * (m : ℝ) ^ n := by positivity
  have key : (2 * C' * (a + 2) ^ (n - 1) + 1) * τ * (m : ℝ) ^ n ≤
      2 * C' * (a + 2) ^ (n - 1) * τ * (m : ℝ) ^ n :=
    calc _ ≤ (r : ℝ) := hr
      _ ≤ C' * (2 * m * τ) * (m * (a + 2)) ^ (n - 1) := h2
      _ = _ := by rw [mul_pow, hmn]; ring
  nlinarith

end bounded_height_framework.main_multivariable_approximation
