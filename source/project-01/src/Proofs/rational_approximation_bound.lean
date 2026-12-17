import Proofs.cone_existence_chain
import Proofs.approximation_ratio_bounds

noncomputable section

open MvPolynomial bounded_height_framework_2.V.extended_scheme_height_properties Filter Topology

namespace bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain

namespace rational_approximation_contradiction

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

variable (k) in
def rational_approx_set {N : ℕ} (W : ℕ) (x : Fin N → K) (ξ : Fin n → K) : Set ℝ :=
  {q | ∃ (m j : ℕ) (s : K), 0 < m ∧ s ≠ 0 ∧ periodic_eigenform_structure k x ξ (W * m) j s ∧ q = j / m}

theorem rational_approx_ge_one {N W : ℕ} {x : Fin N → K} {ξ : Fin n → K}
    (hno : ∀ (m j : ℕ) (s : K), j < m → s ≠ 0 → ¬ periodic_eigenform_structure k x ξ (W * m) j s) {q : ℝ}
    (hq : q ∈ rational_approx_set k W x ξ) : 1 ≤ q := by
  obtain ⟨m, j, s, hm, hs, cone_witt_cond, rfl⟩ := hq
  have h_m_le_j : m ≤ j := not_lt.1 fun h => hno m j s h hs cone_witt_cond
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [le_div_iff₀ hm', one_mul]
  exact_mod_cast h_m_le_j

theorem below_infimum_not_approximable {N W : ℕ} {x : Fin N → K} {ξ : Fin n → K} {m j : ℕ} {s : K} (hm : 0 < m)
    (hj : (j : ℝ) < m * sInf (rational_approx_set k W x ξ)) (hs : s ≠ 0) :
    ¬ periodic_eigenform_structure k x ξ (W * m) j s := by
  intro cone_witt_cond
  have hbdd : BddBelow (rational_approx_set k W x ξ) := ⟨0, fun q hq => by
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hq
    positivity⟩
  have hle := csInf_le hbdd (⟨m, j, s, hm, hs, cone_witt_cond, rfl⟩ : (j : ℝ) / m ∈ rational_approx_set k W x ξ)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [le_div_iff₀ hm'] at hle
  linarith [mul_comm (sInf (rational_approx_set k W x ξ)) (m : ℝ)]

theorem contradiction_from_ceiling_bound {a τ : ℝ} {n m E r C' : ℕ} (hn : 0 < n) (ha : 1 ≤ a) (g_nonzero_tau : 0 < τ) (hτ1 : τ ≤ 1)
    (h_mul_le_2 : (E + 2 : ℝ) ≤ m * τ) (hr : (2 * C' * (a + 2) ^ (n - 1) + 1) * τ * (m : ℝ) ^ n ≤ r)
    (h_factorization_13 : r ≤ C' * (⌈(m : ℝ) * (a + τ)⌉₊ + E - (⌈(m : ℝ) * a⌉₊ - 1)) *
      (⌈(m : ℝ) * (a + τ)⌉₊ + E + 1) ^ (n - 1)) :
    False := by
  obtain ⟨-, hi, hj1, -⟩ := approximation_ratio_set.ceiling_inequalities (E := E) ha g_nonzero_tau hτ1 h_mul_le_2
  have hm0 : (0 : ℝ) < m := by
    by_contra h0
    have : (m : ℝ) = 0 := le_antisymm (not_lt.1 h0) (Nat.cast_nonneg m)
    rw [this, zero_mul] at h_mul_le_2
    linarith [(Nat.cast_nonneg E : (0 : ℝ) ≤ E)]
  have h1 : (r : ℝ) ≤ (C' : ℝ) * ((⌈(m : ℝ) * (a + τ)⌉₊ + E - (⌈(m : ℝ) * a⌉₊ - 1) : ℕ) : ℝ) *
      ((⌈(m : ℝ) * (a + τ)⌉₊ + E + 1 : ℕ) : ℝ) ^ (n - 1) := by exact_mod_cast h_factorization_13
  have h2 : (r : ℝ) ≤ C' * (2 * m * τ) * (m * (a + 2)) ^ (n - 1) :=
    h1.trans (by gcongr)
  have hmn : (m : ℝ) ^ n = m * m ^ (n - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have result_component : 0 < τ * (m : ℝ) ^ n := by positivity
  have key : (2 * C' * (a + 2) ^ (n - 1) + 1) * τ * (m : ℝ) ^ n ≤
      2 * C' * (a + 2) ^ (n - 1) * τ * (m : ℝ) ^ n :=
    calc _ ≤ (r : ℝ) := hr
      _ ≤ C' * (2 * m * τ) * (m * (a + 2)) ^ (n - 1) := h2
      _ = _ := by rw [mul_pow, hmn]; ring
  nlinarith

end rational_approximation_contradiction

open rational_approximation_contradiction approximation_ratio_set in
theorem local_boundedness_implication_holds : local_boundedness_to_linear_independence_implication := by
  intro hSC bounded_lie_approx h_meromorphic_entries h_bound_101 h_witness_71 h_sigma_eval_sub k K _ _ _ _ n Y C ω ε ξ D l ζ h hn h_lift_preserves_pair hN hh hbound
  have : CharZero k := (algebraMap k ℂ).charZero
  obtain ⟨t, Δ, Z, u, h_special_eigenvector_2, existence_special_eigenvector⟩ := h_bound_101 k K n Y C ω ε ξ D l ζ h h_lift_preserves_pair hN hh
  obtain ⟨W, hW⟩ : ∃ W : ℕ, (n + 1) * (C.k + 1) + 1 = W := ⟨_, rfl⟩
  rw [hW]
  by_contra hnot
  have hno : ∀ (m j : ℕ) (s : K), j < m → s ≠ 0 → ¬ periodic_eigenform_structure k Y.x ξ (W * m) j s :=
    fun m j s hjm hs cone_witt_cond => hnot ⟨m, j, s, hjm, hs, cone_witt_cond⟩
  obtain ⟨hex, C', hC'⟩ := hSC k K n Y ξ hn hN.1
  have kernel_nonzero : (rational_approx_set k W Y.x ξ).Nonempty := by
    obtain ⟨j, s, hs, cone_witt_cond⟩ := hex (W * 1)
    exact ⟨_, 1, j, s, one_pos, hs, cone_witt_cond, rfl⟩
  set a := sInf (rational_approx_set k W Y.x ξ)
  have imaginary_part_inequality : 1 ≤ a := le_csInf kernel_nonzero fun q hq => rational_approx_ge_one hno hq
  have ideal_restriction_norm_bound : ∀ δ' > a - 1, ∃ g : MvPolynomial (Fin n) ℂ, g ≠ 0 ∧
      ∀ p ∈ Z.matrix_factorization_consequence, MvPolynomial.eval p.1 g ≠ 0 → C.height_bound_with_discriminant_condition δ' (Z.boltzmann_factor u.num 1 p) := by
    intro δ' h_delta_prime_bound
    obtain ⟨q, ⟨m, j, s, hm, hs, cone_witt_cond, rfl⟩, hq⟩ :=
      exists_lt_of_csInf_lt kernel_nonzero (show a < 1 + δ' by linarith)
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hj : (j : ℝ) ≤ (1 + δ') * m := by
      rw [div_lt_iff₀ hm'] at hq
      exact hq.le
    exact h_witness_71 k K n Y C ξ t Δ Z u m j s δ' h_lift_preserves_pair.1 h_special_eigenvector_2 hm hj hs (hW ▸ cone_witt_cond)
  have hderiv : ∀ p ∈ Z.matrix_factorization_consequence, ∃ D, ∀ᶠ x in 𝓝 (Z.boltzmann_factor u.num 1 p), C.derivative_bound x D :=
    fun p hp => hbound _ (u.basis p hp).1 (existence_special_eigenvector p hp)
  obtain ⟨w, A, hw, h_bound_72⟩ := h_meromorphic_entries Y.M n C Z u (a - 1) hn (by linarith) hderiv ideal_restriction_norm_bound
  have h_weight_bound_10 : ∀ p ∈ Z.matrix_factorization_consequence, w p ≤ A + a * Real.log (1 + squared_norm_vector p.1) -
      (W : ℝ) * Real.log (squared_norm_vector (Z.boltzmann_factor u.num 1 p)) := fun p hp => by
    have hp' := h_bound_72 p hp
    rwa [show 1 + (a - 1) = a by ring, hW] at hp'
  have valuation_compat_3 : (0 : ℝ) ≤ 2 * C' * (a + 2) ^ (n - 1) + 1 := by positivity
  obtain ⟨τ, ⟨g_nonzero_tau, hτ1⟩, E, aeval_homogeneous_scaling_independence_valuation⟩ := bounded_lie_approx n Y.M 1 W Z u.num w a A hn (by linarith)
    u.num_zero hw h_weight_bound_10 (2 * C' * (a + 2) ^ (n - 1) + 1).toNNReal
  obtain ⟨m, ⟨r, S, hr, hS, h_remainder_34⟩, hmN⟩ :=
    (aeval_homogeneous_scaling_independence_valuation.and (eventually_ge_atTop ⌈((E : ℝ) + 2) / τ⌉₊)).exists
  have h_mul_le_2 : ((E : ℝ) + 2) ≤ m * τ := by
    have h_ceil_le := Nat.ceil_le.1 hmN
    rwa [div_le_iff₀ g_nonzero_tau] at h_ceil_le
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, Nat.cast_zero, zero_mul] at h_mul_le_2
    linarith [(Nat.cast_nonneg E : (0 : ℝ) ≤ E)]
  obtain ⟨s, h_s_bound_3, h_result_9⟩ := h_sigma_eval_sub k K n Y.M Y.x C ξ t Δ Z u (W * m)
    (⌈(m : ℝ) * (a + τ)⌉₊ + E) r S h_special_eigenvector_2 hS h_remainder_34
  obtain ⟨hle, -, -, hj0⟩ := ceiling_inequalities imaginary_part_inequality g_nonzero_tau hτ1 h_mul_le_2
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ t', periodic_eigenform_structure k Y.x ξ (W * m) (⌈(m : ℝ) * a⌉₊ - 1) t' → t' = 0 := by
    intro t' ht'
    by_contra height_of_finite_family_nonneg
    exact below_infimum_not_approximable (k := k) (W := W) (x := Y.x) (ξ := ξ) hm0 hj0 height_of_finite_family_nonneg ht'
  have h_factorization_13 := hC' (W * m) (⌈(m : ℝ) * a⌉₊ - 1)
    (⌈(m : ℝ) * (a + τ)⌉₊ + E - (⌈(m : ℝ) * a⌉₊ - 1)) r s house_zero_eq_zero_house_function_and_theta_polynomials h_s_bound_3
    (by rw [Nat.add_sub_of_le hle]; exact h_result_9)
  rw [Nat.add_sub_of_le hle] at h_factorization_13
  rw [Real.coe_toNNReal _ valuation_compat_3] at hr
  exact contradiction_from_ceiling_bound hn imaginary_part_inequality g_nonzero_tau hτ1 h_mul_le_2 hr h_factorization_13

end bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain
