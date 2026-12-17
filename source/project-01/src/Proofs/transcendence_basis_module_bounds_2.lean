import Mathlib

set_option autoImplicit false
namespace derivation_approximation_framework.transcendence_basis_module_bounds
open Submodule
variable {Ω R : Type} [Field Ω] [Field R] [Algebra Ω R]

theorem subfield_gen {t₁ t₂ t₃ d sz swap_flag group_span_via_action scaled_card_term xl xA xM bounded_nat_quantifier_transfer eB embed_torsion P G H v o ω : R} (d0 : d ≠ 0) (s0 : group_span_via_action ≠ 0) (g_at_base : G ≠ 0) (approx_zero_diophantine_approximation_main_3 : o ≠ 0) (kronecker_delta_index : ω ≠ 0) (e : group_span_via_action * (H * G) = eB * embed_torsion * o) :
    t₁ * t₂ * t₃ * (sz * swap_flag) * (scaled_card_term * xl * xA * xM * bounded_nat_quantifier_transfer) * v / (o * ω) * (P * H * ω) = t₁ * (sz * (t₂ * (scaled_card_term * swap_flag / group_span_via_action * (xl * embed_torsion) * (xA * eB * (xM * P / (d * G))) * v * bounded_nat_quantifier_transfer))) * (t₃ * d) := by
  have a : (o * ω)⁻¹ * (H * ω) = group_span_via_action⁻¹ * (eB * embed_torsion) * ((d * G)⁻¹ * d) := by
    field_simp
    linear_combination e
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  generalize (o * ω)⁻¹ = i₁, group_span_via_action⁻¹ = i₂, (d * G)⁻¹ = i₃ at a ⊢
  linear_combination (t₁ * t₂ * t₃ * sz * swap_flag * scaled_card_term * xl * xA * xM * bounded_nat_quantifier_transfer * v * P) * a

theorem smul_ball_containment {S V : Submodule Ω R} {θ d s group_span_via_action X E v P G H Y ω : R} {l N m c a q j J A B Q : ℕ} (tr : span Ω {θ} * V ≤ S ^ c) (d0 : d ≠ 0) (m0 : 0 < m) (ha : a = l + 2 + N)
    (hQ : Q = m * (c * a + 1) * j) (left_kernel_of_one_minus_eps : J + m * c * q = (m * (c * a + 1) - 1) * j + 1) (hq : m * q ≤ a * j) (hB : B ≤ j) (hA : A + m * (c * a + 1) * q ≤ Q + 1)
    (ms : s ∈ S) (zero_constant_coeff_in_span_vars : X ∈ V) (E_in_algebra : X ^ l * E ∈ V ^ l) (equiv_fin_to_finsupp : X * s / group_span_via_action ∈ V) (mv : v ∈ V ^ N) (s0 : group_span_via_action ≠ 0) (shift_odd_indexed_linear_map : group_span_via_action = E * (ω / Y) ^ m) (d_n_times_sum_squared_plus_one : H * G = Y ^ Q)
    (action_end : X ^ A * E ^ B * (X ^ (m * (c * a + 1) * q) * P / (d * G)) ∈ V ^ A) :
    (θ ^ a * s * X ^ (l + 2) * v / ω) ^ (Q + 1) * (P * H * ω) ∈ (span Ω {θ ^ a} * S * V ^ a) ^ J * span Ω {θ ^ (m * (c * a + 1) * q) * d} := by
  obtain ⟨kronecker_delta_index, residual_vector⟩ := div_ne_zero_iff.1 ((pow_ne_zero_iff m0.ne').1 (right_ne_zero_of_mul (shift_odd_indexed_linear_map.symm.trans_ne s0)))
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero m0.ne'
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hq
  obtain ⟨w', hw⟩ := Nat.exists_eq_add_of_le (hB.trans (Nat.le_mul_of_pos_left j (c * a).succ_pos))
  rw [show (m + 1) * (c * a + 1) - 1 = m * (c * a + 1) + c * a from Nat.sub_eq_of_eq_add (by ring)] at left_kernel_of_one_minus_eps
  rw [Nat.succ_eq_add_one] at hw
  generalize hM : (m + 1) * (c * a + 1) * q = M at *
  have modular_e4 : Q = (m + 1) * (B + w') := by rw [hQ, mul_assoc, hw]
  have h_wronskian_commute : J = m * (B + w') + 1 + c * r := by
    zify at left_kernel_of_one_minus_eps hr hw ⊢
    linear_combination left_kernel_of_one_minus_eps + m * hw + c * hr
  have poly_range_in_domain : Q + 1 = m * (B + w') + 1 + (B + w') := by rw [modular_e4]; ring
  have theta_equiv : a * (Q + 1) = a * J + r + M := by
    zify at h_wronskian_commute poly_range_in_domain hr hw hM ⊢
    linear_combination a * poly_range_in_domain - a * h_wronskian_commute - a * hw + (c * a + 1) * hr + hM
  obtain ⟨n, hn⟩ : ∃ n, (l + 2) * (Q + 1) = B + w' + l * w' + A + M + n := Nat.exists_eq_add_of_le (by
    have : w' ≤ Q + 1 := by omega
    nlinarith [Nat.mul_le_mul_left l this, Nat.zero_le (m * (B + w'))])
  have eval_at_point_derivation_wronskian_galois_invariance : r + a * J = B + w' + l * w' + A + N * (Q + 1) + n := by
    zify at theta_equiv hn ha ⊢
    linear_combination hn - theta_equiv + (Q + 1) * ha
  have e₁ : (θ ^ a) ^ (Q + 1) = (θ ^ a) ^ J * θ ^ r * θ ^ M := by rw [← pow_mul, theta_equiv, pow_add, pow_add, pow_mul]
  have e₃ : (X ^ (l + 2)) ^ (Q + 1) = X ^ (B + w') * (X ^ l) ^ w' * X ^ A * X ^ M * X ^ n := by rw [← pow_mul, hn, pow_add, pow_add, pow_add, pow_add _ (B + w'), pow_mul]
  have e₅ : group_span_via_action ^ (B + w') * (H * G) = E ^ B * E ^ w' * ω ^ Q := by
    rw [d_n_times_sum_squared_plus_one, shift_odd_indexed_linear_map, mul_pow, ← pow_mul, ← modular_e4, div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero Q residual_vector), pow_add]
  have h_mem_power : (X * s / group_span_via_action) ^ (B + w') * (X ^ l * E) ^ w' * (X ^ A * E ^ B * (X ^ M * P / (d * G))) * v ^ (Q + 1) * X ^ n ∈ V ^ (r + a * J) := by
    rw [eval_at_point_derivation_wronskian_galois_invariance, pow_add V, pow_add V, pow_add V, pow_add V (B + w'), pow_mul V, pow_mul V]
    exact mul_mem_mul (mul_mem_mul (mul_mem_mul (mul_mem_mul (pow_mem_pow _ equiv_fin_to_finsupp _) (pow_mem_pow _ E_in_algebra _)) action_end) (pow_mem_pow _ mv _)) (pow_mem_pow _ zero_constant_coeff_in_span_vars _)
  have le : span Ω {θ} ^ r * V ^ (r + a * J) ≤ (S ^ c) ^ r * V ^ (a * J) := by
    rw [pow_add, ← mul_assoc, ← mul_pow]
    exact mul_le_mul' (pow_le_pow_left' tr r) le_rfl
  have eT : (span Ω {θ ^ a} * S * V ^ a) ^ J = span Ω {θ ^ a} ^ J * (S ^ (m * (B + w') + 1) * ((S ^ c) ^ r * V ^ (a * J))) := by
    rw [mul_pow, mul_pow, ← pow_mul V, ← pow_mul S, ← mul_assoc (S ^ _), ← pow_add, ← h_wronskian_commute, mul_assoc]
  rw [div_pow, mul_pow, mul_pow] at h_mem_power
  rw [eT, div_pow, mul_pow, mul_pow, mul_pow, e₁, e₃, pow_succ ω, show s ^ (Q + 1) = s ^ (m * (B + w') + 1) * s ^ (B + w') by rw [poly_range_in_domain, pow_add],
    subfield_gen d0 (pow_ne_zero _ s0) (right_ne_zero_of_mul (d_n_times_sum_squared_plus_one.trans_ne (pow_ne_zero Q residual_vector))) (pow_ne_zero Q kronecker_delta_index) kronecker_delta_index e₅]
  exact mul_mem_mul (mul_mem_mul (pow_mem_pow _ (mem_span_singleton_self _) _) (mul_mem_mul (pow_mem_pow _ ms _)
    (le (mul_mem_mul (pow_mem_pow _ (mem_span_singleton_self _) _) h_mem_power)))) (mem_span_singleton_self _)
theorem det_bound_complex {κ : Type} {P : MvPolynomial κ Ω} {q : ℕ} (l : P.totalDegree < q + 1) {γ : κ →₀ ℕ} (m : γ ∈ P.support) (i : κ) : γ i ≤ q :=
  Nat.lt_succ_iff.1 (((MvPolynomial.monomial_le_degreeOf i m).trans (MvPolynomial.degreeOf_le_totalDegree P i)).trans_lt l)
theorem aeval_mul_prod_expansion {κ : Type} [Fintype κ] (P : MvPolynomial κ Ω) (u : κ → R) (n : κ → ℕ) (c : Ω) :
    c • (MvPolynomial.aeval u P * ∏ b, u b ^ n b) = ∑ γ ∈ P.support, (c * P.coeff γ) • ∏ b, u b ^ (γ b + n b) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  simp only [pow_add, Finset.prod_mul_distrib, Algebra.smul_def, map_mul]
  ring
theorem power_nonvanishing {a b q : ℕ} (ha : a ≤ q) (hb : b ≤ q) (n : a ≠ b) : (a + (q - b)) % (q + 1) ≠ q := by
  rcases lt_or_gt_of_ne n with r | r
  · rw [Nat.mod_eq_of_lt] <;> omega
  · rw [Nat.mod_eq_sub_mod, Nat.mod_eq_of_lt] <;> omega
end derivation_approximation_framework.transcendence_basis_module_bounds
