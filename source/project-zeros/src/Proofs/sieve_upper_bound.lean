module
public import Mathlib

@[expose] public section

open scoped BigOperators
namespace additive_combinatorics_sieve.Field.field_galois_approximation.sieve_upper_bound

theorem sieve_upper_bound_2 {k c : ℕ} (hc : 1 ≤ c) (hk : 0 < k) {Ps : Finset Nat.Primes} {sh : Nat.Primes → ℝ}
    {r n E hi : Fin k → ℝ} {s : Fin k → Nat.Primes → ℝ} {f : Nat.Primes → ℝ}
    {infinite_place_coefficient_data a m ℓ β T η K z lq d ce supported_by_K_only derivative_extension_analytic derivation_basis_derivation_wronskian_galois_invariance lam_eq X Y : ℝ}
    (hℓ : 2 ≤ ℓ) (h_p_adic_exp : ℓ ≤ m) (hκ : m / ℓ ^ c ≤ infinite_place_coefficient_data) (ha : 0 < a) (hβ : 0 < β) (inductive_bound : β ≤ a)
    (h_applied_8 : m ≤ T) (hr : ∀ α, 1 / 2 ≤ r α ∧ r α ≤ 2) (hn : ∀ α, 0 ≤ n α ∧ n α ≤ 2 * m)
    (hnr : ∑ α, r α * n α ≤ 4 * (∑ α, r α) * infinite_place_coefficient_data + k * ℓ ^ c)
    (hE : ∀ α, 0 ≤ E α ∧ E α ≤ c * a / m) (hhi : ∀ α, 0 ≤ hi α ∧ hi α ≤ c * a / m)
    (hs : ∀ α Q, 0 ≤ s α Q ∧ s α Q ≤ 2 * m * a / ((Q : ℕ) : ℝ)) (h_approx_cond_14 : ∀ Q, 0 ≤ sh Q ∧ sh Q ≤ 1)
    (hη : 0 ≤ η) (h_mem_adjoin : η * m ≤ 1) (hK : 0 ≤ K) (k_eta_bound_2 : K * η ≤ 2 * ℓ) (norm_nonneg_z : 0 ≤ z) (obtain_decomp : z ≤ m * ℓ ^ 3)
    (hd : 1 ≤ d) (h_log_pos_6 : 0 ≤ lq) (hlq : lq ≤ 2 * ℓ) (hce : 0 ≤ ce) (spec_map_comp_eq : 0 ≤ supported_by_K_only) (supported_by_k_3 : supported_by_K_only ≤ ℓ)
    (h_lambda_nonneg : 0 ≤ lam_eq) (h_mem_cast : lam_eq ≤ m * ℓ ^ 2)
    (hS0 : ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) ≤ 2 * T)
    (hS1 : ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ) ≤ 2 * ℓ + 2)
    (hDA : derivative_extension_analytic ≤ ∑ α, r α * a * (lam_eq + (n α + 1) * lq / d + (2 * ce + 3) * ℓ) + k * a * ℓ ^ c)
    (h_intro_var2 : derivation_basis_derivation_wronskian_galois_invariance ≤ k * a * ℓ ^ c)
    (v_le_bound_expr : (∑ α, r α) * infinite_place_coefficient_data * a * ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) * f Q -
        ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) * (∑ α, (4 * n α * E α / ((Q : ℕ) : ℝ) +
          β / T * Real.log (r α * a / β) + 4 * η * s α Q * (K * η)) +
          (k : ℝ) * (2 * ℓ ^ c + 100) * a / ((Q : ℕ) : ℝ)) ≤
      derivative_extension_analytic + derivation_basis_derivation_wronskian_galois_invariance - (1 - η) * lam_eq * ∑ α, (r α * a - hi α) +
        ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) * ∑ α, (3 * β / T +
          10 ^ 4 * supported_by_K_only ^ 2 * (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) * Real.sqrt z + 3 * η * s α Q +
          ce * (2 * m) * ℓ * hi α / ((Q : ℕ) : ℝ)) +
        (k : ℝ) * (10 ^ 4 * supported_by_K_only ^ 2 * (m ^ 2)⁻¹ * (2 * a) * Real.sqrt z * lam_eq + 2 * a + 10 * β))
    (hX : X ≤ ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) * f Q + Y) (hY : Y ≤ 200 * c * ℓ / m) :
    X ≤ 4 * lq / d + 10 ^ 7 * (c + ce + 1) ^ 2 * ℓ ^ (2 * c + 8) / m := by
  have hm : 2 ≤ m := hℓ.trans h_p_adic_exp
  have hm0 : 0 < m := by linarith only [hm]
  have hm' : m ≠ 0 := hm0.ne'
  have valuation_subring_integral : 0 < T := by linarith only [hm, h_applied_8]
  have hT' : T ≠ 0 := valuation_subring_integral.ne'
  have nonneg_l : 0 < ℓ := by linarith only [hℓ]
  have ell_nonneg : 0 ≤ ℓ := nonneg_l.le
  have h_one_le_l_3 : (1 : ℝ) ≤ ℓ := by linarith only [hℓ]
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have h_k_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hQ : ∀ Q : Nat.Primes, 0 < ((Q : ℕ) : ℝ) := fun Q => by exact_mod_cast Q.2.pos
  have h_log_eq : ∀ Q : Nat.Primes, 0 ≤ Real.log ((Q : ℕ) : ℝ) := fun Q =>
    Real.log_nonneg (by exact_mod_cast Q.2.one_lt.le)
  have hw : ∀ Q : Nat.Primes, 0 ≤ sh Q * Real.log ((Q : ℕ) : ℝ) := fun Q =>
    mul_nonneg (h_approx_cond_14 Q).1 (h_log_eq Q)
  have house_pow_le_pow_house : ℓ ^ (2 * c + 8) = (ℓ ^ c) ^ 2 * ℓ ^ 8 := by rw [pow_add, pow_mul']
  rw [house_pow_le_pow_house]
  set u := ℓ ^ c with hu
  have hu2 : ℓ ≤ u := by rw [hu]; exact le_self_pow₀ h_one_le_l_3 (by omega)
  have hu0 : 0 < u := by linarith only [hu2, hℓ]
  have hu1 : 1 ≤ u := by linarith only [hu2, hℓ]
  have hsr : (k : ℝ) / 2 ≤ ∑ α, r α := by
    calc (k : ℝ) / 2 = ∑ _α : Fin k, (1 / 2 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun α _ => (hr α).1
  have h_sum_le_twice : ∑ α, r α ≤ 2 * k := by
    calc ∑ α, r α ≤ ∑ _α : Fin k, (2 : ℝ) := Finset.sum_le_sum fun α _ => (hr α).2
      _ = 2 * k := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have h_ratio_nonneg : 0 ≤ ∑ α, hi α := Finset.sum_nonneg fun α _ => (hhi α).1
  have one_le_hi_2 : ∑ α, hi α ≤ k * (c * a / m) := by
    calc ∑ α, hi α ≤ ∑ _α : Fin k, (c * a / m : ℝ) := Finset.sum_le_sum fun α _ => (hhi α).2
      _ = k * (c * a / m) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_sum_scaled_lambda : ∑ α, r α * a * (lam_eq + (n α + 1) * lq / d + (2 * ce + 3) * ℓ) =
      a * lam_eq * ∑ α, r α + a * (lq / d) * ∑ α, r α * n α + a * (lq / d) * ∑ α, r α +
        a * (2 * ce + 3) * ℓ * ∑ α, r α := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => by ring
  have h_sum_distrib : ∑ α, (r α * a - hi α) = (∑ α, r α) * a - ∑ α, hi α := by
    rw [Finset.sum_sub_distrib, Finset.sum_mul]
  set diophantine_approximation_data_diophantine_homogeneous_fraction := ∑ α, r α with map_r_eq_s
  set def_r_sum := ∑ α, r α * n α with sum_def_proof
  set h_sum_def_3 := ∑ α, hi α with h_sum_def
  set Sf := ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) * f Q with s_f_def
  have h_sum_pos : 0 < diophantine_approximation_data_diophantine_homogeneous_fraction := by linarith only [hsr, h_k_pos]
  have h_nonneg_expression : 0 < infinite_place_coefficient_data := lt_of_lt_of_le (div_pos hm0 hu0) hκ
  have h_poly_coeff_nonneg : 0 < diophantine_approximation_data_diophantine_homogeneous_fraction * infinite_place_coefficient_data * a := mul_pos (mul_pos h_sum_pos h_nonneg_expression) ha
  have hka : (k : ℝ) * a * m ≤ 2 * u * (diophantine_approximation_data_diophantine_homogeneous_fraction * infinite_place_coefficient_data * a) := by
    have h1 : m ≤ u * infinite_place_coefficient_data := by rw [div_le_iff₀ hu0] at hκ; linarith only [hκ]
    have e1 := mul_le_mul_of_nonneg_left h1 h_k_pos.le
    have e2 := mul_le_mul_of_nonneg_right (by linarith only [hsr] : (k : ℝ) ≤ 2 * diophantine_approximation_data_diophantine_homogeneous_fraction)
      (mul_pos hu0 h_nonneg_expression).le
    have eval_rename_sum_inr_eq_aeval_map : (k : ℝ) * m ≤ 2 * diophantine_approximation_data_diophantine_homogeneous_fraction * (u * infinite_place_coefficient_data) := by linarith only [e1, e2]
    have bounded_rational_projection_from_linear_map := mul_le_mul_of_nonneg_right eval_rename_sum_inr_eq_aeval_map ha.le
    linarith only [bounded_rational_projection_from_linear_map]
  have hα : ∀ α (Q : Nat.Primes), 4 * n α * E α / ((Q : ℕ) : ℝ) + β / T * Real.log (r α * a / β) +
      4 * η * s α Q * (K * η) ≤ a * (8 * c + 16 * ℓ) / ((Q : ℕ) : ℝ) + 2 * a / T := by
    intro α Q
    have hq := hQ Q
    have hq' := hq.ne'
    obtain ⟨quadratic_form_real_part_nonnegativity, hn1⟩ := hn α
    obtain ⟨h_e_eq_zero, fourier_parity⟩ := hE α
    obtain ⟨hs0, hs1⟩ := hs α Q
    obtain ⟨hr1, norm_inv_two_real_le_one⟩ := hr α
    have t1 : 4 * n α * E α ≤ 8 * c * a := by
      have h := mul_le_mul hn1 fourier_parity h_e_eq_zero (by linarith only [hm0])
      have e : 2 * m * (c * a / m) = 2 * c * a := by field_simp
      linarith only [h, e]
    have nz_witness : 4 * n α * E α / ((Q : ℕ) : ℝ) ≤ 8 * c * a / ((Q : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right t1 hq.le
    have t2 : β / T * Real.log (r α * a / β) ≤ 2 * a / T := by
      have hr0 : 0 < r α := by linarith only [hr1]
      have hx : 0 < r α * a / β := div_pos (mul_pos hr0 ha) hβ
      have hl : Real.log (r α * a / β) ≤ r α * a / β := by
        have := Real.log_le_sub_one_of_pos hx; linarith only [this]
      have h := mul_le_mul_of_nonneg_left hl (div_nonneg hβ.le valuation_subring_integral.le)
      have e : β / T * (r α * a / β) = r α * a / T := by field_simp
      have e2 : r α * a / T ≤ 2 * a / T :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right norm_inv_two_real_le_one ha.le) valuation_subring_integral.le
      linarith only [h, e, e2]
    have bound_on_bind_one_pow_lie_lattice_entry_bounds : 4 * η * s α Q * (K * η) ≤ 16 * ℓ * a / ((Q : ℕ) : ℝ) := by
      have h_eta_pos_3 : 0 ≤ 4 * η := by linarith only [hη]
      have hb : 0 ≤ 4 * η * (2 * m * a / ((Q : ℕ) : ℝ)) :=
        mul_nonneg h_eta_pos_3 (div_nonneg (by have := mul_pos hm0 ha; linarith only [this]) hq.le)
      have h1 : 4 * η * s α Q * (K * η) ≤ 4 * η * (2 * m * a / ((Q : ℕ) : ℝ)) * (2 * ℓ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hs1 h_eta_pos_3) k_eta_bound_2 (mul_nonneg hK hη) hb
      have e : 4 * η * (2 * m * a / ((Q : ℕ) : ℝ)) * (2 * ℓ) = 16 * ℓ * a / ((Q : ℕ) : ℝ) * (η * m) := by
        field_simp; ring
      have h2 : 16 * ℓ * a / ((Q : ℕ) : ℝ) * (η * m) ≤ 16 * ℓ * a / ((Q : ℕ) : ℝ) :=
        mul_le_of_le_one_right (div_nonneg (by have := mul_pos nonneg_l ha; linarith only [this]) hq.le) h_mem_adjoin
      linarith only [h1, e, h2]
    have eval_rename_sum_inr_eq_aeval_map : a * (8 * c + 16 * ℓ) / ((Q : ℕ) : ℝ) = 8 * c * a / ((Q : ℕ) : ℝ) + 16 * ℓ * a / ((Q : ℕ) : ℝ) := by
      ring
    linarith only [nz_witness, t2, bound_on_bind_one_pow_lie_lattice_entry_bounds, eval_rename_sum_inr_eq_aeval_map]
  have h_intro_10 : ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) * (∑ α, (4 * n α * E α / ((Q : ℕ) : ℝ) +
          β / T * Real.log (r α * a / β) + 4 * η * s α Q * (K * η)) +
          (k : ℝ) * (2 * u + 100) * a / ((Q : ℕ) : ℝ)) ≤
      k * a * (8 * c + 16 * ℓ + 2 * u + 100) * (2 * ℓ + 2) + 4 * k * a := by
    have hper : ∀ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) * (∑ α, (4 * n α * E α / ((Q : ℕ) : ℝ) +
          β / T * Real.log (r α * a / β) + 4 * η * s α Q * (K * η)) +
          (k : ℝ) * (2 * u + 100) * a / ((Q : ℕ) : ℝ)) ≤
        k * a * (8 * c + 16 * ℓ + 2 * u + 100) * (sh Q * Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ)) +
          2 * k * a / T * (sh Q * Real.log ((Q : ℕ) : ℝ)) := by
      intro Q _
      have hsum := Finset.sum_le_sum (fun α (_ : α ∈ Finset.univ) => hα α Q)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      refine le_trans (mul_le_mul_of_nonneg_left (c := (k : ℝ) * (a * (8 * c + 16 * ℓ) / ((Q : ℕ) : ℝ) +
        2 * a / T) + (k : ℝ) * (2 * u + 100) * a / ((Q : ℕ) : ℝ)) ?_ (hw Q)) (le_of_eq ?_)
      · linarith only [hsum]
      · ring
    calc _ ≤ ∑ Q ∈ Ps, (k * a * (8 * c + 16 * ℓ + 2 * u + 100) *
            (sh Q * Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ)) +
          2 * k * a / T * (sh Q * Real.log ((Q : ℕ) : ℝ))) := Finset.sum_le_sum hper
      _ = k * a * (8 * c + 16 * ℓ + 2 * u + 100) *
            ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ) +
          2 * k * a / T * ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ k * a * (8 * c + 16 * ℓ + 2 * u + 100) * (2 * ℓ + 2) + 2 * k * a / T * (2 * T) := by
        have h_bounding_nonzero : 0 ≤ (k : ℝ) * a := (mul_pos h_k_pos ha).le
        have hC : 0 ≤ (k : ℝ) * a * (8 * c + 16 * ℓ + 2 * u + 100) :=
          mul_nonneg h_bounding_nonzero (by linarith only [hc0, nonneg_l, hu0])
        exact add_le_add (mul_le_mul_of_nonneg_left hS1 hC)
          (mul_le_mul_of_nonneg_left hS0 (div_nonneg (by linarith only [h_bounding_nonzero]) valuation_subring_integral.le))
      _ = _ := by field_simp <;> ring
  have hsq : Real.sqrt z ≤ m * ℓ ^ 2 := by
    have h4 : 4 ≤ m * ℓ := by nlinarith only [hm, hℓ]
    have e : 0 ≤ m * ℓ ^ 3 * (m * ℓ - 1) :=
      mul_nonneg (mul_nonneg hm0.le (pow_nonneg ell_nonneg 3)) (by linarith only [h4])
    have h : z ≤ (m * ℓ ^ 2) ^ 2 := by nlinarith only [obtain_decomp, e]
    calc Real.sqrt z ≤ Real.sqrt ((m * ℓ ^ 2) ^ 2) := Real.sqrt_le_sqrt h
      _ = m * ℓ ^ 2 := Real.sqrt_sq (mul_pos hm0 (pow_pos nonneg_l 2)).le
  have h_final_bound_2 : supported_by_K_only ^ 2 ≤ ℓ ^ 2 := pow_le_pow_left₀ spec_map_comp_eq supported_by_k_3 2
  have hB0 : 0 ≤ 2 * 10 ^ 4 * ℓ ^ 4 + 6 + 2 * c * ce * ℓ := by
    have h1 := mul_nonneg (mul_nonneg hc0 hce) ell_nonneg
    have h2 := pow_nonneg ell_nonneg 4
    linarith only [h1, h2]
  have hβ' : ∀ α (Q : Nat.Primes), 3 * β / T +
      10 ^ 4 * supported_by_K_only ^ 2 * (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) * Real.sqrt z + 3 * η * s α Q +
      ce * (2 * m) * ℓ * hi α / ((Q : ℕ) : ℝ) ≤
      3 * β / T + a * (2 * 10 ^ 4 * ℓ ^ 4 + 6 + 2 * c * ce * ℓ) / ((Q : ℕ) : ℝ) := by
    intro α Q
    have hq := hQ Q
    have hq' := hq.ne'
    obtain ⟨hs0, hs1⟩ := hs α Q
    obtain ⟨h_pair_4, hhi_result⟩ := hhi α
    have log_height_nonneg : 0 ≤ (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) :=
      mul_nonneg (inv_nonneg.2 (sq_nonneg m))
        (div_nonneg (by have := mul_pos hm0 ha; linarith only [this]) hq.le)
    have t1 : 10 ^ 4 * supported_by_K_only ^ 2 * (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) * Real.sqrt z ≤
        2 * 10 ^ 4 * ℓ ^ 4 * a / ((Q : ℕ) : ℝ) := by
      have h1 : 10 ^ 4 * supported_by_K_only ^ 2 * ((m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ))) * Real.sqrt z ≤
          10 ^ 4 * ℓ ^ 2 * ((m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ))) * (m * ℓ ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [h_final_bound_2]) log_height_nonneg) hsq (Real.sqrt_nonneg z)
          (mul_nonneg (by positivity) log_height_nonneg)
      have e : 10 ^ 4 * ℓ ^ 2 * ((m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ))) * (m * ℓ ^ 2) =
          2 * 10 ^ 4 * ℓ ^ 4 * a / ((Q : ℕ) : ℝ) := by field_simp <;> ring
      calc _ = 10 ^ 4 * supported_by_K_only ^ 2 * ((m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ))) * Real.sqrt z := by ring
        _ ≤ _ := h1
        _ = _ := e
    have t2 : 3 * η * s α Q ≤ 6 * a / ((Q : ℕ) : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hs1 (by linarith only [hη] : (0 : ℝ) ≤ 3 * η)
      have e : 3 * η * (2 * m * a / ((Q : ℕ) : ℝ)) = 6 * a / ((Q : ℕ) : ℝ) * (η * m) := by ring
      have h2 : 6 * a / ((Q : ℕ) : ℝ) * (η * m) ≤ 6 * a / ((Q : ℕ) : ℝ) :=
        mul_le_of_le_one_right (div_nonneg (by linarith only [ha]) hq.le) h_mem_adjoin
      linarith only [h, e, h2]
    have bound_on_bind_one_pow_lie_lattice_entry_bounds : ce * (2 * m) * ℓ * hi α / ((Q : ℕ) : ℝ) ≤ 2 * c * ce * ℓ * a / ((Q : ℕ) : ℝ) := by
      have h0 : 0 ≤ ce * (2 * m) * ℓ := mul_nonneg (mul_nonneg hce (by linarith only [hm0])) ell_nonneg
      have h := mul_le_mul_of_nonneg_left hhi_result h0
      have e : ce * (2 * m) * ℓ * (c * a / m) = 2 * c * ce * ℓ * a := by field_simp <;> ring
      exact div_le_div_of_nonneg_right (by linarith only [h, e]) hq.le
    have eval_rename_sum_inr_eq_aeval_map : a * (2 * 10 ^ 4 * ℓ ^ 4 + 6 + 2 * c * ce * ℓ) / ((Q : ℕ) : ℝ) =
        2 * 10 ^ 4 * ℓ ^ 4 * a / ((Q : ℕ) : ℝ) + 6 * a / ((Q : ℕ) : ℝ) +
          2 * c * ce * ℓ * a / ((Q : ℕ) : ℝ) := by ring
    linarith only [t1, t2, bound_on_bind_one_pow_lie_lattice_entry_bounds, eval_rename_sum_inr_eq_aeval_map]
  have intro_hypothesis_7 : ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) * ∑ α, (3 * β / T +
          10 ^ 4 * supported_by_K_only ^ 2 * (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) * Real.sqrt z + 3 * η * s α Q +
          ce * (2 * m) * ℓ * hi α / ((Q : ℕ) : ℝ)) ≤
      6 * k * β + k * a * (2 * 10 ^ 4 * ℓ ^ 4 + 6 + 2 * c * ce * ℓ) * (2 * ℓ + 2) := by
    have hper : ∀ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) * ∑ α, (3 * β / T +
          10 ^ 4 * supported_by_K_only ^ 2 * (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) * Real.sqrt z + 3 * η * s α Q +
          ce * (2 * m) * ℓ * hi α / ((Q : ℕ) : ℝ)) ≤
        3 * k * β / T * (sh Q * Real.log ((Q : ℕ) : ℝ)) +
          k * a * (2 * 10 ^ 4 * ℓ ^ 4 + 6 + 2 * c * ce * ℓ) *
            (sh Q * Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ)) := by
      intro Q _
      have hsum := Finset.sum_le_sum (fun α (_ : α ∈ Finset.univ) => hβ' α Q)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      refine le_trans (mul_le_mul_of_nonneg_left hsum (hw Q)) (le_of_eq ?_)
      ring
    calc _ ≤ ∑ Q ∈ Ps, (3 * k * β / T * (sh Q * Real.log ((Q : ℕ) : ℝ)) +
          k * a * (2 * 10 ^ 4 * ℓ ^ 4 + 6 + 2 * c * ce * ℓ) *
            (sh Q * Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ))) := Finset.sum_le_sum hper
      _ = 3 * k * β / T * ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) +
          k * a * (2 * 10 ^ 4 * ℓ ^ 4 + 6 + 2 * c * ce * ℓ) *
            ∑ Q ∈ Ps, sh Q * Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 3 * k * β / T * (2 * T) + k * a * (2 * 10 ^ 4 * ℓ ^ 4 + 6 + 2 * c * ce * ℓ) * (2 * ℓ + 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hS0
            (div_nonneg (by have := mul_pos h_k_pos hβ; linarith only [this]) valuation_subring_integral.le))
          (mul_le_mul_of_nonneg_left hS1 (mul_nonneg (mul_pos h_k_pos ha).le hB0))
      _ = _ := by field_simp <;> ring
  have finite_pow_swap : (k : ℝ) * (10 ^ 4 * supported_by_K_only ^ 2 * (m ^ 2)⁻¹ * (2 * a) * Real.sqrt z * lam_eq + 2 * a + 10 * β) ≤
      k * a * (2 * 10 ^ 4 * ℓ ^ 6 + 12) := by
    have h_z_nonneg : 0 ≤ (m ^ 2)⁻¹ * (2 * a) := mul_nonneg (inv_nonneg.2 (sq_nonneg m)) (by linarith only [ha])
    have h1 : 10 ^ 4 * supported_by_K_only ^ 2 * ((m ^ 2)⁻¹ * (2 * a)) * Real.sqrt z ≤
        10 ^ 4 * ℓ ^ 2 * ((m ^ 2)⁻¹ * (2 * a)) * (m * ℓ ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [h_final_bound_2]) h_z_nonneg) hsq (Real.sqrt_nonneg z)
        (mul_nonneg (by positivity) h_z_nonneg)
    have h2 := mul_le_mul h1 h_mem_cast h_lambda_nonneg
      (mul_nonneg (mul_nonneg (by positivity) h_z_nonneg) (mul_nonneg hm0.le (sq_nonneg ℓ)))
    have e : 10 ^ 4 * ℓ ^ 2 * ((m ^ 2)⁻¹ * (2 * a)) * (m * ℓ ^ 2) * (m * ℓ ^ 2) = 2 * 10 ^ 4 * a * ℓ ^ 6 := by
      field_simp <;> ring
    have e2 : 10 ^ 4 * supported_by_K_only ^ 2 * (m ^ 2)⁻¹ * (2 * a) * Real.sqrt z * lam_eq =
        10 ^ 4 * supported_by_K_only ^ 2 * ((m ^ 2)⁻¹ * (2 * a)) * Real.sqrt z * lam_eq := by ring
    have h3 : 10 ^ 4 * supported_by_K_only ^ 2 * (m ^ 2)⁻¹ * (2 * a) * Real.sqrt z * lam_eq + 2 * a + 10 * β ≤
        a * (2 * 10 ^ 4 * ℓ ^ 6 + 12) := by linarith only [h2, e, e2, inductive_bound]
    have := mul_le_mul_of_nonneg_left h3 h_k_pos.le
    linarith only [this]
  have house_degree_bound : derivative_extension_analytic + derivation_basis_derivation_wronskian_galois_invariance - (1 - η) * lam_eq * ∑ α, (r α * a - hi α) ≤
      4 * (diophantine_approximation_data_diophantine_homogeneous_fraction * infinite_place_coefficient_data * a) * (lq / d) +
        k * a * (2 * ℓ ^ 2 + c * ℓ ^ 2 + 2 * ℓ * (u + 2) + 2 * (2 * ce + 3) * ℓ + 2 * u) := by
    rw [h_sum_distrib]
    have h_eta_in_index : η * lam_eq ≤ ℓ ^ 2 := by
      have h := mul_le_mul_of_nonneg_left h_mem_cast hη
      have h2 := mul_le_mul_of_nonneg_right h_mem_adjoin (sq_nonneg ℓ)
      linarith only [h, h2]
    have h_fraction_bound : a * diophantine_approximation_data_diophantine_homogeneous_fraction ≤ 2 * k * a := by
      have := mul_le_mul_of_nonneg_left h_sum_le_twice ha.le; linarith only [this]
    have i_two_ge_one : η * lam_eq * (a * diophantine_approximation_data_diophantine_homogeneous_fraction) ≤ ℓ ^ 2 * (2 * k * a) :=
      mul_le_mul h_eta_in_index h_fraction_bound (mul_nonneg ha.le h_sum_pos.le) (sq_nonneg ℓ)
    have alpha_plus_three_le_two_pow_i_two : (1 - η) * lam_eq * h_sum_def_3 ≤ k * c * a * ℓ ^ 2 := by
      have h := mul_le_mul h_mem_cast one_le_hi_2 h_ratio_nonneg (mul_nonneg hm0.le (sq_nonneg ℓ))
      have e : m * ℓ ^ 2 * (k * (c * a / m)) = k * c * a * ℓ ^ 2 := by field_simp <;> ring
      have h3 : 0 ≤ η * (lam_eq * h_sum_def_3) := mul_nonneg hη (mul_nonneg h_lambda_nonneg h_ratio_nonneg)
      linarith only [h, e, h3]
    have hqd0 : 0 ≤ lq / d := div_nonneg h_log_pos_6 (by linarith only [hd])
    have h_fourth_component : lq / d ≤ 2 * ℓ := (div_le_self h_log_pos_6 hd).trans hlq
    have index_type_d_lower_bound_one : a * (lq / d) * def_r_sum + a * (lq / d) * diophantine_approximation_data_diophantine_homogeneous_fraction ≤
        4 * (diophantine_approximation_data_diophantine_homogeneous_fraction * infinite_place_coefficient_data * a) * (lq / d) + 2 * ℓ * (k * a * (u + 2)) := by
      have h0 : 0 ≤ a * (lq / d) := mul_nonneg ha.le hqd0
      have hs' : def_r_sum + diophantine_approximation_data_diophantine_homogeneous_fraction ≤ 4 * diophantine_approximation_data_diophantine_homogeneous_fraction * infinite_place_coefficient_data + k * u + 2 * k := by linarith only [hnr, h_sum_le_twice]
      have h := mul_le_mul_of_nonneg_left hs' h0
      have h2 : lq / d * (k * a * (u + 2)) ≤ 2 * ℓ * (k * a * (u + 2)) :=
        mul_le_mul_of_nonneg_right h_fourth_component (mul_nonneg (mul_pos h_k_pos ha).le (by linarith only [hu0]))
      linarith only [h, h2]
    have k_times_index_type_d_bounded_by : a * (2 * ce + 3) * ℓ * diophantine_approximation_data_diophantine_homogeneous_fraction ≤ a * (2 * ce + 3) * ℓ * (2 * k) :=
      mul_le_mul_of_nonneg_left h_sum_le_twice (mul_nonneg (mul_nonneg ha.le (by linarith only [hce])) ell_nonneg)
    linarith only [hDA, h_sum_scaled_lambda, h_intro_var2, i_two_ge_one, alpha_plus_three_le_two_pow_i_two, index_type_d_lower_bound_one, k_times_index_type_d_bounded_by]
  have spectrum_map_comp : 1 ≤ (c : ℝ) + ce + 1 := by linarith only [hc0, hce]
  obtain ⟨galois_ring_of_integers, implication_chain⟩ : ∃ galois_ring_of_integers : ℝ, galois_ring_of_integers = ((c : ℝ) + ce + 1) ^ 2 := ⟨_, rfl⟩
  rw [← implication_chain]
  have intro_hypothesis_4 : (c : ℝ) + ce + 1 ≤ galois_ring_of_integers := by rw [implication_chain]; nlinarith only [spectrum_map_comp]
  have c_le_galois_ring : (c : ℝ) ≤ galois_ring_of_integers := by linarith only [intro_hypothesis_4, hce]
  have ce_le_galois_ring : ce ≤ galois_ring_of_integers := by linarith only [intro_hypothesis_4, hc0]
  have one_le_galois_ring : (1 : ℝ) ≤ galois_ring_of_integers := by linarith only [intro_hypothesis_4, hc0, hce]
  have h_c_mul_bound : (c : ℝ) * ce ≤ galois_ring_of_integers := by
    rw [implication_chain, sq]
    exact mul_le_mul (by linarith only [hce]) (by linarith only [hc0]) hce (by linarith only [spectrum_map_comp])
  have p1 : ℓ ≤ ℓ ^ 6 := le_self_pow₀ h_one_le_l_3 (by norm_num)
  have p2 : ℓ ^ 2 ≤ ℓ ^ 6 := pow_le_pow_right₀ h_one_le_l_3 (by norm_num)
  have pow_four_le_two_pow : ℓ ^ 4 ≤ ℓ ^ 6 := pow_le_pow_right₀ h_one_le_l_3 (by norm_num)
  have primrec2_const_second : ℓ ^ 5 ≤ ℓ ^ 6 := pow_le_pow_right₀ h_one_le_l_3 (by norm_num)
  have p0 : 1 ≤ ℓ ^ 6 := one_le_pow₀ h_one_le_l_3
  have key : ∀ x y w : ℝ, 0 ≤ x → x ≤ galois_ring_of_integers → 0 ≤ y → y ≤ u → 0 ≤ w → w ≤ ℓ ^ 6 →
      0 ≤ x * y * w ∧ x * y * w ≤ galois_ring_of_integers * u * ℓ ^ 6 := fun x y w hx hX hy hY hw' hW =>
    ⟨mul_nonneg (mul_nonneg hx hy) hw',
      mul_le_mul (mul_le_mul hX hY hy (by linarith only [one_le_galois_ring])) hW hw'
        (mul_nonneg (by linarith only [one_le_galois_ring]) hu0.le)⟩
  have choice_q_H_pi_bound := pow_nonneg ell_nonneg 2
  obtain ⟨commutator_e_d, proportional_forms⟩ := key 1 1 1 zero_le_one one_le_galois_ring zero_le_one hu1 zero_le_one p0
  obtain ⟨h_key_lower_bound, h_key_result_2⟩ := key c 1 1 hc0 c_le_galois_ring zero_le_one hu1 zero_le_one p0
  obtain ⟨h_key_4, h_key_result_12⟩ := key ce 1 ℓ hce ce_le_galois_ring zero_le_one hu1 ell_nonneg p1
  obtain ⟨key_bound_2, h_key_result_10⟩ := key c 1 ℓ hc0 c_le_galois_ring zero_le_one hu1 ell_nonneg p1
  obtain ⟨h_key_result_18, h_key_result_5⟩ := key 1 1 ℓ zero_le_one one_le_galois_ring zero_le_one hu1 ell_nonneg p1
  obtain ⟨h_key_result_11, h_key_result_22⟩ := key 1 1 (ℓ ^ 2) zero_le_one one_le_galois_ring zero_le_one hu1 choice_q_H_pi_bound p2
  obtain ⟨h_key_result_16, key_bound_3⟩ := key 1 u ℓ zero_le_one one_le_galois_ring hu0.le le_rfl ell_nonneg p1
  obtain ⟨h_key_result_17, h_key_result_15⟩ := key 1 u 1 zero_le_one one_le_galois_ring hu0.le le_rfl zero_le_one p0
  obtain ⟨key_lower_bound, key_result_5⟩ := key 1 1 (ℓ ^ 4) zero_le_one one_le_galois_ring zero_le_one hu1 (pow_nonneg ell_nonneg 4) pow_four_le_two_pow
  obtain ⟨h_key_result_13, h_key_result⟩ := key 1 1 (ℓ ^ 5) zero_le_one one_le_galois_ring zero_le_one hu1 (pow_nonneg ell_nonneg 5) primrec2_const_second
  obtain ⟨h_key_result_21, key_bound_result⟩ := key 1 1 (ℓ ^ 6) zero_le_one one_le_galois_ring zero_le_one hu1 (pow_nonneg ell_nonneg 6) le_rfl
  obtain ⟨key_result_2, h_7⟩ := key (c * ce) 1 (ℓ ^ 2) (mul_nonneg hc0 hce) h_c_mul_bound zero_le_one hu1 choice_q_H_pi_bound p2
  obtain ⟨h_key_result_9, h_key_result_4⟩ := key (c * ce) 1 ℓ (mul_nonneg hc0 hce) h_c_mul_bound zero_le_one hu1 ell_nonneg p1
  obtain ⟨h_key_pair, key_result⟩ := key c 1 (ℓ ^ 2) hc0 c_le_galois_ring zero_le_one hu1 choice_q_H_pi_bound p2
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (8 * c + 16 * ℓ + 2 * u + 100) * (2 * ℓ + 2) + 4 +
      (6 + (2 * 10 ^ 4 * ℓ ^ 4 + 6 + 2 * c * ce * ℓ) * (2 * ℓ + 2)) + (2 * 10 ^ 4 * ℓ ^ 6 + 12) +
      (2 * ℓ ^ 2 + c * ℓ ^ 2 + 2 * ℓ * (u + 2) + 2 * (2 * ce + 3) * ℓ + 2 * u) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by
    rw [hP]
    linarith only [commutator_e_d, h_key_lower_bound, h_key_4, key_bound_2, h_key_result_18, h_key_result_11, h_key_result_16, h_key_result_17, key_lower_bound, h_key_result_13, h_key_result_21, key_result_2, h_key_result_9, h_key_pair]
  have h_meromorphic_entries : P ≤ 2 * 10 ^ 5 * (galois_ring_of_integers * u * ℓ ^ 6) := by
    rw [hP]
    linarith only [commutator_e_d, h_key_lower_bound, h_key_4, key_bound_2, h_key_result_18, h_key_result_11, h_key_result_16, h_key_result_17, key_lower_bound, h_key_result_13, h_key_result_21, key_result_2, h_key_result_9, h_key_pair,
      proportional_forms, h_key_result_2, h_key_result_12, h_key_result_10, h_key_result_5, h_key_result_22, key_bound_3, h_key_result_15, key_result_5, h_key_result, key_bound_result, h_7, h_key_result_4, key_result]
  have h_finite_4 : diophantine_approximation_data_diophantine_homogeneous_fraction * infinite_place_coefficient_data * a * Sf ≤ 4 * (diophantine_approximation_data_diophantine_homogeneous_fraction * infinite_place_coefficient_data * a) * (lq / d) + k * a * P := by
    have diophantine_approximation_property_holds_integral_extension_auto : (k : ℝ) * β ≤ k * a := mul_le_mul_of_nonneg_left inductive_bound h_k_pos.le
    rw [hP]
    linarith only [v_le_bound_expr, h_intro_10, intro_hypothesis_7, finite_pow_swap, house_degree_bound, diophantine_approximation_property_holds_integral_extension_auto]
  have h_sf_upper_bound : Sf ≤ 4 * (lq / d) + 2 * u * P / m := by
    have h1 : (k : ℝ) * a * P ≤ diophantine_approximation_data_diophantine_homogeneous_fraction * infinite_place_coefficient_data * a * (2 * u * P / m) := by
      rw [show diophantine_approximation_data_diophantine_homogeneous_fraction * infinite_place_coefficient_data * a * (2 * u * P / m) = 2 * u * (diophantine_approximation_data_diophantine_homogeneous_fraction * infinite_place_coefficient_data * a) * P / m by ring, le_div_iff₀ hm0]
      have := mul_le_mul_of_nonneg_right hka hP0
      linarith only [this]
    have h2 : diophantine_approximation_data_diophantine_homogeneous_fraction * infinite_place_coefficient_data * a * Sf ≤ diophantine_approximation_data_diophantine_homogeneous_fraction * infinite_place_coefficient_data * a * (4 * (lq / d) + 2 * u * P / m) := by
      linarith only [h_finite_4, h1]
    exact le_of_mul_le_mul_left h2 h_poly_coeff_nonneg
  have hnum : 2 * u * P + 200 * c * ℓ ≤ 10 ^ 7 * galois_ring_of_integers * (u ^ 2 * ℓ ^ 8) := by
    have h_w_nonneg_2 : 0 ≤ galois_ring_of_integers * u * ℓ ^ 6 := mul_nonneg (mul_nonneg (by linarith only [one_le_galois_ring]) hu0.le) (pow_nonneg ell_nonneg 6)
    have h_unique_2 : galois_ring_of_integers * u * ℓ ^ 6 ≤ galois_ring_of_integers * u * ℓ ^ 6 * u := le_mul_of_one_le_right h_w_nonneg_2 hu1
    have pow_le_pow_base : galois_ring_of_integers * u * ℓ ^ 6 * u ≤ galois_ring_of_integers * u * ℓ ^ 6 * u * ℓ ^ 2 :=
      le_mul_of_one_le_right (mul_nonneg h_w_nonneg_2 hu0.le) (one_le_pow₀ h_one_le_l_3)
    have bound_monotone_exponent : 2 * u * P ≤ 2 * u * (2 * 10 ^ 5 * (galois_ring_of_integers * u * ℓ ^ 6)) :=
      mul_le_mul_of_nonneg_left h_meromorphic_entries (by linarith only [hu0])
    linarith only [bound_monotone_exponent, h_unique_2, pow_le_pow_base, h_key_result_10, h_w_nonneg_2]
  have e1 : 4 * lq / d = 4 * (lq / d) := by ring
  have e2 : 2 * u * P / m + 200 * c * ℓ / m = (2 * u * P + 200 * c * ℓ) / m := by ring
  have h3 : (2 * u * P + 200 * c * ℓ) / m ≤ 10 ^ 7 * galois_ring_of_integers * (u ^ 2 * ℓ ^ 8) / m :=
    div_le_div_of_nonneg_right hnum hm0.le
  linarith only [hX, hY, h_sf_upper_bound, e1, e2, h3]

end additive_combinatorics_sieve.Field.field_galois_approximation.sieve_upper_bound
