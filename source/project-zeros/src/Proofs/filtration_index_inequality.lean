module
public import Mathlib

@[expose] public section

open scoped BigOperators
namespace additive_combinatorics_sieve.filtration_index_bounds

theorem main_inequality_bound_filtration_index_bounds {k c : ℕ} (hc : 1 ≤ c) (hk : 0 < k) {Ps : Finset Nat.Primes}
    {r n E : Fin k → ℝ} {s : Fin k → Nat.Primes → ℝ} {f : Nat.Primes → ℝ}
    {infinite_place_coefficient_data a m ℓ β T η K z h_eta_3 derivative_extension_analytic derivation_basis_derivation_wronskian_galois_invariance X Y : ℝ}
    (hℓ : 2 ≤ ℓ) (h_p_adic_exp : ℓ ≤ m) (hκ : m / ℓ ^ c ≤ infinite_place_coefficient_data) (ha : 0 < a) (hβ : 0 < β) (inductive_bound : β ≤ a)
    (h_applied_8 : m ≤ T) (hr : ∀ α, 1 / 2 ≤ r α ∧ r α ≤ 2) (hn : ∀ α, 0 ≤ n α ∧ n α ≤ 2 * m)
    (hE : ∀ α, 0 ≤ E α ∧ E α ≤ c * a / m) (hs : ∀ α Q, 0 ≤ s α Q ∧ s α Q ≤ 2 * m * a / ((Q : ℕ) : ℝ))
    (hη : 0 ≤ η) (h_mem_adjoin : η * m ≤ 1) (hK : 0 ≤ K) (k_eta_bound_2 : K * η ≤ 2 * ℓ) (obtain_decomp : z ≤ m * ℓ ^ 2)
    (hS0 : ∑ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) ≤ 2 * T)
    (hS1 : ∑ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ) ≤ 2 * ℓ + 2)
    (hDA : derivative_extension_analytic ≤ 4 * ((∑ α, r α) * infinite_place_coefficient_data * a) * (h_eta_3 + 3 / m) + k * a * (4 * ℓ ^ (c + 2)))
    (h_intro_var2 : derivation_basis_derivation_wronskian_galois_invariance ≤ k * a * ℓ ^ c)
    (v_le_bound_expr : (∑ α, r α) * infinite_place_coefficient_data * a * ∑ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) * f Q -
        ∑ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) * (∑ α, (4 * n α * E α / ((Q : ℕ) : ℝ) +
          β / T * Real.log (r α * a / β) + 4 * η * s α Q * (K * η)) +
          (k : ℝ) * (2 * ℓ ^ c + 100) * a / ((Q : ℕ) : ℝ)) ≤
      derivative_extension_analytic + derivation_basis_derivation_wronskian_galois_invariance + (k : ℝ) * ∑ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) *
          (β / T + 300 * (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) * Real.sqrt z +
            2 * m * a / ((Q : ℕ) : ℝ) / T) +
        (k : ℝ) * β)
    (hX : X ≤ ∑ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) * f Q + Y) (hY : Y ≤ 48 * c * ℓ / m) :
    X ≤ 4 * h_eta_3 + (5000 + 100 * c) * ℓ ^ (2 * c + 4) / m := by
  have hm : 2 ≤ m := hℓ.trans h_p_adic_exp
  have hm0 : 0 < m := by linarith only [hm]
  have valuation_subring_integral : 0 < T := by linarith only [hm, h_applied_8]
  have nonneg_l : 0 < ℓ := by linarith only [hℓ]
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have h_k_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hQ : ∀ Q : Nat.Primes, 0 < ((Q : ℕ) : ℝ) := fun Q => by exact_mod_cast Q.2.pos
  have h_log_eq : ∀ Q : Nat.Primes, 0 ≤ Real.log ((Q : ℕ) : ℝ) := fun Q =>
    Real.log_nonneg (by exact_mod_cast Q.2.one_lt.le)
  have house_pow_le_pow_house : ℓ ^ (c + 2) = ℓ ^ c * ℓ ^ 2 := pow_add _ _ _
  have hpow2 : ℓ ^ (2 * c + 4) = (ℓ ^ c * ℓ ^ 2) ^ 2 := by
    rw [show 2 * c + 4 = (c + 2) + (c + 2) by ring, pow_add, house_pow_le_pow_house]; ring
  rw [house_pow_le_pow_house] at hDA
  rw [hpow2]
  set u := ℓ ^ c with hu
  have hu2 : ℓ ≤ u := by rw [hu]; exact le_self_pow₀ (by linarith only [hℓ]) (by omega)
  have hu0 : 0 < u := by linarith only [hu2, hℓ]
  have hsr : (k : ℝ) / 2 ≤ ∑ α, r α := by
    calc (k : ℝ) / 2 = ∑ _α : Fin k, (1 / 2 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun α _ => (hr α).1
  have h_sum_pos : 0 < ∑ α, r α := by linarith only [hsr, h_k_pos]
  have h_nonneg_expression : 0 < infinite_place_coefficient_data := lt_of_lt_of_le (div_pos hm0 hu0) hκ
  set A := (∑ α, r α) * infinite_place_coefficient_data * a with hA
  have h_poly_coeff_nonneg : 0 < A := mul_pos (mul_pos h_sum_pos h_nonneg_expression) ha
  have hka : (k : ℝ) * a ≤ 2 * u * A / m := by
    rw [le_div_iff₀ hm0]
    have h1 : m ≤ u * infinite_place_coefficient_data := by rw [div_le_iff₀ hu0] at hκ; linarith only [hκ]
    have e1 := mul_le_mul_of_nonneg_left h1 h_k_pos.le
    have e2 := mul_le_mul_of_nonneg_right (by linarith only [hsr] : (k : ℝ) ≤ 2 * ∑ α, r α)
      (mul_pos hu0 h_nonneg_expression).le
    have eval_rename_sum_inr_eq_aeval_map : (k : ℝ) * m ≤ 2 * (∑ α, r α) * (u * infinite_place_coefficient_data) := by linarith only [e1, e2]
    have bounded_rational_projection_from_linear_map := mul_le_mul_of_nonneg_right eval_rename_sum_inr_eq_aeval_map ha.le
    rw [hA]; linarith only [bounded_rational_projection_from_linear_map]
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
  have h_intro_10 : ∑ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) * (∑ α, (4 * n α * E α / ((Q : ℕ) : ℝ) +
          β / T * Real.log (r α * a / β) + 4 * η * s α Q * (K * η)) +
          (k : ℝ) * (2 * u + 100) * a / ((Q : ℕ) : ℝ)) ≤
      k * a * (8 * c + 16 * ℓ + 2 * u + 100) * (2 * ℓ + 2) + 4 * k * a := by
    have hper : ∀ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) * (∑ α, (4 * n α * E α / ((Q : ℕ) : ℝ) +
          β / T * Real.log (r α * a / β) + 4 * η * s α Q * (K * η)) +
          (k : ℝ) * (2 * u + 100) * a / ((Q : ℕ) : ℝ)) ≤
        k * a * (8 * c + 16 * ℓ + 2 * u + 100) * (Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ)) +
          2 * k * a / T * Real.log ((Q : ℕ) : ℝ) := by
      intro Q _
      have hsum := Finset.sum_le_sum (fun α (_ : α ∈ Finset.univ) => hα α Q)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      refine le_trans (mul_le_mul_of_nonneg_left (c := (k : ℝ) * (a * (8 * c + 16 * ℓ) / ((Q : ℕ) : ℝ) +
        2 * a / T) + (k : ℝ) * (2 * u + 100) * a / ((Q : ℕ) : ℝ)) ?_ (h_log_eq Q)) (le_of_eq ?_)
      · linarith only [hsum]
      · ring
    calc _ ≤ ∑ Q ∈ Ps, (k * a * (8 * c + 16 * ℓ + 2 * u + 100) * (Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ)) +
          2 * k * a / T * Real.log ((Q : ℕ) : ℝ)) := Finset.sum_le_sum hper
      _ = k * a * (8 * c + 16 * ℓ + 2 * u + 100) * ∑ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ) +
          2 * k * a / T * ∑ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ k * a * (8 * c + 16 * ℓ + 2 * u + 100) * (2 * ℓ + 2) + 2 * k * a / T * (2 * T) := by
        have h_bounding_nonzero : 0 ≤ (k : ℝ) * a := (mul_pos h_k_pos ha).le
        have hC : 0 ≤ (k : ℝ) * a * (8 * c + 16 * ℓ + 2 * u + 100) :=
          mul_nonneg h_bounding_nonzero (by linarith only [hc0, nonneg_l, hu0])
        exact add_le_add (mul_le_mul_of_nonneg_left hS1 hC)
          (mul_le_mul_of_nonneg_left hS0 (div_nonneg (by linarith only [h_bounding_nonzero]) valuation_subring_integral.le))
      _ = _ := by field_simp; ring
  have hsq : Real.sqrt z ≤ m * ℓ := by
    have h : z ≤ (m * ℓ) ^ 2 := by
      have e : 0 ≤ m * ℓ ^ 2 * (m - 1) :=
        mul_nonneg (mul_nonneg hm0.le (sq_nonneg ℓ)) (by linarith only [hm])
      nlinarith only [obtain_decomp, e]
    calc Real.sqrt z ≤ Real.sqrt ((m * ℓ) ^ 2) := Real.sqrt_le_sqrt h
      _ = m * ℓ := Real.sqrt_sq (mul_pos hm0 nonneg_l).le
  have intro_hypothesis_7 : ∑ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) *
        (β / T + 300 * (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) * Real.sqrt z + 2 * m * a / ((Q : ℕ) : ℝ) / T) ≤
      2 * β + (600 * ℓ + 2) * a * (2 * ℓ + 2) := by
    have hper : ∀ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) *
        (β / T + 300 * (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) * Real.sqrt z + 2 * m * a / ((Q : ℕ) : ℝ) / T) ≤
        β / T * Real.log ((Q : ℕ) : ℝ) + (600 * ℓ + 2) * a * (Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ)) := by
      intro Q _
      have hq := hQ Q
      have hq' := hq.ne'
      have hm' := hm0.ne'
      have t1 : 300 * (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) * Real.sqrt z ≤ 600 * ℓ * a / ((Q : ℕ) : ℝ) := by
        have h0 : (0 : ℝ) ≤ 300 * (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) :=
          mul_nonneg (by positivity) (div_nonneg (by have := mul_pos hm0 ha; linarith only [this]) hq.le)
        have h := mul_le_mul_of_nonneg_left hsq h0
        have e : 300 * (m ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) * (m * ℓ) = 600 * ℓ * a / ((Q : ℕ) : ℝ) := by
          field_simp; ring
        linarith only [h, e]
      have t2 : 2 * m * a / ((Q : ℕ) : ℝ) / T ≤ 2 * a / ((Q : ℕ) : ℝ) := by
        have e : 2 * m * a / ((Q : ℕ) : ℝ) / T = 2 * a / ((Q : ℕ) : ℝ) * (m / T) := by
          field_simp
        rw [e]
        exact mul_le_of_le_one_right (div_nonneg (by linarith only [ha]) hq.le) (div_le_one_of_le₀ h_applied_8 valuation_subring_integral.le)
      refine le_trans (mul_le_mul_of_nonneg_left (c := β / T + 600 * ℓ * a / ((Q : ℕ) : ℝ) +
        2 * a / ((Q : ℕ) : ℝ)) ?_ (h_log_eq Q)) (le_of_eq ?_)
      · linarith only [t1, t2]
      · ring
    calc _ ≤ ∑ Q ∈ Ps, (β / T * Real.log ((Q : ℕ) : ℝ) +
          (600 * ℓ + 2) * a * (Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ))) := Finset.sum_le_sum hper
      _ = β / T * ∑ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) +
          (600 * ℓ + 2) * a * ∑ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) / ((Q : ℕ) : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ β / T * (2 * T) + (600 * ℓ + 2) * a * (2 * ℓ + 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hS0 (div_nonneg hβ.le valuation_subring_integral.le))
          (mul_le_mul_of_nonneg_left hS1 (mul_nonneg (by linarith only [nonneg_l]) ha.le))
      _ = _ := by field_simp
  have h_k_le_card := mul_le_mul_of_nonneg_left intro_hypothesis_7 h_k_pos.le
  have h_k_eq_beta : (k : ℝ) * β ≤ k * a := mul_le_mul_of_nonneg_left inductive_bound h_k_pos.le
  set quaternion_lie_algebra_lift := ∑ Q ∈ Ps, Real.log ((Q : ℕ) : ℝ) * f Q with k_subset_s
  have log_bound_8 : A * quaternion_lie_algebra_lift ≤ 4 * A * (h_eta_3 + 3 / m) + k * a * ((8 * c + 16 * ℓ + 2 * u + 100) * (2 * ℓ + 2) + 4 +
      4 * (u * ℓ ^ 2) + u + 2 + (600 * ℓ + 2) * (2 * ℓ + 2) + 1) := by
    linarith only [v_le_bound_expr, h_intro_10, hDA, h_intro_var2, h_k_le_card, h_k_eq_beta]
  have f1 : 2 * ℓ ^ 2 ≤ u * ℓ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith only [hu2, hℓ]) (sq_nonneg ℓ)
  have pair_zero_eq_encode_decode_state : 2 * ℓ ≤ ℓ ^ 2 := by nlinarith only [hℓ]
  have f2 : 4 * ℓ ≤ u * ℓ ^ 2 := by linarith only [f1, pair_zero_eq_encode_decode_state]
  have swap_first_second_components : 8 ≤ u * ℓ ^ 2 := by linarith only [f2, hℓ]
  have pair_four_eq_and : u * 4 ≤ u * ℓ ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith only [hℓ]) hu0.le
  have pair_five_eq_ex : u * ℓ * 2 ≤ u * ℓ * ℓ := mul_le_mul_of_nonneg_left hℓ (mul_pos hu0 nonneg_l).le
  have G_property_6 : (c : ℝ) * (4 * ℓ) ≤ c * (u * ℓ ^ 2) := mul_le_mul_of_nonneg_left f2 hc0
  have G_property_7 : (c : ℝ) * 8 ≤ c * (u * ℓ ^ 2) := mul_le_mul_of_nonneg_left swap_first_second_components hc0
  have h_pderiv_ne_zero : (8 * c + 16 * ℓ + 2 * u + 100) * (2 * ℓ + 2) + 4 + 4 * (u * ℓ ^ 2) + u + 2 +
      (600 * ℓ + 2) * (2 * ℓ + 2) + 1 ≤ (1011 + 6 * c) * (u * ℓ ^ 2) := by
    linarith only [f1, f2, swap_first_second_components, pair_four_eq_and, pair_five_eq_ex, G_property_6, G_property_7]
  have h_bounding_nonzero : 0 ≤ (k : ℝ) * a := (mul_pos h_k_pos ha).le
  have hB0 : 0 ≤ (1011 + 6 * (c : ℝ)) * (u * ℓ ^ 2) := by positivity
  have h1 := mul_le_mul_of_nonneg_left h_pderiv_ne_zero h_bounding_nonzero
  have h2 := mul_le_mul_of_nonneg_right hka hB0
  have hfin : A * quaternion_lie_algebra_lift ≤ A * (4 * h_eta_3 + 12 / m + 2 * u * ((1011 + 6 * c) * (u * ℓ ^ 2)) / m) := by
    have e : 2 * u * A / m * ((1011 + 6 * c) * (u * ℓ ^ 2)) =
        A * (2 * u * ((1011 + 6 * c) * (u * ℓ ^ 2)) / m) := by ring
    have e2 : 4 * A * (h_eta_3 + 3 / m) = A * (4 * h_eta_3 + 12 / m) := by ring
    linarith only [log_bound_8, h1, h2, e, e2]
  have le_of_mul_le := le_of_mul_le_mul_left hfin h_poly_coeff_nonneg
  have g1 : 4 * (u * (u * ℓ ^ 2)) ≤ (u * ℓ ^ 2) ^ 2 := by
    have h := mul_le_mul_of_nonneg_right (by nlinarith only [hℓ] : (4 : ℝ) ≤ ℓ ^ 2)
      (mul_pos hu0 (mul_pos hu0 (by positivity : (0 : ℝ) < ℓ ^ 2))).le
    have e : ℓ ^ 2 * (u * (u * ℓ ^ 2)) = (u * ℓ ^ 2) ^ 2 := by ring
    linarith only [h, e]
  have g2 := mul_le_mul_of_nonneg_left g1 hc0
  have eta2_over_eta3_cubed : 12 ≤ (u * ℓ ^ 2) ^ 2 := by nlinarith only [swap_first_second_components]
  have analytic_zeta_polynomial_dependence_result : ℓ ≤ (u * ℓ ^ 2) ^ 2 := by nlinarith only [f2, swap_first_second_components, hℓ]
  have integer_null_vector_existence_result := mul_le_mul_of_nonneg_left analytic_zeta_polynomial_dependence_result hc0
  have auxiliary_lie_divisor_coefficient_bound : 0 ≤ (c : ℝ) * (u * ℓ ^ 2) ^ 2 := by positivity
  have hnum : 12 + 2 * u * ((1011 + 6 * c) * (u * ℓ ^ 2)) + 48 * c * ℓ ≤
      (5000 + 100 * c) * (u * ℓ ^ 2) ^ 2 := by
    linarith only [g1, g2, eta2_over_eta3_cubed, integer_null_vector_existence_result, auxiliary_lie_divisor_coefficient_bound]
  have log_height_division_bound := div_le_div_of_nonneg_right hnum hm0.le
  have e : (12 + 2 * u * ((1011 + 6 * c) * (u * ℓ ^ 2)) + 48 * c * ℓ) / m =
      12 / m + 2 * u * ((1011 + 6 * c) * (u * ℓ ^ 2)) / m + 48 * c * ℓ / m := by ring
  linarith only [hX, le_of_mul_le, hY, log_height_division_bound, e]


theorem auxiliary_summation_bound_filtration_index_bounds {k c : ℕ} {r nn : Fin k → ℝ} {a infinite_place_coefficient_data ℓ lq h_eta_3 m nb : ℝ} (ha : 0 ≤ a)
    (hr : ∀ α, 0 ≤ r α ∧ r α ≤ 2) (hℓ : 2 ≤ ℓ) (h_log_pos_6 : 0 ≤ lq) (hlq : lq ≤ h_eta_3 + 3 / m) (h_lq_le_two_l : lq ≤ 2 * ℓ)
    (hnb : nb * lq ≤ ℓ ^ (c + 2)) (hn : ∑ α, r α * nn α ≤ (4 * ∑ α, r α) * infinite_place_coefficient_data + k * ℓ ^ c) (hκ : 0 ≤ infinite_place_coefficient_data) :
    ∑ α, r α * a * ((nn α + nb) * lq) + k * a * ℓ ^ c ≤
      4 * ((∑ α, r α) * infinite_place_coefficient_data * a) * (h_eta_3 + 3 / m) + k * a * (4 * ℓ ^ (c + 2)) := by
  have e : ∑ α, r α * a * ((nn α + nb) * lq) = a * lq * ∑ α, r α * nn α + a * (nb * lq) * ∑ α, r α := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => by ring
  have r_nonneg : 0 ≤ ∑ α, r α := Finset.sum_nonneg fun α _ => (hr α).1
  have valuation_compat : ∑ α, r α ≤ 2 * k := by
    calc ∑ α, r α ≤ ∑ _α : Fin k, (2 : ℝ) := Finset.sum_le_sum fun α _ => (hr α).2
      _ = 2 * k := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have h_one_le_l_3 : 1 ≤ ℓ := by linarith only [hℓ]
  have hp1 : 2 * (ℓ ^ c * ℓ) ≤ ℓ ^ (c + 2) := by
    rw [pow_add, sq]
    have := mul_le_mul_of_nonneg_left (by nlinarith only [hℓ] : 2 * ℓ ≤ ℓ * ℓ) (by positivity : (0 : ℝ) ≤ ℓ ^ c)
    linarith only [this]
  have hp2 : ℓ ^ c ≤ ℓ ^ (c + 2) := pow_le_pow_right₀ h_one_le_l_3 (by omega)
  have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have implies_hecke_eigenvec_and_sl2_triple_3 : 0 ≤ a * lq := mul_nonneg ha h_log_pos_6
  have t1 := mul_le_mul_of_nonneg_left hn implies_hecke_eigenvec_and_sl2_triple_3
  have t2 : a * lq * (k * ℓ ^ c) ≤ k * a * ℓ ^ (c + 2) := by
    have := mul_le_mul_of_nonneg_left h_lq_le_two_l (by positivity : (0 : ℝ) ≤ k * a * ℓ ^ c)
    have h2 := mul_le_mul_of_nonneg_left hp1 (by positivity : (0 : ℝ) ≤ k * a)
    nlinarith only [this, h2]
  have bound_on_bind_one_pow_lie_lattice_entry_bounds : a * (nb * lq) * ∑ α, r α ≤ k * a * (2 * ℓ ^ (c + 2)) := by
    have h1 := mul_le_mul_of_nonneg_left hnb ha
    have h2 := mul_le_mul h1 valuation_compat r_nonneg (by positivity)
    nlinarith only [h2]
  have symplectic_action_implies_matrix_en : a * lq * ((4 * ∑ α, r α) * infinite_place_coefficient_data) ≤ 4 * ((∑ α, r α) * infinite_place_coefficient_data * a) * (h_eta_3 + 3 / m) := by
    have := mul_le_mul_of_nonneg_left hlq (by positivity : (0 : ℝ) ≤ 4 * ((∑ α, r α) * infinite_place_coefficient_data * a))
    nlinarith only [this]
  have height_decrease_and_nor_bound_conclusion := mul_le_mul_of_nonneg_left hp2 (by positivity : (0 : ℝ) ≤ k * a)
  rw [e]
  nlinarith only [t1, t2, bound_on_bind_one_pow_lie_lattice_entry_bounds, symplectic_action_implies_matrix_en, height_decrease_and_nor_bound_conclusion]

end additive_combinatorics_sieve.filtration_index_bounds
