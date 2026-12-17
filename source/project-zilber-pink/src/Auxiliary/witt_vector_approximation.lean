module
public import Auxiliary.valuation_subgroup_local
public import Auxiliary.witt_vector_frobenius

@[expose] public section

noncomputable section
namespace valuation_weight_filtration
open MvPolynomial
open scoped Polynomial ENNReal

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {K : Type*} [Field K] [CharP K p] {Φ : step_function_structure_entropy_decomposition_determinant K} {τ : K}

namespace witt_vector_truncation_pow

theorem witt_vector_pow_coeff_zero_witt_vector_truncation_pow {S : Type*} [CommRing S] (a : WittVector p S) (r : ℕ) :
    (a ^ r).coeff 0 = a.coeff 0 ^ r := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ, pow_succ, WittVector.mul_coeff_zero, ih]
theorem witt_vector_truncate_mod_pow {S : Type*} [CommRing S] [CharP S p] {m : ℕ} {v : WittVector p S}
    (boolean_component_weight : v.coeff 0 = 1) (a : ℕ) :
    WittVector.truncate (m + 1) (v ^ a) = WittVector.truncate (m + 1) (v ^ (a % p ^ m)) := by
  conv_lhs => rw [← Nat.div_add_mod a (p ^ m), pow_add, pow_mul]
  rw [map_mul, map_pow (WittVector.truncate (m + 1)) (v ^ p ^ m), frobenius_pow_truncate_one boolean_component_weight, one_pow, one_mul]
omit [Fact p.Prime] in
theorem witt_vector_coeff_reconstruction {S : Type*} [CommRing S] (a : WittVector p S) (ha : a.coeff 0 = 1) :
    trivial_intertwining_iff_identity p (fun j => a.coeff j) = a :=
  WittVector.ext fun j => by rcases j with _ | j <;> simp [trivial_intertwining_iff_identity, ha]
end witt_vector_truncation_pow

open witt_vector_truncation_pow in
theorem local_ring_witt_vector_approximation (hΦ : Loc Φ τ) {m E : ℕ} {e : Fin n → ℕ} {i0 : Fin n} (he : ¬ p ∣ e i0)
    (hE : ∀ i, e i + m + 1 ≤ E) {Z : WittVector p K} {S η : Fin n → WittVector p K}
    (one_point_weighted_sum_probabilistic_independence_bounds : coeff_in_filter_scaled Φ 0 m Z) (h_z_nonneg : Z.coeff 0 = τ) (hS : ∀ i, coeff_in_filter_scaled Φ 0 m (S i))
    (hS0 : ∀ i, Φ.U ((S i).coeff 0)) (hη : ∀ i, coeff_in_filter_scaled Φ (-(E : ℤ)) m (η i)) :
    ∃ y : V n → K, (∀ i, y (i, 0) ∈ Φ.F (-(e i : ℤ))) ∧
      (∀ i j, 1 ≤ j → j ≤ m → y (i, j) ∈ Φ.F (rotated_exponential p i0 (i, j))) ∧
      ∀ i, WittVector.truncate (m + 1) (Z ^ e i * S i + η i) =
        WittVector.truncate (m + 1) (p_adic_lift_bound p e i0 y i) := by
  have hp : p.Prime := Fact.out
  have hm := hΦ.mono
  have hτ := hΦ.ne
  obtain ⟨u, h_mem_z_2, h_matroid_basis⟩ : ∃ u, Z = WittVector.teichmuller p τ * u ∧
      u = WittVector.teichmuller p τ⁻¹ * Z :=
    ⟨_, by rw [← mul_assoc, ← map_mul (WittVector.teichmuller p), mul_inv_cancel₀ hτ, map_one,
      one_mul], rfl⟩
  have hu0 : u.coeff 0 = 1 := by rw [h_matroid_basis, teichmuller_mul_coeff_formula]; simp [h_z_nonneg, hτ]
  have hu1 : coeff_in_filter_scaled Φ 1 m u := by rw [h_matroid_basis]; exact (coeff_in_filter_scaled.mul (coeff_in_filter_scaled.teichmuller_valuation hΦ.inv) one_point_weighted_sum_probabilistic_independence_bounds).of_equality (add_zero 1)
  have h_u_in_r : coeff_in_filter_shifted Φ 0 m u := fun j hj => by
    rcases j with _ | j
    · simpa [hu0] using Φ.one
    · exact hm (mul_le_mul_of_nonneg_right (by omega) (by positivity)) (hu1 _ hj)
  obtain ⟨c, hc⟩ : ∃ c : Fin n → K, ∀ i, c i = (Z ^ e i * S i + η i).coeff 0 := ⟨_, fun _ => rfl⟩
  have hq : ∀ i, Φ.U ((S i).coeff 0 + (η i).coeff 0 * τ⁻¹ ^ e i) := fun i =>
    hΦ.loc _ _ (hS0 i) (hm (by have := hE i; simp only [pow_zero, mul_one]; omega)
      (Φ.mul (hη i 0 (Nat.zero_le _)) (Φ.pow hΦ.inv (e i))))
  have hc' : ∀ i, c i = τ ^ e i * ((S i).coeff 0 + (η i).coeff 0 * τ⁻¹ ^ e i) := fun i => by
    rw [hc, WittVector.add_coeff_zero, WittVector.mul_coeff_zero, witt_vector_pow_coeff_zero_witt_vector_truncation_pow, h_z_nonneg]
    linear_combination (-(η i).coeff 0) * mul_inv_cancel₀ (pow_ne_zero (e i) hτ)
  have h_tensor_nonzero : ∀ i, c i ≠ 0 := fun i => by rw [hc' i]; exact mul_ne_zero (pow_ne_zero _ hτ) (hq i).1
  obtain ⟨B, h_l1_norm_height⟩ : ∃ B : _ → WittVector p K,
      ∀ i, B i = WittVector.teichmuller p (c i)⁻¹ * (Z ^ e i * S i + η i) := ⟨_, fun _ => rfl⟩
  have hAB : ∀ i, Z ^ e i * S i + η i = WittVector.teichmuller p (c i) * B i := fun i => by
    rw [h_l1_norm_height i, ← mul_assoc, ← map_mul (WittVector.teichmuller p), mul_inv_cancel₀ (h_tensor_nonzero i),
      map_one, one_mul]
  have hB0 : ∀ i, (B i).coeff 0 = 1 := fun i => by
    rw [h_l1_norm_height i, teichmuller_mul_coeff_formula, ← hc i]; simp [h_tensor_nonzero i]
  obtain ⟨G, h_log_height_bound_11⟩ : ∃ G : _ → WittVector p K, ∀ i, G i =
      WittVector.teichmuller p (τ ^ e i * (c i)⁻¹) * S i +
        WittVector.teichmuller p (c i)⁻¹ * η i * u ^ (p ^ m * e i - e i) := ⟨_, fun _ => rfl⟩
  have hpe : ∀ k : ℕ, k + (p ^ m * k - k) = p ^ m * k := fun k =>
    Nat.add_sub_of_le (Nat.le_mul_of_pos_left k (pow_pos hp.pos m))
  have h_bound_ge : ∀ i, WittVector.truncate (m + 1) (B i) =
      WittVector.truncate (m + 1) (u ^ e i * G i) := fun i => by
    have e1 : B i = WittVector.teichmuller p (τ ^ e i * (c i)⁻¹) * u ^ e i * S i +
        WittVector.teichmuller p (c i)⁻¹ * η i := by
      simp only [h_l1_norm_height i, h_mem_z_2, mul_pow, ← map_pow, map_mul]; ring
    have e2 : u ^ e i * G i = WittVector.teichmuller p (τ ^ e i * (c i)⁻¹) * u ^ e i * S i +
        WittVector.teichmuller p (c i)⁻¹ * η i * (u ^ p ^ m) ^ e i := by
      rw [← pow_mul, ← hpe (e i), pow_add, h_log_height_bound_11 i]; ring
    rw [e1, e2, map_add, map_add, map_mul (WittVector.truncate (m + 1))
      (WittVector.teichmuller p (c i)⁻¹ * η i), map_pow, frobenius_pow_truncate_one hu0, one_pow, mul_one]
  have h_min_spec : ∀ i, (G i).coeff 0 = 1 := fun i => by
    simpa [hB0, WittVector.mul_coeff_zero, witt_vector_pow_coeff_zero_witt_vector_truncation_pow, hu0] using
      (witt_truncate_eq_iff.1 (h_bound_ge i) 0 (Nat.zero_le m)).symm
  have h_g_in_i : ∀ i, coeff_in_filter_scaled Φ 0 m (G i) := fun i => by
    rw [h_log_height_bound_11 i]
    refine (coeff_in_filter_scaled.mul (coeff_in_filter_scaled.teichmuller_valuation (γ := 0) ?_) (hS i)).add ((coeff_in_filter_shifted.toI hm
      (coeff_in_filter_shifted.mul hm (coeff_in_filter_scaled.toR hm (coeff_in_filter_scaled.mul (coeff_in_filter_scaled.teichmuller_valuation (γ := e i) ?_) (hη i))) (coeff_in_filter_shifted.pow hm h_u_in_r _))).mono
        hm (by have := hE i; omega))
    · rw [hc' i, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hτ), one_mul]
      exact (hq i).2.2
    · rw [hc' i, mul_inv, ← inv_pow]; simpa using Φ.mul (Φ.pow hΦ.inv (e i)) (hq i).2.2
  obtain ⟨a, -, ha⟩ := Nat.exists_mul_mod_eq_of_coprime 1
    (Nat.Coprime.pow_right m ((Nat.Prime.coprime_iff_not_dvd hp).2 he).symm) (pow_pos hp.pos m).ne'
  obtain ⟨R, h_has_fderiv_3⟩ : ∃ R, R = G i0 ^ a := ⟨_, rfl⟩
  have r_nonneg : R.coeff 0 = 1 := by rw [h_has_fderiv_3, witt_vector_pow_coeff_zero_witt_vector_truncation_pow, h_min_spec, one_pow]
  have hRI : coeff_in_filter_scaled Φ 0 m R := by rw [h_has_fderiv_3]; simpa using coeff_in_filter_scaled.pow (h_g_in_i i0) a
  obtain ⟨v, h_val_lt_one_6⟩ : ∃ v, v = u * R := ⟨_, rfl⟩
  have h_coeff_zero_val : WittVector.truncate (m + 1) (v ^ e i0) = WittVector.truncate (m + 1) (B i0) := by
    rw [h_bound_ge i0, h_val_lt_one_6, mul_pow, map_mul, map_mul, h_has_fderiv_3, ← pow_mul', witt_vector_truncate_mod_pow (h_min_spec i0), ha,
      ← witt_vector_truncate_mod_pow (h_min_spec i0), pow_one]
  obtain ⟨D, h_norm_bound_14⟩ : ∃ D : _ → WittVector p K, ∀ i, D i = G i * R ^ (p ^ m * e i - e i) :=
    ⟨_, fun _ => rfl⟩
  have h_denominator_one : ∀ i, WittVector.truncate (m + 1) (v ^ e i * D i) =
      WittVector.truncate (m + 1) (B i) := fun i => by
    have g_inverse_lipschitz : v ^ e i * D i = u ^ e i * G i * (R ^ p ^ m) ^ e i := by
      rw [← pow_mul, ← hpe (e i), pow_add, h_val_lt_one_6, h_norm_bound_14 i]; ring
    rw [g_inverse_lipschitz, h_bound_ge i, map_mul (WittVector.truncate (m + 1)) (u ^ e i * G i),
      map_pow (WittVector.truncate (m + 1)) (R ^ p ^ m), frobenius_pow_truncate_one r_nonneg, one_pow, mul_one]
  obtain ⟨y, hy0, dist_lt_half_r, hyi⟩ : ∃ y : V n → K, (∀ i, y (i, 0) = c i) ∧
      (∀ j, j ≠ 0 → y (i0, j) = v.coeff j) ∧
      (∀ i j, i ≠ i0 → j ≠ 0 → y (i, j) = (D i).coeff j) :=
    ⟨fun x => if x.2 = 0 then c x.1 else if x.1 = i0 then v.coeff x.2 else (D x.1).coeff x.2,
      fun i => by simp, fun j hj => by simp [hj], fun i j hi hj => by simp [hi, hj]⟩
  have house_one_le_one_house_function_and_theta_polynomials : ∀ i (w : WittVector p K), w.coeff 0 = 1 →
      (∀ j, j ≠ 0 → y (i, j) = w.coeff j) → trivial_intertwining_iff_identity p (fun j => y (i, j)) = w := fun i w hw h =>
    WittVector.ext fun j => by rcases j with _ | j <;> simp [trivial_intertwining_iff_identity, hw, h]
  have hv1 := house_one_le_one_house_function_and_theta_polynomials i0 v (by rw [h_val_lt_one_6, WittVector.mul_coeff_zero, hu0, r_nonneg, one_mul]) dist_lt_half_r
  refine ⟨y, fun i => by rw [hy0, hc' i]; simpa using Φ.mul (Φ.pow hΦ.mem (e i)) (hq i).2.1,
    fun i j hj1 hjm => ?_, fun i => ?_⟩
  · have hj0 : j ≠ 0 := by omega
    by_cases hi : i = i0
    · rw [hi, dist_lt_half_r j hj0, h_val_lt_one_6]; simpa [rotated_exponential, hj0] using coeff_in_filter_scaled.mul hu1 hRI j hjm
    · rw [hyi i j hi hj0, h_norm_bound_14 i]
      simpa [rotated_exponential, hi] using (h_g_in_i i).mul (coeff_in_filter_scaled.pow hRI _) j hjm
  · rw [hAB i, map_mul]
    unfold p_adic_lift_bound
    by_cases hi : i = i0
    · subst hi
      rw [← h_coeff_zero_val, if_pos rfl, mul_one, hy0, hv1, map_mul]
    · rw [← h_denominator_one i, if_neg hi, hy0, hv1, house_one_le_one_house_function_and_theta_polynomials i (D i) (by
        rw [h_norm_bound_14 i, WittVector.mul_coeff_zero, witt_vector_pow_coeff_zero_witt_vector_truncation_pow, h_min_spec, r_nonneg, one_pow, one_mul])
          (fun j hj => hyi i j hi hj), mul_assoc,
        map_mul (WittVector.truncate (m + 1)) (WittVector.teichmuller p (c i))]
end valuation_weight_filtration
