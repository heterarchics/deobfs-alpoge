module
public import Auxiliary.valuation_locality_filtration
public import Auxiliary.witt_vector_teichmuller

@[expose] public section

noncomputable section
namespace valuation_weight_filtration
open MvPolynomial
open scoped Polynomial ENNReal

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {K : Type*} [Field K] [CharP K p] {Φ : step_function_structure_entropy_decomposition_determinant K} {τ : K}

namespace witt_vector_truncation_pow

theorem witt_vector_coeff_zero_pow_witt_vector_truncation_pow {S : Type*} [CommRing S] (a : WittVector p S) (r : ℕ) :
    (a ^ r).coeff 0 = a.coeff 0 ^ r := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ, WittVector.mul_coeff_zero, ih, pow_succ]

theorem truncate_pow_mod_pow {S : Type*} [CommRing S] [CharP S p] {m : ℕ} {v : WittVector p S}
    (boolean_component_weight : v.coeff 0 = 1) (a : ℕ) :
    WittVector.truncate (m + 1) (v ^ a) = WittVector.truncate (m + 1) (v ^ (a % p ^ m)) := by
  conv_lhs => rw [← Nat.mod_add_div a (p ^ m)]
  rw [pow_add, pow_mul, map_mul, map_pow (WittVector.truncate (m + 1)) (v ^ p ^ m),
    unit_witt_vector_frobenius_truncation boolean_component_weight, one_pow, mul_one]

omit [Fact p.Prime] in
theorem coeff_reconstruct {S : Type*} [CommRing S] (a : WittVector p S) (ha : a.coeff 0 = 1) :
    unit_witt_vector p (fun j => a.coeff j) = a := by
  ext j
  simp only [unit_witt_vector, WittVector.coeff_mk]
  split_ifs with h
  · subst h; exact ha.symm
  · rfl

end witt_vector_truncation_pow

open witt_vector_truncation_pow in
theorem existence_of_solution_approximation (hΦ : Loc Φ τ) {m E : ℕ} {e : Fin n → ℕ} {i0 : Fin n} (he : ¬ p ∣ e i0)
    (hE : ∀ i, e i + m + 1 ≤ E) {Z : WittVector p K} {S η : Fin n → WittVector p K}
    (morphism_evaluation_at_points : coeff_in_filter_scaled Φ 0 m Z) (h_z_nonneg : Z.coeff 0 = τ) (hS : ∀ i, coeff_in_filter_scaled Φ 0 m (S i))
    (hS0 : ∀ i, Φ.U ((S i).coeff 0)) (hη : ∀ i, coeff_in_filter_scaled Φ (-(E : ℤ)) m (η i)) :
    ∃ y : V n → K, (∀ i, y (i, 0) ∈ Φ.F (-(e i : ℤ))) ∧
      (∀ i j, 1 ≤ j → j ≤ m → y (i, j) ∈ Φ.F (weight_value_nonzero_at p i0 (i, j))) ∧
      ∀ i, WittVector.truncate (m + 1) (Z ^ e i * S i + η i) =
        WittVector.truncate (m + 1) (adjoin_subalgebra p e i0 y i) := by
  classical
  have hp : p.Prime := Fact.out
  have hm := hΦ.mono
  let T : WittVector p K →+* TruncatedWittVector p (m + 1) K := WittVector.truncate (m + 1)
  let t : K → WittVector p K := WittVector.teichmuller p
  have h_norm_sq_nonneg : t τ * t τ⁻¹ = 1 := by
    simp only [t]; rw [← map_mul, mul_inv_cancel₀ hΦ.ne, map_one]
  set u : WittVector p K := t τ⁻¹ * Z with hu
  have h_mem_z : Z = t τ * u := by rw [hu, ← mul_assoc, h_norm_sq_nonneg, one_mul]
  have hu0 : u.coeff 0 = 1 := by
    rw [hu, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero, h_z_nonneg,
      inv_mul_cancel₀ hΦ.ne]
  have h_u : coeff_in_filter_scaled Φ 1 m u := by
    have := (coeff_in_filter_scaled.witt_vector_predicate_teichmuller (p := p) (m := m) hΦ.inv).mul morphism_evaluation_at_points
    simpa using this
  have h_u_in_r : coeff_in_filter_shifted Φ 0 m u := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simpa [hu0] using Φ.one
    · refine hm ?_ (h_u j hj)
      have h1 : (1 : ℤ) ≤ j := by exact_mod_cast hj0
      have h2 : (0 : ℤ) ≤ (p : ℤ) ^ j := by positivity
      nlinarith
  have pm_intertwining : 1 ≤ p ^ m := Nat.one_le_pow _ _ hp.pos
  have analytic_approx : ∀ r : ℕ, T (u ^ r * u ^ ((p ^ m - 1) * r)) = 1 := by
    intro r
    rw [← pow_add, show r + (p ^ m - 1) * r = p ^ m * r by
      rw [Nat.sub_mul, one_mul, Nat.add_sub_cancel' (Nat.le_mul_of_pos_left r (by omega))],
      pow_mul, map_pow, unit_witt_vector_frobenius_truncation hu0, one_pow]
  have h_coeff_in_filter_4 : ∀ r : ℕ, coeff_in_filter_scaled Φ m m (u ^ ((p ^ m - 1) * r)) := by
    intro r
    simpa using (coeff_in_filter_shifted.pow hm h_u_in_r ((p ^ m - 1) * r)).toI hm
  set ζ : Fin n → WittVector p K := fun i => t τ⁻¹ ^ e i * u ^ ((p ^ m - 1) * e i) * η i with hζ
  have h_zeta_vanishes : ∀ i, coeff_in_filter_scaled Φ (-1) m (ζ i) := by
    intro i
    have h := ((coeff_in_filter_scaled.pow (coeff_in_filter_scaled.witt_vector_predicate_teichmuller (p := p) (m := m) hΦ.inv) (e i)).mul (h_coeff_in_filter_4 (e i))).mul (hη i)
    refine coeff_in_filter_scaled.mono hm h ?_
    have := hE i
    push_cast
    omega
  have t_eq_eta : ∀ i, T (t τ ^ e i * u ^ e i * ζ i) = T (η i) := by
    intro i
    have : t τ ^ e i * u ^ e i * ζ i = (t τ * t τ⁻¹) ^ e i * (u ^ e i * u ^ ((p ^ m - 1) * e i)) * η i := by
      simp only [hζ]; rw [mul_pow]; ring
    rw [this, h_norm_sq_nonneg, one_pow, one_mul, map_mul, analytic_approx, one_mul]
  set S' : Fin n → WittVector p K := fun i => S i + ζ i with hS'
  have h_coeff_filter_3 : ∀ i, coeff_in_filter_scaled Φ 0 m (S' i) := fun i => (hS i).add ((h_zeta_vanishes i).mono hm (by norm_num))
  set σ : Fin n → K := fun i => (S' i).coeff 0 with hσ
  have phi_u : ∀ i, Φ.U (σ i) := by
    intro i
    simp only [hσ, hS', WittVector.add_coeff_zero]
    refine hΦ.loc _ _ (hS0 i) ?_
    simpa using h_zeta_vanishes i 0 (Nat.zero_le _)
  set v : Fin n → WittVector p K := fun i => t (σ i)⁻¹ * S' i with boolean_component_weight
  have cons_le_sum_pairs : ∀ i, (v i).coeff 0 = 1 := by
    intro i
    simp only [boolean_component_weight, t, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
    exact inv_mul_cancel₀ (phi_u i).1
  have h_v_exists_2 : ∀ i, coeff_in_filter_scaled Φ 0 m (v i) := by
    intro i
    simpa using (coeff_in_filter_scaled.witt_vector_predicate_teichmuller (p := p) (m := m) (phi_u i).2.2).mul (h_coeff_filter_3 i)
  set lam : Fin n → K := fun i => τ ^ e i * σ i with is_homogeneous_2
  have log_bound : ∀ i, T (Z ^ e i * S i + η i) = T (t (lam i) * u ^ e i * v i) := by
    intro i
    have h1 : t (lam i) * u ^ e i * v i = t τ ^ e i * u ^ e i * S i + t τ ^ e i * u ^ e i * ζ i := by
      have hs : t (σ i) * t (σ i)⁻¹ = 1 := by
        simp only [t]; rw [← map_mul, mul_inv_cancel₀ (phi_u i).1, map_one]
      have : t (lam i) = t τ ^ e i * t (σ i) := by simp only [is_homogeneous_2, t]; rw [map_mul, map_pow]
      rw [this]; simp only [boolean_component_weight, hS']
      linear_combination (t τ ^ e i * u ^ e i * (S i + ζ i)) * hs
    rw [h1, map_add, map_add, t_eq_eta, h_mem_z, mul_pow]
  have hcop : Nat.Coprime (e i0) (p ^ m) :=
    Nat.Coprime.pow_right m ((Nat.Prime.coprime_iff_not_dvd hp).2 he).symm
  set e' := e i0 ^ (Nat.totient (p ^ m) - 1) with coroot_commutes_with_other_e
  have hee : e i0 * e' % p ^ m = 1 % p ^ m := by
    have h_sum_bound_9 : 0 < Nat.totient (p ^ m) := Nat.totient_pos.2 (by omega)
    have := Nat.ModEq.pow_totient hcop
    rw [coroot_commutes_with_other_e, ← pow_succ', Nat.sub_add_cancel h_sum_bound_9]
    exact this
  set ρ := v i0 ^ e' with hρ
  have h_delta_bound_3 : ρ.coeff 0 = 1 := by rw [hρ, witt_vector_coeff_zero_pow_witt_vector_truncation_pow, cons_le_sum_pairs, one_pow]
  set u' := u * ρ with hu'
  have h_u_prime_ne_zero : u'.coeff 0 = 1 := by rw [hu', WittVector.mul_coeff_zero, hu0, h_delta_bound_3, one_mul]
  have h_coeff_in_filter_2 : coeff_in_filter_scaled Φ 1 m u' := by
    simpa using h_u.mul (coeff_in_filter_scaled.pow (h_v_exists_2 i0) e' : coeff_in_filter_scaled Φ (e' * 0) m ρ)
  set v' : Fin n → WittVector p K := fun i => v i * ρ ^ ((p ^ m - 1) * e i) with hv'
  have h_sum_eq_zero_2 : ∀ i, (v' i).coeff 0 = 1 := by
    intro i; rw [hv', WittVector.mul_coeff_zero, cons_le_sum_pairs, witt_vector_coeff_zero_pow_witt_vector_truncation_pow, h_delta_bound_3, one_pow, one_mul]
  have h_coeff_filter_2 : ∀ i, coeff_in_filter_scaled Φ 0 m (v' i) := by
    intro i
    simpa using (h_v_exists_2 i).mul (coeff_in_filter_scaled.pow (coeff_in_filter_scaled.pow (h_v_exists_2 i0) e') ((p ^ m - 1) * e i))
  clear_value u' v' ρ v lam σ S' ζ u
  let y : V n → K := fun w => if w.2 = 0 then lam w.1 else
    if w.1 = i0 then u'.coeff w.2 else (v' w.1).coeff w.2
  refine ⟨y, ?_, ?_, ?_⟩
  · intro i
    simp only [y, if_pos rfl, is_homogeneous_2]
    have := Φ.mul (Φ.pow hΦ.mem (e i)) (phi_u i).2.1
    simpa using this
  · intro i j hj1 hjm
    have hj0 : j ≠ 0 := by omega
    simp only [y, if_neg hj0, weight_value_nonzero_at]
    by_cases hi : i = i0
    · subst hi
      simp only [if_true, true_and, if_pos hj0]
      simpa using h_coeff_in_filter_2 j hjm
    · rw [if_neg (fun h => hi h.1), if_neg hi]
      simpa using h_coeff_filter_2 i j hjm
  · intro i
    have house_one_le_one_house_function_and_theta_polynomials : unit_witt_vector p (fun j => y (i0, j)) = u' := by
      rw [← coeff_reconstruct u' h_u_prime_ne_zero]; ext j
      rcases j with _ | j
      · simp [unit_witt_vector, WittVector.coeff_mk]
      · simp [unit_witt_vector, WittVector.coeff_mk, y]
    have hy0 : y (i, 0) = lam i := by simp [y]
    rw [log_bound i]
    simp only [adjoin_subalgebra, house_one_le_one_house_function_and_theta_polynomials, hy0]
    by_cases hi : i = i0
    · subst hi
      rw [if_pos rfl, mul_one, hu', mul_pow, hρ, ← pow_mul, map_mul, map_mul, map_mul, map_mul,
        truncate_pow_mod_pow (cons_le_sum_pairs i) (e' * e i), mul_comm e' (e i), hee, ← truncate_pow_mod_pow (cons_le_sum_pairs i), pow_one]
      simp only [T, t, mul_assoc]
    · have one_mem_phi : unit_witt_vector p (fun j => y (i, j)) = v' i := by
        rw [← coeff_reconstruct (v' i) (h_sum_eq_zero_2 i)]; ext j
        rcases j with _ | j
        · simp [unit_witt_vector, WittVector.coeff_mk]
        · simp [unit_witt_vector, WittVector.coeff_mk, y, hi]
      rw [if_neg hi, one_mem_phi, hu', hv']
      have : t (lam i) * (u * ρ) ^ e i * (v i * ρ ^ ((p ^ m - 1) * e i)) =
          t (lam i) * u ^ e i * v i * (ρ ^ e i * ρ ^ ((p ^ m - 1) * e i)) := by ring
      rw [this, map_mul (WittVector.truncate (m + 1)) _ (ρ ^ e i * _), ← pow_add,
        show e i + (p ^ m - 1) * e i = p ^ m * e i by
          rw [Nat.sub_mul, one_mul, Nat.add_sub_cancel' (Nat.le_mul_of_pos_left _ (by omega))],
        pow_mul, map_pow, unit_witt_vector_frobenius_truncation h_delta_bound_3, one_pow, mul_one]

end valuation_weight_filtration
