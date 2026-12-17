import Mathlib
import Proofs.weierstrass_elliptic_functions

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.iterated_derivations

open elliptic_torsion_conjecture.weierstrass_period_bounds elliptic_torsion_conjecture.weierstrass_period_bounds.Z Module

noncomputable section

theorem period_pair_real_independence (L : PeriodPair) (s t : ℝ) (h : (s : ℂ) * L.ω₁ + (t : ℂ) * L.ω₂ = 0) :
    s = 0 ∧ t = 0 := by
  apply LinearIndependent.pair_iff.mp L.indep s t
  simpa [Complex.real_smul] using h

theorem period_pair_integer_independence (L : PeriodPair) (s t : ℤ) (h : (s : ℂ) * L.ω₁ + (t : ℂ) * L.ω₂ = 0) :
    s = 0 ∧ t = 0 := by
  have := period_pair_real_independence L s t (by exact_mod_cast h)
  exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩

theorem lattice_membership_implies_integer (L : PeriodPair) (s t : ℝ) (h : (s : ℂ) * L.ω₁ + (t : ℂ) * L.ω₂ ∈ L.lattice) :
    (∃ m : ℤ, s = m) ∧ ∃ n : ℤ, t = n := by
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp h
  have := period_pair_real_independence L (s - m) (t - n) (by push_cast; linear_combination -hmn)
  exact ⟨⟨m, by linarith [this.1]⟩, ⟨n, by linarith [this.2]⟩⟩

variable {l : ℂ} (Λ : lattice_relation_data l)

theorem l2_lattice_subset_l1 {x : ℂ} (hx : x ∈ Λ.L1.lattice) : x ∈ Λ.L2.lattice := by
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hx
  refine PeriodPair.mem_lattice.mpr ⟨m * Λ.M 0 0 + n * Λ.M 1 0, m * Λ.M 0 1 + n * Λ.M 1 1, ?_⟩
  rw [Λ.omega1_relation, Λ.hM1]
  push_cast
  ring

theorem det_mul_l2_into_l1 {x : ℂ} (hx : x ∈ Λ.L2.lattice) : (Λ.M.det : ℂ) * x ∈ Λ.L1.lattice := by
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hx
  refine PeriodPair.mem_lattice.mpr ⟨m * Λ.M 1 1 - n * Λ.M 1 0, -(m * Λ.M 0 1) + n * Λ.M 0 0, ?_⟩
  rw [Λ.omega1_relation, Λ.hM1, Matrix.det_fin_two]
  push_cast
  ring

theorem N_mul_l2_into_l1 {x : ℂ} (hx : x ∈ Λ.L2.lattice) : (Λ.N : ℂ) * x ∈ Λ.L1.lattice := by
  unfold lattice_relation_data.N
  rcases Int.natAbs_eq Λ.M.det with h | h
  · have e : ((Λ.M.det.natAbs : ℕ) : ℂ) = ((Λ.M.det.natAbs : ℤ) : ℂ) := (Int.cast_natCast _).symm
    rw [e, ← h]
    exact det_mul_l2_into_l1 Λ hx
  · have e : (Λ.M.det : ℂ) = -((Λ.M.det.natAbs : ℕ) : ℂ) := by exact_mod_cast h
    have e2 : ((Λ.M.det.natAbs : ℕ) : ℂ) * x = -((Λ.M.det : ℂ) * x) := by rw [e]; ring
    rw [e2]
    exact Λ.L1.lattice.neg_mem (det_mul_l2_into_l1 Λ hx)

theorem gcd_coprime_implies_dvd_one (k n : ℤ) (H : ∀ i j, n ∣ k * Λ.M i j) : n ∣ k := by
  have hG : Int.gcd (Int.gcd (Λ.M 0 0) (Λ.M 0 1) : ℤ) (Int.gcd (Λ.M 1 0) (Λ.M 1 1) : ℤ) = 1 := by
    apply Λ.prim
    intro i j
    have h1 := Int.gcd_dvd_left (Int.gcd (Λ.M 0 0) (Λ.M 0 1) : ℤ) (Int.gcd (Λ.M 1 0) (Λ.M 1 1) : ℤ)
    have h2 := Int.gcd_dvd_right (Int.gcd (Λ.M 0 0) (Λ.M 0 1) : ℤ) (Int.gcd (Λ.M 1 0) (Λ.M 1 1) : ℤ)
    fin_cases i <;> fin_cases j
    · exact h1.trans (Int.gcd_dvd_left _ _)
    · exact h1.trans (Int.gcd_dvd_right _ _)
    · exact h2.trans (Int.gcd_dvd_left _ _)
    · exact h2.trans (Int.gcd_dvd_right _ _)
  have e := Int.gcd_eq_gcd_ab (Int.gcd (Λ.M 0 0) (Λ.M 0 1) : ℤ) (Int.gcd (Λ.M 1 0) (Λ.M 1 1) : ℤ)
  rw [hG, Nat.cast_one] at e
  have e1 := Int.gcd_eq_gcd_ab (Λ.M 0 0) (Λ.M 0 1)
  have e2 := Int.gcd_eq_gcd_ab (Λ.M 1 0) (Λ.M 1 1)
  set A := Int.gcdA (Int.gcd (Λ.M 0 0) (Λ.M 0 1) : ℤ) (Int.gcd (Λ.M 1 0) (Λ.M 1 1) : ℤ)
  set B' := Int.gcdB (Int.gcd (Λ.M 0 0) (Λ.M 0 1) : ℤ) (Int.gcd (Λ.M 1 0) (Λ.M 1 1) : ℤ)
  have hk : k = k * Λ.M 0 0 * (Int.gcdA (Λ.M 0 0) (Λ.M 0 1) * A) +
      k * Λ.M 0 1 * (Int.gcdB (Λ.M 0 0) (Λ.M 0 1) * A) +
      k * Λ.M 1 0 * (Int.gcdA (Λ.M 1 0) (Λ.M 1 1) * B') +
      k * Λ.M 1 1 * (Int.gcdB (Λ.M 1 0) (Λ.M 1 1) * B') := by
    linear_combination k * e + (k * A) * e1 + (k * B') * e2
  rw [hk]
  exact dvd_add (dvd_add (dvd_add ((H 0 0).mul_right _) ((H 0 1).mul_right _)) ((H 1 0).mul_right _))
    ((H 1 1).mul_right _)

theorem l2_to_l1_multiplier_is_integer (hN : Λ.N ≠ 0)
    (hE : ∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ k : ℤ, β = k)
    (β : ℂ) (hβ : ∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L2.lattice) : ∃ k : ℤ, β = k := by
  obtain ⟨drop_first_var_aeval, transition_matrix_existence⟩ := hE ((Λ.N : ℂ) * β) fun z hz => by
    rw [mul_assoc]; exact N_mul_l2_into_l1 Λ (hβ z hz)
  have h_n_ne_zero : (Λ.N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have term_aeysgd : (Λ.N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hb : β = (drop_first_var_aeval : ℂ) / Λ.N := by rw [← transition_matrix_existence]; field_simp
  have key : ∀ x y : ℤ, β * ((x : ℂ) * Λ.L2.ω₁ + (y : ℂ) * Λ.L2.ω₂) ∈ Λ.L2.lattice →
      (Λ.N : ℤ) ∣ drop_first_var_aeval * x ∧ (Λ.N : ℤ) ∣ drop_first_var_aeval * y := by
    intro x y hxy
    have := lattice_membership_implies_integer Λ.L2 ((drop_first_var_aeval * x : ℤ) / (Λ.N : ℝ)) ((drop_first_var_aeval * y : ℤ) / (Λ.N : ℝ)) (by
      convert hxy using 1
      rw [hb]; push_cast; ring)
    obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := this
    refine ⟨⟨p, ?_⟩, ⟨q, ?_⟩⟩
    · field_simp at hp; exact_mod_cast (by linarith : ((drop_first_var_aeval * x : ℤ) : ℝ) = (Λ.N : ℝ) * p)
    · field_simp at hq; exact_mod_cast (by linarith : ((drop_first_var_aeval * y : ℤ) : ℝ) = (Λ.N : ℝ) * q)
  have h0 := key (Λ.M 0 0) (Λ.M 0 1) (by rw [← Λ.omega1_relation]; exact hβ _ Λ.L1.ω₁_mem_lattice)
  have h1 := key (Λ.M 1 0) (Λ.M 1 1) (by rw [← Λ.hM1]; exact hβ _ Λ.L1.ω₂_mem_lattice)
  obtain ⟨q, hq⟩ := gcd_coprime_implies_dvd_one Λ drop_first_var_aeval Λ.N (fun i j => by
    fin_cases i <;> fin_cases j
    · exact h0.1
    · exact h0.2
    · exact h1.1
    · exact h1.2)
  refine ⟨q, ?_⟩
  rw [hb, hq]
  push_cast
  field_simp

theorem l2_to_l1_multiplier_integer_div_N
    (hE : ∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ k : ℤ, β = k)
    (β : ℂ) (hβ : ∀ z ∈ Λ.L2.lattice, β * z ∈ Λ.L1.lattice) :
    ∃ k : ℤ, β = k ∧ (Λ.N : ℤ) ∣ k := by
  obtain ⟨k, rfl⟩ := hE β fun z hz => hβ z (l2_lattice_subset_l1 Λ hz)
  refine ⟨k, rfl, ?_⟩
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp (hβ _ Λ.L2.ω₁_mem_lattice)
  obtain ⟨m', n', hmn'⟩ := PeriodPair.mem_lattice.mp (hβ _ Λ.L2.ω₂_mem_lattice)
  rw [Λ.omega1_relation, Λ.hM1] at hmn hmn'
  have choice_I2_lower_bound := period_pair_integer_independence Λ.L2 (m * Λ.M 0 0 + n * Λ.M 1 0 - k) (m * Λ.M 0 1 + n * Λ.M 1 1)
    (by push_cast; linear_combination hmn)
  have choice_alpha_exponential_bound := period_pair_integer_independence Λ.L2 (m' * Λ.M 0 0 + n' * Λ.M 1 0) (m' * Λ.M 0 1 + n' * Λ.M 1 1 - k)
    (by push_cast; linear_combination hmn')
  have e1 : m * Λ.M 0 0 + n * Λ.M 1 0 = k := by linarith [choice_I2_lower_bound.1]
  have e2 : m * Λ.M 0 1 + n * Λ.M 1 1 = 0 := choice_I2_lower_bound.2
  have eval_rename_sum_inr_eq_aeval_map : m' * Λ.M 0 0 + n' * Λ.M 1 0 = 0 := choice_alpha_exponential_bound.1
  have bounded_rational_projection_with_lifting_main_implication_chains : m' * Λ.M 0 1 + n' * Λ.M 1 1 = k := by linarith [choice_alpha_exponential_bound.2]
  have hd : Λ.M.det ∣ k := by
    apply gcd_coprime_implies_dvd_one Λ k Λ.M.det
    intro i j
    rw [Matrix.det_fin_two]
    fin_cases i <;> fin_cases j
    · exact ⟨n', by simp; linear_combination (Λ.M 0 1) * eval_rename_sum_inr_eq_aeval_map + (-(Λ.M 0 0)) * bounded_rational_projection_with_lifting_main_implication_chains⟩
    · exact ⟨-n, by simp; linear_combination (-(Λ.M 0 1)) * e1 + (Λ.M 0 0) * e2⟩
    · exact ⟨-m', by simp; linear_combination (Λ.M 1 1) * eval_rename_sum_inr_eq_aeval_map + (-(Λ.M 1 0)) * bounded_rational_projection_with_lifting_main_implication_chains⟩
    · exact ⟨m, by simp; linear_combination (-(Λ.M 1 1)) * e1 + (Λ.M 1 0) * e2⟩
  unfold lattice_relation_data.N
  exact Int.natAbs_dvd.mpr hd

theorem norm_bound_implies_degree_bound (m N : ℕ) (k : ℤ) (p q : ℂ) (hq : q ≠ 0) (hk : (k : ℂ) = m * p / q)
    (transition_matrix_existence : k ≠ 0) (hpq : (N : ℝ) * ‖p‖ ^ 2 ≤ ‖q‖ ^ 2) : N ≤ m ^ 2 := by
  have hq' : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have h1 : (k : ℝ) ^ 2 * ‖q‖ ^ 2 = (m : ℝ) ^ 2 * ‖p‖ ^ 2 := by
    have : ‖(k : ℂ)‖ * ‖q‖ = (m : ℝ) * ‖p‖ := by
      rw [hk, norm_div, norm_mul, Complex.norm_natCast]; field_simp
    have h2 : ‖(k : ℂ)‖ = |(k : ℝ)| := by
      rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    rw [h2] at this
    have := congrArg (· ^ 2) this
    simp only [mul_pow, sq_abs] at this
    exact this
  have from_membership : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
    have h0 : 0 < k ^ 2 := by positivity
    have : (1 : ℤ) ≤ k ^ 2 := by omega
    exact_mod_cast this
  have : (N : ℝ) ≤ (m : ℝ) ^ 2 := by
    have valuation_bound_submodule_2 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have h3 : (N : ℝ) * (k : ℝ) ^ 2 * ‖q‖ ^ 2 ≤ (m : ℝ) ^ 2 * ‖q‖ ^ 2 := by
      calc (N : ℝ) * (k : ℝ) ^ 2 * ‖q‖ ^ 2 = (m : ℝ) ^ 2 * ((N : ℝ) * ‖p‖ ^ 2) := by
            rw [mul_assoc, h1]; ring
        _ ≤ (m : ℝ) ^ 2 * ‖q‖ ^ 2 := by gcongr
    have h4 : (N : ℝ) * (k : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := le_of_mul_le_mul_right h3 (by positivity)
    nlinarith
  exact_mod_cast this

theorem norm_bound_with_divisibility (m N : ℕ) (k : ℤ) (p q : ℂ) (hq : q ≠ 0) (hk : (k : ℂ) = m * p / q)
    (transition_matrix_existence : k ≠ 0) (h_cast_left : (N : ℤ) ∣ k) (hN1 : 1 ≤ N) (hpq : ‖p‖ ^ 2 ≤ (N : ℝ) * ‖q‖ ^ 2) :
    N ≤ m ^ 2 := by
  have hq' : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have h1 : (k : ℝ) ^ 2 * ‖q‖ ^ 2 = (m : ℝ) ^ 2 * ‖p‖ ^ 2 := by
    have : ‖(k : ℂ)‖ * ‖q‖ = (m : ℝ) * ‖p‖ := by
      rw [hk, norm_div, norm_mul, Complex.norm_natCast]; field_simp
    have h2 : ‖(k : ℂ)‖ = |(k : ℝ)| := by
      rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    rw [h2] at this
    have := congrArg (· ^ 2) this
    simp only [mul_pow, sq_abs] at this
    exact this
  have h_sq_le_2 : (N : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by
    have h5 : (N : ℤ) ≤ |k| := Int.le_of_dvd (abs_pos.mpr transition_matrix_existence) ((dvd_abs _ _).mpr h_cast_left)
    have reduction_coordinate_height_dichotomy : ((N : ℤ) : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast h5
    have h7 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    push_cast at reduction_coordinate_height_dichotomy
    nlinarith [sq_abs (k : ℝ), abs_nonneg (k : ℝ)]
  have : (N : ℝ) ≤ (m : ℝ) ^ 2 := by
    have h3 : (k : ℝ) ^ 2 * ‖q‖ ^ 2 ≤ (m : ℝ) ^ 2 * (N : ℝ) * ‖q‖ ^ 2 := by
      rw [h1, mul_assoc]; gcongr
    have h4 : (k : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 * (N : ℝ) := le_of_mul_le_mul_right h3 (by positivity)
    have n_ge_one : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    nlinarith
  exact_mod_cast this

end

end elliptic_torsion_conjecture.weierstrass_period_bounds.iterated_derivations
