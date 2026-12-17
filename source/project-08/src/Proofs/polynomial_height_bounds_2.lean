module
public import Proofs.monjoe_height_bound

@[expose] public section

namespace valuation_height_bounds_4

open Polynomial

private theorem nat_abs_sum_equals_coeff_sum (Q : ℤ[X]) {S : Finset ℕ} (h : Q.support ⊆ S) :
    polynomial_height_valuation_height_bounds_5 Q = ∑ i ∈ S, (Q.coeff i).natAbs :=
  Finset.sum_subset h fun i _ hi => by simp [Polynomial.notMem_support_iff.mp hi]

private theorem coeff_natAbs_le_total_sum (Q : ℤ[X]) (i : ℕ) :
    (Q.coeff i).natAbs ≤ polynomial_height_valuation_height_bounds_5 Q := by
  by_cases hi : i ∈ Q.support
  · exact Finset.single_le_sum (f := fun i => (Q.coeff i).natAbs) (fun _ _ => Nat.zero_le _) hi
  · simp [Polynomial.notMem_support_iff.mp hi]

private theorem coeff_sum_subadditive_valuation_height_bounds_5 (P Q : ℤ[X]) :
    polynomial_height_valuation_height_bounds_5 (P + Q) ≤ polynomial_height_valuation_height_bounds_5 P + polynomial_height_valuation_height_bounds_5 Q := by
  classical
  rw [nat_abs_sum_equals_coeff_sum (P + Q) (Polynomial.support_add (p := P) (q := Q)),
    nat_abs_sum_equals_coeff_sum P Finset.subset_union_left,
    nat_abs_sum_equals_coeff_sum Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [coeff_add]; exact Int.natAbs_add_le _ _

private theorem height_neg_valuation_height_bounds_5 (P : ℤ[X]) : polynomial_height_valuation_height_bounds_5 (-P) = polynomial_height_valuation_height_bounds_5 P := by
  simp [polynomial_height_valuation_height_bounds_5]

private theorem height_sum_le_valuation_height_bounds_5 {ι : Type} (s : Finset ι) (f : ι → ℤ[X]) :
    polynomial_height_valuation_height_bounds_5 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, polynomial_height_valuation_height_bounds_5 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polynomial_height_valuation_height_bounds_5]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (coeff_sum_subadditive_valuation_height_bounds_5 _ _).trans (Nat.add_le_add_left ih _)

private theorem coeff_monomial_mul_2 (n : ℕ) (a : ℤ) (Q : ℤ[X]) (k : ℕ) :
    (monomial n a * Q).coeff k = if n ≤ k then a * Q.coeff (k - n) else 0 := by
  rw [← C_mul_X_pow_eq_monomial, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split_ifs <;> simp

private theorem support_monomial_mul_subset (n : ℕ) (a : ℤ) (Q : ℤ[X]) :
    (monomial n a * Q).support ⊆ Q.support.image (· + n) := by
  intro k hk
  rw [Polynomial.mem_support_iff, coeff_monomial_mul_2] at hk
  split_ifs at hk with h
  · refine Finset.mem_image.mpr ⟨k - n, ?_, by omega⟩
    rw [Polynomial.mem_support_iff]
    exact right_ne_zero_of_mul hk
  · exact absurd rfl hk

private theorem height_monomial_mul (n : ℕ) (a : ℤ) (Q : ℤ[X]) :
    polynomial_height_valuation_height_bounds_5 (monomial n a * Q) = a.natAbs * polynomial_height_valuation_height_bounds_5 Q := by
  rw [nat_abs_sum_equals_coeff_sum _ (support_monomial_mul_subset n a Q),
    Finset.sum_image (fun x _ y _ h => by simpa using h), polynomial_height_valuation_height_bounds_5, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_monomial_mul_2]
  simp [Int.natAbs_mul]

private theorem height_mul_le_valuation_height_bounds_5 (P Q : ℤ[X]) :
    polynomial_height_valuation_height_bounds_5 (P * Q) ≤ polynomial_height_valuation_height_bounds_5 P * polynomial_height_valuation_height_bounds_5 Q := by
  conv_lhs => rw [P.as_sum_support, Finset.sum_mul]
  refine (height_sum_le_valuation_height_bounds_5 _ _).trans ?_
  rw [polynomial_height_valuation_height_bounds_5, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => (height_monomial_mul _ _ _).le

private def height_bounded_def (H : ℕ) (e : ℤ) (B : ℚ) (P : ℚ[X]) : Prop :=
  ∃ Q : ℤ[X], Q.map (Int.castRingHom ℚ) = ((H : ℚ) ^ e) • P ∧ (polynomial_height_valuation_height_bounds_5 Q : ℚ) ≤ B

private theorem height_bounded_def.half_accuracy_implies_no_small_accuracy {H : ℕ} {e : ℤ} {B B' : ℚ} {P : ℚ[X]}
    (h : height_bounded_def H e B P) (hB : B ≤ B') : height_bounded_def H e B' P := by
  obtain ⟨Q, hQ, hb⟩ := h
  exact ⟨Q, hQ, hb.trans hB⟩

private theorem height_bounded_def.add {H : ℕ} {e : ℤ} {B B' : ℚ} {P P' : ℚ[X]}
    (h : height_bounded_def H e B P) (h' : height_bounded_def H e B' P') : height_bounded_def H e (B + B') (P + P') := by
  obtain ⟨Q, hQ, hb⟩ := h
  obtain ⟨Q', hQ', hb'⟩ := h'
  refine ⟨Q + Q', by rw [Polynomial.map_add, hQ, hQ', smul_add], ?_⟩
  calc (polynomial_height_valuation_height_bounds_5 (Q + Q') : ℚ) ≤ (polynomial_height_valuation_height_bounds_5 Q + polynomial_height_valuation_height_bounds_5 Q' : ℕ) := by
        exact_mod_cast coeff_sum_subadditive_valuation_height_bounds_5 Q Q'
    _ ≤ B + B' := by push_cast; linarith

private theorem height_bounded_def.finsum_x {H : ℕ} {e : ℤ} {ι : Type} (s : Finset ι) (B : ι → ℚ)
    (f : ι → ℚ[X]) (h : ∀ i ∈ s, height_bounded_def H e (B i) (f i)) :
    height_bounded_def H e (∑ i ∈ s, B i) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp [polynomial_height_valuation_height_bounds_5]⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem height_bounded_def.qexpansion_smul {H : ℕ} {e : ℤ} {B : ℚ} {P : ℚ[X]} (c : ℤ)
    (h : height_bounded_def H e B P) : height_bounded_def H e (c.natAbs * B) (C (c : ℚ) * P) := by
  obtain ⟨Q, hQ, hb⟩ := h
  refine ⟨C c * Q, ?_, ?_⟩
  · rw [Polynomial.map_mul, hQ, Polynomial.map_C, mul_smul_comm]
    rfl
  · rw [← monomial_zero_left, height_monomial_mul]
    push_cast
    exact mul_le_mul_of_nonneg_left hb (by positivity)

private theorem height_bounded_def.shift {H : ℕ} (hH : 1 ≤ H) {e : ℤ} {B : ℚ} {P : ℚ[X]} (d : ℕ)
    (h : height_bounded_def H e B P) : height_bounded_def H (e + d) ((H : ℚ) ^ d * B) P := by
  obtain ⟨Q, hQ, hb⟩ := h
  have h_alg_indep_apply : (H : ℚ) ≠ 0 := by exact_mod_cast (show H ≠ 0 by omega)
  refine ⟨C ((H : ℤ) ^ d) * Q, ?_, ?_⟩
  · rw [Polynomial.map_mul, hQ, Polynomial.map_C, zpow_add₀ h_alg_indep_apply, zpow_natCast, mul_comm,
      mul_smul]
    simp [Polynomial.smul_eq_C_mul, mul_comm, mul_left_comm]
    ring
  · rw [← monomial_zero_left, height_monomial_mul]
    push_cast
    rw [Int.natAbs_pow, Int.natAbs_natCast]
    push_cast
    exact mul_le_mul_of_nonneg_left hb (by positivity)

private theorem height_bounded_def.mul {H : ℕ} (hH : 1 ≤ H) {e f : ℤ} {B B' : ℚ} {P P' : ℚ[X]}
    (h : height_bounded_def H e B P) (h' : height_bounded_def H f B' P') :
    height_bounded_def H (e + f) (B * B') (P * P') := by
  obtain ⟨Q, hQ, hb⟩ := h
  obtain ⟨Q', hQ', hb'⟩ := h'
  have h_alg_indep_apply : (H : ℚ) ≠ 0 := by exact_mod_cast (show H ≠ 0 by omega)
  refine ⟨Q * Q', ?_, ?_⟩
  · rw [Polynomial.map_mul, hQ, hQ', smul_mul_smul_comm, zpow_add₀ h_alg_indep_apply]
  · calc (polynomial_height_valuation_height_bounds_5 (Q * Q') : ℚ) ≤ (polynomial_height_valuation_height_bounds_5 Q * polynomial_height_valuation_height_bounds_5 Q' : ℕ) := by
          exact_mod_cast height_mul_le_valuation_height_bounds_5 Q Q'
      _ ≤ B * B' := by
          push_cast
          exact mul_le_mul hb hb' (by positivity) ((Nat.cast_nonneg _).trans hb)


private theorem height_bounded_one_valuation_height_bounds_5 (H : ℕ) : height_bounded_def H 0 1 (1 : ℚ[X]) :=
  by
  refine ⟨1, by simp, ?_⟩
  rw [nat_abs_sum_equals_coeff_sum 1 (S := {0}) fun i hi => Finset.mem_singleton.mpr
    (by simpa [Polynomial.mem_support_iff, Polynomial.coeff_one, eq_comm] using hi)]
  simp

private theorem height_bounded_def.height_bounded_cancel_monomial {H : ℕ} (hH : 1 ≤ H) {e : ℤ} {B : ℚ} {P : ℚ[X]} (m : ℕ)
    (h : height_bounded_def H e B (C ((H : ℚ) ^ m) * P)) : height_bounded_def H (e + m) B P := by
  obtain ⟨Q, hQ, hb⟩ := h
  have h_alg_indep_apply : (H : ℚ) ≠ 0 := by exact_mod_cast (show H ≠ 0 by omega)
  refine ⟨Q, ?_, hb⟩
  rw [hQ, zpow_add₀ h_alg_indep_apply, zpow_natCast, mul_smul, Polynomial.smul_eq_C_mul ((H : ℚ) ^ m)]

theorem height_condition_closure_properties : height_condition_axioms := by
  intro H hH
  have one_le_h : 1 ≤ H := by omega
  have h_alg_indep_apply : (H : ℚ) ≠ 0 := by exact_mod_cast (show H ≠ 0 by omega)
  have h_bounded_scaling_eq : (2 : ℚ) ≤ H := by exact_mod_cast hH
  have h_h_pos : (0 : ℚ) < H := by linarith
  have hz : ∀ a b : ℤ, (H : ℚ) ^ (a + b) = (H : ℚ) ^ a * (H : ℚ) ^ b := fun a b => zpow_add₀ h_alg_indep_apply a b
  have hzpos : ∀ a : ℤ, 0 < (H : ℚ) ^ a := fun a => zpow_pos h_h_pos a
  have hsq : ∀ e : ℤ, (H : ℚ) ^ (2 * (e + 1)) = (H : ℚ) ^ (2 * e) * ((H : ℚ) * H) := by
    intro e
    rw [mul_add, hz, mul_one, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, sq]
  have hmono : ∀ (e e' : ℤ) (P : ℚ[X]), e ≤ e' → h_height_condition H e P → h_height_condition H e' P := by
    intro e e' P hee h
    obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hee)
    have coroot_commutes_with_other_e : e' = e + d := by omega
    subst coroot_commutes_with_other_e
    refine (height_bounded_def.shift one_le_h d h).half_accuracy_implies_no_small_accuracy ?_
    rw [mul_add, hz, show 2 * (d : ℤ) = ((2 * d : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) (hzpos _).le
  refine ⟨hmono, fun e => ⟨0, by simp, by simpa [polynomial_height_valuation_height_bounds_5] using (hzpos _).le⟩,
    ⟨Polynomial.X, by simp, by simp [polynomial_height_valuation_height_bounds_5]⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro c hc
    have h := (((height_bounded_one_valuation_height_bounds_5 H).qexpansion_smul c).shift one_le_h 1)
    simp only [mul_one, Nat.cast_one, zero_add] at h
    refine h.half_accuracy_implies_no_small_accuracy ?_
    have hc' : (c.natAbs : ℚ) ≤ H := by exact_mod_cast hc
    rw [pow_one, show (2 * (1 : ℤ)) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
    nlinarith
  ·
    intro e f P Q hP hQ
    refine (height_bounded_def.mul one_le_h hP hQ).half_accuracy_implies_no_small_accuracy ?_
    rw [mul_add, hz]
  ·
    intro e P Q hP hQ
    refine ((height_bounded_def.add hP hQ).shift one_le_h 1).half_accuracy_implies_no_small_accuracy ?_
    rw [hsq, pow_one]
    have h2 : 0 ≤ ((H : ℚ) - 2) * H * (H : ℚ) ^ (2 * e) :=
      mul_nonneg (mul_nonneg (by linarith) h_h_pos.le) (hzpos _).le
    nlinarith [h2]
  ·
    intro e P ⟨Q, hQ, hb⟩
    exact ⟨-Q, by rw [Polynomial.map_neg, hQ, smul_neg], by rw [height_neg_valuation_height_bounds_5]; exact hb⟩
  ·
    intro e c P hc hP
    refine ((height_bounded_def.qexpansion_smul c hP).shift one_le_h 1).half_accuracy_implies_no_small_accuracy ?_
    have hc' : (c.natAbs : ℚ) ≤ H := by exact_mod_cast hc
    rw [hsq, pow_one]
    have h2 : 0 ≤ ((H : ℚ) - c.natAbs) * H * (H : ℚ) ^ (2 * e) :=
      mul_nonneg (mul_nonneg (by linarith) h_h_pos.le) (hzpos _).le
    nlinarith [h2]
  ·
    intro e m L P l_pos h_theta_4 hP
    obtain ⟨k, hk⟩ := h_theta_4
    have h := height_bounded_def.qexpansion_smul k hP
    have coefficients_realizable_as_mvpolynomials : C (k : ℚ) * (C (L : ℚ) * P) = C ((H : ℚ) ^ m) * P := by
      rw [← mul_assoc, ← C_mul]
      congr 2
      exact_mod_cast (by rw [hk]; ring : (k * L : ℤ) = (H : ℤ) ^ m)
    rw [coefficients_realizable_as_mvpolynomials] at h
    refine (h.height_bounded_cancel_monomial one_le_h m).half_accuracy_implies_no_small_accuracy ?_
    have final_assembly_result : k.natAbs ≤ H ^ m := by
      have h1 : ((H : ℤ) ^ m).natAbs = L.natAbs * k.natAbs := by rw [hk, Int.natAbs_mul]
      rw [Int.natAbs_pow, Int.natAbs_natCast] at h1
      have : 1 ≤ L.natAbs := Int.natAbs_pos.mpr l_pos
      rw [h1]
      exact Nat.le_mul_of_pos_left _ this
    have hkm' : (k.natAbs : ℚ) ≤ (H : ℚ) ^ m := by exact_mod_cast final_assembly_result
    rw [mul_add, hz, show 2 * (m : ℤ) = ((2 * m : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    have : (H : ℚ) ^ m ≤ (H : ℚ) ^ (2 * m) := pow_le_pow_right₀ (by linarith) (by omega)
    have hp := hzpos (2 * e)
    nlinarith
  ·
    intro e P ⟨Q, hQ, hb⟩
    have hdvd : (Polynomial.X : ℤ[X]) ^ 3 ∣ Q := by
      refine Polynomial.X_pow_dvd_iff.mpr fun d hd => ?_
      have h := congrArg (fun R => Polynomial.coeff R d) hQ
      simpa [coeff_X_pow_mul', show ¬ 3 ≤ d by omega] using h
    obtain ⟨Q', rfl⟩ := hdvd
    refine ⟨Q', ?_, ?_⟩
    · apply mul_left_cancel₀ (pow_ne_zero 3 (Polynomial.X_ne_zero : (Polynomial.X : ℚ[X]) ≠ 0))
      rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X] at hQ
      rw [hQ, mul_smul_comm]
    · rw [Polynomial.X_pow_eq_monomial, height_monomial_mul] at hb
      simpa using hb
  ·
    intro A B w w' v M hM hA hB boolean_component_weight k hk
    rw [PowerSeries.coeff_mul]
    have log_height_bound : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal k,
        height_bounded_def H (v k) ((H : ℚ) ^ (2 * v k))
        (PowerSeries.coeff p.1 A * PowerSeries.coeff p.2 B) := by
      intro p hp
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have h := height_bounded_def.mul one_le_h (hA p.1 (by omega)) (hB p.2 (by omega))
      rw [← hz, ← mul_add] at h
      exact hmono _ _ _ (by rw [← hp]; exact boolean_component_weight p.1 p.2 (by omega)) h
    have hs := (height_bounded_def.finsum_x _ _ _ log_height_bound).shift one_le_h 1
    refine hs.half_accuracy_implies_no_small_accuracy ?_
    rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul, hsq, pow_one]
    have from_membership : ((k + 1 : ℕ) : ℚ) ≤ H := by exact_mod_cast (by omega : k + 1 ≤ H)
    have h2 : 0 ≤ ((H : ℚ) - ((k + 1 : ℕ) : ℚ)) * H * (H : ℚ) ^ (2 * v k) :=
      mul_nonneg (mul_nonneg (by linarith) h_h_pos.le) (hzpos _).le
    nlinarith [h2]
  ·
    intro e E P ⟨Q, hQ, hb⟩ heE
    refine ⟨C ((H : ℤ) ^ (E - e)) * Q, ?_, fun i => ?_⟩
    · rw [Polynomial.map_mul, hQ, Polynomial.map_C, zpow_natCast, mul_smul_comm, map_pow,
        map_natCast, ← Polynomial.smul_eq_C_mul, smul_smul, ← pow_add, Nat.add_sub_cancel' heE]
    · have hb' : polynomial_height_valuation_height_bounds_5 Q ≤ H ^ (2 * e) := by
        have : (H : ℚ) ^ (2 * (e : ℤ)) = ((H ^ (2 * e) : ℕ) : ℚ) := by
          rw [show 2 * (e : ℤ) = ((2 * e : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
          push_cast
          ring
        rw [this] at hb
        exact_mod_cast hb
      calc (Polynomial.coeff (C ((H : ℤ) ^ (E - e)) * Q) i).natAbs
          ≤ polynomial_height_valuation_height_bounds_5 (C ((H : ℤ) ^ (E - e)) * Q) := coeff_natAbs_le_total_sum _ _
        _ = H ^ (E - e) * polynomial_height_valuation_height_bounds_5 Q := by
          rw [← monomial_zero_left, height_monomial_mul, Int.natAbs_pow, Int.natAbs_natCast]
        _ ≤ H ^ (E - e) * H ^ (2 * e) := Nat.mul_le_mul_left _ hb'
        _ = H ^ (E + e) := by rw [← pow_add]; congr 1; omega

end valuation_height_bounds_4
