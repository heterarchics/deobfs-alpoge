module
public import Proofs.specialization_congruence

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_assembly
open NumberField Module

theorem finite_place_prime_power_eval {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (q : ℕ)
    (hq : ∀ q' : ℕ, q'.Prime → q' ≠ q → w (q' : F) = 1) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (k : ℕ → ℕ) :
    w ((∏ p ∈ P, p ^ k p : ℕ) : F) = if q ∈ P then w (q : F) ^ k q else 1 := by
  rw [Nat.cast_prod, map_prod]
  simp_rw [Nat.cast_pow, map_pow]
  split_ifs with h
  · rw [Finset.prod_eq_single q]
    · intro p hp kernel_nonzero_3
      rw [hq p (hP p hp) kernel_nonzero_3, one_pow]
    · intro h'
      exact absurd h h'
  · apply Finset.prod_eq_one
    intro p hp
    rw [hq p (hP p hp) (fun e => h (e ▸ hp)), one_pow]

theorem log_discr_bound_primes (F : Type) [Field F] [NumberField F] (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hd : ∀ p ∈ P, (p : ℤ) ∣ discr F) : ∑ p ∈ P, Real.log p ≤ Real.log |(discr F : ℝ)| := by
  have hdvd : (∏ p ∈ P, p) ∣ (discr F).natAbs :=
    Finset.prod_primes_dvd _ (fun p hp => (hP p hp).prime) (fun p hp => Int.natCast_dvd.1 (hd p hp))
  have moller_character_formula : (discr F).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (discr_ne_zero F)
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero moller_character_formula) hdvd
  have habs : |(discr F : ℝ)| = ((discr F).natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [← Real.log_prod (fun p hp => by exact_mod_cast (hP p hp).ne_zero), habs]
  apply Real.log_le_log (Finset.prod_pos fun p hp => by exact_mod_cast (hP p hp).pos)
  have hle' : ((∏ p ∈ P, p : ℕ) : ℝ) ≤ ((discr F).natAbs : ℝ) := by exact_mod_cast hle
  rwa [Nat.cast_prod] at hle'

theorem approximation_implies_finite_place_height_bound_height_bound_assembly : approximation_constant_bounds := by
  intro PB F _ _ n A hA hfin hn
  obtain ⟨q, hq, hsum⟩ := PB F
  classical
  have h_poly_coeff_nonneg : (0 : ℝ) < A := by exact_mod_cast hA
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hA
  set T := hfin.toFinset with hT
  have all_transform_zero_implies_in_T : ∀ w, w ∈ T ↔ n w ≠ 0 := fun w => by rw [hT, Set.Finite.mem_toFinset, Function.mem_support]
  have norm_inv_two_rat_le_one : ∀ w : FinitePlace F, (1 : ℝ) < q w := fun w => by exact_mod_cast (hq w).1.one_lt
  have h_log_place_bound : ∀ w : FinitePlace F, Real.log (q w) ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) :=
    fun w => Real.log_le_log (by linarith [norm_inv_two_rat_le_one w]) (by exact_mod_cast (hq w).2.1)
  have hnn : ∀ w, 0 ≤ n w := fun w => by
    rcases hn w with h | h
    · exact h.ge
    · exact (Real.log_pos (norm_inv_two_rat_le_one w)).le.trans ((h_log_place_bound w).trans h)
  have log_le_log_height : ∀ w ∈ T, Real.log (q w) ≤ n w := fun w hw => by
    rcases hn w with h | h
    · exact absurd h ((all_transform_zero_implies_in_T w).1 hw)
    · exact (h_log_place_bound w).trans h
  set Q := T.image q with hQ
  have hQp : ∀ p ∈ Q, p.Prime := by
    intro p hp
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hp
    exact (hq w).1
  have h_log_pos : ∀ p ∈ Q, 0 < Real.log p := fun p hp => Real.log_pos (by exact_mod_cast (hQp p hp).one_lt)
  let squared_wronskian_determinant : ℕ → ℝ := fun p => ∑ w ∈ T with q w = p, n w
  have eval_norm_nonneg : ∀ p, 0 ≤ squared_wronskian_determinant p := fun p => Finset.sum_nonneg fun w _ => hnn w
  have h_eval_norm_bound : ∀ w ∈ T, n w ≤ squared_wronskian_determinant (q w) := fun w hw =>
    Finset.single_le_sum (f := n) (fun w _ => hnn w) (Finset.mem_filter.2 ⟨hw, rfl⟩)
  have finsum_eq_sum_eval_bound : ∑ᶠ w, n w = ∑ p ∈ Q, squared_wronskian_determinant p := by
    rw [finsum_eq_sum n hfin, ← hT]
    exact (Finset.sum_fiberwise_of_maps_to (fun w hw => Finset.mem_image_of_mem q hw) n).symm
  have log_p_le_bound : ∀ p ∈ Q, Real.log p ≤ squared_wronskian_determinant p := by
    intro p hp
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hp
    exact (log_le_log_height w hw).trans (h_eval_norm_bound w hw)
  let holds_scheme_height_bounds : ℕ → Prop := fun p : ℕ => (p : ℤ) ∣ discr F ∨ A * Real.log p < squared_wronskian_determinant p
  let k : ℕ → ℕ := fun p => if holds_scheme_height_bounds p then ⌊squared_wronskian_determinant p / (A * Real.log p)⌋₊ + 1 else 1
  have h_k_pos : ∀ p, 0 < k p := fun p => by
    simp only [k]
    split_ifs <;> omega
  have orthogonality_condition : ∀ p ∈ Q, holds_scheme_height_bounds p → (k p : ℝ) * Real.log p ≤ squared_wronskian_determinant p / A + Real.log p := by
    intro p hp hc
    have hl := h_log_pos p hp
    have hx : (⌊squared_wronskian_determinant p / (A * Real.log p)⌋₊ : ℝ) ≤ squared_wronskian_determinant p / (A * Real.log p) :=
      Nat.floor_le (div_nonneg (eval_norm_nonneg p) (mul_pos h_poly_coeff_nonneg hl).le)
    simp only [k, ite_eq_left hc]
    push_cast
    calc ((⌊squared_wronskian_determinant p / (A * Real.log p)⌋₊ : ℝ) + 1) * Real.log p ≤ (squared_wronskian_determinant p / (A * Real.log p) + 1) * Real.log p := by
          gcongr
      _ = squared_wronskian_determinant p / A + Real.log p := by rw [add_mul, one_mul, div_mul_eq_mul_div, mul_div_mul_right _ _ hl.ne']
  have transfer_prop_a : ∀ p ∈ Q, (k p : ℝ) * Real.log p ≤ 2 * squared_wronskian_determinant p := by
    intro p hp
    by_cases hc : holds_scheme_height_bounds p
    · have := orthogonality_condition p hp hc
      have := div_le_self (eval_norm_nonneg p) hA1
      linarith [log_p_le_bound p hp]
    · simp only [k, ite_eq_right hc]
      push_cast
      linarith [log_p_le_bound p hp, eval_norm_nonneg p]
  set diophantine_condition := Q.filter holds_scheme_height_bounds with one_minus_eps_commutes_with_ad
  have h_all_prime : ∀ p ∈ diophantine_condition, p.Prime := fun p hp => hQp p (Finset.mem_filter.1 hp).1
  have complex_sign_to_zmod2 := fun w => finite_place_prime_power_eval (F := F) w (q w) (hq w).2.2.2.1
  refine ⟨∏ p ∈ Q, p ^ k p, T.filter (fun w => holds_scheme_height_bounds (q w)), ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.2 fun p hp => pow_ne_zero _ (hQp p hp).ne_zero
  · rw [finsum_eq_sum_eval_bound, Nat.cast_prod, Real.log_prod (fun p hp => by exact_mod_cast pow_ne_zero _ (hQp p hp).ne_zero),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [Nat.cast_pow, Real.log_pow]
    exact transfer_prop_a p hp
  · intro w hw
    obtain ⟨h_w_mem_t, hc⟩ := Finset.mem_filter.1 hw
    rw [complex_sign_to_zmod2 w Q hQp k, ite_eq_left (Finset.mem_image_of_mem q h_w_mem_t)]
    have h0 : 0 < w (q w : F) := FinitePlace.pos_iff.2 (by exact_mod_cast (hq w).1.ne_zero)
    have h1 : w (q w : F) < 1 := (hq w).2.2.1.trans_lt (inv_lt_one_of_one_lt₀ (norm_inv_two_rat_le_one w))
    refine ⟨pow_lt_one₀ h0.le h1 (h_k_pos (q w)).ne', ?_⟩
    rw [Real.log_pow]
    have independent_on_Z : Real.log (q w) ≤ -Real.log (w (q w : F)) := by
      have := Real.log_le_log h0 (hq w).2.2.1
      rw [Real.log_inv] at this
      linarith
    have hlt : squared_wronskian_determinant (q w) < A * (k (q w) * Real.log (q w)) := by
      have hl := Real.log_pos (norm_inv_two_rat_le_one w)
      have := Nat.lt_floor_add_one (squared_wronskian_determinant (q w) / (A * Real.log (q w)))
      rw [div_lt_iff₀ (mul_pos h_poly_coeff_nonneg hl)] at this
      simp only [k, ite_eq_left hc]
      push_cast
      calc squared_wronskian_determinant (q w) < _ := this
        _ = _ := by ring
    have h3 : (k (q w) : ℝ) * Real.log (q w) ≤ -((k (q w) : ℝ) * Real.log (w (q w : F))) := by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left independent_on_Z (Nat.cast_nonneg _)
    have := mul_le_mul_of_nonneg_left h3 h_poly_coeff_nonneg.le
    linarith [h_eval_norm_bound w h_w_mem_t]
  · intro w hw
    by_cases h0 : n w = 0
    · exact Or.inl h0
    right
    have h_w_mem_t : w ∈ T := (all_transform_zero_implies_in_T w).2 h0
    have hc : ¬ holds_scheme_height_bounds (q w) := fun hc => hw (Finset.mem_filter.2 ⟨h_w_mem_t, hc⟩)
    have hk : k (q w) = 1 := by simp only [k, ite_eq_right hc]
    simp only [holds_scheme_height_bounds, not_or, not_lt] at hc
    rw [complex_sign_to_zmod2 w Q hQp k, ite_eq_left (Finset.mem_image_of_mem q h_w_mem_t), hk, pow_one]
    exact ⟨(hq w).2.2.2.2 hc.1,
      (h_eval_norm_bound w h_w_mem_t).trans (hc.2.trans (mul_le_mul_of_nonneg_left (h_log_place_bound w) h_poly_coeff_nonneg.le))⟩
  · have hm0 : (∏ p ∈ diophantine_condition, p ^ k p) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun p hp => pow_ne_zero _ (h_all_prime p hp).ne_zero
    have heq : ∀ w ∈ T.filter (fun w => holds_scheme_height_bounds (q w)),
        w ((∏ p ∈ Q, p ^ k p : ℕ) : F) = w ((∏ p ∈ diophantine_condition, p ^ k p : ℕ) : F) := by
      intro w hw
      obtain ⟨h_w_mem_t, hc⟩ := Finset.mem_filter.1 hw
      rw [complex_sign_to_zmod2 w Q hQp k, complex_sign_to_zmod2 w diophantine_condition h_all_prime k, ite_eq_left (Finset.mem_image_of_mem q h_w_mem_t),
        ite_eq_left (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem q h_w_mem_t, hc⟩)]
    rw [Finset.sum_congr rfl fun w hw => congrArg (fun x => -Real.log x) (heq w hw)]
    refine (hsum _ _ hm0).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    rw [Nat.cast_prod, Real.log_prod (fun p hp => by exact_mod_cast pow_ne_zero _ (h_all_prime p hp).ne_zero)]
    simp_rw [Nat.cast_pow, Real.log_pow]
    have hdisc := log_discr_bound_primes F (diophantine_condition.filter fun p : ℕ => (p : ℤ) ∣ discr F)
      (fun p hp => h_all_prime p (Finset.mem_filter.1 hp).1) (fun p hp => (Finset.mem_filter.1 hp).2)
    have h_prod_bound : ∑ p ∈ diophantine_condition.filter (fun p : ℕ => ¬ (p : ℤ) ∣ discr F), Real.log p ≤ ∑ p ∈ Q, squared_wronskian_determinant p / A := by
      calc _ ≤ ∑ p ∈ diophantine_condition.filter (fun p : ℕ => ¬ (p : ℤ) ∣ discr F), squared_wronskian_determinant p / A := by
            refine Finset.sum_le_sum fun p hp => ?_
            obtain ⟨hpc, hnd⟩ := Finset.mem_filter.1 hp
            have hlt : A * Real.log p < squared_wronskian_determinant p := ((Finset.mem_filter.1 hpc).2).resolve_left hnd
            rw [le_div_iff₀ h_poly_coeff_nonneg]
            linarith
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
            ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
            fun p _ _ => div_nonneg (eval_norm_nonneg p) h_poly_coeff_nonneg.le
    have h_basis_ext : ∑ p ∈ diophantine_condition, squared_wronskian_determinant p / A ≤ ∑ p ∈ Q, squared_wronskian_determinant p / A :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p _ _ => div_nonneg (eval_norm_nonneg p) h_poly_coeff_nonneg.le
    have bounded_section_degree : ∑ p ∈ Q, squared_wronskian_determinant p / A = (∑ᶠ w, n w) / A := by rw [finsum_eq_sum_eval_bound, Finset.sum_div]
    calc ∑ p ∈ diophantine_condition, (k p : ℝ) * Real.log p ≤ ∑ p ∈ diophantine_condition, (squared_wronskian_determinant p / A + Real.log p) :=
          Finset.sum_le_sum fun p hp => orthogonality_condition p (Finset.mem_filter.1 hp).1 (Finset.mem_filter.1 hp).2
      _ = ∑ p ∈ diophantine_condition, squared_wronskian_determinant p / A + (∑ p ∈ diophantine_condition.filter (fun p : ℕ => (p : ℤ) ∣ discr F), Real.log p +
            ∑ p ∈ diophantine_condition.filter (fun p : ℕ => ¬ (p : ℤ) ∣ discr F), Real.log p) := by
          rw [Finset.sum_add_distrib, Finset.sum_filter_add_sum_filter_not]
      _ ≤ 2 * (∑ᶠ w, n w) / A + Real.log |(discr F : ℝ)| := by
          rw [mul_div_assoc]
          linarith

end bounded_height_framework.V.height_bound_assembly
