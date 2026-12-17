module
public import Proofs.height_bound_conjecture_4

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.constructible_set_conclusion_bundle
open Height MvPolynomial Module NumberField

private lemma absolute_value_integer_bound_number_field_approximation_and_witt_vectors {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (n : ℤ) :
    v (n : K) ≤ n.natAbs := by
  obtain ⟨a, rfl | rfl⟩ := Int.eq_nat_or_neg n <;> simpa using v.apply_nat_le_self a

private lemma mul_height_bound_from_coefficients {K : Type*} [Field K] [CharZero K] [AdmissibleAbsValues K]
    {ι ι' : Type*} [Finite ι'] [Nonempty ι'] {e : ℕ} (p : ι' → MvPolynomial ι ℤ)
    (hp : ∀ j, ∑ s ∈ (p j).support, ((p j).coeff s).natAbs ≤ 2 ^ e) :
    mulHeightBound (fun j ↦ map (Int.castRingHom K) (p j)) ≤ (2 ^ e : ℝ) ^ totalWeight K := by
  have hsupp (j : ι') : (map (Int.castRingHom K) (p j)).support = (p j).support :=
    support_map_of_injective _ Int.cast_injective
  have hnon (v : AdmissibleAbsValues.nonarchAbsVal (K := K)) :
      ⨆ j, max (⨆ s : (map (Int.castRingHom K) (p j)).support,
        v.val ((map (Int.castRingHom K) (p j)).coeff s)) 1 = 1 := by
    refine (iSup_congr fun j ↦ max_eq_right <| Real.iSup_le (fun s ↦ ?_) zero_le_one).trans
      ciSup_const
    simpa [coeff_map] using (AdmissibleAbsValues.isNonarchimedean _ v.prop).apply_intCast_le_one
      (by simp) v.val.map_one v.val.map_neg (n := (p j).coeff s)
  rw [mulHeightBound_eq, finprod_congr hnon, finprod_one, mul_one]
  calc _ ≤ (AdmissibleAbsValues.archAbsVal.map fun _ ↦ (2 ^ e : ℝ)).prod := by
        refine Multiset.prod_map_le_prod_map₀ _ _
          (fun v _ ↦ Real.iSup_nonneg fun _ ↦ Finsupp.sum_nonneg fun _ _ ↦ by positivity)
          fun v _ ↦ Real.iSup_le (fun j ↦ ?_) (by positivity)
        change ∑ s ∈ (map (Int.castRingHom K) (p j)).support,
          v ((map (Int.castRingHom K) (p j)).coeff s) ≤ _
        rw [hsupp]
        calc _ ≤ ∑ s ∈ (p j).support, (((p j).coeff s).natAbs : ℝ) :=
              Finset.sum_le_sum fun s _ ↦ by simpa [coeff_map] using absolute_value_integer_bound_number_field_approximation_and_witt_vectors v _
          _ ≤ 2 ^ e := by exact_mod_cast hp j
    _ = _ := by simp [totalWeight]

private lemma lift_log_bound {G G' : ℕ → ℕ} (h : Lift G G') (g : ℕ) :
    (g : ℝ) + G g * Real.log 2 ≤ G' g := by
  have hG (b : ℕ) : 2 * b ≤ G b := by
    calc 2 * b ≤ (b + 2) ^ 2 := by nlinarith
      _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G b := h.1.2 b
  have fiber_product_construction : id ≤ G := fun b ↦ (Nat.le_mul_of_pos_left b two_pos).trans (hG b)
  have logHeight_nat_bound : g + G g ≤ G' g := by
    calc g + G g ≤ 2 * G g := by have : g ≤ G g := fiber_product_construction g; omega
      _ ≤ G^[2] g := hG (G g)
      _ ≤ G^[97] (G^[2] g) := Function.id_le_iterate_of_id_le fiber_product_construction 97 _
      _ = G^[99] g := (Function.iterate_add_apply G 97 2 g).symm
      _ ≤ G' g := h.2 g
  have nonvanishing_log_representation : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (zero_lt_two' ℝ)]
  have : (G g : ℝ) * Real.log 2 ≤ G g := mul_le_of_le_one_right (Nat.cast_nonneg _) nonvanishing_log_representation
  exact_mod_cast (add_le_add_right this _).trans (by exact_mod_cast logHeight_nat_bound)

theorem implication_chain_step_10_height_bound_implication_chain_3 : implication_chain_step_10_height_bound_implication_chain_2 := by
  intro G G' hG house_zero_eq_zero_house_function_and_theta_polynomials g m ι κ _ _ f hcard hf bounded_integral_power_and_root F _ _ x
  obtain ⟨M, R, a, hR, -, ha⟩ := house_zero_eq_zero_house_function_and_theta_polynomials g m ι κ f hcard hf bounded_integral_power_and_root
  rcases eq_or_ne x 0 with rfl | hx
  · rw [logHeight_zero, mul_zero]
    positivity
  have hrel (i : ι) : ∑ k, aeval x (a i k) * aeval x (f k) = R * x i ^ (M + m) := by
    simpa [map_sum] using congrArg (aeval x) (ha i).2
  have : Nonempty κ := by
    by_contra hκ
    have : IsEmpty κ := not_nonempty_iff.mp hκ
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    have h0 : (R : F) * x i ^ (M + m) = 0 := by simp [← hrel i]
    exact hi (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h0).resolve_left (by exact_mod_cast hR.ne')))
  have : Nonempty ι := (Function.ne_iff.mp hx).nonempty
  set q : ι × κ → MvPolynomial ι F := fun j ↦ map (Int.castRingHom F) (a j.1 j.2)
  have h_linear_map_2 := logHeight_linearMap_apply_le (fun j : ι × κ ↦ (q j).eval x) fun k ↦ aeval x (f k)
  have complex_sign_to_zmod2 : (fun i ↦ ∑ k, (q (i, k)).eval x * aeval x (f k)) = (R : F) • x ^ (M + m) := by
    ext i
    simp [q, eval_map, aeval_def, ← hrel i]
  rw [complex_sign_to_zmod2, logHeight_smul_eq_logHeight _ (by exact_mod_cast hR.ne'), logHeight_pow] at h_linear_map_2
  have heval := logHeight_eval_le (fun j : ι × κ ↦ (ha j.1).1 j.2 |>.1.map (Int.castRingHom F)) x
  have hbound : Real.log (max (mulHeightBound q) 1) ≤ totalWeight F * (G g * Real.log 2) := by
    have hB := mul_height_bound_from_coefficients (K := F) (fun j : ι × κ ↦ a j.1 j.2)
      fun j ↦ ((ha j.1).1 j.2).2.2
    have h2 : (totalWeight F : ℝ) * (G g * Real.log 2) = Real.log (2 ^ (G g * totalWeight F)) := by
      rw [Real.log_pow]
      push_cast
      ring
    rw [h2]
    refine Real.log_le_log (by positivity) (max_le ?_ (one_le_pow₀ one_le_two))
    simpa [← pow_mul] using hB
  have h_log_card_le : Real.log (Nat.card κ) ≤ g := by
    refine (Real.log_le_self (Nat.cast_nonneg _)).trans ?_
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans hcard)
  have hw : (totalWeight F : ℝ) = finrank ℚ F := by exact_mod_cast totalWeight_eq_finrank F
  have hC := mul_le_mul_of_nonneg_left (lift_log_bound hG g) (Nat.cast_nonneg (totalWeight F))
  have := mul_le_mul_of_nonneg_left h_log_card_le (Nat.cast_nonneg (totalWeight F))
  rw [hw] at hC this hbound
  push_cast at h_linear_map_2
  nlinarith

end bounded_height_framework.V.algebraic_independence_bounding.constructible_set_conclusion_bundle
