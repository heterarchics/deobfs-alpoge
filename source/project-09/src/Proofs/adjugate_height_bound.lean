import Proofs.adjugate_height_bound_2

noncomputable section

namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.adjugate_height_bound

open NumberField Height Module

private lemma log_height_zero_for_unit_entries_adjugate_height_bound {F ι : Type} [Field F] [NumberField F] [Finite ι] (x : ι → F)
    (hx : ∀ i, x i = 0 ∨ x i = 1 ∨ x i = -1) : logHeight x = 0 := by
  have hsq : logHeight (x ^ 2) = 0 := by
    rw [logHeight_eq_logHeight_restrict_support]
    have house_one_le_one_house_function_and_theta_polynomials : (fun i : (x ^ 2).support => (x ^ 2) i.1) = 1 := by
      funext i
      have hi := i.2
      rw [Function.mem_support] at hi
      rcases hx i.1 with h | h | h <;> simp_all
    rw [house_one_le_one_house_function_and_theta_polynomials, logHeight_one]
  have house_pow_le_pow_house := logHeight_pow x 2
  have hnn := logHeight_nonneg x
  push_cast at house_pow_le_pow_house
  linarith

private lemma log_height_bound_by_coefficients {F ι κ : Type} [Field F] [NumberField F] [Finite ι] [Finite κ]
    (x : ι → F) (c : κ → F) (hx : ∀ i, x i = 0 ∨ ∃ k, x i = c k) : logHeight x ≤ logHeight c := by
  classical
  let g : ι → κ ⊕ Unit := fun i => if hi : ∃ k, x i = c k then Sum.inl hi.choose else Sum.inr ()
  have hxg : x = Sum.elim c (0 : Unit → F) ∘ g := by
    funext i
    simp only [g, Function.comp_apply]
    split_ifs with hi
    · simpa using hi.choose_spec
    · simpa using (hx i).resolve_right hi
  rw [hxg]
  exact (logHeight_comp_le g _).trans (logHeight_sumElim_zero_eq c).le

private lemma card_fin_pair_bound (n : ℕ) :
    Real.log (Nat.card (Fin n → Fin (n + 1) × Fin (n + 1))) ≤ 2 * ((n : ℝ) + 1) ^ 2 := by
  simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
  push_cast
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity)]
  have nonvanishing_log_representation : Real.log ((n : ℝ) + 1) ≤ n := by
    have := Real.log_le_sub_one_of_pos (x := (n : ℝ) + 1) (by positivity)
    linarith
  have hn : (0 : ℝ) ≤ n := by positivity
  nlinarith

theorem adjugate_height_bound_main : adjugate_height_bound_2 := by
  intro F _ _ S κ _ _ _ M c hM det_bound_divisibility
  classical
  rcases Nat.eq_zero_or_pos (Fintype.card S) with h0 | hpos
  · have : IsEmpty S := Fintype.card_eq_zero_iff.mp h0
    rw [logHeight_eq_zero_of_subsingleton]
    positivity
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  let e : S ≃ Fin (n + 1) := (Fintype.equivFin S).trans (finCongr hn)
  let N : Matrix (Fin (n + 1)) (Fin (n + 1)) F := Matrix.reindex e e M
  have hL : logHeight (fun p : S × S => M.adjugate p.1 p.2) =
      logHeight (fun q : Fin (n + 1) × Fin (n + 1) => N.adjugate q.1 q.2) := by
    rw [← logHeight_comp_equiv (e.prodCongr e)]
    congr 1
    funext p
    simp [N]
  rw [hL, hn]
  simp only [Nat.succ_sub_one, Nat.cast_succ]
  let N' : Fin (n + 1) × Fin (n + 1) → F := fun q => N q.1 q.2
  let g : Fin (n + 1) × Fin (n + 1) → Equiv.Perm (Fin n) → Fin n → Fin (n + 1) × Fin (n + 1) :=
    fun p σ t => (p.2.succAbove (σ t), p.1.succAbove t)
  let a : Fin (n + 1) × Fin (n + 1) → Equiv.Perm (Fin n) → F :=
    fun p σ => (-1) ^ ((p.2 : ℕ) + p.1) * ((Equiv.Perm.sign σ : ℤ) : F)
  let P : (Fin n → Fin (n + 1) × Fin (n + 1)) → F := fun I => ∏ t, N' (I t)
  let A : (Fin (n + 1) × Fin (n + 1)) × (Fin n → Fin (n + 1) × Fin (n + 1)) → F :=
    fun x => ∑ σ, if g x.1 σ = x.2 then a x.1 σ else 0
  have hadj : (fun q : Fin (n + 1) × Fin (n + 1) => N.adjugate q.1 q.2) = fun p => ∑ I, A (p, I) * P I := by
    funext p
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.det_apply, Finset.mul_sum]
    simp only [A, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_ite_eq]
    simp [a, P, N', g, Units.smul_def, zsmul_eq_mul]
    ring
  have bounded_dep_constant : ∀ x, A x = 0 ∨ A x = 1 ∨ A x = -1 := by
    rintro ⟨p, I⟩
    by_cases h : ∃ σ, g p σ = I
    · obtain ⟨σ, rfl⟩ := h
      have h_nonzero : A (p, g p σ) = a p σ := by
        simp only [A]
        rw [Finset.sum_eq_single σ]
        · simp
        · intro τ _ hτ
          refine ite_eq_right_iff.mpr fun hg => absurd ?_ hτ
          refine Equiv.ext fun t => ?_
          have ht := congrFun hg t
          simpa [g] using ht
        · simp
      rw [h_nonzero]
      right
      simp only [a]
      rcases neg_one_pow_eq_or F ((p.2 : ℕ) + p.1) with h1 | h1 <;>
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h2 | h2 <;> simp [h1, h2]
    · left
      simp only [A]
      exact Finset.sum_eq_zero fun σ _ => ite_eq_right_iff.mpr fun hg => absurd ⟨σ, hg⟩ h
  have nat_between_bounds : N' ≠ 0 := by
    intro h
    have valuation_bound_submodule_2 : N = 0 := by
      ext i j
      exact congrFun h (i, j)
    have det_blocks_11 : N.det = M.det := Matrix.det_reindex_self e M
    rw [valuation_bound_submodule_2, Matrix.det_zero] at det_blocks_11
    exact det_bound_divisibility det_blocks_11.symm
  have hP : logHeight P = n * logHeight N' := by
    have := logHeight_fun_prod_eq (x := fun _ : Fin n => N') fun _ => nat_between_bounds
    simpa [Finset.sum_const, Finset.card_univ] using this
  have h_coeff_bind : logHeight N' ≤ logHeight c := by
    refine log_height_bound_by_coefficients N' c fun q => ?_
    simpa [N', N] using hM (e.symm q.1) (e.symm q.2)
  have h_linear_map_2 := logHeight_linearMap_apply_le A P
  rw [totalWeight_eq_finrank, log_height_zero_for_unit_entries_adjugate_height_bound A bounded_dep_constant, hP] at h_linear_map_2
  rw [hadj]
  have nonvanishing_log_representation := card_fin_pair_bound n
  have h1 : (finrank ℚ F : ℝ) * Real.log (Nat.card (Fin n → Fin (n + 1) × Fin (n + 1))) ≤
      finrank ℚ F * (2 * ((n : ℝ) + 1) ^ 2) := mul_le_mul_of_nonneg_left nonvanishing_log_representation (by positivity)
  have h2 : (n : ℝ) * logHeight N' ≤ n * logHeight c := mul_le_mul_of_nonneg_left h_coeff_bind (by positivity)
  linarith

end bounded_height_framework.decomposition_data_divisor_weight_renamings.adjugate_height_bound
