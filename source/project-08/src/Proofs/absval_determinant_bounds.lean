module
public import Proofs.derivation_height_bounds

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4

namespace absolute_value_height_bounds

open NumberField Height Real Module MvPolynomial hensel_lift_transcendence bounded_height_framework.V.algebraic_independence_bounding AdmissibleAbsValues

variable {K : Type} [Field K]

private lemma absval_int_le_natAbs_absolute_value_height_bounds (v : AbsoluteValue K ℝ) (k : ℤ) : v (k : K) ≤ k.natAbs := by
  have logHeight_nat_bound : ∀ m : ℕ, v (m : K) ≤ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      push_cast
      calc v ((m : K) + 1) ≤ v (m : K) + v 1 := v.add_le _ _
        _ ≤ m + 1 := by rw [map_one]; linarith
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · simpa using logHeight_nat_bound m
  · simpa [map_neg_eq_map] using logHeight_nat_bound m

private lemma absval_monomial_term_bound {κ : Type} [Fintype κ] (v : AbsoluteValue K ℝ) {b : ℕ}
    {Q : MvPolynomial κ ℤ} (hQ : Q.totalDegree ≤ b) {s : κ →₀ ℕ} (hs : s ∈ Q.support)
    (z : κ → K) : v (∏ i ∈ s.support, z i ^ s i) ≤ ∏ c, max (v (z c)) 1 ^ b := by
  classical
  have total_coeff_degree : ∀ i, s i ≤ b := by
    intro i
    refine le_trans ?_ ((le_totalDegree hs).trans hQ)
    by_cases hi : i ∈ s.support
    · exact Finset.single_le_sum (f := fun j => s j) (fun _ _ => Nat.zero_le _) hi
    · simp [Finsupp.notMem_support_iff.mp hi]
  rw [map_prod]
  calc ∏ i ∈ s.support, v (z i ^ s i) ≤ ∏ i ∈ s.support, max (v (z i)) 1 ^ b := by
        refine Finset.prod_le_prod₀ (fun i _ => v.nonneg _) fun i _ => ?_
        rw [map_pow]
        calc v (z i) ^ s i ≤ max (v (z i)) 1 ^ s i :=
              pow_le_pow_left₀ (v.nonneg _) (le_max_left _ _) _
          _ ≤ max (v (z i)) 1 ^ b := pow_le_pow_right₀ (le_max_right _ _) (total_coeff_degree i)
    _ ≤ ∏ c, max (v (z c)) 1 ^ b := by
        rw [← Finset.prod_sdiff (Finset.subset_univ s.support)]
        exact le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ => by positivity)
          (Finset.one_le_prod₀ fun _ _ => one_le_pow₀ (le_max_right _ _))

private lemma absval_aeval_bound {κ : Type} [Fintype κ] (v : AbsoluteValue K ℝ) {b : ℕ}
    {Q : MvPolynomial κ ℤ} (hQ : main_estimates_and_descent b Q) (z : κ → K) :
    v (aeval z Q) ≤ 2 ^ b * ∏ c, max (v (z c)) 1 ^ b := by
  rw [aeval_def, eval₂_eq]
  calc v (∑ s ∈ Q.support, algebraMap ℤ K (Q.coeff s) * ∏ i ∈ s.support, z i ^ s i)
      ≤ ∑ s ∈ Q.support, v (algebraMap ℤ K (Q.coeff s) * ∏ i ∈ s.support, z i ^ s i) :=
        v.sum_le _ _
    _ ≤ ∑ s ∈ Q.support, ((Q.coeff s).natAbs : ℝ) * ∏ c, max (v (z c)) 1 ^ b := by
        refine Finset.sum_le_sum fun s hs => ?_
        rw [map_mul, eq_intCast]
        exact mul_le_mul (absval_int_le_natAbs_absolute_value_height_bounds v _) (absval_monomial_term_bound v hQ.1 hs z) (v.nonneg _)
          (by positivity)
    _ = ((∑ s ∈ Q.support, (Q.coeff s).natAbs : ℕ) : ℝ) * ∏ c, max (v (z c)) 1 ^ b := by
        rw [← Finset.sum_mul]
        push_cast
        rfl
    _ ≤ 2 ^ b * ∏ c, max (v (z c)) 1 ^ b := by
        gcongr
        exact_mod_cast hQ.2

private lemma absval_aeval_bound_nonarchimedean {κ : Type} [Fintype κ] {v : AbsoluteValue K ℝ}
    (boolean_component_weight : IsNonarchimedean v) {b : ℕ} {Q : MvPolynomial κ ℤ} (hQ : Q.totalDegree ≤ b)
    (z : κ → K) : v (aeval z Q) ≤ ∏ c, max (v (z c)) 1 ^ b := by
  rw [aeval_def, eval₂_eq]
  rcases Q.support.eq_empty_or_nonempty with h | h
  · rw [h, Finset.sum_empty, map_zero]
    positivity
  refine (boolean_component_weight.apply_sum_le_sup h).trans (Finset.sup'_le h _ fun s hs => ?_)
  rw [map_mul, eq_intCast]
  calc v (Q.coeff s : K) * v (∏ i ∈ s.support, z i ^ s i)
      ≤ 1 * ∏ c, max (v (z c)) 1 ^ b :=
        mul_le_mul (IsNonarchimedean.apply_intCast_le_one (f := ⇑v) (by simp) (map_one v)
          (fun a => map_neg_eq_map v a) boolean_component_weight) (absval_monomial_term_bound v hQ hs z) (v.nonneg _) zero_le_one
    _ = ∏ c, max (v (z c)) 1 ^ b := one_mul _

private lemma absval_perm_sign_eq_one {n : ℕ} (v : AbsoluteValue K ℝ) (σ : Equiv.Perm (Fin n)) :
    v ((Equiv.Perm.sign σ : ℤ) : K) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

private lemma absval_det_bound {n : ℕ} (v : AbsoluteValue K ℝ) (A : Matrix (Fin n) (Fin n) K)
    {B : ℝ} (hA : ∀ i j, v (A i j) ≤ B) : v A.det ≤ n.factorial * B ^ n := by
  rw [Matrix.det_apply']
  calc v (∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : K) * ∏ i, A (σ i) i)
      ≤ ∑ σ : Equiv.Perm (Fin n), v (((Equiv.Perm.sign σ : ℤ) : K) * ∏ i, A (σ i) i) :=
        v.sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), B ^ n := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [map_mul, absval_perm_sign_eq_one, one_mul, map_prod]
        calc ∏ i, v (A (σ i) i) ≤ ∏ _i : Fin n, B :=
              Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun i _ => hA _ _
          _ = B ^ n := by simp
    _ = n.factorial * B ^ n := by simp [Fintype.card_perm]

private lemma absval_det_bound_nonarchimedean {n : ℕ} {v : AbsoluteValue K ℝ}
    (boolean_component_weight : IsNonarchimedean v) (A : Matrix (Fin n) (Fin n) K) {B : ℝ}
    (hA : ∀ i j, v (A i j) ≤ B) : v A.det ≤ B ^ n := by
  rw [Matrix.det_apply']
  refine (boolean_component_weight.apply_sum_le_sup Finset.univ_nonempty).trans
    (Finset.sup'_le _ _ fun σ _ => ?_)
  rw [map_mul, absval_perm_sign_eq_one, one_mul, map_prod]
  calc ∏ i, v (A (σ i) i) ≤ ∏ _i : Fin n, B :=
        Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun i _ => hA _ _
    _ = B ^ n := by simp

private lemma absval_updateCol_entry_bound {n : ℕ} (v : AbsoluteValue K ℝ) (A : Matrix (Fin n) (Fin n) K)
    (i : Fin n) (e : Fin n → K) (he : ∀ l, v (e l) ≤ 1) {B : ℝ} (hB : 1 ≤ B)
    (hA : ∀ l k, v (A l k) ≤ B) (l k : Fin n) : v (A.updateCol i e l k) ≤ B := by
  rw [Matrix.updateCol_apply]
  split_ifs
  · exact (he l).trans hB
  · exact hA l k

variable [AdmissibleAbsValues K]

private lemma power_has_finite_mul_support (x : K) (D : ℕ) :
    (fun v : nonarchAbsVal (K := K) => max (v.val x) 1 ^ D).HasFiniteMulSupport := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Function.HasFiniteMulSupport]
  refine Set.Finite.subset (AdmissibleAbsValues.hasFiniteMulSupport hx) fun v boolean_component_weight => ?_
  rw [Function.mem_mulSupport] at boolean_component_weight ⊢
  intro h
  apply boolean_component_weight
  simp [h]

private lemma sup_has_finite_mul_support_absolute_value_height_bounds {ι : Type} [Finite ι] {y : ι → K} (hy : y ≠ 0) :
    (fun v : nonarchAbsVal (K := K) => ⨆ j, v.val (y j)).HasFiniteMulSupport := by
  obtain ⟨j₀, sieve_bound⟩ := Function.ne_iff.mp hy
  have hfin : (⋃ j : {j // y j ≠ 0},
      Function.mulSupport fun v : nonarchAbsVal (K := K) => v.val (y j)).Finite :=
    Set.finite_iUnion fun j => AdmissibleAbsValues.hasFiniteMulSupport j.prop
  refine hfin.subset fun v boolean_component_weight => ?_
  by_contra hnot
  have h1 : ∀ j, y j ≠ 0 → v.val (y j) = 1 := fun j hj => by
    by_contra h
    exact hnot (Set.mem_iUnion.mpr ⟨⟨j, hj⟩, Function.mem_mulSupport.mpr h⟩)
  apply Function.mem_mulSupport.mp boolean_component_weight
  have : Nonempty ι := ⟨j₀⟩
  refine le_antisymm (ciSup_le fun j => ?_) ?_
  · rcases eq_or_ne (y j) 0 with h | h
    · simp [h]
    · exact (h1 j h).le
  · exact le_ciSup_of_le (Finite.bddAbove_range _) j₀ (h1 j₀ sieve_bound).ge

private lemma mul_height_bound_absolute_value_height_bounds {ι κ : Type} [Finite ι] [Fintype κ] (y : ι → K)
    (z : κ → K) {C : ℝ} (hC : 1 ≤ C) (D : ℕ)
    (gauss_theta_result : ∀ v : AbsoluteValue K ℝ, ∀ j, v (y j) ≤ C * ∏ c, max (v (z c)) 1 ^ D)
    (hnon : ∀ v : AbsoluteValue K ℝ, IsNonarchimedean v → ∀ j,
      v (y j) ≤ ∏ c, max (v (z c)) 1 ^ D) :
    mulHeight y ≤ C ^ totalWeight K * ∏ c, mulHeight₁ (z c) ^ D := by
  have hR : 1 ≤ C ^ totalWeight K * ∏ c, mulHeight₁ (z c) ^ D :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC)
      (Finset.one_le_prod₀ fun c _ => one_le_pow₀ (one_le_mulHeight₁ _))
  rcases eq_or_ne y 0 with rfl | hy
  · simpa using hR
  have : Nonempty ι := (Function.ne_iff.mp hy).nonempty
  have nonlattice_tuple_shift : ∀ c, (fun v : nonarchAbsVal (K := K) => max (v.val (z c)) 1).HasFiniteMulSupport :=
    fun c => by simpa using power_has_finite_mul_support (z c) 1
  have h_finite_set : (fun v : nonarchAbsVal (K := K) =>
      ∏ c, max (v.val (z c)) 1 ^ D).HasFiniteMulSupport :=
    Function.HasFiniteMulSupport.prod (fun c => power_has_finite_mul_support (z c) D) _
  have e1 : (archAbsVal.map fun v => C * ∏ c, max (v (z c)) 1 ^ D).prod =
      C ^ totalWeight K * ∏ c, (archAbsVal.map fun v => max (v (z c)) 1).prod ^ D := by
    rw [Multiset.prod_map_mul, Multiset.prod_map_prod]
    simp [Multiset.prod_map_pow, totalWeight]
  have e2 : ∏ᶠ v : nonarchAbsVal (K := K), ∏ c, max (v.val (z c)) 1 ^ D =
      ∏ c, (∏ᶠ v : nonarchAbsVal (K := K), max (v.val (z c)) 1) ^ D := by
    rw [finprod_prod_comm _ _ fun c _ => power_has_finite_mul_support (z c) D]
    exact Finset.prod_congr rfl fun c _ => (finprod_pow (nonlattice_tuple_shift c) D).symm
  rw [mulHeight_eq hy]
  calc (archAbsVal.map fun v => ⨆ j, v (y j)).prod * ∏ᶠ v : nonarchAbsVal, ⨆ j, v.val (y j)
      ≤ (archAbsVal.map fun v => C * ∏ c, max (v (z c)) 1 ^ D).prod *
          ∏ᶠ v : nonarchAbsVal (K := K), ∏ c, max (v.val (z c)) 1 ^ D := by
        refine mul_le_mul ?_ ?_ ?_ ?_
        · exact Multiset.prod_map_le_prod_map₀ _ _
            (fun v _ => Real.iSup_nonneg_of_nonnegHomClass v _)
            fun v _ => ciSup_le (gauss_theta_result v)
        · exact finprod_le_finprod₀ (sup_has_finite_mul_support_absolute_value_height_bounds hy)
            (fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _) h_finite_set
            fun v => ciSup_le (hnon v.val (isNonarchimedean _ v.prop))
        · exact finprod_nonneg fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _
        · exact Multiset.prod_map_nonneg fun v _ => by positivity
    _ = C ^ totalWeight K * ∏ c, mulHeight₁ (z c) ^ D := by
        rw [e1, e2]
        simp only [Height.mulHeight₁_eq, mul_pow, Finset.prod_mul_distrib]
        ring

theorem solution_height_bound_absolute_value_height_bounds_2 : solution_height_bound_absolute_value_height_bounds_3 := by
  intro F _ _ n b κ _ P hP z t det_bound_divisibility h_aeval_eq_zero
  set M : Matrix (Fin n) (Fin n) F := Matrix.of fun l i => aeval z (P l i) with hM
  set e : Fin n → F := fun l => if (l : ℕ) = 0 then 1 else 0 with he
  have m_eq_n_mul_two_t : Matrix.mulVec M t = e := by
    ext l
    simp [Matrix.mulVec, dotProduct, hM, he, h_aeval_eq_zero l]
  have h_val_bound_3 : Matrix.cramer M e = M.det • t := by
    have hunit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr det_bound_divisibility)
    apply Matrix.mulVec_injective_iff_isUnit.mpr hunit
    rw [Matrix.mulVec_cramer, Matrix.mulVec_smul, m_eq_n_mul_two_t]
  let y : Fin (n + 1) → F := Fin.cons M.det fun i => (M.updateCol i e).det
  have hy : y = M.det • (Fin.cons 1 t : Fin (n + 1) → F) := by
    ext j
    cases j using Fin.cases with
    | zero => simp [y]
    | succ i =>
      have := congrFun h_val_bound_3 i
      rw [Matrix.cramer_apply] at this
      simp [y, this]
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ v : AbsoluteValue F ℝ, ∀ l, v (e l) ≤ 1 := by
    intro v l
    simp only [he]
    split_ifs <;> simp
  set D := b * n with hD
  set C : ℝ := (n.factorial : ℝ) * 2 ^ D with h_c_def_3
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le (by exact_mod_cast n.factorial_pos)
    (one_le_pow₀ one_le_two)
  have hMb : ∀ v : AbsoluteValue F ℝ, 1 ≤ ∏ c, max (v (z c)) 1 ^ b :=
    fun v => Finset.one_le_prod₀ fun _ _ => one_le_pow₀ (le_max_right _ _)
  have house_pow_le_pow_house : ∀ v : AbsoluteValue F ℝ,
      (∏ c, max (v (z c)) 1 ^ b) ^ n = ∏ c, max (v (z c)) 1 ^ D := by
    intro v
    rw [← Finset.prod_pow]
    simp_rw [← pow_mul]
    rfl
  have gauss_theta_result : ∀ v : AbsoluteValue F ℝ, ∀ j, v (y j) ≤ C * ∏ c, max (v (z c)) 1 ^ D := by
    intro v j
    have hB : 1 ≤ 2 ^ b * ∏ c, max (v (z c)) 1 ^ b :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (hMb v)
    have h_p_divides : ∀ l i, v (M l i) ≤ 2 ^ b * ∏ c, max (v (z c)) 1 ^ b :=
      fun l i => absval_aeval_bound v (hP l i) z
    have key : v (y j) ≤ n.factorial * (2 ^ b * ∏ c, max (v (z c)) 1 ^ b) ^ n := by
      cases j using Fin.cases with
      | zero => simpa [y] using absval_det_bound v M h_p_divides
      | succ i =>
        simpa [y] using absval_det_bound v _ (absval_updateCol_entry_bound v M i e (homogeneous_form_eval_diophantine_approximation_main_2 v) hB h_p_divides)
    calc v (y j) ≤ n.factorial * (2 ^ b * ∏ c, max (v (z c)) 1 ^ b) ^ n := key
      _ = C * ∏ c, max (v (z c)) 1 ^ D := by
        rw [mul_pow, house_pow_le_pow_house, ← pow_mul, h_c_def_3, hD]
        ring
  have hnon : ∀ v : AbsoluteValue F ℝ, IsNonarchimedean v → ∀ j,
      v (y j) ≤ ∏ c, max (v (z c)) 1 ^ D := by
    intro v boolean_component_weight j
    have h_p_divides : ∀ l i, v (M l i) ≤ ∏ c, max (v (z c)) 1 ^ b :=
      fun l i => absval_aeval_bound_nonarchimedean boolean_component_weight (hP l i).1 z
    rw [← house_pow_le_pow_house]
    cases j using Fin.cases with
    | zero => simpa [y] using absval_det_bound_nonarchimedean boolean_component_weight M h_p_divides
    | succ i =>
      simpa [y] using absval_det_bound_nonarchimedean boolean_component_weight _
        (absval_updateCol_entry_bound v M i e (homogeneous_form_eval_diophantine_approximation_main_2 v) (hMb v) h_p_divides)
  have h_lifting_valuation_bound := mul_height_bound_absolute_value_height_bounds y z hC D gauss_theta_result hnon
  have log_height_eq : logHeight y ≤ totalWeight F * log C + D * ∑ c, logHeight₁ (z c) := by
    rw [logHeight_eq_log_mulHeight]
    calc log (mulHeight y) ≤ log (C ^ totalWeight F * ∏ c, mulHeight₁ (z c) ^ D) :=
          log_le_log (mulHeight_pos y) h_lifting_valuation_bound
      _ = totalWeight F * log C + D * ∑ c, logHeight₁ (z c) := by
          rw [log_mul (by positivity) (by positivity), log_pow,
            log_prod (fun c _ => by positivity)]
          simp [log_pow, logHeight₁_eq_log_mulHeight₁, Finset.mul_sum]
  have hw : (totalWeight F : ℝ) = finrank ℚ F := by
    rw [NumberField.totalWeight_eq_finrank]
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hCK : n.factorial * 2 ^ D ≤ factorial_power_bound_absolute_value_height_bounds n b := by
    unfold factorial_power_bound_absolute_value_height_bounds
    refine Nat.mul_le_mul (Nat.factorial_le (Nat.le_succ n))
      (Nat.pow_le_pow_right (by norm_num) ?_)
    rw [hD, Nat.mul_comm]
    exact Nat.le_add_right_of_le (Nat.le_add_right _ _)
  have prod_ne_zero_2 : D ≤ factorial_power_bound_absolute_value_height_bounds n b :=
    calc D ≤ 2 ^ D := Nat.lt_two_pow_self.le
      _ ≤ n.factorial * 2 ^ D := Nat.le_mul_of_pos_left _ n.factorial_pos
      _ ≤ factorial_power_bound_absolute_value_height_bounds n b := hCK
  have h_log_bound_29 : log C ≤ factorial_power_bound_absolute_value_height_bounds n b := by
    calc log C ≤ C := (log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      _ ≤ factorial_power_bound_absolute_value_height_bounds n b := by rw [h_c_def_3]; exact_mod_cast hCK
  have hS0 : 0 ≤ (∑ c, logHeight₁ (z c)) / finrank ℚ F := by positivity
  have h_factorial_bound : (D : ℝ) ≤ factorial_power_bound_absolute_value_height_bounds n b := by exact_mod_cast prod_ne_zero_2
  have hcons : logHeight (Fin.cons (α := fun _ => F) 1 t) = logHeight y := by
    rw [hy, logHeight_smul_eq_logHeight _ det_bound_divisibility]
  unfold log_height_with_unit
  rw [hcons, ← Finset.sum_div]
  calc logHeight y / finrank ℚ F
      ≤ (finrank ℚ F * log C + D * ∑ c, logHeight₁ (z c)) / finrank ℚ F := by
        rw [hw] at log_height_eq
        exact div_le_div_of_nonneg_right log_height_eq hd.le
    _ = log C + D * ((∑ c, logHeight₁ (z c)) / finrank ℚ F) := by
        field_simp
    _ ≤ factorial_power_bound_absolute_value_height_bounds n b * ((∑ c, logHeight₁ (z c)) / finrank ℚ F + 1) := by
        rw [mul_add, mul_one]
        nlinarith [mul_le_mul_of_nonneg_right h_factorial_bound hS0]

end absolute_value_height_bounds

end valuation_height_bounds_4
