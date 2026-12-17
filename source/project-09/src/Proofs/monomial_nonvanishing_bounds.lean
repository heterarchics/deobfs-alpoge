import Proofs.adjugate_height_bound_2

noncomputable section

namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.adjugate_height_bound

open NumberField Height MvPolynomial Module

namespace monomial_eval_nonvanishing_and_degree_bounds

variable {F : Type} [Field F]

theorem single_in_finsupp_set (hM : antidiagonal_card_bound_prop) {q : ℕ} (k : Fin q) (D : ℕ) : Finsupp.single k D ∈ antidiagonal_finsupp q D :=
  ((hM q D).1 _).2 (Finsupp.degree_single k D)

theorem nonvanishing_eval_from_algebraic_independence {q : ℕ} {ι : Type} (f : ι → MvPolynomial (Fin q) F)
    (hz : ∀ t : Fin q → AlgebraicClosure F, (∀ a, aeval t (f a) = 0) → t = 0) {x : Fin q → F} (hx : x ≠ 0) :
    (fun a => eval x (f a)) ≠ 0 := by
  intro h
  apply hx
  have ht := hz (algebraMap F (AlgebraicClosure F) ∘ x) fun a => by
    have ha : eval x (f a) = 0 := congrFun h a
    rw [aeval_algebraMap_apply]
    simp [ha]
  funext k
  simpa using congrFun ht k

theorem monomial_eval_nonvanishing_monomial_eval_nonvanishing_and_degree_bounds (hM : antidiagonal_card_bound_prop) {q D : ℕ} {x : Fin q → F} (hx : x ≠ 0) :
    (fun μ : antidiagonal_finsupp q D => eval x (monomial μ.1 (1 : F))) ≠ 0 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
  replace hk : x k ≠ 0 := hk
  intro h
  have h1 := congrFun h ⟨_, single_in_finsupp_set hM k D⟩
  simp [eval_monomial] at h1
  exact hk h1.1

theorem monomial_product_coeff_support {q : ℕ} {ι : Type} (f : ι → MvPolynomial (Fin q) F) (s : Fin q →₀ ℕ) (a : ι)
    (ν : Fin q →₀ ℕ) :
    (monomial s 1 * f a).coeff ν = 0 ∨
      ∃ p : Σ i, (f i).support, (monomial s 1 * f a).coeff ν = (f p.1).coeff p.2 := by
  rw [coeff_monomial_mul']
  split_ifs
  · by_cases h : (f a).coeff (ν - s) = 0
    · left
      simp [h]
    · right
      exact ⟨⟨a, ⟨ν - s, mem_support_iff.mpr h⟩⟩, by simp⟩
  · left
    rfl

theorem coeff_x_pow_d_is_single (hM : antidiagonal_card_bound_prop) {q : ℕ} (k : Fin q) (D : ℕ) :
    (fun ν : antidiagonal_finsupp q D => (X k ^ D : MvPolynomial (Fin q) F).coeff ν.1) =
      Pi.single (⟨Finsupp.single k D, single_in_finsupp_set hM k D⟩ : antidiagonal_finsupp q D) 1 := by
  classical
  funext ν
  rw [coeff_X_pow, Pi.single_apply]
  by_cases h : ν = ⟨Finsupp.single k D, single_in_finsupp_set hM k D⟩
  · subst h
    simp
  · have h' : Finsupp.single k D ≠ ν.1 := fun h' => h (Subtype.ext h'.symm)
    simp [h, h']

theorem m_le_degree_bound_explicit {q m : ℕ} (hq : 0 < q) (hm : 0 < m) : m ≤ power_tower_base q m ∧ 2 ≤ power_tower_base q m := by
  have h1 : m ≤ m ^ 2 ^ q := Nat.le_self_pow (by positivity) m
  have h2 : m ^ 2 ^ q ≤ q * m ^ 2 ^ q := Nat.le_mul_of_pos_left _ hq
  have h3 : 1 ≤ q * m ^ 2 ^ q := Nat.mul_pos hq (by positivity)
  unfold power_tower_base
  omega

theorem lift_linear_offset_bound {q m R : ℕ} (hq : 0 < q) (hm : 0 < m) (hR : R ≤ (power_tower_base q m + 1) ^ (q - 1)) {c d : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    ((R - 1 : ℕ) : ℝ) * c + 2 * d * (R : ℝ) ^ 2 + d * Real.log R ≤ power_tower_exp q m * (c + d) := by
  set N := power_tower_base q m + 1
  have hN : 3 ≤ N := by have := (m_le_degree_bound_explicit hq hm).2; omega
  have house_pow_le_pow_house : N ^ (q - 1) ≤ N ^ (2 * q) := Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : R - 1 ≤ power_tower_exp q m := by
    show R - 1 ≤ N ^ (2 * q)
    omega
  have h2 : 3 * R ^ 2 ≤ power_tower_exp q m := by
    have hsq : R ^ 2 ≤ N ^ (2 * (q - 1)) := by
      rw [pow_mul']
      exact Nat.pow_le_pow_left hR 2
    have h_sub_ne_zero : 3 ≤ N ^ 2 := by nlinarith
    calc 3 * R ^ 2 ≤ N ^ 2 * N ^ (2 * (q - 1)) := Nat.mul_le_mul h_sub_ne_zero hsq
      _ = power_tower_exp q m := by
        unfold power_tower_exp
        rw [← pow_add]
        congr 1
        omega
  have nonvanishing_log_representation : Real.log R ≤ (R : ℝ) ^ 2 := by
    have hl : Real.log R ≤ R := Real.log_le_self (Nat.cast_nonneg R)
    have valuation_compat : (R : ℝ) ≤ (R : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos R with h | h
      · simp [h]
      · have : (1 : ℝ) ≤ R := by exact_mod_cast h
        nlinarith
    linarith
  have h_coeff_eq_4 : ((R - 1 : ℕ) : ℝ) ≤ power_tower_exp q m := by exact_mod_cast h1
  have h2' : 3 * (R : ℝ) ^ 2 ≤ power_tower_exp q m := by exact_mod_cast h2
  nlinarith [mul_le_mul_of_nonneg_right h_coeff_eq_4 hc, mul_le_mul_of_nonneg_left nonvanishing_log_representation hd,
    mul_le_mul_of_nonneg_left h2' hd]

end monomial_eval_nonvanishing_and_degree_bounds

open monomial_eval_nonvanishing_and_degree_bounds in
theorem is_adjugate_height_bound : monomial_eval_nonvanishing_and_degree_bounds := by
  intro hN hM theta_span_submodule h_param_15 h_intro_26 h_transfer_step h_approx_monotone q m ι F _ _ _ f hf hz x
  classical
  have hc : 0 ≤ log_height_of_polynomial_family f := logHeight_nonneg _
  have h0 : 0 ≤ logHeight (fun a => eval x (f a)) + power_tower_exp q m * (log_height_of_polynomial_family f + finrank ℚ F) := by
    have := logHeight_nonneg (fun a => eval x (f a))
    positivity
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using h0
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rw [logHeight_eq_zero_of_subsingleton x]
    simpa using h0
  by_cases hx : x = 0
  · subst hx
    rw [logHeight_zero]
    simpa using h0
  obtain ⟨tau_eval_bound, -⟩ := m_le_degree_bound_explicit hq hm
  set E := power_tower_base q m
  set R := (antidiagonal_finsupp q E).card
  set d := (finrank ℚ F : ℝ) with hd
  let e : antidiagonal_finsupp q (E - m) × ι → MvPolynomial (Fin q) F := fun p => monomial p.1.1 1 * f p.2
  have he : ∀ b, (e b).IsHomogeneous E := fun b => by
    have h1 : (monomial b.1.1 (1 : F)).IsHomogeneous (E - m) :=
      isHomogeneous_monomial _ (((hM q (E - m)).1 _).1 b.1.2)
    simpa [Nat.sub_add_cancel tau_eval_bound] using h1.mul (hf b.2)
  obtain ⟨if_then_pick, det_bound_divisibility⟩ := h_param_15 F q E _ e he (theta_span_submodule hN q m ι F f hq hf hz)
  set M := Matrix.of fun μ ν : antidiagonal_finsupp q E => (e (if_then_pick μ)).coeff ν
  let w : antidiagonal_finsupp q E → F := fun μ => eval x (e (if_then_pick μ))
  let A : Fin q × antidiagonal_finsupp q E → F := fun p => M.adjugate ⟨Finsupp.single p.1 E, single_in_finsupp_set hM p.1 E⟩ p.2
  have fiber_product_construction : M.det • x ^ E = fun k => ∑ μ, A (k, μ) * w μ := by
    funext k
    have h1 := congrArg (eval x) (h_intro_26 F q E _ e if_then_pick he (X k ^ E) (isHomogeneous_X_pow _ _))
    simp only [map_mul, eval_C, map_pow, eval_X, map_sum] at h1
    rw [Pi.smul_apply, Pi.pow_apply, smul_eq_mul, h1, coeff_x_pow_d_is_single hM k E, Matrix.single_one_vecMul]
    rfl
  have h_linear_map_2 : (E : ℝ) * logHeight x ≤ d * Real.log R + logHeight A + logHeight w := by
    rw [← logHeight_pow, ← logHeight_smul_eq_logHeight _ det_bound_divisibility, fiber_product_construction, hd, ← totalWeight_eq_finrank]
    simpa [Nat.card_eq_fintype_card, Fintype.card_coe] using logHeight_linearMap_apply_le A w
  have hA : logHeight A ≤ ((R - 1 : ℕ) : ℝ) * log_height_of_polynomial_family f + 2 * d * (R : ℝ) ^ 2 := by
    have h1 : logHeight A ≤ logHeight (fun p : antidiagonal_finsupp q E × antidiagonal_finsupp q E => M.adjugate p.1 p.2) :=
      logHeight_comp_le (fun p : Fin q × antidiagonal_finsupp q E => ((⟨Finsupp.single p.1 E, single_in_finsupp_set hM p.1 E⟩ :
        antidiagonal_finsupp q E), p.2)) (fun p : antidiagonal_finsupp q E × antidiagonal_finsupp q E => M.adjugate p.1 p.2)
    have h2 := h_transfer_step F (antidiagonal_finsupp q E) (Σ a, (f a).support) M (fun p => (f p.1).coeff p.2)
      (fun μ ν => monomial_product_coeff_support f (if_then_pick μ).1.1 (if_then_pick μ).2 ν.1) det_bound_divisibility
    rw [Fintype.card_coe] at h2
    exact h1.trans h2
  have hw : logHeight w ≤ ((E - m : ℕ) : ℝ) * logHeight x + logHeight (fun a => eval x (f a)) := by
    have h1 : logHeight w ≤ logHeight (fun p : antidiagonal_finsupp q (E - m) × ι =>
        eval x (monomial p.1.1 (1 : F)) * eval x (f p.2)) := by
      have hcomp : w = (fun p : antidiagonal_finsupp q (E - m) × ι => eval x (monomial p.1.1 (1 : F)) * eval x (f p.2)) ∘ if_then_pick :=
        funext fun μ => map_mul _ _ _
      rw [hcomp]
      exact logHeight_comp_le _ _
    rw [logHeight_fun_mul_eq (monomial_eval_nonvanishing_monomial_eval_nonvanishing_and_degree_bounds hM hx) (nonvanishing_eval_from_algebraic_independence f hz hx)] at h1
    linarith [h_approx_monotone F q (E - m) x]
  have hconst := lift_linear_offset_bound hq hm ((hM q E).2 hq) hc (Nat.cast_nonneg (finrank ℚ F))
  rw [Nat.cast_sub tau_eval_bound] at hw
  nlinarith

end bounded_height_framework.decomposition_data_divisor_weight_renamings.adjugate_height_bound
