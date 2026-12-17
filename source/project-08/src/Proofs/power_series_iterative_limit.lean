module
public import Proofs.coeff_vanishing_properties

@[expose] public section

namespace valuation_height_bounds_4

open PowerSeries

section section_name_9

variable {R : Type*} [CommRing R] (s r₁ r₀ c : R) (seq_2 : ℕ → R)

private noncomputable def power_series_iterative_approx : ℕ → R⟦X⟧
  | 0 => X
  | k + 1 => power_series_iterative_approx k + C (-(seq_2 (k + 2) *
      coeff (k + 3) (schwarzian_like_expression s r₁ r₀ c (power_series_iterative_approx k)))) * X ^ (k + 2)

private lemma power_series_iterative_step_difference (k : ℕ) :
    power_series_iterative_approx s r₁ r₀ c seq_2 (k + 1) - power_series_iterative_approx s r₁ r₀ c seq_2 k =
      C (-(seq_2 (k + 2) * coeff (k + 3) (schwarzian_like_expression s r₁ r₀ c (power_series_iterative_approx s r₁ r₀ c seq_2 k)))) *
        X ^ (k + 2) := by
  rw [power_series_iterative_approx]; ring

private lemma power_series_iterative_congruence {k l : ℕ} (h : k ≤ l) :
    X ^ (k + 2) ∣ power_series_iterative_approx s r₁ r₀ c seq_2 l - power_series_iterative_approx s r₁ r₀ c seq_2 k := by
  induction l, h using Nat.le_induction with
  | base => simp
  | succ l exists_compatible_beta ih =>
    have e : power_series_iterative_approx s r₁ r₀ c seq_2 (l + 1) - power_series_iterative_approx s r₁ r₀ c seq_2 k =
        (power_series_iterative_approx s r₁ r₀ c seq_2 (l + 1) - power_series_iterative_approx s r₁ r₀ c seq_2 l) +
          (power_series_iterative_approx s r₁ r₀ c seq_2 l - power_series_iterative_approx s r₁ r₀ c seq_2 k) := by ring
    rw [e, power_series_iterative_step_difference]
    exact dvd_add (Dvd.dvd.mul_left (pow_dvd_pow X (by omega)) _) ih

private lemma power_series_iterative_mod_x_sq (k : ℕ) : X ^ 2 ∣ power_series_iterative_approx s r₁ r₀ c seq_2 k - X := by
  have := power_series_iterative_congruence s r₁ r₀ c seq_2 (Nat.zero_le k)
  simpa [power_series_iterative_approx] using this

private lemma x_sq_div_implies_x_div {ψ : R⟦X⟧} (h : X ^ 2 ∣ ψ - X) : X ∣ ψ := by
  have : ψ = (ψ - X) + X := by ring
  rw [this]
  exact dvd_add ((dvd_pow_self X two_ne_zero).trans h) (dvd_refl X)

private lemma x_sq_div_coefficient_characterization {ψ : R⟦X⟧} (h : X ^ 2 ∣ ψ - X) :
    constantCoeff ψ = 0 ∧ coeff 1 ψ = 1 := by
  rw [X_pow_dvd_iff] at h
  have h0 := h 0 (by norm_num)
  have h1 := h 1 (by norm_num)
  simp only [map_sub, coeff_zero_eq_constantCoeff_apply, constantCoeff_X, sub_zero,
    coeff_one_X] at h0 h1
  exact ⟨h0, sub_eq_zero.1 h1⟩

variable (hL : ∀ n, 2 ≤ n → coefficient_formula_valuation_height_bounds_5 s r₀ n * seq_2 n = 1)
include hL

private lemma power_series_coefficient_divisibility (k : ℕ) :
    X ^ (k + 3) ∣ schwarzian_like_expression s r₁ r₀ c (power_series_iterative_approx s r₁ r₀ c seq_2 k) := by
  induction k with
  | zero => simpa [power_series_iterative_approx] using x3_divides_polynomial s r₁ r₀ c
  | succ k ih =>
    obtain ⟨h0, h1⟩ := x_sq_div_coefficient_characterization (power_series_iterative_mod_x_sq s r₁ r₀ c seq_2 k)
    set A := power_series_iterative_approx s r₁ r₀ c seq_2 k
    set δ := -(seq_2 (k + 2) * coeff (k + 3) (schwarzian_like_expression s r₁ r₀ c A))
    have hA : power_series_iterative_approx s r₁ r₀ c seq_2 (k + 1) = A + C δ * X ^ (k + 2) := by
      rw [power_series_iterative_approx]
    have hd := operator_increases_divisibility s r₁ r₀ c
      (x_sq_div_implies_x_div (power_series_iterative_mod_x_sq s r₁ r₀ c seq_2 (k + 1)))
      (x_sq_div_implies_x_div (power_series_iterative_mod_x_sq s r₁ r₀ c seq_2 k)) (k + 2)
      (by rw [power_series_iterative_step_difference]; exact Dvd.intro_left _ rfl)
    rw [X_pow_dvd_iff] at ih hd ⊢
    intro m hm
    rcases Nat.lt_or_ge m (k + 3) with hm' | hm'
    · have := hd m hm'
      rw [map_sub, ih m hm', sub_zero] at this
      exact this
    · have main_conjunction_third_group_holds : m = k + 3 := by omega
      subst main_conjunction_third_group_holds
      rw [hA, show k + 1 + 2 = k +    2 + 1 by ring,
        coeff_perturbation_public s r₁ r₀               c h0 h1 (by omega) δ]
      simp only [δ]
      have := hL (k + 2) (by omega)
      linear_combination (-(coeff     (k + 2 + 1) (schwarzian_like_expression s r₁ r₀ c A))) * this


private noncomputable def power_series_limit : R⟦X⟧ :=
  PowerSeries.mk fun n => coeff n (power_series_iterative_approx s r₁ r₀ c seq_2 n)

omit hL in
private lemma power_series_limit_congruence (k : ℕ) :
    X ^ (k + 2) ∣ power_series_limit s r₁ r₀ c seq_2 - power_series_iterative_approx s r₁ r₀ c seq_2 k := by
  rw [X_pow_dvd_iff]
  intro m hm
  rw [map_sub, power_series_limit, coeff_mk, sub_eq_zero]
  rcases le_total m k with h | h
  · have := power_series_iterative_congruence s r₁ r₀ c seq_2 h
    rw [X_pow_dvd_iff] at this
    exact (sub_eq_zero.1 (by simpa using this m (by omega))).symm
  · have := power_series_iterative_congruence s r₁ r₀ c seq_2 h
    rw [X_pow_dvd_iff] at this
    exact sub_eq_zero.1 (by simpa using this m (by omega))

omit hL in
private lemma power_series_limit_mod_x_sq : X ^ 2 ∣ power_series_limit s r₁ r₀ c seq_2 - X := by
  have h := dvd_add (power_series_limit_congruence s r₁ r₀ c seq_2 0) (power_series_iterative_mod_x_sq s r₁ r₀ c seq_2 0)
  simpa using h

private lemma vanishes_on_special_series : schwarzian_like_expression s r₁ r₀ c (power_series_limit s r₁ r₀ c seq_2) = 0 := by
  ext m
  have hd := operator_increases_divisibility s r₁ r₀ c (x_sq_div_implies_x_div (power_series_limit_mod_x_sq s r₁ r₀ c seq_2))
    (x_sq_div_implies_x_div (power_series_iterative_mod_x_sq s r₁ r₀ c seq_2 m)) (m + 2) (power_series_limit_congruence s r₁ r₀ c seq_2 m)
  have ha := power_series_coefficient_divisibility s r₁ r₀ c seq_2 hL m
  rw [X_pow_dvd_iff] at hd ha
  have := hd m (by omega)
  rw [map_sub, ha m (by omega), sub_zero] at this
  rw [map_zero]; exact this

private lemma kernel_uniqueness {ψ φ : R⟦X⟧} (hψ : X ^ 2 ∣ ψ - X) (hφ : X ^ 2 ∣ φ - X)
    (h_homogeneous_psi : schwarzian_like_expression s r₁ r₀ c ψ = 0) (h_phi_compat : schwarzian_like_expression s r₁ r₀ c φ = 0) : ψ = φ := by
  have key : ∀ n, X ^ (n + 2) ∣ ψ - φ := by
    intro n
    induction n with
    | zero =>
      have : ψ - φ = (ψ - X) - (φ - X) := by ring
      rw [this]; exact dvd_sub hψ hφ
    | succ n ih =>
      set δ := coeff (n + 2) (ψ - φ)
      obtain ⟨h0, h1⟩ := x_sq_div_coefficient_characterization hφ
      have hφ' : X ^ 2 ∣ (φ + C δ * X ^ (n + 2)) - X := by
        have : (φ + C δ * X ^ (n + 2)) - X = (φ - X) + C δ * X ^ 2 * X ^ n := by ring
        rw [this]; exact dvd_add hφ (Dvd.dvd.mul_right (Dvd.intro_left _ rfl) _)
      have h_approx_bound_6 : X ^ (n + 2 + 1) ∣ ψ - (φ + C δ * X ^ (n + 2)) := by
        rw [X_pow_dvd_iff] at ih ⊢
        intro m hm
        rcases Nat.lt_or_ge m (n + 2) with h | h
        · have := ih m h
          simp only [map_sub, map_add, coeff_C_mul_X_pow] at this ⊢
          rw [ite_eq_right (by omega)]; simpa using this
        · have hm' : m = n + 2 := by omega
          rw [hm', map_sub, map_add, coeff_C_mul_X_pow, ite_eq_left rfl]
          simp only [δ, map_sub]
          ring
      have hd := operator_increases_divisibility s r₁ r₀ c (x_sq_div_implies_x_div hψ) (x_sq_div_implies_x_div hφ') _ h_approx_bound_6
      rw [X_pow_dvd_iff] at hd
      have h3 := hd (n + 2 + 1) (by omega)
      rw [map_sub, h_homogeneous_psi, coeff_perturbation_public s r₁ r₀ c h0 h1 (by omega) δ, h_phi_compat] at h3
      simp only [map_zero, zero_sub, zero_add, neg_eq_zero] at h3
      have hδ : δ = 0 := by
        have := hL (n + 2) (by omega)
        linear_combination (seq_2 (n + 2)) * h3 - δ * this
      rw [X_pow_dvd_iff] at ih ⊢
      intro m hm
      rcases Nat.lt_or_ge m (n + 2) with h | h
      · exact ih m h
      · have hm' : m = n + 2 := by omega
        subst hm'; exact hδ
  ext m
  have := key m
  rw [X_pow_dvd_iff] at this
  exact sub_eq_zero.1 (by simpa using this m (by omega))

end section_name_9


section Map

variable {R S : Type*} [CommRing R] [CommRing S]

private lemma derivative_commutes_with_ring_map (f : R →+* S) (ψ : R⟦X⟧) :
    d⁄dX (map f ψ) = map f (d⁄dX ψ) := by
  ext n; simp [coeff_derivative, coeff_map]

private lemma commutes_with_map_valuation_height_bounds_5 (f : R →+* S) (s r₁ r₀ c : R) (ψ : R⟦X⟧) :
    map f (schwarzian_like_expression s r₁ r₀ c ψ) = schwarzian_like_expression (f s) (f r₁) (f r₀) (f c) (map f ψ) := by
  simp only [schwarzian_like_expression, map_mul, map_add, map_sub, map_pow, derivative_commutes_with_ring_map, map_X, map_C,
    map_ofNat]

private lemma map_preserves_X_power_divisibility (f : R →+* S) {k : ℕ} {ψ : R⟦X⟧} (h : X ^ k ∣ ψ) :
    X ^ k ∣ map f ψ := by
  simpa [map_pow, map_X] using map_dvd (map f) h

end Map

private lemma derivative_of_constant_times_series {K : Type*} [CommRing K] (u : K) (f : K⟦X⟧) :
    d⁄dX (C u * f) = C u * d⁄dX f := by
  rw [Derivation.leibniz, derivative_C, smul_zero, add_zero, smul_eq_mul]

private lemma monomial_derivative_identity (K : Type) [Field K] {j₀ : ℤ} (hj : j₀ = 0 ∨ j₀ = 1728) (u : K)
    (ψ x y φ : K⟦X⟧) (hφ : φ = C u * ψ) (hx : x = C (j₀ : K) + X) (hy : y = C (j₀ : K) + φ) :
    (2 * d⁄dX φ * d⁄dX (d⁄dX (d⁄dX φ)) - 3 * d⁄dX (d⁄dX φ) ^ 2) *
        (x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) +
      d⁄dX φ ^ 4 * (y ^ 2 - 1968 * y + 2654208) * (x ^ 2 * (x - 1728) ^ 2) -
      d⁄dX φ ^ 2 * (x ^ 2 - 1968 * x + 2654208) * (y ^ 2 * (y - 1728) ^ 2) =
    C (u ^ 4) * schwarzian_like_expression (2 * (j₀ : K) - 1728) (2 * (j₀ : K) - 1968)
      ((j₀ : K) ^ 2 - 1968 * (j₀ : K) + 2654208) u ψ := by
  subst hφ hx hy
  simp only [derivative_of_constant_times_series, schwarzian_like_expression]
  rcases hj with rfl | rfl <;>
    simp only [Int.cast_zero, Int.cast_ofNat, map_zero, map_sub, map_mul, map_pow, map_add,
      map_ofNat] <;> ring

private lemma coeff_vanishing_of_polynomial_construction {s r₁ r₀ : ℚ} (q : ℕ → ℚ) (k : ℕ) :
    ∀ m i, m ≤ i → (coeff m (power_series_iterative_approx (Polynomial.C s) (Polynomial.C r₁) (Polynomial.C r₀)
      Polynomial.X (fun n => Polynomial.C (q n)) k)).coeff i = 0 := by
  induction k with
  | zero =>
    intro m i hmi
    rw [power_series_iterative_approx, coeff_X]
    split_ifs with h
    · subst h; rw [Polynomial.coeff_one, ite_eq_right (by omega)]
    · simp
  | succ k ih =>
    intro m i hmi
    rw [power_series_iterative_approx, map_add, coeff_C_mul_X_pow, Polynomial.coeff_add, ih m i hmi, zero_add]
    split_ifs with h
    · subst h
      rw [Polynomial.coeff_neg, Polynomial.coeff_C_mul,
        coeff_coeff_vanishing_recursive_step (hψ := ih) (k + 3) i (by omega), mul_zero, neg_zero]
    · simp

private lemma positivity_valuation_height_bounds_5 {s r₀ : ℚ} (hs : s ≠ 0) (hr : 0 < r₀) {n : ℕ} (hn : 2 ≤ n) :
    0 < coefficient_formula_valuation_height_bounds_5 s r₀ n := by
  have h2 : (2 : ℚ) ≤ n := by exact_mod_cast hn
  have h1 : (0 : ℚ) < (n : ℚ) - 1 := by linarith
  have h0 : (0 : ℚ) ≤ (n : ℚ) * ((n : ℚ) - 2) := mul_nonneg (by linarith) (by linarith)
  have h3 := mul_nonneg h0 (sq_nonneg s)
  unfold coefficient_formula_valuation_height_bounds_5
  exact mul_pos (mul_pos (by positivity) h1) (by linarith)

private lemma nonzero_at_special_j0 {j₀ : ℤ} (hj : j₀ = 0 ∨ j₀ = 1728) {n : ℕ} (hn : 2 ≤ n) :
    coefficient_formula_valuation_height_bounds_5 (2 * (j₀ : ℚ) - 1728) ((j₀ : ℚ) ^ 2 - 1968 * j₀ + 2654208) n ≠ 0 := by
  refine (positivity_valuation_height_bounds_5 ?_ ?_ hn).ne'
  · rcases hj with rfl | rfl <;> norm_num
  · rcases hj with rfl | rfl <;> norm_num

theorem main_result_valuation_height_bounds_5_6 : j_invariant_power_series_existence := by
  intro j₀ hj
  set sq : ℚ := 2 * (j₀ : ℚ) - 1728 with hsq
  set j_invariant_shift : ℚ := 2 * (j₀ : ℚ) - 1968 with h_j_coeff
  set j0_quadratic_expr : ℚ := (j₀ : ℚ) ^ 2 - 1968 * j₀ + 2654208 with cyclotomic_field_transfer
  set q : ℕ → ℚ := fun n => (coefficient_formula_valuation_height_bounds_5 sq j0_quadratic_expr n)⁻¹ with hq
  have h_coefficient_eq_2 : ∀ n, coefficient_formula_valuation_height_bounds_5 (Polynomial.C sq) (Polynomial.C j0_quadratic_expr) n =
      Polynomial.C (coefficient_formula_valuation_height_bounds_5 sq j0_quadratic_expr n) := by
    intro n
    simp only [coefficient_formula_valuation_height_bounds_5, map_mul, map_sub, map_pow, map_add, map_natCast, map_ofNat, map_one]
  have hL : ∀ n, 2 ≤ n → coefficient_formula_valuation_height_bounds_5 (Polynomial.C sq) (Polynomial.C j0_quadratic_expr) n *
      Polynomial.C (q n) = 1 := by
    intro n hn
    rw [h_coefficient_eq_2, ← map_mul, hq, mul_inv_cancel₀ (nonzero_at_special_j0 hj hn), map_one]
  set S := power_series_limit (Polynomial.C sq) (Polynomial.C j_invariant_shift) (Polynomial.C j0_quadratic_expr) Polynomial.X
    (fun n => Polynomial.C (q n)) with hS
  refine ⟨fun n => Polynomial.X * coeff n S, fun n => ?_, ?_⟩
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    obtain ⟨N, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    rw [Polynomial.coeff_X_mul, hS, power_series_limit, coeff_mk]
    exact coeff_vanishing_of_polynomial_construction q n n N (by omega)
  · intro K _ _ u φ hu
    set f : Polynomial ℚ →+* K := (Polynomial.aeval u).toRingHom with hf
    set alg_equiv_ext := map f S with h_psi_compat
    have hfC : ∀ a : ℚ, f (Polynomial.C a) = (a : K) := by
      intro a; simp [hf, Polynomial.aeval_C]
    have hfX : f Polynomial.X = u := by simp [hf]
    have hKsub : X ^ 2 ∣ alg_equiv_ext - X := by
      have := map_preserves_X_power_divisibility f (power_series_limit_mod_x_sq (Polynomial.C sq) (Polynomial.C j_invariant_shift)
        (Polynomial.C j0_quadratic_expr) Polynomial.X (fun n => Polynomial.C (q n)))
      simpa [map_sub, map_X] using this
    set extend_scalars_submodule_theta_series_lie_algebra : K := 2 * (j₀ : K) - 1728 with hsK
    set k_def_2 : K := 2 * (j₀ : K) - 1968 with h_k_def_3
    set set_j0_expr : K := (j₀ : K) ^ 2 - 1968 * (j₀ : K) + 2654208 with k_def_3
    have approximation_bound_transfer : f (Polynomial.C sq) = extend_scalars_submodule_theta_series_lie_algebra := by rw [hfC]; push_cast [hsq, hsK]; ring
    have h_map_c : f (Polynomial.C j_invariant_shift) = k_def_2 := by rw [hfC]; push_cast [h_j_coeff, h_k_def_3]; ring
    have h_const_map_eq : f (Polynomial.C j0_quadratic_expr) = set_j0_expr := by rw [hfC]; push_cast [cyclotomic_field_transfer, k_def_3]; ring
    have h_k_def_2 : schwarzian_like_expression extend_scalars_submodule_theta_series_lie_algebra k_def_2 set_j0_expr u alg_equiv_ext = 0 := by
      have := congrArg (map f) (vanishes_on_special_series (Polynomial.C sq) (Polynomial.C j_invariant_shift)
        (Polynomial.C j0_quadratic_expr) Polynomial.X (fun n => Polynomial.C (q n)) hL)
      rw [commutes_with_map_valuation_height_bounds_5, map_zero, approximation_bound_transfer, h_map_c, h_const_map_eq, hfX] at this
      exact this
    have hLK : ∀ n, 2 ≤ n → coefficient_formula_valuation_height_bounds_5 extend_scalars_submodule_theta_series_lie_algebra set_j0_expr n * (q n : K) = 1 := by
      intro n hn
      have e : coefficient_formula_valuation_height_bounds_5 extend_scalars_submodule_theta_series_lie_algebra set_j0_expr n = ((coefficient_formula_valuation_height_bounds_5 sq j0_quadratic_expr n : ℚ) : K) := by
        rw [← approximation_bound_transfer, ← h_const_map_eq, hfC, hfC]; simp [coefficient_formula_valuation_height_bounds_5]
      rw [e, hq]
      simp only [Rat.cast_inv]
      exact mul_inv_cancel₀ (Rat.cast_ne_zero.2 (nonzero_at_special_j0 hj hn))
    have huniq := fun {ψ} (h1 : X ^ 2 ∣ ψ - X) (h2 : schwarzian_like_expression extend_scalars_submodule_theta_series_lie_algebra k_def_2 set_j0_expr u ψ = 0) =>
      kernel_uniqueness extend_scalars_submodule_theta_series_lie_algebra k_def_2 set_j0_expr u (fun n => (q n : K)) hLK h1 hKsub h2 h_k_def_2
    have hcoeff : ∀ n, Polynomial.aeval u (Polynomial.X * coeff n S) = coeff n (C u * alg_equiv_ext) := by
      intro n; simp [coeff_C_mul, h_psi_compat, coeff_map, hf]
    simp only [hcoeff]
    have nonarch_absval_prop : (C (u ^ 4) : K⟦X⟧) ≠ 0 := by
      intro h; apply hu
      have := congrArg (coeff 0) h
      simpa using this
    constructor
    · rintro ⟨h0, h1, heq⟩
      set ψ := C u⁻¹ * φ with hψ
      have hφ : φ = C u * ψ := by
        rw [hψ, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hu, map_one, one_mul]
      have h_ih_result_3 : schwarzian_like_expression extend_scalars_submodule_theta_series_lie_algebra k_def_2 set_j0_expr u ψ = 0 := by
        have e := monomial_derivative_identity K hj u ψ _ _ φ hφ rfl rfl
        rw [heq _ _ rfl rfl, sub_self] at e
        exact (mul_eq_zero.1 e.symm).resolve_left nonarch_absval_prop
      have hsub : X ^ 2 ∣ ψ - X := by
        rw [X_pow_dvd_iff]
        intro m hm
        interval_cases m
        · simp [hψ, h0]
        · simp [hψ, coeff_C_mul, h1, hu]
      rw [hφ, huniq hsub h_ih_result_3]
      intro n; rfl
    · intro h
      have hφ : φ = C u * alg_equiv_ext := by ext n; exact h n
      obtain ⟨h0, h1⟩ := x_sq_div_coefficient_characterization hKsub
      refine ⟨by rw [hφ, map_mul, h0, mul_zero], by rw [hφ, coeff_C_mul, h1, mul_one], ?_⟩
      intro x y hx hy
      have e := monomial_derivative_identity K hj u alg_equiv_ext x y φ hφ hx hy
      rw [h_k_def_2, mul_zero] at e
      exact sub_eq_zero.1 e

end valuation_height_bounds_4
