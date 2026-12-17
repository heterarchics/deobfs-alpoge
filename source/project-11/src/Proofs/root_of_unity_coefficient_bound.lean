import Proofs.integral_closure_height
import Mathlib.RingTheory.RootsOfUnity.Complex

section

noncomputable section
namespace multivariate_polynomial_homogeneous.number_field_height_closure
open MvPolynomial

private theorem sum_of_primitive_root_powers {ω : ℂ} {n : ℕ} (hω : IsPrimitiveRoot ω n) {m a : ℕ}
    (hm : m < n) (ha : a < n) :
    ∑ j : Fin n, (ω ^ (m + (n - a))) ^ (j : ℕ) = if m = a then (n : ℂ) else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (ω ^ (m + (n - a))) ^ j)]
  split_ifs with h
  · subst h
    simp [Nat.add_sub_cancel' hm.le, hω.pow_eq_one]
  · have kernel_nonzero : ω ^ (m + (n - a)) ≠ 1 := by
      rw [Ne, hω.pow_eq_one_iff_dvd]
      rintro ⟨_ | _ | c, hc⟩
      · omega
      · omega
      · nlinarith [Nat.sub_le n a]
    rw [geom_sum_eq kernel_nonzero, ← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow, sub_self,
      zero_div]

private theorem multivariate_root_of_unity_sum_coefficient_extraction {σ : Type} [Fintype σ] [DecidableEq σ] (P : MvPolynomial σ ℤ)
    {ω : ℂ} {n : ℕ} (hω : IsPrimitiveRoot ω n) (hn : P.totalDegree < n) (a : σ →₀ ℕ)
    (ha : ∀ i, a i < n) (r : ℂ) :
    ∑ j : σ → Fin n, aeval (fun i => r * ω ^ (j i : ℕ)) P * ∏ i, (ω ^ (n - a i)) ^ (j i : ℕ) =
      (n : ℂ) ^ Fintype.card σ * (∏ i, r ^ a i) * (P.coeff a : ℂ) := by
  have hd : ∀ d ∈ P.support, ∀ i, d i < n := fun d hdP i =>
    ((Finsupp.le_degree i d).trans (le_totalDegree hdP)).trans_lt hn
  have key : ∀ d ∈ P.support, ∑ j : σ → Fin n,
      (∏ i, (r * ω ^ (j i : ℕ)) ^ d i) * ∏ i, (ω ^ (n - a i)) ^ (j i : ℕ) =
      ∏ i, (r ^ d i * if d i = a i then (n : ℂ) else 0) := by
    intro d hdP
    simp only [← sum_of_primitive_root_powers hω (hd d hdP _) (ha _), Finset.mul_sum]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by ring
  calc _ = ∑ d ∈ P.support, (P.coeff d : ℂ) * ∑ j : σ → Fin n,
          (∏ i, (r * ω ^ (j i : ℕ)) ^ d i) * ∏ i, (ω ^ (n - a i)) ^ (j i : ℕ) := by
        simp only [aeval_def, eval₂_eq', algebraMap_int_eq, eq_intCast, Finset.sum_mul,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ d ∈ P.support, (P.coeff d : ℂ) * ∏ i, (r ^ d i * if d i = a i then (n : ℂ) else 0) :=
        Finset.sum_congr rfl fun d hdP => by rw [key d hdP]
    _ = (P.coeff a : ℂ) * ∏ i, (r ^ a i * (n : ℂ)) := by
        rw [Finset.sum_eq_single a]
        · simp
        · intro d _ hda
          obtain ⟨i, hi⟩ : ∃ i, d i ≠ a i := by
            by_contra! h
            exact hda (Finsupp.ext h)
          rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]
        · intro ha'
          rw [notMem_support_iff.1 ha', Int.cast_zero, zero_mul]
    _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
        ring

private theorem coefficient_bound_by_polynomial_norm {σ : Type} [Fintype σ] (P : MvPolynomial σ ℤ) (M r : ℝ)
    (hr : 0 ≤ r) (hP : ∀ t : σ → ℂ, (∀ i, ‖t i‖ ≤ r) → ‖aeval t P‖ ≤ M) (a : σ →₀ ℕ) :
    |(P.coeff a : ℝ)| * r ^ (∑ i, a i) ≤ M := by
  classical
  by_cases h_in_annihilator : a ∉ P.support
  · rw [notMem_support_iff.1 h_in_annihilator, Int.cast_zero, abs_zero, zero_mul]
    exact (norm_nonneg _).trans (hP 0 fun _ => by simp [hr])
  rw [not_not] at h_in_annihilator
  set n := P.totalDegree + 1
  have quadratic_form_real_part_nonnegativity : n ≠ 0 := Nat.succ_ne_zero _
  obtain ⟨ω, hω⟩ : ∃ ω : ℂ, IsPrimitiveRoot ω n := ⟨_, Complex.isPrimitiveRoot_exp n quadratic_form_real_part_nonnegativity⟩
  have omega_bound := hω.norm'_eq_one quadratic_form_real_part_nonnegativity
  have ha : ∀ i, a i < n := fun i =>
    Nat.lt_succ_of_le ((Finsupp.le_degree i a).trans (le_totalDegree h_in_annihilator))
  have hnorm : ‖(n : ℂ) ^ Fintype.card σ * (∏ i, (r : ℂ) ^ a i) * (P.coeff a : ℂ)‖ ≤
      ∑ _j : σ → Fin n, M := by
    rw [← multivariate_root_of_unity_sum_coefficient_extraction P hω (Nat.lt_succ_self _) a ha]
    refine norm_sum_le_of_le _ fun j _ => ?_
    simp only [norm_mul, norm_prod, norm_pow, omega_bound, one_pow, Finset.prod_const_one, mul_one]
    exact hP _ fun i => by simp [omega_bound, abs_of_nonneg hr]
  simp only [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_intCast,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, Finset.prod_pow_eq_pow_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul] at hnorm
  push_cast at hnorm
  have hnpos : (0 : ℝ) < (n : ℝ) ^ Fintype.card σ := by positivity
  nlinarith

private theorem support_card_le_pow_height {s b : ℕ} (P : mv_polynomial_int s) (hP : P.totalDegree ≤ b) :
    P.support.card ≤ (b + 1) ^ s := by
  have hle : ∀ a ∈ P.support, ∀ i, a i ≤ b := fun a ha i =>
    ((Finsupp.le_degree i a).trans (le_totalDegree ha)).trans hP
  have h := Finset.card_le_card_of_injOn (s := P.support)
    (t := (Finset.univ : Finset (Fin s → Fin (b + 1)))) (fun a i => Fin.ofNat (b + 1) (a i))
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
    fun a ha a' ha' e => Finsupp.ext fun i => by
      have e' := congrArg Fin.val (congrFun e i)
      simpa [Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hle a ha i)),
        Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hle a' ha' i))] using e'
  simpa using h

theorem height_bound_from_surjectivity_number_field_height_closure : dft_coefficient_extraction_and_bounds := by
  intro h_intro_4 X b s P hX hH
  have complex_sign_to_zmod2 : ∀ (t : Fin s → ℂ) (r : ℝ), 1 ≤ r → (∀ i, ‖t i‖ ≤ r) →
      ‖aeval t P‖ ≤ ((X : ℝ) * r) ^ b := by
    intro t r hr ht
    obtain ⟨χ, hχ⟩ := h_intro_4 s t
    have e : χ.comp poly_to_integral_closure_map = (aeval t).toRingHom :=
      MvPolynomial.ringHom_ext (fun c => by simp) fun i => by simp [hχ i]
    have := hH χ r hr fun i => by rw [hχ i]; exact ht i
    rwa [← RingHom.comp_apply, e] at this
  have h_deg : ∀ (a : Fin s →₀ ℕ) (r : ℝ), 1 ≤ r →
      |(P.coeff a : ℝ)| * r ^ (∑ i, a i) ≤ ((X : ℝ) * r) ^ b := fun a r hr =>
    coefficient_bound_by_polynomial_norm P _ r (by linarith) (fun t ht => complex_sign_to_zmod2 t r hr ht) a
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have total_coeff_degree : P.totalDegree ≤ b := by
    refine Finset.sup_le fun a ha => ?_
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    by_contra! hlt
    have hc : (1 : ℝ) ≤ |(P.coeff a : ℝ)| := by
      exact_mod_cast Int.one_le_abs (mem_support_iff.1 ha)
    set r : ℝ := (X : ℝ) ^ b + 1
    have hr1 : 1 ≤ r := by have := pow_nonneg (by linarith : (0 : ℝ) ≤ X) b; linarith
    have h1 : r ^ (b + 1) ≤ r ^ (∑ i, a i) := pow_le_pow_right₀ hr1 hlt
    have h2 : r ^ (∑ i, a i) ≤ |(P.coeff a : ℝ)| * r ^ (∑ i, a i) :=
      le_mul_of_one_le_left (by positivity) hc
    have h3 : ((X : ℝ) * r) ^ b < r ^ (b + 1) := by
      rw [mul_pow, pow_succ, mul_comm]
      exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
    linarith [h_deg a r hr1]
  have h_coeff_bound_6 : ∀ a, (P.coeff a).natAbs ≤ X ^ b := fun a => by
    have h := h_deg a 1 le_rfl
    rw [one_pow, mul_one, mul_one, ← Int.cast_abs] at h
    have : |P.coeff a| ≤ ((X ^ b : ℕ) : ℤ) := by exact_mod_cast h
    rw [Int.abs_eq_natAbs] at this
    exact_mod_cast this
  refine ⟨total_coeff_degree, h_coeff_bound_6, total_coeff_degree.trans (Nat.le_add_right _ _), ?_⟩
  calc mv_polynomial_l1_norm_polynomial_l1_norm_height P ≤ ∑ _a ∈ P.support, X ^ b := Finset.sum_le_sum fun a _ => h_coeff_bound_6 a
    _ = P.support.card * X ^ b := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (X ^ b) ^ s * X ^ b := Nat.mul_le_mul_right _ ((support_card_le_pow_height P total_coeff_degree).trans
        (Nat.pow_le_pow_left (Nat.lt_pow_self (by omega)) s))
    _ = X ^ (b + s * b) := by ring

end multivariate_polynomial_homogeneous.number_field_height_closure
