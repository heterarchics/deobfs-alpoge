import Proofs.number_field_degree_bounds

section

noncomputable section

namespace multivariate_polynomial_homogeneous.number_field_height_witt

open NumberField

open MvPolynomial

section Substitution

variable {F : Type} [Field F] {d : ℕ} {ι : Type}

private def theta_power_mvpoly (θ : 𝓞 F) (d : ℕ) (l : ι) : MvPolynomial (ι × Fin d) (𝓞 F) :=
  ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a)

private def witt_vector_weight (ι : Type) (d : ℕ) (q : ι × Fin d) : ι →₀ ℕ := Finsupp.single q.1 1

private theorem theta_poly_weighted_homogeneous_number_field_height_witt (θ : 𝓞 F) (l : ι) :
    IsWeightedHomogeneous (witt_vector_weight ι d) (theta_power_mvpoly θ d l) (Finsupp.single l 1) :=
  IsWeightedHomogeneous.sum _ _ _ fun a _ =>
    (isWeightedHomogeneous_X (𝓞 F) _ (l, a)).C_mul _

private theorem aeval_monomial_weighted_homogeneous (θ : 𝓞 F) (m : ι →₀ ℕ) :
    IsWeightedHomogeneous (witt_vector_weight ι d)
      (aeval (theta_power_mvpoly θ d) (monomial m (1 : 𝓞 F))) m := by
  classical
  rw [aeval_monomial, map_one, one_mul, Finsupp.prod]
  convert IsWeightedHomogeneous.prod m.support _ (fun l => m l • Finsupp.single l 1)
    fun l _ => (theta_poly_weighted_homogeneous_number_field_height_witt θ l).pow (m l)
  simp_rw [Finsupp.smul_single_one]
  exact (Finsupp.sum_single m).symm

private theorem shift_succ_decomposition (Δ : 𝓞 F) {k : ℕ} {P : MvPolynomial ι (𝓞 F)}
    (hP : P.totalDegree ≤ k) : homogenize_from_univariate Δ (k + 1) P = C Δ * homogenize_from_univariate Δ k P := by
  unfold homogenize_from_univariate
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [C_mul_monomial, Nat.sub_add_comm ((le_totalDegree hm).trans hP), pow_succ]
  ring_nf

private theorem shift_aeval_coeff_formula (θ Δ : 𝓞 F) (e : ℕ) (P : MvPolynomial ι (𝓞 F))
    (n : ι × Fin d →₀ ℕ) :
    (aeval (theta_power_mvpoly θ d) (homogenize_from_univariate Δ e P)).coeff n =
      P.coeff (n.weight (witt_vector_weight ι d)) *
        Δ ^ (e - (n.weight (witt_vector_weight ι d)).degree) *
        (aeval (theta_power_mvpoly θ d)
          (monomial (n.weight (witt_vector_weight ι d)) (1 : 𝓞 F))).coeff n := by
  classical
  have log_height_bound (m : ι →₀ ℕ) (c : 𝓞 F) : aeval (theta_power_mvpoly θ d) (monomial m c) =
      C c * aeval (theta_power_mvpoly θ d) (monomial m (1 : 𝓞 F)) := by
    rw [aeval_monomial, aeval_monomial, map_one, one_mul, algebraMap_eq]
  unfold homogenize_from_univariate
  rw [map_sum, coeff_sum, Finset.sum_eq_single (n.weight (witt_vector_weight ι d))]
  · rw [log_height_bound, coeff_C_mul]
    rfl
  · intro m _ hm
    rw [log_height_bound, coeff_C_mul]
    exact mul_eq_zero_of_right _
      ((aeval_monomial_weighted_homogeneous θ m).coeff_eq_zero n (Ne.symm hm))
  · intro hm
    rw [log_height_bound, coeff_C_mul, notMem_support_iff.1 hm, zero_mul, zero_mul]

private theorem weight_degree_eq_degree (n : ι × Fin d →₀ ℕ) :
    (n.weight (witt_vector_weight ι d)).degree = n.degree := by
  induction n using Finsupp.induction_linear with
  | zero => simp
  | add => simp_all
  | single => simp [Finsupp.weight_apply, witt_vector_weight]

variable [NumberField F]

private def house_bound_factor (θ : 𝓞 F) (d : ℕ) : ℝ := (d + 1) * max 1 (house (θ : F)) ^ d

private theorem house_bound_factor_ge_one (θ : 𝓞 F) : 1 ≤ house_bound_factor θ d :=
  one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ (le_max_left _ _))

private theorem house_bound_mul_theta (θ : 𝓞 F) {P : MvPolynomial (ι × Fin d) (𝓞 F)}
    {H : ℝ} (hP : ∀ n, house ((P.coeff n : 𝓞 F) : F) ≤ H) (l : ι) (n : ι × Fin d →₀ ℕ) :
    house (((P * theta_power_mvpoly θ d l).coeff n : 𝓞 F) : F) ≤ house_bound_factor θ d * H := by
  classical
  have hH : 0 ≤ H := (house_nonneg _).trans (hP 0)
  have log_height_bound (a : Fin d) : house ((((P * (C (θ ^ (a : ℕ)) * X (l, a))).coeff n : 𝓞 F) : F)) ≤
      max 1 (house (θ : F)) ^ d * H := by
    rw [mul_left_comm, coeff_C_mul, coeff_mul_X']
    split_ifs
    · push_cast
      refine (house_mul_le _ _).trans (mul_le_mul ?_ (hP _) (house_nonneg _) (by positivity))
      rw [house_pow]
      exact (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _).trans
        (pow_le_pow_right₀ (le_max_left _ _) a.isLt.le)
    · simpa [house] using by positivity
  unfold theta_power_mvpoly house_bound_factor
  rw [Finset.mul_sum, coeff_sum]
  push_cast
  refine (house_sum_le_sum_house _ _).trans ((Finset.sum_le_sum fun a _ => log_height_bound a).trans ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (0 : ℝ) ≤ max 1 (house (θ : F)) ^ d * H := by positivity
  nlinarith

private theorem house_bound_pow_theta (θ : 𝓞 F) {P : MvPolynomial (ι × Fin d) (𝓞 F)}
    {H : ℝ} (hP : ∀ n, house ((P.coeff n : 𝓞 F) : F) ≤ H) (l : ι) (b : ℕ) (n : ι × Fin d →₀ ℕ) :
    house (((theta_power_mvpoly θ d l ^ b * P).coeff n : 𝓞 F) : F) ≤ house_bound_factor θ d ^ b * H := by
  induction b generalizing n with
  | zero => simpa using hP n
  | succ b ih =>
    rw [pow_succ, mul_right_comm, pow_succ', mul_assoc (house_bound_factor θ d)]
    exact house_bound_mul_theta θ ih l n

private theorem house_bound_aeval_monomial (θ : 𝓞 F) (m : ι →₀ ℕ) (n : ι × Fin d →₀ ℕ) :
    house (((aeval (theta_power_mvpoly θ d) (monomial m (1 : 𝓞 F))).coeff n : 𝓞 F) : F) ≤
      house_bound_factor θ d ^ m.degree := by
  classical
  induction m using Finsupp.induction generalizing n with
  | zero => simpa [coeff_one, house] using by split_ifs <;> simp
  | single_add l b m _ _ ih =>
    rw [← one_mul (1 : 𝓞 F), ← monomial_mul_monomial, ← X_pow_eq_monomial, map_mul, map_pow,
      aeval_X, map_add, Finsupp.degree_single, pow_add]
    exact house_bound_pow_theta θ ih l b n

private theorem log_house_shift_aeval_bound (θ : 𝓞 F) (Δ : ℤ) {k : ℕ}
    {P : MvPolynomial ι (𝓞 F)} {B : ℝ} (total_coeff_degree : P.totalDegree ≤ k)
    (hB : ∀ a, Real.log (max 1 (house ((P.coeff a : 𝓞 F) : F))) ≤ B) (n : ι × Fin d →₀ ℕ) :
    Real.log (max 1 (house
        (((aeval (theta_power_mvpoly θ d) (homogenize_from_univariate (Δ : 𝓞 F) k P)).coeff n : 𝓞 F) : F))) ≤
      B + k * (bounded_height_framework.negation_vector Δ + Real.log (house_bound_factor θ d)) := by
  obtain ⟨m, hm⟩ : ∃ m, n.weight (witt_vector_weight ι d) = m := ⟨_, rfl⟩
  set A := max 1 (house ((P.coeff m : 𝓞 F) : F))
  set D := max 1 |(Δ : ℝ)|
  have hA : 1 ≤ A := le_max_left _ _
  have hD : 1 ≤ D := le_max_left _ _
  have hE : 1 ≤ house_bound_factor θ d := house_bound_factor_ge_one θ
  have hbound : house (((aeval (theta_power_mvpoly θ d) (homogenize_from_univariate (Δ : 𝓞 F) k P)).coeff n : 𝓞 F) :
      F) ≤ A * D ^ k * house_bound_factor θ d ^ k := by
    rw [shift_aeval_coeff_formula, hm]
    rcases eq_or_ne (P.coeff m) 0 with h | h
    · simp only [h, zero_mul]
      simpa [house] using by positivity
    have main_conjunction_third_group_holds : m.degree ≤ k := (le_totalDegree (mem_support_iff.2 h)).trans total_coeff_degree
    push_cast
    refine (house_mul_le _ _).trans (mul_le_mul ((house_mul_le _ _).trans
      (mul_le_mul (le_max_right _ _) ?_ (house_nonneg _) (by positivity)))
      ((house_bound_aeval_monomial θ m n).trans (pow_le_pow_right₀ hE main_conjunction_third_group_holds))
      (house_nonneg _) (by positivity))
    rw [house_pow]
    exact (pow_le_pow_left₀ (house_nonneg _) (by simp [D]) _).trans
      (pow_le_pow_right₀ hD (Nat.sub_le _ _))
  calc Real.log (max 1 _) ≤ Real.log (A * D ^ k * house_bound_factor θ d ^ k) :=
        Real.log_le_log (by positivity) (max_le (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ hD)) (one_le_pow₀ hE)) hbound)
    _ = Real.log A + k * bounded_height_framework.negation_vector Δ + k * Real.log (house_bound_factor θ d) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
          (by positivity), Real.log_pow, Real.log_pow, bounded_height_framework.negation_vector]
    _ ≤ B + k * (bounded_height_framework.negation_vector Δ + Real.log (house_bound_factor θ d)) := by linarith [hB m]

end Substitution

theorem coefficient_decomposition_main {F : Type} [Field F] [NumberField F] {d : ℕ} {θ : 𝓞 F}
    {f : Polynomial ℤ} {Δ : ℤ} {co : 𝓞 F →+ (Fin d → ℤ)} (hT : number_field_power_basis_structure F d θ f Δ co)
    (k : ℕ) {ι κ : Type} (ρ : κ → MvPolynomial ι (𝓞 F)) (B : ℝ)
    (total_coeff_degree : ∀ i, (ρ i).totalDegree ≤ k)
    (hcoeff : ∀ i a, Real.log (max 1 (house (((ρ i).coeff a : 𝓞 F) : F))) ≤ B) :
    ∃ ρ' : κ × Fin d → MvPolynomial (ι × Fin d) ℤ, (∀ q, (ρ' q).totalDegree ≤ k) ∧
      (∀ q a, bounded_height_framework.negation_vector ((ρ' q).coeff a) ≤ B + mixed_degree_bound_number_field_height_witt d k * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F) ∧
      ∀ i, ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F)) (ρ' (i, b)) =
        aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a))
          (homogenize_from_univariate (Δ : 𝓞 F) (k + 1) (ρ i)) := by
  classical
  have hL : 1 ≤ bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F := by
    have : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg this, show bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F = 1 + Real.log |(discr F : ℝ)| from
        rfl]
  have hC : (k * cubic_degree_bound_number_field_height_witt d + k * d + k * d * cubic_degree_bound_number_field_height_witt d +
      cubic_degree_bound_number_field_height_witt d : ℝ) ≤ mixed_degree_bound_number_field_height_witt d k := by
    unfold cubic_degree_bound_number_field_height_witt mixed_degree_bound_number_field_height_witt
    exact_mod_cast (by ring_nf; omega)
  have hE : Real.log (house_bound_factor θ d) ≤ d + d * (cubic_degree_bound_number_field_height_witt d *
      bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F) := by
    unfold house_bound_factor
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < d + 1 by positivity),
      mul_le_mul_of_nonneg_left hT.log_house_bound_house_infinite_place_bounds (Nat.cast_nonneg d)]
  let T (i : κ) := aeval (theta_power_mvpoly θ d) (homogenize_from_univariate (Δ : 𝓞 F) k (ρ i))
  obtain ⟨ρ', h_one_le_rho⟩ : ∃ ρ' : κ × Fin d → MvPolynomial (ι × Fin d) ℤ,
      ∀ q n, (ρ' q).coeff n = co ((T q.1).coeff n) q.2 :=
    ⟨fun q => ∑ n ∈ (T q.1).support, monomial n (co ((T q.1).coeff n) q.2), fun q n => by
      by_cases h : (T q.1).coeff n = 0 <;> simp [coeff_monomial, h]⟩
  refine ⟨ρ', fun q => ?_, fun q n => ?_, fun i => ?_⟩
  · refine Finset.sup_le fun n hn => ?_
    have nilpotent_approx_bound : (T q.1).coeff n ≠ 0 := fun h => mem_support_iff.1 hn (by simp [h_one_le_rho, h])
    rw [shift_aeval_coeff_formula] at nilpotent_approx_bound
    change n.degree ≤ k
    rw [← weight_degree_eq_degree]
    exact (le_totalDegree (mem_support_iff.2 (left_ne_zero_of_mul (left_ne_zero_of_mul nilpotent_approx_bound)))).trans
      (total_coeff_degree q.1)
  · rw [h_one_le_rho]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    calc bounded_height_framework.negation_vector (co ((T q.1).coeff n) q.2)
        ≤ B + k * (bounded_height_framework.negation_vector Δ + Real.log (house_bound_factor θ d)) + cubic_degree_bound_number_field_height_witt d *
            bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F :=
          by linarith [hT.algebraic_integer_coefficient_log_bound ((T q.1).coeff n) q.2,
            log_house_shift_aeval_bound θ Δ (total_coeff_degree q.1) (hcoeff q.1) n]
      _ ≤ B + (k * cubic_degree_bound_number_field_height_witt d + k * d + k * d * cubic_degree_bound_number_field_height_witt d +
          cubic_degree_bound_number_field_height_witt d) * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F := by
          nlinarith [mul_le_mul_of_nonneg_left (add_le_add hT.negation_bound_2 hE) hk,
            mul_le_mul_of_nonneg_left hL (mul_nonneg hk (Nat.cast_nonneg d))]
      _ ≤ B + mixed_degree_bound_number_field_height_witt d k * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F := by gcongr
  · change _ = aeval (theta_power_mvpoly θ d) _
    rw [shift_succ_decomposition _ (total_coeff_degree i), map_mul, aeval_C, algebraMap_eq]
    refine MvPolynomial.ext _ _ fun n => ?_
    rw [coeff_C_mul, hT.product_expansion_via_structure_constants, coeff_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [coeff_C_mul, coeff_map, h_one_le_rho, eq_intCast, zsmul_eq_mul, mul_comm]

end multivariate_polynomial_homogeneous.number_field_height_witt
