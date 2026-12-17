module
public import Proofs.witt_vector_height_2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework
namespace house_function_and_theta_polynomials
open entropy_decomposition_determinant MvPolynomial NumberField

section House
variable {F : Type} [Field F] [NumberField F]

theorem house_mul_le_mul_house_function_and_theta_polynomials (x y : F) : house (x * y) ≤ house x * house y := by
  unfold house
  rw [map_mul]
  exact norm_mul_le _ _

theorem house_nonneg_house_function_and_theta_polynomials (x : F) : 0 ≤ house x := by
  unfold house
  exact norm_nonneg _

theorem house_subadditive_house_and_aeval_bounds_2 {α : Type} (s : Finset α) (f : α → F) : house (∑ a ∈ s, f a) ≤ ∑ a ∈ s, house (f a) := by
  unfold house
  rw [map_sum]
  exact norm_sum_le _ _

theorem hint (n : ℤ) : house ((n : F)) ≤ |(n : ℝ)| := by
  unfold house
  rw [map_intCast]
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 (fun i => ?_)
  simp

theorem house_zero_eq_zero_house_function_and_theta_polynomials : house (0 : F) = 0 := by
  unfold house
  simp

theorem house_one_le_one_house_function_and_theta_polynomials : house (1 : F) ≤ 1 := by
  have := hint (F := F) 1
  simpa using this

theorem house_pow_le_pow_house (x : F) (e : ℕ) : house (x ^ e) ≤ house x ^ e := by
  induction e with
  | zero => simpa using house_one_le_one_house_function_and_theta_polynomials
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact (house_mul_le_mul_house_function_and_theta_polynomials _ _).trans (mul_le_mul_of_nonneg_right ih (house_nonneg_house_function_and_theta_polynomials _))

end House

section Poly
variable {F : Type} [Field F] [NumberField F]

theorem integral_closure_coe_eq_algebraMap (x : 𝓞 F) : (x : F) = algebraMap (𝓞 F) F x := rfl

def theta_poly (θ : 𝓞 F) (d : ℕ) {ι : Type} (l : ι) : MvPolynomial (ι × Fin d) (𝓞 F) :=
  ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a)

def weight_fn (ι : Type) (d : ℕ) : ι × Fin d → (ι →₀ ℕ) := fun q => Finsupp.single q.1 1

theorem theta_poly_weighted_homogeneous_house_function_and_theta_polynomials (θ : 𝓞 F) (d : ℕ) {ι : Type} (l : ι) :
    IsWeightedHomogeneous (weight_fn ι d) (theta_poly θ d l) (Finsupp.single l 1) := by
  unfold theta_poly
  apply IsWeightedHomogeneous.sum
  intro a _
  have := (isWeightedHomogeneous_C (weight_fn ι d) (θ ^ (a : ℕ))).mul (isWeightedHomogeneous_X (𝓞 F) (weight_fn ι d) (l, a))
  simpa [weight_fn] using this

theorem theta_poly_homogeneous (θ : 𝓞 F) (d : ℕ) {ι : Type} (l : ι) : IsHomogeneous (theta_poly θ d l) 1 := by
  unfold theta_poly
  apply IsHomogeneous.sum
  intro a _
  exact isHomogeneous_C_mul_X _ _

theorem coeff_mul_theta_poly_bound (θ : 𝓞 F) (d : ℕ) {ι : Type} (P : MvPolynomial (ι × Fin d) (𝓞 F)) (H M : ℝ)
    (hM : house (θ : F) ≤ M) (hM1 : 1 ≤ M) (hP : ∀ n, house ((P.coeff n : 𝓞 F) : F) ≤ H) (l : ι) (n : ι × Fin d →₀ ℕ) :
    house (((P * theta_poly θ d l).coeff n : 𝓞 F) : F) ≤ ((d : ℝ) * M ^ d) * H := by
  classical
  have hH : 0 ≤ H := (house_nonneg_house_function_and_theta_polynomials _).trans (hP 0)
  have key : ∀ a : Fin d, house ((((P * (C (θ ^ (a : ℕ)) * X (l, a))).coeff n : 𝓞 F) : F)) ≤ M ^ d * H := by
    intro a
    rw [show P * (C (θ ^ (a : ℕ)) * X (l, a)) = C (θ ^ (a : ℕ)) * (P * X (l, a)) by ring, coeff_C_mul, coeff_mul_X']
    split_ifs with h
    · rw [integral_closure_coe_eq_algebraMap, map_mul, map_pow, ← integral_closure_coe_eq_algebraMap, ← integral_closure_coe_eq_algebraMap]
      refine (house_mul_le_mul_house_function_and_theta_polynomials _ _).trans (mul_le_mul ?_ (hP _) (house_nonneg_house_function_and_theta_polynomials _) (by positivity))
      refine (house_pow_le_pow_house _ _).trans ((pow_le_pow_left₀ (house_nonneg_house_function_and_theta_polynomials _) hM _).trans ?_)
      exact pow_le_pow_right₀ hM1 (le_of_lt a.isLt)
    · rw [mul_zero, integral_closure_coe_eq_algebraMap, map_zero, house_zero_eq_zero_house_function_and_theta_polynomials]
      positivity
  unfold theta_poly
  rw [Finset.mul_sum, coeff_sum, integral_closure_coe_eq_algebraMap, map_sum]
  refine (house_subadditive_house_and_aeval_bounds_2 _ _).trans ?_
  refine (Finset.sum_le_sum (fun a _ => key a)).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring_nf
  exact le_refl _

end Poly

section Mono
variable {F : Type} [Field F] [NumberField F]

def eval_theta_poly (θ : 𝓞 F) (d : ℕ) {ι : Type} (m : ι →₀ ℕ) : MvPolynomial (ι × Fin d) (𝓞 F) :=
  aeval (fun l : ι => theta_poly θ d l) (monomial m 1)

theorem eval_theta_poly_zero (θ : 𝓞 F) (d : ℕ) {ι : Type} : eval_theta_poly θ d (0 : ι →₀ ℕ) = 1 := by
  unfold eval_theta_poly
  rw [aeval_monomial, Finsupp.prod_zero_index, map_one, one_mul]

theorem eval_theta_poly_succ (θ : 𝓞 F) (d : ℕ) {ι : Type} (a : ι) (b : ℕ) (f : ι →₀ ℕ) :
    eval_theta_poly θ d (Finsupp.single a b + f) = theta_poly θ d a ^ b * eval_theta_poly θ d f := by
  unfold eval_theta_poly
  rw [aeval_monomial, aeval_monomial, map_one, one_mul, one_mul,
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  congr 1
  exact Finsupp.prod_single_index (pow_zero _)

def good_function_structure_probabilistic_independence_bounds (θ : 𝓞 F) (d : ℕ) {ι : Type} (P : MvPolynomial (ι × Fin d) (𝓞 F)) (v : ι →₀ ℕ) (e : ℕ) (H : ℝ) : Prop :=
  IsWeightedHomogeneous (weight_fn ι d) P v ∧ IsHomogeneous P e ∧ ∀ n, house ((P.coeff n : 𝓞 F) : F) ≤ H

theorem house_mul_power_bound (θ : 𝓞 F) (d : ℕ) {ι : Type} (M : ℝ) (hM : house (θ : F) ≤ M) (hM1 : 1 ≤ M)
    (P : MvPolynomial (ι × Fin d) (𝓞 F)) (v : ι →₀ ℕ) (e : ℕ) (H : ℝ) (hP : good_function_structure_probabilistic_independence_bounds θ d P v e H) (a : ι) (b : ℕ) :
    good_function_structure_probabilistic_independence_bounds θ d (theta_poly θ d a ^ b * P) (b • Finsupp.single a 1 + v) (b + e) (((d : ℝ) * M ^ d) ^ b * H) := by
  induction b with
  | zero => simpa using hP
  | succ b ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have e1 : theta_poly θ d a ^ (b + 1) * P = (theta_poly θ d a ^ b * P) * theta_poly θ d a := by ring
    rw [e1]
    refine ⟨?_, ?_, ?_⟩
    · have := h1.mul (theta_poly_weighted_homogeneous_house_function_and_theta_polynomials θ d a)
      convert this using 1
      rw [succ_nsmul]
      abel
    · have := h2.mul (theta_poly_homogeneous θ d a)
      convert this using 1
      omega
    · intro n
      have := coeff_mul_theta_poly_bound θ d _ _ M hM hM1 h3 a n
      refine this.trans (le_of_eq ?_)
      ring

theorem house_basis_element_bound (θ : 𝓞 F) (d : ℕ) {ι : Type} (M : ℝ) (hM : house (θ : F) ≤ M) (hM1 : 1 ≤ M) (m : ι →₀ ℕ) :
    good_function_structure_probabilistic_independence_bounds θ d (eval_theta_poly θ d m) m (m.sum fun _ t => t) (((d : ℝ) * M ^ d) ^ (m.sum fun _ t => t)) := by
  classical
  induction m using Finsupp.induction with
  | zero =>
    rw [eval_theta_poly_zero]
    refine ⟨isWeightedHomogeneous_one (𝓞 F) _, ?_, ?_⟩
    · simpa using (isHomogeneous_one (σ := ι × Fin d) (R := 𝓞 F))
    · intro n
      rw [coeff_one]
      split_ifs
      · simpa using house_one_le_one_house_function_and_theta_polynomials
      · rw [integral_closure_coe_eq_algebraMap, map_zero, house_zero_eq_zero_house_function_and_theta_polynomials]
        simp
  | single_add a b f ha hb ih =>
    rw [eval_theta_poly_succ]
    have := house_mul_power_bound θ d M hM hM1 _ _ _ _ ih a b
    have e_image_finset : (Finsupp.single a b + f).sum (fun _ t => t) = b + f.sum (fun _ t => t) := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
    rw [e_image_finset]
    refine ⟨?_, this.2.1, ?_⟩
    · convert this.1 using 1
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    · intro n
      refine (this.2.2 n).trans (le_of_eq ?_)
      ring

end Mono

section Main
variable {F : Type} [Field F] [NumberField F]

def lift_polynomial_house_function_and_theta_polynomials (θ : 𝓞 F) (d : ℕ) (Δ : ℤ) (k : ℕ) {ι : Type} (P : MvPolynomial ι (𝓞 F)) : MvPolynomial (ι × Fin d) (𝓞 F) :=
  aeval (fun l : ι => theta_poly θ d l) (scaled_polynomial (Δ : 𝓞 F) k P)

theorem succ_degree {ι : Type} (Δ : 𝓞 F) (k : ℕ) (P : MvPolynomial ι (𝓞 F)) (hP : P.totalDegree ≤ k) :
    scaled_polynomial Δ (k + 1) P = C Δ * scaled_polynomial Δ k P := by
  unfold scaled_polynomial
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  rw [C_mul_monomial]
  congr 1
  have h := (le_totalDegree hm).trans hP
  rw [show k + 1 - m.sum (fun _ t => t) = (k - m.sum (fun _ t => t)) + 1 by omega, pow_succ]
  ring

theorem basis_element_weighted_homogeneous (θ : 𝓞 F) (d : ℕ) {ι : Type} (m : ι →₀ ℕ) : IsWeightedHomogeneous (weight_fn ι d) (eval_theta_poly θ d m) m :=
  (house_basis_element_bound θ d (max 1 (house (θ : F))) (le_max_right _ _) (le_max_left _ _) m).1

theorem lift_coeff_formula_house_function_and_theta_polynomials (θ : 𝓞 F) (d : ℕ) (Δ : ℤ) (k : ℕ) {ι : Type} (P : MvPolynomial ι (𝓞 F)) (n : ι × Fin d →₀ ℕ) :
    (lift_polynomial_house_function_and_theta_polynomials θ d Δ k P).coeff n = P.coeff (Finsupp.weight (weight_fn ι d) n) * (Δ : 𝓞 F) ^ (k - (Finsupp.weight (weight_fn ι d) n).sum fun _ t => t) *
      (eval_theta_poly θ d (Finsupp.weight (weight_fn ι d) n)).coeff n := by
  classical
  have log_height_bound_2 : ∀ (m : ι →₀ ℕ) (c : 𝓞 F), aeval (fun l : ι => theta_poly θ d l) (monomial m c) = C c * eval_theta_poly θ d m := by
    intro m c
    unfold eval_theta_poly
    rw [aeval_monomial, aeval_monomial, map_one, one_mul, algebraMap_eq]
  unfold lift_polynomial_house_function_and_theta_polynomials scaled_polynomial
  rw [map_sum, coeff_sum]
  simp_rw [log_height_bound_2, coeff_C_mul]
  have hz : ∀ m : ι →₀ ℕ, m ≠ Finsupp.weight (weight_fn ι d) n → (eval_theta_poly θ d m).coeff n = 0 := by
    intro m kernel_nonzero
    by_contra hc
    exact kernel_nonzero (basis_element_weighted_homogeneous θ d m hc).symm
  by_cases h0 : Finsupp.weight (weight_fn ι d) n ∈ P.support
  · rw [Finset.sum_eq_single (Finsupp.weight (weight_fn ι d) n)]
    · intro m _ kernel_nonzero
      rw [hz m kernel_nonzero, mul_zero]
    · intro h
      exact absurd h0 h
  · rw [Finset.sum_eq_zero]
    · rw [mem_support_iff, not_not] at h0
      rw [h0, zero_mul, zero_mul]
    · intro m hm
      have kernel_nonzero : m ≠ Finsupp.weight (weight_fn ι d) n := by
        rintro rfl
        exact h0 hm
      rw [hz m kernel_nonzero, mul_zero]

theorem support_decomposition_coeff {d : ℕ} {σ : Type} (T : MvPolynomial σ (𝓞 F)) (co : 𝓞 F →+ (Fin d → ℤ)) (b : Fin d) (n : σ →₀ ℕ) :
    (∑ n' ∈ T.support, monomial n' (co (T.coeff n') b)).coeff n = co (T.coeff n) b := by
  classical
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [mem_support_iff, not_not] at h
    rw [h, map_zero, Pi.zero_apply]

theorem degree_bound_lower_estimate_house_function_and_theta_polynomials (d k : ℕ) : k * cubic_degree_bound_bounded_height_framework d + k * d + k * d * cubic_degree_bound_bounded_height_framework d + cubic_degree_bound_bounded_height_framework d ≤ mixed_degree_bound_bounded_height_framework d k := by
  have hk : k ≤ (k + 2) ^ 2 := by nlinarith
  have from_membership : 1 ≤ (k + 2) ^ 2 := by nlinarith
  have h_poly_expr : (d + 1) ^ 3 ≤ (d + 2) ^ 5 :=
    (Nat.pow_le_pow_left (by omega) 3).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have moller_column_decomposition : d ≤ (d + 2) ^ 5 := by
    calc d ≤ d + 2 := by omega
      _ = (d + 2) ^ 1 := (pow_one _).symm
      _ ≤ (d + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have term_tzclfh : d * (d + 1) ^ 3 ≤ (d + 2) ^ 5 := by
    calc d * (d + 1) ^ 3 ≤ (d + 2) * (d + 2) ^ 3 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 3)
      _ = (d + 2) ^ 4 := by ring
      _ ≤ (d + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have A1 : k * cubic_degree_bound_bounded_height_framework d ≤ 16 * ((k + 2) ^ 2 * (d + 2) ^ 5) := by
    unfold cubic_degree_bound_bounded_height_framework
    rw [show k * (16 * (d + 1) ^ 3) = 16 * (k * (d + 1) ^ 3) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hk h_poly_expr)
  have A2 : k * d ≤ 16 * ((k + 2) ^ 2 * (d + 2) ^ 5) :=
    (Nat.mul_le_mul hk moller_column_decomposition).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  have coeff_map_ideal_image : k * d * cubic_degree_bound_bounded_height_framework d ≤ 16 * ((k + 2) ^ 2 * (d + 2) ^ 5) := by
    unfold cubic_degree_bound_bounded_height_framework
    rw [show k * d * (16 * (d + 1) ^ 3) = 16 * (k * (d * (d + 1) ^ 3)) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hk term_tzclfh)
  have homogeneous_ideal_membership : cubic_degree_bound_bounded_height_framework d ≤ 16 * ((k + 2) ^ 2 * (d + 2) ^ 5) := by
    unfold cubic_degree_bound_bounded_height_framework
    exact Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.mul_le_mul from_membership h_poly_expr))
  have E : mixed_degree_bound_bounded_height_framework d k = 128 * ((k + 2) ^ 2 * (d + 2) ^ 5) := by
    unfold mixed_degree_bound_bounded_height_framework
    ring
  rw [E]
  generalize (k + 2) ^ 2 * (d + 2) ^ 5 = P at A1 A2 coeff_map_ideal_image homogeneous_ideal_membership
  omega

end Main

section Final
variable {F : Type} [Field F] [NumberField F]

theorem house_lift_coeff_bound (d : ℕ) (k : ℕ) (θ : 𝓞 F) (Δ : ℤ) {ι : Type} (P : MvPolynomial ι (𝓞 F)) (B : ℝ) (hB0 : 0 ≤ B)
    (total_coeff_degree : P.totalDegree ≤ k) (hB : ∀ a, Real.log (max 1 (house ((P.coeff a : 𝓞 F) : F))) ≤ B)
    (n : ι × Fin d →₀ ℕ) :
    Real.log (max 1 (house (((lift_polynomial_house_function_and_theta_polynomials θ d Δ k P).coeff n : 𝓞 F) : F))) ≤
      B + (k : ℝ) * negation_vector Δ + (k : ℝ) * (d + d * Real.log (max 1 (house (θ : F)))) := by
  set M := max 1 (house (θ : F)) with matrix_def_proof
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM : house (θ : F) ≤ M := le_max_right _ _
  have h_log_nonneg_4 : 0 ≤ Real.log M := Real.log_nonneg hM1
  have ring_equiv_mul_div_identity : 0 ≤ negation_vector Δ := Real.log_nonneg (le_max_left _ _)
  by_cases hz : (lift_polynomial_house_function_and_theta_polynomials θ d Δ k P).coeff n = 0
  · rw [hz, integral_closure_coe_eq_algebraMap, map_zero, house_zero_eq_zero_house_function_and_theta_polynomials, max_eq_left zero_le_one, Real.log_one]
    have : 0 ≤ (k : ℝ) * negation_vector Δ := mul_nonneg (Nat.cast_nonneg _) ring_equiv_mul_div_identity
    have : 0 ≤ (k : ℝ) * (d + d * Real.log M) :=
      mul_nonneg (Nat.cast_nonneg _) (add_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) h_log_nonneg_4))
    linarith
  set m := Finsupp.weight (weight_fn ι d) n with hm
  have hc := lift_coeff_formula_house_function_and_theta_polynomials θ d Δ k P n
  rw [← hm] at hc
  rw [hc] at hz ⊢
  have hρ : P.coeff m ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hz)
  have main_conjunction_third_group_holds : (m.sum fun _ t => t) ≤ k := (le_totalDegree (mem_support_iff.2 hρ)).trans total_coeff_degree
  set A := max 1 (house ((P.coeff m : 𝓞 F) : F)) with hA
  set D := max 1 |(Δ : ℝ)| with hD
  set E := ((d : ℝ) + 1) * M ^ d with hE
  have hA1 : 1 ≤ A := le_max_left _ _
  have hD1 : 1 ≤ D := le_max_left _ _
  have fourier_parity : 1 ≤ E := by
    have : 1 ≤ M ^ d := one_le_pow₀ hM1
    have : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    nlinarith
  have h1 : house ((P.coeff m : 𝓞 F) : F) ≤ A := le_max_right _ _
  have h2 : house (((Δ : 𝓞 F) ^ (k - m.sum fun _ t => t) : 𝓞 F) : F) ≤ D ^ k := by
    rw [integral_closure_coe_eq_algebraMap, map_pow, map_intCast]
    refine (house_pow_le_pow_house _ _).trans ((pow_le_pow_left₀ (house_nonneg_house_function_and_theta_polynomials _) ((hint Δ).trans (le_max_right (1 : ℝ) _)) _).trans ?_)
    exact pow_le_pow_right₀ hD1 (Nat.sub_le _ _)
  have h3 : house (((eval_theta_poly θ d m).coeff n : 𝓞 F) : F) ≤ E ^ k := by
    refine ((house_basis_element_bound θ d M hM hM1 m).2.2 n).trans ?_
    refine (pow_le_pow_left₀ (by positivity) ?_ _).trans (pow_le_pow_right₀ fourier_parity main_conjunction_third_group_holds)
    have : (0 : ℝ) ≤ M ^ d := by positivity
    rw [hE]
    nlinarith
  have H_product_rule : house (((P.coeff m * (Δ : 𝓞 F) ^ (k - m.sum fun _ t => t) * (eval_theta_poly θ d m).coeff n : 𝓞 F)) : F) ≤
      A * D ^ k * E ^ k := by
    rw [integral_closure_coe_eq_algebraMap, map_mul, map_mul, ← integral_closure_coe_eq_algebraMap, ← integral_closure_coe_eq_algebraMap, ← integral_closure_coe_eq_algebraMap]
    refine (house_mul_le_mul_house_function_and_theta_polynomials _ _).trans ?_
    refine mul_le_mul ?_ h3 (house_nonneg_house_function_and_theta_polynomials _) (by positivity)
    refine (house_mul_le_mul_house_function_and_theta_polynomials _ _).trans ?_
    exact mul_le_mul h1 h2 (house_nonneg_house_function_and_theta_polynomials _) (by positivity)
  have nonvanishing_log_representation : Real.log (max 1 (house (((P.coeff m * (Δ : 𝓞 F) ^ (k - m.sum fun _ t => t) * (eval_theta_poly θ d m).coeff n : 𝓞 F)) : F))) ≤
      Real.log A + k * Real.log D + k * Real.log E := by
    have hpos : 0 < A * D ^ k * E ^ k := by positivity
    refine (Real.log_le_log (by positivity) (max_le (by nlinarith [one_le_pow₀ (n := k) hD1, one_le_pow₀ (n := k) fourier_parity, mul_le_mul hA1 (one_le_pow₀ (n := k) hD1) zero_le_one (by linarith)]) H_product_rule)).trans (le_of_eq ?_)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
  have inverse_in_a_prime : Real.log A ≤ B := hB m
  have h_log_bound_3 : Real.log E ≤ d + d * Real.log M := by
    rw [hE, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (d : ℝ) + 1 by positivity)
    linarith
  have h_log_d_le_e : Real.log D = negation_vector Δ := rfl
  have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left h_log_bound_3 transition_matrix_existence
  rw [h_log_d_le_e] at nonvanishing_log_representation
  linarith

end Final

theorem stabilizer_lattice_factorization_implies_coefficient_lift : coefficient_lift_bound_bounded_height_framework := by
  intro F _ _ d k θ f Δ co hT ι κ ρ B total_coeff_degree hB
  classical
  let T : κ → MvPolynomial (ι × Fin d) (𝓞 F) := fun i => lift_polynomial_house_function_and_theta_polynomials θ d Δ k (ρ i)
  refine ⟨fun q => ∑ n ∈ (T q.1).support, monomial n (co ((T q.1).coeff n) q.2), ?_, ?_, ?_⟩
  · intro q
    unfold totalDegree
    apply Finset.sup_le
    intro n hn
    rw [mem_support_iff, support_decomposition_coeff] at hn
    have nilpotent_approx_bound : (T q.1).coeff n ≠ 0 := fun h => hn (by rw [h, map_zero, Pi.zero_apply])
    have hc := lift_coeff_formula_house_function_and_theta_polynomials θ d Δ k (ρ q.1) n
    change (lift_polynomial_house_function_and_theta_polynomials θ d Δ k (ρ q.1)).coeff n ≠ 0 at nilpotent_approx_bound
    rw [hc] at nilpotent_approx_bound
    have hρ := left_ne_zero_of_mul (left_ne_zero_of_mul nilpotent_approx_bound)
    have hS := right_ne_zero_of_mul nilpotent_approx_bound
    have hh := (house_basis_element_bound θ d (max 1 (house (θ : F))) (le_max_right _ _) (le_max_left _ _)
      (Finsupp.weight (weight_fn ι d) n)).2.1 hS
    have e1 : (n.sum fun _ e => e) = Finsupp.weight 1 n := by
      simp [Finsupp.weight_apply]
    rw [e1, hh]
    exact (le_totalDegree (mem_support_iff.2 hρ)).trans (total_coeff_degree q.1)
  · intro q n
    rw [support_decomposition_coeff]
    refine (hT.w_negation_bound _ _).trans ?_
    have hB0 : 0 ≤ B := (Real.log_nonneg (le_max_left _ _)).trans (hB q.1 0)
    have h := house_lift_coeff_bound d k θ Δ (ρ q.1) B hB0 (total_coeff_degree q.1) (hB q.1) n
    have hX := discriminant_lower_bound_number_field F
    have hc0 : (0 : ℝ) ≤ cubic_degree_bound_bounded_height_framework d := Nat.cast_nonneg _
    have hΔ := hT.negation_vector_bound_3
    have hθ := hT.hθ
    have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have moller_character_formula : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    have hN : ((k * cubic_degree_bound_bounded_height_framework d + k * d + k * d * cubic_degree_bound_bounded_height_framework d + cubic_degree_bound_bounded_height_framework d : ℕ) : ℝ) ≤ (mixed_degree_bound_bounded_height_framework d k : ℝ) := by
      exact_mod_cast degree_bound_lower_estimate_house_function_and_theta_polynomials d k
    push_cast at hN
    have choice_I2_lower_bound : (k : ℝ) * negation_vector Δ ≤ k * (cubic_degree_bound_bounded_height_framework d * minkowski_bound_base F) := mul_le_mul_of_nonneg_left hΔ transition_matrix_existence
    have choice_alpha_exponential_bound : (k : ℝ) * (d * Real.log (max 1 (house (θ : F)))) ≤ k * (d * (cubic_degree_bound_bounded_height_framework d * minkowski_bound_base F)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hθ moller_character_formula) transition_matrix_existence
    have choice_lower_bound : (k : ℝ) * d ≤ k * d * minkowski_bound_base F := by nlinarith [mul_nonneg transition_matrix_existence moller_character_formula]
    have choice_K_times_bound_choice_cardinality_bounds_2 := mul_le_mul_of_nonneg_right hN (show (0 : ℝ) ≤ minkowski_bound_base F by linarith)
    change Real.log (max 1 (house (((lift_polynomial_house_function_and_theta_polynomials θ d Δ k (ρ q.1)).coeff n : 𝓞 F) : F))) + cubic_degree_bound_bounded_height_framework d * minkowski_bound_base F ≤ B + mixed_degree_bound_bounded_height_framework d k * minkowski_bound_base F
    nlinarith
  · intro i
    rw [succ_degree _ _ _ (total_coeff_degree i), map_mul, aeval_C, algebraMap_eq]
    change _ = C (Δ : 𝓞 F) * lift_polynomial_house_function_and_theta_polynomials θ d Δ k (ρ i)
    refine MvPolynomial.ext _ _ (fun n => ?_)
    rw [coeff_C_mul, hT.coord, coeff_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    show (C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F))
      (∑ n' ∈ (lift_polynomial_house_function_and_theta_polynomials θ d Δ k (ρ i)).support, monomial n' (co ((lift_polynomial_house_function_and_theta_polynomials θ d Δ k (ρ i)).coeff n') b))).coeff n = _
    rw [coeff_C_mul, coeff_map, support_decomposition_coeff, eq_intCast, zsmul_eq_mul]
    ring

end house_function_and_theta_polynomials

theorem trivial_coefficient_lift_bound_instance_bounded_height_framework : coefficient_lift_bound_bounded_height_framework := house_function_and_theta_polynomials.stabilizer_lattice_factorization_implies_coefficient_lift

end bounded_height_framework
