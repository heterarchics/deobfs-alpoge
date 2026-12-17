import Mathlib
import Proofs.integral_closure_analytic
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.analytic_functions_and_graded_rings
open MvPolynomial

section
variable {σ : Type} [DecidableEq σ]

def twisted_coefficient_norm_sum (τ : ℂ ≃+* ℂ) (p : MvPolynomial σ ℂ) : ℝ := ∑ μ ∈ p.support, ‖τ (p.coeff μ)‖

theorem twisted_coefficient_norm_sum_over_finset (τ : ℂ ≃+* ℂ) (p : MvPolynomial σ ℂ) (S : Finset (σ →₀ ℕ)) (h : p.support ⊆ S) :
    twisted_coefficient_norm_sum τ p = ∑ μ ∈ S, ‖τ (p.coeff μ)‖ :=
  Finset.sum_subset h fun μ _ hμ => by rw [MvPolynomial.notMem_support_iff.mp hμ, map_zero, norm_zero]

theorem twisted_coefficient_norm_sum_nonneg (τ : ℂ ≃+* ℂ) (p : MvPolynomial σ ℂ) : 0 ≤ twisted_coefficient_norm_sum τ p :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem weierstrass_norm_zero (τ : ℂ ≃+* ℂ) : twisted_coefficient_norm_sum τ (0 : MvPolynomial σ ℂ) = 0 := by
  simp [twisted_coefficient_norm_sum]

theorem weierstrass_norm_add_le (τ : ℂ ≃+* ℂ) (p q : MvPolynomial σ ℂ) : twisted_coefficient_norm_sum τ (p + q) ≤ twisted_coefficient_norm_sum τ p + twisted_coefficient_norm_sum τ q := by
  rw [twisted_coefficient_norm_sum_over_finset τ (p + q) _ MvPolynomial.support_add, twisted_coefficient_norm_sum_over_finset τ p _ Finset.subset_union_left,
    twisted_coefficient_norm_sum_over_finset τ q _ Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun μ _ => ?_
  rw [MvPolynomial.coeff_add, map_add]
  exact norm_add_le _ _

theorem weierstrass_norm_neg_eq (τ : ℂ ≃+* ℂ) (p : MvPolynomial σ ℂ) : twisted_coefficient_norm_sum τ (-p) = twisted_coefficient_norm_sum τ p := by
  simp [twisted_coefficient_norm_sum, MvPolynomial.support_neg]

theorem weierstrass_norm_sub_le (τ : ℂ ≃+* ℂ) (p q : MvPolynomial σ ℂ) : twisted_coefficient_norm_sum τ (p - q) ≤ twisted_coefficient_norm_sum τ p + twisted_coefficient_norm_sum τ q := by
  rw [sub_eq_add_neg, ← weierstrass_norm_neg_eq τ q]; exact weierstrass_norm_add_le τ p (-q)

theorem weierstrass_norm_finset_sum_le {ι : Type} (τ : ℂ ≃+* ℂ) (s : Finset ι) (f : ι → MvPolynomial σ ℂ) :
    twisted_coefficient_norm_sum τ (∑ j ∈ s, f j) ≤ ∑ j ∈ s, twisted_coefficient_norm_sum τ (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [weierstrass_norm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (weierstrass_norm_add_le τ _ _).trans (add_le_add le_rfl ih)

theorem weierstrass_norm_smul_le (τ : ℂ ≃+* ℂ) (c : ℂ) (p : MvPolynomial σ ℂ) : twisted_coefficient_norm_sum τ (c • p) ≤ ‖τ c‖ * twisted_coefficient_norm_sum τ p := by
  rw [twisted_coefficient_norm_sum_over_finset τ (c • p) p.support MvPolynomial.support_smul, twisted_coefficient_norm_sum, Finset.mul_sum]
  refine le_of_eq (Finset.sum_congr rfl fun μ _ => ?_)
  rw [MvPolynomial.coeff_smul, smul_eq_mul, map_mul, norm_mul]

theorem weierstrass_norm_nsmul_le (τ : ℂ ≃+* ℂ) (n : ℕ) (p : MvPolynomial σ ℂ) : twisted_coefficient_norm_sum τ (n • p) ≤ n * twisted_coefficient_norm_sum τ p := by
  rw [← Nat.cast_smul_eq_nsmul ℂ]
  refine (weierstrass_norm_smul_le τ _ p).trans (le_of_eq ?_)
  rw [map_natCast, Complex.norm_natCast]

theorem weierstrass_norm_monomial_le (τ : ℂ ≃+* ℂ) (μ : σ →₀ ℕ) (c : ℂ) : twisted_coefficient_norm_sum τ (monomial μ c) ≤ ‖τ c‖ := by
  rw [twisted_coefficient_norm_sum_over_finset τ _ {μ} MvPolynomial.support_monomial_subset, Finset.sum_singleton, MvPolynomial.coeff_monomial, if_pos rfl]

theorem weierstrass_norm_mul_le (τ : ℂ ≃+* ℂ) (p q : MvPolynomial σ ℂ) : twisted_coefficient_norm_sum τ (p * q) ≤ twisted_coefficient_norm_sum τ p * twisted_coefficient_norm_sum τ q := by
  have h : p * q = ∑ α ∈ p.support, ∑ β ∈ q.support, monomial (α + β) (p.coeff α * q.coeff β) := by
    conv_lhs => rw [p.as_sum, q.as_sum]
    rw [Finset.sum_mul_sum]
    simp only [MvPolynomial.monomial_mul]
  have e : twisted_coefficient_norm_sum τ p * twisted_coefficient_norm_sum τ q = ∑ α ∈ p.support, ∑ β ∈ q.support, ‖τ (p.coeff α)‖ * ‖τ (q.coeff β)‖ := by
    unfold twisted_coefficient_norm_sum; rw [Finset.sum_mul_sum]
  rw [h, e]
  refine (weierstrass_norm_finset_sum_le τ _ _).trans (Finset.sum_le_sum fun α _ => (weierstrass_norm_finset_sum_le τ _ _).trans (Finset.sum_le_sum fun β _ => ?_))
  refine (weierstrass_norm_monomial_le τ _ _).trans (le_of_eq ?_)
  rw [map_mul, norm_mul]

theorem pderiv_expansion_analytic_functions_and_graded_rings (i : σ) (p : MvPolynomial σ ℂ) :
    pderiv i p = ∑ α ∈ p.support, monomial (α - Finsupp.single i 1) (p.coeff α * α i) := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  simp only [MvPolynomial.pderiv_monomial]

theorem weierstrass_norm_pderiv_le (τ : ℂ ≃+* ℂ) (i : σ) (p : MvPolynomial σ ℂ) (D : ℕ) (hD : ∀ μ ∈ p.support, μ.degree ≤ D) :
    twisted_coefficient_norm_sum τ (pderiv i p) ≤ D * twisted_coefficient_norm_sum τ p := by
  have e : (D : ℝ) * twisted_coefficient_norm_sum τ p = ∑ α ∈ p.support, D * ‖τ (p.coeff α)‖ := by unfold twisted_coefficient_norm_sum; rw [Finset.mul_sum]
  rw [pderiv_expansion_analytic_functions_and_graded_rings, e]
  refine (weierstrass_norm_finset_sum_le τ _ _).trans (Finset.sum_le_sum fun α hα => (weierstrass_norm_monomial_le τ _ _).trans ?_)
  rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast, mul_comm]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finsupp.le_degree i α).trans (hD α hα)) (norm_nonneg _)

def homogeneous_shifted_degree (p : MvPolynomial σ ℂ) (t N : ℕ) : Prop := ∀ μ ∈ p.support, μ.degree + t = N

theorem homogeneous_shifted_degree_zero (t N : ℕ) : homogeneous_shifted_degree (0 : MvPolynomial σ ℂ) t N := by
  intro μ h; simp at h

theorem homogeneous_shifted_degree_add {p q : MvPolynomial σ ℂ} {t N : ℕ} (hp : homogeneous_shifted_degree p t N) (hq : homogeneous_shifted_degree q t N) :
    homogeneous_shifted_degree (p + q) t N := fun μ h => by
  rcases Finset.mem_union.mp (MvPolynomial.support_add h) with h | h
  exacts [hp μ h, hq μ h]

theorem homogeneous_shifted_degree_neg {p : MvPolynomial σ ℂ} {t N : ℕ} (hp : homogeneous_shifted_degree p t N) : homogeneous_shifted_degree (-p) t N := fun μ h =>
  hp μ (by rwa [MvPolynomial.support_neg] at h)

theorem homogeneous_shifted_degree_sub {p q : MvPolynomial σ ℂ} {t N : ℕ} (hp : homogeneous_shifted_degree p t N) (hq : homogeneous_shifted_degree q t N) :
    homogeneous_shifted_degree (p - q) t N := by
  rw [sub_eq_add_neg]; exact homogeneous_shifted_degree_add hp (homogeneous_shifted_degree_neg hq)

theorem prop_w_sum_finite {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℂ) {t N : ℕ} (h : ∀ j ∈ s, homogeneous_shifted_degree (f j) t N) :
    homogeneous_shifted_degree (∑ j ∈ s, f j) t N := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using homogeneous_shifted_degree_zero (σ := σ) t N
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact homogeneous_shifted_degree_add (h a (Finset.mem_insert_self a s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem prop_w_nsmul (n : ℕ) {p : MvPolynomial σ ℂ} {t N : ℕ} (hp : homogeneous_shifted_degree p t N) : homogeneous_shifted_degree (n • p) t N := by
  rw [← Nat.cast_smul_eq_nsmul ℂ]; exact fun μ h => hp μ (MvPolynomial.support_smul h)

theorem prop_w_mul {p q : MvPolynomial σ ℂ} {t₁ N₁ t₂ N₂ : ℕ} (hp : homogeneous_shifted_degree p t₁ N₁) (hq : homogeneous_shifted_degree q t₂ N₂) :
    homogeneous_shifted_degree (p * q) (t₁ + t₂) (N₁ + N₂) := fun μ h => by
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q h)
  have h1 := hp a ha; have h2 := hq b hb; rw [map_add]; omega

theorem prop_w_shift {p : MvPolynomial σ ℂ} {t N t' N' : ℕ} (hp : homogeneous_shifted_degree p t N) (h : ∀ s, s + t = N → s + t' = N') :
    homogeneous_shifted_degree p t' N' := fun μ hμ => h _ (hp μ hμ)

theorem pderiv_support_subset_analytic_functions_and_graded_rings (i : σ) (p : MvPolynomial σ ℂ) (ν : σ →₀ ℕ) (h : ν ∈ (pderiv i p).support) :
    ν + Finsupp.single i 1 ∈ p.support := by
  rw [MvPolynomial.mem_support_iff, pderiv_expansion_analytic_functions_and_graded_rings, MvPolynomial.coeff_sum] at h
  obtain ⟨α, hα, kernel_nonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [MvPolynomial.coeff_monomial] at kernel_nonzero
  split_ifs at kernel_nonzero with he
  · have h1 : α i ≠ 0 := by intro h0; apply kernel_nonzero; simp [h0]
    have h2 : Finsupp.single i 1 ≤ α := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr h1)
    rw [← he, tsub_add_cancel_of_le h2]; exact hα
  · exact absurd rfl kernel_nonzero

theorem prop_w_pderiv (i : σ) {p : MvPolynomial σ ℂ} {t N : ℕ} (hp : homogeneous_shifted_degree p t N) : homogeneous_shifted_degree (pderiv i p) (t + 1) N :=
  fun ν h => by
  have := hp _ (pderiv_support_subset_analytic_functions_and_graded_rings i p ν h); rw [map_add, Finsupp.degree_single] at this; omega

theorem homogeneous_prop_w (p : MvPolynomial σ ℂ) (D : ℕ) (h : p.IsHomogeneous D) : homogeneous_shifted_degree p 0 D := by
  intro μ hμ
  have := h (MvPolynomial.mem_support_iff.mp hμ)
  rw [add_zero, Finsupp.degree_eq_weight_one]; exact this

def coeffs_in_subring_analytic_functions_and_graded_rings (S : Subring ℂ) (p : MvPolynomial σ ℂ) : Prop := ∀ μ, p.coeff μ ∈ S

theorem coeffs_in_subring_add {S : Subring ℂ} {p q : MvPolynomial σ ℂ} (hp : coeffs_in_subring_analytic_functions_and_graded_rings S p) (hq : coeffs_in_subring_analytic_functions_and_graded_rings S q) : coeffs_in_subring_analytic_functions_and_graded_rings S (p + q) :=
  fun μ => by rw [MvPolynomial.coeff_add]; exact add_mem (hp μ) (hq μ)

theorem coeffs_in_subring_sub {S : Subring ℂ} {p q : MvPolynomial σ ℂ} (hp : coeffs_in_subring_analytic_functions_and_graded_rings S p) (hq : coeffs_in_subring_analytic_functions_and_graded_rings S q) : coeffs_in_subring_analytic_functions_and_graded_rings S (p - q) :=
  fun μ => by rw [coeff_sub]; exact sub_mem (hp μ) (hq μ)

theorem coeffs_in_subring_mul {S : Subring ℂ} {p q : MvPolynomial σ ℂ} (hp : coeffs_in_subring_analytic_functions_and_graded_rings S p) (hq : coeffs_in_subring_analytic_functions_and_graded_rings S q) : coeffs_in_subring_analytic_functions_and_graded_rings S (p * q) :=
  fun μ => by rw [coeff_mul]; exact sum_mem fun x _ => mul_mem (hp _) (hq _)

theorem coeffs_in_subring_sum {S : Subring ℂ} {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℂ) (h : ∀ j ∈ s, coeffs_in_subring_analytic_functions_and_graded_rings S (f j)) :
    coeffs_in_subring_analytic_functions_and_graded_rings S (∑ j ∈ s, f j) := fun μ => by
  rw [coeff_sum]; exact sum_mem fun j hj => h j hj μ

theorem coeffs_in_subring_nsmul {S : Subring ℂ} (n : ℕ) {p : MvPolynomial σ ℂ} (hp : coeffs_in_subring_analytic_functions_and_graded_rings S p) : coeffs_in_subring_analytic_functions_and_graded_rings S (n • p) := fun μ => by
  rw [← Nat.cast_smul_eq_nsmul ℂ, coeff_smul, smul_eq_mul]; exact mul_mem (natCast_mem S n) (hp μ)

theorem coeffs_in_subring_pderiv {S : Subring ℂ} (i : σ) {p : MvPolynomial σ ℂ} (hp : coeffs_in_subring_analytic_functions_and_graded_rings S p) : coeffs_in_subring_analytic_functions_and_graded_rings S (pderiv i p) :=
  fun μ => by
  rw [pderiv_expansion_analytic_functions_and_graded_rings, coeff_sum]
  refine sum_mem fun α _ => ?_
  rw [coeff_monomial]
  split_ifs
  · exact mul_mem (hp α) (natCast_mem S _)
  · exact zero_mem S

theorem derivation_aeval_pderiv_analytic_functions_and_graded_rings {R : Type} [CommRing R] [Algebra ℂ R] (x : σ → R) (D : Derivation ℂ R R) (i : σ) (u : R)
    (hD : ∀ j, D (x j) = if j = i then u else 0) (p : MvPolynomial σ ℂ) :
    D (aeval x p) = aeval x (pderiv i p) * u := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add, add_mul]
  | mul_X p j hp =>
    have e1 : D (aeval x (p * X j)) = aeval x p * D (x j) + x j * D (aeval x p) := by
      rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have e2 : pderiv i (p * X j) = p * pderiv i (X j) + X j * pderiv i p := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rw [e1, e2, hp, hD, pderiv_X]
    by_cases h : j = i
    · subst h; rw [if_pos rfl]; simp only [Pi.single_eq_same, map_add, map_mul, map_one, aeval_X]; ring
    · rw [if_neg h]; simp only [Pi.single_eq_of_ne h, map_add, map_mul, map_zero, aeval_X]; ring

theorem norm_monomial_bound_analytic_functions_and_graded_rings [Fintype σ] (z : σ → ℂ) (α : σ →₀ ℕ) : ‖∏ i ∈ α.support, z i ^ α i‖ ≤ ‖z‖ ^ α.degree := by
  rw [norm_prod, Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z i) _

theorem eval_norm_bound_analytic_functions_and_graded_rings [Fintype σ] {R : Type} [CommRing R] [Algebra ℂ R] (x : σ → R) (τ : ℂ ≃+* ℂ) (χ : R →+* ℂ)
    (hχ : ∀ c, χ (algebraMap ℂ R c) = τ c) (p : MvPolynomial σ ℂ) (t N : ℕ) (hp : homogeneous_shifted_degree p t N) :
    ‖χ (aeval x p)‖ * ‖χ ∘ x‖ ^ t ≤ twisted_coefficient_norm_sum τ p * ‖χ ∘ x‖ ^ N := by
  have e : twisted_coefficient_norm_sum τ p * ‖χ ∘ x‖ ^ N = ∑ μ ∈ p.support, ‖τ (p.coeff μ)‖ * ‖χ ∘ x‖ ^ N := by
    unfold twisted_coefficient_norm_sum; rw [Finset.sum_mul]
  rw [e]
  conv_lhs => rw [p.as_sum]
  rw [map_sum, map_sum]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg (norm_nonneg _) _)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun μ hμ => ?_
  rw [aeval_monomial, map_mul, hχ, Finsupp.prod, map_prod, norm_mul, mul_assoc, ← hp μ hμ, pow_add]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg _) _)) (norm_nonneg _)
  simp only [map_pow]
  exact norm_monomial_bound_analytic_functions_and_graded_rings (χ ∘ x) μ

theorem list_count_sum_eq_length [Fintype σ] (l : List σ) : ∑ i, l.count i = l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.count_cons, Finset.sum_add_distrib, ih]

theorem list_factorial_bound [Fintype σ] (l : List σ) :
    l.length.factorial ≤ Fintype.card σ ^ l.length * ∏ i, (l.count i).factorial := by
  have h1 := Nat.multinomial_spec (Finset.univ : Finset σ) (fun i => l.count i)
  rw [list_count_sum_eq_length] at h1
  have h2 : Nat.multinomial Finset.univ (fun i => l.count i) ≤ Fintype.card σ ^ l.length := by
    have h3 := Finset.sum_pow_eq_sum_piAntidiag (R := ℕ) (Finset.univ : Finset σ) (fun _ => 1) l.length
    simp only [one_pow, Finset.prod_const_one, mul_one, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h3
    rw [h3]
    exact Finset.single_le_sum (f := fun k => Nat.multinomial Finset.univ k) (fun _ _ => Nat.zero_le _)
      (Finset.mem_piAntidiag.mpr ⟨list_count_sum_eq_length l, fun i _ => Finset.mem_univ i⟩)
  rw [← h1, mul_comm]; exact Nat.mul_le_mul_right _ h2

theorem support_card_bound_analytic_functions_and_graded_rings [Fintype σ] (p : MvPolynomial σ ℂ) (D : ℕ) (hp : homogeneous_shifted_degree p 0 D) :
    p.support.card ≤ (D + 1) ^ Fintype.card σ := by
  have : p.support.card ≤ (Finset.univ : Finset (σ → Fin (D + 1))).card := by
    refine Finset.card_le_card_of_injOn (fun μ i => ⟨min (μ i) D, Nat.lt_succ_of_le (min_le_right _ _)⟩)
      (by intro a _; simp) ?_
    intro μ hμ ν hν h
    ext i
    have h1 : min (μ i) D = min (ν i) D := congrArg Fin.val (congrFun h i)
    have h_is_integral_9 : μ i ≤ D := (Finsupp.le_degree i μ).trans (by have := hp μ hμ; omega)
    have hc_applied : ν i ≤ D := (Finsupp.le_degree i ν).trans (by have := hp ν hν; omega)
    rwa [min_eq_left h_is_integral_9, min_eq_left hc_applied] at h1
  simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using this

end

theorem factorial_exp_inequality_analytic_functions_and_graded_rings (n k F e : ℕ) (β L T : ℝ) (hF : 0 < F) (h_log_factorial_bound : (n.factorial : ℝ) ≤ (e + 1 : ℝ) ^ n * F)
    (hβ : 0 ≤ β) (hL : 0 ≤ L) (hT : 1 ≤ T) (hq : β * (e + 1) * Real.exp 1 ≤ Real.exp T) :
    (β * (k + n + L)) ^ n / F ≤ Real.exp (L + (k + n) * T) := by
  have hx : 0 ≤ (k + n + L : ℝ) := by positivity
  have h1 : (k + n + L : ℝ) ^ n ≤ Real.exp (k + n + L) * n.factorial := by
    have := Real.pow_div_factorial_le_exp _ hx n
    rwa [div_le_iff₀ (by positivity)] at this
  rw [div_le_iff₀ (by exact_mod_cast hF)]
  calc (β * (k + n + L)) ^ n = β ^ n * (k + n + L) ^ n := mul_pow _ _ _
    _ ≤ β ^ n * (Real.exp (k + n + L) * n.factorial) := mul_le_mul_of_nonneg_left h1 (pow_nonneg hβ n)
    _ ≤ β ^ n * (Real.exp (k + n + L) * ((e + 1) ^ n * F)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_log_factorial_bound (Real.exp_pos _).le) (pow_nonneg hβ n)
    _ = (β * (e + 1) * Real.exp 1) ^ n * Real.exp (k + L) * F := by
        rw [mul_pow, mul_pow, show (k + n + L : ℝ) = n * 1 + (k + L) by ring, Real.exp_add, Real.exp_nat_mul]; ring
    _ ≤ Real.exp T ^ n * Real.exp (k + L) * F := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) (by positivity)
        exact pow_le_pow_left₀ (by positivity) hq n
    _ = Real.exp (n * T + (k + L)) * F := by rw [Real.exp_add (n * T) (k + L), Real.exp_nat_mul]
    _ ≤ Real.exp (L + (k + n) * T) * F := by
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sub_nonneg.mpr hT)]

theorem exp_growth_bound_analytic_functions_and_graded_rings (e d : ℕ) (Y local_chart_independence_structure : ℝ) (hY : (d + 2 : ℝ) ≤ Y) (h_poly_coeff_nonneg : 0 ≤ local_chart_independence_structure) (hA : local_chart_independence_structure ≤ (d + 2 : ℝ) ^ (e + 1)) :
    ((2 * d + 1) * (local_chart_independence_structure * Real.exp Y) + 1) * (e + 1) * Real.exp 1 ≤ Real.exp (Y ^ (2 * e + 5)) := by
  set E := Real.exp Y with hE
  have h_bound_plus_kappa : (2 : ℝ) ≤ Y := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  have hYE : Y + 1 ≤ E := Real.add_one_le_exp Y
  have implies_euclidean_plane : (2 : ℝ) ≤ E := by linarith
  have h_e_eq_zero : 0 ≤ E := by linarith
  have he1 : Real.exp 1 ≤ E := Real.exp_le_exp.mpr (by linarith)
  have h_exp_lower_bound_3 : (e + 1 : ℝ) ≤ E ^ e := by
    have h1 : e + 1 ≤ 2 ^ e := Nat.lt_two_pow_self
    have h2 : ((e + 1 : ℕ) : ℝ) ≤ ((2 ^ e : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h2
    exact h2.trans (pow_le_pow_left₀ (by norm_num) implies_euclidean_plane e)
  have h_w_nonneg : 0 ≤ Y ^ (e + 1) * E := by positivity
  have hB : (2 * d + 1) * (local_chart_independence_structure * E) + 1 ≤ 2 * Y ^ (e + 2) * E := by
    have h1 : local_chart_independence_structure * E ≤ Y ^ (e + 1) * E :=
      mul_le_mul_of_nonneg_right (hA.trans (pow_le_pow_left₀ (by positivity) hY _)) h_e_eq_zero
    have h2 : 1 ≤ Y ^ (e + 1) * E := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (by linarith)
    have h3 : (2 * d + 2 : ℝ) ≤ 2 * Y := by linarith
    calc (2 * d + 1) * (local_chart_independence_structure * E) + 1 ≤ (2 * d + 1) * (Y ^ (e + 1) * E) + Y ^ (e + 1) * E :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity)) h2
      _ = (2 * d + 2) * (Y ^ (e + 1) * E) := by ring
      _ ≤ 2 * Y * (Y ^ (e + 1) * E) := mul_le_mul_of_nonneg_right h3 h_w_nonneg
      _ = 2 * Y ^ (e + 2) * E := by ring
  have y_le_p : Y ^ (e + 2) ≤ E ^ (e + 2) := pow_le_pow_left₀ (by linarith) (by linarith) _
  have h_linear_map : ((2 * e + 5 : ℕ) : ℝ) * Y ≤ Y ^ (2 * e + 5) := by
    have h1 : 2 * e + 5 ≤ 2 ^ (2 * e + 4) := Nat.lt_two_pow_self
    have h2 : ((2 * e + 5 : ℕ) : ℝ) ≤ ((2 ^ (2 * e + 4) : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h2 ⊢
    have h3 : (2 : ℝ) ^ (2 * e + 4) ≤ Y ^ (2 * e + 4) := pow_le_pow_left₀ (by norm_num) h_bound_plus_kappa _
    rw [pow_succ]
    nlinarith
  calc ((2 * d + 1) * (local_chart_independence_structure * E) + 1) * (e + 1) * Real.exp 1 ≤ (2 * Y ^ (e + 2) * E) * E ^ e * E := by
        refine mul_le_mul (mul_le_mul hB h_exp_lower_bound_3 (by positivity) (by positivity)) he1 (Real.exp_pos _).le (by positivity)
    _ ≤ (E * E ^ (e + 2) * E) * E ^ e * E := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) h_e_eq_zero
        exact mul_le_mul_of_nonneg_right (mul_le_mul implies_euclidean_plane y_le_p (by positivity) h_e_eq_zero) h_e_eq_zero
    _ = E ^ (2 * e + 5) := by ring
    _ = Real.exp (((2 * e + 5 : ℕ) : ℝ) * Y) := by rw [hE, ← Real.exp_nat_mul]
    _ ≤ Real.exp (Y ^ (2 * e + 5)) := Real.exp_le_exp.mpr h_linear_map

theorem integral_element_conjugate_bounded (z : ℂ) (hz : IsIntegral ℚ z) : ∃ B : ℝ, 0 ≤ B ∧ ∀ τ : ℂ ≃+* ℂ, ‖τ z‖ ≤ B := by
  have hn : ∀ a ∈ ((minpoly ℚ z).aroots ℂ).map (‖·‖), (0 : ℝ) ≤ a := by
    intro a ha; obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp ha; exact norm_nonneg _
  refine ⟨(((minpoly ℚ z).aroots ℂ).map (‖·‖)).sum, Multiset.sum_nonneg hn, fun τ => ?_⟩
  have hr : τ z ∈ (minpoly ℚ z).aroots ℂ := by
    rw [Polynomial.mem_aroots]
    refine ⟨minpoly.ne_zero hz, ?_⟩
    have := Polynomial.aeval_algHom_apply (τ.toRingHom.toRatAlgHom) z (minpoly ℚ z)
    rw [minpoly.aeval, map_zero] at this
    exact this
  exact Multiset.single_le_sum hn _ (Multiset.mem_map_of_mem _ hr)

theorem integral_coefficient_polynomial_bounded {σ : Type} [DecidableEq σ] (q : MvPolynomial σ ℂ) (hq : ∀ μ, IsIntegral ℚ (q.coeff μ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ τ : ℂ ≃+* ℂ, twisted_coefficient_norm_sum τ q ≤ M := by
  choose B hB0 hB using fun μ => integral_element_conjugate_bounded (q.coeff μ) (hq μ)
  exact ⟨∑ μ ∈ q.support, B μ, Finset.sum_nonneg fun μ _ => hB0 μ,
    fun τ => by unfold twisted_coefficient_norm_sum; exact Finset.sum_le_sum fun μ _ => hB μ τ⟩

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {R : Type} [CommRing R] [Algebra ℂ R] {m : ℕ}

def linear_combo_eval (x : σ → R) (φ : Fin m → R) (P : Fin m → MvPolynomial σ ℂ) : R := ∑ b, aeval x (P b) * φ b

def derivation_step_polynomial (𝔇 : MvPolynomial σ ℂ) (Q : σ → Fin m → Fin m → MvPolynomial σ ℂ) (i : σ) (n : ℕ)
    (P : Fin m → MvPolynomial σ ℂ) : Fin m → MvPolynomial σ ℂ :=
  fun b => pderiv i (P b) * 𝔇 + ∑ a, P a * Q i a b - n • (pderiv i 𝔇 * P b)

def iterated_derivation_polynomial_analytic_functions_and_graded_rings (𝔇 : MvPolynomial σ ℂ) (Q : σ → Fin m → Fin m → MvPolynomial σ ℂ) (P₀ : Fin m → MvPolynomial σ ℂ) :
    List σ → Fin m → MvPolynomial σ ℂ
  | [] => P₀
  | i :: l => derivation_step_polynomial 𝔇 Q i l.length (iterated_derivation_polynomial_analytic_functions_and_graded_rings 𝔇 Q P₀ l)

def measure_sum (τ : ℂ ≃+* ℂ) (P : Fin m → MvPolynomial σ ℂ) : ℝ := ∑ b, twisted_coefficient_norm_sum τ (P b)

theorem derivation_step_commutes (x : σ → R) (δ : σ → Derivation ℂ R R) (𝔇 : MvPolynomial σ ℂ) (φ : Fin m → R)
    (Q : σ → Fin m → Fin m → MvPolynomial σ ℂ)
    (hxi : ∀ i, δ i (x i) = aeval x 𝔇) (hxl : ∀ i l, l ≠ i → δ i (x l) = 0)
    (hQ : ∀ i a, δ i (φ a) = linear_combo_eval x φ (Q i a)) (i : σ) (n : ℕ) (P : Fin m → MvPolynomial σ ℂ) :
    linear_combo_eval x φ (derivation_step_polynomial 𝔇 Q i n P) = δ i (linear_combo_eval x φ P) - ((n : R) * aeval x (pderiv i 𝔇)) * linear_combo_eval x φ P := by
  have hD : ∀ j, δ i (x j) = if j = i then aeval x 𝔇 else 0 := by
    intro j; split_ifs with h
    · subst h; exact hxi j
    · exact hxl i j h
  have hc := derivation_aeval_pderiv_analytic_functions_and_graded_rings x (δ i) i (aeval x 𝔇) hD
  have h1 : δ i (linear_combo_eval x φ P) = ∑ b, aeval x (pderiv i (P b) * 𝔇) * φ b + ∑ b, aeval x (∑ a, P a * Q i a b) * φ b := by
    have e1 : δ i (linear_combo_eval x φ P) = ∑ b, (aeval x (P b) * linear_combo_eval x φ (Q i b) + φ b * (aeval x (pderiv i (P b)) * aeval x 𝔇)) := by
      unfold linear_combo_eval
      rw [map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hc, hQ]
      rfl
    rw [e1, Finset.sum_add_distrib, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_mul]; ring
    · unfold linear_combo_eval
      simp only [map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
  have h2 : ((n : R) * aeval x (pderiv i 𝔇)) * linear_combo_eval x φ P = ∑ b, aeval x (n • (pderiv i 𝔇 * P b)) * φ b := by
    unfold linear_combo_eval
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_nsmul, map_mul, nsmul_eq_mul]; ring
  rw [h1, h2]
  unfold linear_combo_eval derivation_step_polynomial
  simp only [map_add, map_sub, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]

theorem iterated_derivation_commutes_analytic_functions_and_graded_rings (x : σ → R) (δ : σ → Derivation ℂ R R) (𝔇 : MvPolynomial σ ℂ) (φ : Fin m → R)
    (Q : σ → Fin m → Fin m → MvPolynomial σ ℂ)
    (hxi : ∀ i, δ i (x i) = aeval x 𝔇) (hxl : ∀ i l, l ≠ i → δ i (x l) = 0)
    (hQ : ∀ i a, δ i (φ a) = linear_combo_eval x φ (Q i a)) (P₀ : Fin m → MvPolynomial σ ℂ) (l : List σ) :
    linear_combo_eval x φ (iterated_derivation_polynomial_analytic_functions_and_graded_rings 𝔇 Q P₀ l) = def_root_group_frobenius x δ 𝔇 l (linear_combo_eval x φ P₀) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [iterated_derivation_polynomial_analytic_functions_and_graded_rings, derivation_step_commutes x δ 𝔇 φ Q hxi hxl hQ, ih]
    simp only [def_root_group_frobenius, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul]
    rfl

theorem derivation_step_degree_bound (𝔇 : MvPolynomial σ ℂ) (Q : σ → Fin m → Fin m → MvPolynomial σ ℂ) (κ : Fin m → ℕ) (d : ℕ)
    (h_ne_bot : homogeneous_shifted_degree 𝔇 0 (d + 1)) (log_height_bound_5 : ∀ i a b, homogeneous_shifted_degree (Q i a b) (κ b) (κ a + d)) (i : σ) (n N : ℕ)
    (P : Fin m → MvPolynomial σ ℂ) (hP : ∀ b, homogeneous_shifted_degree (P b) (κ b) N) (b : Fin m) :
    homogeneous_shifted_degree (derivation_step_polynomial 𝔇 Q i n P b) (κ b) (N + d) := by
  unfold derivation_step_polynomial
  refine homogeneous_shifted_degree_sub (homogeneous_shifted_degree_add ?_ ?_) ?_
  · exact prop_w_shift (prop_w_mul (prop_w_pderiv i (hP b)) h_ne_bot) (fun s hs => by omega)
  · exact prop_w_sum_finite _ _ fun a _ => prop_w_shift (prop_w_mul (hP a) (log_height_bound_5 i a b)) (fun s hs => by omega)
  · exact prop_w_nsmul n (prop_w_shift (prop_w_mul (prop_w_pderiv i h_ne_bot) (hP b)) (fun s hs => by omega))

theorem iterated_derivation_degree_bound_analytic_functions_and_graded_rings (𝔇 : MvPolynomial σ ℂ) (Q : σ → Fin m → Fin m → MvPolynomial σ ℂ) (κ : Fin m → ℕ) (d : ℕ)
    (h_ne_bot : homogeneous_shifted_degree 𝔇 0 (d + 1)) (log_height_bound_5 : ∀ i a b, homogeneous_shifted_degree (Q i a b) (κ b) (κ a + d)) (k : ℕ)
    (P₀ : Fin m → MvPolynomial σ ℂ) (h0 : ∀ b, homogeneous_shifted_degree (P₀ b) (κ b) k) (l : List σ) (b : Fin m) :
    homogeneous_shifted_degree (iterated_derivation_polynomial_analytic_functions_and_graded_rings 𝔇 Q P₀ l b) (κ b) (k + l.length * d) := by
  induction l generalizing b with
  | nil => simpa [iterated_derivation_polynomial_analytic_functions_and_graded_rings] using h0 b
  | cons i l ih =>
    have e : k + (i :: l).length * d = k + l.length * d + d := by rw [List.length_cons]; ring
    rw [e]
    exact derivation_step_degree_bound 𝔇 Q κ d h_ne_bot log_height_bound_5 i _ _ _ ih b

theorem iterate_poly_coefficients_in_subring (S : Subring ℂ) (𝔇 : MvPolynomial σ ℂ) (Q : σ → Fin m → Fin m → MvPolynomial σ ℂ)
    (h_ne_bot : coeffs_in_subring_analytic_functions_and_graded_rings S 𝔇) (hQ : ∀ i a b, coeffs_in_subring_analytic_functions_and_graded_rings S (Q i a b)) (P₀ : Fin m → MvPolynomial σ ℂ)
    (h0 : ∀ b, coeffs_in_subring_analytic_functions_and_graded_rings S (P₀ b)) (l : List σ) (b : Fin m) : coeffs_in_subring_analytic_functions_and_graded_rings S (iterated_derivation_polynomial_analytic_functions_and_graded_rings 𝔇 Q P₀ l b) := by
  induction l generalizing b with
  | nil => exact h0 b
  | cons i l ih =>
    exact coeffs_in_subring_sub (coeffs_in_subring_add (coeffs_in_subring_mul (coeffs_in_subring_pderiv i (ih b)) h_ne_bot)
      (coeffs_in_subring_sum _ _ fun a _ => coeffs_in_subring_mul (ih a) (hQ i a b))) (coeffs_in_subring_nsmul _ (coeffs_in_subring_mul (coeffs_in_subring_pderiv i h_ne_bot) (ih b)))

theorem single_step_height_bound_analytic_functions_and_graded_rings (τ : ℂ ≃+* ℂ) (𝔇 : MvPolynomial σ ℂ) (Q : σ → Fin m → Fin m → MvPolynomial σ ℂ) (κ : Fin m → ℕ)
    (d : ℕ) (A L : ℝ) (h_ne_bot : homogeneous_shifted_degree 𝔇 0 (d + 1)) (hA : twisted_coefficient_norm_sum τ 𝔇 ≤ A) (i : σ) (hL : ∀ a, ∑ b, twisted_coefficient_norm_sum τ (Q i a b) ≤ L)
    (n N : ℕ) (P : Fin m → MvPolynomial σ ℂ) (hP : ∀ b, homogeneous_shifted_degree (P b) (κ b) N) :
    measure_sum τ (derivation_step_polynomial 𝔇 Q i n P) ≤ (N * A + L + n * ((d + 1) * A)) * measure_sum τ P := by
  have total_coeff_degree : ∀ b, ∀ μ ∈ (P b).support, μ.degree ≤ N := fun b μ hμ => by have := hP b μ hμ; omega
  have h_degree_bound_2 : ∀ μ ∈ 𝔇.support, μ.degree ≤ d + 1 := fun μ hμ => by have := h_ne_bot μ hμ; omega
  have h_poly_coeff_nonneg : 0 ≤ A := (twisted_coefficient_norm_sum_nonneg τ 𝔇).trans hA
  have hpd : twisted_coefficient_norm_sum τ (pderiv i 𝔇) ≤ (d + 1) * A := by
    refine (weierstrass_norm_pderiv_le τ i 𝔇 (d + 1) h_degree_bound_2).trans ?_
    push_cast; exact mul_le_mul_of_nonneg_left hA (by positivity)
  have hb : ∀ b, twisted_coefficient_norm_sum τ (derivation_step_polynomial 𝔇 Q i n P b) ≤
      (N * A + n * ((d + 1) * A)) * twisted_coefficient_norm_sum τ (P b) + ∑ a, twisted_coefficient_norm_sum τ (P a) * twisted_coefficient_norm_sum τ (Q i a b) := by
    intro b
    unfold derivation_step_polynomial
    have t1 : twisted_coefficient_norm_sum τ (pderiv i (P b) * 𝔇) ≤ N * twisted_coefficient_norm_sum τ (P b) * A :=
      (weierstrass_norm_mul_le τ _ _).trans (mul_le_mul (weierstrass_norm_pderiv_le τ i (P b) N (total_coeff_degree b)) hA (twisted_coefficient_norm_sum_nonneg τ 𝔇)
        (mul_nonneg (Nat.cast_nonneg _) (twisted_coefficient_norm_sum_nonneg τ _)))
    have t2 : twisted_coefficient_norm_sum τ (∑ a, P a * Q i a b) ≤ ∑ a, twisted_coefficient_norm_sum τ (P a) * twisted_coefficient_norm_sum τ (Q i a b) :=
      (weierstrass_norm_finset_sum_le τ _ _).trans (Finset.sum_le_sum fun a _ => weierstrass_norm_mul_le τ _ _)
    have sum_bounded_by_next_growth : twisted_coefficient_norm_sum τ (n • (pderiv i 𝔇 * P b)) ≤ n * ((d + 1) * A * twisted_coefficient_norm_sum τ (P b)) :=
      (weierstrass_norm_nsmul_le τ n _).trans (mul_le_mul_of_nonneg_left ((weierstrass_norm_mul_le τ _ _).trans
        (mul_le_mul_of_nonneg_right hpd (twisted_coefficient_norm_sum_nonneg τ _))) (Nat.cast_nonneg n))
    have opaque_implication_3 := weierstrass_norm_sub_le τ (pderiv i (P b) * 𝔇 + ∑ a, P a * Q i a b) (n • (pderiv i 𝔇 * P b))
    have implies_four_properties := weierstrass_norm_add_le τ (pderiv i (P b) * 𝔇) (∑ a, P a * Q i a b)
    calc _ ≤ N * twisted_coefficient_norm_sum τ (P b) * A + ∑ a, twisted_coefficient_norm_sum τ (P a) * twisted_coefficient_norm_sum τ (Q i a b) + n * ((d + 1) * A * twisted_coefficient_norm_sum τ (P b)) := by
          linarith
      _ = _ := by ring
  unfold measure_sum
  refine (Finset.sum_le_sum fun b _ => hb b).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
  have : ∑ a, ∑ b, twisted_coefficient_norm_sum τ (P a) * twisted_coefficient_norm_sum τ (Q i a b) ≤ L * ∑ a, twisted_coefficient_norm_sum τ (P a) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← Finset.mul_sum, mul_comm]
    exact mul_le_mul_of_nonneg_right (hL a) (twisted_coefficient_norm_sum_nonneg τ _)
  nlinarith [this]

theorem iterated_height_bound_analytic_functions_and_graded_rings (τ : ℂ ≃+* ℂ) (𝔇 : MvPolynomial σ ℂ) (Q : σ → Fin m → Fin m → MvPolynomial σ ℂ) (κ : Fin m → ℕ)
    (d : ℕ) (A L : ℝ) (h_ne_bot : homogeneous_shifted_degree 𝔇 0 (d + 1)) (log_height_bound_5 : ∀ i a b, homogeneous_shifted_degree (Q i a b) (κ b) (κ a + d))
    (hA : twisted_coefficient_norm_sum τ 𝔇 ≤ A) (hL : ∀ i a, ∑ b, twisted_coefficient_norm_sum τ (Q i a b) ≤ L) (l_pos : 0 ≤ L) (k : ℕ)
    (P₀ : Fin m → MvPolynomial σ ℂ) (h0 : ∀ b, homogeneous_shifted_degree (P₀ b) (κ b) k) (l : List σ) :
    measure_sum τ (iterated_derivation_polynomial_analytic_functions_and_graded_rings 𝔇 Q P₀ l) ≤ (((2 * d + 1) * A + 1) * (k + l.length + L)) ^ l.length * measure_sum τ P₀ := by
  have h_poly_coeff_nonneg : 0 ≤ A := (twisted_coefficient_norm_sum_nonneg τ 𝔇).trans hA
  have beta_ne_zero : 0 ≤ (2 * d + 1) * A + 1 := by positivity
  induction l with
  | nil => simp [iterated_derivation_polynomial_analytic_functions_and_graded_rings]
  | cons i l ih =>
    have hs := single_step_height_bound_analytic_functions_and_graded_rings τ 𝔇 Q κ d A L h_ne_bot hA i (hL i) l.length (k + l.length * d) (iterated_derivation_polynomial_analytic_functions_and_graded_rings 𝔇 Q P₀ l)
      (iterated_derivation_degree_bound_analytic_functions_and_graded_rings 𝔇 Q κ d h_ne_bot log_height_bound_5 k P₀ h0 l)
    have quadratic_form_real_part_nonnegativity : 0 ≤ measure_sum τ (iterated_derivation_polynomial_analytic_functions_and_graded_rings 𝔇 Q P₀ l) := Finset.sum_nonneg fun _ _ => twisted_coefficient_norm_sum_nonneg τ _
    have hr0 : 0 ≤ measure_sum τ P₀ := Finset.sum_nonneg fun _ _ => twisted_coefficient_norm_sum_nonneg τ _
    have hf : ((k + l.length * d : ℕ) : ℝ) * A + L + l.length * ((d + 1) * A) ≤
        ((2 * d + 1) * A + 1) * (k + (l.length + 1) + L) := by
      have key : ((2 * d + 1) * A + 1) * (k + (l.length + 1) + L) - (((k + l.length * d : ℕ) : ℝ) * A + L + l.length * ((d + 1) * A))
          = 2 * d * A * k + (2 * d + 1) * A + (2 * d + 1) * A * L + k + l.length + 1 := by push_cast; ring
      have : 0 ≤ 2 * d * A * k + (2 * d + 1) * A + (2 * d + 1) * A * L + k + l.length + 1 := by positivity
      linarith
    have house_pow_le_pow_house : (((2 * d + 1) * A + 1) * (k + l.length + L)) ^ l.length ≤
        (((2 * d + 1) * A + 1) * (k + (l.length + 1) + L)) ^ l.length :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) beta_ne_zero) _
    simp only [iterated_derivation_polynomial_analytic_functions_and_graded_rings, List.length_cons]
    push_cast
    calc measure_sum τ (derivation_step_polynomial 𝔇 Q i l.length (iterated_derivation_polynomial_analytic_functions_and_graded_rings 𝔇 Q P₀ l))
        ≤ (((k + l.length * d : ℕ) : ℝ) * A + L + l.length * ((d + 1) * A)) * measure_sum τ (iterated_derivation_polynomial_analytic_functions_and_graded_rings 𝔇 Q P₀ l) := hs
      _ ≤ (((2 * d + 1) * A + 1) * (k + (l.length + 1) + L)) *
          ((((2 * d + 1) * A + 1) * (k + l.length + L)) ^ l.length * measure_sum τ P₀) :=
          mul_le_mul hf ih quadratic_form_real_part_nonnegativity (by positivity)
      _ ≤ (((2 * d + 1) * A + 1) * (k + (l.length + 1) + L)) *
          ((((2 * d + 1) * A + 1) * (k + (l.length + 1) + L)) ^ l.length * measure_sum τ P₀) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right house_pow_le_pow_house hr0) (by positivity)
      _ = _ := by ring

theorem aeval_monomial_scalar_mul (x : σ → R) (μ : σ →₀ ℕ) (c : ℂ) (r : R) :
    aeval x (monomial μ c) * r = c • (aeval x (monomial μ (1 : ℂ)) * r) := by
  rw [aeval_monomial, aeval_monomial, map_one, one_mul, Algebra.smul_def, mul_assoc]

theorem poly_approximation_witness (x : σ → R) (φ : Fin m → R) (κ : Fin m → ℕ) (S : Subring ℂ) (K : Set ℂ) (hSK : ∀ c ∈ S, c ∈ K)
    (N : ℕ) (P : Fin m → MvPolynomial σ ℂ) (hP : ∀ b, homogeneous_shifted_degree (P b) (κ b) N) (hS : ∀ b, coeffs_in_subring_analytic_functions_and_graded_rings S (P b)) :
    TransferData x φ κ K N (linear_combo_eval x φ P) := by
  unfold TransferData linear_combo_eval
  refine AddSubmonoid.sum_mem _ fun b _ => ?_
  rw [(P b).as_sum, map_sum, Finset.sum_mul]
  refine AddSubmonoid.sum_mem _ fun μ hμ => AddSubmonoid.subset_closure
    ⟨(P b).coeff μ, hSK _ (hS b μ), aeval x (monomial μ (1 : ℂ)) * φ b, ⟨b, μ, hP b μ hμ, rfl⟩, aeval_monomial_scalar_mul x μ _ _⟩

theorem poly_approximation_existence (x : σ → R) (φ : Fin m → R) (κ : Fin m → ℕ) (S : Subring ℂ) (N : ℕ) (r : R)
    (h : TransferData x φ κ (S : Set ℂ) N r) :
    ∃ P : Fin m → MvPolynomial σ ℂ, r = linear_combo_eval x φ P ∧ (∀ b, homogeneous_shifted_degree (P b) (κ b) N) ∧ ∀ b, coeffs_in_subring_analytic_functions_and_graded_rings S (P b) := by
  unfold TransferData at h
  induction h using AddSubmonoid.closure_induction with
  | mem u hu =>
    obtain ⟨c, hc, g, ⟨a, μ, hμ, rfl⟩, rfl⟩ := hu
    refine ⟨Pi.single a (monomial μ c), ?_, ?_, ?_⟩
    · unfold linear_combo_eval
      rw [Finset.sum_eq_single a (fun b _ hb => by rw [Pi.single_eq_of_ne hb, map_zero, zero_mul])
        (fun h => absurd (Finset.mem_univ a) h), Pi.single_eq_same]
      exact (aeval_monomial_scalar_mul x μ c (φ a)).symm
    · intro b
      by_cases hb : b = a
      · subst hb
        intro ν hν
        rw [Pi.single_eq_same] at hν
        rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hν)]
        exact hμ
      · rw [Pi.single_eq_of_ne hb]; exact homogeneous_shifted_degree_zero _ _
    · intro b ν
      by_cases hb : b = a
      · subst hb
        rw [Pi.single_eq_same, coeff_monomial]
        split_ifs
        · exact hc
        · exact zero_mem S
      · rw [Pi.single_eq_of_ne hb, MvPolynomial.coeff_zero]; exact zero_mem S
  | zero =>
    exact ⟨0, by simp [linear_combo_eval], fun b => homogeneous_shifted_degree_zero _ _, fun b μ => by simp [zero_mem]⟩
  | add u v _ _ hu boolean_component_weight =>
    obtain ⟨P, rfl, hP1, hP2⟩ := hu
    obtain ⟨P', rfl, h_pderiv_nonzero, two_pow_le_bound⟩ := boolean_component_weight
    refine ⟨P + P', ?_, fun b => homogeneous_shifted_degree_add (hP1 b) (h_pderiv_nonzero b), fun b => coeffs_in_subring_add (hP2 b) (two_pow_le_bound b)⟩
    simp only [linear_combo_eval, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

theorem norm_bound_poly_approximation (x : σ → R) (φ : Fin m → R) (κ : Fin m → ℕ) (τ : ℂ ≃+* ℂ) (χ : R →+* ℂ)
    (hχ : ∀ c, χ (algebraMap ℂ R c) = τ c) (C₀ : ℝ) (hφ : ∀ b, ‖χ (φ b)‖ ≤ Real.exp C₀ * ‖χ ∘ x‖ ^ κ b)
    (N : ℕ) (P : Fin m → MvPolynomial σ ℂ) (hP : ∀ b, homogeneous_shifted_degree (P b) (κ b) N) :
    ‖χ (linear_combo_eval x φ P)‖ ≤ Real.exp C₀ * measure_sum τ P * ‖χ ∘ x‖ ^ N := by
  unfold linear_combo_eval measure_sum
  rw [map_sum, Finset.mul_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [map_mul, norm_mul]
  calc ‖χ (aeval x (P b))‖ * ‖χ (φ b)‖ ≤ ‖χ (aeval x (P b))‖ * (Real.exp C₀ * ‖χ ∘ x‖ ^ κ b) :=
        mul_le_mul_of_nonneg_left (hφ b) (norm_nonneg _)
    _ = Real.exp C₀ * (‖χ (aeval x (P b))‖ * ‖χ ∘ x‖ ^ κ b) := by ring
    _ ≤ Real.exp C₀ * (twisted_coefficient_norm_sum τ (P b) * ‖χ ∘ x‖ ^ N) :=
        mul_le_mul_of_nonneg_left (eval_norm_bound_analytic_functions_and_graded_rings x τ χ hχ (P b) (κ b) N (hP b)) (Real.exp_pos _).le
    _ = _ := by ring

end

theorem height_bound_from_derivations_holds : trace_norm_inequality := by
  intro e
  refine ⟨2 * e + 5, ?_⟩
  intro R _ _ V x δ 𝔇 d hR m φ κ Y C₀ hφ h_coeff_degree_3 hY
  obtain ⟨-, -, -, homogeneous_poly_deriv_at_zero, hh, -, -⟩ := hR
  have hxi : ∀ i, δ i (x i) = aeval x 𝔇 := fun i => (homogeneous_poly_deriv_at_zero i).2.1
  have hxl : ∀ i l, l ≠ i → δ i (x l) = 0 := fun i l h => (homogeneous_poly_deriv_at_zero i).2.2 l h
  have hG : ∀ i a, ∃ P : Fin m → MvPolynomial (Fin (e + 1)) ℂ, δ i (φ a) = linear_combo_eval x φ P ∧
      (∀ b, homogeneous_shifted_degree (P b) (κ b) (κ a + d)) ∧ ∀ b, coeffs_in_subring_analytic_functions_and_graded_rings bounded_degree_at_power (P b) :=
    fun i a => poly_approximation_existence x φ κ bounded_degree_at_power (κ a + d) _ ((hφ a).2 i)
  choose Q hQ log_height_bound_5 hQs using hG
  have hQi : ∀ i a b μ, IsIntegral ℚ ((Q i a b).coeff μ) := fun i a b μ => hQs i a b μ
  choose M omega1_relation hM using fun i a b => integral_coefficient_polynomial_bounded (Q i a b) (hQi i a b)
  let L : ℝ := ∑ i, ∑ a, ∑ b, M i a b
  have l_pos : 0 ≤ L := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => omega1_relation i a b
  have hL : ∀ τ i a, ∑ b, twisted_coefficient_norm_sum τ (Q i a b) ≤ L := fun τ i a =>
    (Finset.sum_le_sum fun b _ => hM i a b τ).trans
      ((Finset.single_le_sum (f := fun a' => ∑ b, M i a' b)
        (fun a' _ => Finset.sum_nonneg fun b _ => omega1_relation i a' b) (Finset.mem_univ a)).trans
        (Finset.single_le_sum (f := fun i' => ∑ a', ∑ b, M i' a' b)
          (fun i' _ => Finset.sum_nonneg fun a' _ => Finset.sum_nonneg fun b _ => omega1_relation i' a' b) (Finset.mem_univ i)))
  have h_homogeneous_shifted : homogeneous_shifted_degree 𝔇 0 (d + 1) := homogeneous_prop_w 𝔇 (d + 1) hh
  have h_nonneg_34 : (0 : ℝ) ≤ (𝔇.support.card : ℝ) := Nat.cast_nonneg _
  have hA : ∀ τ : ℂ ≃+* ℂ, twisted_coefficient_norm_sum τ 𝔇 ≤ (𝔇.support.card : ℝ) * Real.exp Y := fun τ => by
    unfold twisted_coefficient_norm_sum
    calc ∑ μ ∈ 𝔇.support, ‖τ (𝔇.coeff μ)‖ ≤ ∑ μ ∈ 𝔇.support, Real.exp Y :=
          Finset.sum_le_sum fun μ _ => (h_coeff_degree_3 μ).2 τ
      _ = (𝔇.support.card : ℝ) * Real.exp Y := by rw [Finset.sum_const, nsmul_eq_mul]
  have h_chart_def : (𝔇.support.card : ℝ) ≤ (d + 2 : ℝ) ^ (e + 1) := by
    have h1 := support_card_bound_analytic_functions_and_graded_rings 𝔇 (d + 1) h_homogeneous_shifted
    rw [Fintype.card_fin] at h1
    have h2 : (𝔇.support.card : ℝ) ≤ ((d + 1 + 1) ^ (e + 1) : ℕ) := by exact_mod_cast h1
    refine h2.trans (le_of_eq ?_); push_cast; ring
  let Sf : Finset ℂ := 𝔇.support.image (fun μ => 𝔇.coeff μ) ∪ Finset.univ.biUnion
    (fun t : Fin (e + 1) × Fin m × Fin m => (Q t.1 t.2.1 t.2.2).support.image (fun μ => (Q t.1 t.2.1 t.2.2).coeff μ))
  have h_finite_4 : ∀ z ∈ Sf, IsIntegral ℚ z := by
    intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · obtain ⟨μ, _, rfl⟩ := Finset.mem_image.mp h
      exact (h_coeff_degree_3 μ).1.tower_top
    · obtain ⟨t, _, h⟩ := Finset.mem_biUnion.mp h
      obtain ⟨μ, _, rfl⟩ := Finset.mem_image.mp h
      exact hQi _ _ _ μ
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Sf : Set ℂ)
  have hfin : FiniteDimensional ℚ K := by
    have : Finite (Sf : Set ℂ) := Sf.finite_toSet.to_subtype
    exact IntermediateField.finiteDimensional_adjoin fun z hz => h_finite_4 z hz
  let quaternion_lie_algebra_lift : Subring ℂ := K.toSubalgebra.toSubring
  have h_coeffs_in_subring : coeffs_in_subring_analytic_functions_and_graded_rings quaternion_lie_algebra_lift 𝔇 := fun μ => by
    by_cases hμ : μ ∈ 𝔇.support
    · exact IntermediateField.subset_adjoin ℚ (Sf : Set ℂ) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hμ))
    · rw [MvPolynomial.notMem_support_iff.mp hμ]; exact zero_mem quaternion_lie_algebra_lift
  have h_spectral_bound : ∀ i a b, coeffs_in_subring_analytic_functions_and_graded_rings quaternion_lie_algebra_lift (Q i a b) := fun i a b μ => by
    by_cases hμ : μ ∈ (Q i a b).support
    · exact IntermediateField.subset_adjoin ℚ (Sf : Set ℂ) (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨(i, a, b), Finset.mem_univ _, Finset.mem_image_of_mem (fun μ => (Q i a b).coeff μ) hμ⟩))
    · rw [MvPolynomial.notMem_support_iff.mp hμ]; exact zero_mem quaternion_lie_algebra_lift
  refine ⟨C₀ + L, K, hfin, ?_⟩
  intro k g hg l
  obtain ⟨a, μ, hμ, rfl⟩ := hg
  let P₀ : Fin m → MvPolynomial (Fin (e + 1)) ℂ := Pi.single a (monomial μ 1)
  have f_eval_zero : linear_combo_eval x φ P₀ = aeval x (monomial μ (1 : ℂ)) * φ a := by
    unfold linear_combo_eval
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [P₀, Pi.single_eq_of_ne hb])
      (fun h => absurd (Finset.mem_univ a) h)]
    simp [P₀]
  have h0 : ∀ b, homogeneous_shifted_degree (P₀ b) (κ b) k := by
    intro b
    by_cases hb : b = a
    · subst hb
      intro ν hν
      simp only [P₀, Pi.single_eq_same] at hν
      rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hν)]
      exact hμ
    · simp only [P₀, Pi.single_eq_of_ne hb]; exact homogeneous_shifted_degree_zero _ _
  have zero_in_s : ∀ b, coeffs_in_subring_analytic_functions_and_graded_rings quaternion_lie_algebra_lift (P₀ b) := by
    intro b ν
    by_cases hb : b = a
    · subst hb
      simp only [P₀, Pi.single_eq_same, coeff_monomial]
      split_ifs
      · exact one_mem quaternion_lie_algebra_lift
      · exact zero_mem quaternion_lie_algebra_lift
    · simp only [P₀, Pi.single_eq_of_ne hb, MvPolynomial.coeff_zero]; exact zero_mem quaternion_lie_algebra_lift
  have h_beta_nat_multiple := iterated_derivation_commutes_analytic_functions_and_graded_rings x δ 𝔇 φ Q hxi hxl hQ P₀ l
  rw [f_eval_zero] at h_beta_nat_multiple
  have monic_proof := iterated_derivation_degree_bound_analytic_functions_and_graded_rings 𝔇 Q κ d h_homogeneous_shifted log_height_bound_5 k P₀ h0 l
  refine ⟨?_, ?_⟩
  · rw [← h_beta_nat_multiple]
    exact poly_approximation_witness x φ κ quaternion_lie_algebra_lift K (fun c hc => hc) _ _ monic_proof (iterate_poly_coefficients_in_subring quaternion_lie_algebra_lift 𝔇 Q h_coeffs_in_subring h_spectral_bound P₀ zero_in_s l)
  · intro τ χ hχ
    have hr0 : measure_sum τ P₀ ≤ 1 := by
      unfold measure_sum
      rw [Finset.sum_eq_single a (fun b _ hb => by simp [P₀, Pi.single_eq_of_ne hb, weierstrass_norm_zero])
        (fun h => absurd (Finset.mem_univ a) h)]
      simp only [P₀, Pi.single_eq_same]
      exact (weierstrass_norm_monomial_le τ μ 1).trans (by simp)
    have is_match_at := iterated_height_bound_analytic_functions_and_graded_rings τ 𝔇 Q κ d ((𝔇.support.card : ℝ) * Real.exp Y) L h_homogeneous_shifted log_height_bound_5 (hA τ) (hL τ) l_pos k P₀ h0 l
    have hb := norm_bound_poly_approximation x φ κ τ χ hχ C₀ (fun b => (hφ b).1 τ χ hχ) _ _ monic_proof
    have beta_ne_zero : (0 : ℝ) ≤ (2 * d + 1) * ((𝔇.support.card : ℝ) * Real.exp Y) + 1 :=
      add_nonneg (mul_nonneg (by positivity) (mul_nonneg h_nonneg_34 (Real.exp_pos _).le)) zero_le_one
    have hF : 0 < and_for_large_k l := Finset.prod_pos fun i _ => Nat.factorial_pos _
    have h_log_factorial_bound : (l.length.factorial : ℝ) ≤ (e + 1 : ℝ) ^ l.length * (and_for_large_k l : ℕ) := by
      have := list_factorial_bound l
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    have hT : (1 : ℝ) ≤ Y ^ (2 * e + 5) :=
      one_le_pow₀ (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith)
    have hq := exp_growth_bound_analytic_functions_and_graded_rings e d Y _ hY h_nonneg_34 h_chart_def
    have hasFDeriv_re_of_hasDerivAt := factorial_exp_inequality_analytic_functions_and_graded_rings l.length k (and_for_large_k l) e _ L (Y ^ (2 * e + 5)) hF h_log_factorial_bound beta_ne_zero l_pos hT hq
    have hc : ‖τ (((1 : ℕ) : ℂ) ^ (2 * l.length) / (and_for_large_k l : ℂ))‖ = 1 / (and_for_large_k l : ℝ) := by
      rw [map_div₀, map_pow, map_natCast, map_natCast]; simp
    unfold graph_is_open
    rw [Algebra.smul_def, map_mul, hχ, ← h_beta_nat_multiple, norm_mul, hc]
    have hB0 : 0 ≤ ‖χ ∘ x‖ ^ (k + l.length * d) := by positivity
    calc 1 / (and_for_large_k l : ℝ) * ‖χ (linear_combo_eval x φ (iterated_derivation_polynomial_analytic_functions_and_graded_rings 𝔇 Q P₀ l))‖
        ≤ 1 / (and_for_large_k l : ℝ) * (Real.exp C₀ * ((((2 * d + 1) * ((𝔇.support.card : ℝ) * Real.exp Y) + 1) *
            (k + l.length + L)) ^ l.length * 1) * ‖χ ∘ x‖ ^ (k + l.length * d)) := by
          refine mul_le_mul_of_nonneg_left (hb.trans ?_) (by positivity)
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (is_match_at.trans ?_) (Real.exp_pos _).le) hB0
          exact mul_le_mul_of_nonneg_left hr0 (by positivity)
      _ = Real.exp C₀ * ((((2 * d + 1) * ((𝔇.support.card : ℝ) * Real.exp Y) + 1) *
            (k + l.length + L)) ^ l.length / and_for_large_k l) * ‖χ ∘ x‖ ^ (k + l.length * d) := by ring
      _ ≤ Real.exp C₀ * Real.exp (L + (k + l.length) * Y ^ (2 * e + 5)) * ‖χ ∘ x‖ ^ (k + l.length * d) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hasFDeriv_re_of_hasDerivAt (Real.exp_pos _).le) hB0
      _ = Real.exp (C₀ + L + (k + l.length) * Y ^ (2 * e + 5)) * ‖χ ∘ x‖ ^ (k + l.length * d) := by
          rw [← Real.exp_add]; congr 2; ring

end almost_complex_lattice_automorphic.analytic_functions_and_graded_rings
