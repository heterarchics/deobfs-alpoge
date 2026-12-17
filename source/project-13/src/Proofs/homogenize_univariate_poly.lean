import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Polynomial.Div

section

noncomputable section
namespace bounded_height_framework.height_bound_framework
open MvPolynomial

def linear_form_product {K : Type} [Field K] {q : ℕ} (g₀ : K) (θ : Fin q → K) (v : Fin q) :
    MvPolynomial (Fin 2) K :=
  C g₀ * ∏ w ∈ Finset.univ.erase v, (X 1 - C (θ w) * X 0)

def homogeneous_decomposition_statement_height_bound_framework_4 : Prop :=
  ∀ (K : Type) [Field K] (q C N : ℕ) (g₀ : K) (θ : Fin q → K), 1 ≤ q → g₀ ≠ 0 →
      Function.Injective θ → q * C ≤ N →
    ∀ P : MvPolynomial (Fin 2) K, P.IsHomogeneous N →
      ∃ h : Fin q → MvPolynomial (Fin 2) K, (∀ v, (h v).IsHomogeneous (N - (q - 1) * C)) ∧
        P = ∑ v, h v * linear_form_product g₀ θ v ^ C

end bounded_height_framework.height_bound_framework

end

end

section

noncomputable section
namespace bounded_height_framework.height_bound_framework

open Finset

section OneVariable

open Polynomial

variable {K : Type} [Field K]

theorem polynomial_decomposition_via_roots {q : ℕ} (e N : ℕ) (θ : Fin q → K) (v₀ : Fin q)
    (hθ : Function.Injective θ) (hN : q * e ≤ N) (p : K[X]) (hp : p.natDegree ≤ N) :
    ∃ r : Fin q → K[X], (∀ v, (r v).natDegree ≤ N - (q - 1) * e) ∧
      p = ∑ v, r v * ∏ w ∈ univ.erase v, (X - C (θ w)) ^ e := by
  classical
  have : Nonempty (Fin q) := ⟨v₀⟩
  have hq : 1 ≤ q := Fin.pos v₀
  have h_approx_2 : (q - 1) * e + e = q * e := by
    conv_rhs => rw [show q = (q - 1) + 1 by omega]
    ring
  set L : Fin q → K[X] := fun w => (X - C (θ w)) ^ e
  have h_nat_degree_bound : ∀ w, (L w).Monic := fun w => (monic_X_sub_C _).pow _
  have degree_of_bound : ∀ w, (L w).natDegree = e := fun w => by simp [L]
  have hcop : Pairwise (Function.onFun IsCoprime L) := fun a b hab =>
    (pairwise_coprime_X_sub_C hθ hab).pow
  obtain ⟨μ, hμ⟩ := exists_sum_eq_one_iff_pairwise_coprime'.mpr hcop
  set f : Fin q → K[X] := fun v => ∏ w ∈ univ.erase v, L w
  have hμ' : ∑ v, μ v * f v = 1 := by simpa [f, Finset.compl_singleton] using hμ
  have monic_2 : ∀ v, (f v).Monic := fun v => monic_prod_of_monic _ _ fun w _ => h_nat_degree_bound w
  have h_eq_aeval : ∀ v, (f v).natDegree = (q - 1) * e := fun v => by
    rw [natDegree_prod_of_monic _ _ fun w _ => h_nat_degree_bound w]
    simp [degree_of_bound, Finset.card_erase_of_mem]
  have hF : ∀ v, L v * f v = ∏ w, L w := fun v => Finset.mul_prod_erase _ _ (mem_univ v)
  set R : Fin q → K[X] := fun v => (p * μ v) %ₘ L v
  set Q : Fin q → K[X] := fun v => (p * μ v) /ₘ L v
  set S : K[X] := (∑ v, Q v) * L v₀
  set r : Fin q → K[X] := fun v => R v + if v = v₀ then S else 0
  have hsum : p = ∑ v, r v * f v := by
    calc p = p * ∑ v, μ v * f v := by rw [hμ', mul_one]
      _ = ∑ v, (p * μ v) * f v := by
            rw [Finset.mul_sum]
            simp only [mul_assoc]
      _ = ∑ v, (R v + L v * Q v) * f v := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [modByMonic_add_div]
      _ = ∑ v, R v * f v + (∑ v, Q v) * ∏ w, L w := by
            rw [Finset.sum_mul, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [← hF v]; ring
      _ = ∑ v, r v * f v := by
            simp only [r, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
              Finset.sum_ite_eq', mem_univ, ite_true, S, ← hF v₀]
            ring
  have h_sign_order_bounds : ∀ v, (R v).natDegree + (q - 1) * e ≤ N := fun v => by
    by_cases h0 : R v = 0
    · rw [h0, natDegree_zero]; omega
    · have := natDegree_lt_natDegree h0 (degree_modByMonic_lt (p * μ v) (h_nat_degree_bound v))
      rw [degree_of_bound] at this
      omega
  refine ⟨r, fun v => ?_, hsum⟩
  by_cases boolean_component_weight : v = v₀
  · subst boolean_component_weight
    have h_prod_bound : r v * f v = p - ∑ w ∈ univ.erase v, R w * f w := by
      rw [eq_sub_iff_add_eq]
      conv_rhs => rw [hsum]
      rw [← Finset.add_sum_erase _ _ (mem_univ v)]
      congr 1
      refine Finset.sum_congr rfl fun w hw => ?_
      simp [r, Finset.ne_of_mem_erase hw]
    have hle : (r v * f v).natDegree ≤ N := by
      rw [h_prod_bound]
      refine (natDegree_sub_le _ _).trans (max_le hp ?_)
      refine natDegree_sum_le_of_forall_le _ _ fun w _ => ?_
      exact (natDegree_mul_le).trans (by rw [h_eq_aeval]; exact h_sign_order_bounds w)
    by_cases h0 : r v = 0
    · rw [h0, natDegree_zero]; exact Nat.zero_le _
    · rw [natDegree_mul h0 (monic_2 v).ne_zero, h_eq_aeval] at hle
      omega
  · have : r v = R v := by simp [r, boolean_component_weight]
    rw [this]
    have := h_sign_order_bounds v
    omega

end OneVariable

open MvPolynomial

variable {K : Type} [Field K]

def mv_to_univariate_eval_height_bound_framework_4 : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K :=
  aeval ![1, Polynomial.X]

def homogenize_linear_map (M : ℕ) : Polynomial K →ₗ[K] MvPolynomial (Fin 2) K where
  toFun p := ∑ i ∈ range (M + 1), C (p.coeff i) * X 0 ^ (M - i) * X 1 ^ i
  map_add' p p' := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c p := by simp [Finset.mul_sum, smul_eq_C_mul, mul_assoc]

theorem homogenize_explicit_formula (M : ℕ) (p : Polynomial K) :
    homogenize_linear_map M p = ∑ i ∈ range (M + 1), C (p.coeff i) * X 0 ^ (M - i) * X 1 ^ i := rfl

theorem is_homogeneous_height_bound_framework_4 (M : ℕ) (p : Polynomial K) : (homogenize_linear_map M p).IsHomogeneous M := by
  rw [homogenize_explicit_formula]
  refine IsHomogeneous.sum _ _ _ fun i hi => ?_
  have hi' : i ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have := ((isHomogeneous_C (Fin 2) (p.coeff i)).mul
      (isHomogeneous_X_pow (R := K) (0 : Fin 2) (M - i))).mul
    (isHomogeneous_X_pow (R := K) (1 : Fin 2) i)
  convert this using 1
  omega

theorem homogenize_then_eval_recovers_p {M : ℕ} {p : Polynomial K} (hp : p.natDegree ≤ M) :
    mv_to_univariate_eval_height_bound_framework_4 (homogenize_linear_map M p) = p := by
  rw [homogenize_explicit_formula, map_sum]
  conv_rhs => rw [p.as_sum_range' (M + 1) (Nat.lt_succ_of_le hp)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mv_to_univariate_eval_height_bound_framework_4, Polynomial.C_mul_X_pow_eq_monomial]

theorem nat_degree_of_univariate_homogenization_bounded (M : ℕ) (p : Polynomial K) :
    (mv_to_univariate_eval_height_bound_framework_4 (homogenize_linear_map M p)).natDegree ≤ M := by
  rw [homogenize_explicit_formula, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  have hi' : i ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hi)
  simpa [mv_to_univariate_eval_height_bound_framework_4, Polynomial.C_eq_algebraMap] using
    (Polynomial.natDegree_C_mul_X_pow_le (p.coeff i) i).trans hi'

theorem inverse_of_height_bound_framework_4 {M : ℕ} {P : MvPolynomial (Fin 2) K} (hP : P.IsHomogeneous M) :
    homogenize_linear_map M (mv_to_univariate_eval_height_bound_framework_4 P) = P := by
  classical
  conv_rhs => rw [P.as_sum]
  conv_lhs => rw [P.as_sum]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have total_coeff_degree : d 0 + d 1 = M := by
    have := hP (mem_support_iff.mp hd)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at this
    simpa [Fin.sum_univ_two] using this
  have h_bivar_to_univar_monomial : mv_to_univariate_eval_height_bound_framework_4 (monomial d (P.coeff d)) =
      Polynomial.C (P.coeff d) * Polynomial.X ^ (d 1) := by
    simp [mv_to_univariate_eval_height_bound_framework_4, aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two,
        Polynomial.C_eq_algebraMap]
  rw [h_bivar_to_univar_monomial, homogenize_explicit_formula, Finset.sum_eq_single (d 1)]
  · simp only [Polynomial.coeff_C_mul_X_pow, ite_true]
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
      show M - d 1 = d 0 by omega, mul_assoc]
  · intro i _ hi
    simp [hi]
  · intro h
    exact absurd (mem_range.mpr (by omega)) h

theorem nat_degree_of_dehomogenization_bounded {M : ℕ} {P : MvPolynomial (Fin 2) K} (hP : P.IsHomogeneous M) :
    (mv_to_univariate_eval_height_bound_framework_4 P).natDegree ≤ M := by
  rw [← inverse_of_height_bound_framework_4 hP]
  exact nat_degree_of_univariate_homogenization_bounded M _

theorem homogenization_of_root_product {q : ℕ} (g₀ : K) (θ : Fin q → K) (v : Fin q) :
    mv_to_univariate_eval_height_bound_framework_4 (linear_form_product g₀ θ v) =
      Polynomial.C g₀ * ∏ w ∈ univ.erase v, (Polynomial.X - Polynomial.C (θ w)) := by
  simp [mv_to_univariate_eval_height_bound_framework_4, linear_form_product, map_prod, Polynomial.C_eq_algebraMap]

theorem linear_form_product_homogeneous {q : ℕ} (g₀ : K) (θ : Fin q → K) (v : Fin q) :
    (linear_form_product g₀ θ v).IsHomogeneous (q - 1) := by
  have h_linear_map_2 : ∀ w, (X 1 - C (θ w) * X 0 : MvPolynomial (Fin 2) K).IsHomogeneous 1 := fun w =>
    (isHomogeneous_X K 1).sub (by simpa using (isHomogeneous_C (Fin 2) (θ w)).mul
                                    (isHomogeneous_X K 0))
  have := (isHomogeneous_C (Fin 2) g₀).mul (IsHomogeneous.prod (univ.erase v)
      (fun w => X 1 - C (θ w) * X 0) (fun _ => 1) fun w _ => h_linear_map_2 w)
  unfold linear_form_product
  convert this using 1
  simp [Finset.card_erase_of_mem]

theorem homogeneous_polynomial_decomposition_height_bound_framework_4 : homogeneous_decomposition_statement_height_bound_framework_4 := by
  intro K _ q e N g₀ θ hq hg₀ hθ hN P hP
  classical
  set v₀ : Fin q := ⟨0, hq⟩
  obtain ⟨r, hr, hsum⟩ := polynomial_decomposition_via_roots e N θ v₀ hθ hN (mv_to_univariate_eval_height_bound_framework_4 P)
    (nat_degree_of_dehomogenization_bounded hP)
  set h : Fin q → MvPolynomial (Fin 2) K :=
    fun v => homogenize_linear_map (N - (q - 1) * e) (Polynomial.C (g₀ ^ e)⁻¹ * r v) with hh
  refine ⟨h, fun v => is_homogeneous_height_bound_framework_4 _ _, ?_⟩
  have total_coeff_degree : ∀ v, (Polynomial.C (g₀ ^ e)⁻¹ * r v).natDegree ≤ N - (q - 1) * e := fun v =>
    (Polynomial.natDegree_C_mul_le _ _).trans (hr v)
  have h_algebra_map_eq : (∑ v, h v * linear_form_product g₀ θ v ^ e).IsHomogeneous N := by
    refine IsHomogeneous.sum _ _ _ fun v _ => ?_
    have := (is_homogeneous_height_bound_framework_4 (N - (q - 1) * e) (Polynomial.C (g₀ ^ e)⁻¹ * r v)).mul
      ((linear_form_product_homogeneous g₀ θ v).pow e)
    convert this using 1
    have : (q - 1) * e ≤ q * e := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    omega
  rw [← inverse_of_height_bound_framework_4 hP, ← inverse_of_height_bound_framework_4 h_algebra_map_eq]
  congr 1
  rw [hsum, map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have kernel_nonzero : g₀ ^ e ≠ 0 := pow_ne_zero _ hg₀
  rw [map_mul, map_pow, hh, homogenize_then_eval_recovers_p (total_coeff_degree v), homogenization_of_root_product, mul_pow,
    Finset.prod_pow, ← Polynomial.C_pow, mul_comm (Polynomial.C (g₀ ^ e)⁻¹) (r v), mul_assoc,
    ← mul_assoc (Polynomial.C (g₀ ^ e)⁻¹), ← Polynomial.C_mul, inv_mul_cancel₀ kernel_nonzero, Polynomial.C_1,
    one_mul]

end bounded_height_framework.height_bound_framework

end

end
