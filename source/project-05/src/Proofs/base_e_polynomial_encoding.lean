module
public import Proofs.squarefree_bezout_resultant
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.residue_field_derivations

open Polynomial Finset

private def base_e_encoding {n : ℕ} (e : ℕ) (s : Fin n →₀ ℕ) : ℕ :=
  ∑ i : Fin n, s i * (e + 1) ^ (i : ℕ)

private def base_e_eval_hom {n : ℕ} (e : ℕ) : MvPolynomial (Fin n) ℤ →ₐ[ℤ] ℤ[X] :=
  MvPolynomial.aeval fun i : Fin n => (X : ℤ[X]) ^ ((e + 1) ^ (i : ℕ))

private lemma base_e_encoding_bounded {n e : ℕ} {s : Fin n →₀ ℕ} (h : ∀ i, s i ≤ e) :
    base_e_encoding e s < (e + 1) ^ n := by
  let f : Fin n → Fin (e + 1) := fun i => ⟨s i, Nat.lt_succ_of_le (h i)⟩
  have hf := (finFunctionFinEquiv f).isLt
  rw [finFunctionFinEquiv_apply] at hf
  exact hf

private lemma base_e_encoding_injective {n e : ℕ} {s t : Fin n →₀ ℕ} (hs : ∀ i, s i ≤ e)
    (ht : ∀ i, t i ≤ e) (hst : base_e_encoding e s = base_e_encoding e t) : s = t := by
  let f : Fin n → Fin (e + 1) := fun i => ⟨s i, Nat.lt_succ_of_le (hs i)⟩
  let g : Fin n → Fin (e + 1) := fun i => ⟨t i, Nat.lt_succ_of_le (ht i)⟩
  have hfg : finFunctionFinEquiv f = finFunctionFinEquiv g := by
    apply Fin.ext
    rw [finFunctionFinEquiv_apply, finFunctionFinEquiv_apply]
    exact hst
  have := finFunctionFinEquiv.injective hfg
  ext i
  exact congrArg Fin.val (congrFun this i)

private lemma mvpoly_degree_bound {n e : ℕ} {P : MvPolynomial (Fin n) ℤ}
    (hP : P.totalDegree ≤ e) {s : Fin n →₀ ℕ} (hs : s ∈ P.support) (i : Fin n) : s i ≤ e :=
  calc s i ≤ ∑ j, s j := Finset.single_le_sum (fun j _ => Nat.zero_le (s j)) (mem_univ i)
    _ = s.sum fun _ m => m := (Finsupp.sum_fintype s (fun _ m => m) fun _ => rfl).symm
    _ ≤ P.totalDegree := MvPolynomial.le_totalDegree hs
    _ ≤ e := hP

private lemma encode_monomial {n : ℕ} (e : ℕ) (s : Fin n →₀ ℕ) (c : ℤ) :
    base_e_eval_hom e (MvPolynomial.monomial s c) = C c * X ^ base_e_encoding e s := by
  have H_product_rule : ∏ i : Fin n, ((X : ℤ[X]) ^ ((e + 1) ^ (i : ℕ))) ^ (s i) =
      X ^ base_e_encoding e s := by
    rw [base_e_encoding, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_mul, mul_comm]
  rw [base_e_eval_hom, MvPolynomial.aeval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), H_product_rule, Polynomial.algebraMap_eq]

private lemma encode_as_sum {n : ℕ} (e : ℕ) (P : MvPolynomial (Fin n) ℤ) :
    base_e_eval_hom e P =
      ∑ s ∈ P.support, C (P.coeff s) * X ^ base_e_encoding e s := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun s _ => encode_monomial e s (P.coeff s)

private lemma encode_coeff_formula {n : ℕ} (e : ℕ) (P : MvPolynomial (Fin n) ℤ) (k : ℕ) :
    (base_e_eval_hom e P).coeff k =
      ∑ s ∈ P.support, if k = base_e_encoding e s then P.coeff s else 0 := by
  rw [encode_as_sum, Polynomial.finsetSum_coeff]
  exact Finset.sum_congr rfl fun s _ => coeff_C_mul_X_pow _ _ _

private lemma encode_coeff_at_exponent {n e : ℕ} {P : MvPolynomial (Fin n) ℤ}
    (hP : P.totalDegree ≤ e) {s : Fin n →₀ ℕ} (hs : s ∈ P.support) :
    (base_e_eval_hom e P).coeff (base_e_encoding e s) = P.coeff s := by
  rw [encode_coeff_formula, Finset.sum_eq_single s]
  · exact ite_eq_left_iff.2 fun h => absurd rfl h
  · intro t ht height_one_spectrum_of_maximal
    refine ite_eq_right_iff.2 fun h => absurd ?_ height_one_spectrum_of_maximal
    exact (base_e_encoding_injective (mvpoly_degree_bound hP hs)
      (mvpoly_degree_bound hP ht) h).symm
  · intro h
    exact absurd hs h

private lemma encode_coeff_zero_unmatched {n e : ℕ} {P : MvPolynomial (Fin n) ℤ} {k : ℕ}
    (hk : ∀ s ∈ P.support, base_e_encoding e s ≠ k) : (base_e_eval_hom e P).coeff k = 0 := by
  rw [encode_coeff_formula]
  exact Finset.sum_eq_zero fun s hs => ite_eq_right_iff.2 fun h => absurd h.symm (hk s hs)

private lemma encode_coeff_bounded {n e H : ℕ} {P : MvPolynomial (Fin n) ℤ}
    (hP : P.totalDegree ≤ e) (hH : ∀ s, |P.coeff s| ≤ (H : ℤ)) (k : ℕ) :
    |(base_e_eval_hom e P).coeff k| ≤ (H : ℤ) := by
  by_cases h : ∃ s ∈ P.support, base_e_encoding e s = k
  · obtain ⟨s, hs, rfl⟩ := h
    rw [encode_coeff_at_exponent hP hs]
    exact hH s
  · push Not at h
    rw [encode_coeff_zero_unmatched h, abs_zero]
    exact Int.natCast_nonneg H

private lemma encode_natDegree_bound {n e : ℕ} {P : MvPolynomial (Fin n) ℤ}
    (hP : P.totalDegree ≤ e) : (base_e_eval_hom e P).natDegree < (e + 1) ^ n := by
  have hpos : 0 < (e + 1) ^ n := by positivity
  have hle : (base_e_eval_hom e P).natDegree ≤ (e + 1) ^ n - 1 := by
    rw [encode_as_sum]
    refine natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
    exact (natDegree_C_mul_X_pow_le _ _).trans
      (Nat.le_sub_one_of_lt (base_e_encoding_bounded (mvpoly_degree_bound hP hs)))
  omega

private lemma encode_nonzero {n e : ℕ} {P : MvPolynomial (Fin n) ℤ} (hP0 : P ≠ 0)
    (hP : P.totalDegree ≤ e) : base_e_eval_hom e P ≠ 0 := by
  obtain ⟨s, hs⟩ := MvPolynomial.ne_zero_iff.1 hP0
  intro h
  have := encode_coeff_at_exponent hP (MvPolynomial.mem_support_iff.2 hs)
  rw [h, Polynomial.coeff_zero] at this
  exact hs this.symm

theorem degree_bound_factor_local_density_root_counting_2 : degree_bound_factor_local_density_root_counting_3 := by
  intro n F A B e H hF hF0 hsize
  obtain ⟨total_coeff_degree, hcoeff⟩ := hsize
  subst hF
  have hA : A ≠ 0 := left_ne_zero_of_mul hF0
  have hB : B ≠ 0 := right_ne_zero_of_mul hF0
  have h_total_degree_mul := MvPolynomial.totalDegree_mul_of_isDomain hA hB
  have submatrix_from_rows : A.totalDegree ≤ e := by omega
  have hBe : B.totalDegree ≤ e := by omega
  refine ⟨submatrix_from_rows, fun s => ?_⟩
  by_cases hs : s ∈ A.support
  swap
  · rw [MvPolynomial.notMem_support_iff.1 hs, abs_zero]
    exact Int.natCast_nonneg _
  set f := (base_e_eval_hom e (A * B)).map (Int.castRingHom ℂ) with hf
  set g := (base_e_eval_hom e A).map (Int.castRingHom ℂ) with hg
  set h := (base_e_eval_hom e B).map (Int.castRingHom ℂ) with hh
  have h_factorization_4 : f = g * h := by rw [hf, hg, hh, map_mul, Polynomial.map_mul]
  have hinj : Function.Injective (Int.castRingHom ℂ) := fun a b hab => by
    simpa using hab
  have norm_le_one_2 : 1 ≤ h.mahlerMeasure := by
    refine one_le_mahlerMeasure_of_one_le_norm_leadingCoeff ?_
    have hlc : (base_e_eval_hom e B).leadingCoeff ≠ 0 :=
      leadingCoeff_ne_zero.2 (encode_nonzero hB hBe)
    have h1 : (1 : ℤ) ≤ |(base_e_eval_hom e B).leadingCoeff| := Int.one_le_abs hlc
    rw [hh, leadingCoeff_map_of_injective hinj, eq_intCast, Complex.norm_intCast]
    exact_mod_cast h1
  have hermitian_matrix_eq : g.coeff (base_e_encoding e s) = (A.coeff s : ℂ) := by
    rw [hg, Polynomial.coeff_map, encode_coeff_at_exponent submatrix_from_rows hs, eq_intCast]
  have h_nat_degree_le_p : g.natDegree < (e + 1) ^ n :=
    (natDegree_map_le).trans_lt (encode_natDegree_bound submatrix_from_rows)
  have h_eq_aeval : f.natDegree < (e + 1) ^ n :=
    (natDegree_map_le).trans_lt (encode_natDegree_bound total_coeff_degree)
  have h_sum_choose : ((g.natDegree.choose (base_e_encoding e s) : ℕ) : ℝ) ≤ 2 ^ ((e + 1) ^ n) := by
    have : g.natDegree.choose (base_e_encoding e s) ≤ 2 ^ ((e + 1) ^ n) :=
      (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos h_nat_degree_le_p.le)
    exact_mod_cast this
  have hM : f.mahlerMeasure ≤ (e + 1) ^ n * (H : ℝ) := by
    refine (mahlerMeasure_le_sum_norm_coeff f).trans ?_
    rw [Polynomial.sum_def]
    calc ∑ k ∈ f.support, ‖f.coeff k‖ ≤ ∑ k ∈ range ((e + 1) ^ n), ‖f.coeff k‖ :=
          sum_le_sum_of_subset_of_nonneg (supp_subset_range h_eq_aeval) fun _ _ _ => norm_nonneg _
      _ ≤ ∑ _k ∈ range ((e + 1) ^ n), (H : ℝ) := by
          refine sum_le_sum fun k _ => ?_
          have hk := encode_coeff_bounded total_coeff_degree hcoeff k
          rw [hf, Polynomial.coeff_map, eq_intCast, Complex.norm_intCast]
          exact_mod_cast hk
      _ = (e + 1) ^ n * (H : ℝ) := by simp
  have key : (|A.coeff s| : ℝ) ≤ 2 ^ ((e + 1) ^ n) * ((e + 1) ^ n * H) :=
    calc (|A.coeff s| : ℝ) = ‖g.coeff (base_e_encoding e s)‖ := by
          rw [hermitian_matrix_eq, Complex.norm_intCast]
      _ ≤ g.natDegree.choose (base_e_encoding e s) * (g * h).mahlerMeasure :=
          norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure _ _ _ norm_le_one_2
      _ ≤ 2 ^ ((e + 1) ^ n) * ((e + 1) ^ n * H) := by
          rw [← h_factorization_4]
          exact mul_le_mul h_sum_choose hM (mahlerMeasure_nonneg _) (by positivity)
  unfold tower_exponential_bound_local_density_root_counting
  exact_mod_cast key

end valuation_height_bounds_4.residue_field_derivations
