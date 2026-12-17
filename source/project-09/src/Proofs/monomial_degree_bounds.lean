import Proofs.growth_tower_bounds

noncomputable section

namespace bounded_height_framework.decomposition_data_divisor_weight_renamings

open MvPolynomial

variable {ν F : Type} [Field F]

private def all_monomials_degree_at_least (n : ℕ) (p : MvPolynomial ν F) : Prop :=
  ∀ d ∈ p.support, n ≤ Finsupp.degree d

private lemma zero_poly_all_monomials_degree_at_least (n : ℕ) : all_monomials_degree_at_least n (0 : MvPolynomial ν F) := by
  intro d hd
  simp at hd

private lemma all_monomials_degree_at_least.mono {m n : ℕ} {p : MvPolynomial ν F} (h : all_monomials_degree_at_least n p) (hmn : m ≤ n) :
    all_monomials_degree_at_least m p :=
  fun d hd => hmn.trans (h d hd)

private lemma all_monomials_degree_at_least.add [DecidableEq ν] {n : ℕ} {p q : MvPolynomial ν F} (hp : all_monomials_degree_at_least n p)
    (hq : all_monomials_degree_at_least n q) : all_monomials_degree_at_least n (p + q) := by
  intro d hd
  rcases Finset.mem_union.1 (support_add hd) with h | h
  exacts [hp d h, hq d h]

private lemma all_monomials_degree_at_least.tag_negate {n : ℕ} {p : MvPolynomial ν F} (hp : all_monomials_degree_at_least n p) :
    all_monomials_degree_at_least n (-p) := by
  intro d hd
  rw [support_neg] at hd
  exact hp d hd

private lemma all_monomials_degree_at_least.finsum_x [DecidableEq ν] {ι : Type} (s : Finset ι) (p : ι → MvPolynomial ν F) (n : ℕ)
    (h : ∀ i ∈ s, all_monomials_degree_at_least n (p i)) : all_monomials_degree_at_least n (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_poly_all_monomials_degree_at_least n
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

private lemma all_monomials_degree_at_least.mul [DecidableEq ν] {m n : ℕ} {p q : MvPolynomial ν F} (hp : all_monomials_degree_at_least m p)
    (hq : all_monomials_degree_at_least n q) : all_monomials_degree_at_least (m + n) (p * q) := by
  intro d hd
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul p q hd)
  rw [map_add]
  exact Nat.add_le_add (hp a ha) (hq b hb)

private lemma homogeneous_coeff_degree_eq_height_bound_growth_functions {n : ℕ} {p : MvPolynomial ν F} (h : p.IsHomogeneous n)
    {d : ν →₀ ℕ} (hd : p.coeff d ≠ 0) : Finsupp.degree d = n := by
  rw [Finsupp.degree_eq_weight_one]
  exact h hd

private lemma homogeneous_implies_all_monomials_degree_at_least {n : ℕ} {p : MvPolynomial ν F} (h : p.IsHomogeneous n) :
    all_monomials_degree_at_least n p :=
  fun _ hd => (homogeneous_coeff_degree_eq_height_bound_growth_functions h (mem_support_iff.1 hd)).ge

private lemma homogeneous_degree_bound_implies_zero {n : ℕ} {p : MvPolynomial ν F} (h : p.IsHomogeneous n)
    (ho : all_monomials_degree_at_least (n + 1) p) : p = 0 := by
  refine MvPolynomial.ext _ _ fun d => ?_
  by_contra hd'
  have hd : p.coeff d ≠ 0 := by simpa using hd'
  have h1 := homogeneous_coeff_degree_eq_height_bound_growth_functions h hd
  have h2 := ho d (mem_support_iff.2 hd)
  omega

private def approx_homogeneous (n : ℕ) (p p₀ : MvPolynomial ν F) : Prop :=
  p₀.IsHomogeneous n ∧ all_monomials_degree_at_least (n + 1) (p - p₀)

private lemma approx_homogeneous.approx_homogeneous_implies [DecidableEq ν] {n : ℕ} {p p₀ : MvPolynomial ν F} (h : approx_homogeneous n p p₀) :
    all_monomials_degree_at_least n p := by
  simpa using (homogeneous_implies_all_monomials_degree_at_least h.1).add (h.2.mono n.le_succ)

private lemma approx_homogeneous.mul [DecidableEq ν] {m n : ℕ} {p p₀ q q₀ : MvPolynomial ν F} (hp : approx_homogeneous m p p₀)
    (hq : approx_homogeneous n q q₀) : approx_homogeneous (m + n) (p * q) (p₀ * q₀) := by
  refine ⟨hp.1.mul hq.1, ?_⟩
  have e : p * q - p₀ * q₀ = (p - p₀) * q + p₀ * (q - q₀) := by ring
  rw [e]
  refine all_monomials_degree_at_least.add ?_ ?_
  · have h := hp.2.mul hq.approx_homogeneous_implies
    rwa [show m + 1 + n = m + n + 1 by omega] at h
  · exact (homogeneous_implies_all_monomials_degree_at_least hp.1).mul hq.2

private lemma approx_homogeneous_one [DecidableEq ν] : approx_homogeneous 0 (1 : MvPolynomial ν F) 1 :=
  ⟨isHomogeneous_one ν F, by simpa using zero_poly_all_monomials_degree_at_least 1⟩

private lemma approx_homogeneous.pow [DecidableEq ν] {n : ℕ} {p p₀ : MvPolynomial ν F} (h : approx_homogeneous n p p₀) (e : ℕ) :
    approx_homogeneous (e * n) (p ^ e) (p₀ ^ e) := by
  induction e with
  | zero => simpa using approx_homogeneous_one
  | succ e ih =>
    rw [pow_succ, pow_succ, Nat.succ_mul]
    exact ih.mul h

private lemma approx_homogeneous_finset_prod [DecidableEq ν] {ι : Type} (s : Finset ι) (p p₀ : ι → MvPolynomial ν F) (n : ι → ℕ)
    (h : ∀ i ∈ s, approx_homogeneous (n i) (p i) (p₀ i)) :
    approx_homogeneous (∑ i ∈ s, n i) (∏ i ∈ s, p i) (∏ i ∈ s, p₀ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using approx_homogeneous_one
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (by simp)).mul (ih fun i hi => h i (by simp [hi]))

private lemma eval_zero_implies_one {p : MvPolynomial ν F} (h : eval 0 p = 0) :
    all_monomials_degree_at_least 1 p := by
  intro d hd
  rw [Nat.one_le_iff_ne_zero]
  intro h0
  rw [Finsupp.degree_eq_zero_iff] at h0
  subst h0
  rw [eval_zero, constantCoeff_eq] at h
  exact mem_support_iff.1 hd h

private lemma aeval_polynomial_approx [DecidableEq ν] (g : MvPolynomial ν F) (c : Polynomial F) :
    approx_homogeneous 0 (Polynomial.aeval g c) (C (c.eval (eval 0 g))) := by
  refine ⟨isHomogeneous_C _ _, eval_zero_implies_one ?_⟩
  have e : eval 0 (Polynomial.aeval g c) = c.eval (eval 0 g) := by
    have e' : aeval (0 : ν → F) (Polynomial.aeval g c) = Polynomial.aeval (aeval (0 : ν → F) g) c :=
      (Polynomial.aeval_algHom_apply _ _ _).symm
    simpa [coe_aeval_eq_eval, Polynomial.coe_aeval_eq_eval] using e'
  rw [map_sub, eval_C, e, sub_self]

private def linear_part [Fintype ν] (p : MvPolynomial ν F) : MvPolynomial ν F :=
  ∑ j, C (p.coeff (Finsupp.single j 1)) * X j

private lemma eval_zero_approx_linear_part [Fintype ν] [DecidableEq ν] {p : MvPolynomial ν F} (h : eval 0 p = 0) :
    approx_homogeneous 1 p (linear_part p) := by
  refine ⟨IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ _, ?_⟩
  intro d hd
  by_contra hlt
  apply mem_support_iff.1 hd
  rw [coeff_sub, linear_part, coeff_sum]
  simp only [coeff_C_mul, coeff_X]
  rcases (show Finsupp.degree d = 0 ∨ Finsupp.degree d = 1 by omega) with h0 | h1
  · rw [Finsupp.degree_eq_zero_iff] at h0
    subst h0
    rw [eval_zero, constantCoeff_eq] at h
    simp [h]
  · obtain ⟨j, rfl⟩ : d ∈ Set.range fun a => Finsupp.single a 1 := by
      rw [Finsupp.range_single_one]
      exact h1
    simp [Finsupp.single_left_inj one_ne_zero]

private lemma pderiv_eval_zero_coeff [DecidableEq ν] (j : ν) (p : MvPolynomial ν F) :
    eval 0 (pderiv j p) = p.coeff (Finsupp.single j 1) := by
  induction p using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [pderiv_monomial, eval_zero, constantCoeff_monomial, coeff_monomial]
    by_cases hs : s = Finsupp.single j 1
    · subst hs
      simp
    · simp only [hs, ↓reduceIte]
      split_ifs with h0
      · have hle : s ≤ Finsupp.single j 1 := tsub_eq_zero_iff_le.1 h0
        have hsj : s j = 0 := by
          by_contra hsj
          apply hs
          ext i
          have hi := hle i
          by_cases hij : i = j
          · subst hij
            simp only [Finsupp.single_eq_same] at hi ⊢
            omega
          · simp only [Finsupp.single_eq_of_ne hij] at hi ⊢
            omega
        simp [hsj]
      · rfl
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq]
    simp

private lemma injective_aeval_linear_part [Fintype ν] [DecidableEq ν] (f : ν → MvPolynomial ν F)
    (left_kernel_of_one_minus_eps : (Matrix.of fun i j => (f i).coeff (Finsupp.single j 1)).det ≠ 0) :
    Function.Injective (aeval (R := F) fun i => linear_part (f i)) := by
  set J := Matrix.of fun i j => (f i).coeff (Finsupp.single j 1)
  have hJK : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 left_kernel_of_one_minus_eps)
  let back : MvPolynomial ν F →ₐ[F] MvPolynomial ν F := aeval (R := F) fun i => ∑ j, C (J⁻¹ i j) * X j
  have key : ∀ i, back (linear_part (f i)) = X i := by
    intro i
    simp only [back, linear_part, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq]
    simp_rw [Finset.mul_sum, ← mul_assoc, ← C_mul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ← map_sum]
    have h1 : ∀ m, ∑ j, (f i).coeff (Finsupp.single j 1) * J⁻¹ j m = (1 : Matrix ν ν F) i m := by
      intro m
      rw [← hJK, Matrix.mul_apply]
      rfl
    simp_rw [h1, Matrix.one_apply]
    simp
  have hcomp : back.comp (aeval (R := F) fun i => linear_part (f i)) = AlgHom.id F _ := by
    apply algHom_ext
    intro i
    simp [key]
  exact Function.LeftInverse.injective (g := back) fun p => by
    simpa using DFunLike.congr_fun hcomp p

private lemma nonvanishing_coefficient_under_jacobian [Fintype ν] [DecidableEq ν] (f : ν → MvPolynomial ν F)
    (g : MvPolynomial ν F) (P : MvPolynomial ν (Polynomial F)) (hP : P ≠ 0) (hf : ∀ i, eval 0 (f i) = 0)
    (left_kernel_of_one_minus_eps : (Matrix.of fun i j => (f i).coeff (Finsupp.single j 1)).det ≠ 0)
    (hR : eval₂ (Polynomial.aeval g).toRingHom f P = 0) :
    ∃ α, P.coeff α ≠ 0 ∧ (P.coeff α).eval (eval 0 g) = 0 := by
  obtain ⟨α₀, hα₀, exists_orthogonal_nilpotent_element⟩ := P.support.exists_min_image (fun α => Finsupp.degree α) (support_nonempty.2 hP)
  by_contra kernel_nonzero
  push Not at kernel_nonzero
  set k := Finsupp.degree α₀ with hk
  have log_height_bound : ∀ α ∈ P.support, approx_homogeneous (Finsupp.degree α)
      (Polynomial.aeval g (P.coeff α) * ∏ i ∈ α.support, f i ^ α i)
      (C ((P.coeff α).eval (eval 0 g)) * ∏ i ∈ α.support, linear_part (f i) ^ α i) := by
    intro α _
    have h := (aeval_polynomial_approx g (P.coeff α)).mul (approx_homogeneous_finset_prod α.support (fun i => f i ^ α i)
      (fun i => linear_part (f i) ^ α i) (fun i => α i * 1) fun i _ => (eval_zero_approx_linear_part (hf i)).pow (α i))
    have total_coeff_degree : Finsupp.degree α = ∑ i ∈ α.support, α i := rfl
    simp only [mul_one, zero_add] at h
    rw [total_coeff_degree]
    exact h
  set S := ∑ α ∈ P.support, if Finsupp.degree α = k then
    C ((P.coeff α).eval (eval 0 g)) * ∏ i ∈ α.support, linear_part (f i) ^ α i else 0 with h_s_def_3
  have is_homogeneous_sum : S.IsHomogeneous k := IsHomogeneous.sum _ _ _ fun α hα => by
    split_ifs with h
    · exact h ▸ (log_height_bound α hα).1
    · exact isHomogeneous_zero _ _ _
  have h_monomial_degree : all_monomials_degree_at_least (k + 1) (0 - S) := by
    rw [← hR, eval₂_eq, ← Finset.sum_sub_distrib]
    refine all_monomials_degree_at_least.finsum_x _ _ _ fun α hα => ?_
    split_ifs with h
    · have h2 := (log_height_bound α hα).2
      rw [h] at h2
      simpa using h2
    · rw [sub_zero]
      exact (log_height_bound α hα).approx_homogeneous_implies.mono (by have := exists_orthogonal_nilpotent_element α hα; omega)
  have hS : S = 0 := homogeneous_degree_bound_implies_zero is_homogeneous_sum (by simpa using h_monomial_degree.tag_negate)
  set Q : MvPolynomial ν F := ∑ α ∈ P.support, if Finsupp.degree α = k then
    monomial α ((P.coeff α).eval (eval 0 g)) else 0 with q_zero_eq
  have hQ : aeval (fun i => linear_part (f i)) Q = S := by
    rw [q_zero_eq, h_s_def_3, map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    split_ifs
    · rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
    · simp
  have h_log_height_nonneg : Q = 0 := injective_aeval_linear_part f left_kernel_of_one_minus_eps (by rw [hQ, hS, map_zero])
  have hcoeff : Q.coeff α₀ = (P.coeff α₀).eval (eval 0 g) := by
    rw [q_zero_eq, coeff_sum, Finset.sum_eq_single α₀]
    · simp [hk]
    · intro β _ hβ
      split_ifs <;> simp [coeff_monomial, hβ]
    · intro h
      exact absurd hα₀ h
  exact kernel_nonzero α₀ (mem_support_iff.1 hα₀) (by rw [← hcoeff, h_log_height_nonneg]; simp)

private def shift (x : ν → F) : MvPolynomial ν F →ₐ[F] MvPolynomial ν F :=
  aeval fun i => X i + C (x i)

private lemma shift_X_coeff_decomposition (x : ν → F) (i : ν) : shift x (X i) = X i + C (x i) :=
  aeval_X _ _

private lemma eval_zero_shift_eq_eval (x : ν → F) (p : MvPolynomial ν F) : eval 0 (shift x p) = eval x p := by
  have h : (eval 0).comp (shift x).toRingHom = eval x := by
    apply ringHom_ext
    · intro r
      simp [shift]
    · intro i
      simp [shift_X_coeff_decomposition]
  exact DFunLike.congr_fun h p

private lemma pderiv_shift_eq_shift_pderiv [DecidableEq ν] (x : ν → F) (j : ν) (p : MvPolynomial ν F) :
    pderiv j (shift x p) = shift x (pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [shift]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, pderiv_mul, pderiv_mul, hp, shift_X_coeff_decomposition]
    simp only [map_add, map_mul, shift_X_coeff_decomposition, pderiv_C, add_zero, pderiv_X]
    by_cases hij : j = i
    · subst hij
      simp
    · simp [Ne.symm hij]

private lemma shift_commutes_eval2 (x : ν → F) (f : ν → MvPolynomial ν F) (g : MvPolynomial ν F)
    (P : MvPolynomial ν (Polynomial F)) :
    shift x (eval₂ (Polynomial.aeval g).toRingHom f P) =
      eval₂ (Polynomial.aeval (shift x g)).toRingHom (fun i => shift x (f i)) P := by
  have h : (shift x : MvPolynomial ν F →+* MvPolynomial ν F).comp (Polynomial.aeval g).toRingHom =
      (Polynomial.aeval (shift x g)).toRingHom :=
    RingHom.ext fun c => (Polynomial.aeval_algHom_apply (shift x) g c).symm
  rw [← AlgHom.coe_toRingHom (shift x), hom_eval₂, h]
  rfl

theorem multivariate_polynomial_jacobian_nonvanishing_result : option_poly_coefficient_lemmas := by
  intro ν F _ _ _ f g x P hP hf left_kernel_of_one_minus_eps hR
  have hJ' : (Matrix.of fun i j => (shift x (f i)).coeff (Finsupp.single j 1)).det ≠ 0 := by
    simp_rw [← pderiv_eval_zero_coeff, pderiv_shift_eq_shift_pderiv, eval_zero_shift_eq_eval]
    exact left_kernel_of_one_minus_eps
  obtain ⟨α, hα, h⟩ := nonvanishing_coefficient_under_jacobian (fun i => shift x (f i)) (shift x g) P hP
    (fun i => by rw [eval_zero_shift_eq_eval, hf]) hJ' (by rw [← shift_commutes_eval2, hR, map_zero])
  exact ⟨α, hα, by rwa [eval_zero_shift_eq_eval] at h⟩

end bounded_height_framework.decomposition_data_divisor_weight_renamings
