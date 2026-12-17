import Proofs.normalized_height_bound

noncomputable section

namespace bounded_height_framework.valuation_dichotomy_main.Field

open Classical MvPolynomial bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework bounded_height_framework.valuation_dichotomy_main.equal_sums_powers_main IntermediateField NumberField Height Module
open IsDedekindDomain valuation_derivation_core

namespace resultant_height_bounds_2

def eval_mv_to_poly (Ψ : MvPolynomial (Fin 2) ℤ) : Polynomial (Polynomial ℤ) :=
  MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X] Ψ

def resultant_of_eval (Ψ : MvPolynomial (Fin 2) ℤ) : Polynomial ℤ :=
  (eval_mv_to_poly Ψ).resultant (Polynomial.derivative (eval_mv_to_poly Ψ))

def substitution_factor (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) (i : Fin 4) : Polynomial ℤ :=
  if c i 2 = 0 then Polynomial.C (c i 0) + Polynomial.C (c i 1) * Polynomial.X
  else ∑ m ∈ Ψ.support, Polynomial.C (Ψ.coeff m) * Polynomial.X ^ (m 0) *
    (-(Polynomial.C (c i 0) + Polynomial.C (c i 1) * Polynomial.X)) ^ (m 1) *
    Polynomial.C (c i 2) ^ (Ψ.totalDegree - m 1)

def wronskian_product_ratio (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) : Polynomial ℤ :=
  resultant_of_eval Ψ * ∏ i, substitution_factor Ψ c i

def parameter_q_positive (p : Polynomial ℤ) : ℤ := ∑ i ∈ p.support, |p.coeff i|

theorem sum_abs_coeffs_nonneg (p : Polynomial ℤ) : 0 ≤ parameter_q_positive p :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem sum_abs_coeffs_extend_support (p : Polynomial ℤ) (s : Finset ℕ) (h : p.support ⊆ s) :
    parameter_q_positive p = ∑ i ∈ s, |p.coeff i| :=
  Finset.sum_subset h fun i _ hi => by rw [Polynomial.notMem_support_iff.mp hi, abs_zero]

theorem sum_abs_coeffs_triangle_ineq (p q : Polynomial ℤ) : parameter_q_positive (p + q) ≤ parameter_q_positive p + parameter_q_positive q := by
  rw [sum_abs_coeffs_extend_support (p + q) _ Polynomial.support_add,
    sum_abs_coeffs_extend_support p (p.support ∪ q.support) Finset.subset_union_left,
    sum_abs_coeffs_extend_support q (p.support ∪ q.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [Polynomial.coeff_add]; exact abs_add_le _ _

theorem height_monomial_resultant_height_bounds_4 (n : ℕ) (a : ℤ) : parameter_q_positive (Polynomial.monomial n a) = |a| := by
  by_cases ha : a = 0
  · subst ha; simp [parameter_q_positive]
  · simp [parameter_q_positive, Polynomial.support_monomial n ha]

theorem height_sum_le_sum_height_resultant_height_bounds_4 {ι : Type*} (s : Finset ι) (g : ι → Polynomial ℤ) :
    parameter_q_positive (∑ i ∈ s, g i) ≤ ∑ i ∈ s, parameter_q_positive (g i) :=
  Finset.le_sum_of_subadditive parameter_q_positive (by simp [parameter_q_positive]) sum_abs_coeffs_triangle_ineq s g

theorem height_triangle_and_product (p q : Polynomial ℤ) :
    parameter_q_positive (p + q) ≤ parameter_q_positive p + parameter_q_positive q ∧ parameter_q_positive (p * q) ≤ parameter_q_positive p * parameter_q_positive q ∧ parameter_q_positive (-p) = parameter_q_positive p := by
  refine ⟨sum_abs_coeffs_triangle_ineq p q, ?_, ?_⟩
  · rw [Polynomial.mul_eq_sum_sum]
    refine (height_sum_le_sum_height_resultant_height_bounds_4 _ _).trans ?_
    simp_rw [Polynomial.sum_def]
    refine (Finset.sum_le_sum fun i _ => height_sum_le_sum_height_resultant_height_bounds_4 _ _).trans ?_
    simp_rw [height_monomial_resultant_height_bounds_4, abs_mul]
    rw [parameter_q_positive, parameter_q_positive, Finset.sum_mul_sum]
  · simp [parameter_q_positive, Polynomial.support_neg, Polynomial.coeff_neg, abs_neg]

theorem height_finset_sum_le_resultant_height_bounds_4 {ι : Type} (s : Finset ι) (f : ι → Polynomial ℤ) :
    parameter_q_positive (∑ i ∈ s, f i) ≤ ∑ i ∈ s, parameter_q_positive (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [parameter_q_positive]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have := (height_triangle_and_product (f a) (∑ i ∈ s, f i)).1
    linarith

theorem height_product_bound_resultant_height_bounds_4 {ι : Type} (s : Finset ι) (f : ι → Polynomial ℤ) (B : ℤ)
    (h : ∀ i ∈ s, parameter_q_positive (f i) ≤ B) : parameter_q_positive (∏ i ∈ s, f i) ≤ B ^ s.card := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero]
    rw [parameter_q_positive, ← Polynomial.C_1, Polynomial.support_C one_ne_zero]
    simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
    have h1 := (height_triangle_and_product (f a) (∏ i ∈ s, f i)).2.1
    have ha' := h a (Finset.mem_insert_self a s)
    have ih' := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h0 := sum_abs_coeffs_nonneg (f a)
    have h2 := sum_abs_coeffs_nonneg (∏ i ∈ s, f i)
    have hB : 0 ≤ B := h0.trans ha'
    calc parameter_q_positive (f a * ∏ i ∈ s, f i) ≤ parameter_q_positive (f a) * parameter_q_positive (∏ i ∈ s, f i) := h1
      _ ≤ B * B ^ s.card := mul_le_mul ha' ih' h2 hB
      _ = B ^ s.card * B := mul_comm _ _

theorem height_unit_smul (u : ℤˣ) (p : Polynomial ℤ) : parameter_q_positive (u • p) = parameter_q_positive p := by
  rcases Int.units_eq_one_or u with hu | hu <;> subst hu
  · simp
  · rw [Units.neg_smul, one_smul]
    exact (height_triangle_and_product p p).2.2

theorem matrix_det_height_degree_bound (k B e : ℕ) (M : Matrix (Fin k) (Fin k) (Polynomial ℤ))
    (h : ∀ i j, parameter_q_positive (M i j) ≤ B ∧ (M i j).natDegree ≤ e) :
    parameter_q_positive M.det ≤ ((k.factorial * B ^ k : ℕ) : ℤ) ∧ M.det.natDegree ≤ k * e := by
  constructor
  · rw [Matrix.det_apply]
    refine (height_finset_sum_le_resultant_height_bounds_4 _ _).trans ?_
    have log_height_bound : ∀ σ : Equiv.Perm (Fin k),
        parameter_q_positive (Equiv.Perm.sign σ • ∏ i, M (σ i) i) ≤ (B : ℤ) ^ k := by
      intro σ
      rw [height_unit_smul]
      have := height_product_bound_resultant_height_bounds_4 Finset.univ (fun i => M (σ i) i) (B : ℤ)
        (fun i _ => (h (σ i) i).1)
      simpa using this
    refine (Finset.sum_le_sum fun σ _ => log_height_bound σ).trans ?_
    simp [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  · rw [Matrix.det_apply]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
    refine (Polynomial.natDegree_smul_le _ _).trans ?_
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => (h (σ i) i).2).trans ?_
    simp

theorem divisor_coeff_bound (f H : Polynomial ℤ) (hd : f ∣ H) (hH : H ≠ 0) (i : ℕ) :
    |f.coeff i| ≤ 2 ^ f.natDegree * parameter_q_positive H := by
  obtain ⟨q, rfl⟩ := hd
  have hq : q ≠ 0 := right_ne_zero_of_mul hH
  have hinj : Function.Injective (Int.castRingHom ℂ) := RingHom.injective_int _
  have h1 := Polynomial.norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure i
    (f.map (Int.castRingHom ℂ)) (q.map (Int.castRingHom ℂ))
    (Polynomial.one_le_mahlerMeasure_of_ne_zero hq)
  rw [← Polynomial.map_mul, Polynomial.natDegree_map_eq_of_injective hinj,
    Polynomial.coeff_map] at h1
  have h2 := Polynomial.mahlerMeasure_le_sum_norm_coeff ((f * q).map (Int.castRingHom ℂ))
  have h3 : ((f * q).map (Int.castRingHom ℂ)).sum (fun _ a => ‖a‖) =
      ((parameter_q_positive (f * q) : ℤ) : ℝ) := by
    rw [Polynomial.sum_def, Polynomial.support_map_of_injective _ hinj, parameter_q_positive]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.coeff_map, eq_intCast, Complex.norm_intCast]
  have hch : ((f.natDegree.choose i : ℕ) : ℝ) ≤ 2 ^ f.natDegree := by
    exact_mod_cast Nat.choose_le_two_pow _ _
  have omega1_relation := Polynomial.mahlerMeasure_nonneg ((f * q).map (Int.castRingHom ℂ))
  have hc : ‖(Int.castRingHom ℂ) (f.coeff i)‖ = ((|f.coeff i| : ℤ) : ℝ) := by
    rw [eq_intCast, Complex.norm_intCast, Int.cast_abs]
  have key : ((|f.coeff i| : ℤ) : ℝ) ≤ ((2 ^ f.natDegree * parameter_q_positive (f * q) : ℤ) : ℝ) := by
    calc ((|f.coeff i| : ℤ) : ℝ) = ‖(Int.castRingHom ℂ) (f.coeff i)‖ := hc.symm
      _ ≤ _ := h1
      _ ≤ 2 ^ f.natDegree * ((f * q).map (Int.castRingHom ℂ)).mahlerMeasure :=
        mul_le_mul_of_nonneg_right hch omega1_relation
      _ ≤ 2 ^ f.natDegree * ((parameter_q_positive (f * q) : ℤ) : ℝ) :=
        mul_le_mul_of_nonneg_left (h2.trans h3.le) (by positivity)
      _ = ((2 ^ f.natDegree * parameter_q_positive (f * q) : ℤ) : ℝ) := by push_cast; ring
  exact_mod_cast key

theorem exists_separable_factor (H : Polynomial ℤ) (hH : H ≠ 0) : ∃ f : Polynomial ℤ,
    (f.map (Int.castRingHom ℚ)).Separable ∧ f ∣ H ∧
      ∀ x : ℂ, Polynomial.aeval x H = 0 → Polynomial.aeval x f = 0 := by
  have e : algebraMap ℤ ℚ = Int.castRingHom ℚ := RingHom.ext_int _ _
  have h_bounded_scaling_eq : H.map (Int.castRingHom ℚ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (RingHom.injective_int (Int.castRingHom ℚ))).mpr hH
  have hrs : (UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ))).Separable :=
    PerfectField.separable_iff_squarefree.mpr UniqueFactorizationMonoid.squarefree_radical
  have h_analytic_ball : UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ)) ∣
      H.map (Int.castRingHom ℚ) := UniqueFactorizationMonoid.radical_dvd_self
  obtain ⟨b, hb, hg⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ)
    (UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ)))
  have corollary_Q : (b : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero hb
  have g_plus_two_le_error : (IsLocalization.integerNormalization (nonZeroDivisors ℤ)
      (UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ)))).map (Int.castRingHom ℚ) =
      Polynomial.C (b : ℚ) * UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ)) := by
    rw [e] at hg
    rw [hg, Algebra.smul_def, Polynomial.algebraMap_apply, e]
    rfl
  have hr0 : UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ)) ≠ 0 := by
    intro h0
    rw [h0, zero_dvd_iff] at h_analytic_ball
    exact h_bounded_scaling_eq h_analytic_ball
  have hg0 : IsLocalization.integerNormalization (nonZeroDivisors ℤ)
      (UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ))) ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at g_plus_two_le_error
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr corollary_Q) hr0 g_plus_two_le_error.symm
  refine ⟨(IsLocalization.integerNormalization (nonZeroDivisors ℤ)
    (UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ)))).primPart, ?_, ?_, ?_⟩
  · refine Polynomial.Separable.of_dvd ?_ (Polynomial.map_dvd _ (Polynomial.primPart_dvd _))
    rw [g_plus_two_le_error]
    exact Polynomial.Separable.unit_mul (Polynomial.isUnit_C.mpr (IsUnit.mk0 _ corollary_Q)) hrs
  · refine (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _
      (Polynomial.isPrimitive_primPart _)).mpr ?_
    have hu : Polynomial.C (b : ℚ) * H.map (Int.castRingHom ℚ) ∣ H.map (Int.castRingHom ℚ) :=
      ⟨Polynomial.C (b : ℚ)⁻¹, by
        rw [mul_right_comm, ← Polynomial.C_mul, mul_inv_cancel₀ corollary_Q, Polynomial.C_1, one_mul]⟩
    refine ((Polynomial.map_dvd _ (Polynomial.primPart_dvd _)).trans ?_).trans hu
    rw [g_plus_two_le_error]
    exact mul_dvd_mul_left _ h_analytic_ball
  · intro x hx
    have hxq : Polynomial.aeval x (H.map (Int.castRingHom ℚ)) = 0 := by
      rw [← e, Polynomial.aeval_map_algebraMap]
      exact hx
    have hint : IsIntegral ℚ x := (show IsAlgebraic ℚ x from ⟨_, h_bounded_scaling_eq, hxq⟩).isIntegral
    have hm : minpoly ℚ x ∣ UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ)) :=
      (UniqueFactorizationMonoid.dvd_radical_iff_of_irreducible (minpoly.irreducible hint)
        h_bounded_scaling_eq).mpr (minpoly.dvd ℚ x hxq)
    have hrx : Polynomial.aeval x
        (UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ))) = 0 := by
      obtain ⟨q, hq⟩ := hm
      rw [hq, map_mul, minpoly.aeval, zero_mul]
    have hgx := IsLocalization.integerNormalization_aeval_eq_zero (nonZeroDivisors ℤ) _ hrx
    rw [Polynomial.eq_C_content_mul_primPart (IsLocalization.integerNormalization
      (nonZeroDivisors ℤ) (UniqueFactorizationMonoid.radical (H.map (Int.castRingHom ℚ)))),
      map_mul, Polynomial.aeval_C] at hgx
    have hc0 := (Polynomial.content_eq_zero_iff).not.mpr hg0
    rcases mul_eq_zero.mp hgx with h | h
    · exact absurd (by simpa using h) hc0
    · exact h

theorem bivariate_eval_and_derivative (K : Type) [CommRing K] (Φ : MvPolynomial (Fin 2) ℤ) (x y : K) :
    MvPolynomial.aeval ![x, y] Φ =
        (eval_mv_to_poly Φ).eval₂ (Polynomial.eval₂RingHom (Int.castRingHom K) x) y ∧
      eval_mv_to_poly (pderiv 1 Φ) = Polynomial.derivative (eval_mv_to_poly Φ) := by
  refine ⟨?_, ?_⟩
  · induction Φ using MvPolynomial.induction_on with
    | C a =>
      simp only [eval_mv_to_poly, eq_intCast]
      rw [map_intCast, map_intCast]
      exact (map_intCast
        (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (Int.castRingHom K) x) y) a).symm
    | add p q hp hq => simp only [map_add, eval_mv_to_poly, Polynomial.eval₂_add] at *; rw [hp, hq]
    | mul_X p i hp =>
      simp only [map_mul, eval_mv_to_poly, Polynomial.eval₂_mul] at *
      rw [hp]
      fin_cases i <;> simp
  · induction Φ using MvPolynomial.induction_on with
    | C a => simp [eval_mv_to_poly]
    | add p q hp hq => simp only [map_add, eval_mv_to_poly] at *; rw [hp, hq]
    | mul_X p i hp =>
      rw [Derivation.leibniz]
      simp only [map_add, map_mul, smul_eq_mul, eval_mv_to_poly, Polynomial.derivative_mul] at *
      rw [hp]
      fin_cases i <;> simp [pderiv_X] <;> ring

theorem bivariate_to_univariate_coeff (P : MvPolynomial (Fin 2) ℤ) (k : ℕ) :
    (eval_mv_to_poly P).coeff k = ∑ m ∈ P.support,
      if m 1 = k then Polynomial.monomial (m 0) (P.coeff m) else 0 := by
  conv_lhs => rw [eval_mv_to_poly, P.as_sum, map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, eq_intCast]
  rw [← Polynomial.C_eq_intCast, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
    Polynomial.coeff_C_mul_X_pow, ← Polynomial.C_eq_intCast, Int.cast_id,
    Polynomial.C_mul_X_pow_eq_monomial]
  simp only [eq_comm]

theorem bivariate_aeval_coeff (P : MvPolynomial (Fin 2) ℤ) (k : ℕ) :
    (MvPolynomial.aeval ![(1 : Polynomial ℚ), Polynomial.X] P).coeff k =
      ∑ m ∈ P.support, if m 1 = k then (P.coeff m : ℚ) else 0 := by
  conv_lhs => rw [P.as_sum, map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul, eq_intCast]
  rw [← Polynomial.C_eq_intCast, Polynomial.coeff_C_mul_X_pow]
  simp only [eq_comm]

theorem support_degree_bound_resultant_height_bounds_4_2 (P : MvPolynomial (Fin 2) ℤ) (m : Fin 2 →₀ ℕ) (hm : m ∈ P.support) :
    m 0 + m 1 ≤ P.totalDegree := by
  have := MvPolynomial.le_totalDegree hm
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this

theorem finsupp_single_identification (m : Fin 2 →₀ ℕ) (D : ℕ) (h1 : m 1 = D) (h : m 0 + m 1 ≤ D) :
    m = Finsupp.single 1 D := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Finsupp.single_apply, Fin.one_eq_zero_iff]
    simp
    omega
  · simp [h1]

theorem frame_degree_properties (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) {κ : Type} [Field κ]
    (s : Fin 4 → κ) (b x₀ y₀ : κ) (h : bounded_height_framework.valuation_dichotomy_main.Field.Frame n Ψ c s b x₀ y₀) :
    1 ≤ Ψ.totalDegree ∧ Ψ.totalDegree ≤ n ∧ (eval_mv_to_poly Ψ).natDegree = Ψ.totalDegree ∧
      Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) ≠ 0 ∧
      (eval_mv_to_poly Ψ).leadingCoeff = Polynomial.C (Ψ.coeff (Finsupp.single 1 Ψ.totalDegree)) := by
  have hirr := h.irreducible_of_monic_mod_maximal
  have hinf := h.inf.1
  have hD1 : 1 ≤ Ψ.totalDegree := by
    rcases Nat.eq_zero_or_pos Ψ.totalDegree with h0 | h0
    · exfalso
      have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
      rw [hC, MvPolynomial.map_C] at hirr
      by_cases hq : (Int.castRingHom ℚ) (Ψ.coeff 0) = 0
      · rw [hq, map_zero] at hirr
        exact hirr.ne_zero rfl
      · exact hirr.not_isUnit ((Ne.isUnit hq).map MvPolynomial.C)
    · exact h0
  have htop : (top Ψ).coeff Ψ.totalDegree = (Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) : ℚ) := by
    unfold top
    rw [bivariate_aeval_coeff, Finset.sum_eq_single (Finsupp.single 1 Ψ.totalDegree)]
    · rw [if_pos (by simp), MvPolynomial.coeff_homogeneousComponent, if_pos (by simp)]
    · intro m hm kernel_nonzero_3
      rw [if_neg]
      intro h1
      apply kernel_nonzero_3
      apply finsupp_single_identification m _ h1
      apply support_degree_bound_resultant_height_bounds_4_2
      rw [MvPolynomial.mem_support_iff] at hm ⊢
      rw [MvPolynomial.coeff_homogeneousComponent] at hm
      intro h0
      apply hm
      simp [h0]
    · intro hnot
      rw [MvPolynomial.notMem_support_iff.mp hnot]
      simp
  have cq_ne_zero : (Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) : ℚ) ≠ 0 := by
    rw [← htop]
    have kernel_nonzero_3 : top Ψ ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hinf
      omega
    have := Polynomial.leadingCoeff_ne_zero.mpr kernel_nonzero_3
    rwa [Polynomial.leadingCoeff, hinf] at this
  have hc : Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) ≠ 0 := by exact_mod_cast cq_ne_zero
  have h_approx_growth : (eval_mv_to_poly Ψ).coeff Ψ.totalDegree =
      Polynomial.C (Ψ.coeff (Finsupp.single 1 Ψ.totalDegree)) := by
    rw [bivariate_to_univariate_coeff, Finset.sum_eq_single (Finsupp.single 1 Ψ.totalDegree)]
    · rw [if_pos (by simp)]
      simp
    · intro m hm kernel_nonzero_3
      rw [if_neg]
      intro h1
      exact kernel_nonzero_3 (finsupp_single_identification m _ h1 (support_degree_bound_resultant_height_bounds_4_2 Ψ m hm))
    · intro hnot
      rw [MvPolynomial.notMem_support_iff.mp hnot]
      simp
  have hyk : ∀ k, Ψ.totalDegree < k → (eval_mv_to_poly Ψ).coeff k = 0 := by
    intro k hk
    rw [bivariate_to_univariate_coeff]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [if_neg]
    have := support_degree_bound_resultant_height_bounds_4_2 Ψ m hm
    omega
  have logHeight_nat_bound : (eval_mv_to_poly Ψ).natDegree = Ψ.totalDegree := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hyk
    · rw [h_approx_growth]
      exact Polynomial.C_ne_zero.mpr hc
  refine ⟨hD1, h.size.1.1, logHeight_nat_bound, hc, ?_⟩
  rw [Polynomial.leadingCoeff, logHeight_nat_bound, h_approx_growth]

theorem frame_univariate_root (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) (i : Fin 4)
    (x y : ℂ) (hΨ : MvPolynomial.aeval ![x, y] Ψ = 0) (hl : linear_2 c 1 x y i = 0) :
    Polynomial.aeval x (substitution_factor Ψ c i) = 0 := by
  have hl' : ((c i 0 : ℤ) : ℂ) + (c i 1 : ℂ) * x +
      (c i 2 : ℂ) * y = 0 := by
    simpa [linear_2] using hl
  unfold substitution_factor
  split_ifs with h2
  · simp only [map_add, map_mul, Polynomial.aeval_X, eq_intCast, map_intCast]
    simpa [h2] using hl'
  · have hy : -((c i 0 : ℂ) + (c i 1 : ℂ) * x) =
        (c i 2 : ℂ) * y := by linear_combination -hl'
    rw [map_sum]
    have key : ∀ m ∈ Ψ.support, Polynomial.aeval x (Polynomial.C (Ψ.coeff m) *
        Polynomial.X ^ (m 0) * (-(Polynomial.C (c i 0) + Polynomial.C (c i 1) * Polynomial.X)) ^
          (m 1) * Polynomial.C (c i 2) ^ (Ψ.totalDegree - m 1)) =
        (c i 2 : ℂ) ^ Ψ.totalDegree *
          ((Ψ.coeff m : ℂ) * (x ^ (m 0) * y ^ (m 1))) := by
      intro m hm
      have hle : m 1 ≤ Ψ.totalDegree := by
        have := MvPolynomial.le_totalDegree hm
        rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at this
        omega
      simp only [map_mul, map_pow, map_neg, map_add, Polynomial.aeval_X, eq_intCast,
        map_intCast]
      rw [hy, mul_pow]
      conv_rhs => rw [← Nat.sub_add_cancel hle, pow_add]
      ring
    rw [Finset.sum_congr rfl key, ← Finset.mul_sum]
    have he : MvPolynomial.aeval ![x, y] Ψ = ∑ m ∈ Ψ.support,
        (Ψ.coeff m : ℂ) * (x ^ (m 0) * y ^ (m 1)) := by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
      simp [Fin.prod_univ_two]
    rw [← he, hΨ, mul_zero]

theorem mv_polynomial_fin2_iso_polynomial_polynomial : ∃ e : MvPolynomial (Fin 2) ℚ ≃+* Polynomial (Polynomial ℚ),
    ∀ p, e p = (MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X] :
      MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Polynomial (Polynomial ℚ)) p := by
  let f : MvPolynomial (Fin 2) ℚ →+* Polynomial (Polynomial ℚ) :=
    (MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X] :
      MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Polynomial (Polynomial ℚ)).toRingHom
  let g : Polynomial (Polynomial ℚ) →+* MvPolynomial (Fin 2) ℚ :=
    Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (X 0)) (X 1)
  have hgf : g.comp f = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [f, g, Polynomial.eval₂_C]
    · intro i; fin_cases i <;> simp [f, g]
  have hfg : f.comp g = RingHom.id _ := by
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · exact RingHom.ext_rat _ _
      · simp [f, g]
    · simp [f, g]
  exact ⟨RingEquiv.ofRingHom f g hfg hgf, fun p => rfl⟩

theorem resultant_nonzero_under_frame (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) {κ : Type} [Field κ]
    (s : Fin 4 → κ) (b x₀ y₀ : κ) (h : bounded_height_framework.valuation_dichotomy_main.Field.Frame n Ψ c s b x₀ y₀) : resultant_of_eval Ψ ≠ 0 := by
  obtain ⟨-, -, -, hc0, hlc⟩ := frame_degree_properties n Ψ c s b x₀ y₀ h
  obtain ⟨e, he⟩ := mv_polynomial_fin2_iso_polynomial_polynomial
  let φ : Polynomial ℤ →+* Polynomial ℚ := Polynomial.mapRingHom (Int.castRingHom ℚ)
  have hφ : Function.Injective φ := Polynomial.map_injective _ Int.cast_injective
  have hPQ : (eval_mv_to_poly Ψ).map φ = e (MvPolynomial.map (Int.castRingHom ℚ) Ψ) := by
    rw [he]
    have key : (Polynomial.mapRingHom φ).comp
        (MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X] :
          MvPolynomial (Fin 2) ℤ →ₐ[ℤ] Polynomial (Polynomial ℤ)).toRingHom =
        (MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X] :
          MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Polynomial (Polynomial ℚ)).toRingHom.comp
          (MvPolynomial.map (Int.castRingHom ℚ)) := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [φ]
      · intro i; fin_cases i <;> simp [φ]
    exact congrArg (fun F => F Ψ) key
  have hirr : Irreducible ((eval_mv_to_poly Ψ).map φ) := by
    rw [hPQ]; exact (MulEquiv.irreducible_iff e).2 h.irreducible_of_monic_mod_maximal
  have hprim : ((eval_mv_to_poly Ψ).map φ).IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    have h1 := (Polynomial.C_dvd_iff_dvd_coeff r _).1 hr ((eval_mv_to_poly Ψ).map φ).natDegree
    rw [Polynomial.coeff_natDegree, Polynomial.leadingCoeff_map_of_injective hφ, hlc] at h1
    refine isUnit_of_dvd_unit h1 ?_
    simp only [φ, Polynomial.coe_mapRingHom, Polynomial.map_C]
    have hq : ((Ψ.coeff (Finsupp.single 1 Ψ.totalDegree) : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 hc0
    exact Polynomial.isUnit_C.2 hq.isUnit
  have h_irreducible_2 := (hprim.irreducible_iff_irreducible_map_fraction_map (K := RatFunc ℚ)).1 hirr
  let ι : Polynomial ℤ →+* RatFunc ℚ := (algebraMap (Polynomial ℚ) (RatFunc ℚ)).comp φ
  have hι : Function.Injective ι :=
    (IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ)).comp hφ
  rw [Polynomial.map_map] at h_irreducible_2
  have hsep : ((eval_mv_to_poly Ψ).map ι).Separable := h_irreducible_2.separable
  have kernel_nonzero_3 := Polynomial.resultant_ne_zero _ _ hsep
  rw [Polynomial.derivative_map, Polynomial.natDegree_map_eq_of_injective hι,
    Polynomial.natDegree_map_eq_of_injective hι, Polynomial.resultant_map_map] at kernel_nonzero_3
  intro h0
  apply kernel_nonzero_3
  unfold resultant_of_eval at h0
  rw [h0, map_zero]

theorem coeff_x_pow_times_linear_pow (u v : ℤ) (a b k : ℕ) (hk : a + b ≤ k) :
    (Polynomial.X ^ a * (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ b).coeff k =
      if a + b = k then u ^ b else 0 := by
  rw [Polynomial.coeff_X_pow_mul', if_pos (by omega)]
  have hd : (Polynomial.C u * Polynomial.X + Polynomial.C v).natDegree ≤ 1 :=
    Polynomial.natDegree_linear_le
  split_ifs with h
  · have e : k - a = b * 1 := by omega
    rw [e, Polynomial.coeff_pow_of_natDegree_le hd, Polynomial.coeff_add,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    simp
  · apply Polynomial.coeff_eq_zero_of_natDegree_lt
    calc _ ≤ b * 1 := Polynomial.natDegree_pow_le_of_le b hd
      _ < k - a := by omega

theorem support_degree_bound_resultant_height_bounds_4_3 (Ψ : MvPolynomial (Fin 2) ℤ) (m : Fin 2 →₀ ℕ) (hm : m ∈ Ψ.support) :
    m 0 + m 1 ≤ Ψ.totalDegree := by
  have := MvPolynomial.le_totalDegree hm
  simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using this

theorem resultant_top_coeff_expansion (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) (i : Fin 4)
    (norm_inv_two_complex_le_one : c i 2 ≠ 0) :
    (substitution_factor Ψ c i).coeff Ψ.totalDegree = ∑ m ∈ Ψ.support,
      Ψ.coeff m * c i 2 ^ (Ψ.totalDegree - m 1) *
        (if m 0 + m 1 = Ψ.totalDegree then (-c i 1) ^ m 1 else 0) := by
  unfold substitution_factor
  rw [if_neg norm_inv_two_complex_le_one, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m hm => ?_
  have e : Polynomial.C (Ψ.coeff m) * Polynomial.X ^ (m 0) *
      (-(Polynomial.C (c i 0) + Polynomial.C (c i 1) * Polynomial.X)) ^ (m 1) *
      Polynomial.C (c i 2) ^ (Ψ.totalDegree - m 1) =
      Polynomial.C (Ψ.coeff m * c i 2 ^ (Ψ.totalDegree - m 1)) *
        (Polynomial.X ^ (m 0) *
          (Polynomial.C (-c i 1) * Polynomial.X + Polynomial.C (-c i 0)) ^ (m 1)) := by
    simp only [map_mul, map_pow, map_neg]; ring
  rw [e, Polynomial.coeff_C_mul, coeff_x_pow_times_linear_pow _ _ _ _ _ (support_degree_bound_resultant_height_bounds_4_3 Ψ m hm)]

theorem resultant_top_coeff_rational_form (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) (i : Fin 4)
    (norm_inv_two_complex_le_one : c i 2 ≠ 0) :
    (((substitution_factor Ψ c i).coeff Ψ.totalDegree : ℤ) : ℚ) =
      (c i 2 : ℚ) ^ Ψ.totalDegree * (top Ψ).eval (-(c i 1 : ℚ) / c i 2) := by
  have c_inv_two_ne_zero : (c i 2 : ℚ) ≠ 0 := by exact_mod_cast norm_inv_two_complex_le_one
  rw [resultant_top_coeff_expansion Ψ c i norm_inv_two_complex_le_one]
  unfold top
  rw [homogeneousComponent_apply, map_sum, Polynomial.eval_finsetSum, Finset.sum_filter,
    Finset.mul_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle := support_degree_bound_resultant_height_bounds_4_3 Ψ m hm
  have total_coeff_degree : m.degree = m 0 + m 1 := by rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
  rw [total_coeff_degree, aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  split_ifs with h_mul_bound
  · obtain ⟨k, hk⟩ : ∃ k, Ψ.totalDegree = k + m 1 := ⟨Ψ.totalDegree - m 1, by omega⟩
    simp
    rw [hk, Nat.add_sub_cancel, pow_add, div_pow]
    field_simp
  · simp

theorem resultant_nonzero_under_frame_v2 (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) {κ : Type} [Field κ]
    (s : Fin 4 → κ) (b x₀ y₀ : κ) (h : bounded_height_framework.valuation_dichotomy_main.Field.Frame n Ψ c s b x₀ y₀) (i : Fin 4) :
    substitution_factor Ψ c i ≠ 0 := by
  obtain ⟨hD1, -, -, -, -⟩ := frame_degree_properties n Ψ c s b x₀ y₀ h
  have hcop := h.inf.2.2 i
  have htop := h.inf.1
  by_cases norm_inv_two_complex_le_one : c i 2 = 0
  · have hc1 : c i 1 ≠ 0 := by
      intro hc1
      have h0 : linear_2 c (0 : Polynomial ℚ) 1 Polynomial.X i = 0 := by
        simp [linear_2, hc1, norm_inv_two_complex_le_one]
      rw [h0, isCoprime_zero_right] at hcop
      have := Polynomial.natDegree_eq_zero_of_isUnit hcop
      omega
    unfold substitution_factor
    rw [if_pos norm_inv_two_complex_le_one]
    intro h0
    have := congrArg (fun p => Polynomial.coeff p 1) h0
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at this
    simp at this
    exact hc1 this
  · have c_inv_two_ne_zero : (c i 2 : ℚ) ≠ 0 := by exact_mod_cast norm_inv_two_complex_le_one
    have h_linear_map_2 : (linear_2 c (0 : Polynomial ℚ) 1 Polynomial.X i).eval (-(c i 1 : ℚ) / c i 2) = 0 := by
      simp [linear_2]
      field_simp
      ring
    have pred_trace : (top Ψ).eval (-(c i 1 : ℚ) / c i 2) ≠ 0 := by
      obtain ⟨u, v, huv⟩ := hcop
      intro h0
      have := congrArg (Polynomial.eval   (-(c i 1 : ℚ) / c i 2)) huv
      simp only [Polynomial.eval_add, Polynomial.eval_mul, h0, h_linear_map_2, mul_zero, add_zero,
        Polynomial.eval_one] at this
      exact zero_ne_one this
    have h_deg := resultant_top_coeff_rational_form Ψ c i         norm_inv_two_complex_le_one
    intro h0
    rw [h0, Polynomial.coeff_zero, Int.cast_zero] at h_deg
    exact (mul_ne_zero (pow_ne_zero _ c_inv_two_ne_zero) pred_trace) h_deg.symm

theorem height_as_sum_abs_coeffs (p : Polynomial ℤ) (S : Finset ℕ) (hS : p.support ⊆ S) :
    parameter_q_positive p = ∑ i ∈ S, |p.coeff i| := by
  unfold parameter_q_positive
  refine Finset.sum_subset hS fun i _ hi => ?_
  rw [Polynomial.notMem_support_iff.mp hi, abs_zero]

theorem height_of_monomial (k : ℕ) (a : ℤ) : parameter_q_positive (Polynomial.monomial k a) = |a| := by
  rw [height_as_sum_abs_coeffs _ {k} (Polynomial.support_monomial_subset k a)]
  simp

theorem univariate_from_bivariate_expansion (Ψ : MvPolynomial (Fin 2) ℤ) :
    eval_mv_to_poly Ψ = ∑ m ∈ Ψ.support,
      Polynomial.C (Polynomial.monomial (m 0) (Ψ.coeff m)) * Polynomial.X ^ (m 1) := by
  unfold eval_mv_to_poly
  conv_lhs => rw [Ψ.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
    Fin.prod_univ_two, ← Polynomial.C_mul_X_pow_eq_monomial]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_pow]
  rw [← mul_assoc]
  congr 2

theorem univariate_from_bivariate_coeff (Ψ : MvPolynomial (Fin 2) ℤ) (j : ℕ) :
    (eval_mv_to_poly Ψ).coeff j = ∑ m ∈ Ψ.support,
      if j = m 1 then Polynomial.monomial (m 0) (Ψ.coeff m) else 0 := by
  rw [univariate_from_bivariate_expansion, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]

theorem resultant_coeff_height_degree_bound (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (hb : main_estimates_and_descent n Ψ)
    (j : ℕ) : parameter_q_positive ((eval_mv_to_poly Ψ).coeff j) ≤ 2 ^ n ∧ ((eval_mv_to_poly Ψ).coeff j).natDegree ≤ n := by
  rw [univariate_from_bivariate_coeff]
  constructor
  · refine (Finset.le_sum_of_subadditive parameter_q_positive (by simp [parameter_q_positive]) (fun p q => (height_triangle_and_product p q).1)
      _ _).trans ?_
    calc ∑ m ∈ Ψ.support,
          parameter_q_positive (if j = m 1 then Polynomial.monomial (m 0) (Ψ.coeff m) else 0)
        ≤ ∑ m ∈ Ψ.support, ((Ψ.coeff m).natAbs : ℤ) := Finset.sum_le_sum fun m _ => by
          split_ifs
          · rw [height_of_monomial, Int.abs_eq_natAbs]
          · simp [parameter_q_positive]
      _ ≤ 2 ^ n := by exact_mod_cast hb.2
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    split_ifs
    · refine (Polynomial.natDegree_monomial_le _).trans (le_trans ?_ hb.1)
      have := MvPolynomial.le_totalDegree hm
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
      omega
    · simp

theorem derivative_resultant_coeff_bound (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (hb : main_estimates_and_descent n Ψ)
    (hd : (eval_mv_to_poly Ψ).natDegree ≤ n) (j : ℕ) :
    parameter_q_positive ((Polynomial.derivative (eval_mv_to_poly Ψ)).coeff j) ≤ ((n * 2 ^ n : ℕ) : ℤ) ∧
      ((Polynomial.derivative (eval_mv_to_poly Ψ)).coeff j).natDegree ≤ n := by
  rw [Polynomial.coeff_derivative]
  obtain ⟨h1, h2⟩ := resultant_coeff_height_degree_bound n Ψ hb (j + 1)
  by_cases hj : j + 1 ≤ n
  · have e : ((j : Polynomial ℤ) + 1) = Polynomial.monomial 0 ((j + 1 : ℕ) : ℤ) := by
      rw [Polynomial.monomial_zero_left]; simp
    rw [e]
    constructor
    · refine ((height_triangle_and_product _ _).2.1).trans ?_
      rw [height_of_monomial, abs_of_nonneg (by positivity)]
      have : ((j + 1 : ℕ) : ℤ) ≤ n := by exact_mod_cast hj
      push_cast
      nlinarith [sum_abs_coeffs_nonneg ((eval_mv_to_poly Ψ).coeff (j + 1))]
    · rw [Polynomial.monomial_zero_left]
      exact (Polynomial.natDegree_mul_C_le _ _).trans h2
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    simp [parameter_q_positive]

theorem sylvester_entry_is_coefficient_or_zero (f g : Polynomial (Polynomial ℤ)) (m k : ℕ)
    (i j : Fin (m + k)) :
    Polynomial.sylvester f g m k i j = 0 ∨ (∃ t, Polynomial.sylvester f g m k i j = f.coeff t) ∨
      ∃ t, Polynomial.sylvester f g m k i j = g.coeff t := by
  unfold Polynomial.sylvester
  rw [Matrix.of_apply]
  induction j using Fin.addCases with
  | left j₁ =>
    rw [Fin.addCases_left]
    split_ifs
    · exact Or.inr (Or.inr ⟨_, rfl⟩)
    · exact Or.inl rfl
  | right j₁ =>
    rw [Fin.addCases_right]
    split_ifs
    · exact Or.inr (Or.inl ⟨_, rfl⟩)
    · exact Or.inl rfl

theorem factorial_power_bound_resultant_height_bounds_4 (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ 2 * n) :
    k.factorial * (n * 2 ^ n) ^ k ≤ 2 ^ (6 * n ^ 2 + 2 * n) := by
  have hn2 : n ≤ 2 ^ n := (Nat.lt_pow_self (by norm_num)).le
  have h1 : k.factorial ≤ (2 * n) ^ (2 * n) :=
    (Nat.factorial_le_pow k).trans
      ((Nat.pow_le_pow_left hk k).trans (Nat.pow_le_pow_right (by omega) hk))
  have h2 : (n * 2 ^ n) ^ k ≤ (n * 2 ^ n) ^ (2 * n) :=
    Nat.pow_le_pow_right (by positivity) hk
  have h3 : (2 * n) ^ (2 * n) ≤ (2 ^ (n + 1)) ^ (2 * n) :=
    Nat.pow_le_pow_left (by rw [pow_succ]; omega) _
  have h4 : (n * 2 ^ n) ^ (2 * n) ≤ (2 ^ n * 2 ^ n) ^ (2 * n) :=
    Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hn2) _
  calc k.factorial * (n * 2 ^ n) ^ k
      ≤ (2 ^ (n + 1)) ^ (2 * n) * (2 ^ n * 2 ^ n) ^ (2 * n) :=
        Nat.mul_le_mul (h1.trans h3) (h2.trans h4)
    _ = 2 ^ (6 * n ^ 2 + 2 * n) := by
        rw [← pow_add, ← pow_mul, ← pow_mul, ← pow_add]
        congr 1
        ring

theorem resultant_degree_and_height_bound (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) {κ : Type} [Field κ]
    (s : Fin 4 → κ) (b x₀ y₀ : κ) (h : bounded_height_framework.valuation_dichotomy_main.Field.Frame n Ψ c s b x₀ y₀) :
    (resultant_of_eval Ψ).natDegree ≤ 2 * n ^ 2 ∧ parameter_q_positive (resultant_of_eval Ψ) ≤ 2 ^ (6 * n ^ 2 + 2 * n) := by
  obtain ⟨hD1, h_clearable_product, total_coeff_degree, -, -⟩ := frame_degree_properties n Ψ c s b x₀ y₀ h
  have hb := h.size.1
  have hn : 1 ≤ n := hD1.trans h_clearable_product
  have h_divides : (eval_mv_to_poly Ψ).natDegree ≤ n := total_coeff_degree ▸ h_clearable_product
  have hq_exists := Polynomial.natDegree_derivative_le (eval_mv_to_poly Ψ)
  have h_p_divides : ∀ i j, parameter_q_positive (Polynomial.sylvester (eval_mv_to_poly Ψ) (Polynomial.derivative (eval_mv_to_poly Ψ))
      (eval_mv_to_poly Ψ).natDegree (Polynomial.derivative (eval_mv_to_poly Ψ)).natDegree i j) ≤ n * 2 ^ n ∧
      (Polynomial.sylvester (eval_mv_to_poly Ψ) (Polynomial.derivative (eval_mv_to_poly Ψ))
      (eval_mv_to_poly Ψ).natDegree (Polynomial.derivative (eval_mv_to_poly Ψ)).natDegree i j).natDegree ≤ n := by
    intro i j
    rcases sylvester_entry_is_coefficient_or_zero (eval_mv_to_poly Ψ) (Polynomial.derivative (eval_mv_to_poly Ψ)) _ _ i j
      with e | ⟨t, e⟩ | ⟨t, e⟩ <;> rw [e]
    · simp [parameter_q_positive]
    · obtain ⟨h1, h2⟩ := resultant_coeff_height_degree_bound n Ψ hb t
      refine ⟨h1.trans ?_, h2⟩
      exact_mod_cast Nat.le_mul_of_pos_left _ hn
    · exact_mod_cast derivative_resultant_coeff_bound n Ψ hb h_divides t
  obtain ⟨h_bezout_identity, det_elim_matrix⟩ := matrix_det_height_degree_bound _ (n * 2 ^ n) n _ h_p_divides
  have hk : (eval_mv_to_poly Ψ).natDegree + (Polynomial.derivative (eval_mv_to_poly Ψ)).natDegree ≤ 2 * n := by
    omega
  unfold resultant_of_eval Polynomial.resultant
  constructor
  · refine det_elim_matrix.trans ?_
    calc _ ≤ 2 * n * n := Nat.mul_le_mul_right _ hk
      _ = 2 * n ^ 2 := by ring
  · refine h_bezout_identity.trans ?_
    exact_mod_cast factorial_power_bound_resultant_height_bounds_4 n _ hn hk

theorem l1_norm_sum_over_support (p : Polynomial ℤ) (t : Finset ℕ) (ht : p.support ⊆ t) :
    parameter_q_positive p = ∑ j ∈ t, |p.coeff j| := by
  unfold parameter_q_positive
  refine Finset.sum_subset ht fun x _ hx => ?_
  rw [Polynomial.notMem_support_iff.mp hx, abs_zero]

theorem l1_norm_constant (a : ℤ) : parameter_q_positive (Polynomial.C a) = |a| := by
  rw [l1_norm_sum_over_support _ {0} (Polynomial.support_C_subset a)]
  simp

theorem l1_norm_monomial_x_pow (k : ℕ) : parameter_q_positive ((Polynomial.X : Polynomial ℤ) ^ k) = 1 := by
  rw [l1_norm_sum_over_support _ {k} (Polynomial.support_X_pow k).le]
  simp

theorem l1_norm_mul_bound (p q : Polynomial ℤ) (B C : ℤ) (hp : parameter_q_positive p ≤ B) (hq : parameter_q_positive q ≤ C) :
    parameter_q_positive (p * q) ≤ B * C :=
  (height_triangle_and_product p q).2.1.trans (mul_le_mul hp hq (sum_abs_coeffs_nonneg q) ((sum_abs_coeffs_nonneg p).trans hp))

theorem l1_norm_pow_bound (p : Polynomial ℤ) (k : ℕ) : parameter_q_positive (p ^ k) ≤ parameter_q_positive p ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, ← Polynomial.C_1, l1_norm_constant, abs_one]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact l1_norm_mul_bound _ _ _ _ ih le_rfl

theorem nat_combinatorial_inequality (n D m : ℕ) (hm : m ≤ D) (hD : D ≤ n) :
    (n + 1) * m + n * (D - m) ≤ n ^ 2 + n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have : n * (m + k) ≤ n * n := Nat.mul_le_mul_left n hD
  rw [Nat.add_sub_cancel_left]
  nlinarith

theorem frame_polynomial_degree_and_norm_bound (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) {κ : Type} [Field κ]
    (s : Fin 4 → κ) (b x₀ y₀ : κ) (h : bounded_height_framework.valuation_dichotomy_main.Field.Frame n Ψ c s b x₀ y₀) (i : Fin 4) :
    (substitution_factor Ψ c i).natDegree ≤ n ∧ parameter_q_positive (substitution_factor Ψ c i) ≤ 2 ^ (n ^ 2 + 2 * n) := by
  obtain ⟨hD1, h_clearable_product, -, -, -⟩ := frame_degree_properties n Ψ c s b x₀ y₀ h
  have hc : ∀ j, |c i j| ≤ 2 ^ n := fun j => by
    have := h.size.2 i j
    rw [Int.abs_eq_natAbs]
    exact_mod_cast this
  have h_linear_map_2 : parameter_q_positive (Polynomial.C (c i 0) + Polynomial.C (c i 1) * Polynomial.X) ≤ 2 ^ (n + 1) := by
    calc _ ≤ parameter_q_positive (Polynomial.C (c i 0)) + parameter_q_positive (Polynomial.C (c i 1) * Polynomial.X) :=
          (height_triangle_and_product _ _).1
      _ ≤ 2 ^ n + 2 ^ n * 1 := by
          refine add_le_add ((l1_norm_constant _).le.trans (hc 0)) (l1_norm_mul_bound _ _ _ _
            ((l1_norm_constant _).le.trans (hc 1)) ?_)
          rw [← pow_one (Polynomial.X : Polynomial ℤ), l1_norm_monomial_x_pow]
      _ = 2 ^ (n + 1) := by ring
  have hdl : (Polynomial.C (c i 0) + Polynomial.C (c i 1) * Polynomial.X).natDegree ≤ 1 := by
    rw [add_comm]
    exact Polynomial.natDegree_linear_le
  unfold substitution_factor
  split_ifs with h2
  · refine ⟨hdl.trans hD1 |>.trans h_clearable_product, h_linear_map_2.trans ?_⟩
    exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
  · refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_, ?_⟩
    · have hm' := MvPolynomial.le_totalDegree hm
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hm'
      refine Polynomial.natDegree_mul_le.trans ?_
      rw [← Polynomial.C_pow, Polynomial.natDegree_C, add_zero]
      refine Polynomial.natDegree_mul_le.trans ?_
      refine (add_le_add (Polynomial.natDegree_mul_le.trans (add_le_add
        (Polynomial.natDegree_C _).le (Polynomial.natDegree_X_pow_le _)))
        (Polynomial.natDegree_pow_le)).trans ?_
      rw [Polynomial.natDegree_neg]
      have := Nat.mul_le_mul_left (m 1) hdl
      omega
    · have log_height_upper_bound_height_bounds_and_monotonicity : ∑ m ∈ Ψ.support, |Ψ.coeff m| ≤ 2 ^ n := by
        have := h.size.1.2
        simp only [Int.abs_eq_natAbs]
        exact_mod_cast this
      calc _ ≤ ∑ m ∈ Ψ.support, parameter_q_positive (Polynomial.C (Ψ.coeff m) * Polynomial.X ^ (m 0) *
              (-(Polynomial.C (c i 0) + Polynomial.C (c i 1) * Polynomial.X)) ^ (m 1) *
              Polynomial.C (c i 2) ^ (Ψ.totalDegree - m 1)) :=
            Finset.le_sum_of_subadditive parameter_q_positive (by simp [parameter_q_positive]) (fun p q => (height_triangle_and_product p q).1) _ _
        _ ≤ ∑ m ∈ Ψ.support, |Ψ.coeff m| * 2 ^ (n ^ 2 + n) := Finset.sum_le_sum fun m hm => ?_
        _ = (∑ m ∈ Ψ.support, |Ψ.coeff m|) * 2 ^ (n ^ 2 + n) := (Finset.sum_mul _ _ _).symm
        _ ≤ 2 ^ n * 2 ^ (n ^ 2 + n) := mul_le_mul_of_nonneg_right log_height_upper_bound_height_bounds_and_monotonicity (by positivity)
        _ = 2 ^ (n ^ 2 + 2 * n) := by rw [← pow_add]; ring_nf
      have hm' := MvPolynomial.le_totalDegree hm
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hm'
      have hL : parameter_q_positive (-(Polynomial.C (c i 0) + Polynomial.C (c i 1) * Polynomial.X)) ≤
          2 ^ (n + 1) := by
        rw [(height_triangle_and_product _ 0).2.2]
        exact h_linear_map_2
      have ht := l1_norm_mul_bound _ _ _ _ (l1_norm_mul_bound _ _ _ _
        (l1_norm_mul_bound _ _ _ _ (l1_norm_constant (Ψ.coeff m)).le (l1_norm_monomial_x_pow (m 0)).le)
        ((l1_norm_pow_bound _ (m 1)).trans (pow_le_pow_left₀ (sum_abs_coeffs_nonneg _) hL (m 1))))
        ((l1_norm_pow_bound _ (Ψ.totalDegree - m 1)).trans
          (pow_le_pow_left₀ (sum_abs_coeffs_nonneg _) ((l1_norm_constant _).le.trans (hc 2)) _))
      refine ht.trans ?_
      rw [mul_one, mul_assoc, ← pow_mul, ← pow_mul, ← pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
        (by have := nat_combinatorial_inequality n Ψ.totalDegree (m 1) (by omega) h_clearable_product; linarith))
        (abs_nonneg _)

theorem resultant_evaluates_to_zero {K : Type} [CommRing K] (φ : Polynomial ℤ →+* K) (y : K)
    (P Q : Polynomial (Polynomial ℤ)) (hP0 : P.natDegree ≠ 0) (hP : P.eval₂ φ y = 0)
    (hQ : Q.eval₂ φ y = 0) : φ (P.resultant Q) = 0 := by
  obtain ⟨p, q, -, -, hpq⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant
    (m := P.natDegree) (n := Q.natDegree) P Q le_rfl le_rfl (Or.inl hP0)
  have := congrArg (Polynomial.eval₂ φ y) hpq
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, hP, hQ, zero_mul, add_zero,
    Polynomial.eval₂_C] at this
  exact this.symm

theorem frame_eliminated_polynomial_root (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ)
    {κ : Type} [Field κ] (s : Fin 4 → κ) (b x₀ y₀ : κ)
    (h : bounded_height_framework.valuation_dichotomy_main.Field.Frame n Ψ c s b x₀ y₀) (x y : ℂ)
    (hΨ : MvPolynomial.aeval ![x, y] Ψ = 0)
    (hc : MvPolynomial.aeval ![x, y] (pderiv 1 Ψ) = 0 ∨ ∃ i, linear_2 c 1 x y i = 0) :
    Polynomial.aeval x (wronskian_product_ratio Ψ c) = 0 := by
  obtain ⟨hD1, -, total_coeff_degree, -, -⟩ := frame_degree_properties n Ψ c s b x₀ y₀ h
  unfold wronskian_product_ratio
  rw [map_mul]
  rcases hc with hc | ⟨i, hi⟩
  · have e1 := (bivariate_eval_and_derivative _ Ψ x y).1
    have e2 := (bivariate_eval_and_derivative _ (pderiv 1 Ψ) x y).1
    rw [(bivariate_eval_and_derivative _ Ψ x y).2] at e2
    have h1 := resultant_evaluates_to_zero (Polynomial.eval₂RingHom (Int.castRingHom (ℂ)) x) y
      (eval_mv_to_poly Ψ) (Polynomial.derivative (eval_mv_to_poly Ψ)) (by rw [total_coeff_degree]; omega) (by rw [← e1]; exact hΨ)
      (by rw [← e2]; exact hc)
    have h2 : Polynomial.aeval x (resultant_of_eval Ψ) = 0 := by
      have e : algebraMap ℤ (ℂ) = Int.castRingHom _ := RingHom.ext_int _ _
      rw [Polynomial.aeval_def, e]; exact h1
    rw [h2, zero_mul]
  · rw [map_prod, Finset.prod_eq_zero (Finset.mem_univ i) (frame_univariate_root Ψ c i x y hΨ hi), mul_zero]

theorem frame_eliminated_degree_and_norm (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) {κ : Type} [Field κ]
    (s : Fin 4 → κ) (b x₀ y₀ : κ) (h : bounded_height_framework.valuation_dichotomy_main.Field.Frame n Ψ c s b x₀ y₀) :
    (wronskian_product_ratio Ψ c).natDegree ≤ 2 * n ^ 2 + 4 * n ∧ parameter_q_positive (wronskian_product_ratio Ψ c) ≤ 2 ^ (10 * n ^ 2 + 10 * n) := by
  obtain ⟨hd, hl⟩ := resultant_degree_and_height_bound n Ψ c s b x₀ y₀ h
  have hk := fun i => frame_polynomial_degree_and_norm_bound n Ψ c s b x₀ y₀ h i
  have m := fun p q => (height_triangle_and_product p q).2.1
  unfold wronskian_product_ratio
  rw [Fin.prod_univ_four]
  constructor
  · have e0 := Polynomial.natDegree_mul_le (p := resultant_of_eval Ψ)
      (q := substitution_factor Ψ c 0 * substitution_factor Ψ c 1 * substitution_factor Ψ c 2 * substitution_factor Ψ c 3)
    have e1 := Polynomial.natDegree_mul_le
      (p := substitution_factor Ψ c 0 * substitution_factor Ψ c 1 * substitution_factor Ψ c 2) (q := substitution_factor Ψ c 3)
    have e2 := Polynomial.natDegree_mul_le
      (p := substitution_factor Ψ c 0 * substitution_factor Ψ c 1) (q := substitution_factor Ψ c 2)
    have ratio_bilinear_derivation_difference := Polynomial.natDegree_mul_le (p := substitution_factor Ψ c 0) (q := substitution_factor Ψ c 1)
    have := (hk 0).1; have := (hk 1).1; have := (hk 2).1; have := (hk 3).1
    omega
  · have ad_level_zero_maps_to_level_k := (m _ _).trans (mul_le_mul (hk 0).2 (hk 1).2 (sum_abs_coeffs_nonneg _) (by positivity))
    have h_mul_le_mul_bound := (m _ _).trans (mul_le_mul ad_level_zero_maps_to_level_k (hk 2).2 (sum_abs_coeffs_nonneg _) (by positivity))
    have h_mul_le_7 := (m _ _).trans (mul_le_mul h_mul_le_mul_bound (hk 3).2 (sum_abs_coeffs_nonneg _) (by positivity))
    refine ((m _ _).trans (mul_le_mul hl h_mul_le_7 (sum_abs_coeffs_nonneg _) (by positivity))).trans (le_of_eq ?_)
    simp only [← pow_add]
    ring_nf

end resultant_height_bounds_2
theorem resultant_height_bounds_2 : existence_of_solution_field_height_bounds := by
  intro F _ _ n Ψ c s b x₀ y₀ h
  obtain ⟨hD1, h_clearable_product, -, -, -⟩ := resultant_height_bounds_2.frame_degree_properties n Ψ c s b x₀ y₀ h
  have h_alg_indep_apply : resultant_height_bounds_2.wronskian_product_ratio Ψ c ≠ 0 := by
    unfold resultant_height_bounds_2.wronskian_product_ratio
    refine mul_ne_zero (resultant_height_bounds_2.resultant_nonzero_under_frame n Ψ c s b x₀ y₀ h) ?_
    exact Finset.prod_ne_zero_iff.mpr fun i _ => resultant_height_bounds_2.resultant_nonzero_under_frame_v2 n Ψ c s b x₀ y₀ h i
  obtain ⟨total_coeff_degree, l_ne_one⟩ := resultant_height_bounds_2.frame_eliminated_degree_and_norm n Ψ c s b x₀ y₀ h
  obtain ⟨f, hsep, hdvd, bounded_integral_power_and_root⟩ := resultant_height_bounds_2.exists_separable_factor _ h_alg_indep_apply
  have h_eq_aeval : f.natDegree ≤ 2 * n ^ 2 + 4 * n :=
    (Polynomial.natDegree_le_of_dvd hdvd h_alg_indep_apply).trans total_coeff_degree
  have hn : 1 ≤ n := hD1.trans h_clearable_product
  refine ⟨f, ⟨hsep, ?_, ?_⟩, ?_⟩
  · nlinarith
  · intro i
    have h1 := resultant_height_bounds_2.divisor_coeff_bound f _ hdvd h_alg_indep_apply i
    have h2 : (2 : ℤ) ^ f.natDegree ≤ 2 ^ (2 * n ^ 2 + 4 * n) :=
      pow_le_pow_right₀ (by norm_num) h_eq_aeval
    calc |f.coeff i| ≤ 2 ^ f.natDegree * resultant_height_bounds_2.parameter_q_positive (resultant_height_bounds_2.wronskian_product_ratio Ψ c) := h1
      _ ≤ 2 ^ (2 * n ^ 2 + 4 * n) * 2 ^ (10 * n ^ 2 + 10 * n) :=
        mul_le_mul h2 l_ne_one (resultant_height_bounds_2.sum_abs_coeffs_nonneg _) (by positivity)
      _ = 2 ^ (12 * n ^ 2 + 14 * n) := by rw [← pow_add]; ring_nf
      _ ≤ 2 ^ ((5 * n + 5) ^ 2) := pow_le_pow_right₀ (by norm_num) (by nlinarith)
      _ = ((param_b_n_k_exp n : ℕ) : ℤ) := by simp [param_b_n_k_exp]
  · intro x y hΨ hc
    have e : algebraMap ℤ ℂ = Int.castRingHom ℂ := RingHom.ext_int _ _
    have injectivity_proof : MvPolynomial.aeval ![x, y] Ψ = 0 := by
      rw [MvPolynomial.aeval_def, e, ← MvPolynomial.eval_map]; exact hΨ
    have hc' : MvPolynomial.aeval ![x, y] (pderiv 1 Ψ) = 0 ∨ ∃ i, linear_2 c 1 x y i = 0 := by
      rcases hc with hc | hc
      · left
        rw [MvPolynomial.aeval_def, e, ← MvPolynomial.eval_map, ← MvPolynomial.pderiv_map]
        exact hc
      · exact Or.inr hc
    exact bounded_integral_power_and_root x (resultant_height_bounds_2.frame_eliminated_polynomial_root n Ψ c s b x₀ y₀ h x y injectivity_proof hc')

end bounded_height_framework.valuation_dichotomy_main.Field
