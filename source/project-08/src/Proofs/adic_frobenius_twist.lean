module
public import Proofs.elliptic_integral_points
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.FieldTheory.Perfect

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.Integral
open NumberField Height Module Polynomial bounded_height_framework.V diophantine_approximation_height_bounds valuation_height_bounds_4.heights_valuations_kahler

private lemma div_add_x (a : ℕ) (A B : ℤ[X]) (x y : ℤ) :
    homogeneous_form_eval_integral_point_heights a (A + B) x y = homogeneous_form_eval_integral_point_heights a A x y + homogeneous_form_eval_integral_point_heights a B x y := by
  simp only [homogeneous_form_eval_integral_point_heights, coeff_add, add_mul, Finset.sum_add_distrib]

private lemma div_cast_to_rat (a : ℕ) (A : ℤ[X]) (x y : ℤ) :
    ((homogeneous_form_eval_integral_point_heights a A x y : ℤ) : ℚ) = homogeneous_form_eval_integral_point_heights a (A.map (Int.castRingHom ℚ)) x y := by
  simp [homogeneous_form_eval_integral_point_heights, coeff_map]

private lemma div_zero_y {K : Type} [CommRing K] (a : ℕ) (A : K[X]) (x : K) :
    homogeneous_form_eval_integral_point_heights a A x 0 = A.coeff a * x ^ a := by
  rw [homogeneous_form_eval_integral_point_heights, Finset.sum_eq_single a]
  · simp
  · intro i hi kernel_nonzero
    have : 0 < a - i := by have := Finset.mem_range.mp hi; omega
    simp [zero_pow this.ne']
  · simp

private lemma div_eval_formula {K : Type} [Field K] (a : ℕ) (A : K[X]) (hA : A.natDegree ≤ a)
    (x y : K) (hy : y ≠ 0) : homogeneous_form_eval_integral_point_heights a A x y = y ^ a * A.eval (x / y) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hA), homogeneous_form_eval_integral_point_heights, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  conv_rhs => rw [← Nat.sub_add_cancel hi', pow_add]
  rw [div_pow]
  field_simp

private lemma eval_hom_mul_field {K : Type} [Field K] (a b : ℕ) (A B : K[X])
    (hA : A.natDegree ≤ a) (hB : B.natDegree ≤ b) (x y : K) :
    homogeneous_form_eval_integral_point_heights (a + b) (A * B) x y = homogeneous_form_eval_integral_point_heights a A x y * homogeneous_form_eval_integral_point_heights b B x y := by
  rcases eq_or_ne y 0 with rfl | hy
  · rw [div_zero_y, div_zero_y, div_zero_y,
      coeff_mul_add_eq_of_natDegree_le hA hB, pow_add]
    ring
  · rw [div_eval_formula _ _ (natDegree_mul_le.trans (add_le_add hA hB)) _ _ hy,
      div_eval_formula _ _ hA _ _ hy, div_eval_formula _ _ hB _ _ hy, eval_mul, pow_add]
    ring

private lemma eval_hom_mul_int (a b : ℕ) (A B : ℤ[X]) (hA : A.natDegree ≤ a)
    (hB : B.natDegree ≤ b) (x y : ℤ) :
    homogeneous_form_eval_integral_point_heights (a + b) (A * B) x y = homogeneous_form_eval_integral_point_heights a A x y * homogeneous_form_eval_integral_point_heights b B x y := by
  have h := eval_hom_mul_field a b (A.map (Int.castRingHom ℚ)) (B.map (Int.castRingHom ℚ))
    (natDegree_map_le.trans hA) (natDegree_map_le.trans hB) x y
  rw [← Polynomial.map_mul, ← div_cast_to_rat, ← div_cast_to_rat, ← div_cast_to_rat] at h
  exact_mod_cast h

private lemma eval_hom_monomial (k : ℕ) (r x y : ℤ) :
    homogeneous_form_eval_integral_point_heights k (C r * X ^ k) x y = r * x ^ k := by
  rw [homogeneous_form_eval_integral_point_heights, Finset.sum_eq_single k]
  · simp
  · intro i _ kernel_nonzero
    simp [coeff_X_pow, kernel_nonzero]
  · simp

private lemma eval_hom_constant (k : ℕ) (r x y : ℤ) :
    homogeneous_form_eval_integral_point_heights k (C r * 1) x y = r * y ^ k := by
  rw [homogeneous_form_eval_integral_point_heights, Finset.sum_eq_single 0]
  · simp
  · intro i _ kernel_nonzero
    rw [mul_one, coeff_C]
    simp [kernel_nonzero]
  · simp

private lemma eval_hom_coeff_bound (a : ℕ) (A : ℤ[X]) (B : ℤ) (hB : ∀ i, |A.coeff i| ≤ B)
    (x y : ℤ) :
    |homogeneous_form_eval_integral_point_heights a A x y| ≤ ((a + 1 : ℕ) : ℤ) * B * max |x| |y| ^ a := by
  unfold homogeneous_form_eval_integral_point_heights
  calc |∑ i ∈ Finset.range (a + 1), A.coeff i * x ^ i * y ^ (a - i)|
      ≤ ∑ i ∈ Finset.range (a + 1), |A.coeff i * x ^ i * y ^ (a - i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range (a + 1), B * max |x| |y| ^ a := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [abs_mul, abs_mul, abs_pow, abs_pow]
        have h1 : |x| ^ i ≤ max |x| |y| ^ i :=
          pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) _
        have h2 : |y| ^ (a - i) ≤ max |x| |y| ^ (a - i) :=
          pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _
        have he : max |x| |y| ^ a = max |x| |y| ^ i * max |x| |y| ^ (a - i) := by
          rw [← pow_add, Nat.add_sub_cancel' hi']
        rw [he, mul_assoc]
        exact mul_le_mul (hB i) (mul_le_mul h1 h2 (by positivity) (by positivity)) (by positivity)
          ((abs_nonneg _).trans (hB i))
    _ = ((a + 1 : ℕ) : ℤ) * B * max |x| |y| ^ a := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

private lemma sylvester_entry_bound_integral_point_heights (f g : ℤ[X]) (m : ℕ) (B : ℤ) (hB0 : 0 ≤ B)
    (hf : ∀ i, |f.coeff i| ≤ B) (hg : ∀ i, |g.coeff i| ≤ B) (i j : Fin (m + m)) :
    |sylvester f g m m i j| ≤ B := by
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs <;> simp [hg, hB0]
  | right j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs <;> simp [hf, hB0]

private lemma det_bound_by_entrywise_max {k : ℕ} (S : Matrix (Fin k) (Fin k) ℤ) (B : ℤ)
    (hS : ∀ i j, |S i j| ≤ B) :
    |S.det| ≤ k.factorial * B ^ k := by
  simpa [nsmul_eq_mul] using Matrix.det_le (abv := AbsoluteValue.abs) hS

private lemma adjugate_entry_bound_integral_point_heights {k : ℕ} (S : Matrix (Fin k) (Fin k) ℤ) (B : ℤ) (hB : 1 ≤ B)
    (hS : ∀ i j, |S i j| ≤ B) (i j : Fin k) : |S.adjugate i j| ≤ k.factorial * B ^ k := by
  rw [Matrix.adjugate_apply]
  refine det_bound_by_entrywise_max _ _ fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs <;> simp <;> linarith
  · exact hS a b

private lemma resultant_nonzero_coprime_integral_point_heights {K : Type} [Field K] (f g : K[X]) (m : ℕ)
    (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ m) (hfg : IsCoprime f g)
    (h : f.coeff m ≠ 0 ∨ g.coeff m ≠ 0) : resultant f g m m ≠ 0 := by
  rcases h with h | h
  · have hfm : f.natDegree = m := natDegree_eq_of_le_of_coeff_ne_zero hf h
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hg
    have e : resultant f g m m = f.coeff m ^ k * resultant f g m g.natDegree := by
      have := resultant_add_right_deg f g m g.natDegree k le_rfl
      rwa [← hk] at this
    rw [e]
    refine mul_ne_zero (pow_ne_zero _ h) ?_
    have := resultant_ne_zero f g hfg
    rwa [hfm] at this
  · have hgm : g.natDegree = m := natDegree_eq_of_le_of_coeff_ne_zero hg h
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hf
    have e : resultant f g m m =
        (-1) ^ (m * k) * g.coeff m ^ k * resultant f g f.natDegree m := by
      have := resultant_add_left_deg f g f.natDegree m k le_rfl
      rwa [← hk] at this
    rw [e]
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ h)) ?_
    have := resultant_ne_zero f g hfg
    rwa [hgm] at this

private lemma span_decomposition_two_vectors (f g : ℤ[X]) (m : ℕ) (hf : f.natDegree ≤ m)
    (hg : g.natDegree ≤ m) (T : ℤ[X]) (hT : T ∈ degreeLT ℤ (m + m))
    (analytic_approx : ∀ i, |T.coeff i| ≤ 1) (B : ℤ) (hB0 : 0 ≤ B)
    (hB : ∀ i j, |(sylvester f g m m).adjugate i j| ≤ B) :
    ∃ p q : ℤ[X], p.degree < m ∧ q.degree < m ∧
      (∀ i, |p.coeff i| ≤ (m + m : ℕ) * B) ∧
      (∀ i, |q.coeff i| ≤ (m + m : ℕ) * B) ∧ f * q + g * p = C (resultant f g m m) * T := by
  set PQ := adjSylvester (m := m) (n := m) f g ⟨T, hT⟩ with hPQ
  have key := congrArg Subtype.val
    (LinearMap.congr_fun (sylveserMap_comp_adjSylvester f g hf hg) ⟨T, hT⟩)
  have h_divisibility_3 := LinearMap.toMatrix_mulVec_repr (degreeLT.basis ℤ (m + m))
    (((degreeLT.basis ℤ m).prod (degreeLT.basis ℤ m)).reindex finSumFinEquiv)
    (adjSylvester (m := m) (n := m) f g) ⟨T, hT⟩
  simp only [adjSylvester, LinearMap.toMatrix_toLin] at h_divisibility_3
  rw [← adjSylvester, ← hPQ] at h_divisibility_3
  have hbound : ∀ k, |((sylvester f g m m).adjugate.mulVec
      ((degreeLT.basis ℤ (m + m)).repr ⟨T, hT⟩)) k| ≤ (m + m : ℕ) * B := by
    intro k
    simp only [Matrix.mulVec, dotProduct, degreeLT.basis_repr]
    calc _ ≤ ∑ j, |(sylvester f g m m).adjugate k j * T.coeff j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin (m + m), B := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          have := hB k j
          have := analytic_approx j
          nlinarith [abs_nonneg ((sylvester f g m m).adjugate k j), abs_nonneg (T.coeff j)]
      _ = (m + m : ℕ) * B := by simp
  refine ⟨PQ.1, PQ.2, mem_degreeLT.mp PQ.1.2, mem_degreeLT.mp PQ.2.2, fun i => ?_,
    fun i => ?_, ?_⟩
  · by_cases hi : i < m
    · have := congrFun h_divisibility_3 (finSumFinEquiv (Sum.inl ⟨i, hi⟩))
      simp only [Basis.repr_reindex_apply, Equiv.symm_apply_apply, Basis.prod_repr_inl,
        degreeLT.basis_repr] at this
      rw [← this]
      exact hbound _
    · rw [coeff_eq_zero_of_degree_lt
        ((mem_degreeLT.mp PQ.1.2).trans_le (by exact_mod_cast not_lt.mp hi))]
      simpa using mul_nonneg (Nat.cast_nonneg (m + m)) hB0
  · by_cases hi : i < m
    · have := congrFun h_divisibility_3 (finSumFinEquiv (Sum.inr ⟨i, hi⟩))
      simp only [Basis.repr_reindex_apply, Equiv.symm_apply_apply, Basis.prod_repr_inr,
        degreeLT.basis_repr] at this
      rw [← this]
      exact hbound _
    · rw [coeff_eq_zero_of_degree_lt
        ((mem_degreeLT.mp PQ.2.2).trans_le (by exact_mod_cast not_lt.mp hi))]
      simpa using mul_nonneg (Nat.cast_nonneg (m + m)) hB0
  · simpa [← hPQ, Algebra.smul_def] using key

private lemma coeff_nsmul_sub_X_derivative (n : ℕ) (φ : ℤ[X]) (i : ℕ) :
    (n • φ - X * derivative φ).coeff i = ((n : ℤ) - i) * φ.coeff i := by
  rcases i with _ | i
  · simp
  · rw [coeff_sub, coeff_smul, coeff_X_mul, coeff_derivative, nsmul_eq_mul]
    push_cast
    ring

theorem coprime_pair_height_bound (m : ℕ) (hm : 2 ≤ m) (D : ℕ)
    (hC : 4 * m * m * (m + m).factorial * (m + 1) ^ (m + m) + (m + m) ≤ D) (φ : ℤ[X]) (H : ℕ)
    (hsq : squarefree_degree_n_or_n_minus_one (m + 1) (φ.map (Int.castRingHom ℚ))) (hH : ∀ i, |φ.coeff i| ≤ H) :
    ∃ R : ℤ, R ≠ 0 ∧ |R| ≤ D * H ^ D ∧ ∀ x y : ℤ,
      (IsCoprime x y → ∀ q : ℤ, q ∣ homogeneous_form_eval_integral_point_heights m φ.derivative x y →
        q ∣ homogeneous_form_eval_integral_point_heights m ((m + 1) • φ - X * φ.derivative) x y → q ∣ R) ∧
      max |x| |y| ^ m ≤ D * H ^ D *
        max |homogeneous_form_eval_integral_point_heights m φ.derivative x y| |homogeneous_form_eval_integral_point_heights m ((m + 1) • φ - X * φ.derivative) x y| := by
  set f := derivative φ with h_def_f
  set g := (m + 1) • φ - X * derivative φ with def_g_def
  set ι := Int.castRingHom ℚ
  have hdm : (φ.map ι).natDegree = φ.natDegree :=
    natDegree_map_eq_of_injective (RingHom.injective_int _) φ
  have phi_bound : φ ≠ 0 := by
    rintro rfl
    exact hsq.1.ne_zero (Polynomial.map_zero ι)
  have total_coeff_degree : φ.natDegree = m + 1 ∨ φ.natDegree = m := by
    rcases hsq.2 with h | h <;> rw [hdm] at h <;> omega
  have one_le_h : (1 : ℤ) ≤ H := (Int.one_le_abs (leadingCoeff_ne_zero.mpr phi_bound)).trans (hH _)
  have hφc : ∀ i, m + 1 < i → φ.coeff i = 0 := fun i hi =>
    coeff_eq_zero_of_natDegree_lt (by omega)
  have hfc : ∀ i, |f.coeff i| ≤ ((m : ℤ) + 1) * H := by
    intro i
    rw [h_def_f, coeff_derivative]
    by_cases hi : i + 1 ≤ m + 1
    · rw [abs_mul, mul_comm]
      have h1 : |((i : ℤ) + 1)| ≤ (m : ℤ) + 1 := by
        rw [abs_of_nonneg (by positivity)]
        exact_mod_cast hi
      exact mul_le_mul h1 (hH _) (abs_nonneg _) (by positivity)
    · rw [hφc _ (by omega)]
      simp only [zero_mul, abs_zero]
      positivity
  have alg_elem_in_bot_over_alg_closed : ∀ i, |g.coeff i| ≤ ((m : ℤ) + 1) * H := by
    intro i
    rw [def_g_def, coeff_nsmul_sub_X_derivative]
    by_cases hi : i ≤ m + 1
    · rw [abs_mul]
      have h1 : |(((m + 1 : ℕ) : ℤ) - i)| ≤ (m : ℤ) + 1 := by
        rw [abs_le]
        constructor <;> push_cast <;> omega
      exact mul_le_mul h1 (hH _) (abs_nonneg _) (by positivity)
    · rw [hφc _ (by omega)]
      simp only [mul_zero, abs_zero]
      positivity
  have hfd : f.natDegree ≤ m := (natDegree_derivative_le φ).trans (by omega)
  have hgd : g.natDegree ≤ m := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [def_g_def, coeff_nsmul_sub_X_derivative]
    by_cases h : N = m + 1
    · subst h
      simp
    · rw [hφc _ (by omega), mul_zero]
  have hS := sylvester_entry_bound_integral_point_heights f g m _ (by positivity) hfc alg_elem_in_bot_over_alg_closed
  have hB1 : (1 : ℤ) ≤ ((m : ℤ) + 1) * H := by nlinarith
  have hadj := adjugate_entry_bound_integral_point_heights _ _ hB1 hS
  have det_bound_divisibility : |resultant f g m m| ≤ (m + m).factorial * (((m : ℤ) + 1) * H) ^ (m + m) := by
    rw [resultant]
    simpa [Fintype.card_fin] using det_bound_by_entrywise_max _ _ hS
  have r_nonneg : resultant f g m m ≠ 0 := by
    have hsep : IsCoprime (φ.map ι) (derivative (φ.map ι)) :=
      PerfectField.separable_iff_squarefree.mpr hsq.1
    have hu : IsUnit (((m + 1 : ℕ) : ℚ[X])) := by
      rw [← map_natCast C]
      exact isUnit_C.mpr (Ne.isUnit (by positivity))
    have h2 := ((isCoprime_mul_unit_left_left hu _ _).mpr hsep).add_mul_left_left (-X)
    have e1 : f.map ι = derivative (φ.map ι) := (derivative_map φ ι).symm
    have e2 : g.map ι = ((m + 1 : ℕ) : ℚ[X]) * φ.map ι + derivative (φ.map ι) * (-X) := by
      rw [def_g_def, nsmul_eq_mul, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul,
        Polynomial.map_natCast, map_X, ← derivative_map]
      ring
    have hcop : IsCoprime (f.map ι) (g.map ι) := by
      rw [e1, e2]
      exact h2.symm
    have h_deg : (f.map ι).coeff m ≠ 0 ∨ (g.map ι).coeff m ≠ 0 := by
      simp only [coeff_map, map_ne_zero_iff _ (RingHom.injective_int ι)]
      rcases total_coeff_degree with h | h
      · left
        rw [h_def_f, coeff_derivative]
        have : φ.coeff (m + 1) ≠ 0 := by
          rw [← h]
          exact leadingCoeff_ne_zero.mpr phi_bound
        exact mul_ne_zero this (by positivity)
      · right
        rw [def_g_def, coeff_nsmul_sub_X_derivative]
        have : φ.coeff m ≠ 0 := by
          rw [← h]
          exact leadingCoeff_ne_zero.mpr phi_bound
        simpa using this
    have := resultant_nonzero_coprime_integral_point_heights _ _ m (natDegree_map_le.trans hfd)
      (natDegree_map_le.trans hgd) hcop h_deg
    rw [resultant_map_map] at this
    intro h
    exact this (by simp [h])
  have hB0 : (0 : ℤ) ≤ (m + m).factorial * (((m : ℤ) + 1) * H) ^ (m + m) := by positivity
  obtain ⟨p₁, q₁, hp₁, hq₁, homog_decomp_mid, h_decomp_bound, e₁⟩ := span_decomposition_two_vectors f g m hfd hgd
    (X ^ (m + (m - 1))) (mem_degreeLT.mpr (by rw [degree_X_pow]; exact_mod_cast (by omega)))
    (fun i => by rw [coeff_X_pow]; split_ifs <;> simp) _ hB0 hadj
  obtain ⟨p₂, q₂, hp₂, hq₂, h_decomp_bound_2, h_e2, e₂⟩ := span_decomposition_two_vectors f g m hfd hgd
    1 (mem_degreeLT.mpr (by rw [degree_one]; exact_mod_cast (by omega)))
    (fun i => by rw [coeff_one]; split_ifs <;> simp) _ hB0 hadj
  have hnd : ∀ p : ℤ[X], p.degree < m → p.natDegree ≤ m - 1 := fun p hp =>
    natDegree_le_iff_coeff_eq_zero.mpr fun N hN =>
      coeff_eq_zero_of_degree_lt (hp.trans_le (by exact_mod_cast (by omega : m ≤ N)))
  have form : ∀ p q : ℤ[X], p.degree < m → q.degree < m → ∀ x y : ℤ,
      homogeneous_form_eval_integral_point_heights (m + (m - 1)) (f * q + g * p) x y =
        homogeneous_form_eval_integral_point_heights m f x y * homogeneous_form_eval_integral_point_heights (m - 1) q x y +
          homogeneous_form_eval_integral_point_heights m g x y * homogeneous_form_eval_integral_point_heights (m - 1) p x y := by
    intro p q hp hq x y
    rw [div_add_x, eval_hom_mul_int _ _ _ _ hfd (hnd q hq), eval_hom_mul_int _ _ _ _ hgd (hnd p hp)]
  set R := resultant f g m m with hR
  set e := m + (m - 1) with he
  have h₁ : ∀ x y : ℤ, homogeneous_form_eval_integral_point_heights m f x y * homogeneous_form_eval_integral_point_heights (m - 1) q₁ x y +
      homogeneous_form_eval_integral_point_heights m g x y * homogeneous_form_eval_integral_point_heights (m - 1) p₁ x y = R * x ^ e := by
    intro x y
    rw [← form _ _ hp₁ hq₁, e₁, eval_hom_monomial]
  have h₂ : ∀ x y : ℤ, homogeneous_form_eval_integral_point_heights m f x y * homogeneous_form_eval_integral_point_heights (m - 1) q₂ x y +
      homogeneous_form_eval_integral_point_heights m g x y * homogeneous_form_eval_integral_point_heights (m - 1) p₂ x y = R * y ^ e := by
    intro x y
    rw [← form _ _ hp₂ hq₂, e₂, eval_hom_constant]
  set positive_dot_set : ℤ := ((m + m : ℕ) : ℤ) * ((m + m).factorial * (((m : ℤ) + 1) * H) ^ (m + m))
    with d_pow_d_pos
  have h_det_norm_lower_bound : 2 * (m : ℤ) * positive_dot_set ≤ (D : ℤ) * (H : ℤ) ^ D := by
    have eval_rename_sum_inr_eq_aeval_map : 2 * (m : ℤ) * positive_dot_set =
        ((4 * m * m * (m + m).factorial * (m + 1) ^ (m + m) : ℕ) : ℤ) *
          (H : ℤ) ^ (m + m) := by
      rw [d_pow_d_pos]
      push_cast
      rw [mul_pow]
      ring
    rw [eval_rename_sum_inr_eq_aeval_map]
    exact mul_le_mul (by exact_mod_cast (by omega)) (pow_le_pow_right₀ one_le_h (by omega))
      (by positivity) (by positivity)
  refine ⟨R, r_nonneg, ?_, fun x y => ⟨?_, ?_⟩⟩
  · refine det_bound_divisibility.trans (le_trans ?_ h_det_norm_lower_bound)
    rw [d_pow_d_pos]
    push_cast
    have : (1 : ℤ) ≤ 2 * m * (m + m) := by nlinarith
    nlinarith
  · intro hxy q integral_valued_implies_bounded_denominator norm_inv_two_rat_le_one
    have d1 : q ∣ R * x ^ e := by
      rw [← h₁]
      exact dvd_add (dvd_mul_of_dvd_left integral_valued_implies_bounded_denominator _) (dvd_mul_of_dvd_left norm_inv_two_rat_le_one _)
    have d2 : q ∣ R * y ^ e := by
      rw [← h₂]
      exact dvd_add (dvd_mul_of_dvd_left integral_valued_implies_bounded_denominator _) (dvd_mul_of_dvd_left norm_inv_two_rat_le_one _)
    obtain ⟨u, v, huv⟩ := hxy.pow (m := e) (n := e)
    have r_expression : R = u * (R * x ^ e) + v * (R * y ^ e) := by linear_combination (-R) * huv
    rw [r_expression]
    exact dvd_add (dvd_mul_of_dvd_right d1 _) (dvd_mul_of_dvd_right d2 _)
  · set M := max |x| |y| with hM
    set type_g := max |homogeneous_form_eval_integral_point_heights m f x y| |homogeneous_form_eval_integral_point_heights m g x y| with measurable_g
    have hP : ∀ p : ℤ[X], (∀ i, |p.coeff i| ≤ positive_dot_set) →
        |homogeneous_form_eval_integral_point_heights (m - 1) p x y| ≤ m * positive_dot_set * M ^ (m - 1) := by
      intro p hp
      have := eval_hom_coeff_bound (m - 1) p positive_dot_set hp x y
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ m)] at this
    have comb : ∀ P Q t : ℤ, homogeneous_form_eval_integral_point_heights m f x y * Q + homogeneous_form_eval_integral_point_heights m g x y * P = R * t →
        |P| ≤ m * positive_dot_set * M ^ (m - 1) → |Q| ≤ m * positive_dot_set * M ^ (m - 1) →
        |R| * |t| ≤ 2 * (m * positive_dot_set * M ^ (m - 1)) * type_g := by
      intro P Q t h hPb hQb
      rw [← abs_mul, ← h]
      calc _ ≤ |homogeneous_form_eval_integral_point_heights m f x y * Q| + |homogeneous_form_eval_integral_point_heights m g x y * P| := abs_add_le _ _
        _ = |homogeneous_form_eval_integral_point_heights m f x y| * |Q| + |homogeneous_form_eval_integral_point_heights m g x y| * |P| := by rw [abs_mul, abs_mul]
        _ ≤ type_g * (m * positive_dot_set * M ^ (m - 1)) + type_g * (m * positive_dot_set * M ^ (m - 1)) := by
            have g_at_base : 0 ≤ type_g := (abs_nonneg _).trans (le_max_left _ _)
            exact add_le_add (mul_le_mul (le_max_left _ _) hQb (abs_nonneg _) g_at_base)
              (mul_le_mul (le_max_right _ _) hPb (abs_nonneg _) g_at_base)
        _ = 2 * (m * positive_dot_set * M ^ (m - 1)) * type_g := by ring
    have hx := comb _ _ _ (h₁ x y) (hP _ homog_decomp_mid) (hP _ h_decomp_bound)
    have hy := comb _ _ _ (h₂ x y) (hP _ h_decomp_bound_2) (hP _ h_e2)
    rw [abs_pow] at hx hy
    have h_intro_23 : |R| * M ^ e ≤ 2 * (m * positive_dot_set * M ^ (m - 1)) * type_g := by
      rcases max_choice |x| |y| with h | h
      · rwa [show M ^ e = |x| ^ e by rw [hM, h]]
      · rwa [show M ^ e = |y| ^ e by rw [hM, h]]
    have h_min_spec : 0 ≤ type_g := (abs_nonneg _).trans (le_max_left _ _)
    have positive_dot_set_nonneg : 0 ≤ positive_dot_set := by positivity
    have v_le_bound_expr : M ^ m ≤ 2 * m * positive_dot_set * type_g := by
      have omega1_relation : 0 ≤ M := (abs_nonneg _).trans (le_max_left _ _)
      rcases omega1_relation.lt_or_eq with hMp | h_m_le_z
      · have hR1 : (1 : ℤ) ≤ |R| := Int.one_le_abs r_nonneg
        have hpos : 0 < M ^ (m - 1) := pow_pos hMp _
        have : M ^ m * M ^ (m - 1) ≤ (2 * m * positive_dot_set * type_g) * M ^ (m - 1) := by
          calc M ^ m * M ^ (m - 1) = M ^ e := by rw [he, pow_add]
            _ ≤ |R| * M ^ e := le_mul_of_one_le_left (by positivity) hR1
            _ ≤ 2 * (m * positive_dot_set * M ^ (m - 1)) * type_g := h_intro_23
            _ = (2 * m * positive_dot_set * type_g) * M ^ (m - 1) := by ring
        exact le_of_mul_le_mul_right this hpos
      · rw [← h_m_le_z, zero_pow (by omega)]
        positivity
    calc M ^ m ≤ 2 * m * positive_dot_set * type_g := v_le_bound_expr
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast h_det_norm_lower_bound) h_min_spec

theorem resultant_bound_for_coprime_solutions_integral_point_heights_2 : resultant_bound_for_coprime_solutions_integral_point_heights_3 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  exact ⟨_, fun φ H hsq hH => coprime_pair_height_bound m (by omega) _ le_rfl φ H hsq hH⟩

end valuation_height_bounds_4.Integral
