import Mathlib
import Proofs.derivation_extension_norms

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.G.multivariate_univariate_encoding

open Polynomial

theorem base_b_digit_representation_unique_multivariate_univariate_encoding (b : ℕ) : ∀ (k : ℕ) (a c : Fin k → ℕ), (∀ i, a i < b) → (∀ i, c i < b) →
    ∑ i, a i * b ^ (i : ℕ) = ∑ i, c i * b ^ (i : ℕ) → a = c := by
  intro k
  induction k with
  | zero => intro a c _ _ _; funext i; exact i.elim0
  | succ k ih =>
    intro a c ha hc h
    have hb : 0 < b := lt_of_le_of_lt (Nat.zero_le _) (ha 0)
    have key : ∀ (d : Fin (k + 1) → ℕ),
        ∑ i, d i * b ^ (i : ℕ) = d 0 + b * ∑ i : Fin k, d i.succ * b ^ (i : ℕ) := by
      intro d
      rw [Fin.sum_univ_succ, Finset.mul_sum]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
      congr 1
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [key a, key c] at h
    have h0 : a 0 = c 0 := by
      have h' := congrArg (· % b) h
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ha 0), Nat.mod_eq_of_lt (hc 0)] at h'
      exact h'
    have h1 : ∑ i : Fin k, a i.succ * b ^ (i : ℕ) = ∑ i : Fin k, c i.succ * b ^ (i : ℕ) := by
      rw [h0] at h
      exact Nat.eq_of_mul_eq_mul_left hb (Nat.add_left_cancel h)
    have ht := ih (fun i => a i.succ) (fun i => c i.succ) (fun i => ha _) (fun i => hc _) h1
    funext i
    exact Fin.cases h0 (fun j => congrFun ht j) i

noncomputable def eval_mv_to_univariate_exponent (n : ℕ) (m : Fin 11 →₀ ℕ) : ℕ := ∑ i : Fin 11, m i * (n + 1) ^ (i : ℕ)

noncomputable def kron_id (n : ℕ) : MvPolynomial (Fin 11) ℤ →+* ℤ[X] :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i => X ^ ((n + 1) ^ (i : ℕ)))

theorem mv_to_univariate_monomial (n : ℕ) (m : Fin 11 →₀ ℕ) (a : ℤ) :
    kron_id n (MvPolynomial.monomial m a) = Polynomial.monomial (eval_mv_to_univariate_exponent n m) a := by
  simp only [kron_id, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial]
  rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp only [← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum]
  have hs : ∑ i : Fin 11, (n + 1) ^ (i : ℕ) * m i = eval_mv_to_univariate_exponent n m :=
    Finset.sum_congr rfl (fun i _ => by ring)
  rw [hs, Polynomial.C_mul_X_pow_eq_monomial]

theorem mv_to_univariate_coeff_formula_multivariate_univariate_encoding (n : ℕ) (f : MvPolynomial (Fin 11) ℤ) (k : ℕ) :
    (kron_id n f).coeff k = ∑ m ∈ f.support, if eval_mv_to_univariate_exponent n m = k then f.coeff m else 0 := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [mv_to_univariate_monomial, Polynomial.coeff_monomial]

theorem support_degree_sum_bound {n : ℕ} {f : MvPolynomial (Fin 11) ℤ} (hf : f.totalDegree ≤ n)
    {m : Fin 11 →₀ ℕ} (hm : m ∈ f.support) : ∑ i, m i ≤ n := by
  have h1 := MvPolynomial.le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
  omega

theorem support_lower_bound {n : ℕ} {f : MvPolynomial (Fin 11) ℤ} (hf : f.totalDegree ≤ n)
    {m : Fin 11 →₀ ℕ} (hm : m ∈ f.support) (i : Fin 11) : m i ≤ n := by
  have h1 := support_degree_sum_bound hf hm
  have h2 : m i ≤ ∑ j, m j :=
    Finset.single_le_sum (f := fun j => m j) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

theorem eval_exponent_bounded_by_pow {n : ℕ} {m : Fin 11 →₀ ℕ} (hm : ∑ i, m i ≤ n) : eval_mv_to_univariate_exponent n m < (n + 1) ^ 11 := by
  have h : eval_mv_to_univariate_exponent n m ≤ (∑ i, m i) * (n + 1) ^ 10 := by
    unfold eval_mv_to_univariate_exponent
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by omega) (by have := i.isLt; omega)))
  calc eval_mv_to_univariate_exponent n m ≤ (∑ i, m i) * (n + 1) ^ 10 := h
    _ ≤ n * (n + 1) ^ 10 := Nat.mul_le_mul_right _ hm
    _ < (n + 1) * (n + 1) ^ 10 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    _ = (n + 1) ^ 11 := by ring

theorem eval_exponent_injective {n : ℕ} {m m' : Fin 11 →₀ ℕ} (hm : ∀ i, m i ≤ n) (hm' : ∀ i, m' i ≤ n)
    (h : eval_mv_to_univariate_exponent n m = eval_mv_to_univariate_exponent n m') : m = m' := by
  have ht := base_b_digit_representation_unique_multivariate_univariate_encoding (n + 1) 11 (fun i => m i) (fun i => m' i)
    (fun i => Nat.lt_succ_of_le (hm i)) (fun i => Nat.lt_succ_of_le (hm' i)) h
  ext i
  exact congrFun ht i

theorem mv_to_univariate_coeff_at_encoded_degree {n : ℕ} {f : MvPolynomial (Fin 11) ℤ} (hf : f.totalDegree ≤ n)
    (m : Fin 11 →₀ ℕ) (hm : m ∈ f.support) : (kron_id n f).coeff (eval_mv_to_univariate_exponent n m) = f.coeff m := by
  rw [mv_to_univariate_coeff_formula_multivariate_univariate_encoding, Finset.sum_eq_single m]
  · simp
  · intro m' hm' kernel_nonzero
    rw [if_neg]
    intro h
    exact kernel_nonzero (eval_exponent_injective (support_lower_bound hf hm') (support_lower_bound hf hm) h)
  · intro h
    exact absurd hm h

theorem mv_to_univariate_nat_degree_bound {n : ℕ} {f : MvPolynomial (Fin 11) ℤ} (hf : f.totalDegree ≤ n) :
    (kron_id n f).natDegree < (n + 1) ^ 11 := by
  have hD : 0 < (n + 1) ^ 11 := by positivity
  have h : (kron_id n f).natDegree ≤ (n + 1) ^ 11 - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [mv_to_univariate_coeff_formula_multivariate_univariate_encoding]
    refine Finset.sum_eq_zero (fun m hm => ?_)
    have hl := eval_exponent_bounded_by_pow (support_degree_sum_bound hf hm)
    rw [if_neg (by omega)]
  omega

theorem mv_polynomial_coefficient_sum_bound {n : ℕ} {f : MvPolynomial (Fin 11) ℤ} (hf : f.totalDegree ≤ n) :
    ∑ k ∈ Finset.range ((n + 1) ^ 11), ((kron_id n f).coeff k).natAbs ≤ elliptic_torsion_conjecture.G.mv_polynomial_l1_norm_height_bounds_and_derivations f := by
  unfold elliptic_torsion_conjecture.G.mv_polynomial_l1_norm_height_bounds_and_derivations
  calc ∑ k ∈ Finset.range ((n + 1) ^ 11), ((kron_id n f).coeff k).natAbs
      ≤ ∑ k ∈ Finset.range ((n + 1) ^ 11),
          ∑ m ∈ f.support, (if eval_mv_to_univariate_exponent n m = k then f.coeff m else 0).natAbs := by
        refine Finset.sum_le_sum (fun k _ => ?_)
        rw [mv_to_univariate_coeff_formula_multivariate_univariate_encoding]
        exact Int.natAbs_sum_le _ _
    _ = ∑ m ∈ f.support, ∑ k ∈ Finset.range ((n + 1) ^ 11),
          (if eval_mv_to_univariate_exponent n m = k then f.coeff m else 0).natAbs := Finset.sum_comm
    _ = ∑ m ∈ f.support, (f.coeff m).natAbs := by
        refine Finset.sum_congr rfl (fun m hm => ?_)
        have hlt := eval_exponent_bounded_by_pow (support_degree_sum_bound hf hm)
        rw [Finset.sum_eq_single (eval_mv_to_univariate_exponent n m)]
        · simp
        · intro k _ hk
          rw [if_neg (Ne.symm hk)]
          rfl
        · intro h
          exact absurd (Finset.mem_range.2 hlt) h

theorem mv_poly_coeff_sum_bound {n : ℕ} {f : MvPolynomial (Fin 11) ℤ} (hf : f.totalDegree ≤ n) :
    elliptic_torsion_conjecture.G.mv_polynomial_l1_norm_height_bounds_and_derivations f ≤ ∑ k ∈ Finset.range ((n + 1) ^ 11), ((kron_id n f).coeff k).natAbs := by
  unfold elliptic_torsion_conjecture.G.mv_polynomial_l1_norm_height_bounds_and_derivations
  have hinj : Set.InjOn (eval_mv_to_univariate_exponent n) (f.support : Set (Fin 11 →₀ ℕ)) := by
    intro m hm m' hm' h
    exact eval_exponent_injective (support_lower_bound hf (Finset.mem_coe.1 hm))
      (support_lower_bound hf (Finset.mem_coe.1 hm')) h
  have e1 : ∑ m ∈ f.support, (f.coeff m).natAbs =
      ∑ m ∈ f.support, ((kron_id n f).coeff (eval_mv_to_univariate_exponent n m)).natAbs := by
    refine Finset.sum_congr rfl (fun m hm => ?_)
    rw [mv_to_univariate_coeff_at_encoded_degree hf m hm]
  have e2 : ∑ m ∈ f.support, ((kron_id n f).coeff (eval_mv_to_univariate_exponent n m)).natAbs =
      ∑ k ∈ f.support.image (eval_mv_to_univariate_exponent n), ((kron_id n f).coeff k).natAbs := by
    rw [Finset.sum_image hinj]
  have hsub : f.support.image (eval_mv_to_univariate_exponent n) ⊆ Finset.range ((n + 1) ^ 11) := by
    intro k hk
    obtain ⟨m, hm, main_conjunction_third_group_holds⟩ := Finset.mem_image.1 hk
    rw [← main_conjunction_third_group_holds]
    exact Finset.mem_range.2 (eval_exponent_bounded_by_pow (support_degree_sum_bound hf hm))
  rw [e1, e2]
  exact Finset.sum_le_sum_of_subset hsub

theorem divisor_coeff_sum_bound_multivariate_univariate_encoding (D : ℕ) (g f : ℤ[X]) (hf : f ≠ 0) (hgf : g ∣ f) (hg : g.natDegree < D)
    (nat_degree_eq_d : f.natDegree < D) :
    ∑ k ∈ Finset.range D, (g.coeff k).natAbs ≤
      2 ^ g.natDegree * ∑ k ∈ Finset.range D, (f.coeff k).natAbs := by
  obtain ⟨h, rfl⟩ := hgf
  have hh : h ≠ 0 := by
    rintro rfl
    simp at hf
  have hM : 1 ≤ (h.map (Int.castRingHom ℂ)).mahlerMeasure :=
    Polynomial.one_le_mahlerMeasure_of_ne_zero hh
  have total_coeff_degree : (g.map (Int.castRingHom ℂ)).natDegree = g.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _) g
  have h_deg : ∀ k, ((g.coeff k).natAbs : ℝ) ≤
      (g.natDegree.choose k : ℝ) * ((g * h).map (Int.castRingHom ℂ)).mahlerMeasure := by
    intro k
    have h1 := Polynomial.norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure k
      (g.map (Int.castRingHom ℂ)) (h.map (Int.castRingHom ℂ)) hM
    rw [← Polynomial.map_mul, total_coeff_degree, Polynomial.coeff_map] at h1
    simpa [Nat.cast_natAbs] using h1
  have place_log_norm_bound : ((g * h).map (Int.castRingHom ℂ)).mahlerMeasure ≤
      ∑ k ∈ Finset.range D, (((g * h).coeff k).natAbs : ℝ) := by
    have h1 := Polynomial.mahlerMeasure_le_sum_norm_coeff ((g * h).map (Int.castRingHom ℂ))
    rw [Polynomial.sum_over_range' _ (fun _ => norm_zero) D
      (lt_of_le_of_lt (Polynomial.natDegree_map_le) nat_degree_eq_d)] at h1
    refine h1.trans (le_of_eq (Finset.sum_congr rfl (fun x _ => ?_)))
    rw [Polynomial.coeff_map]
    simp [Nat.cast_natAbs]
  have h_sum_choose : ∑ k ∈ Finset.range D, (g.natDegree.choose k : ℝ) = 2 ^ g.natDegree := by
    have h1 : ∑ k ∈ Finset.range D, g.natDegree.choose k = 2 ^ g.natDegree := by
      rw [← Nat.sum_range_choose]
      symm
      apply Finset.sum_subset
      · intro k hk
        simp only [Finset.mem_range] at hk ⊢
        omega
      · intro k _ hk
        simp only [Finset.mem_range] at hk
        exact Nat.choose_eq_zero_of_lt (by omega)
    exact_mod_cast h1
  have hR : (∑ k ∈ Finset.range D, ((g.coeff k).natAbs : ℝ)) ≤
      2 ^ g.natDegree * ∑ k ∈ Finset.range D, (((g * h).coeff k).natAbs : ℝ) := by
    calc (∑ k ∈ Finset.range D, ((g.coeff k).natAbs : ℝ))
        ≤ ∑ k ∈ Finset.range D,
            (g.natDegree.choose k : ℝ) * ((g * h).map (Int.castRingHom ℂ)).mahlerMeasure :=
          Finset.sum_le_sum (fun k _ => h_deg k)
      _ = 2 ^ g.natDegree * ((g * h).map (Int.castRingHom ℂ)).mahlerMeasure := by
          rw [← Finset.sum_mul, h_sum_choose]
      _ ≤ _ := by gcongr
  exact_mod_cast hR

end elliptic_torsion_conjecture.G.multivariate_univariate_encoding

namespace elliptic_torsion_conjecture.G

open elliptic_torsion_conjecture.G.multivariate_univariate_encoding in
theorem divisor_coefficient_bound_height_bounds_and_derivations_2 : elliptic_torsion_conjecture.G.flatten_integrality_preservation := by
  intro n P χ hχ hP total_coeff_degree
  obtain ⟨Q, hQ⟩ := hP
  have hP0 : P ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hQ
    exact hχ hQ
  have h_log_height_nonneg_2 : Q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hQ
    exact hχ hQ
  have hPdeg : P.totalDegree ≤ n := by
    have h1 := MvPolynomial.totalDegree_mul_of_isDomain hP0 h_log_height_nonneg_2
    rw [← hQ] at h1
    omega
  have h_kron_id_ne_zero : kron_id n χ ≠ 0 := by
    intro h0
    have kernel_nonzero : χ.support.Nonempty :=
      Finset.nonempty_iff_ne_empty.2 (fun h => hχ (MvPolynomial.support_eq_empty.1 h))
    obtain ⟨m, hm⟩ := kernel_nonzero
    have h1 := mv_to_univariate_coeff_at_encoded_degree total_coeff_degree m hm
    rw [h0, Polynomial.coeff_zero] at h1
    exact (MvPolynomial.mem_support_iff.1 hm) h1.symm
  have hdvd : kron_id n P ∣ kron_id n χ := by
    rw [hQ]
    exact ⟨kron_id n Q, map_mul _ _ _⟩
  have hu := divisor_coeff_sum_bound_multivariate_univariate_encoding _ (kron_id n P) (kron_id n χ) h_kron_id_ne_zero hdvd (mv_to_univariate_nat_degree_bound hPdeg)
    (mv_to_univariate_nat_degree_bound total_coeff_degree)
  calc mv_polynomial_l1_norm_height_bounds_and_derivations P ≤ _ := mv_poly_coeff_sum_bound hPdeg
    _ ≤ _ := hu
    _ ≤ 2 ^ ((n + 1) ^ 11) * mv_polynomial_l1_norm_height_bounds_and_derivations χ :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (mv_to_univariate_nat_degree_bound hPdeg).le)
          (mv_polynomial_coefficient_sum_bound total_coeff_degree)

end elliptic_torsion_conjecture.G
