module
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Analysis.Normed.Ring.Ultra

@[expose] public section

namespace valuation_height_bounds_4

open Polynomial

section Helpers

variable {L : Type*} [CommRing L] (μ : MulRingNorm L)

private lemma nonarchimedean_sum_lt_valuation_height_bounds_5 (hna : IsNonarchimedean μ) {ι : Type*} (s : Finset ι)
    (f : ι → L) {c : ℝ} (hc : 0 < c) (h : ∀ i ∈ s, μ (f i) < c) : μ (∑ i ∈ s, f i) < c := by
  induction s using Finset.cons_induction with
  | empty => simpa using hc
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    exact (hna _ _).trans_lt (max_lt (h a (Finset.mem_cons_self a s))
      (ih fun i hi => h i (Finset.mem_cons_of_mem hi)))

private lemma nonarchimedean_sum_le_valuation_height_bounds_5 (hna : IsNonarchimedean μ) {ι : Type*} (s : Finset ι)
    (f : ι → L) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i ∈ s, μ (f i) ≤ c) : μ (∑ i ∈ s, f i) ≤ c := by
  induction s using Finset.cons_induction with
  | empty => simpa using hc
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    exact (hna _ _).trans (max_le (h a (Finset.mem_cons_self a s))
      (ih fun i hi => h i (Finset.mem_cons_of_mem hi)))

private lemma p_th_root_close_to_one (hna : IsNonarchimedean μ) {p : ℕ} (hp : p.Prime)
    (h_mu_lt_one : μ (p : L) < 1) (logHeight_nat_bound : ∀ n : ℕ, μ (n : L) ≤ 1) {w : L} (hw : μ w ≤ 1)
    (h : μ (w ^ p - 1) < 1) : μ (w - 1) < 1 := by
  set S : L := ∑ k ∈ Finset.Ioo 0 p, w ^ (k - 1) * (-1) ^ (p - k - 1) * ((p.choose k / p : ℕ) : L)
    with h_s_def_3
  have hS : μ S ≤ 1 := by
    refine nonarchimedean_sum_le_valuation_height_bounds_5 μ hna _ _ zero_le_one fun k _ => ?_
    rw [map_mul, map_mul, map_pow, map_pow, map_neg_eq_map, map_one, one_pow, mul_one]
    exact (mul_le_mul (pow_le_one₀ (apply_nonneg μ w) hw) (logHeight_nat_bound _) (apply_nonneg μ _)
      zero_le_one).trans (le_of_eq (one_mul 1))
  have key : (w - 1) ^ p = (w ^ p - 1) + ((-1) ^ p + 1) + (p : L) * w * (-1) * S := by
    rw [sub_eq_add_neg w 1, add_pow_prime_eq hp w (-1)]
    ring
  have h2 : μ ((-1 : L) ^ p + 1) < 1 := by
    rcases hp.eq_two_or_odd' with rfl | hodd
    · have : ((-1 : L) ^ 2 + 1) = ((2 : ℕ) : L) := by push_cast; ring
      rw [this]
      exact h_mu_lt_one
    · rw [hodd.neg_one_pow, neg_add_cancel, map_zero]
      exact zero_lt_one
  have h3 : μ ((p : L) * w * (-1) * S) < 1 := by
    rw [map_mul, map_mul, map_mul, map_neg_eq_map, map_one, mul_one]
    calc μ (p : L) * μ w * μ S ≤ μ (p : L) * 1 * 1 := by
          gcongr
      _ < 1 := by simpa using h_mu_lt_one
  have house_pow_le_pow_house : μ ((w - 1) ^ p) < 1 := by
    rw [key]
    exact (hna _ _).trans_lt (max_lt ((hna _ _).trans_lt (max_lt h h2)) h3)
  rwa [map_pow, pow_lt_one_iff_of_nonneg (apply_nonneg μ _) hp.ne_zero] at house_pow_le_pow_house

private lemma prime_power_root_close_to_one (hna : IsNonarchimedean μ) {p : ℕ} (hp : p.Prime)
    (h_mu_lt_one : μ (p : L) < 1) (logHeight_nat_bound : ∀ n : ℕ, μ (n : L) ≤ 1) (a : ℕ) :
    ∀ w : L, μ w ≤ 1 → μ (w ^ (p ^ a) - 1) < 1 → μ (w - 1) < 1 := by
  induction a with
  | zero => intro w _ h; simpa using h
  | succ a ih =>
    intro w hw h
    rw [pow_succ', pow_mul] at h
    have hwp : μ (w ^ p) ≤ 1 := by
      rw [map_pow]
      exact pow_le_one₀ (apply_nonneg μ w) hw
    exact p_th_root_close_to_one μ hna hp h_mu_lt_one logHeight_nat_bound hw (ih (w ^ p) hwp h)

private lemma multiset_prod_ge_one (s : Multiset ℝ) (h : ∀ x ∈ s, 1 ≤ x) : 1 ≤ s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (h a (Multiset.mem_cons_self a s))
      (ih fun x hx => h x (Multiset.mem_cons_of_mem hx))

private lemma alg_closed_approx_root_of_unity {K : Type*} [Field K] [IsAlgClosed K] (ν : MulRingNorm K)
    {m : ℕ} (hm : m ≠ 0) {z : K} (h : ν (z ^ m - 1) < 1) : ∃ ζ : K, ζ ^ m = 1 ∧ ν (z - ζ) < 1 := by
  set P : K[X] := X ^ m - C 1 with hP
  have h_nat_degree_bound : P.Monic := monic_X_pow_sub_C 1 hm
  have H_product_rule : (P.roots.map fun a => X - C a).prod = P :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq h_nat_degree_bound IsAlgClosed.card_roots_eq_natDegree
  have homogeneous_form_eval_diophantine_approximation_main_2 := congrArg (eval z) H_product_rule
  rw [eval_multiset_prod, Multiset.map_map] at homogeneous_form_eval_diophantine_approximation_main_2
  simp only [Function.comp_def, eval_sub, eval_X, eval_C, hP, eval_pow] at homogeneous_form_eval_diophantine_approximation_main_2
  have hν := congrArg ν homogeneous_form_eval_diophantine_approximation_main_2
  rw [map_multiset_prod, Multiset.map_map] at hν
  by_contra kernel_nonzero
  push Not at kernel_nonzero
  have : 1 ≤ (P.roots.map ((fun a => ν (z - a)))).prod := by
    refine multiset_prod_ge_one _ fun x hx => ?_
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
    have hr : a ^ m = 1 := by
      have := (mem_roots h_nat_degree_bound.ne_zero).1 ha
      simpa [hP, sub_eq_zero] using this
    exact kernel_nonzero a hr
  simp only [Function.comp_def] at hν
  linarith

end Helpers

section short_element_data

variable (K : Type*) [NormedField K] [IsUltrametricDist K]

private def unit_ball_subring_valuation_height_bounds_5 : Subring K where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    change ‖a * b‖ ≤ 1
    rw [norm_mul]
    exact (mul_le_mul ha hb (norm_nonneg b) zero_le_one).trans (le_of_eq (one_mul 1))
  one_mem' := by simp
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

private def valuation_ideal_valuation_height_bounds_5_3 : Ideal (unit_ball_subring_valuation_height_bounds_5 K) where
  carrier := {x | ‖(x : K)‖ < 1}
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max (a : K) b).trans_lt (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' c x hx := by
    change ‖((c * x : unit_ball_subring_valuation_height_bounds_5 K) : K)‖ < 1
    change ‖(x : K)‖ < 1 at hx
    rw [Subring.coe_mul, norm_mul]
    calc ‖(c : K)‖ * ‖(x : K)‖ ≤ 1 * ‖(x : K)‖ := by gcongr; exact c.2
      _ < 1 := by simpa using hx

private instance valuation_ideal_is_prime_valuation_height_bounds_5 : (valuation_ideal_valuation_height_bounds_5_3 K).IsPrime where
  ne_top' := by
    rw [Ideal.ne_top_iff_one]
    change ¬ ‖((1 : unit_ball_subring_valuation_height_bounds_5 K) : K)‖ < 1
    simp
  mem_or_mem' {x y} hxy := by
    change ‖((x * y : unit_ball_subring_valuation_height_bounds_5 K) : K)‖ < 1 at hxy
    change ‖(x : K)‖ < 1 ∨ ‖(y : K)‖ < 1
    by_contra kernel_nonzero
    push Not at kernel_nonzero
    have hx : ‖(x : K)‖ = 1 := le_antisymm x.2 kernel_nonzero.1
    have hy : ‖(y : K)‖ = 1 := le_antisymm y.2 kernel_nonzero.2
    rw [Subring.coe_mul, norm_mul, hx, hy, mul_one] at hxy
    exact lt_irrefl _ hxy

private lemma valuation_ring_quotient_finite {q : ℕ} (hq : 1 < q)
    (h_coeff_product : ∀ x : K, ‖x‖ ≤ 1 → ‖x ^ q - x‖ < 1) : Finite (unit_ball_subring_valuation_height_bounds_5 K ⧸ valuation_ideal_valuation_height_bounds_5_3 K) := by
  classical
  set Q := unit_ball_subring_valuation_height_bounds_5 K ⧸ valuation_ideal_valuation_height_bounds_5_3 K
  set P : Q[X] := X ^ q - X with hP
  have hP0 : P ≠ 0 := by
    intro h
    have := congrArg (fun f => coeff f q) h
    simp [hP, coeff_X, hq.ne] at this
  refine Set.finite_univ_iff.1 ((P.roots.toFinset.finite_toSet).subset fun r _ => ?_)
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
  rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP0, IsRoot, hP, eval_sub, eval_pow,
    eval_X, ← map_pow, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  change ‖((x ^ q - x : unit_ball_subring_valuation_height_bounds_5 K) : K)‖ < 1
  simpa using h_coeff_product x x.2

end short_element_data

section Main

variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]

private lemma spectral_norm_power_difference {q : ℕ} (hq : 1 < q)
    (h_coeff_product : ∀ x : K, ‖x‖ ≤ 1 → ‖x ^ q - x‖ < 1) {z : AlgebraicClosure K}
    (hz : spectralNorm K (AlgebraicClosure K) z ≤ 1) :
    ∃ i j : ℕ, i < j ∧ spectralNorm K (AlgebraicClosure K) (z ^ j - z ^ i) < 1 := by
  set μ : MulRingNorm (AlgebraicClosure K) :=
    (spectralMulAlgNorm K (AlgebraicClosure K)).toMulRingNorm
  have hμ : ∀ y, μ y = spectralNorm K (AlgebraicClosure K) y := fun _ => rfl
  have hna : IsNonarchimedean μ := isNonarchimedean_spectralNorm
  have := valuation_ring_quotient_finite K hq h_coeff_product
  set O := unit_ball_subring_valuation_height_bounds_5 K
  set I := valuation_ideal_valuation_height_bounds_5_3 K
  have hint : IsIntegral K z := Algebra.IsIntegral.isIntegral z
  set f := minpoly K z
  have hf : ∀ n, ‖f.coeff n‖ ≤ 1 := (spectralValue_le_one_iff (minpoly.monic hint)).1 hz
  have h_lift_bound : (↑f.coeffs : Set K) ⊆ O := by
    intro c hc
    obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.1 hc
    exact hf n
  set F := f.toSubring O h_lift_bound
  have h_measurable : F.Monic := (monic_toSubring f O h_lift_bound).2 (minpoly.monic hint)
  have spectrum_map_composition_2 : F ≠ 1 := by
    intro h
    have is_unit_preserved_under_ring_map : F.map O.subtype = f := map_toSubring f O h_lift_bound
    have hf1 : f = 1 := by rw [← is_unit_preserved_under_ring_map, h, Polynomial.map_one]
    exact minpoly.ne_one K z hf1
  set φ : O →+* AlgebraicClosure K := (algebraMap K (AlgebraicClosure K)).comp O.subtype
  have h_normalized_ratio : F.eval₂ φ z = 0 := by
    rw [← eval₂_map, map_toSubring, ← aeval_def]
    exact minpoly.aeval K z
  set n := F.natDegree
  set R : ℕ → O[X] := fun j => (X ^ j : O[X]) %ₘ F
  have hR : ∀ j, z ^ j = ∑ i ∈ Finset.range n, φ ((R j).coeff i) * z ^ i := by
    intro j
    calc z ^ j = (X ^ j : O[X]).eval₂ φ z := by simp
      _ = (R j + F * ((X ^ j : O[X]) /ₘ F)).eval₂ φ z := by rw [modByMonic_add_div]
      _ = (R j).eval₂ φ z := by rw [eval₂_add, eval₂_mul, h_normalized_ratio, zero_mul, add_zero]
      _ = _ := eval₂_eq_sum_range' φ (natDegree_modByMonic_lt _ h_measurable spectrum_map_composition_2) z
  set c : ℕ → Fin n → O ⧸ I := fun j i => Ideal.Quotient.mk I ((R j).coeff i)
  have key : ∀ a b, c a = c b → μ (z ^ a - z ^ b) < 1 := by
    intro a b hab
    rw [hR a, hR b, ← Finset.sum_sub_distrib]
    refine nonarchimedean_sum_lt_valuation_height_bounds_5 μ hna _ _ zero_lt_one fun i hi => ?_
    have hmem : (R a).coeff i - (R b).coeff i ∈ I :=
      Ideal.Quotient.eq.1 (congrFun hab ⟨i, Finset.mem_range.1 hi⟩)
    rw [← sub_mul, ← map_sub, map_mul, map_pow]
    have hφ : μ (φ ((R a).coeff i - (R b).coeff i)) =
        ‖(((R a).coeff i - (R b).coeff i : O) : K)‖ :=
      spectralNorm_extends _
    rw [hφ]
    calc ‖(((R a).coeff i - (R b).coeff i : O) : K)‖ * μ z ^ i
        ≤ ‖(((R a).coeff i - (R b).coeff i : O) : K)‖ * 1 := by
          gcongr
          exact pow_le_one₀ (apply_nonneg μ z) hz
      _ < 1 := by rw [mul_one]; exact hmem
  obtain ⟨a, b, kernel_nonzero, hab⟩ := Finite.exists_ne_map_eq_of_infinite c
  rcases lt_or_gt_of_ne kernel_nonzero with h | h
  · refine ⟨a, b, h, ?_⟩
    rw [← hμ, map_sub_rev]
    exact key a b hab
  · exact ⟨b, a, h, key a b hab⟩

end Main

section Primes

variable {K : Type*} [NormedField K]

private lemma exists_prime_with_small_norm {n : ℕ} (hn : n ≠ 0) (h : ‖(n : K)‖ < 1) :
    ∃ p : ℕ, p.Prime ∧ ‖(p : K)‖ < 1 := by
  induction n using Nat.recOnMul with
  | zero => exact absurd rfl hn
  | one => simp at h
  | prime p hp => exact ⟨p, hp, h⟩
  | mul a b iha ihb =>
    rw [Nat.cast_mul, norm_mul] at h
    obtain ⟨ha0, corollary_Q⟩ := mul_ne_zero_iff.1 hn
    by_cases ha : ‖(a : K)‖ < 1
    · exact iha ha0 ha
    · push Not at ha
      exact ihb corollary_Q (lt_of_le_of_lt (le_mul_of_one_le_left (norm_nonneg _) ha) h)

private lemma prime_not_dvd_implies_unit_norm [IsUltrametricDist K] {p m : ℕ} (hp : p.Prime) (hp_w : ‖(p : K)‖ < 1)
    (hm : ¬ p ∣ m) : ‖(m : K)‖ = 1 := by
  have hcop : Nat.gcd p m = 1 := (Nat.Prime.coprime_iff_not_dvd hp).2 hm
  have hz : ((Nat.gcd p m : ℕ) : ℤ) = p * Nat.gcdA p m + m * Nat.gcdB p m := Nat.gcd_eq_gcd_ab p m
  rw [hcop] at hz
  have hK : (1 : K) = (p : K) * (Nat.gcdA p m : K) + (m : K) * (Nat.gcdB p m : K) := by
    have := congrArg (fun t : ℤ => (t : K)) hz
    push_cast at this
    exact this
  have h1 : (1 : ℝ) ≤ max ‖(p : K) * (Nat.gcdA p m : K)‖ ‖(m : K) * (Nat.gcdB p m : K)‖ := by
    rw [← norm_one (α := K)]
    conv_lhs => rw [hK]
    exact IsUltrametricDist.norm_add_le_max _ _
  have hpa : ‖(p : K) * (Nat.gcdA p m : K)‖ < 1 := by
    rw [norm_mul]
    calc ‖(p : K)‖ * ‖(Nat.gcdA p m : K)‖ ≤ ‖(p : K)‖ * 1 := by
          gcongr
          exact IsUltrametricDist.norm_intCast_le_one K _
      _ < 1 := by rwa [mul_one]
  have hmb : 1 ≤ ‖(m : K) * (Nat.gcdB p m : K)‖ := by
    rcases le_max_iff.1 h1 with h | h
    · exact absurd h (not_le.2 hpa)
    · exact h
  refine le_antisymm (IsUltrametricDist.norm_natCast_le_one K m) ?_
  rw [norm_mul] at hmb
  exact hmb.trans
    (mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one K _))

end Primes

theorem spectral_norm_dichotomy {K : Type} [NontriviallyNormedField K] [CompleteSpace K]
    [IsUltrametricDist K] {q : ℕ} (hq : 1 < q) (h_coeff_product : ∀ x : K, ‖x‖ ≤ 1 → ‖x ^ q - x‖ < 1)
    {z : AlgebraicClosure K} (hz : spectralNorm K (AlgebraicClosure K) z ≤ 1) :
    spectralNorm K (AlgebraicClosure K) z < 1 ∨ ∃ (m : ℕ) (ζ : AlgebraicClosure K),
      ‖(m : K)‖ = 1 ∧ ζ ^ m = 1 ∧ spectralNorm K (AlgebraicClosure K) (z - ζ) < 1 := by
  set μ : MulRingNorm (AlgebraicClosure K) :=
    (spectralMulAlgNorm K (AlgebraicClosure K)).toMulRingNorm
  have hμ : ∀ y, μ y = spectralNorm K (AlgebraicClosure K) y := fun _ => rfl
  have hna : IsNonarchimedean μ := isNonarchimedean_spectralNorm
  have group_morphism_eq_of_hom_eq : ∀ k : K, μ (algebraMap K (AlgebraicClosure K) k) = ‖k‖ := fun k => spectralNorm_extends k
  have logHeight_nat_bound : ∀ n : ℕ, μ (n : AlgebraicClosure K) ≤ 1 := fun n => by
    rw [← map_natCast (algebraMap K (AlgebraicClosure K)) n, group_morphism_eq_of_hom_eq]
    exact IsUltrametricDist.norm_natCast_le_one K n
  rcases hz.lt_or_eq with hlt | heq
  · exact Or.inl hlt
  right
  have coordinate_satisfies_H : μ z = 1 := heq
  obtain ⟨i, j, hij, h_diff⟩ := spectral_norm_power_difference hq h_coeff_product hz
  have hd : μ (z ^ (j - i) - 1) < 1 := by
    have : z ^ j - z ^ i = z ^ i * (z ^ (j - i) - 1) := by
      rw [mul_sub, ← pow_add, Nat.add_sub_cancel' hij.le, mul_one]
    rw [← hμ, this, map_mul, map_pow, coordinate_satisfies_H, one_pow, one_mul] at h_diff
    exact h_diff
  have h4 : 4 ≤ 2 ^ q := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) hq
  have hN : ‖((2 ^ q - 2 : ℕ) : K)‖ < 1 := by
    have h2 : ‖(2 : K)‖ ≤ 1 := by
      simpa using IsUltrametricDist.norm_natCast_le_one K 2
    have := h_coeff_product 2 h2
    rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_ofNat]
    exact this
  obtain ⟨p, hp, hp_w⟩ := exists_prime_with_small_norm (K := K) (by omega) hN
  have h_mu_lt_one : μ (p : AlgebraicClosure K) < 1 := by
    rw [← map_natCast (algebraMap K (AlgebraicClosure K)) p, group_morphism_eq_of_hom_eq]
    exact hp_w
  obtain ⟨a, m, pm_intertwining, hdm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := j - i) (by omega) p hp.ne_one
  have hm0 : m ≠ 0 := by
    rintro rfl
    omega
  have hw : μ ((z ^ m) ^ (p ^ a) - 1) < 1 := by
    rw [← pow_mul, mul_comm, ← hdm]
    exact hd
  have h_bound_41 : μ (z ^ m) ≤ 1 := by rw [map_pow, coordinate_satisfies_H, one_pow]
  have obtain_decomp := prime_power_root_close_to_one μ hna hp h_mu_lt_one logHeight_nat_bound a (z ^ m) h_bound_41 hw
  obtain ⟨ζ, hζ, box_extension_bound⟩ := alg_closed_approx_root_of_unity μ hm0 obtain_decomp
  exact ⟨m, ζ, prime_not_dvd_implies_unit_norm hp hp_w pm_intertwining, hζ, box_extension_bound⟩

end valuation_height_bounds_4
