module
public import Proofs.algebraic_independence_bounding

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.size_bound_class
open MvPolynomial

private lemma total_degree_of_power_bounded_complexity_framework_3 {σ : Type} {q : MvPolynomial σ ℤ} (hq : q ≠ 0) (n : ℕ) :
    (q ^ n).totalDegree = n * q.totalDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, totalDegree_mul_of_isDomain (pow_ne_zero _ hq) hq, ih]
    ring

private lemma monic_eval_root_degree_bound {σ : Type} {g : ℕ} {W : Polynomial (MvPolynomial σ ℤ)}
    {q : MvPolynomial σ ℤ} (hW : W.Monic) (hc : ∀ k, (W.coeff k).totalDegree ≤ g) (h : W.eval q = 0) :
    q.totalDegree ≤ g := by
  by_contra hd
  push Not at hd
  have hq : q ≠ 0 := by
    rintro rfl
    simp at hd
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hW.coeff_natDegree, one_mul] at h
  obtain ⟨m, hm⟩ : ∃ m, W.natDegree = m + 1 := by
    rcases hn : W.natDegree with _ | m
    · rw [hn] at h
      simp at h
    · exact ⟨m, rfl⟩
  rw [hm] at h
  have hS : (∑ i ∈ Finset.range (m + 1), W.coeff i * q ^ i).totalDegree ≤ g + m * q.totalDegree := by
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
    have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    calc (W.coeff i * q ^ i).totalDegree ≤ (W.coeff i).totalDegree + (q ^ i).totalDegree := totalDegree_mul _ _
      _ ≤ g + m * q.totalDegree := by
        rw [total_degree_of_power_bounded_complexity_framework_3 hq]
        exact add_le_add (hc i) (Nat.mul_le_mul_right _ hi')
  have heq := congrArg totalDegree (eq_neg_of_add_eq_zero_right h)
  rw [totalDegree_neg, total_degree_of_power_bounded_complexity_framework_3 hq] at heq
  rw [← heq] at hS
  nlinarith

private lemma complex_root_monic_bound {P : Polynomial ℂ} (hP : P.Monic) {x : ℂ} (hx : P.eval x = 0) :
    ‖x‖ ≤ 1 + ∑ i ∈ Finset.range P.natDegree, ‖P.coeff i‖ := by
  have hS : 0 ≤ ∑ i ∈ Finset.range P.natDegree, ‖P.coeff i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  by_cases h1 : ‖x‖ ≤ 1
  · linarith
  push Not at h1
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hP.coeff_natDegree, one_mul] at hx
  obtain ⟨m, hm⟩ : ∃ m, P.natDegree = m + 1 := by
    rcases hn : P.natDegree with _ | m
    · rw [hn] at hx
      simp at hx
    · exact ⟨m, rfl⟩
  rw [hm] at hx hS ⊢
  have hle : ‖x‖ ^ (m + 1) ≤ (∑ i ∈ Finset.range (m + 1), ‖P.coeff i‖) * ‖x‖ ^ m := by
    rw [← norm_pow, eq_neg_of_add_eq_zero_right hx, norm_neg, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ h1.le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) (norm_nonneg _)
  have hpos : 0 < ‖x‖ ^ m := pow_pos (by linarith) m
  rw [pow_succ] at hle
  have : ‖x‖ ≤ ∑ i ∈ Finset.range (m + 1), ‖P.coeff i‖ :=
    le_of_mul_le_mul_left (by linarith [hle]) hpos
  linarith

private lemma unit_sphere_eval_bound {τ : Type} [Fintype τ] (P : MvPolynomial τ ℤ) {z : τ → ℂ} (hz : ∀ i, ‖z i‖ = 1) :
    ‖eval₂ (Int.castRingHom ℂ) z P‖ ≤ ∑ a ∈ P.support, ((P.coeff a).natAbs : ℝ) := by
  rw [eval₂_eq']
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  simp [norm_prod, hz]

private lemma root_of_unity_sum_bounded_complexity_framework {N : ℕ} {ω : ℂ} (hω : IsPrimitiveRoot ω N) (e : ℕ) :
    ∑ j : Fin N, ω ^ ((j : ℕ) * e) = if N ∣ e then (N : ℂ) else 0 := by
  have hs : ∑ j : Fin N, ω ^ ((j : ℕ) * e) = ∑ j ∈ Finset.range N, (ω ^ e) ^ j := by
    simp_rw [mul_comm _ e, pow_mul]
    exact Fin.sum_univ_eq_sum_range (fun j => (ω ^ e) ^ j) N
  rw [hs]
  split_ifs with h
  · rw [(hω.pow_eq_one_iff_dvd e).mpr h]
    simp
  · have h1 : ω ^ e ≠ 1 := fun h' => h ((hω.pow_eq_one_iff_dvd e).mp h')
    rw [geom_sum_eq h1, ← pow_mul, mul_comm e N, pow_mul, hω.pow_eq_one, one_pow, sub_self, zero_div]

private lemma modular_subtraction_iff {N a m : ℕ} (ha : a < N) (hm : m < N) : N ∣ a + (N - m) ↔ a = m := by
  constructor
  · rintro ⟨c, hc⟩
    rcases c with _ | _ | c
    · omega
    · omega
    · have h2 : N * (c + 1 + 1) = N * c + 2 * N := by ring
      omega
  · intro h
    subst h
    exact ⟨1, by omega⟩

private lemma coefficient_extraction_via_roots_of_unity {τ : Type} [Fintype τ] [DecidableEq τ] {N : ℕ} {ω : ℂ} (hω : IsPrimitiveRoot ω N)
    (P : MvPolynomial τ ℤ) (hP : ∀ a ∈ P.support, ∀ i, a i < N) (m : τ →₀ ℕ) (hm : ∀ i, m i < N) :
    (P.coeff m : ℂ) * (N : ℂ) ^ Fintype.card τ =
      ∑ k : τ → Fin N, eval₂ (Int.castRingHom ℂ) (fun i => ω ^ (k i : ℕ)) P * ∏ i, ω ^ ((k i : ℕ) * (N - m i)) := by
  simp_rw [eval₂_eq', Finset.sum_mul]
  rw [Finset.sum_comm]
  have key : ∀ a ∈ P.support, ∑ k : τ → Fin N, (Int.castRingHom ℂ) (P.coeff a) * (∏ i, (ω ^ (k i : ℕ)) ^ a i) *
      ∏ i, ω ^ ((k i : ℕ) * (N - m i)) = if a = m then (P.coeff a : ℂ) * (N : ℂ) ^ Fintype.card τ else 0 := by
    intro a ha
    have h1 : ∀ k : τ → Fin N, (Int.castRingHom ℂ) (P.coeff a) * (∏ i, (ω ^ (k i : ℕ)) ^ a i) *
        ∏ i, ω ^ ((k i : ℕ) * (N - m i)) = (P.coeff a : ℂ) * ∏ i, ω ^ ((k i : ℕ) * (a i + (N - m i))) := by
      intro k
      rw [mul_assoc, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← pow_mul, ← pow_add, mul_add]
    simp_rw [h1, ← Finset.mul_sum]
    rw [← Fintype.prod_sum (κ := fun _ => Fin N) (fun i (j : Fin N) => ω ^ ((j : ℕ) * (a i + (N - m i))))]
    simp_rw [root_of_unity_sum_bounded_complexity_framework hω, modular_subtraction_iff (hP a ha _) (hm _)]
    by_cases ham : a = m
    · subst ham
      simp
    · obtain ⟨i, hi⟩ : ∃ i, a i ≠ m i := by
        by_contra kernel_nonzero
        push Not at kernel_nonzero
        exact ham (Finsupp.ext kernel_nonzero)
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])]
      simp [ham]
  rw [Finset.sum_congr rfl key, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h]
    simp

private lemma coeff_natAbs_bound_monic_root {τ : Type} [Fintype τ] {g : ℕ} {W : Polynomial (MvPolynomial τ ℤ)}
    {q : MvPolynomial τ ℤ} (hW : W.Monic) (h_bound_60 : bounded_univariate_poly_of_mv g W) (hq : W.eval q = 0) (m : τ →₀ ℕ) :
    ((q.coeff m).natAbs : ℝ) ≤ 1 + g * 2 ^ g := by
  classical
  have total_coeff_degree : q.totalDegree ≤ g := monic_eval_root_degree_bound hW (fun k => (h_bound_60.2 k).1) hq
  by_cases hm : m ∈ q.support
  swap
  · rw [notMem_support_iff.mp hm]
    simp only [Int.natAbs_zero, Nat.cast_zero]
    positivity
  have hN : g + 1 ≠ 0 := by omega
  have hω := Complex.isPrimitiveRoot_exp (g + 1) hN
  set ω := Complex.exp (2 * Real.pi * Complex.I / ((g + 1 : ℕ) : ℂ))
  have exp_nilpotent_intertiner : ∀ a ∈ q.support, ∀ i, a i < g + 1 := fun a ha i =>
    Nat.lt_succ_of_le (((monomial_le_degreeOf i ha).trans (degreeOf_le_totalDegree q i)).trans total_coeff_degree)
  have house_one_le_one_house_function_and_theta_polynomials : ‖ω‖ = 1 := hω.norm'_eq_one hN
  have complex_sign_to_zmod2 : ∀ k : τ → Fin (g + 1),
      ‖eval₂ (Int.castRingHom ℂ) (fun i => ω ^ (k i : ℕ)) q‖ ≤ 1 + g * 2 ^ g := by
    intro k
    have hz : ∀ i, ‖ω ^ (k i : ℕ)‖ = 1 := fun i => by rw [norm_pow, house_one_le_one_house_function_and_theta_polynomials, one_pow]
    set φ := eval₂Hom (Int.castRingHom ℂ) (fun i => ω ^ (k i : ℕ))
    have h0 : (W.map φ).eval (φ q) = 0 := by
      rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, hq, map_zero]
    have hc := complex_root_monic_bound (hW.map φ) h0
    rw [hW.natDegree_map] at hc
    calc ‖eval₂ (Int.castRingHom ℂ) (fun i => ω ^ (k i : ℕ)) q‖ = ‖φ q‖ := rfl
      _ ≤ 1 + ∑ i ∈ Finset.range W.natDegree, ‖(W.map φ).coeff i‖ := hc
      _ ≤ 1 + ∑ i ∈ Finset.range W.natDegree, (2 : ℝ) ^ g := by
        gcongr with i hi
        rw [Polynomial.coeff_map]
        refine (unit_sphere_eval_bound _ hz).trans ?_
        exact_mod_cast (h_bound_60.2 i).2
      _ ≤ 1 + g * 2 ^ g := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        gcongr
        exact_mod_cast h_bound_60.1
  have hc := coefficient_extraction_via_roots_of_unity hω q exp_nilpotent_intertiner m (exp_nilpotent_intertiner m hm)
  have hle : ‖(q.coeff m : ℂ)‖ * ((g + 1 : ℕ) : ℝ) ^ Fintype.card τ ≤
      ((g + 1 : ℕ) : ℝ) ^ Fintype.card τ * (1 + g * 2 ^ g) := by
    calc ‖(q.coeff m : ℂ)‖ * ((g + 1 : ℕ) : ℝ) ^ Fintype.card τ
        = ‖(q.coeff m : ℂ) * ((g + 1 : ℕ) : ℂ) ^ Fintype.card τ‖ := by
          rw [norm_mul, norm_pow, Complex.norm_natCast]
      _ = ‖∑ k : τ → Fin (g + 1), eval₂ (Int.castRingHom ℂ) (fun i => ω ^ (k i : ℕ)) q *
          ∏ i, ω ^ ((k i : ℕ) * (g + 1 - m i))‖ := by rw [hc]
      _ ≤ ∑ k : τ → Fin (g + 1), ‖eval₂ (Int.castRingHom ℂ) (fun i => ω ^ (k i : ℕ)) q *
          ∏ i, ω ^ ((k i : ℕ) * (g + 1 - m i))‖ := norm_sum_le _ _
      _ ≤ ∑ _k : τ → Fin (g + 1), (1 + g * 2 ^ g : ℝ) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [norm_mul, norm_prod]
        simp only [norm_pow, house_one_le_one_house_function_and_theta_polynomials, one_pow, Finset.prod_const_one, mul_one]
        exact complex_sign_to_zmod2 k
      _ = ((g + 1 : ℕ) : ℝ) ^ Fintype.card τ * (1 + g * 2 ^ g) := by
        simp [Finset.card_univ]
        ring
  have hpos : (0 : ℝ) < ((g + 1 : ℕ) : ℝ) ^ Fintype.card τ := by positivity
  have h2 : ‖(q.coeff m : ℂ)‖ ≤ 1 + g * 2 ^ g := le_of_mul_le_mul_right (by linarith [hle]) hpos
  rw [Complex.norm_intCast] at h2
  simpa [Nat.cast_natAbs] using h2

private lemma gheight_support_bound {τ : Type} [Fintype τ] {g : ℕ} (q : MvPolynomial τ ℤ) (total_coeff_degree : q.totalDegree ≤ g) :
    q.support.card ≤ (g + 1) ^ Fintype.card τ := by
  classical
  have exp_nilpotent_intertiner : ∀ a ∈ q.support, ∀ i, a i ≤ g := fun a ha i =>
    ((monomial_le_degreeOf i ha).trans (degreeOf_le_totalDegree q i)).trans total_coeff_degree
  calc q.support.card ≤ (Finset.univ : Finset (τ → Fin (g + 1))).card := by
        refine Finset.card_le_card_of_injOn (fun a i => ⟨min (a i) g, by omega⟩)
          (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_
        intro a ha b hb hab
        ext i
        have h := congrArg (fun f : τ → Fin (g + 1) => (f i : ℕ)) hab
        simp only at h
        rw [min_eq_left (exp_nilpotent_intertiner a ha i), min_eq_left (exp_nilpotent_intertiner b hb i)] at h
        exact h
    _ = (g + 1) ^ Fintype.card τ := by simp [Finset.card_univ]

private lemma iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) : ∀ k x, x ≤ G^[k] x
  | 0, _ => le_rfl
  | k + 1, x => by
    rw [Function.iterate_succ_apply']
    refine (iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg hG k x).trans ((?_ : _ ≤ _ + 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 _)))
    omega

theorem lift_preserves_monic_poly_root_bound : lift_preserves_prop_d_bounded_complexity_framework := by
  intro G G' hG g τ _ W q hτ hW h_bound_60 hq
  have total_coeff_degree : q.totalDegree ≤ g := monic_eval_root_degree_bound hW (fun k => (h_bound_60.2 k).1) hq
  have h_thousand_le : (g + 2) ^ (g + 2) ≤ G' g := by
    refine (hG.1.2 g).trans ((iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg hG.1 98 (G g)).trans ?_)
    rw [← Function.iterate_succ_apply]
    exact hG.2 g
  have hsq : g * g + 2 * g ≤ (g + 2) ^ (g + 2) := by
    have : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  refine ⟨total_coeff_degree.trans (by nlinarith), ?_⟩
  have h_deg : ∀ a, (q.coeff a).natAbs ≤ 1 + g * 2 ^ g := fun a => by
    exact_mod_cast coeff_natAbs_bound_monic_root hW h_bound_60 hq a
  have hg2 : g + 1 ≤ 2 ^ g := Nat.lt_two_pow_self
  calc ∑ a ∈ q.support, (q.coeff a).natAbs ≤ ∑ _a ∈ q.support, (1 + g * 2 ^ g) := Finset.sum_le_sum fun a _ => h_deg a
    _ = q.support.card * (1 + g * 2 ^ g) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (2 ^ g) ^ g * (2 ^ g * 2 ^ g) := by
      gcongr
      · exact (gheight_support_bound q total_coeff_degree).trans
          ((Nat.pow_le_pow_right (by omega) hτ).trans (Nat.pow_le_pow_left hg2 g))
      · nlinarith
    _ = 2 ^ (g * g + 2 * g) := by
      rw [← pow_mul, ← pow_add, two_mul]
      ring
    _ ≤ 2 ^ G' g := Nat.pow_le_pow_right (by omega) (hsq.trans h_thousand_le)

end bounded_height_framework.V.algebraic_independence_bounding.size_bound_class
