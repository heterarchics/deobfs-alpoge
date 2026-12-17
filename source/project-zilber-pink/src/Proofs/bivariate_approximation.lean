import Mathlib
import Proofs.transcendence_submodules
import Proofs.hecke_algebraic_condition
import Proofs.complex_embedding_extension
import Proofs.elliptic_curve_j_invariant
import Proofs.schwarz_lemma_height_bound
import Proofs.sl2z_congruence_cusp
import Proofs.height_bound_elliptic_curve
import Proofs.coeff_nat_abs_sum_bounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace transcendence_degree_and_diophantine_approximation.polynomial_growth_bound_matrix_dominated_growth

open Polynomial abc_analytic_foundation elliptic_torsion_conjecture ideal_geometry_conjectures.height_diophantine_ideal_bounds ideal_geometry_conjectures.height_diophantine_ideal_bounds.schwarz_lemma_height_resultants

theorem bivariate_swap_coeff_bivariate_polynomial_approximation (p : ℂ[X][X]) (i j : ℕ) :
    ((Bivariate.swap p).coeff j).coeff i = (p.coeff i).coeff j := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial n a =>
    rw [Bivariate.swap_monomial, mul_comm, coeff_C_mul, coeff_map, coeff_monomial, mul_comm,
      coeff_C_mul, coeff_X_pow]
    by_cases h : i = n <;> simp [h, eq_comm]

theorem bivariate_swap_natDegree_bound_bivariate_polynomial_approximation {p : ℂ[X][X]} {m : ℕ} :
    (Bivariate.swap p).natDegree ≤ m ↔ ∀ i, (p.coeff i).natDegree ≤ m := by
  simp only [natDegree_le_iff_coeff_eq_zero]
  exact ⟨fun h i j hj => by rw [← bivariate_swap_coeff_bivariate_polynomial_approximation, h j hj, coeff_zero],
    fun h j hj => ext fun i => (bivariate_swap_coeff_bivariate_polynomial_approximation p i j).trans (h i j hj)⟩

theorem homogeneous_poly_delta {Φ : ℂ[X][X]} (hΦ : Φ.Monic) : ∃ (Ψ : ℂ[X][X]) (w : ℂ[X]), Ψ.Monic ∧ Ψ ∣ Φ ∧
    (∀ x y, evalEval x y Ψ = 0 ↔ evalEval x y Φ = 0) ∧ w ≠ 0 ∧
      ∀ a, w.eval a ≠ 0 → (Ψ.map (evalRingHom a)).Separable := by
  classical
  let K := FractionRing ℂ[X]
  have hi := IsFractionRing.injective ℂ[X] K
  obtain ⟨g, n, h1, h2, h3⟩ := exists_squarefree_dvd_pow_of_ne_zero (hΦ.map (algebraMap _ K)).ne_zero
  obtain ⟨Ψ, hΨ⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd K hΦ (normalize_dvd_iff.2 h2)
  have hm := monic_normalize h1.ne_zero
  rw [hm.leadingCoeff, C_1, mul_one] at hΨ
  have h_psi_prop : Ψ.Monic := monic_of_injective hi (hΨ ▸ hm)
  have d1 : Ψ ∣ Φ := (map_dvd_map _ hi h_psi_prop).1 (hΨ ▸ normalize_dvd_iff.2 h2)
  have d2 : Φ ∣ Ψ ^ n := (map_dvd_map _ hi hΦ).1 (by
    rw [Polynomial.map_pow, hΨ]
    exact h3.trans (pow_dvd_pow_of_dvd (dvd_normalize_iff.2 dvd_rfl) n))
  have hs : (Ψ.map (algebraMap _ K)).Separable := hΨ ▸ PerfectField.separable_iff_squarefree.2
    (h1.squarefree_of_dvd (normalize_dvd_iff.2 dvd_rfl))
  have hr : ∀ (S : Type) [Field S] [CharZero S] (φ : ℂ[X] →+* S),
      resultant (Ψ.map φ) (derivative (Ψ.map φ)) = φ (resultant Ψ (derivative Ψ)) := fun S _ _ φ => by
    rw [← resultant_map_map, natDegree_derivative, natDegree_derivative, h_psi_prop.natDegree_map,
      derivative_map]
  refine ⟨Ψ, resultant Ψ (derivative Ψ), h_psi_prop, d1, fun x y => ⟨fun h => ?_, fun h => ?_⟩,
    fun h => resultant_ne_zero _ _ hs (by rw [hr, h, map_zero]), fun a ha =>
      (isUnit_resultant_iff_isCoprime (h_psi_prop.map _)).1 (hr ℂ _ ▸ Ne.isUnit ha)⟩
  · obtain ⟨c, rfl⟩ := d1
    rw [evalEval_mul, h, zero_mul]
  · obtain ⟨c, hc⟩ := d2
    have := congrArg (evalEval x y) hc
    rw [evalEval_mul, h, zero_mul, evalEval_pow] at this
    exact eq_zero_of_pow_eq_zero this

theorem coeff_map_ring_hom_trivial {Ψ : ℂ[X][X]} {w : ℂ[X]} {N : ℕ} (hm : Ψ.Monic) (hw : w ≠ 0)
    (hs : ∀ a, w.eval a ≠ 0 → (Ψ.map (evalRingHom a)).Separable)
    (hz : ∀ x y, evalEval x y Ψ = 0 ↔ j_related_by_hecke N x y) (σ : ℂ →+* ℂ) (i : ℕ) :
    (Ψ.coeff i).map σ = Ψ.coeff i := by
  refine eq_of_infinite_eval_eq _ _ (((Set.infinite_range_of_injective
    (Nat.cast_injective (R := ℂ))).sdiff (finite_setOfPred_isRoot hw)).mono ?_)
  rintro _ ⟨⟨a, rfl⟩, ha⟩
  have h1 : Ψ.map (evalRingHom (a : ℂ)) = (Ψ.map (evalRingHom (a : ℂ))).map σ := by
    refine eq_of_monic_of_dvd_of_natDegree_le ((hm.map _).map σ) (hm.map _)
      ((IsAlgClosed.splits _).dvd_of_roots_le_roots ((hm.map _).map σ).ne_zero
        ((Multiset.le_iff_subset (nodup_roots (hs a ha).map)).2 fun y hy => ?_))
      (natDegree_map σ).ge
    rw [(IsAlgClosed.splits _).roots_map] at hy
    obtain ⟨z, hz', rfl⟩ := Multiset.mem_map.1 hy
    rw [root_iff_eval_eval_zero Ψ hm, hz] at hz' ⊢
    simpa using abc_analytic_foundation.G.bounded_separating_polynomial_bound σ N a z hz'
  have h2 := congrArg (·.coeff i) h1
  simp only [coeff_map, coe_evalRingHom] at h2
  rw [Set.mem_ofPred_eq, eval_natCast_map, ← h2]

theorem algebraic_coeff_height_bound : ∃ κ : ℝ, 0 ≤ κ ∧ ∀ (N : ℕ) (Ψ : ℂ[X][X]), Ψ.Monic → Ψ.natDegree ≤ N ^ 4 →
    (∀ i, (Ψ.coeff i).natDegree ≤ N ^ 4) → (∀ x y, evalEval x y Ψ = 0 → j_related_by_hecke N x y) → ∀ i j,
      IsAlgebraic ℚ ((Ψ.coeff i).coeff j) ∧ weighted_sum_sieve_parameters_and_approximation ((Ψ.coeff i).coeff j) ≤ κ * ((N ^ 4 : ℕ) + 1) ^ 6 := by
  obtain ⟨main_rank_bound, implication_chain_4, h2⟩ := main_result_44
  obtain ⟨C, hC, hl⟩ := coefficient_height_interpolation_bound_holds
  refine ⟨C * (C * (3 * main_rank_bound + 3) + 1), by positivity, fun N Ψ hm hd hd' hz i j => ?_⟩
  have hN : Real.log N ≤ (N ^ 4 : ℕ) := (Real.log_le_self (Nat.cast_nonneg _)).trans
    (Nat.cast_le.2 (Nat.le_self_pow (by norm_num) N))
  generalize N ^ 4 = m at *
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = m + 1 := ⟨_, rfl⟩
  have u1 : 1 ≤ u := hu ▸ le_add_of_nonneg_left (Nat.cast_nonneg _)
  have nonvanishing_log_representation : Real.log ((m : ℝ) + 2) ≤ u := by
    linarith [Real.log_le_sub_one_of_pos (x := (m : ℝ) + 2) (by positivity)]
  have logHeight_nat_bound : ∀ a : ℕ, a ≤ m → weighted_sum_sieve_parameters_and_approximation (a : ℂ) ≤ u := fun a ha => (height_nat_le_real_plus_one a).trans (by
    rw [hu]; exact add_le_add (Nat.cast_le.2 ha) le_rfl)
  have key : ∀ a : ℕ, a ≤ m → ∀ b : ℕ, b ≤ m →
      IsAlgebraic ℚ ((Ψ.map (evalRingHom (a : ℂ))).eval (b : ℂ)) ∧
        weighted_sum_sieve_parameters_and_approximation ((Ψ.map (evalRingHom (a : ℂ))).eval (b : ℂ)) ≤ (3 * main_rank_bound + 2) * u ^ 2 := by
    intro a ha b hb
    have hr : ∀ z ∈ (Ψ.map (evalRingHom (a : ℂ))).roots.map ((b : ℂ) - ·),
        IsAlgebraic ℚ z ∧ weighted_sum_sieve_parameters_and_approximation z ≤ (3 * main_rank_bound + 2) * u := by
      intro z hz'
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz'
      have hR := hz _ _ ((root_iff_eval_eval_zero Ψ hm _ _).1 hy)
      have hy := abc_analytic_foundation.C.zero_set_implies_algebraic_abc_hecke_algebraicity_2 N _ _ hR (isAlgebraic_natCast a)
      refine ⟨(isAlgebraic_natCast b).sub hy, ?_⟩
      have matrix_right_inverse := height_additive_bound_holds b (-y) (isAlgebraic_natCast b) hy.neg
      have matrix_left_inverse := weil_height_power_rule_holds (-y) 2 hy.neg
      rw [Even.neg_zpow (by decide), weil_height_power_rule_holds y 2 hy] at matrix_left_inverse
      norm_num at matrix_left_inverse
      have unit_shift_lemma := (h2 N _ _ hR (isAlgebraic_natCast a)).trans
        (mul_le_mul_of_nonneg_left (c := 3 * u) (by linarith [logHeight_nat_bound a ha]) implication_chain_4.le)
      rw [sub_eq_add_neg]
      linarith [logHeight_nat_bound b hb, Real.log_two_lt_d9]
    rw [(IsAlgClosed.splits _).eval_eq_prod_roots_of_monic (hm.map _)]
    refine ⟨(mem_subfield_is_algebraic _).2 (multiset_prod_mem _ fun z hz => (mem_subfield_is_algebraic _).1 (hr z hz).1),
      (height_product_le_sum_heights _ fun z hz => (hr z hz).1).trans
        ((Multiset.sum_le_card_nsmul _ ((3 * main_rank_bound + 2) * u) fun t ht => ?_).trans ?_)⟩
    · obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 ht
      exact (hr z hz).2
    · have : (((Ψ.map (evalRingHom (a : ℂ))).roots.card : ℕ) : ℝ) ≤ m :=
        Nat.cast_le.2 ((card_roots' _).trans (natDegree_map_le.trans hd))
      rw [Multiset.card_map, Multiset.card_map, nsmul_eq_mul, mul_comm, sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  obtain ⟨matrix_right_inverse, matrix_left_inverse⟩ := hl m (Ψ.coeff i) (C * (3 * main_rank_bound + 3) * u ^ 4) (hd' i) (fun a ha => by
    obtain ⟨matrix_right_inverse, matrix_left_inverse⟩ := hl m _ _ (natDegree_map_le.trans hd) (key a ha) i
    rw [coeff_map, coe_evalRingHom] at matrix_right_inverse matrix_left_inverse
    refine ⟨matrix_right_inverse, matrix_left_inverse.trans ?_⟩
    rw [← hu]
    refine (mul_le_mul_of_nonneg_left (c := (3 * main_rank_bound + 3) * u ^ 2) ?_ (by positivity)).trans_eq
      (by ring)
    linarith [le_self_pow₀ u1 two_ne_zero]) j
  refine ⟨matrix_right_inverse, matrix_left_inverse.trans ?_⟩
  rw [← hu]
  refine (mul_le_mul_of_nonneg_left (c := (C * (3 * main_rank_bound + 3) + 1) * u ^ 4) ?_
    (by positivity)).trans_eq (by ring)
  linarith [le_self_pow₀ u1 four_ne_zero]

theorem integer_coefficient_bivariate_approximation : ∃ κ : ℝ, 0 ≤ κ ∧ ∀ N : ℕ, 1 ≤ N → ∃ (a : ℕ × ℕ → ℤ) (d D : ℕ), d ≤ N ^ 4 ∧
    D ≠ 0 ∧ (∀ j ≤ N ^ 4, a (d, j) = if j = 0 then (D : ℤ) else 0) ∧
    (∀ p, ((a p).natAbs : ℝ) ≤ Real.exp (κ * ((N ^ 4 : ℕ) + 1) ^ 8)) ∧ ∀ x y : ℂ,
      ∑ p ∈ Finset.range (N ^ 4 + 1) ×ˢ Finset.range (N ^ 4 + 1), a p * x ^ p.2 * y ^ p.1 = 0 ↔
        j_related_by_hecke N x y := by
  obtain ⟨κ, hκ, hh⟩ := algebraic_coeff_height_bound
  refine ⟨2 * κ, by positivity, fun N hN => ?_⟩
  obtain ⟨m, Φ, hm, hΦ, h1, h2, h3⟩ := sl2z_congruence_cusp_polynomials.exists_bounded_monic_defining_polynomial_holds N hN
  obtain ⟨Ψ, w, hΨ, hd, hz, hw, hs⟩ := homogeneous_poly_delta hΦ
  have hz' : ∀ x y, evalEval x y Ψ = 0 ↔ j_related_by_hecke N x y := fun x y => (hz x y).trans (h3 x y)
  have d1 : Ψ.natDegree ≤ N ^ 4 := (natDegree_le_of_dvd hd hΦ.ne_zero).trans (h1.trans hm)
  have d2 : ∀ i, (Ψ.coeff i).natDegree ≤ N ^ 4 := bivariate_swap_natDegree_bound_bivariate_polynomial_approximation.1
    ((natDegree_le_of_dvd (map_dvd Bivariate.swap hd) (by simpa using hΦ.ne_zero)).trans
      (bivariate_swap_natDegree_bound_bivariate_polynomial_approximation.2 fun i => (h2 i).trans hm))
  have hc := hh N Ψ hΨ d1 d2 fun x y => (hz' x y).1
  choose r hr using fun p : ℕ × ℕ => abc_analytic_foundation.C.fixed_element_in_base_image_unconditional ℚ _ (hc p.1 p.2).1 fun σ =>
    (coeff_map _ _).symm.trans (congrArg (·.coeff p.2) (coeff_map_ring_hom_trivial hΨ hw hs hz' σ p.1))
  simp only [eq_ratCast] at hr
  generalize N ^ 4 = n at *
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (κ * (n + 1) ^ 6) := ⟨_, rfl⟩
  have A_succ2_E1 : 1 ≤ E := hE ▸ Real.one_le_exp (by positivity)
  have hb : ∀ p, ((max (r p).num.natAbs (r p).den : ℕ) : ℝ) ≤ E := fun p => by
    have := (hc p.1 p.2).2
    rw [← hr, algebraic_number_height_bounds.rational_cast_height_eq_log_height_one, Rat.logHeight₁_eq_log_max] at this
    exact hE ▸ (Real.log_le_iff_le_exp (Nat.cast_pos.2 (lt_max_of_lt_right (r p).pos))).1 this
  obtain ⟨s, hs'⟩ : ∃ s, s = Finset.range (n + 1) ×ˢ Finset.range (n + 1) := ⟨_, rfl⟩
  have ha : ∀ p ∈ s, (((r p).num * (∏ q ∈ s.erase p, (r q).den : ℕ) : ℤ) : ℂ) =
      (∏ q ∈ s, (r q).den : ℕ) * (Ψ.coeff p.1).coeff p.2 := fun p hp => by
    rw [← hr, ← Finset.prod_erase_mul _ _ hp, Nat.cast_mul, mul_assoc, Int.cast_mul,
      Int.cast_natCast, mul_comm]
    congr 1
    exact_mod_cast (Rat.den_mul_eq_num (r p)).symm
  have hD : ∏ q ∈ s, (r q).den ≠ 0 := (Finset.prod_pos fun q _ => (r q).pos).ne'
  refine ⟨fun p => (r p).num * (∏ q ∈ s.erase p, (r q).den : ℕ), Ψ.natDegree, _, d1, hD,
    fun j hj => Int.cast_injective (α := ℂ) ?_, fun p => ?_, fun x y => ?_⟩
  · rw [ha _ (by simp [hs']; omega), hΨ.coeff_natDegree, coeff_one]
    split_ifs <;> simp
  · have matrix_right_inverse : ∏ q ∈ s.erase p, ((r q).den : ℝ) ≤ E ^ ((n + 1) ^ 2) := by
      refine (Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun q _ =>
        (Nat.cast_le.2 (le_max_right _ _)).trans (hb q)).trans ?_
      rw [Finset.prod_const]
      exact pow_le_pow_right₀ A_succ2_E1 (Finset.card_erase_le.trans (by simp [hs', sq]))
    rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.cast_mul, Nat.cast_prod]
    refine (mul_le_mul (((Nat.cast_le.2 (le_max_left _ _)).trans (hb p)).trans
      (le_self_pow₀ A_succ2_E1 (n := (n + 1) ^ 2) (by positivity))) matrix_right_inverse (by positivity)
        (by positivity)).trans_eq ?_
    rw [hE, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  · rw [← hz', ← hs', Finset.sum_congr rfl fun p hp => by rw [ha p hp, mul_assoc, mul_assoc],
      ← Finset.mul_sum, mul_eq_zero, or_iff_right (Nat.cast_ne_zero.2 hD), eval_eval_map_eq,
      eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_map_le.trans d1)), hs', Finset.sum_product]
    refine Eq.congr_left (Finset.sum_congr rfl fun i _ => ?_)
    rw [coeff_map, coe_evalRingHom, eval_eq_sum_range' (Nat.lt_succ_of_le (d2 i)), Finset.sum_mul]
    simp only [mul_assoc]

theorem polynomial_approximation_existence_result : transcendence_degree_and_diophantine_approximation.pairwise_relation_polynomial := by
  obtain ⟨κ, hκ, h⟩ := integer_coefficient_bivariate_approximation
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * (κ + 1)) one_lt_two
  choose! a d D h1 h2 h3 h4 h5 using h
  let Φ : ℕ → MvPolynomial (Fin 2) ℤ := fun N =>
    ∑ p ∈ Finset.range (N ^ 4 + 1) ×ˢ Finset.range (N ^ 4 + 1),
      MvPolynomial.monomial (Finsupp.single 0 p.2 + Finsupp.single 1 p.1) (a N p)
  have hΦ : ∀ (E : Type) [Field E] (N : ℕ) (u v : E), MvPolynomial.aeval ![u, v] (Φ N) =
      ∑ p ∈ Finset.range (N ^ 4 + 1) ×ˢ Finset.range (N ^ 4 + 1), a N p * u ^ p.2 * v ^ p.1 := by
    intro E _ N u v
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp)]
    simp [Fin.prod_univ_two, mul_assoc]
  refine ⟨k + 32, Φ, fun N hN => ⟨⟨?_, ?_⟩, fun x y => hΦ ℂ N x y ▸ h5 N hN x y,
    fun E _ _ u v huv => ?_⟩⟩
  · refine MvPolynomial.totalDegree_finsetSum_le fun p hp =>
      (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finset.mem_product, Finset.mem_range] at hp
    have matrix_right_inverse : N ^ 4 ≤ (N + 1) ^ (k + 31) :=
      (Nat.pow_le_pow_left N.le_succ 4).trans (Nat.pow_le_pow_right N.succ_pos (by omega))
    have matrix_left_inverse : (N + 1) ^ (k + 31) * 2 ≤ (N + 1) ^ (k + 32) := by
      rw [pow_succ _ (k + 31)]
      exact Nat.mul_le_mul_left _ (Nat.succ_le_succ hN)
    have unit_shift_lemma : p.2 + p.1 ≤ (N + 1) ^ (k + 31) * 2 := by
      generalize (N + 1) ^ (k + 31) = z at matrix_right_inverse
      generalize N ^ 4 = n at hp matrix_right_inverse
      omega
    simpa [Fin.sum_univ_two] using unit_shift_lemma.trans matrix_left_inverse
  · refine (G.elliptic_curve_lattice_period.nat_abs_sum_finset_sum_le_polynomial_coefficient_nat_abs_sum _ _).trans ((Nat.cast_le (α := ℝ)).1 ?_)
    simp only [G.elliptic_curve_lattice_period.nat_abs_sum_monomial_polynomial_coefficient_nat_abs_sum]
    rw [Nat.cast_sum]
    refine (Finset.sum_le_card_nsmul _ _ _ fun p _ => h4 N hN p).trans ?_
    have matrix_right_inverse : ((N ^ 4 : ℕ) : ℝ) + 1 ≤ ((N : ℝ) + 1) ^ 4 := by
      exact_mod_cast Nat.pow_lt_pow_left N.lt_succ_self four_ne_zero
    have matrix_left_inverse : (2 : ℝ) ≤ N + 1 := by exact_mod_cast Nat.succ_le_succ hN
    rw [Finset.card_product, Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_succ,
      Nat.cast_pow 2, Nat.cast_ofNat, ← Real.exp_log two_pos, ← Real.exp_nat_mul]
    obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (N ^ 4 : ℕ) + 1 := ⟨_, rfl⟩
    have u1 : 1 ≤ u := hu ▸ le_add_of_nonneg_left (Nat.cast_nonneg _)
    rw [← hu] at matrix_right_inverse ⊢
    have unit_shift_lemma : u * u ≤ Real.exp (u ^ 8) := by
      linarith [Real.add_one_le_exp (u ^ 8), pow_le_pow_right₀ u1 (by norm_num : 2 ≤ 8), sq u]
    refine (mul_le_mul_of_nonneg_right unit_shift_lemma (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    have pair_four_eq_neg_2 : 2 * (κ + 1) * u ^ 8 ≤ ((N : ℝ) + 1) ^ (k + 32) := by
      rw [pow_add, show 32 = 4 * 8 from rfl, pow_mul]
      exact mul_le_mul (hk.le.trans (pow_le_pow_left₀ zero_le_two matrix_left_inverse k))
        (pow_le_pow_left₀ (by linarith) matrix_right_inverse 8) (by positivity) (by positivity)
    push_cast
    have K_difference_in_span : 0 ≤ ((N : ℝ) + 1) ^ (k + 32) := by positivity
    nlinarith [Real.log_two_gt_d9]
  · let u' : IntermediateField.adjoin ℚ {u} := ⟨u, IntermediateField.mem_adjoin_simple_self ℚ u⟩
    refine ⟨∑ p ∈ Finset.range (N ^ 4 + 1) ×ˢ Finset.range (N ^ 4 + 1),
      monomial p.1 (a N p * u' ^ p.2), fun h0 => h2 N hN ?_, ?_⟩
    · have matrix_right_inverse := congrArg (·.coeff (d N)) h0
      simp only [finset_sum_coeff, coeff_monomial, Finset.sum_product, coeff_zero] at matrix_right_inverse
      rw [Finset.sum_eq_single_of_mem (d N) (by simpa [Nat.lt_succ_iff] using h1 N hN)
        (fun i _ hi => by simp [hi]), Finset.sum_eq_single_of_mem 0 (by simp) fun j hj hj0 => by
          simp [h3 N hN j (by simpa [Nat.lt_succ_iff] using hj), hj0]] at matrix_right_inverse
      simpa [h3 N hN 0 (Nat.zero_le _)] using matrix_right_inverse
    · rw [← huv, hΦ, map_sum]
      exact Finset.sum_congr rfl fun p _ => by simp [aeval_monomial, u']

end transcendence_degree_and_diophantine_approximation.polynomial_growth_bound_matrix_dominated_growth
