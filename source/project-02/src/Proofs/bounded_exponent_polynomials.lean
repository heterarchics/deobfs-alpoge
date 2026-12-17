import Proofs.fast_growing_iterate_bounds
import Proofs.poly_coefficient_norms
import Proofs.monomial_adjoin_degree
import Proofs.trace_valuation_adjoin
import Proofs.algebraic_independence_inversion
import Proofs.cone_valuation_height_bounds

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.Cone

open MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding reduction_axioms
open MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding reduction_axioms

namespace bounded_exponent_polynomials

variable {K : Type} [Field K]

theorem valuation_aeval_bound_integrality_adjoin_valuation {n : ℕ} (O : ValuationSubring K) (τ : Fin n → K) (B : O.ValueGroup)
    (hB : 1 ≤ B) (hτ : ∀ l, O.valuation (τ l) ≤ B) (q : MvPolynomial (Fin n) ℤ) {D : ℕ}
    (hD : q.totalDegree ≤ D) : O.valuation (aeval τ q) ≤ B ^ D := by
  rw [aeval_def, eval₂_eq]
  refine Valuation.map_sum_le _ fun d hd => ?_
  rw [map_mul, map_prod]
  have h1 : O.valuation (algebraMap ℤ K (q.coeff d)) ≤ 1 := by
    rw [O.valuation_le_one_iff, eq_intCast]
    exact intCast_mem O _
  have h2 : ∏ i ∈ d.support, O.valuation (τ i ^ d i) ≤ B ^ (d.sum fun _ e => e) := by
    rw [Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod fun i _ => by rw [map_pow]; exact pow_le_pow_left' (hτ i) _
  calc O.valuation (algebraMap ℤ K (q.coeff d)) * ∏ i ∈ d.support, O.valuation (τ i ^ d i)
      ≤ 1 * B ^ (d.sum fun _ e => e) := mul_le_mul' h1 h2
    _ = B ^ (d.sum fun _ e => e) := one_mul _
    _ ≤ B ^ D := pow_le_pow_right' hB ((le_totalDegree hd).trans hD)

theorem valuation_of_leading_coeff_times_root (O : ValuationSubring K) (A : O.ValueGroup) (a : ℕ → K) (d : ℕ) (x : K)
    (ha : ∀ k ≤ d, O.valuation (a k) ≤ A)
    (h : ∑ k ∈ Finset.range (d + 1), a k * x ^ k = 0) : O.valuation (a d * x) ≤ A := by
  rcases d with _ | e
  · simp only [zero_add, Finset.sum_range_one, pow_zero, mul_one] at h
    simp [h]
  by_contra hlt
  push Not at hlt
  have hx1 : 1 < O.valuation x := by
    by_contra hle
    push Not at hle
    refine hlt.not_ge ?_
    rw [map_mul]
    calc O.valuation (a (e + 1)) * O.valuation x ≤ A * 1 := mul_le_mul' (ha _ le_rfl) hle
      _ = A := mul_one A
  have hw : O.valuation x ^ e ≠ 0 := pow_ne_zero _ (zero_lt_one.trans hx1).ne'
  have reduce_polynomial_identity_to_S : A * O.valuation x ^ e < O.valuation (a (e + 1) * x) * O.valuation x ^ e := by
    refine lt_of_not_ge fun h' => hlt.not_ge ?_
    simpa [mul_inv_cancel_right₀ hw] using mul_le_mul' h' (le_refl (O.valuation x ^ e)⁻¹)
  have valuation_mul_pow_2 : O.valuation (a (e + 1) * x) * O.valuation x ^ e =
      O.valuation (a (e + 1) * x ^ (e + 1)) := by
    rw [map_mul, map_mul, map_pow, pow_succ, mul_assoc, mul_comm (O.valuation x)]
  rw [Finset.sum_range_succ] at h
  have htop : a (e + 1) * x ^ (e + 1) = -∑ k ∈ Finset.range (e + 1), a k * x ^ k :=
    eq_neg_of_add_eq_zero_right h
  have kernel_nonzero : O.valuation (a (e + 1) * x ^ (e + 1)) ≠ 0 := by
    rw [← valuation_mul_pow_2]; exact (lt_of_le_of_lt zero_le reduce_polynomial_identity_to_S).ne'
  have hlt' : O.valuation (∑ k ∈ Finset.range (e + 1), a k * x ^ k) <
      O.valuation (a (e + 1) * x ^ (e + 1)) := by
    refine Valuation.map_sum_lt _ kernel_nonzero fun k hk => ?_
    have hk' : k ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [map_mul, map_pow, ← valuation_mul_pow_2]
    calc O.valuation (a k) * O.valuation x ^ k ≤ A * O.valuation x ^ e :=
          mul_le_mul' (ha k (by omega)) (pow_le_pow_right' hx1.le hk')
      _ < _ := reduce_polynomial_identity_to_S
  rw [htop, Valuation.map_neg] at hlt'
  exact lt_irrefl _ hlt'

theorem aeval_option_eq_eval2_optionEquivLeft {n : ℕ} (τ : Fin n → K) (x : K) (P : MvPolynomial (Option (Fin n)) ℤ) :
    aeval (fun o : Option (Fin n) => o.elim x τ) P =
      (optionEquivLeft ℤ (Fin n) P).eval₂ (aeval τ).toRingHom x := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, optionEquivLeft_C, Polynomial.eval₂_C]
    simp
  | add p q hp hq => simp only [map_add, hp, hq, Polynomial.eval₂_add]
  | mul_X p o hp =>
    cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some, Polynomial.eval₂_mul]

end bounded_exponent_polynomials

namespace bounded_exponent_polynomials

def bounded_exponent_finsupp_set_bounded_exponent_polynomials (n s : ℕ) : Finset (Fin n →₀ ℕ) :=
  Finset.univ.image fun f : Fin n → Fin (s + 1) => Finsupp.equivFunOnFinite.symm fun i => (f i : ℕ)

theorem mem_bounded_exponent_finsupp_set {n s : ℕ} {m : Fin n →₀ ℕ} (h : ∀ i, m i ≤ s) : m ∈ bounded_exponent_finsupp_set_bounded_exponent_polynomials n s := by
  refine Finset.mem_image.mpr ⟨fun i => ⟨m i, Nat.lt_succ_of_le (h i)⟩, Finset.mem_univ _, ?_⟩
  ext i
  simp

theorem card_bounded_exponent_finsupp_set (n s : ℕ) : (bounded_exponent_finsupp_set_bounded_exponent_polynomials n s).card ≤ (s + 1) ^ n :=
  Finset.card_image_le.trans (by simp)

def bounded_monomial_polynomials (n s : ℕ) : Finset (MvPolynomial (Fin n) ℤ) :=
  Finset.univ.image fun f : (↥(bounded_exponent_finsupp_set_bounded_exponent_polynomials n s) → ↥(Finset.Icc (-(2 : ℤ) ^ s) (2 ^ s))) =>
    ∑ m : ↥(bounded_exponent_finsupp_set_bounded_exponent_polynomials n s), monomial (m : Fin n →₀ ℕ) (f m : ℤ)

theorem bounded_poly_membership_bounded_exponent_polynomials {n s : ℕ} {c : MvPolynomial (Fin n) ℤ} (hc : bounded_height_number_field_structure s c) : c ∈ bounded_monomial_polynomials n s := by
  have hsupp : c.support ⊆ bounded_exponent_finsupp_set_bounded_exponent_polynomials n s := fun m hm => mem_bounded_exponent_finsupp_set fun i => by
    refine le_trans ?_ ((le_totalDegree hm).trans hc.1)
    by_cases hi : i ∈ m.support
    · exact Finset.single_le_sum (f := fun j => m j) (fun j _ => Nat.zero_le _) hi
    · simp only [Finsupp.mem_support_iff, not_not] at hi
      simp [hi]
  have co_intertwining : ∀ m, c.coeff m ∈ Finset.Icc (-(2 : ℤ) ^ s) (2 ^ s) := fun m => by
    have h : (c.coeff m).natAbs ≤ 2 ^ s := by
      by_cases hm : m ∈ c.support
      · exact (Finset.single_le_sum (f := fun a => (c.coeff a).natAbs)
          (fun j _ => Nat.zero_le _) hm).trans hc.2
      · simp only [MvPolynomial.mem_support_iff, not_not] at hm
        simp [hm]
    have h' : |c.coeff m| ≤ 2 ^ s := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast h
    exact Finset.mem_Icc.mpr (abs_le.mp h')
  refine Finset.mem_image.mpr ⟨fun m => ⟨c.coeff m, co_intertwining m⟩, Finset.mem_univ _, ?_⟩
  simp only
  rw [Finset.sum_coe_sort (bounded_exponent_finsupp_set_bounded_exponent_polynomials n s) (fun m => monomial m (c.coeff m))]
  conv_rhs => rw [c.as_sum]
  refine (Finset.sum_subset hsupp fun m _ hm => ?_).symm
  simp only [MvPolynomial.mem_support_iff, not_not] at hm
  simp [hm]

theorem bounded_poly_card_bound {n s : ℕ} (hn : n ≤ s) : (bounded_monomial_polynomials n s).card ≤ (2 ^ (s + 2)) ^ ((s + 1) ^ s) := by
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, Int.card_Icc]
  have h1 : ((2 : ℤ) ^ s + 1 - -(2 : ℤ) ^ s).toNat ≤ 2 ^ (s + 2) := by
    rw [Int.toNat_le]
    have : (1 : ℤ) ≤ 2 ^ s := one_le_pow₀ (by norm_num)
    push_cast
    rw [pow_add]
    nlinarith
  calc _ ≤ (2 ^ (s + 2)) ^ (bounded_exponent_finsupp_set_bounded_exponent_polynomials n s).card := Nat.pow_le_pow_left h1 _
    _ ≤ (2 ^ (s + 2)) ^ ((s + 1) ^ s) := Nat.pow_le_pow_right (by positivity)
        ((card_bounded_exponent_finsupp_set n s).trans (Nat.pow_le_pow_right (by omega) hn))

theorem iterated_bound_factorization {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {n s : ℕ} (hn : n ≤ s) :
    ∃ H : MvPolynomial (Fin n) ℤ, H ≠ 0 ∧ bounded_height_number_field_structure (G^[4] s) H ∧
      ∀ c : MvPolynomial (Fin n) ℤ, c ≠ 0 → bounded_height_number_field_structure s c →
        ∃ c', bounded_height_number_field_structure (G^[4] s) c' ∧ H = c * c' := by
  classical
  set T := (bounded_monomial_polynomials n s).filter fun c => c ≠ 0 ∧ bounded_height_number_field_structure s c
  have hT : T.card * s ≤ G^[4] s := by
    have h1 : s + 2 ≤ G^[1] s := by rw [Function.iterate_one]; exact hG.grows_at_least_b_plus_two s
    have h2 : 2 ^ (s + 2) ≤ G^[2] s := hG.two_pow_leq_growth h1
    have h3 : (s + 1) ^ s ≤ G^[2] s := hG.two_pow_q_le_C (by omega) (by omega)
    have h4 : (2 ^ (s + 2)) ^ ((s + 1) ^ s) ≤ G^[3] s := hG.two_pow_q_le_C h2 h3
    have h5 : T.card ≤ G^[3] s :=
      ((Finset.card_filter_le _ _).trans (bounded_poly_card_bound hn)).trans h4
    exact hG.entropy_subadditive h5 (hG.le_iterate_self 3 s)
  have H_product_rule : ∀ S ⊆ T, bounded_height_number_field_structure (S.card * s) (∏ c ∈ S, c) := fun S hS =>
    (bounded_poly_closure_properties_holds (Fin n) (MvPolynomial (Fin n) ℤ) s s 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 S (fun c => c)
      (fun c hc => ((Finset.mem_filter.mp (hS hc)).2.2)) |>.2
  have hmono : ∀ {g g' : ℕ} {P : MvPolynomial (Fin n) ℤ}, g ≤ g' → bounded_height_number_field_structure g P → bounded_height_number_field_structure g' P :=
    fun {g g' P} => (bounded_poly_closure_properties_holds (Fin n) (Fin n) g g' P P).1
  refine ⟨∏ c ∈ T, c, Finset.prod_ne_zero_iff.mpr fun c hc => (Finset.mem_filter.mp hc).2.1,
    hmono hT (H_product_rule T le_rfl), fun c hc hb => ?_⟩
  have h_case : c ∈ T := Finset.mem_filter.mpr ⟨bounded_poly_membership_bounded_exponent_polynomials hb, hc, hb⟩
  refine ⟨∏ c' ∈ T.erase c, c', hmono ?_ (H_product_rule _ (Finset.erase_subset _ _)),
    (Finset.mul_prod_erase T (fun c => c) h_case).symm⟩
  exact (Nat.mul_le_mul_right _ (Finset.card_erase_le)).trans hT

end bounded_exponent_polynomials

theorem bounded_exponent_polynomials : cone_lift_transfer_2 := by
  intro G G' hL s n hn
  obtain ⟨H, h_alg_indep_apply, h_second_component_24, gauss_valuation_on_polynomials⟩ := bounded_exponent_polynomials.iterated_bound_factorization hL.1 hn
  have h4 : G^[4] s ≤ G' s := hL.le le_rfl (by norm_num)
  have h5 : G^[4] s + s ≤ G' s := hL.le (hL.1.c_plus_8_le_C (i := 4) le_rfl (hL.1.le_iterate_self 4 s))
    (by norm_num)
  have hmono : ∀ {g g' : ℕ} {P : MvPolynomial (Fin n) ℤ}, g ≤ g' → bounded_height_number_field_structure g P → bounded_height_number_field_structure g' P :=
    fun {g g' P} => (bounded_poly_closure_properties_holds (Fin n) (Fin n) g g' P P).1
  refine ⟨H, h_alg_indep_apply, hmono h4 h_second_component_24, fun c hc hb => (gauss_valuation_on_polynomials c hc hb).imp fun c' h => ⟨hmono h4 h.1, h.2⟩,
    ?_⟩
  intro X O x hx B hB hτ
  obtain ⟨P, hP0, hPb, hPx⟩ := hx
  set Q := optionEquivLeft ℤ (Fin n) P with q_zero_eq
  have hQ : bounded_univariate_poly_of_mv s Q :=
    (bounded_poly_closure_properties_holds (Fin n) (Fin n) s s 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 P hPb
  have h_log_height_nonneg_2 : Q ≠ 0 := by
    intro h
    exact hP0 ((optionEquivLeft ℤ (Fin n)).injective (h.trans (map_zero _).symm))
  obtain ⟨c', c_norm_bound, h_continuous_on⟩ := gauss_valuation_on_polynomials Q.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr h_log_height_nonneg_2) (hQ.2 _)
  have heq : ∑ k ∈ Finset.range (Q.natDegree + 1), aeval X.τ (Q.coeff k) * x ^ k = 0 := by
    have := hPx
    rw [bounded_exponent_polynomials.aeval_option_eq_eval2_optionEquivLeft, Polynomial.eval₂_eq_sum_range] at this
    exact this
  have htop := bounded_exponent_polynomials.valuation_of_leading_coeff_times_root O (B ^ s) (fun k => aeval X.τ (Q.coeff k)) Q.natDegree x
    (fun k _ => bounded_exponent_polynomials.valuation_aeval_bound_integrality_adjoin_valuation O X.τ B hB hτ _ (hQ.2 k).1) heq
  have hsplit : aeval X.τ (Q.leadingCoeff * c') * x =
      aeval X.τ c' * (aeval X.τ Q.leadingCoeff * x) := by rw [map_mul]; ring
  rw [h_continuous_on, hsplit, map_mul]
  calc O.valuation (aeval X.τ c') * O.valuation (aeval X.τ Q.leadingCoeff * x)
      ≤ B ^ (G^[4] s) * B ^ s :=
        mul_le_mul' (bounded_exponent_polynomials.valuation_aeval_bound_integrality_adjoin_valuation O X.τ B hB hτ c' c_norm_bound.1) htop
    _ = B ^ (G^[4] s + s) := (pow_add _ _ _).symm
    _ ≤ B ^ (G' s) := pow_le_pow_right' hB h5

end bounded_height_framework.height_bound_conjectures_2.Cone
