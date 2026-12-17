module
public import Proofs.witt_vector_multiplicative
public import Proofs.witt_vector_evaluation_2

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.witt_vector_filtration_construction
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {c : ℕ → ℕ} {S : Type} [CommRing S]

theorem bind_const_zero (h0 : c 0 = 1) {N : ℕ} (hN : N ≠ 0) :
    ∑ i ∈ Finset.range N, (c i : S) * 0 ^ i = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hN
  simp [Finset.sum_range_succ', h0]

theorem prime_power_nonzero_witt_vector_filtration_construction_3 (n : ℕ) : p ^ n ≠ 0 := (pow_pos (Fact.out : p.Prime).pos n).ne'

theorem witt_char_poly_at_zero_witt_vector (h0 : c 0 = 1) (n : ℕ) (ν : S) : witt_vector_product_expression c n (0 : WittVector p S) ν = 1 := by
  simp only [witt_vector_product_expression, WittVector.zero_coeff, zero_mul]
  exact Finset.prod_eq_one fun _ _ => bind_const_zero h0 (prime_power_nonzero_witt_vector_filtration_construction_3 n)

theorem witt_char_poly_at_zero_element (h0 : c 0 = 1) (n : ℕ) (ξ : WittVector p S) : witt_vector_product_expression c n ξ 0 = 1 := by
  simp only [witt_vector_product_expression, zero_pow (prime_power_nonzero_witt_vector_filtration_construction_3 _), mul_zero]
  exact Finset.prod_eq_one fun _ _ => bind_const_zero h0 (prime_power_nonzero_witt_vector_filtration_construction_3 n)

theorem witt_char_poly_stabilizes (h0 : c 0 = 1) {n n' : ℕ} (hn : n ≤ n') (ξ : WittVector p S) {ν : S}
    (hν : ν ^ p ^ n = 0) : witt_vector_product_expression c n' ξ ν = witt_vector_product_expression c n ξ ν := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have boolean_component_weight : ∀ i, p ^ n ≤ i → ν ^ i = 0 := fun i hi => pow_eq_zero_of_le hi hν
  unfold witt_vector_product_expression
  rw [← Finset.prod_range_mul_prod_Ico _ hn, Finset.prod_eq_one (s := Finset.Ico n n'), mul_one]
  · refine Finset.prod_congr rfl fun k _ => ?_
    rw [← Finset.sum_range_add_sum_Ico _ (Nat.pow_le_pow_right hp hn),
      Finset.sum_eq_zero (s := Finset.Ico _ _), add_zero]
    intro i hi
    rw [mul_pow, ← pow_mul, boolean_component_weight _ ((Finset.mem_Ico.1 hi).1.trans
      (Nat.le_mul_of_pos_left i (pow_pos hp k))), mul_zero, mul_zero]
  · intro k hk
    rw [boolean_component_weight _ (Nat.pow_le_pow_right hp (Finset.mem_Ico.1 hk).1), mul_zero]
    exact bind_const_zero h0 (prime_power_nonzero_witt_vector_filtration_construction_3 n')

theorem witt_char_poly_unit_product (hc : witt_vector_multiplicative_function p c) (hp : (p : S) = 0) {n : ℕ} {ν : S} (hν : ν ^ p ^ n = 0)
    (ξ : WittVector p S) : witt_vector_product_expression c n ξ ν * witt_vector_product_expression c n (-ξ) ν = 1 := by
  have h := hc.add S hp n ν hν ξ (-ξ)
  rwa [add_neg_cancel, witt_char_poly_at_zero_witt_vector hc.zero, eq_comm] at h

theorem witt_char_poly_single_coeff_expansion (h0 : c 0 = 1) {n j : ℕ} (hj : j < n) {ξ : WittVector p S}
    (hξ : ∀ k ≠ j, ξ.coeff k = 0) (ν : S) :
    witt_vector_product_expression c n ξ ν = ∑ i ∈ Finset.range (p ^ n), (c i : S) * (ξ.coeff j * ν ^ p ^ j) ^ i := by
  unfold witt_vector_product_expression
  refine Finset.prod_eq_single_of_mem j (Finset.mem_range.2 hj) fun k _ hk => ?_
  simp only [hξ k hk, zero_mul]
  exact bind_const_zero h0 (prime_power_nonzero_witt_vector_filtration_construction_3 n)

variable {K : Type} [CommRing K] [Algebra K S]

theorem support_transfer_lemma (h0 : c 0 = 1) (n : ℕ) (ξ : WittVector p K) (ν : S) :
    ∃ g : Polynomial K, g.coeff 0 = 1 ∧
      witt_vector_product_expression c n (WittVector.map (algebraMap K S) ξ) ν = Polynomial.aeval ν g := by
  refine ⟨witt_vector_product_expression c n (WittVector.map Polynomial.C ξ) Polynomial.X, ?_, ?_⟩
  · rw [Polynomial.coeff_zero_eq_eval_zero]
    simp only [witt_vector_product_expression, Polynomial.eval_prod, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_natCast, WittVector.map_coeff, Polynomial.eval_C,
      Polynomial.eval_X]
    exact witt_char_poly_at_zero_element h0 n ξ
  · simp only [witt_vector_product_expression, map_prod, map_sum, map_mul, map_pow, map_natCast, WittVector.map_coeff,
      Polynomial.aeval_C, Polynomial.aeval_X]

theorem aeval_in_subfield {N : Submodule K S} {ν : S} (h : ∀ s, ν ^ s ∈ N) (g : Polynomial K) :
    Polynomial.aeval ν g ∈ N := by
  refine Polynomial.induction_on' g (fun f f' hf hf' => ?_) (fun s a => ?_)
  · rw [map_add]
    exact N.add_mem hf hf'
  · rw [Polynomial.aeval_monomial, ← Algebra.smul_def]
    exact N.smul_mem a (h s)

theorem aeval_minus_one_in_submodule_witt_vector_filtration_construction_3 {N : Submodule K S} {ν : S} (h : ∀ s, ν ^ (s + 1) ∈ N)
    {g : Polynomial K} (hg : g.coeff 0 = 1) : Polynomial.aeval ν g - 1 ∈ N := by
  have h' : ∀ s, ν ^ s ∈ N.comap (LinearMap.mulLeft K ν) := fun s => by
    simpa only [Submodule.mem_comap, LinearMap.mulLeft_apply, ← pow_succ'] using h s
  rw [← Polynomial.X_mul_divX_add g, hg, map_one, map_add, map_mul, Polynomial.aeval_X, map_one,
    add_sub_cancel_right]
  exact aeval_in_subfield h' g.divX

theorem ghost_component_in_submodule (h0 : c 0 = 1) {N : Submodule K S} {ν : S} (h : ∀ s, ν ^ s ∈ N) (n : ℕ)
    (z : ℤ) : witt_vector_product_expression c n (z : WittVector p S) ν ∈ N := by
  obtain ⟨g, -, hg⟩ := support_transfer_lemma h0 n (z : WittVector p K) ν
  rw [map_intCast] at hg
  exact hg ▸ aeval_in_subfield h g

theorem ghost_component_minus_one_in_submodule (h0 : c 0 = 1) {N : Submodule K S} {ν : S}
    (h : ∀ s, ν ^ (s + 1) ∈ N) (n : ℕ) (z : ℤ) : witt_vector_product_expression c n (z : WittVector p S) ν - 1 ∈ N := by
  obtain ⟨g, hg0, hg⟩ := support_transfer_lemma h0 n (z : WittVector p K) ν
  rw [map_intCast] at hg
  exact hg ▸ aeval_minus_one_in_submodule_witt_vector_filtration_construction_3 h hg0

theorem ghost_component_of_p_power_expansion (K : Type) [CommRing K] [CharP K p] [Algebra K S] (h0 : c 0 = 1) {n j : ℕ}
    (hj : j < n) (ν : S) :
    witt_vector_product_expression c n ((((p : ℤ) ^ j : ℤ)) : WittVector p S) ν =
      ∑ i ∈ Finset.range (p ^ n), (c i : S) * (ν ^ p ^ j) ^ i := by
  have hz : ((((p : ℤ) ^ j : ℤ)) : WittVector p S) =
      WittVector.map (algebraMap K S) ((p : WittVector p K) ^ j) := by
    simp
  rw [hz, witt_char_poly_single_coeff_expansion h0 hj]
  · simp only [WittVector.map_coeff, WittVector.coeff_p_pow, map_one, one_mul]
  · intro k hk
    rw [WittVector.map_coeff, WittVector.coeff_p_pow_eq_zero p K hk, map_zero]

theorem iterated_frobenius_coefficient (hp : (p : S) = 0) (ξ : WittVector p S) (i k : ℕ) :
    ((⇑(WittVector.frobenius (p := p) (R := S)))^[i] ξ).coeff k = ξ.coeff k ^ p ^ i := by
  nontriviality S
  haveI : CharP S p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hp
  exact WittVector.iterate_frobenius_coeff ξ i k

theorem frobenius_fixes_integers_witt_vector_filtration_construction_3 (z : ℤ) (i : ℕ) :
    (⇑(WittVector.frobenius (p := p) (R := S)))^[i] (z : WittVector p S) = z := by
  induction i <;> simp [Function.iterate_succ_apply', *]

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.witt_vector_filtration_construction
