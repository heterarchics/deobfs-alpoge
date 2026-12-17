module
public import Proofs.poly_coefficient_norms

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.schanuel_main_existence_2
open bounded_height_framework.V.algebraic_independence_bounding MvPolynomial

namespace bounded_polynomial_finset

variable (σ : Type) [Fintype σ] (e : ℕ)

open scoped Classical in
def bounded_degree_finsupp_finset : Finset (σ →₀ ℕ) :=
  (Fintype.piFinset fun _ : σ => Finset.range (e + 1)).image Finsupp.equivFunOnFinite.symm

open scoped Classical in
def bounded_coefficient_monomial_finset : Finset (MvPolynomial σ ℤ) :=
  (Fintype.piFinset fun _ : bounded_degree_finsupp_finset σ e => Finset.Icc (-(2 ^ e : ℤ)) (2 ^ e)).image
    fun f => ∑ m : bounded_degree_finsupp_finset σ e, monomial (m : σ →₀ ℕ) (f m)

variable {σ e}

theorem bounded_exponent_card_bound : (bounded_degree_finsupp_finset σ e).card ≤ (e + 1) ^ Fintype.card σ := by
  classical
  unfold bounded_degree_finsupp_finset
  refine Finset.card_image_le.trans ?_
  simp [Fintype.card_piFinset, Finset.prod_const]

theorem bounded_polynomial_card_bound : (bounded_coefficient_monomial_finset σ e).card ≤ (2 ^ (e + 1) + 1) ^ (e + 1) ^ Fintype.card σ := by
  classical
  unfold bounded_coefficient_monomial_finset
  refine Finset.card_image_le.trans ?_
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_coe, Int.card_Icc]
  have h1 : ((2 : ℤ) ^ e + 1 - -2 ^ e).toNat = 2 ^ (e + 1) + 1 := by
    have : ((2 : ℤ) ^ e) = ((2 ^ e : ℕ) : ℤ) := by push_cast; rfl
    rw [this, pow_succ]
    generalize 2 ^ e = a
    omega
  rw [h1]
  exact Nat.pow_le_pow_right (by positivity) bounded_exponent_card_bound

theorem bounded_poly_membership_bounded_polynomial_finset {H : MvPolynomial σ ℤ} (hH : bounded_height_number_field_structure e H) : H ∈ bounded_coefficient_monomial_finset σ e := by
  classical
  have hsupp : H.support ⊆ bounded_degree_finsupp_finset σ e := by
    intro m hm
    refine Finset.mem_image.2 ⟨m, Fintype.mem_piFinset.2 fun i => ?_, by simp⟩
    have h := ((Finsupp.le_degree i m).trans (le_totalDegree hm)).trans hH.1
    rw [Finset.mem_range]
    omega
  unfold bounded_coefficient_monomial_finset
  refine Finset.mem_image.2 ⟨fun m => H.coeff m, Fintype.mem_piFinset.2 fun m => ?_, ?_⟩
  · rw [Finset.mem_Icc, ← abs_le]
    by_cases hm : (m : σ →₀ ℕ) ∈ H.support
    · have h := (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hm).trans hH.2
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h
    · rw [notMem_support_iff.1 hm]
      simp
  · conv_rhs => rw [H.as_sum]
    rw [Finset.sum_coe_sort (bounded_degree_finsupp_finset σ e) (fun m => monomial m (H.coeff m))]
    exact (Finset.sum_subset hsupp fun m _ hm => by rw [notMem_support_iff.1 hm, monomial_zero]).symm

theorem poly_degree_monotone_algebraic_independence_bounding {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : bounded_height_number_field_structure g P) (hg : g ≤ g') : bounded_height_number_field_structure g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

theorem lift_G_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (e n : ℕ) :
    (2 ^ (e + 1) + 1) ^ (e + 1) ^ n * e ≤ G^[3] (e + n) := by
  set b := e + n
  have key : (2 ^ (e + 1) + 1) ^ (e + 1) ^ n * e ≤ (2 ^ (b + 2)) ^ ((b + 2) ^ (b + 2) + 1) := by
    rw [pow_succ (2 ^ (b + 2)) ((b + 2) ^ (b + 2))]
    have h2 : 2 ^ (e + 1) + 1 ≤ 2 ^ (b + 2) := by
      have := Nat.one_le_two_pow (n := e + 1)
      have h3 : 2 ^ (e + 2) ≤ 2 ^ (b + 2) := Nat.pow_le_pow_right two_pos (by omega)
      rw [pow_succ 2 (e + 1)] at h3
      omega
    have h4 : (e + 1) ^ n ≤ (b + 2) ^ (b + 2) :=
      (Nat.pow_le_pow_left (by omega) n).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have h5 : e ≤ 2 ^ (b + 2) :=
      e.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega))
    exact Nat.mul_le_mul ((Nat.pow_le_pow_left h2 _).trans (Nat.pow_le_pow_right (by positivity) h4)) h5
  have h1 : (b + 2) ^ (b + 2) ≤ G b := hG.2 b
  have h2 : 2 ^ (b + 2) ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_left (by omega) _
  have reduction_coordinate_height_dichotomy : G (G b) < G (G (G b)) :=
    (Nat.lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) _)).trans_le (hG.2 (G (G b)))
  calc (2 ^ (e + 1) + 1) ^ (e + 1) ^ n * e ≤ (2 ^ (b + 2)) ^ ((b + 2) ^ (b + 2) + 1) := key
    _ ≤ (G b + 2) ^ ((b + 2) ^ (b + 2) + 1) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (G b + 2) ^ (G b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G (G b) := hG.2 _
    _ ≤ G^[3] b := reduction_coordinate_height_dichotomy.le

end bounded_polynomial_finset

open bounded_polynomial_finset in
theorem existence_nonvanishing_polynomial_schanuel_main_existence {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (e : ℕ) (σ : Type) [Fintype σ] :
    ∃ Q : MvPolynomial σ ℤ, bounded_height_number_field_structure (G^[3] (e + Fintype.card σ)) Q ∧
      (∀ {F : Type} [CommRing F] (t : σ → F), aeval t Q ≠ 0 → ¬ bounded_algebraic_dependence e t) ∧
      ∀ {K : Type} [Field K] [CharZero K] (t : σ → K), AlgebraicIndependent ℚ t → aeval t Q ≠ 0 := by
  classical
  set S := (bounded_coefficient_monomial_finset σ e).filter fun H => H ≠ 0 ∧ bounded_height_number_field_structure e H
  refine ⟨∏ H ∈ S, H, ?_, ?_, ?_⟩
  · have H_product_rule : bounded_height_number_field_structure (S.card * e) (∏ H ∈ S, H) :=
      ((bounded_poly_closure_properties_holds σ (MvPolynomial σ ℤ) e e 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 S id
        fun H hH => (Finset.mem_filter.1 hH).2.2).2
    refine poly_degree_monotone_algebraic_independence_bounding H_product_rule ?_
    calc S.card * e ≤ (2 ^ (e + 1) + 1) ^ (e + 1) ^ Fintype.card σ * e :=
          Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans bounded_polynomial_card_bound)
      _ ≤ G^[3] (e + Fintype.card σ) := lift_G_bound hG e _
  · intro F _ t hQ ⟨H, h_alg_indep_apply, h_second_component_16, h_def_eq⟩
    have hmem : H ∈ S := Finset.mem_filter.2 ⟨bounded_poly_membership_bounded_polynomial_finset h_second_component_16, h_alg_indep_apply, h_second_component_16⟩
    have hdvd := map_dvd (aeval t) (Finset.dvd_prod_of_mem (fun H : MvPolynomial σ ℤ => H) hmem)
    rw [h_def_eq, zero_dvd_iff] at hdvd
    exact hQ hdvd
  · intro K _ _ t ht
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.2 fun H hH h0 => (Finset.mem_filter.1 hH).2.1 ?_
    rw [← aeval_map_algebraMap ℚ] at h0
    exact map_injective _ (algebraMap ℤ ℚ).injective_int
      (by rw [ht.eq_zero_of_aeval_eq_zero _ h0, map_zero])

end valuation_height_bounds_4.derivation_height_main.schanuel_main_existence_2
