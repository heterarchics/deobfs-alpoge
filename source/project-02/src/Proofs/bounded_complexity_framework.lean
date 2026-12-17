module
public import Proofs.algebraic_element_closure
import Proofs.polynomial_l1_norm_height

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.has_nat_size
open MvPolynomial

private theorem mvpoly_bound_monotone {σ : Type} {e e' : ℕ} (h : e ≤ e') {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure e P) :
    bounded_height_number_field_structure e' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem constant_one_genericity {σ : Type} (e : ℕ) : bounded_height_number_field_structure e (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  have h := bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.max_coeff_one_polynomial_l1_norm_height (σ := σ)
  unfold bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.mv_polynomial_l1_norm_polynomial_l1_norm_height at h
  rw [h]
  exact Nat.one_le_two_pow

private theorem valuation_mul_ball_containment_transcendence {σ : Type} {e e' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure e P)
    (hQ : bounded_height_number_field_structure e' Q) : bounded_height_number_field_structure (e + e') (P * Q) := by
  refine ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1), ?_⟩
  have h := bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.mv_polynomial_l1_norm_mul_le P Q
  unfold bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.mv_polynomial_l1_norm_polynomial_l1_norm_height at h
  exact h.trans ((Nat.mul_le_mul hP.2 hQ.2).trans_eq (pow_add 2 e e').symm)

private theorem height_pow_number_field_approximation_and_witt_vectors {σ : Type} {e : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure e P) (k : ℕ) :
    bounded_height_number_field_structure (k * e) (P ^ k) := by
  refine ⟨(totalDegree_pow P k).trans (Nat.mul_le_mul_left k hP.1), ?_⟩
  have h := bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.max_coeff_pow_le_pow_polynomial_l1_norm_height P k
  unfold bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.mv_polynomial_l1_norm_polynomial_l1_norm_height at h
  refine h.trans ((Nat.pow_le_pow_left hP.2 k).trans_eq ?_)
  rw [← pow_mul, mul_comm]

private theorem optionEquiv_coeff {σ : Type} {g : ℕ} {H : MvPolynomial (Option σ) ℤ}
    (hH : bounded_height_number_field_structure g H) (k : ℕ) : bounded_height_number_field_structure g ((optionEquivLeft ℤ σ H).coeff k) := by
  classical
  refine ⟨(totalDegree_coeff_optionEquivLeft_le ℤ σ H k).trans hH.1, le_trans ?_ hH.2⟩
  have hinj : Set.InjOn (Finsupp.optionElim k)
      (((optionEquivLeft ℤ σ H).coeff k).support : Set (σ →₀ ℕ)) := by
    intro m _ m' _ h
    simpa [Finsupp.some_optionElim] using congrArg Finsupp.some h
  calc ∑ m ∈ ((optionEquivLeft ℤ σ H).coeff k).support, (((optionEquivLeft ℤ σ H).coeff k).coeff m).natAbs
      = ∑ m ∈ ((optionEquivLeft ℤ σ H).coeff k).support, (H.coeff (Finsupp.optionElim k m)).natAbs :=
        Finset.sum_congr rfl fun m _ => by rw [optionEquivLeft_coeff_coeff]
    _ = ∑ n ∈ ((optionEquivLeft ℤ σ H).coeff k).support.image (Finsupp.optionElim k), (H.coeff n).natAbs :=
        by rw [Finset.sum_image hinj]
    _ ≤ ∑ n ∈ H.support, (H.coeff n).natAbs := by
        refine Finset.sum_le_sum_of_subset fun n hn => ?_
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
        exact (mem_support_coeff_optionEquivLeft ℤ).1 hm

private theorem option_equiv_eval_const {σ K : Type} [CommRing K] (y : σ → K) (x : K)
    (H : MvPolynomial (Option σ) ℤ) :
    (optionEquivLeft ℤ σ H).eval₂ (aeval y).toRingHom x = aeval (fun o : Option σ => o.elim x y) H := by
  have h : (Polynomial.eval₂RingHom (aeval y).toRingHom x).comp (optionEquivLeft ℤ σ).toRingEquiv.toRingHom =
      (aeval (fun o : Option σ => o.elim x y)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro o
      cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact DFunLike.congr_fun h H

private theorem alg_indep_aeval_nonzero_parametrized_height_bounds_2 {σ K : Type} [Field K] [CharZero K] {y : σ → K}
    (hy : AlgebraicIndependent ℚ y) {p : MvPolynomial σ ℤ} (hp : p ≠ 0) : aeval y p ≠ 0 := by
  intro h
  apply hp
  have h' : aeval y (map (algebraMap ℤ ℚ) p) = aeval y (0 : MvPolynomial σ ℚ) := by
    rw [aeval_map_algebraMap, h, map_zero]
  have h'' : map (algebraMap ℤ ℚ) p = map (algebraMap ℤ ℚ) (0 : MvPolynomial σ ℤ) := by
    rw [hy h', map_zero]
  exact map_injective _ (RingHom.injective_int (algebraMap ℤ ℚ)) h''

theorem algebraic_element_minimal_polynomial_result : algebraic_element_minimal_polynomial_bounded_complexity_framework := by
  intro E g a ⟨H, h_alg_indep_apply, h_second_component_24, h_analytic_on_nhd_2⟩
  set P := optionEquivLeft ℤ E.τ H with h_p_def_4
  have hP0 : P ≠ 0 := (map_ne_zero_iff _ (optionEquivLeft ℤ E.τ).injective).2 h_alg_indep_apply
  have hPa : P.eval₂ (aeval E.y).toRingHom a = 0 := by
    rw [h_p_def_4, option_equiv_eval_const]
    exact h_analytic_on_nhd_2
  have total_coeff_degree : P.natDegree ≤ g := by
    rw [h_p_def_4, natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree H none).trans h_second_component_24.1
  have hd : 1 ≤ P.natDegree := by
    by_contra hlt
    have h0 : P.natDegree = 0 := by omega
    have hC := Polynomial.eq_C_of_natDegree_eq_zero h0
    rw [hC, Polynomial.eval₂_C] at hPa
    refine alg_indep_aeval_nonzero_parametrized_height_bounds_2 E.indep (fun hc => hP0 ?_) hPa
    rw [hC, hc, map_zero]
  have hc0 : aeval E.y P.leadingCoeff ≠ 0 :=
    alg_indep_aeval_nonzero_parametrized_height_bounds_2 E.indep (Polynomial.leadingCoeff_ne_zero.2 hP0)
  refine ⟨P.leadingCoeff, P.integralNormalization, optionEquiv_coeff h_second_component_24 _, hc0,
    Polynomial.monic_integralNormalization hP0, ⟨?_, fun k => ?_⟩, ?_⟩
  · rw [Polynomial.natDegree_integralNormalization]
    exact total_coeff_degree.trans (Nat.le_mul_self g)
  · rw [Polynomial.integralNormalization_coeff]
    split_ifs
    · exact constant_one_genericity _
    · have h := valuation_mul_ball_containment_transcendence (optionEquiv_coeff h_second_component_24 k)
        (height_pow_number_field_approximation_and_witt_vectors (optionEquiv_coeff h_second_component_24 P.natDegree) (P.natDegree - 1 - k))
      refine mvpoly_bound_monotone ?_ h
      have ht : (P.natDegree - 1 - k) + 1 ≤ g := by omega
      calc g + (P.natDegree - 1 - k) * g = ((P.natDegree - 1 - k) + 1) * g := by ring
        _ ≤ g * g := Nat.mul_le_mul_right g ht
  · have h := Polynomial.integralNormalization_eval₂_leadingCoeff_mul hd (aeval E.y).toRingHom a
    rw [hPa, mul_zero] at h
    exact h

end bounded_height_framework.V.algebraic_independence_bounding.has_nat_size
