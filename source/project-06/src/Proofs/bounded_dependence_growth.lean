module
public import Proofs.dual_derivations_valuation
import Proofs.fast_growing_iterate_bounds
import Proofs.degree_bound_growth_iterate

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_valuation_framework
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

namespace bounded_dependence_growth

theorem singleton_element {τ K : Type} [CommRing K] (y : τ → K) (i : τ) :
    bounded_dependence_with_constant 1 y (y i) := by
  classical
  refine ⟨X (some i) - X none, sub_ne_zero.mpr fun h => Option.some_ne_none i (X_injective h),
    ⟨?_, ?_⟩, ?_⟩
  · exact (totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (totalDegree_X _).le)
  · have hsub : (X (some i) - X none : MvPolynomial (Option τ) ℤ).support ⊆
        {Finsupp.single (some i) 1, Finsupp.single none 1} := by
      refine (support_sub _ _ _).trans ?_
      rw [support_X, support_X]
      intro m hm
      simp only [Finset.mem_union, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl <;> simp
    have hcoeff : ∀ m, ((X (some i) - X none : MvPolynomial (Option τ) ℤ).coeff m).natAbs ≤ 1 := by
      intro m
      rw [coeff_sub, coeff_X, coeff_X]
      split_ifs <;> simp
    calc ∑ m ∈ (X (some i) - X none : MvPolynomial (Option τ) ℤ).support, _
        ≤ ∑ _m ∈ (X (some i) - X none : MvPolynomial (Option τ) ℤ).support, 1 :=
          Finset.sum_le_sum fun m _ => hcoeff m
      _ ≤ 2 ^ 1 := by
          rw [Finset.sum_const, smul_eq_mul, mul_one]
          exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  · simp

theorem no_algebraic_independence_with_transcendence_basis {K : Type} [Field K] [CharZero K] {n : ℕ} {t : Fin n → K}
    (ht : IsTranscendenceBasis ℚ t) (x : K) (y : Fin n → K) :
    ¬ AlgebraicIndependent ℚ fun o : Option (Fin n) => o.elim x y := by
  intro h
  have h1 := h.cardinalMk_le_trdeg
  rw [← ht.cardinalMk_eq_trdeg] at h1
  simp only [Cardinal.mk_fintype, Fintype.card_option, Fintype.card_fin] at h1
  have h2 : n + 1 ≤ n := by exact_mod_cast h1
  omega

theorem growth_under_G {G : ℕ → ℕ} (hD : size_bound_class.germ_implicit_function G) {K : Type} [Field K] [CharZero K] {n m : ℕ}
    {t b y : Fin n → K} (ht : IsTranscendenceBasis ℚ t) (hb : AlgebraicIndependent ℚ b) (hm : n + 1 ≤ m)
    (hy : ∀ l, bounded_dependence_with_constant m b (y l)) {x : K} (hx : bounded_dependence_with_constant m b x) : bounded_dependence_with_constant (G m) y x := by
  let E : alg_indep_data_algebraic_independence_bounding := ⟨K, Fin n, b, hb⟩
  refine hD E m (Option (Fin n)) (fun o => o.elim x y) ⟨?_, ?_, ?_⟩ (no_algebraic_independence_with_transcendence_basis ht x y)
  · change Fintype.card (Fin n) ≤ m
    rw [Fintype.card_fin]
    omega
  · rw [Fintype.card_option, Fintype.card_fin]
    exact hm
  · rintro (_ | l)
    exacts [hx, hy l]

end bounded_dependence_growth

theorem degree_transfer_shifted_sequence_result : bounded_dependence_growth := by
  intro hS G G' hL intro_hypothesis_2 g K _ _ n z z' h_deformation hz' hdet_eq
  have hD : size_bound_class.germ_implicit_function G := intro_hypothesis_2.2.2.1
  have hG := hL.1
  obtain ⟨hz, hn, s, hs, w, hw, hgen⟩ := h_deformation
  have hb : IsTranscendenceBasis ℚ z := (hS K n z).1 g ⟨hz, hn, s, hs, w, hw, hgen⟩
  have fwd : ∀ m, g ≤ m → n + 1 ≤ m → ∀ x, bounded_dependence_with_constant m z x → bounded_dependence_with_constant (G m) z' x := fun m hgm hnm x hx =>
    bounded_dependence_growth.growth_under_G hD hb hz hnm (fun l => height_bound_counting_lift.error_bound_with_log_factor.property_monotone_degree_transcendence_basis_existence_3_3 hgm (hdet_eq l)) hx
  have z_decomposition : ∀ l, bounded_dependence_with_constant (G (g + 1)) z' (z l) := fun l =>
    fwd (g + 1) (by omega) (by omega) (z l)
      (height_bound_counting_lift.error_bound_with_log_factor.property_monotone_degree_transcendence_basis_existence_3_3 (by omega) (bounded_dependence_growth.singleton_element z l))
  have h_g_dominates : ∀ b, b + 2 ≤ G b := hG.g_lower_bound_linear
  have wronskian_valuation_bounds_2 : ∀ h, G (h + 1) ≤ G' h := fun h =>
    hL.le (i := 2) (show G (h + 1) ≤ G (G h) from hG.1 (by have := h_g_dominates h; omega)) (by norm_num)
  refine ⟨⟨hz', hn.trans (hL.le (i := 0) le_rfl (by norm_num)), s, hs.trans (hL.le (i := 0) le_rfl (by norm_num)),
    w, fun l => height_bound_counting_lift.error_bound_with_log_factor.property_monotone_degree_transcendence_basis_existence_3_3 (wronskian_valuation_bounds_2 g) (fwd (g + 1) (by omega) (by omega) (w l)
      (height_bound_counting_lift.error_bound_with_log_factor.property_monotone_degree_transcendence_basis_existence_3_3 (by omega) (hw l))), hgen⟩, fun h hh x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · exact height_bound_counting_lift.error_bound_with_log_factor.property_monotone_degree_transcendence_basis_existence_3_3 (wronskian_valuation_bounds_2 h)
      (fwd (h + 1) (by omega) (by omega) x (height_bound_counting_lift.error_bound_with_log_factor.property_monotone_degree_transcendence_basis_existence_3_3 (by omega) hx))
  · have norm_le_one_2 : h + 1 ≤ G (h + 1) := by have := h_g_dominates (h + 1); omega
    have h_rk_apply := bounded_dependence_growth.growth_under_G         hD hb hz' (m := G (h + 1)) (by omega)
      (fun l => height_bound_counting_lift.error_bound_with_log_factor.property_monotone_degree_transcendence_basis_existence_3_3     (hG.1 (by omega)) (z_decomposition l))
      (height_bound_counting_lift.error_bound_with_log_factor.property_monotone_degree_transcendence_basis_existence_3_3              (by omega) hx)
    refine height_bound_counting_lift.error_bound_with_log_factor.property_monotone_degree_transcendence_basis_existence_3_3          ?_ h_rk_apply
    exact hL.le (i := 3) (show G (G (h +    1)) ≤ G (G (G h)) from hG.1 (hG.1 (by have := h_g_dominates h; omega)))
      (by norm_num)

end bounded_height_framework.height_bound_valuation_framework
