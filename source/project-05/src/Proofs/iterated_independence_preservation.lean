module
public import Proofs.derivation_height_nonvanishing
public import Proofs.algebraic_independence_approx

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

namespace iterated_function_field_independence

theorem iterated_function_field_independence_2 {G : ℕ → ℕ} (hG : size_bound_class.number_field_p_adic_transfer G) (hG' : good_function_structure_probabilistic_independence_bounds G) (S : number_field_setup) {g : ℕ} {θ : S.k}
    (hS : S.setup_satisfies_conditions g θ) {L : Type} [Field L] [CharZero L] [Algebra S.k L] {τ : Type} [Fintype τ] {y : τ → L}
    (hy : AlgebraicIndependent ℚ y) {η : S.G.pointed_stalk_hom L} {x : Fin (S.r + 1) → L} (hx : η.compatibility_condition_extension_data_boundedness x)
    (hs : ∀ l, bounded_dependence_with_constant g y (x l)) {a : ℤ} (ha : a.natAbs ≤ g) :
    ∃ o z, S.ω.base_point_condition o z ∧ (a • η).compatibility_condition_extension_data_boundedness z ∧ ∀ l, bounded_dependence_with_constant (G^[3 * g + 2] g) y (z l) := by
  rcases lt_trichotomy a 0 with h | h | h
  · obtain ⟨-, z, -, hz, hzs⟩ := S.scalar_multiple_approximation_transcendence_setup hG hG' hS hy (m := a.natAbs) (Int.natAbs_pos.2 h.ne) hx hs
    obtain ⟨o, w, hw, sup_tangent_det_pos, hws⟩ := S.negation_approximation_single hG hG' (hS.mono (hG'.le_iterate_self _ g)) hy hz hzs
    have e : a = -((a.natAbs : ℕ) : ℤ) := by
      rw [← Int.natAbs_neg, Int.natAbs_of_nonneg (by linarith : 0 ≤ -a), neg_neg]
    refine ⟨o, w, hw, ?_, fun l => (hws l).mono ?_⟩
    · rw [e, neg_zsmul, natCast_zsmul]; exact sup_tangent_det_pos
    · rw [← Function.iterate_add_apply]; exact hG'.lift_iterate_monotone (by omega) le_rfl
  · subst h
    obtain ⟨o, z, hz, hPz, hzs⟩ := S.difference_approximation hG hS hy hx hx hs hs
    refine ⟨o, z, hz, by simpa using hPz, fun l => (hzs l).mono ?_⟩
    exact hG'.lift_iterate_monotone (i := 1) (by omega) le_rfl
  · obtain ⟨o, z, hz, hPz, hzs⟩ := S.scalar_multiple_approximation_transcendence_setup hG hG' hS hy (m := a.natAbs) (Int.natAbs_pos.2 h.ne') hx hs
    refine ⟨o, z, hz, ?_, fun l => (hzs l).mono (hG'.lift_iterate_monotone (by omega) le_rfl)⟩
    have e : a = ((a.natAbs : ℕ) : ℤ) := (Int.natAbs_of_nonneg h.le).symm
    rw [e, natCast_zsmul]
    exact hPz

end iterated_function_field_independence

open iterated_function_field_independence in
theorem single_step_preserves_independence_result : single_step_preserves_derivation_height_main_2 := by
  intro G G' left_kernel_of_one_minus_eps hT S g θ hS Ω _ _ _ _ τ _ v n η b a hcard boolean_component_weight hη
  have hG' : good_function_structure_probabilistic_independence_bounds G := left_kernel_of_one_minus_eps.1
  have hR : size_bound_class.number_field_p_adic_transfer G := hT.1.2.1
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap S.E Ω).injective
  have hy : AlgebraicIndependent ℚ v := (S.alg_indep_over_E_iff_Q v).1 boolean_component_weight
  have log_height_bound : ∀ i, ∃ o z, S.ω.base_point_condition o z ∧ (a i • η i).compatibility_condition_extension_data_boundedness z ∧ ∀ l, bounded_dependence_with_constant (G^[3 * g + 2] g) v (z l) :=
    fun i => iterated_function_field_independence_2 hR hG' S hS hy (hη i).1 (hη i).2.2 (hη i).2.1
  choose o z hz hPz hzs using log_height_bound
  have hM : g ≤ G^[3 * g + 2] g := hG'.le_iterate_self _ g
  obtain ⟨o', y, hy', h_deriv_approx, unique_derivation_implies_homogeneous_irreducibility⟩ :=
    S.finite_sum_approximation_pos hR hG' (hS.mono hM) hy (Nat.succ_pos n) (fun i => a i • η i) z hPz hzs
  refine ⟨o', y, hy', h_deriv_approx, fun l => (unique_derivation_implies_homogeneous_irreducibility l).mono ?_⟩
  have hn : n ≤ g := by omega
  have reduction_coordinate_height_dichotomy : 6 * (g + 1) ≤ G^[2 + 1] g :=
    hG'.entropy_subadditive (by have := hG'.thousand_le_double_iterate g; omega) (by have := hG'.iterate_growth_bound_growing_function_iteration_bounds 2 g; omega)
  have hle : 3 * (n + 1) + (3 * g + 2) ≤ G^[99] g := by
    have := hG'.up reduction_coordinate_height_dichotomy (j := 99) (by norm_num); omega
  rw [← Function.iterate_add_apply]
  exact (hG'.iterate_le_bounded_iterate hle).trans (by simpa using left_kernel_of_one_minus_eps.2 g)

end valuation_height_bounds_4.derivation_height_main
