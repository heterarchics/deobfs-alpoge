module
public import Proofs.growing_function_iteration
public import Proofs.bounded_poly_cardinality

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding schanuel_main_existence_2.bounded_polynomial_finset

namespace bounded_degree_root_sets

variable {K τ : Type} [Field K]

def eval_poly_ring_hom (y : τ → K) (H : MvPolynomial (Option τ) ℤ) : Polynomial K :=
  (optionEquivLeft ℤ τ H).map (aeval y).toRingHom

theorem eval_option_mv_spec (y : τ → K) (H : MvPolynomial (Option τ) ℤ) (a : K) :
    (eval_poly_ring_hom y H).eval a = aeval (fun o : Option τ => o.elim a y) H := by
  induction H using MvPolynomial.induction_on with
  | C n => simp [eval_poly_ring_hom, optionEquivLeft_C]
  | add p q hp hq =>
    simp only [eval_poly_ring_hom, map_add, Polynomial.map_add, Polynomial.eval_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p o hp =>
    simp only [eval_poly_ring_hom, map_mul, Polynomial.map_mul, Polynomial.eval_mul] at hp ⊢
    rw [hp]
    cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem nonzero_preserved_under_eval [CharZero K] {y : τ → K} (hy : AlgebraicIndependent ℚ y) {H : MvPolynomial (Option τ) ℤ}
    (hH : H ≠ 0) : eval_poly_ring_hom y H ≠ 0 := by
  have h0 : optionEquivLeft ℤ τ H ≠ 0 := fun h =>
    hH ((optionEquivLeft ℤ τ).injective (h.trans (map_zero _).symm))
  obtain ⟨k, hk⟩ : ∃ k, (optionEquivLeft ℤ τ H).coeff k ≠ 0 := by
    by_contra h
    push_neg at h
    exact h0 (Polynomial.ext fun k => by rw [h k, Polynomial.coeff_zero])
  intro hs
  apply hk
  have h1 : aeval y ((optionEquivLeft ℤ τ H).coeff k) = 0 := by
    have := congrArg (fun p => Polynomial.coeff p k) hs
    simpa [eval_poly_ring_hom, Polynomial.coeff_map] using this
  rw [← aeval_map_algebraMap ℚ] at h1
  exact map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [hy.eq_zero_of_aeval_eq_zero _ h1, map_zero])

open Classical in
def bounded_degree_root_set [Fintype τ] (y : τ → K) (g : ℕ) : Finset K :=
  ((bounded_coefficient_monomial_finset (Option τ) g).filter fun H => H ≠ 0 ∧ bounded_height_number_field_structure g H).biUnion fun H => (eval_poly_ring_hom y H).roots.toFinset

theorem bounded_element_in_root_set [CharZero K] [Fintype τ] {y : τ → K} (hy : AlgebraicIndependent ℚ y) {g : ℕ} {a : K}
    (ha : bounded_dependence_with_constant g y a) : a ∈ bounded_degree_root_set y g := by
  classical
  obtain ⟨H, h_alg_indep_apply, h_second_component_24, h_analytic_on_nhd_2⟩ := ha
  unfold bounded_degree_root_set
  refine Finset.mem_biUnion.2 ⟨H, Finset.mem_filter.2 ⟨bounded_poly_membership_bounded_polynomial_finset h_second_component_24, h_alg_indep_apply, h_second_component_24⟩, ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (nonzero_preserved_under_eval hy h_alg_indep_apply), Polynomial.IsRoot, eval_option_mv_spec]
  exact h_analytic_on_nhd_2

theorem root_set_implies_bounded [Fintype τ] {y : τ → K} {g : ℕ} {a : K} (ha : a ∈ bounded_degree_root_set y g) : bounded_dependence_with_constant g y a := by
  classical
  unfold bounded_degree_root_set at ha
  obtain ⟨H, hH, ha⟩ := Finset.mem_biUnion.1 ha
  obtain ⟨-, h_alg_indep_apply, h_second_component_24⟩ := Finset.mem_filter.1 hH
  rw [Multiset.mem_toFinset, Polynomial.mem_roots', Polynomial.IsRoot, eval_option_mv_spec] at ha
  exact ⟨H, h_alg_indep_apply, h_second_component_24, ha.2⟩

theorem root_set_cardinality_bound_bounded_degree_root_sets [Fintype τ] (y : τ → K) (g : ℕ) :
    (bounded_degree_root_set y g).card ≤ (2 ^ (g + 1) + 1) ^ (g + 1) ^ (Fintype.card τ + 1) * g := by
  classical
  unfold bounded_degree_root_set
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ H ∈ (bounded_coefficient_monomial_finset (Option τ) g).filter (fun H => H ≠ 0 ∧ bounded_height_number_field_structure g H), (eval_poly_ring_hom y H).roots.toFinset.card
      ≤ ∑ _H ∈ (bounded_coefficient_monomial_finset (Option τ) g).filter (fun H => H ≠ 0 ∧ bounded_height_number_field_structure g H), g := by
        refine Finset.sum_le_sum fun H hH => ?_
        have h_second_component_24 := (Finset.mem_filter.1 hH).2.2
        refine (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans ?_)
        refine Polynomial.natDegree_map_le.trans ?_
        rw [natDegree_optionEquivLeft]
        exact (degreeOf_le_totalDegree H none).trans h_second_component_24.1
    _ ≤ (2 ^ (g + 1) + 1) ^ (g + 1) ^ (Fintype.card τ + 1) * g := by
        rw [Finset.sum_const, smul_eq_mul]
        refine Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans ?_)
        simpa using bounded_polynomial_card_bound (σ := Option τ) (e := g)

end bounded_degree_root_sets

open bounded_degree_root_sets growing_function_iteration_bounds in
theorem namespace_instance_derivation_height_main : bounded_degree_root_sets := by
  classical
  intro G G' left_kernel_of_one_minus_eps hT E g ι _ w hw hgen
  have hG := left_kernel_of_one_minus_eps.1
  have h_closed_bound : has_nat_size.entropy_admissibility G := hT.1
  have two_le : ∀ x, 2 * x + 2 ≤ G x := fun x => by
    have h1 : (x + 2) ^ 2 ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 := hG.2 x
    nlinarith
  set S := bounded_degree_root_set E.y g with hS
  set 𝒢 := S ∪ S.image (fun x : E.K => x⁻¹) with h𝒢
  have hgm : g ≤ G^[5] g := (Nat.le_add_right g 5).trans (iterate_growth_bound_growing_function_iteration_bounds hG g 5)
  have measurable_g : G g ≤ G^[5] g := by simpa using iterate_monotone_teichmuller_lift_construction_3 hG g (show 1 ≤ 5 by norm_num)
  have hcard : 𝒢.card ≤ G^[5] g := by
    have h1 : S.card ≤ G^[4] g := by
      refine (root_set_cardinality_bound_bounded_degree_root_sets E.y g).trans ((lift_G_bound hG g _).trans ?_)
      rw [show G^[4] g = G^[3] (G g) from Function.iterate_succ_apply G 3 g]
      refine (hG.1.iterate 3) ?_
      have := hw.1
      have := two_le g
      omega
    have h2 : 2 * G^[4] g ≤ G^[5] g := by
      have := two_le (G^[4] g)
      rw [show G^[5] g = G (G^[4] g) from Function.iterate_succ_apply' G 4 g]
      omega
    calc 𝒢.card ≤ S.card + (S.image fun x : E.K => x⁻¹).card := Finset.card_union_le _ _
      _ ≤ S.card + S.card := Nat.add_le_add_left Finset.card_image_le _
      _ ≤ G^[5] g := by omega
  have h_card_avoidance : ∀ x ∈ 𝒢, bounded_dependence_with_constant (G^[5] g) E.y x := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact evaluation_divisibility_monotone (root_set_implies_bounded hx) hgm
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      have implies_hecke_eigenvec_and_sl2_triple_3 := root_set_implies_bounded ha
      exact evaluation_divisibility_monotone (h_closed_bound.1 E g a a implies_hecke_eigenvec_and_sl2_triple_3 implies_hecke_eigenvec_and_sl2_triple_3).2.2.2.1 measurable_g
  have h_wm_formula : E.good_tuple_structure_truncated_gauge_approximation (G^[5] g) w := ⟨hw.1.trans hgm, hw.2.1.trans hgm, fun l => evaluation_divisibility_monotone (hw.2.2 l) hgm⟩
  obtain ⟨h, h_bounded_poly, height_bound_with_discriminant_height_and_lattice_definitions, existence_special_eigenvector⟩ := hT.2.2.1 E (G^[5] g) ι w 𝒢 h_wm_formula hgen ⟨hcard, h_card_avoidance⟩
  have gram_det_to_integrality : G (G^[5] g) ≤ G' g := by
    have := iterate_bound_under_domination left_kernel_of_one_minus_eps g (n := 6) (by norm_num)
    rwa [Function.iterate_succ_apply'] at this
  refine ⟨h, poly_degree_monotone_algebraic_independence_bounding h_bounded_poly gram_det_to_integrality, height_bound_with_discriminant_height_and_lattice_definitions, fun F _ w' hs hw' => ?_⟩
  obtain ⟨z, h_z_mem, hzw⟩ := existence_special_eigenvector F w' hs hw'
  refine ⟨z, fun a ha => ?_, fun l => (hzw l).2⟩
  have haS : a ∈ S := bounded_element_in_root_set E.indep ha
  have h_succ_le_pow_two : a ∈ z.A := h_z_mem a (Finset.mem_union_left _ haS)
  refine ⟨h_succ_le_pow_two, fun h0 frame_derivative_formula => ?_⟩
  have h_compat : a⁻¹ ∈ z.A := h_z_mem _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ haS))
  have hφ : z.φ ⟨a, h_succ_le_pow_two⟩ * z.φ ⟨a⁻¹, h_compat⟩ = 1 := by
    rw [← map_mul, ← map_one z.φ]
    congr 1
    exact Subtype.ext (mul_inv_cancel₀ h0)
  have hva : z.val a = z.φ ⟨a, h_succ_le_pow_two⟩ := by simp [bounded_height_framework.V.pointed_stalk_hom.val, h_succ_le_pow_two]
  rw [hva] at frame_derivative_formula
  rw [frame_derivative_formula, zero_mul] at hφ
  exact zero_ne_one hφ

end valuation_height_bounds_3.derivation_height_main
