module
public import Proofs.bounded_approximation_structure
import Proofs.approximation_transfer_bounds
import Proofs.derivation_bound_propagation

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds Polynomial IntermediateField valuation_derivation_degree.V char_p_frobenius_coefficients
open bounded_height_framework.V.algebraic_independence_bounding
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

namespace global_covering_structure

variable {s : graph_data_with_weight_condition} {d : ℕ} {la : s.σ.Γ → bounded_by_Q s.σ.g d} {X : geometric_setup_linear_recurrence_and_polynomial_bounds s.σ.g d}
  {e : Fin (quadratic_in_m_t s.σ.g d) → X.K} {C : global_covering_structure la X e} {J : ℝ} {G : ℕ → ℕ} {b : ℕ}
  (hG : good_function_structure_probabilistic_independence_bounds G) (hs : s.model_bounded b) (h : C.bounded_approximation_structure J b)
include hG hs h

omit hs h in
private theorem iterate_bound_monotonicity_2 {x n k : ℕ} (hn : n ≤ 10 ^ 9) (hk : 1 ≤ k) (hx : x ≤ G^[n] b) :
    x ≤ iterated_99_composition^[k] G b :=
  hG.iterate_bound_monotone_fast_growing_iterate_bounds_3 (k := 1) (hG.bounded_iterate_implies_one_step hn hx) hk

omit hs in
private theorem relation_shift_by_eleven {c : s.σ.Γ} {w : X.K} {i : ℕ} (hw : C.bounded_approximation_predicate J c (G^[i] b) w) (c' : s.σ.Γ) :
    C.bounded_approximation_predicate J c' (G^[i + 11] b) w :=
  approximable_by_bounded_polys.trans hG hw ((h.eval_at_gamma c' c).mono (hG.weight_dominate i le_rfl)) ((h.eval2_at_gamma c' c).mono (hG.weight_dominate i le_rfl))

omit hs in
private theorem relation_at_iterate_fourteen (c c' : s.σ.Γ) : C.bounded_approximation_predicate J c (G^[14] b) (C.derivative_aeval_at_gamma c') :=
  approximable_by_bounded_polys.approx_aevalAeval hG (i := 4) ((h.eval_at_gamma c c').mono (hG.weight_dominate 4 le_rfl))
    ((h.eval2_at_gamma c c').mono (hG.weight_dominate 4 le_rfl)) ((make_size_from_height_scaled X.F J).poly_height_instance.derivative_size_bound hG (i := 0) (h.eqn_poly c'))

omit hs in
theorem bounded_approximation_structure.derivative_aeval_at_gamma (c c' : s.σ.Γ) : C.bounded_approximation_predicate J c (iterated_99_composition G b) (C.derivative_aeval_at_gamma c') :=
  (relation_at_iterate_fourteen hG h c c').mono (iterate_bound_monotonicity_2 hG (k := 1) (by norm_num) le_rfl le_rfl)

omit hs in
private theorem relation_at_iterate_seven (c : s.σ.Γ) (η : s.extended_vertex_type) : C.bounded_approximation_predicate J c (G^[7] b) (C.eta_map η) := by
  rcases η with c' | v
  · exact (h.eval_at_gamma c c').mono (hG.weight_dominate 7 le_rfl)
  · have hπ : C.bounded_approximation_predicate J c (G^[5] b) (aeval (C.eval_at_gamma s.σ.base_point_of_sigma) C.π) :=
      approximable_by_bounded_polys.aeval hG (i := 0) (h.eval_at_gamma c _) h.poly
    have ha : (make_size_from_height_scaled X.F J).size (C.a v.1.2.1) ≤ G^[5] b := hG.weight_dominate 5 (h.value _)
    have hd : (make_size_from_height_scaled X.F J).size (C.a v.1.2.2 - C.a v.1.2.1) ≤ G^[6] b :=
      hG.up ((make_size_from_height_scaled X.F J).norm_sub_le_of_le_padic_norm_bounds_and_embeddings hG (i := 0) (h.value _) (h.value _)) (by omega)
    exact approximable_by_bounded_polys.div_at_succ hG (approximable_by_bounded_polys.sub_2 hG hπ (approximable_by_bounded_polys.const ha)) (approximable_by_bounded_polys.const hd)

private theorem relation_at_iterate_fifteen (c : s.σ.Γ) (η : s.extended_vertex_type) : C.bounded_approximation_predicate J c (G^[15] b) (C.zeta_map η) := by
  rcases η with c' | v
  · exact approximable_by_bounded_polys.pow hG (relation_at_iterate_fourteen hG h c c') (hG.up (hs.model.degree_param_bound hG (i := 0)) (by omega))
  · have hr : ∀ q, (make_size_from_height_scaled X.F J).size (tree_data_witt_verschiebung_filtration_2.cross_ratio_quadruple C.a q) ≤ G^[2] b := fun q => by
      unfold tree_data_witt_verschiebung_filtration_2.cross_ratio_quadruple
      exact (size_div_le_add _ _).trans (hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings ((make_size_from_height_scaled X.F J).norm_sub_le_of_le_padic_norm_bounds_and_embeddings hG (i := 0) (h.value _) (h.value _))
        ((make_size_from_height_scaled X.F J).norm_sub_le_of_le_padic_norm_bounds_and_embeddings hG (i := 0) (h.value _) (h.value _)))
    have hp := (make_size_from_height_scaled X.F J).determinant_size_bound hG (hG.up (hG.fin_card_le_iterated_growth (i := 0) hs.branch.values) (by omega)) hr v
    exact (approximable_by_bounded_polys.aeval hG (i := 7) (relation_at_iterate_seven hG h c (.inr v)) hp).mono (hG.up le_rfl (by omega))

private theorem relation_at_iterate_fifty_five (c : s.σ.Γ) (η : s.extended_vertex_type) {k : ℕ} (hk : k ≤ G^[5] b) {t : X.K}
    (ht : X.membership_with_approximation J e (la s.σ.base_point_of_sigma) k (G^[5] b) t) : C.bounded_approximation_predicate J c (G^[55] b) ((C.build_frame η).triv k t) := by
  have hE : (make_size_from_height_scaled X.F J).half_module.size (C.G s.σ.base_point_of_sigma) ≤ G^[15] b := hG.weight_dominate 15 (h.eqn_poly _)
  have hr := (C.affine_open_contains_evaluation_range s.σ.base_point_of_sigma).poly_c_g_satisfies_condition.derivation_iterated_bound hG hE (dual_derivation X.F X.x)
    ((relation_at_iterate_seven hG h s.σ.base_point_of_sigma η).mono (hG.up le_rfl (by omega)))
  have hk' : k ≤ G^[41] b := hG.up hk (by omega)
  have hM : C.bounded_approximation_predicate J s.σ.base_point_of_sigma (G^[41] b) (C.zeta_map η) :=
    (relation_at_iterate_fifteen hG hs h s.σ.base_point_of_sigma η).mono (hG.up le_rfl (by omega))
  have hw := approximable_by_bounded_polys.mul hG (i := 43)
    (approximable_by_bounded_polys.mul hG (i := 42) (ht.small.mono (hG.up le_rfl (by omega))) (approximable_by_bounded_polys.pow hG hM hk'))
    ((approximable_by_bounded_polys.pow hG (approximable_by_bounded_polys.inv_2 hr) hk').mono (hG.up le_rfl (by omega)))
  have heq : (C.build_frame η).triv k t = t / dual_derivation X.F X.x (C.eval_at_gamma s.σ.base_point_of_sigma) ^ k * C.zeta_map η ^ k *
      (dual_derivation X.F X.x (C.eta_map η) / dual_derivation X.F X.x (C.eval_at_gamma s.σ.base_point_of_sigma))⁻¹ ^ k := by
    obtain ⟨h1, h2⟩ := C.frame_valuation_at_x η
    have h0 := (C.affine_open_contains_evaluation_range s.σ.base_point_of_sigma).ne_zero_of_equiv.2.2
    have hq := right_ne_zero_of_mul_eq_one h2
    have hT := eq_inv_of_mul_eq_one_left h2
    simp only [Frame.triv_apply, global_covering_structure.build_frame]
    rw [hT]
    field_simp
    ring
  rw [heq]
  exact relation_shift_by_eleven hG h (i := 44) hw c

theorem bounded_approximation_structure.triv (c : s.σ.Γ) (η : s.extended_vertex_type) {k : ℕ} (hk : k ≤ b) {t : X.K}
    (ht : X.membership_with_approximation J e (la s.σ.base_point_of_sigma) k b t) : C.bounded_approximation_predicate J c (iterated_99_composition^[3] G b) ((C.build_frame η).triv k t) :=
  (relation_at_iterate_fifty_five hG hs h c η (hG.weight_dominate 5 hk) (ht.mono (hG.weight_dominate 5 le_rfl))).mono
    (iterate_bound_monotonicity_2 hG (k := 3) (by norm_num) (by norm_num) le_rfl)

theorem bounded_approximation_structure.scalar_family_evaluation (c : s.σ.Γ) (η : s.extended_vertex_type) {f : fiber_index_type s.σ.g → X.K}
    (hf : ∀ a, X.membership_with_approximation J e (la s.σ.base_point_of_sigma) a.1.1 b (f a)) (a : extended_fiber_index s.σ.g) :
    C.bounded_approximation_predicate J c (iterated_99_composition^[4] G b) (C.scalar_family_evaluation f η a) := by
  refine approximable_by_bounded_polys.mono ?_ (iterate_bound_monotonicity_2 hG (n := 55) (k := 4) (by norm_num) (by norm_num) le_rfl)
  rcases a with a | _ | _
  · exact relation_at_iterate_fifty_five hG hs h c η (exp_decay_monotone_bound hG (i := 0) hs.model.genus_2 a.1) ((hf a).mono (hG.weight_dominate 5 le_rfl))
  · exact (h.eval2_at_gamma c _).mono (hG.weight_dominate 55 le_rfl)
  · exact (relation_at_iterate_fifteen hG hs h c η).mono (hG.up le_rfl (by omega))

end global_covering_structure

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
