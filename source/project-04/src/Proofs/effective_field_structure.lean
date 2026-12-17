import Proofs.empty_module_15
import Proofs.ideal_valuation_degree_bounds
import Proofs.valuation_integral_elements
set_option autoImplicit false
open MvPolynomial E291425 bounded_ackermann_dependence_framework
noncomputable section

namespace effective_complexity_bounds.K
namespace effective_field_structure
variable {g : ℕ} {c : dual_algebraic_closure_Q}
theorem ack_from_shift (h : fast_growing_bounds_algebraic.vanishing_ideal_cone_geometry g c) : dimension_parameters (g + 2) c :=
  polynomial_coefficient_height_bounds.algebraic_degree_monotone_polynomial_coefficient_height_bounds (h.imp fun _ a => ⟨a.1, a.2.1, fun i => by have := a.2.2.1 i; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this, a.2.2.2⟩)
theorem shift_to_base (h : dimension_parameters g c) : fast_growing_bounds_algebraic.vanishing_ideal_cone_geometry (U 1 g) c := by
  obtain ⟨p, a, b, l, e⟩ := polynomial_coefficient_height_bounds.algebraic_degree_iff_poly_bound.1 h
  have u : 2 ^ g ≤ U 1 g := ((fast_growing_bounds_algebraic.arithmetical_definability.a_le_t_minus_invR_times_J_t_eq_one le_rfl).trans (ack_le_ack (by omega) le_rfl : ack 4 g ≤ ack 6 g)).trans (A_le_U_shift (k := 1) (U_zero_identity g).ge)
  refine ⟨p, a, b.trans (U_lower_bound 1 g), fun i => ?_, e⟩
  have : (p.coeff i).natAbs ≤ polynomial_coefficient_height_bounds.parameter_q_positive p := by
    by_cases m : i ∈ p.support
    · exact Finset.single_le_sum (f := fun i => (p.coeff i).natAbs) (fun _ _ => Nat.zero_le _) m
    · simp [Polynomial.notMem_support_iff.1 m]
  rw [Int.abs_eq_natAbs]
  exact_mod_cast this.trans (l.trans u)
theorem build_step_result (g : ℕ) : ack 4 (g + 18) + 2 ≤ U 2 g := by
  have := ack_strictMono_right 4 (show g + 18 < g + 19 by omega)
  have := ack_strictMono_right 4 (show g + 19 < g + 20 by omega)
  have : ack 4 (g + 20) ≤ U 2 g := (ack_le_ack (by omega) (le_trans (by omega) (U_succ_lower_bound 0 g)) : ack 4 (g + 20) ≤ ack 6 (U 1 g)).trans
    (A_le_U_shift (k := 1) (c := 1) le_rfl)
  omega
end effective_field_structure
open effective_field_structure
theorem effective_field_structure_main : effective_field_structure := fun K σ _ _ _ _ _ g _ _ => by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap dual_algebraic_closure_Q K).injective
  have b := U_succ_lower_bound 0 g
  have u : U 1 (g + 1) ≤ U 2 g := lie_ideal_dimension_bounds (b := 0 + 1) (by omega)
  refine ⟨fast_growing_bounds_algebraic.arithmetical_definability.main_result_effective_bounds_proofs (T := trivial_spectrum_instance K) (fun _ => fast_growing_bounds_algebraic.arithmetical_definability.eq_relation_is_equivalence) fun _ _ => fast_growing_bounds_algebraic.arithmetical_definability.eq_relation_core_property,
    fast_growing_bounds_algebraic.arithmetical_definability.main_result_effective_bounds_proofs (T := nontrivial_valuation_subrings K) (fun w : {O : ValuationSubring K // O ≠ ⊤} => fast_growing_bounds_algebraic.iterated_sumset_valuation_filtration.coepp_transfer (v := w.1.valuation))
      fun w w' : {O : ValuationSubring K // O ≠ ⊤} => fast_growing_bounds_algebraic.iterated_sumset_valuation_filtration.combined_construction (fast_growing_bounds_algebraic.iterated_sumset_valuation_filtration.comap_uniformizer_surjectivity w.2) (fast_growing_bounds_algebraic.iterated_sumset_valuation_filtration.comap_uniformizer_surjectivity w'.2),
    fun _ => fast_growing_bounds_algebraic.arithmetical_definability.one_instance_implies_K_property (T := trivial_spectrum_instance K) (fun _ => fast_growing_bounds_algebraic.arithmetical_definability.eq_relation_is_equivalence) (fun _ _ => fast_growing_bounds_algebraic.arithmetical_definability.eq_relation_core_property) fun _ => uncountable_field_has_uncountably_many_elements, fun c h => ?_,
    fun c h => algebraMap_preserves_valuation.2 (shift_to_base h), fun S => ⟨fun h _ z _ z' e => h z z' fun P p => ?_, fun h z z' e => h () z () z' fun P Q p q => ?_⟩⟩
  · obtain ⟨c, rfl⟩ := complex_e_root (k := dual_algebraic_closure_Q) h
    exact ⟨c, ack_from_shift (algebraMap_preserves_valuation.1 h), rfl⟩
  · have t : ∀ P : MvPolynomial σ dual_algebraic_closure_Q, monomial_product_eval_multilinear_expansion_and_weighted_bounds (g + 1) P → fast_growing_bounds_algebraic.monomial_product_eval_multilinear_expansion_and_weighted_bounds (U 2 g) (map (algebraMap dual_algebraic_closure_Q K) (rename (co K σ).symm P)) := fun P p =>
      have p := p.multi_poly_index_map (by omega) (co K σ).symm.injective
      mv_poly_algebraMap_preserves_valuation.2 ⟨p.1.trans ((U_lower_bound 1 _).trans u), fun m => fast_growing_bounds_algebraic.tower_exp_and_integral_bounds.complex_ball_monotone (shift_to_base (p.2 m)) u⟩
    have : fast_growing_bounds_algebraic.ev z _ = fast_growing_bounds_algebraic.ev z _ ↔ fast_growing_bounds_algebraic.ev z' _ = fast_growing_bounds_algebraic.ev z' _ := e _ _ (t P (p.mono g.le_succ)) (t 0 (zero_polynomial_valuation_bound (by omega)))
    rw [eval_comp_ring_hom, eval_comp_ring_hom, eval_comp_ring_hom, eval_comp_ring_hom] at this
    simpa [rename_rename] using this
  · have s := mv_poly_valuation_diff_bound p q
    obtain ⟨D, d⟩ := reduction_map_lift_addMonoidHom (k := dual_algebraic_closure_Q) s
    rw [← d, mv_poly_algebraMap_preserves_valuation] at s
    have := build_step_result g
    have := e _ (monomial_product_eval_multilinear_expansion_and_weighted_bounds.multi_poly_index_map (P := D) ⟨s.1.trans (by omega), fun m => (ack_from_shift (s.2 m)).mono this⟩ (by omega) (co K σ).injective)
    rw [← eval_comp_ring_hom, ← eval_comp_ring_hom, d, fast_growing_bounds_algebraic.ev, fast_growing_bounds_algebraic.ev, map_sub, map_sub, sub_eq_zero, sub_eq_zero] at this
    exact this
end effective_complexity_bounds.K
