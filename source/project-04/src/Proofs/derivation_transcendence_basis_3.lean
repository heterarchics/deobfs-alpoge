import Proofs.bounded_degree_composition
import Proofs.finite_rank_valuation
set_option autoImplicit false

noncomputable section
namespace transcendence_main_conjectures.span_power_intermediate_field
open GT derivation_approximation_framework transcendence_bounded_freeness.dual_pair_separation.J
open IntermediateField (adjoin adjoin_le_iff subset_adjoin)
variable {k K : Type} [Field k] [Field K] [Algebra k K] {m : ℕ}

theorem derivation_element_in_span {n : ℕ} {D : Fin n → Derivation k K K} {g : K} (h : integrality_condition_valuation_transcendence D m g) : g ∈ cubic_rational_function_identity D m := pred_intersection_iff.2 fun O o => by
  obtain ⟨a, u, e⟩ := h O o.1 o.2
  refine ⟨fun i => u i, fun i => (u i).2, ?_⟩
  rw [one_mul, ← map_pow]
  exact (O.valuation_le_iff _ _).2 ⟨a, e.symm⟩

theorem tag_of (m0 : 0 < m) (h : growth_parameters k K m) : orbit_quotient_type m k K := by
  obtain ⟨σ, _, _, z, D, teichmuller_rep_eval, g, degree_bound_s, hg⟩ := h
  have e := (Fintype.equivFin σ).symm
  have r : ∀ a, full_diophantine_data D m (fun _ => 1) a → integrality_condition_valuation_transcendence (D ∘ e) m a := fun a ha => gt_degree_membership fun O o => by
    obtain ⟨u, hu, le⟩ := ha O o
    refine ⟨u ∘ e, fun i => hu _, ?_⟩
    rwa [show wronskian_det_derivation_valuation_bounds_6 (D ∘ e) (u ∘ e) = wronskian_det_derivation_valuation_bounds_6 D u from Matrix.det_submatrix_equiv_self e (Matrix.of fun a b => D a (u b))]
  refine ⟨_, z ∘ e, D ∘ e, m, g, (isTranscendenceBasis_equiv e).2 teichmuller_rep_eval.tb, Matrix.ext fun a b => (teichmuller_rep_eval.dual _ _).trans ?_, m0, le_rfl, degree_bound_s,
    r g fun O o => (hg O o).mono ((inv_le_one₀ (height_pos_derivation_approximation_framework z O)).2 (height_one_le_derivation_approximation_framework z O)), fun i => ?_⟩
  · simp [Matrix.one_apply]
  · rw [mul_comm]
    exact r _ fun O o => (hg O o).smul ((mul_inv_le_iff₀ (height_pos_derivation_approximation_framework z O)).2 ((valuation_le_height z O (e i)).trans_eq (one_mul _).symm))

theorem main_theorem_from_hypothesis_ramification_and_field_transfer (main_result_assembly_valuation_subring_algebra_extension_invariance : derivation_approximation_framework.limit_system_def) : transcendence_main_conjectures.auxiliary_implication_prop := by
  intro bdd N
  choose m₀ hm using bdd
  obtain ⟨m, m0, mm⟩ : ∃ m > 0, ∀ n ≤ N, m₀ n ≤ m := ⟨∑ n ∈ Finset.range (N + 1), m₀ n + 1, Nat.succ_pos _, fun n h =>
    (Finset.single_le_sum (f := m₀) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le h))).trans (Nat.le_succ _)⟩
  refine ⟨m, fun k K _ _ _ _ _ t gt => tag_of m0 ?_⟩
  obtain ⟨fg, n, z, D, _, _, tb, quotient_finite_rank, -⟩ := id gt
  have nN : n ≤ N := by
    rw [← tb.cardinalMk_eq_trdeg, Cardinal.mk_fin] at t
    exact_mod_cast t
  have gen : ∀ B : IntermediateField k K, (∀ g ∈ cubic_rational_function_identity D m, ∀ g' ∈ cubic_rational_function_identity D m, g / g' ∈ B) → ∀ x, x ∈ B := fun B hB x =>
    ((hm n m (mm n nN) k K z D derivation_approximation_framework.span_power_intermediate_field.property_transfer_to_module gt tb quotient_finite_rank).ge.trans (adjoin_le_iff.2 (by
      rintro _ ⟨g, g', r, r', rfl⟩
      exact hB g (derivation_element_in_span r) g' (derivation_element_in_span r')))) IntermediateField.mem_top
  refine (main_result_assembly_valuation_subring_algebra_extension_invariance k K fg (Fin n) z D ⟨fg, tb, fun a b => congrFun (congrFun quotient_finite_rank a) b⟩ m).2.2.2.1.2 ⟨fun b => ?_,
    ⟨fun x => isAlgebraic_algebraMap (⟨x, gen _ (fun g r g' r' => subset_adjoin _ _ (Set.mem_setOf.2 ⟨g, r, g', r', rfl⟩)) x⟩ :
      adjoin k {a | ∃ g ∈ cubic_rational_function_identity D m, ∃ g' ∈ cubic_rational_function_identity D m, a = g / g'})⟩⟩
  rcases Nat.eq_zero_or_pos n with rfl | p
  · exact one_ne_zero ((Submodule.eq_bot_iff _).1 b 1 (derivation_element_in_span fun O _ _ => ⟨1, Fin.elim0, by simp⟩))
  · obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 (gen ⊥ (fun g r g' _ => by
      rw [(Submodule.eq_bot_iff _).1 b g r, zero_div]
      exact zero_mem _) (z ⟨0, p⟩))
    exact tb.1.transcendental ⟨0, p⟩ (by rw [← hc]; exact isAlgebraic_algebraMap c)
end transcendence_main_conjectures.span_power_intermediate_field
