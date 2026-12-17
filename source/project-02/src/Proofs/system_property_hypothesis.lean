import Proofs.derivation_subring_properties

namespace bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy
open valuation_derivation_degree.V
open scoped Classical

theorem system_from_hypothesis (h : level_6_prop) : valuation_approximation_hierarchy.System := by
  intro K L _ _ _ _ _ _ W hW f hf x u hu hD s hs
  obtain ⟨index_map_fin2_to_fin7, hb⟩ := (h.basic K L W hW).2.2.2.2 x
  obtain ⟨l1, -, H1_pi_plus_terms_le_exp_T, cp_log_q_times_H1_pi_le_q_times, -⟩ := h.valuation_subring_set K L W hW f hf _ index_map_fin2_to_fin7
  obtain ⟨φ, m, mU, tr⟩ : ∃ φ ∈ ({f, f⁻¹} : Set L), φ ∈ core_K_indexed W x ∧ Transcendental K φ :=
    ((core_K_indexed W x).mem_or_inv_mem f).elim (fun a => ⟨f, .inl rfl, a, hf⟩) fun a =>
      ⟨f⁻¹, .inr rfl, a, fun b => hf (IsAlgebraic.inv_iff.1 b)⟩
  obtain ⟨G, g1, g2⟩ := h.finite K L W hW φ tr
  have l := l1 φ m mU
  have cl : integral_closure_gen_valuation_ring_axioms W.toSubring φ ≤ center_subring W f (core_K_indexed W x) := fun z hz =>
    (l z).2 ⟨1, Subring.one_mem _, map_one _, by rwa [one_mul]⟩
  have gc : gen W.toSubring {φ} ≤ integral_closure_gen_valuation_ring_axioms W.toSubring φ := fun z hz =>
    mem_adjoin_iff_isIntegral_valuation_ring_axioms.2 (isIntegral_algebraMap (x := (⟨z, hz⟩ : gen W.toSubring {φ})))
  have cg : integral_closure_gen_valuation_ring_axioms W.toSubring φ ≤ gen W.toSubring ((insert φ G : Finset L) : Set L) := fun z hz => by
    have := g2 z hz
    clear hz
    induction this using Submodule.span_induction with
    | mem y hy => exact mem_gen_of_mem_set (by simp [Finset.mem_coe.1 hy])
    | zero => exact Subring.zero_mem _
    | add y z _ _ a b => exact Subring.add_mem _ a b
    | smul a y _ b => exact Subring.mul_mem _ (gen_mono_x le_rfl (by simp) a.2) b
  refine shifted_inclusion_derivation.build_covering_data (R := W.toSubring) hu (fun z hz => (hb z).2.1.1 (H1_pi_plus_terms_le_exp_T hz)) hD (insert φ G)
    (le_trans (gen_le_iff.2 ⟨fun a ha => gc (algebra_map_mem_gen ha), fun z hz => ?_⟩) cl) (fun z hz => ?_) s hs
  · rcases Finset.mem_insert.1 hz with rfl | hz
    exacts [gc (mem_gen_of_mem_set rfl), g1 hz]
  · obtain ⟨σ, a, b, c⟩ := (l z).1 hz
    exact ⟨σ, cg a, fun e => by simp [e] at b, cp_log_q_times_H1_pi_le_q_times σ (cl a) b, cg c⟩

end bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy
