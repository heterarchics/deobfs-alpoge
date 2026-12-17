import Proofs.weighted_approximation_bounds_3
import Proofs.differentiable_local_bound

open MeasureTheory Metric Filter Topology bounded_height_framework_2 bounded_height_framework_2.main_multivariable_approximation

namespace ideal_saturation_main_theorems
open differentiable_family_bounds

theorem abc_implies_compactness_subsequence_limit : full_assumptions_bundle_extended → compactness_subsequence_limit := fun z n Z h hh hb => by
  obtain ⟨Ω, root, a, ⟨o, -⟩, height_data_distance, m, tb⟩ := z.analytic_continuation_imaginary_axis n Z
  obtain ⟨-, s2, main_theorem_chain_2_main_implication_chains⟩ := z.analytic_solution_set n 0 0 Z Fin.elim0
  obtain ⟨a', ha⟩ := main_theorem_chain_2_main_implication_chains.exists
  have gp : ∀ a, ∀ q ∈ Z.matrix_factorization_consequence, 0 < Z.distance_p1X_2L a q.1 := fun a q h =>
    pow_pos (div_pos (norm_pos_iff.2 h.2) (pow_pos (add_pos_of_pos_of_nonneg two_pos (Finset.sum_nonneg fun _ _ => sq_nonneg _)) _)) _
  have h_teichmuller_rep := fun p (hp : p ∈ Z.matrix_factorization_consequence) => tb p hp p.2 (by simpa using gp a p hp)
  obtain ⟨g, σ, hσ, dg, lim⟩ := (z.cauchy_integral_torus_2 (n + 1) Ω o).2 (fun k q => h k (Fin.tail q, root q)) fun q hq => by
    obtain ⟨-, -, t, s, e, -⟩ := ha _ (m q hq).1
    have product_triple_homomorphism := gp a' _ (m q hq).1
    obtain ⟨r, poly_f, B, hB⟩ := hb _ t s _ (mem_ball_self product_triple_homomorphism)
    exact implies_loc (o.mem_nhds hq) height_data_distance.continuousOn (fun q hq => (m q hq).1) (s2 _ (m q hq).1 _ t s (mem_ball_self product_triple_homomorphism) e) product_triple_homomorphism poly_f (fun i => hh i _ t s)
      (fun i => ((z.cauchy_integral_torus_2 n _ isOpen_ball).1 _ (hh i _ t s)).2) hB
  refine ⟨fun p => g (Fin.cons p.2 p.1), σ, hσ, fun U t s => dg.comp (differentiableOn_fin_cons s.2.1) fun ξ hξ => (h_teichmuller_rep _ (s.2.2 ξ hξ)).1, fun p hp => ?_⟩
  have := lim.tendsto_at (h_teichmuller_rep p hp).1
  simpa only [(h_teichmuller_rep p hp).2, Fin.tail_cons] using this

end ideal_saturation_main_theorems
