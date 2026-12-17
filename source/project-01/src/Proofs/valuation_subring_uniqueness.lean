import Proofs.good_valuation_transfer
import Proofs.valuation_subring_ordering
set_option autoImplicit false

namespace ideal_saturation_main_theorems.B
open MvPolynomial
theorem good_valuation_uniqueness_from_ambient_hypotheses : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → derivation_bound_statement → uniqueness_of_good_valuation := fun o go N n d K R _ _ _ _ O π I x adjugate_times_eval ir ex_mem_degree_sum sum_is_type_fn d_dx2 d' I' x' V V' md' subspace_rank_closure h_specialized_dim specialized_dimension gt g g' => by
  obtain ⟨n', z, D, -, -, tb, du, -⟩ := gt.2
  obtain rfl : n' = n := by simpa [specialized_dimension] using tb.cardinalMk_eq_trdeg
  have f : derivation_approximation_framework.tangent_space_structure (k := K) z D := ⟨gt.1, tb, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩
  obtain ⟨ρ, poly_f, a, b⟩ := go N n' d K R O π I x adjugate_times_eval ir ex_mem_degree_sum sum_is_type_fn d_dx2 V z D g f
  obtain ⟨ρ', rho_preserves_integral_subring, a', b'⟩ := go N n' d' K R O π I' x' adjugate_times_eval ir md' subspace_rank_closure h_specialized_dim V' z D g' f
  have fiber_over_set : ∀ J y W, kahler_metric_condition (N := N) (R := R) π J y W → ∀ c ∈ O, algebraMap K R c ∈ W := fun J y W k c m => by
    obtain ⟨-, q, -, -, -, s, -⟩ := k.2.2.2 0 W.zero_mem
    obtain ⟨l, -⟩ := not_forall.1 (show ¬ truncation_cone_approximation _ q from s)
    simpa using (k.2.2.1 (C ⟨c, m⟩) 0 l (isHomogeneous_C _ _)).1
  have h : ∀ m q, derivation_approximation_framework.full_data_transcendence_bounded_freeness D m (fun _ => 1) q → (V.valuation q ≤ V.valuation ρ ^ m ↔ V'.valuation q ≤ V'.valuation ρ' ^ m) := fun m q r =>
    ⟨fun l => (b m q r l V' (fiber_over_set _ _ _ g')).elim fun u k => k.2.trans ((one_mul _).trans_le (pow_le_pow_left' (a' u k.1) m)),
      fun l => (b' m q r l V (fiber_over_set _ _ _ g)).elim fun u k => k.2.trans ((one_mul _).trans_le (pow_le_pow_left' (a u k.1) m))⟩
  have sigma_tendsto_at_top := fun y : R => (o.sigma_tendsto_at_top K R gt.1 _ z D f _ ![y]).1 gt
  exact le_antisymm (diophantine_approximation_and_covering.le rho_preserves_integral_subring g'.1 g'.2.1 sigma_tendsto_at_top h) (diophantine_approximation_and_covering.le poly_f g.1 g.2.1 sigma_tendsto_at_top fun m q r => (h m q r).symm)
end ideal_saturation_main_theorems.B
