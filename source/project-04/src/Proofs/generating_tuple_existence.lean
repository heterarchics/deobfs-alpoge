import Proofs.derivation_filtration
import Proofs.submodule_valuation_bound
import Proofs.valuation_bound_generation
set_option autoImplicit false

open Set transcendence_bounded_freeness.dual_pair_separation.J

namespace derivation_approximation_framework.wronskian_derivation_frames

theorem conditional_generating_tuple_existence (derivation_valuation_trivial_action_consequence : derivation_approximation_framework.derivation_trivial_action_derivation_approximation_framework) (ch : derivation_approximation_framework.valuation_ring_division_property) : derivation_approximation_framework.existence_of_generating_tuple_derivation_approximation_framework := by
  intro F K _ _ _ _ fg κ _ _ y D teichmuller_rep_eval m m0 a a0 n g hg
  obtain ⟨Z₀, morphism_evaluation_at_points⟩ := id fg
  obtain ⟨M, x, b, X, u, h1, h2, h3⟩ := valuation_bound_construction.finite_generation_with_valuation_bound (F := F) (α := (l : ℕ) × (Fin l → K) × (κ → K) × (Fin l → ℤ))
    (fun O _ _ _ s => valuation_submodule_bounds.valuation_prod_subset_bound O s) (fun u => elliptic_curve_data_elliptic_curve_group_law (Option.elim · 1 u.2.1) a 1 u.2.1 u.2.2.1 u.2.2.2 ∧ wronskian_det_derivation_valuation_bounds_6 D u.2.2.1 ≠ 0)
    (fun u => range u.2.1 ∪ range fun j => g j / log_cubed_bound D u.2.1 u.2.2.1 ^ m) (fun _ => (finite_range _).union (finite_range _)) (fun O o => by
      obtain ⟨v, fatou_component, k⟩ := valuation_bound_construction.uniform_valuation_bound_valuation_bound_construction O (wronskian_det_derivation_valuation_bounds_6 D) g fun j => derivation_valuation_trivial_action_consequence F K fg κ y D teichmuller_rep_eval m m0 _ (pred_intersection_iff.1 (hg j)) O o
      obtain ⟨l, e, h, δ, c, e_maps_into_O, ring_int_embedding, q⟩ := ch F K fg κ y D teichmuller_rep_eval O o a a0 v fatou_component
      exact ⟨⟨l, e, h, δ⟩, ⟨c, ring_int_embedding⟩, union_subset (range_subset_iff.2 e_maps_into_O) (range_subset_iff.2 (k _ q))⟩)
    ((finite_range y).union Z₀.finite_toSet)
  obtain ⟨L, hL⟩ := Finite.exists_le fun i => (u i).1
  choose e e1 e2 eval_rename_sum_inr_eq_aeval_map using fun i => valuation_bound_construction.pad_to_width (hL i) (u i).2.1
  choose δ hδ using fun i => eval_rename_sum_inr_eq_aeval_map i (u i).2.2.2
  refine ⟨M, x, (insert_subset_insert subset_union_left).trans h1, top_le_iff.1 (morphism_evaluation_at_points.ge.trans (IntermediateField.adjoin.mono _ _ _
    ((subset_union_right.trans (subset_insert _ _)).trans h1))), b, L, X, e, fun i => (u i).2.2.1, δ, fun i => ?_, h3⟩
  obtain ⟨⟨c, ring_int_embedding⟩, x0, t⟩ := h2 i
  refine ⟨⟨⟨x0, fun j => ?_⟩, ⟨mul_one (X i) ▸ t 1 (.inl rfl), fun j => t _ (insert_subset_insert subset_union_left (e1 i j))⟩,
    c.mon.1.trans (hδ i), fun r => ?_⟩, ring_int_embedding, fun j => ?_⟩
  · rcases e1 i j with z | ⟨r, z⟩
    · exact z ▸ one_ne_zero
    · exact z ▸ c.ne.2 r
  · obtain ⟨A, hA⟩ := c.mon.2 r
    exact (eval_rename_sum_inr_eq_aeval_map i A).imp fun _ z => hA.trans z
  · rw [mul_div_assoc, log_cubed_bound, e2]
    exact t _ (.inr (.inr ⟨j, rfl⟩))

end derivation_approximation_framework.wronskian_derivation_frames
