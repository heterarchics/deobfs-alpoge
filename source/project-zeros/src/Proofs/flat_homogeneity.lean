module

public import Proofs.rank_one_bound_additivity
public import Proofs.neron_invariance_limit
public import Proofs.flat_partition_nonempty
public import Proofs.cardinality_decomposition
public import Proofs.entropy_fiber_integrability
public import Proofs.nonempty_solution_fiber

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber

theorem flat_nonempty_witness (F : Flat) (hF : F.diophantine_approximation_main_4) : Nonempty (mass_1_flat_structure F) := by
  obtain ⟨r, hr, h_approx_cond_14⟩ := exists_global_limit F
  have h0 : rank_function_axioms r := ⟨h_approx_cond_14, hr.move, hr.Z_F_property, hr.add⟩
  obtain ⟨ρ⟩ := r.nonempty_solution_set_indexed_norm_entropy_fiber
  obtain ⟨m⟩ := h0.nonempty_type_exists ρ
  refine ⟨⟨m.W.N, h0.top_val m, m.F, h0.perm_invariant_sum m, h0.normal_form_exists m, h0.add' m,
    admissible_path_product_multiplicativity_holds h0 m fun _ _ hd => flat_partition_nonempty hF hr h0 hd, ?_⟩⟩
  intro σ κ _ _ _ s I E hs U hU
  obtain ⟨w⟩ := flat_partition_nonempty hF hr h0 (disjoint_empty_right I)
  obtain ⟨V, hVU, hV, hmem⟩ := mem_nhds_iff.1 hU
  refine mem_of_superset (eventually_curry_iff.2 ?_) (Set.preimage_mono hVU)
  filter_upwards [tendsto_log_expression_indexed_norm_entropy_fiber_3 h0 m w.A s ⟨fun i => ⟨(hs.1 i).1, (hs.1 i).2.1⟩, hs.2⟩
    (hV.mem_nhds hmem), eventually_gt_atTop 0] with L hL l_pos
  rcases isEmpty_or_nonempty σ with hσ | hσ
  · simp only [Fintype.card_eq_zero, Nat.cast_zero, zero_mul] at hL
    exact .of_forall fun j => by simpa [cardinality_weighted_objective] using hL
  have t := ((hr.pairing_map hF s I E hs (Nat.cast_pos.2 l_pos)).sub_const
    ((L : ℝ) * Real.log (Fintype.card σ))).const_mul (Fintype.card σ : ℝ)
  rw [← mul_sub] at t
  exact (t.congr fun j => by simp only [cardinality_weighted_objective]; ring) (hV.mem_nhds hL)

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
