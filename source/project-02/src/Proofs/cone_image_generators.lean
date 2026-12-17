module
public import Proofs.weight_majorant_approximation
public import Proofs.weighted_sum_generators
public import Proofs.rank_invariant_group_action
import Proofs.cone_stabilized_degree
import Proofs.zmod_truncate_pairing
import Proofs.weighted_sum_degree_bound

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space probabilistic_independence_bounds
variable {p m : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W} [W.IsDense] (S : zeta_function_structure D) {γ : ℝ → ℝ≥0} {lam : ℝ≥0}
  {ι : ℕ ↪ ℕ} (ok : valid_encoding_structure_conditional_midpoint_protocol p γ lam)
namespace zeta_function_structure
include ok

theorem cone_image_nonempty_weighted_sum_generators_2 (g : transfer_structure_congruence p m) : convex_hull_like_set {y | Cone (S.shifted_embedding_minus γ lam ι '' {N | matrix_split_data g N}) y} := by
  refine ⟨.zero, fun c _ hx => .smul c hx, fun _ hx _ hy => .box hx hy, fun x hx y hy z hz => ?_⟩
  obtain ⟨d, implies_sieve_eventually, hx, hy, hz⟩ := ((eventually_stabilized_degree_proof g).and ((S.cone_limit_in ok hx).and
    ((S.cone_limit_in ok hy).and (S.cone_limit_in ok hz)))).exists
  exact (S.set_is_weighted_sum_generators_3 ok implies_sieve_eventually).add x hx y hy z hz

theorem cone_image_implies_property (g : transfer_structure_congruence p m) (y : W.M.F) (h : Cone (S.shifted_embedding_minus γ lam ι '' {N | matrix_split_data g N}) y) : sub_equiv_mapped_inductive y :=
  let ⟨_, implies_sieve_eventually, hy⟩ := ((eventually_stabilized_degree_proof g).and (S.cone_limit_in ok h)).exists
  S.element_of_satisfies ok implies_sieve_eventually hy

theorem exists_good_approximant (l : ℕ) {j : ℕ} (hj : j ≤ m + 1) : ∃ o, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (S.shifted_embedding_minus γ lam ι (span_scaled_element (probabilistic_independence_bounds.step_update (1 : transfer_structure_congruence p m) l) j)) o ∧
    ∀ N, (∃ j' ≤ j, N = span_scaled_element (probabilistic_independence_bounds.step_update (1 : transfer_structure_congruence p m) l) j') ∨ condition_at_index 1 l N →
      step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element (S.shifted_embedding_minus γ lam ι (span_scaled_element (probabilistic_independence_bounds.step_update (1 : transfer_structure_congruence p m) l) j)) o (S.shifted_embedding_minus γ lam ι N) := by
  have line : ∀ j' ≤ j, S.shifted_embedding_minus γ lam ι (span_scaled_element (probabilistic_independence_bounds.step_update (1 : transfer_structure_congruence p m) l) j') = S.G γ (m + 1) j' (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds l : finsupp_zmod_p_pow p m)) :=
    fun j' h => (S.fg_s_implies_s_eq (component_is_fg _ _)).trans (S.lift_of_component ok.pf holds_for_l (h.trans hj))
  obtain ⟨o, H_dominates_image, hN, on, step_bound_transfer⟩ := S.exists_order_with_support_and_bound (ι := ι) ok l hj
  rw [line j le_rfl]
  refine ⟨o, H_dominates_image, ?_⟩
  rintro N (⟨j', h, rfl⟩ | off)
  · exact line j' h ▸ step_bound_transfer j' h
  · obtain ⟨d, hd⟩ := S.exists_divisor_with_height_bound (ι := ι) ok off
    have Z_equiv := S.S_G_is ok.pf hj
    have atom_empty_support_2 := (Z_equiv.eqv.holds_operator_norm_indicator_properties (zmod_nat_indep (ι := ι) (l := l))).atom_in_empty_support (depends_on_special_element (Finset.mem_singleton_self _))
    rw [H_dominates_image.step_decomposition_iff, dist_symm_normed_cone_structure, inner_prod_disjoint_supports singleton_disjoint_from_erased (Z_equiv.phi_satisfies_property _ zmod_nat_indep) atom_empty_support_2 hd, dist_symm_normed_cone_structure,
      inner_prod_disjoint_supports singleton_disjoint_from_erased hN on hd, add_zero]

open Classical in
private theorem eventually_decomposition_of_S {N : bounded_val_structure p m} (h : fg_or_eventually N) : ∀ᶠ d in atTop, S.shifted_embedding_minus γ lam ι N =
    if N.FG then S.canonical_lift_to_function γ ι (N ⊓ low p m d) else S.canonical_lift_to_function γ ι (N ⊓ low p m d) ⊞₂ S.weight_majorant_definition γ lam ι m d := by
  rcases h with fg | cof
  · obtain ⟨d₀, le⟩ := fg_iff_bounded_support.1 fg
    filter_upwards [eventually_ge_atTop d₀] with d hd
    have mono : low p m d₀ ≤ low p m d := Finsupp.supported_mono (Set.Iio_subset_Iio hd)
    rw [ite_eq_left fg, S.fg_s_implies_s_eq fg, inf_eq_left.2 (le.trans mono)]
  · filter_upwards [eventually_forall_ge_atTop.2 cof] with d tail_span
    rw [ite_eq_right cof.eventually_in_submodule_implies_not_fg, S.decomposition_2 ok tail_span]

theorem holds_for_tag_elim : filtration_tag_submodule.rank_invariant_under_action (fun N : {N : bounded_val_structure p m // fg_or_eventually N} => S.shifted_embedding_minus γ lam ι N.1)
    fun (g : transfer_structure_congruence p m) N => ⟨map_4 g N.1, N.2.map_4 g⟩ := by
  classical
  intro g σ κ _ _ t a α
  obtain ⟨d, ⟨fix, -⟩, iterate_state⟩ := ((eventually_map_low_eq_low_module_map_teichmuller_2 g).and (eventually_all.2 fun i =>
    (S.eventually_decomposition_of_S (ι := ι) ok (a i).2).and (S.eventually_decomposition_of_S (ι := ι) ok ((a i).2.map_4 g)))).exists
  have move : ∀ N : bounded_val_structure p m, valuation_subring_ring_hom_quadratic_adjoin_valuation _ ι g • S.canonical_lift_to_function γ ι (N ⊓ low p m d) = S.canonical_lift_to_function γ ι (map_4 g N ⊓ low p m d) := fun N => by
    rw [S.fg_smul_eq_map ok.pf (fg_downward_closed (low_is_fg d) inf_le_right), map_preserves_inf_module_map_teichmuller, fix]
  have top : valuation_subring_ring_hom_quadratic_adjoin_valuation _ ι g • S.canonical_lift_to_function γ ι (low p m d) = S.canonical_lift_to_function γ ι (low p m d) := by rw [S.fg_smul_eq_map ok.pf (low_is_fg d), fix]
  have step_bound_transfer := fun N : bounded_val_structure p m => S.below_low_2 (ι := ι) (N := N ⊓ low p m d) ok inf_le_right
  simp only [fun i => (iterate_state i).1, fun i => (iterate_state i).2, map_preserves_fg]
  exact filtration_tag_submodule.weighted_sum_invariant_under_homomorphism (W.act.hom (valuation_subring_ring_hom_quadratic_adjoin_valuation _ ι g)) (W.log_bound_invariant _) (S.approximation_and_bound ok m d).1 top
    (fun i => move _) (fun i => move _)
    (fun i => ⟨step_bound_transfer _, step_bound_transfer _⟩) (fun i => ⟨step_bound_transfer _, step_bound_transfer _⟩) _ t α

end zeta_function_structure
end entropy_decomposition_determinant.module_map_teichmuller
