module

public import Proofs.smoothed_function_bounds
public import Proofs.involution_equivalence

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.equivalence_correlation_flat_eval

abbrev active_element_subtype (I : Finset Nat_index_type) : Type := {x : path_x Nat_index_type // is_valid_indexed_element I x}
abbrev active_positive_weighted_pair (I : Finset Nat_index_type) : Type := {p : path_x Nat_index_type × ℝ // is_valid_indexed_element I p.1 ∧ 0 < indexed_norm I p.1}
abbrev invariant_point_nearby (I : Finset Nat_index_type) : Type := active_element_subtype I ⊕ active_positive_weighted_pair I

open Classical in
def extend_by_branch (I : Finset Nat_index_type) (x : path_x Nat_index_type) : invariant_point_nearby I :=
  .inl (if h : is_valid_indexed_element I x then ⟨x, h⟩ else ⟨path_x.integrable_zero_2, constant_is_step_function I⟩)

open Classical in
def embed_weighted_pair (I : Finset Nat_index_type) (x : path_x Nat_index_type) (b : ℝ) : invariant_point_nearby I :=
  if h : is_valid_indexed_element I x ∧ 0 < indexed_norm I x then .inr ⟨(x, b), h⟩ else extend_by_branch I path_x.integrable_zero_2

variable {F F' : Flat} {I : Finset Nat_index_type} {x : path_x Nat_index_type}

theorem extend_formula (hx : is_valid_indexed_element I x) : extend_by_branch I x = .inl ⟨x, hx⟩ := by
  rw [extend_by_branch, dif_pos hx]

theorem extend_index_of_mem_right (hx : is_valid_indexed_element I x) (hσ : 0 < indexed_norm I x) (b : ℝ) :
    embed_weighted_pair I x b = .inr ⟨(x, b), hx, hσ⟩ := by
  rw [embed_weighted_pair, dif_pos ⟨hx, hσ⟩]

abbrev triple_nat : Type := ℕ × ℕ × ℕ
abbrev ad_surjective : Ultrafilter triple_nat := ultrafilter_prod big_theorem (ultrafilter_prod big_theorem big_theorem)
abbrev iterated_ultrafilter_prod : Ultrafilter (ℕ × triple_nat) := ultrafilter_prod big_theorem ad_surjective

theorem eventually_prod_filter_lift {p : triple_nat → Prop}
    (h : ∀ᶠ n in atTop, ∀ᶠ Ξ in atTop, ∀ᶠ j in (big_theorem : Filter ℕ), p (n, Ξ, j)) :
    ∀ᶠ σ in (ad_surjective : Filter triple_nat), p σ :=
  product_ultrafilter_eventually.2 <| h.filter_mono filter_le_at_top |>.mono fun _ hn =>
    product_ultrafilter_eventually.2 (hn.filter_mono filter_le_at_top)

theorem eventually_prod_filter_lift_with_nat {p : ℕ × triple_nat → Prop}
    (h : ∀ m, ∀ᶠ n in atTop, ∀ᶠ Ξ in atTop, ∀ᶠ j in (big_theorem : Filter ℕ), p (m, n, Ξ, j)) :
    ∀ᶠ z in (iterated_ultrafilter_prod : Filter (ℕ × triple_nat)), p z :=
  product_ultrafilter_eventually.2 (.of_forall fun m => eventually_prod_filter_lift (h m))

theorem tendsto_third_coord : Tendsto (fun σ : triple_nat => σ.2.2) ad_surjective big_theorem :=
  (tendsto_snd_product_filter big_theorem big_theorem).comp (tendsto_snd_product_filter _ _)

theorem tendsto_third_coord_prod : Tendsto (fun z : ℕ × triple_nat => z.2.2.2) iterated_ultrafilter_prod big_theorem :=
  tendsto_third_coord.comp (tendsto_snd_product_filter _ _)

theorem tendsto_third_coord_atTop : Tendsto (fun σ : triple_nat => σ.2.2) ad_surjective atTop :=
  tendsto_third_coord.mono_right filter_le_at_top

theorem tendsto_snd_snd_snd_atTop_prod : Tendsto (fun z : ℕ × triple_nat => z.2.2.2) iterated_ultrafilter_prod atTop :=
  tendsto_third_coord_prod.mono_right filter_le_at_top

theorem eventually_card_le_third_coord (I : Finset Nat_index_type) :
    ∀ᶠ z in (iterated_ultrafilter_prod : Filter (ℕ × triple_nat)), #I ≤ z.2.2.2 :=
  tendsto_snd_snd_snd_atTop_prod.eventually_ge_atTop _

theorem inv_succ_mem_Ioc (m : ℕ) : (1 / (m + 1) : ℝ) ∈ Set.Ioc (0 : ℝ) 1 :=
  ⟨by positivity, (div_le_one (by positivity)).2 (by simp)⟩

def flat_apply_sigma (F : Flat) (I : Finset Nat_index_type) (p : active_positive_weighted_pair I) (σ : triple_nat) : weighted_family (evaluation_continuity_factorization I σ.2.2) :=
  flat_threshold_construction F I p.1.1 p.1.2 (1 / (σ.1 + 1)) σ.2.1 σ.2.2

def height_bind_le (F : Flat) (I : Finset Nat_index_type) : invariant_point_nearby I → ∀ z : ℕ × triple_nat, weighted_family (evaluation_continuity_factorization I z.2.2.2)
  | .inl y, z => canonical_energy_state I z.2.2.2 y
  | .inr p, z => indexed_family_evaluation (flat_apply_sigma F I) p z

def flat_map_from_index (F : Flat) (I : Finset Nat_index_type) (c : invariant_point_nearby I) (z : ℕ × triple_nat) : weighted_family (evaluation_continuity_factorization I z.2.2.2) :=
  (height_bind_le F I c z).swap_parity_below_bound

theorem flat_map_eq_of_mem (hx : is_valid_indexed_element I x) (z : ℕ × triple_nat) : height_bind_le F I (extend_by_branch I x) z = canonical_energy_state I z.2.2.2 x := by
  rw [extend_formula hx]; rfl

theorem flat_map_equiv_of_mem (hx : is_valid_indexed_element I x) (z : ℕ × triple_nat) :
    (flat_map_from_index F I (extend_by_branch I x) z).Eqv (canonical_energy_state I z.2.2.2 x) := by
  rw [flat_map_from_index, flat_map_eq_of_mem hx]; exact opaque_theorem_10

theorem zero_is_valid_truncated_gauge_approximation (z : ℕ × triple_nat) : (height_bind_le F I (extend_by_branch I path_x.integrable_zero_2) z).witt_vector_construction := by
  rw [flat_map_eq_of_mem (constant_is_step_function I)]; exact property_holds_for_default

theorem flat_map_default_extracted_nonzero (z : ℕ × triple_nat) : (flat_map_from_index F I (extend_by_branch I path_x.integrable_zero_2) z).witt_vector_construction :=
  have h := flat_map_equiv_of_mem (F := F) (constant_is_step_function I) z
  ⟨h.1.trans property_holds_for_default.1, property_holds_for_default.2.trans h.2⟩

theorem first_component_eq_projection (c : invariant_point_nearby I) (z : ℕ × triple_nat) : (flat_map_from_index F I c z).swap_parity_below_bound = height_bind_le F I c z :=
  involution_is_idempotent _

theorem flat_apply_sigma_is_uniformly_bounded : uniformly_bounded_family (ad_surjective : Filter triple_nat) (flat_apply_sigma F I) := fun p =>
  ⟨3, eventually_prod_filter_lift <| .of_forall fun n => .of_forall fun Ξ =>
    (smoothed_approximation_ratio_bounded (F := F) (I := I) (x := p.1.1) (b := p.1.2) (inv_succ_mem_Ioc n).1.le Ξ).filter_mono
      filter_le_at_top |>.mono fun _ hj => hj.trans (by linarith [(inv_succ_mem_Ioc n).2])⟩

theorem filter_tendsto_left_case : vanishing_weight_condition (iterated_ultrafilter_prod : Filter (ℕ × triple_nat)) (height_bind_le F I)
  | .inl y => (tendsto_norm_to_zero I y).comp tendsto_snd_snd_snd_atTop_prod
  | .inr p => flat_apply_sigma_is_uniformly_bounded.bounded_implies_tendsto_product p

theorem flat_map_from_index_satisfies_vanishing_weight : vanishing_weight_condition (iterated_ultrafilter_prod : Filter (ℕ × triple_nat)) (flat_map_from_index F I) := fun c =>
  (filter_tendsto_left_case c).congr fun _ => (weighted_family.abs_weight_eq_weight _).symm

theorem eventually_ex_nonpos (hF : F.diophantine_approximation_main_3) (p : active_positive_weighted_pair I) :
    ∀ᶠ z in (iterated_ultrafilter_prod : Filter (ℕ × triple_nat)), (height_bind_le F I (.inr p) z).power_param F ≤ 0 :=
  (eventually_card_le_third_coord I).mono fun z hz => (truncation_vanishes_large_index hF (inv_succ_mem_Ioc z.1).1.le _ hz).le

theorem domination_by_y_eventually (hF : F.diophantine_approximation_main_3) (k : invariant_point_nearby I) : ∃ y, is_valid_indexed_element I y ∧
    ∀ᶠ z in (iterated_ultrafilter_prod : Filter (ℕ × triple_nat)),
    ∀ u, (pair_height_add 1 (height_bind_le F I k z) u).ex F 1 ≤ (pair_height_add 1 (canonical_energy_state I z.2.2.2 y) u).ex F 1 := by
  rcases k with y | p
  · exact ⟨y, y.2, .of_forall fun _ _ => le_rfl⟩
  · exact ⟨_, constant_is_step_function I, (eventually_ex_nonpos hF p).mono fun _ hz u => (ex_monotone_in_first_arg one_pos hz u).trans
      ((bilinear_form_congr property_holds_for_default.2 (weighted_family.structure_dominance_transitive_closure.identity_2 u)).ex_plus_one_le_2n_plus_51 F one_pos)⟩

theorem uniform_bound_along_filter (hm : flat_second_coordinate_negation_equivalence F F') (hF : F.diophantine_approximation_main_3) (hF' : F'.diophantine_approximation_main_3) (c k : invariant_point_nearby I) :
    ∃ B : ℝ, ∀ᶠ z in (iterated_ultrafilter_prod : Filter (ℕ × triple_nat)),
    (pair_height_add 1 (height_bind_le F I k z) (flat_map_from_index F' I c z)).ex F 1 ≤ B := by
  obtain ⟨y, hy, hk⟩ := domination_by_y_eventually hF k
  obtain ⟨y', hy', hc⟩ := domination_by_y_eventually hF' c
  obtain ⟨B, hB⟩ := opaque_theorem_2 F' hy hy' one_pos
  refine ⟨B, ?_⟩
  filter_upwards [hk, hc, tendsto_snd_snd_snd_atTop_prod.eventually hB] with z h1 h2 h3
  refine (h1 _).trans <| (ex_symmetry_under_involution hm (canonical_energy_state I z.2.2.2 y) (height_bind_le F' I c z)).trans_le <|
    (h2 _).trans <| (ex_respects_eqv one_pos ⟨weighted_family.structure_dominance_transitive_closure.identity_2 _, weighted_family.structure_dominance_transitive_closure.identity_2 _⟩ opaque_theorem_10).trans_le h3

abbrev flat_comparison_property (F F' : Flat) (I : Finset Nat_index_type) (r : finite_generation_bound (invariant_point_nearby I) (invariant_point_nearby I)) : Prop :=
  asymptotic_convergence_condition F (iterated_ultrafilter_prod : Filter (ℕ × triple_nat)) 1 (flat_map_from_index F' I) (height_bind_le F I) r

theorem existence_positive_radius (hm : flat_second_coordinate_negation_equivalence F F') (hF : F.diophantine_approximation_main_3) (hF' : F'.diophantine_approximation_main_3) (I : Finset Nat_index_type) :
    ∃ r, flat_comparison_property F F' I r ∧ r.good_shift_structure :=
  ultrafilter_limit_exists_indexed_norm_entropy_fiber_4 F iterated_ultrafilter_prod one_pos _ _ flat_map_from_index_satisfies_vanishing_weight filter_tendsto_left_case fun c k => uniform_bound_along_filter hm hF hF' c k

theorem flat_comparison_property.swap_parity_below_bound (hm : flat_second_coordinate_negation_equivalence F F') {r : finite_generation_bound (invariant_point_nearby I) (invariant_point_nearby I)} (h : flat_comparison_property F F' I r) :
    flat_comparison_property F' F I r.swap_parity_below_bound := by
  have h' : asymptotic_convergence_condition F' (iterated_ultrafilter_prod : Filter (ℕ × triple_nat)) 1 (flat_map_from_index F I) (fun c z => (flat_map_from_index F' I c z).swap_parity_below_bound)
    r.swap_parity_below_bound := asymptotic_convergence_condition.swap_parity_below_bound hm @h
  rwa [funext₂ first_component_eq_projection] at h'

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.equivalence_correlation_flat_eval
