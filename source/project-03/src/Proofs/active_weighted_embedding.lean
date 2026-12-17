module

public import Proofs.truncated_function_norm_bounds
public import Proofs.dual_map_equivalence

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.approximation_mod_relations

abbrev active_element_subtype (I : Finset Nat_index_type) : Type := {x : path_x Nat_index_type // is_valid_indexed_element I x}
abbrev active_positive_weighted_pair (I : Finset Nat_index_type) : Type := {p : path_x Nat_index_type × ℝ // is_valid_indexed_element I p.1 ∧ 0 < indexed_norm I p.1}
abbrev bounded_by_product_decomp (I : Finset Nat_index_type) : Type := active_element_subtype I ⊕ active_positive_weighted_pair I

open Classical in
def extend_by_branch (I : Finset Nat_index_type) (x : path_x Nat_index_type) : bounded_by_product_decomp I := .inl (if h : is_valid_indexed_element I x then ⟨x, h⟩ else ⟨path_x.zero_2, zero_step_function I⟩)

open Classical in
def embed_weighted_pair (I : Finset Nat_index_type) (x : path_x Nat_index_type) (b : ℝ) : bounded_by_product_decomp I :=
  if h : is_valid_indexed_element I x ∧ 0 < indexed_norm I x then .inr ⟨(x, b), h⟩ else extend_by_branch I path_x.zero_2

variable {F F' : Flat} {I : Finset Nat_index_type} {x : path_x Nat_index_type}

theorem embed_active_element_simplification (hx : is_valid_indexed_element I x) : extend_by_branch I x = .inl ⟨x, hx⟩ := by rw [extend_by_branch, dite_eq_left hx]

theorem embed_weighted_pair_simplification (hx : is_valid_indexed_element I x) (hσ : 0 < indexed_norm I x) (b : ℝ) : embed_weighted_pair I x b = .inr ⟨(x, b), hx, hσ⟩ :=
  dite_eq_left (And.intro hx hσ)

abbrev triple_nat : Type := ℕ × ℕ × ℕ
abbrev iterated_principal_ultrafilter : Ultrafilter triple_nat := ultrafilter_prod ultrafilter_on_naturals (ultrafilter_prod ultrafilter_on_naturals ultrafilter_on_naturals)
abbrev iterated_ultrafilter_prod : Ultrafilter (ℕ × triple_nat) := ultrafilter_prod ultrafilter_on_naturals iterated_principal_ultrafilter

theorem eventually_triple_implies_sigma {p : triple_nat → Prop}
    (h : ∀ᶠ n in atTop, ∀ᶠ Ξ in atTop, ∀ᶠ j in (ultrafilter_on_naturals : Filter ℕ), p (n, Ξ, j)) : ∀ᶠ σ in (iterated_principal_ultrafilter : Filter triple_nat), p σ :=
  ultrafilter_prod_eventually_iff.2 ((h.filter_mono filter_le_atTop_equivalence_correlation_flat_eval).mono fun _ hn => ultrafilter_prod_eventually_iff.2 (hn.filter_mono filter_le_atTop_equivalence_correlation_flat_eval))

theorem eventually_fourfold_implies_prod {p : ℕ × triple_nat → Prop}
    (h : ∀ m, ∀ᶠ n in atTop, ∀ᶠ Ξ in atTop, ∀ᶠ j in (ultrafilter_on_naturals : Filter ℕ), p (m, n, Ξ, j)) :
    ∀ᶠ z in (iterated_ultrafilter_prod : Filter (ℕ × triple_nat)), p z :=
  ultrafilter_prod_eventually_iff.2 (Eventually.of_forall fun m => eventually_triple_implies_sigma (h m))

theorem tendsto_snd_snd : Tendsto (fun σ : triple_nat => σ.2.2) iterated_principal_ultrafilter ultrafilter_on_naturals :=
  (tendsto_snd_prod_ultrafilter ultrafilter_on_naturals ultrafilter_on_naturals).comp (tendsto_snd_prod_ultrafilter ultrafilter_on_naturals (ultrafilter_prod ultrafilter_on_naturals ultrafilter_on_naturals))

theorem tendsto_snd_snd_snd_prod : Tendsto (fun z : ℕ × triple_nat => z.2.2.2) iterated_ultrafilter_prod ultrafilter_on_naturals :=
  tendsto_snd_snd.comp (tendsto_snd_prod_ultrafilter ultrafilter_on_naturals iterated_principal_ultrafilter)

theorem tendsto_snd_snd_atTop : Tendsto (fun σ : triple_nat => σ.2.2) iterated_principal_ultrafilter atTop := tendsto_snd_snd.mono_right filter_le_atTop_equivalence_correlation_flat_eval

theorem tendsto_snd_snd_snd_atTop_prod : Tendsto (fun z : ℕ × triple_nat => z.2.2.2) iterated_ultrafilter_prod atTop :=
  tendsto_snd_snd_snd_prod.mono_right filter_le_atTop_equivalence_correlation_flat_eval

theorem card_finset_le_snd_snd_snd_prod (I : Finset Nat_index_type) : ∀ᶠ z in (iterated_ultrafilter_prod : Filter (ℕ × triple_nat)), #I ≤ z.2.2.2 :=
  tendsto_snd_snd_snd_atTop_prod.eventually (eventually_ge_atTop #I)

theorem reciprocal_in_Ioc_zero_one (m : ℕ) : (1 / (m + 1) : ℝ) ∈ Set.Ioc (0 : ℝ) 1 :=
  ⟨Nat.one_div_pos_of_nat, div_le_one_of_le₀ (le_add_of_nonneg_left m.cast_nonneg) (by positivity)⟩

def flat_apply_sigma (F : Flat) (I : Finset Nat_index_type) (p : active_positive_weighted_pair I) (σ : triple_nat) : weighted_family (evaluation_continuity_factorization I σ.2.2) :=
  flat_tree_evaluation F I p.1.1 p.1.2 (1 / (σ.1 + 1)) σ.2.1 σ.2.2

def flat_case_split (F : Flat) (I : Finset Nat_index_type) : bounded_by_product_decomp I → ∀ z : ℕ × triple_nat, weighted_family (evaluation_continuity_factorization I z.2.2.2)
  | .inl y, z => canonical_energy_state I z.2.2.2 y
  | .inr p, z => indexed_family_evaluation (flat_apply_sigma F I) p z

def flat_case_split_snd (F : Flat) (I : Finset Nat_index_type) (c : bounded_by_product_decomp I) (z : ℕ × triple_nat) : weighted_family (evaluation_continuity_factorization I z.2.2.2) := (flat_case_split F I c z).rmk_dual

theorem flat_case_split_inl_eq (hx : is_valid_indexed_element I x) (z : ℕ × triple_nat) : flat_case_split F I (extend_by_branch I x) z = canonical_energy_state I z.2.2.2 x := by
  rw [embed_active_element_simplification hx, flat_case_split]

theorem flat_case_split_inl_snd_eqv (hx : is_valid_indexed_element I x) (z : ℕ × triple_nat) : (flat_case_split_snd F I (extend_by_branch I x) z).Eqv (canonical_energy_state I z.2.2.2 x) := by
  rw [flat_case_split_snd, flat_case_split_inl_eq hx]
  exact eqv_reflexive

theorem zero_config_valid (z : ℕ × triple_nat) : (flat_case_split F I (extend_by_branch I path_x.zero_2) z).witt_vector_construction_2 := by
  rw [flat_case_split_inl_eq (zero_step_function I)]
  exact zero_element_is_zero

theorem flat_case_split_special_snd (z : ℕ × triple_nat) : (flat_case_split_snd F I (extend_by_branch I path_x.zero_2) z).witt_vector_construction_2 := norm_preserved_equivalence_correlation_flat_eval (zero_config_valid z)

theorem fst_comp_eq (c : bounded_by_product_decomp I) (z : ℕ × triple_nat) : (flat_case_split_snd F I c z).rmk_dual = flat_case_split F I c z := down_down_id _

theorem filter_tendsto_aux : uniformly_bounded_family (iterated_principal_ultrafilter : Filter triple_nat) (flat_apply_sigma F I) := fun p =>
  ⟨3, eventually_triple_implies_sigma (Eventually.of_forall fun n => Eventually.of_forall fun Ξ =>
    ((eventual_bound_two_plus_epsilon (reciprocal_in_Ioc_zero_one n).1.le Ξ).filter_mono filter_le_atTop_equivalence_correlation_flat_eval).mono fun _ hj =>
      hj.trans (by linarith [(reciprocal_in_Ioc_zero_one n).2]))⟩

theorem filter_tendsto_left_case : vanishing_weight_condition (iterated_ultrafilter_prod : Filter (ℕ × triple_nat)) (flat_case_split F I)
  | .inl y => (opaque_theorem_18 I y).comp tendsto_snd_snd_snd_atTop_prod
  | .inr p => filter_tendsto_aux.uniformly_bounded_implies_bounded_on_product p

theorem filter_tendsto_flat_case_split_snd : vanishing_weight_condition (iterated_ultrafilter_prod : Filter (ℕ × triple_nat)) (flat_case_split_snd F I) := fun c => by
  simpa only [flat_case_split_snd, weighted_family.neg_norm_eq_norm] using filter_tendsto_left_case c

theorem eventually_ex_nonpos (hF : F.diophantine_approximation_main_4) (p : active_positive_weighted_pair I) :
    ∀ᶠ z in (iterated_ultrafilter_prod : Filter (ℕ × triple_nat)), (flat_case_split F I (.inr p) z).power_param F ≤ 0 :=
  (card_finset_le_snd_snd_snd_prod I).mono fun z hz => (truncation_vanishes_large_index hF (reciprocal_in_Ioc_zero_one z.1).1.le _ hz).le

theorem exists_dominating_element (hF : F.diophantine_approximation_main_4) (k : bounded_by_product_decomp I) : ∃ y, is_valid_indexed_element I y ∧ ∀ᶠ z in (iterated_ultrafilter_prod : Filter (ℕ × triple_nat)),
    ∀ u, (computable_pair_computable_function_closure_5_2 1 (flat_case_split F I k z) u).ex F 1 ≤ (computable_pair_computable_function_closure_5_2 1 (canonical_energy_state I z.2.2.2 y) u).ex F 1 := by
  rcases k with y | p
  · exact ⟨y, y.2, Eventually.of_forall fun _ _ => le_rfl⟩
  · refine ⟨path_x.zero_2, zero_step_function I, (eventually_ex_nonpos hF p).mono fun z hz u => (ex_monotone_neg one_pos hz u).trans ?_⟩
    exact (ex_respects_eqv one_pos zero_element_is_zero (equiv_refl_inner_product_convergence u)).ge

theorem eventually_bounded_by_constant (hm : flat_equivalence F F') (hF : F.diophantine_approximation_main_4) (hF' : F'.diophantine_approximation_main_4) (c k : bounded_by_product_decomp I) :
    ∃ B : ℝ, ∀ᶠ z in (iterated_ultrafilter_prod : Filter (ℕ × triple_nat)), (computable_pair_computable_function_closure_5_2 1 (flat_case_split F I k z) (flat_case_split_snd F' I c z)).ex F 1 ≤ B := by
  obtain ⟨y, hy, hk⟩ := exists_dominating_element hF k
  obtain ⟨x, hx, hc⟩ := exists_dominating_element hF' c
  obtain ⟨B, hB⟩ := opaque_theorem_4 F' hy hx one_pos
  refine ⟨B, ?_⟩
  filter_upwards [hk, hc, tendsto_snd_snd_snd_atTop_prod.eventually hB] with z hk hc hB
  calc (computable_pair_computable_function_closure_5_2 1 (flat_case_split F I k z) (flat_case_split_snd F' I c z)).ex F 1
      ≤ (computable_pair_computable_function_closure_5_2 1 (canonical_energy_state I z.2.2.2 y) (flat_case_split F' I c z).rmk_dual).ex F 1 := hk _
    _ = (computable_pair_computable_function_closure_5_2 1 (flat_case_split F' I c z) (canonical_energy_state I z.2.2.2 y).rmk_dual).ex F' 1 := ex_swap_symmetry hm _ _
    _ ≤ (computable_pair_computable_function_closure_5_2 1 (canonical_energy_state I z.2.2.2 x) (canonical_energy_state I z.2.2.2 y).rmk_dual).ex F' 1 := hc _
    _ = (computable_pair_computable_function_closure_5_2 1 (canonical_energy_state I z.2.2.2 x) (canonical_energy_state I z.2.2.2 y)).ex F' 1 := ex_respects_eqv one_pos (equiv_refl_inner_product_convergence _) eqv_reflexive
    _ ≤ B := hB

abbrev flat_comparison_property (F F' : Flat) (I : Finset Nat_index_type) (r : tagged_rmk (bounded_by_product_decomp I) (bounded_by_product_decomp I)) : Prop :=
  asymptotic_convergence_condition F (iterated_ultrafilter_prod : Filter (ℕ × triple_nat)) 1 (flat_case_split_snd F' I) (flat_case_split F I) r

theorem exists_flat_comparison (hm : flat_equivalence F F') (hF : F.diophantine_approximation_main_4) (hF' : F'.diophantine_approximation_main_4) (I : Finset Nat_index_type) :
    ∃ r, flat_comparison_property F F' I r ∧ r.good_shift_structure :=
  ultrafilter_limit_exists_indexed_norm_entropy_fiber_2 F iterated_ultrafilter_prod one_pos _ _ filter_tendsto_flat_case_split_snd filter_tendsto_left_case (eventually_bounded_by_constant hm hF hF')

theorem flat_comparison_property.rmk_dual (hm : flat_equivalence F F') {r : tagged_rmk (bounded_by_product_decomp I) (bounded_by_product_decomp I)} (h : flat_comparison_property F F' I r) :
    flat_comparison_property F' F I r.rmk_dual := by
  have h' : asymptotic_convergence_condition F' (iterated_ultrafilter_prod : Filter (ℕ × triple_nat)) 1 (flat_case_split_snd F I) (fun c z => (flat_case_split_snd F' I c z).rmk_dual) r.rmk_dual :=
    asymptotic_convergence_condition.rmk_dual hm @h
  rwa [funext₂ fst_comp_eq] at h'

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.approximation_mod_relations
