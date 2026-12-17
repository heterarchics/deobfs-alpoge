module

public import Proofs.gaussian_weighted_products
public import Proofs.approximation_stabilization
import Proofs.finitely_generated_submodule
import Proofs.equiv_group_action_support

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p m : ℕ}

theorem fixes_hyp_one [Fact p.Prime] (a : ℕ) (u : localization_at_prime_derivation_existence_localization p m) : map_submodule_by_linear (unit_from_truncation a u) (hyp 1 a) = hyp 1 a :=
  g_map_eq_of_equiv fun v => by simp [hyp_one_iff_vanishes, elementary_row_equiv_apply]

theorem erase_invariant_module_map_teichmuller_3 (a : ℕ) (u : localization_at_prime_derivation_existence_localization p m) : unit_from_truncation a (u.erase a) = unit_from_truncation a u :=
  Subtype.ext (LinearEquiv.ext fun v => by simp [elementary_row_equiv_apply])

structure idempotent_projection_structure (π : localization_at_prime_derivation_existence_localization p m →ₗ[ZMod (p ^ (m + 1))] localization_at_prime_derivation_existence_localization p m) : Prop where
  idem : ∀ v, π (π v) = π v
  tail_span : ∀ᶠ l in atTop, π (single_finsupp_probabilistic_independence_bounds l) = single_finsupp_probabilistic_independence_bounds l
  centre : π (single_finsupp_probabilistic_independence_bounds 0) = single_finsupp_probabilistic_independence_bounds 0
  coord : ∀ v, π v 0 = v 0

namespace idempotent_projection_structure
variable {π : localization_at_prime_derivation_existence_localization p m →ₗ[ZMod (p ^ (m + 1))] localization_at_prime_derivation_existence_localization p m} (h : idempotent_projection_structure π)
include h

theorem sub_minus_image_in_ker (v : localization_at_prime_derivation_existence_localization p m) : v - π v ∈ LinearMap.ker π := by
  rw [LinearMap.mem_ker, map_sub, h.idem, sub_self]

theorem is_compl : IsCompl (LinearMap.ker π) (LinearMap.range π) :=
  (LinearMap.IsIdempotentElem.isCompl (LinearMap.ext h.idem)).symm

theorem range_is_eventually_in_submodule : admissible_subgroup_condition (LinearMap.range π) := h.tail_span.mono fun _ hl => ⟨_, hl⟩

theorem ker_pi_fg : (LinearMap.ker π).FG := by
  obtain ⟨d, hd⟩ := eventually_atTop.1 h.tail_span
  rw [LinearMap.IsIdempotentElem.ker_eq_range_one_sub (LinearMap.ext h.idem),
    LinearMap.range_eq_map,
    ← Finsupp.basisSingleOne.span_eq, Submodule.map_span, ← Set.range_comp]
  refine Submodule.fg_span ((((Set.finite_Iio d).image fun l => (1 - π) (single_finsupp_probabilistic_independence_bounds l)).insert 0).subset ?_)
  rintro _ ⟨l, rfl⟩
  rcases lt_or_ge l d with hl | hl
  · exact Or.inr ⟨l, hl, rfl⟩
  · exact Or.inl (show single_finsupp_probabilistic_independence_bounds l - π (single_finsupp_probabilistic_independence_bounds l) = 0 from sub_eq_zero.2 (hd l hl).symm)

theorem ker_pi_vanishes_at_zero {v : localization_at_prime_derivation_existence_localization p m} (boolean_component_weight : v ∈ LinearMap.ker π) : v 0 = 0 := by
  rw [← h.coord, LinearMap.mem_ker.1 boolean_component_weight, Finsupp.zero_apply]

private theorem ker_pi_le_hyp_one_zero : LinearMap.ker π ≤ hyp 1 0 := fun _ boolean_component_weight => hyp_one_iff_vanishes.2 (h.ker_pi_vanishes_at_zero boolean_component_weight)

theorem pi_commutes_with_erase_zero (v : localization_at_prime_derivation_existence_localization p m) : π (single_finsupp_probabilistic_independence_bounds 0 + v.erase 0) = single_finsupp_probabilistic_independence_bounds 0 + (π v).erase 0 := by
  have e (w : localization_at_prime_derivation_existence_localization p m) : w.erase 0 = w - w 0 • single_finsupp_probabilistic_independence_bounds 0 := by
    rw [Finsupp.smul_single_one]
    exact eq_sub_of_add_eq' (Finsupp.single_add_erase 0 w)
  rw [e, e, map_add, map_sub, map_smul, h.centre, h.coord]

theorem sup_ker_pi_invariant_under_pi (x : localization_at_prime_derivation_existence_localization p m) : closure_transfer_across_spans x ⊔ LinearMap.ker π = closure_transfer_across_spans (π x) ⊔ LinearMap.ker π := by
  have k := h.sub_minus_image_in_ker x
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right) <;>
    rw [Submodule.span_singleton_le_iff_mem]
  · simpa using Submodule.add_mem_sup (Submodule.mem_span_singleton_self (π x)) k
  · simpa using Submodule.sub_mem_sup (Submodule.mem_span_singleton_self x) k

theorem disjoint_hyp {x : localization_at_prime_derivation_existence_localization p m} (hx : x 0 = 1) : Disjoint (closure_transfer_across_spans x) (LinearMap.ker π) := by
  rw [Submodule.disjoint_def]
  rintro _ hy hk
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
  have := h.ker_pi_vanishes_at_zero hk
  simp_all
end idempotent_projection_structure

theorem exists_pi_with_list_factorization {β : Type} (𝔴 : List (localization_at_prime_derivation_existence_localization p m × β)) :
    ∃ π : localization_at_prime_derivation_existence_localization p m →ₗ[ZMod (p ^ (m + 1))] localization_at_prime_derivation_existence_localization p m, idempotent_projection_structure π ∧ ∃ z : List ((localization_at_prime_derivation_existence_localization p m × β) × ℕ),
      z.map Prod.fst = 𝔴 ∧ (z.map Prod.snd).Nodup ∧
        ∀ q ∈ z, q.2 ≠ 0 ∧ π (single_finsupp_probabilistic_independence_bounds q.2) = q.1.1.erase 0 := by
  obtain ⟨d, d0, lt⟩ : ∃ d, 0 < d ∧ ∀ q ∈ 𝔴, ∀ j ∈ q.1.support, j < d :=
    ⟨(𝔴.map fun q => q.1.support.sup id).sum + 1, Nat.succ_pos _, fun q hq j hj => Nat.lt_succ_of_le
      ((Finset.le_sup (f := id) hj).trans (List.le_sum_of_mem (List.mem_map_of_mem hq)))⟩
  let f : ℕ → localization_at_prime_derivation_existence_localization p m := fun k =>
    if h : d ≤ k ∧ k - d < 𝔴.length then (𝔴[k - d]'h.2).1.erase 0 else single_finsupp_probabilistic_independence_bounds k
  let π := Finsupp.linearCombination (ZMod (p ^ (m + 1))) f
  have pi_finsupp_prob_eq (k : ℕ) : π (single_finsupp_probabilistic_independence_bounds k) = f k := by simp [π]
  have fix (v : localization_at_prime_derivation_existence_localization p m) (boolean_component_weight : ∀ j ∈ v.support, j < d) : π v = v := by
    conv_rhs => rw [← v.sum_single]
    exact Finsupp.sum_congr fun j hj => by simp [f, (boolean_component_weight j hj).not_ge]
  have cases (k : ℕ) (c : d ≤ k ∧ k - d < 𝔴.length) : f k = (𝔴[k - d]'c.2).1.erase 0 :=
    dite_eq_left c
  have idem (k : ℕ) : π (π (single_finsupp_probabilistic_independence_bounds k)) = π (single_finsupp_probabilistic_independence_bounds k) := by
    rw [pi_finsupp_prob_eq]
    by_cases c : d ≤ k ∧ k - d < 𝔴.length
    · rw [cases k c]
      refine fix _ fun j hj => lt _ (List.getElem_mem c.2) j ?_
      rw [Finsupp.support_erase] at hj
      exact Finset.mem_of_mem_erase hj
    · rw [show f k = single_finsupp_probabilistic_independence_bounds k from dite_eq_right c, pi_finsupp_prob_eq, show f k = single_finsupp_probabilistic_independence_bounds k from dite_eq_right c]
  have coord (k : ℕ) : π (single_finsupp_probabilistic_independence_bounds k) 0 = single_finsupp_probabilistic_independence_bounds k 0 := by
    rw [pi_finsupp_prob_eq]
    by_cases c : d ≤ k ∧ k - d < 𝔴.length
    · rw [cases k c, Finsupp.erase_same, Finsupp.single_eq_of_ne (by omega)]
    · rw [show f k = single_finsupp_probabilistic_independence_bounds k from dite_eq_right c]
  have one_minus_em_idempotent : π ∘ₗ π = π := Finsupp.lhom_ext' fun k => LinearMap.ext_ring (idem k)
  have coord' : Finsupp.lapply 0 ∘ₗ π = Finsupp.lapply 0 :=
    Finsupp.lhom_ext' fun k => LinearMap.ext_ring (coord k)
  refine ⟨π, ⟨LinearMap.congr_fun one_minus_em_idempotent,
    eventually_atTop.2 ⟨d + 𝔴.length, fun l hl => (pi_finsupp_prob_eq l).trans (dite_eq_right (by omega))⟩,
    (pi_finsupp_prob_eq 0).trans (dite_eq_right (by omega)), LinearMap.congr_fun coord'⟩,
    𝔴.zipIdx d, List.zipIdx_map_fst .., ?_, fun q hq => ?_⟩
  · rw [List.zipIdx_map_snd]
    exact List.nodup_range'
  · obtain ⟨h1, h2, h3⟩ := List.mem_zipIdx hq
    exact ⟨by omega, (pi_finsupp_prob_eq _).trans ((cases _ ⟨h1, by omega⟩).trans (by rw [h3]))⟩

theorem perm_map_lift {α β : Type*} (f : α → β) {l l' : List β} (h : l.Perm l') :
    ∀ z : List α, z.map f = l → ∃ z', z.Perm z' ∧ z'.map f = l' := by
  rintro z rfl
  obtain ⟨z', e, hz⟩ := (congrFun₂ (List.eq_map_comp_perm f) l' z).mpr h.symm
  exact ⟨z', hz.symm, e.symm⟩

namespace filtration_pair
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {n : filtration_pair M} {u u₀ v v₀ : (weighted_family M)ˣ}
def unit_pair_condition (n : filtration_pair M) (u u₀ : (weighted_family M)ˣ) : Prop := n.convergent_stabilization u.1 u₀.1 ∧ n.convergent_stabilization u⁻¹.1 u₀⁻¹.1
theorem unit_pair_condition.one_2 : n.unit_pair_condition 1 1 := ⟨.one_2, .one_2⟩
theorem unit_pair_condition.action_preserves_membership (h : n.unit_pair_condition u u₀) : n.unit_pair_condition u⁻¹ u₀⁻¹ := ⟨h.2, by simpa only [inv_inv] using h.1⟩
theorem unit_pair_condition.mul (h : n.unit_pair_condition u u₀) (h' : n.unit_pair_condition v v₀) : n.unit_pair_condition (u * v) (u₀ * v₀) :=
  ⟨h.1.mul h'.1, h'.2.mul h.2⟩
end filtration_pair

namespace equivariant_zeta_structure
variable [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (positive_valuation_set p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ)

theorem eval_zero_of_truncation_equals_zeta_map (v : localization_at_prime_derivation_existence_localization p m) : X.map_submodule_by_action (unit_from_truncation 0 v) (X.coordinate_cell 0) = X.tower_10_pow_100 v := by
  rw [← element_from_vector_zero_eq_coordinate_cell_zero, X.equivariance_of_witt_ring_over_predicate_3 (fixes_hyp_one 0 v) (erase_single_index 0 v), Finsupp.erase_zero, map_zero,
    add_zero]

theorem scalar_mul_zeta_eq_up (v : localization_at_prime_derivation_existence_localization p m) : X.a (unit_from_truncation 0 v) • X.ζ (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 0)) = (X.tower_10_pow_100 v).up := by
  rw [X.zeta_mul_action _ (.inl (Submodule.fg_span_singleton _)), equivariant_torus_zeta_congruence, erase_single_index]
  rfl

theorem erase_zero_invariant (D : ℕ) (𝔴 : List (localization_at_prime_derivation_existence_localization p m × positive_valuation_set p)) :
    X.nat_poly_bound_growth_bound_predicates D (𝔴.map fun l => (l.1.erase 0, l.2)) = X.nat_poly_bound_growth_bound_predicates D 𝔴 := by
  simp [nat_poly_bound_growth_bound_predicates, eqv_scaling, indicator_nnreal_module_map_teichmuller, erase_invariant_module_map_teichmuller_3, Function.comp_def]

variable {π : localization_at_prime_derivation_existence_localization p m →ₗ[ZMod (p ^ (m + 1))] localization_at_prime_derivation_existence_localization p m} (h : idempotent_projection_structure π)
def witt_ring_def : filtration_pair Ω := X.M_of h.ker_pi_fg h.range_is_eventually_in_submodule h.is_compl

theorem relation_up_components (v : localization_at_prime_derivation_existence_localization p m) : (X.witt_ring_def h).converges_to_zero_at_step (X.tower_10_pow_100 v).up (X.tower_10_pow_100 (π v)).up := by
  have one (w : localization_at_prime_derivation_existence_localization p m) : (single_finsupp_probabilistic_independence_bounds 0 + w.erase 0 : localization_at_prime_derivation_existence_localization p m) 0 = 1 := by simp
  have ad (w : localization_at_prime_derivation_existence_localization p m) : fg_or_eventually (closure_transfer_across_spans w) := .inl (Submodule.fg_span_singleton w)
  have e := h.pi_commutes_with_erase_zero v
  refine .relation_from_equivalence (X.torsor_decomposition _ _ _ (ad _) ?_)
    ((X.zeta_trivial_at_zero (one v)).trans (X.zeta_trivial_at_zero (one _)).symm) ?_
  · have hN : closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 0 + (π v).erase 0) ≤ LinearMap.range π :=
      (Submodule.span_singleton_le_iff_mem _ _).2 ⟨_, e⟩
    rw [inf_eq_left.2 hN, sup_eq_right.2 inf_le_left]
  · change X.ζ (closure_transfer_across_spans _) ⊞₂ X.ζ (LinearMap.ker π) = X.ζ (closure_transfer_across_spans _) ⊞₂ X.ζ (LinearMap.ker π)
    rw [← X.zeta_join_disjoint (ad _) (.inl h.ker_pi_fg) (h.disjoint_hyp (one v)),
      ← X.zeta_join_disjoint (ad _) (.inl h.ker_pi_fg) (h.disjoint_hyp (one _)), h.sup_ker_pi_invariant_under_pi, e]

theorem relation_components_witt_ring_over_predicate_2 (v : localization_at_prime_derivation_existence_localization p m) : (X.witt_ring_def h).converges_to_zero_at_step (X.tower_10_pow_100 v).bounded_of_succ (X.tower_10_pow_100 (π v)).bounded_of_succ := by
  refine .zero_base_norm_bound_properties (X.torsor_decomposition _ _ _ (.inr ((eventually_gt_atTop 0).mono fun _ hl =>
    hyp_one_iff_vanishes.2 (Finsupp.single_eq_of_ne (by omega)))) ?_)
  rw [inf_eq_right.2 h.ker_pi_le_hyp_one_zero, inf_comm, ← sup_inf_assoc_of_le _ h.ker_pi_le_hyp_one_zero,
    h.is_compl.sup_eq_top, top_inf_eq]

theorem relation_components_witt_ring_over_predicate_3 (v : localization_at_prime_derivation_existence_localization p m) (f : ℝ → positive_valuation_set p) : (X.witt_ring_def h).convergent_stabilization ((X.tower_10_pow_100 v).of_Over_pair f) ((X.tower_10_pow_100 (π v)).of_Over_pair f) :=
by
  have k : (X.tower_10_pow_100 v).good_matrix_predicate (X.witt_ring_def h).up := X.v_function_eval_at_zeta v (.inl h.ker_pi_fg) h.ker_pi_le_hyp_one_zero
  exact filtration_pair.convergent_stabilization.of_Over_pair k (X.relation_up_components h v) (X.relation_components_witt_ring_over_predicate_2 h v) f

theorem relation_tor_components (v : localization_at_prime_derivation_existence_localization p m) (D : ℕ) (t : (positive_valuation_set p)ˣ) :
    (X.witt_ring_def h).unit_pair_condition ((X.tower_10_pow_100 v).tor p D t) ((X.tower_10_pow_100 (π v)).tor p D t) := by
  rw [filtration_pair.unit_pair_condition, ← map_inv, ← map_inv, filtration_pair.tor_coe, filtration_pair.tor_coe, filtration_pair.tor_coe, filtration_pair.tor_coe]
  exact ⟨X.relation_components_witt_ring_over_predicate_3 h v _, X.relation_components_witt_ring_over_predicate_3 h v _⟩
end equivariant_zeta_structure

end entropy_decomposition_determinant.module_map_teichmuller
