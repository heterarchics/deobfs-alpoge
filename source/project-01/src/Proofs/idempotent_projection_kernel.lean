module

public import Proofs.weighted_list_product
public import Proofs.approximation_stabilization
import Proofs.finitely_gen_submodule

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p m : ℕ}

theorem fixes_hyp [Fact p.Prime] (a : ℕ) (u : localization_at_prime_derivation_existence_localization p m) : sigma_fst_is_type_fn (elementary_row_equiv a u) (hyp 1 a) = hyp 1 a := by
  have fix : ∀ v ∈ hyp (1 : transfer_structure_congruence p m) a, (elementary_row_equiv a u).1 v = v := fun v ratio_le_sum_cross => by
    rw [elementary_row_equiv_apply, hyperbolic_fixed_point.1 ratio_le_sum_cross, zero_smul, add_zero]
  refine le_antisymm ?_ fun v ratio_le_sum_cross => ⟨v, ratio_le_sum_cross, fix v ratio_le_sum_cross⟩
  rintro _ ⟨v, ratio_le_sum_cross, rfl⟩
  exact (fix v ratio_le_sum_cross).symm ▸ ratio_le_sum_cross

theorem first_coord (a : ℕ) (u : localization_at_prime_derivation_existence_localization p m) : (elementary_row_equiv a u).1 (single_finsupp_probabilistic_independence_bounds a) = single_finsupp_probabilistic_independence_bounds a + u.erase a := by
  rw [elementary_row_equiv_apply, Finsupp.single_eq_same, one_smul]

theorem erase_invariant_module_map_teichmuller_2 (a : ℕ) (u : localization_at_prime_derivation_existence_localization p m) : elementary_row_equiv a (u.erase a) = elementary_row_equiv a u := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  rw [elementary_row_equiv_apply, elementary_row_equiv_apply, Finsupp.erase_idem]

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

theorem ker_range_is_compl : IsCompl (LinearMap.ker π) (LinearMap.range π) := by
  refine ⟨Submodule.disjoint_def.2 ?_, codisjoint_iff_le_sup.2 fun v _ => ?_⟩
  · rintro _ ratio_le_sum_cross ⟨w, rfl⟩
    rw [← h.idem w]; exact ratio_le_sum_cross
  · exact Submodule.mem_sup.2 ⟨_, h.sub_minus_image_in_ker v, _, ⟨v, rfl⟩, sub_add_cancel _ _⟩

theorem range_is_eventually_in_submodule : eventually_in_submodule (LinearMap.range π) := h.tail_span.mono fun _ hl => ⟨_, hl⟩

theorem ker_fg : (LinearMap.ker π).FG := by
  obtain ⟨d, hd⟩ := eventually_atTop.1 h.tail_span
  refine Submodule.fg_def.2 ⟨(fun l => single_finsupp_probabilistic_independence_bounds l - π (single_finsupp_probabilistic_independence_bounds l)) '' Set.Iio d, (Set.finite_Iio d).image _, ?_⟩
  refine le_antisymm (Submodule.span_le.2 ?_) fun v ratio_le_sum_cross => ?_
  · rintro _ ⟨l, -, rfl⟩
    exact h.sub_minus_image_in_ker _
  have key : ∀ v, v - π v ∈ Submodule.span (ZMod (p ^ (m + 1))) ((fun l => single_finsupp_probabilistic_independence_bounds l - π (single_finsupp_probabilistic_independence_bounds l)) '' Set.Iio d) := by
    intro v
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w ratio_le_sum_cross hw => rw [map_add, add_sub_add_comm]; exact add_mem ratio_le_sum_cross hw
    | single l c =>
      rw [← Finsupp.smul_single_one, π.map_smul, ← smul_sub]
      refine Submodule.smul_mem _ _ ?_
      rcases lt_or_ge l d with hl | hl
      · exact Submodule.subset_span ⟨l, hl, rfl⟩
      · rw [hd l hl, sub_self]; exact zero_mem _
  simpa [LinearMap.mem_ker.1 ratio_le_sum_cross] using key v

theorem ker_elem_zero_coord {v : localization_at_prime_derivation_existence_localization p m} (ratio_le_sum_cross : v ∈ LinearMap.ker π) : v 0 = 0 := by
  rw [← h.coord v, LinearMap.mem_ker.1 ratio_le_sum_cross, Finsupp.zero_apply]

theorem pi_commutes_erase_zero (v : localization_at_prime_derivation_existence_localization p m) : π (single_finsupp_probabilistic_independence_bounds 0 + v.erase 0) = single_finsupp_probabilistic_independence_bounds 0 + (π v).erase 0 := by
  have e : ∀ w : localization_at_prime_derivation_existence_localization p m, w.erase 0 = w - w 0 • single_finsupp_probabilistic_independence_bounds 0 := fun w => by
    rw [Finsupp.smul_single_one, eq_sub_iff_add_eq, Finsupp.erase_add_single]
  rw [e, e, map_add, map_sub, π.map_smul, h.centre, h.coord]

theorem mod_ker_eq (x : localization_at_prime_derivation_existence_localization p m) : card_product_bound_T x ⊔ LinearMap.ker π = card_product_bound_T (π x) ⊔ LinearMap.ker π := by
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right) <;> rw [Submodule.span_singleton_le_iff_mem]
  · exact Submodule.mem_sup.2 ⟨_, Submodule.mem_span_singleton_self _, _, h.sub_minus_image_in_ker x, add_sub_cancel _ _⟩
  · exact Submodule.mem_sup.2 ⟨_, Submodule.mem_span_singleton_self _, _, neg_mem (h.sub_minus_image_in_ker x), by abel⟩

theorem disjoint_ker_x {x : localization_at_prime_derivation_existence_localization p m} (hx : x 0 = 1) : Disjoint (card_product_bound_T x) (LinearMap.ker π) := by
  refine Submodule.disjoint_def.2 fun v ratio_le_sum_cross hv' => ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ratio_le_sum_cross
  have hc : c = 0 := by simpa [hx] using h.ker_elem_zero_coord hv'
  rw [hc, zero_smul]
end idempotent_projection_structure

theorem exists_projection_for_list {β : Type} (𝔴 : List (localization_at_prime_derivation_existence_localization p m × β)) :
    ∃ π : localization_at_prime_derivation_existence_localization p m →ₗ[ZMod (p ^ (m + 1))] localization_at_prime_derivation_existence_localization p m, idempotent_projection_structure π ∧ ∃ z : List ((localization_at_prime_derivation_existence_localization p m × β) × ℕ),
      z.map Prod.fst = 𝔴 ∧ (z.map Prod.snd).Nodup ∧ ∀ q ∈ z, q.2 ≠ 0 ∧ π (single_finsupp_probabilistic_independence_bounds q.2) = q.1.1.erase 0 := by
  classical
  obtain ⟨d, d0, hd⟩ : ∃ d, 0 < d ∧ ∀ l ∈ 𝔴, ∀ n, d ≤ n → l.1 n = 0 := by
    refine ⟨((𝔴.map Prod.fst).toFinset.biUnion Finsupp.support).sup id + 1, Nat.succ_pos _, fun l hl n hn => ?_⟩
    by_contra kernel_nonzero
    have : n ∈ (𝔴.map Prod.fst).toFinset.biUnion Finsupp.support :=
      Finset.mem_biUnion.2 ⟨l.1, List.mem_toFinset.2 (List.mem_map_of_mem hl), Finsupp.mem_support_iff.2 kernel_nonzero⟩
    exact absurd (Finset.le_sup (f := id) this) (not_le.2 hn)
  let f : ℕ → localization_at_prime_derivation_existence_localization p m := fun n => if h : d ≤ n ∧ n - d < 𝔴.length then (𝔴[n - d]'h.2).1.erase 0 else single_finsupp_probabilistic_independence_bounds n
  let π : localization_at_prime_derivation_existence_localization p m →ₗ[ZMod (p ^ (m + 1))] localization_at_prime_derivation_existence_localization p m := Finsupp.linearCombination _ f
  have pi_finsupp_prob_eq : ∀ n, π (single_finsupp_probabilistic_independence_bounds n) = f n := fun n => by simp [π]
  have low : ∀ v : localization_at_prime_derivation_existence_localization p m, (∀ n, d ≤ n → v n = 0) → π v = v := fun v ratio_le_sum_cross => by
    conv_rhs => rw [← v.sum_single]
    rw [Finsupp.linearCombination_apply]
    refine Finsupp.sum_congr fun n hn => ?_
    have : ¬ d ≤ n := fun e => Finsupp.mem_support_iff.1 hn (ratio_le_sum_cross n e)
    simp [f, this]
  refine ⟨π, ⟨fun v => ?_, ?_, ?_, fun v => ?_⟩, 𝔴.zipIdx d, List.zipIdx_map_fst _ _, ?_, fun q hq => ?_⟩
  · refine LinearMap.congr_fun (f := π ∘ₗ π) (g := π) (Finsupp.lhom_ext' fun n => LinearMap.ext_ring ?_) v
    change π (π (single_finsupp_probabilistic_independence_bounds n)) = π (single_finsupp_probabilistic_independence_bounds n)
    by_cases hn : d ≤ n ∧ n - d < 𝔴.length
    · refine low _ fun k hk => ?_
      rw [pi_finsupp_prob_eq]
      simp only [f, dite_eq_left hn]
      rw [Finsupp.erase_ne (d0.trans_le hk).ne']
      exact hd _ (List.getElem_mem _) k hk
    · have : π (single_finsupp_probabilistic_independence_bounds n) = single_finsupp_probabilistic_independence_bounds n := by rw [pi_finsupp_prob_eq]; exact dite_eq_right hn
      rw [this, this]
  · refine (eventually_ge_atTop (d + 𝔴.length)).mono fun n hn => ?_
    rw [pi_finsupp_prob_eq]; exact dite_eq_right (by omega)
  · rw [pi_finsupp_prob_eq]; exact dite_eq_right (by omega)
  · refine LinearMap.congr_fun (f := Finsupp.lapply 0 ∘ₗ π) (g := Finsupp.lapply 0)
      (Finsupp.lhom_ext' fun n => LinearMap.ext_ring ?_) v
    change π (single_finsupp_probabilistic_independence_bounds n) 0 = single_finsupp_probabilistic_independence_bounds n 0
    rw [pi_finsupp_prob_eq]
    by_cases hn : d ≤ n ∧ n - d < 𝔴.length
    · simp only [f, dite_eq_left hn]
      rw [Finsupp.erase_same, Finsupp.single_eq_of_ne (by omega)]
    · simp only [f, dite_eq_right hn]
  · rw [List.zipIdx_map_snd]; exact List.nodup_range'
  · obtain ⟨h₁, h₂, h₃⟩ := List.mem_zipIdx (x := q.1) (i := q.2) hq
    refine ⟨by omega, ?_⟩
    rw [pi_finsupp_prob_eq, h₃]; exact dite_eq_left ⟨h₁, by omega⟩

theorem perm_map_preimage {α β : Type*} (f : α → β) {l l' : List β} (h : l.Perm l') :
    ∀ z : List α, z.map f = l → ∃ z', z.Perm z' ∧ z'.map f = l' := by
  induction h with
  | nil => exact fun z e => ⟨z, .refl _, e⟩
  | cons x _ ih =>
    intro z e
    obtain ⟨a, z, rfl, rfl, e₁⟩ := List.map_eq_cons_iff.1 e
    obtain ⟨z', hz, rfl⟩ := ih z e₁
    exact ⟨a :: z', hz.cons a, rfl⟩
  | swap x y l =>
    intro z e
    obtain ⟨a, z, rfl, rfl, e₁⟩ := List.map_eq_cons_iff.1 e
    obtain ⟨b, z, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 e₁
    exact ⟨b :: a :: z, .swap _ _ _, rfl⟩
  | trans _ _ ih ih' =>
    intro z e
    obtain ⟨z', hz, e'⟩ := ih z e
    obtain ⟨h_inductive_3, hz', e''⟩ := ih' z' e'
    exact ⟨h_inductive_3, hz.trans hz', e''⟩

namespace filtration_pair
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {n : filtration_pair M} {u u₀ v v₀ : (weighted_family M)ˣ}
def unit_pair_condition (n : filtration_pair M) (u u₀ : (weighted_family M)ˣ) : Prop := n.convergent_stabilization u.1 u₀.1 ∧ n.convergent_stabilization u⁻¹.1 u₀⁻¹.1
theorem unit_pair_condition.one_2 : n.unit_pair_condition 1 1 := ⟨convergent_stabilization.one_2, convergent_stabilization.one_2⟩
theorem unit_pair_condition.inv_2 (h : n.unit_pair_condition u u₀) : n.unit_pair_condition u⁻¹ u₀⁻¹ := ⟨h.2, h.1⟩
theorem unit_pair_condition.mul (h : n.unit_pair_condition u u₀) (h' : n.unit_pair_condition v v₀) : n.unit_pair_condition (u * v) (u₀ * v₀) :=
  ⟨h.1.mul h'.1, by rw [mul_inv_rev, mul_inv_rev]; exact h'.2.mul h.2⟩
end filtration_pair

namespace equivariant_zeta_structure
variable [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (alg_closure p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ)

theorem ghost_component_zero (v : localization_at_prime_derivation_existence_localization p m) : X.busemann_linf_action (elementary_row_equiv 0 v) (X.coordinate_cell 0) = X.conditional_on_K_parameters v := by
  rw [← X.zero_eq_single_index_zero, X.action_on_shift (fixes_hyp 0 v) (first_coord 0 v), Finsupp.erase_zero, map_zero, add_zero]

theorem ghost_component_zero_smul (v : localization_at_prime_derivation_existence_localization p m) : X.a (elementary_row_equiv 0 v) • X.ζ (card_product_bound_T (single_finsupp_probabilistic_independence_bounds 0)) = (X.conditional_on_K_parameters v).up := by
  rw [X.action_on_zeta_equiv _ (.inl (Submodule.fg_span_singleton _)), map_preserves_span_module_map_teichmuller, Set.image_singleton, first_coord]; rfl

theorem trunc_erase_invariant (a : ℕ) (u : localization_at_prime_derivation_existence_localization p m) (D : ℕ) (t : alg_closure p) : X.norm_tuple a (u.erase a) D t = X.norm_tuple a u D t := by
  rw [norm_tuple, norm_tuple, erase_invariant_module_map_teichmuller_2]

theorem trunc_erase_zero_invariant (D : ℕ) (𝔴 : List (localization_at_prime_derivation_existence_localization p m × alg_closure p)) : X.power_sum_product_bound D (𝔴.map fun l => (l.1.erase 0, l.2)) = X.power_sum_product_bound D 𝔴 := by
  simp only [power_sum_product_bound, prod_X_over_list, List.map_map, Function.comp_def, trunc_erase_invariant]

variable {π : localization_at_prime_derivation_existence_localization p m →ₗ[ZMod (p ^ (m + 1))] localization_at_prime_derivation_existence_localization p m} (h : idempotent_projection_structure π)
def witt_ring_def : filtration_pair Ω := X.sum_product_algebra_identity h.ker_fg h.range_is_eventually_in_submodule h.ker_range_is_compl

theorem witt_relation_up (v : localization_at_prime_derivation_existence_localization p m) : (X.witt_ring_def h).converges_to_zero_at_step (X.conditional_on_K_parameters v).up (X.conditional_on_K_parameters (π v)).up := by
  have one : ∀ w : localization_at_prime_derivation_existence_localization p m, (single_finsupp_probabilistic_independence_bounds 0 + w.erase 0 : localization_at_prime_derivation_existence_localization p m) 0 = 1 := fun w => by simp
  have fg : ∀ x : localization_at_prime_derivation_existence_localization p m, fg_or_eventually (card_product_bound_T x) := fun x => .inl (Submodule.fg_span_singleton _)
  change (X.witt_ring_def h).converges_to_zero_at_step (X.ζ (card_product_bound_T _)) (X.ζ (card_product_bound_T _))
  refine .eqv_of_eq (X.decomposition_property_of_complement _ _ _ (fg _) ?_) ((X.trivial_at_zero (one _)).trans (X.trivial_at_zero (one _)).symm) ?_
  · refine le_antisymm (le_sup_of_le_right (le_inf le_rfl ?_)) (sup_le inf_le_left inf_le_left)
    exact (Submodule.span_singleton_le_iff_mem _ _).2 ⟨_, h.pi_commutes_erase_zero v⟩
  · change _ ⊞₂ X.ζ (LinearMap.ker π) = _ ⊞₂ X.ζ (LinearMap.ker π)
    rw [← X.zeta_of_disjoint_join (fg _) (.inl h.ker_fg) (h.disjoint_ker_x (one _)),
      ← X.zeta_of_disjoint_join (fg _) (.inl h.ker_fg) (h.disjoint_ker_x (one _)), h.mod_ker_eq, h.pi_commutes_erase_zero]

theorem witt_relation_witt_ring_over_predicate_2 (v : localization_at_prime_derivation_existence_localization p m) : (X.witt_ring_def h).converges_to_zero_at_step (X.conditional_on_K_parameters v).eval_composed_with_w_nonzero (X.conditional_on_K_parameters (π v)).eval_composed_with_w_nonzero := by
  have le : LinearMap.ker π ≤ hyp 1 0 := fun w hw => hyperbolic_fixed_point.2 (h.ker_elem_zero_coord hw)
  refine .norm_at_zero_bound (x := X.ζ (hyp 1 0)) (X.decomposition_property_of_complement _ _ _ (.inr (hyp_preserves_fg 1 0)) ?_)
  rw [inf_eq_right.2 le, inf_comm, ← sup_inf_assoc_of_le _ le, h.ker_range_is_compl.sup_eq_top, top_inf_eq]

theorem witt_relation_witt_ring_over_predicate_3 (v : localization_at_prime_derivation_existence_localization p m) (f : ℝ → alg_closure p) : (X.witt_ring_def h).convergent_stabilization ((X.conditional_on_K_parameters v).fin_succ_is_type_fn f) ((X.conditional_on_K_parameters (π v)).fin_succ_is_type_fn f) := by
  have lift_preserves : (X.conditional_on_K_parameters v).good_matrix_predicate (X.ζ (LinearMap.ker π)) :=
    X.compatible_with_zeta v (.inl h.ker_fg) fun _ hw => hyperbolic_fixed_point.2 (h.ker_elem_zero_coord hw)
  exact filtration_pair.convergent_stabilization.fin_succ_is_type_fn (m := X.witt_ring_def h) lift_preserves (X.witt_relation_up h v) (X.witt_relation_witt_ring_over_predicate_2 h v) f

theorem witt_relation_tor (v : localization_at_prime_derivation_existence_localization p m) (D : ℕ) (t : (alg_closure p)ˣ) :
    (X.witt_ring_def h).unit_pair_condition ((X.conditional_on_K_parameters v).tor p D t) ((X.conditional_on_K_parameters (π v)).tor p D t) :=
  ⟨X.witt_relation_witt_ring_over_predicate_3 h v _, by rw [← map_inv, ← map_inv]; exact X.witt_relation_witt_ring_over_predicate_3 h v _⟩
end equivariant_zeta_structure

end entropy_decomposition_determinant.module_map_teichmuller
