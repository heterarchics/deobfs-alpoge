module

public import Proofs.level_set_submodule
import Proofs.lattice_norm_spans

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p m : ℕ} [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (positive_valuation_set p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ) {ι : Type}

namespace equivariant_zeta_structure
def Over (𝒩 : Set (theta_function_properties_trace_identities_and_valuation_bounds p m)) (x : Ω.F) : Prop :=
  ∀ (M : finite_strict_complete_distance.{0} (positive_valuation_set p)) (Φ : Ω.tomatroid_structure_entropy_decomposition_determinant_4.Hom M.tomatroid_structure_entropy_decomposition_determinant_4) (h : finite_strict_complete_distance.preserves_length Φ) (n : filtration_pair M),
    (∀ N ∈ 𝒩, n.good_matrix_predicate (transported_element h (X.ζ N))) → n.good_matrix_predicate (transported_element h x)
def unit_over_predicate (𝒩 : Set (theta_function_properties_trace_identities_and_valuation_bounds p m)) (φ : weighted_family Ω) : Prop :=
  ∀ (M : finite_strict_complete_distance.{0} (positive_valuation_set p)) (Φ : Ω.tomatroid_structure_entropy_decomposition_determinant_4.Hom M.tomatroid_structure_entropy_decomposition_determinant_4) (h : finite_strict_complete_distance.preserves_length Φ) (n : filtration_pair M),
    (∀ N ∈ 𝒩, n.good_matrix_predicate (transported_element h (X.ζ N))) → n.commutes_with_all_tovs (hom_induces_alg_endo_subalgebra_map Φ φ)
variable {X} {𝒩 set_3 : Set (theta_function_properties_trace_identities_and_valuation_bounds p m)} {x y : Ω.F} {φ ψ : weighted_family Ω} {c : ℝ}
theorem Over.zeta {N : theta_function_properties_trace_identities_and_valuation_bounds p m} (h : N ∈ 𝒩) : X.Over 𝒩 (X.ζ N) := fun _ _ _ _ hN => hN N h
theorem Over.box (h : X.Over 𝒩 x) (h' : X.Over 𝒩 y) : X.Over 𝒩 (x ⊞₂ y) := fun M Φ hΦ n hN => by
  rw [transported_element, finite_strict_complete_distance.map_preserves_addition_matroid_filtration_valuation]; exact n.weight_inverse_exists.between_add_closed (h M Φ hΦ n hN) (h' M Φ hΦ n hN)
theorem Over.integrable_zero_2 : X.Over 𝒩 0 := fun _ Φ hΦ n _ => by
  rw [transported_element, finite_strict_complete_distance.map_preserves_zero_matroid_filtration_valuation, ← normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3 n.up]; exact n.weight_inverse_exists.mirror_smul_x n.weight_inverse_exists.mirror_point_n 0
theorem Over.lift_mul_invariance {u : (weighted_family Ω)ˣ} (hu : X.unit_over_predicate 𝒩 u.1) (h : X.Over 𝒩 x) : X.Over 𝒩 (units_to_order_iso_sub u • x) :=
  fun M Φ hΦ n hN => by rw [map_field_element_smul_units]; exact (hu M Φ hΦ n hN).transitive_via (h M Φ hΦ n hN)
theorem unit_over_predicate.one_2 : X.unit_over_predicate 𝒩 1 := fun _ _ _ _ _ _ => by rw [map_one]; exact .one_right _
theorem unit_over_predicate.mul (h : X.unit_over_predicate 𝒩 φ) (h' : X.unit_over_predicate 𝒩 ψ) : X.unit_over_predicate 𝒩 (φ * ψ) :=
  fun M Φ hΦ n hN => by rw [map_mul]; exact (h M Φ hΦ n hN).mul (h' M Φ hΦ n hN)
theorem unit_over_predicate.action_preserves_membership {u : (weighted_family Ω)ˣ} (h : X.unit_over_predicate 𝒩 u.1) : X.unit_over_predicate 𝒩 u⁻¹.1 :=
  fun M Φ hΦ n hN => filtration_pair.commutes_with_all_tovs.action_preserves_membership (u := Units.map (hom_induces_alg_endo_subalgebra_map Φ).toMonoidHom u) (h M Φ hΦ n hN)
theorem unit_over_predicate.of_Over_pair {N : filtration_pair Ω} (h : X.Over 𝒩 N.up) (h' : X.Over 𝒩 N.bounded_of_succ) (f : ℝ → positive_valuation_set p) :
    X.unit_over_predicate 𝒩 (N.of_Over_pair f) := fun M Φ hΦ n hN => by
  rw [N.hom_commutes_with hΦ]; exact filtration_pair.of_filtration_pair_tov_chain_2 (m := N.map hΦ) (h M Φ hΦ n hN) (h' M Φ hΦ n hN) f
private theorem add_up_witt_ring_over_predicate_3 (k k' : ℕ →₀ ℤ) : (X.linear_map_from_multiset (k + k')).up = (X.linear_map_from_multiset k).up ⊞₂ (X.linear_map_from_multiset k').up := by
  have e : linear_combination_of_evaluations (k + k') = linear_combination_of_evaluations k + linear_combination_of_evaluations k' :=
    funext fun _ => by simp [linear_combination_of_evaluations, Finsupp.sum_add_index', add_mul]
  unfold equivariant_zeta_structure.linear_map_from_multiset element_from_sq_integrable
  dsimp only
  rw [← measure_cell_structure.lp_to_step_additive, ← MemLp.toLp_add]
  exact congrArg _ (MemLp.toLp_congr _ _ (.of_forall (congrFun e)))
private theorem zero_up_witt_ring_over_predicate_3 : (X.linear_map_from_multiset 0).up = 0 := by
  have e : linear_combination_of_evaluations (0 : ℕ →₀ ℤ) = 0 := funext fun _ => by simp [linear_combination_of_evaluations]
  unfold equivariant_zeta_structure.linear_map_from_multiset element_from_sq_integrable
  dsimp only
  rw [MemLp.toLp_congr (X.satisfies_C_condition 0).mem MemLp.zero (.of_forall (congrFun e)), MemLp.toLp_zero,
    measure_cell_structure.lp_to_step_zero]
private def over_add_subgroup_witt_ring_over_predicate_3 (X : equivariant_zeta_structure m Ω κ) (𝒩 : Set (theta_function_properties_trace_identities_and_valuation_bounds p m)) : AddSubgroup (ℕ →₀ ℤ) where
  carrier := {k | X.Over 𝒩 (X.linear_map_from_multiset k).up ∧ X.Over 𝒩 (X.linear_map_from_multiset (-k)).up}
  zero_mem' := by rw [Set.mem_ofPred_eq, neg_zero, zero_up_witt_ring_over_predicate_3]; exact ⟨.integrable_zero_2, .integrable_zero_2⟩
  add_mem' h h' := by
    rw [Set.mem_ofPred_eq, neg_add, add_up_witt_ring_over_predicate_3, add_up_witt_ring_over_predicate_3]; exact ⟨h.1.box h'.1, h.2.box h'.2⟩
  neg_mem' h := by rw [Set.mem_ofPred_eq, neg_neg]; exact h.symm
theorem over_of_support_condition {k : ℕ →₀ ℤ} (h : ∀ l, k l ≠ 0 → closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds l) ∈ 𝒩 ∧ hyp 1 l ∈ 𝒩) :
    X.Over 𝒩 (X.linear_map_from_multiset k).up ∧ X.Over 𝒩 (X.linear_map_from_multiset k).bounded_of_succ := by
  have hk : k ∈ over_add_subgroup_witt_ring_over_predicate_3 X 𝒩 := by
    rw [← Finsupp.sum_single k]
    refine (over_add_subgroup_witt_ring_over_predicate_3 X 𝒩).sum_mem fun l hl => ?_
    rw [← Finsupp.smul_single_one]
    obtain ⟨h1, h2⟩ := h l (Finsupp.mem_support_iff.1 hl)
    refine zsmul_mem (?_ : _ ∧ _) _
    rw [X.negation_witt_ring_over_predicate]
    show X.Over 𝒩 (X.coordinate_cell l).up ∧ X.Over 𝒩 (X.coordinate_cell l).bounded_of_succ
    rw [X.coordinate_cell_up_is_zeta, X.single_index_downward_eq_zeta]; exact ⟨.zeta h1, .zeta h2⟩
  exact ⟨hk.1, by simpa [X.negation_witt_ring_over_predicate, filtration_pair.neg_2] using hk.2⟩

private theorem existence_of_qualifying_hom (X : equivariant_zeta_structure m Ω κ) (g : transfer_structure_congruence p m) (l : ℕ) {j : ℕ} (hj : j ≤ m + 1) :
    ∃ (M : finite_strict_complete_distance.{0} (positive_valuation_set p)) (Φ : Ω.tomatroid_structure_entropy_decomposition_determinant_4.Hom M.tomatroid_structure_entropy_decomposition_determinant_4) (h : finite_strict_complete_distance.preserves_length Φ) (n : filtration_pair M),
      (∀ N ∈ {N | condition_at_index g l N}, n.good_matrix_predicate (transported_element h (X.ζ N))) ∧
      ∀ {N : theta_function_properties_trace_identities_and_valuation_bounds p m} {x : Ω.F}, N.FG → N ≤ hyp g l → X.Over {N | condition_at_index g l N} x →
        n.good_matrix_predicate (transported_element h (x ⊞₂ X.ζ N)) ∧
        transported_element h (x ⊞₂ X.ζ (N ⊔ height_inv_real_le_two (probabilistic_independence_bounds.apply_group_element_at_index g l) j)) = transported_element h (x ⊞₂ X.ζ N) ⊞₂ n.up := by
  obtain ⟨M, Φ, hΦ, o, weight_inverse_exists, transitive_via⟩ := X.multiplicative_theta_operator_algebra g l j hj
  let n : filtration_pair M := ⟨_, o, weight_inverse_exists⟩
  have off : ∀ N ∈ {N | condition_at_index g l N}, n.good_matrix_predicate (transported_element hΦ (X.ζ N)) := fun N hN => transitive_via N (.inr hN)
  refine ⟨M, Φ, hΦ, n, off, fun {N x} hN hN' hx =>
    ⟨(hx.box (.zeta (.inl ⟨hN, hN'⟩))) M Φ hΦ n off, ?_⟩⟩
  rw [X.zeta_join_disjoint (.inl hN) (.inl (is_fg_module_map_teichmuller_3 _ _)) (lattice_absorption_coefficients.trunc_zero_one_disjoint hN' j)]
  simp only [transported_element, finite_strict_complete_distance.map_preserves_addition_matroid_filtration_valuation]
  exact (n.weight_inverse_exists.smooth_add_assoc (hx M Φ hΦ n off) (off N (.inl ⟨hN, hN'⟩))).symm
section cubic_rational_function_identity
variable {g : transfer_structure_congruence p m} {l j : ℕ} (hj : j ≤ m + 1) {N : theta_function_properties_trace_identities_and_valuation_bounds p m} (hN : N.FG) (hN' : N ≤ hyp g l)
  (hx : X.Over {N | condition_at_index g l N} x) (hy : X.Over {N | condition_at_index g l N} y)
include hj hN hN' hx hy
theorem relation_downward_transfer
    (h : witt_congruence_pair (x ⊞₂ X.ζ (N ⊔ height_inv_real_le_two (probabilistic_independence_bounds.apply_group_element_at_index g l) j)) (y ⊞₂ X.ζ (N ⊔ height_inv_real_le_two (probabilistic_independence_bounds.apply_group_element_at_index g l) j)) c) :
    witt_congruence_pair (x ⊞₂ X.ζ N) (y ⊞₂ X.ζ N) c := by
  obtain ⟨M, Φ, hΦ, n, -, e⟩ := existence_of_qualifying_hom X g l hj
  rw [← transported_distance_eq hΦ, (e hN hN' hx).2, (e hN hN' hy).2] at h
  exact (transported_distance_eq hΦ).1 (h.of_stab n.weight_inverse_exists (e hN hN' hx).1 (e hN hN' hy).1)
theorem downward_transfer (hφ : X.unit_over_predicate {N | condition_at_index g l N} φ)
    (h : good_shift_structure φ (x ⊞₂ X.ζ (N ⊔ height_inv_real_le_two (probabilistic_independence_bounds.apply_group_element_at_index g l) j))
      (y ⊞₂ X.ζ (N ⊔ height_inv_real_le_two (probabilistic_independence_bounds.apply_group_element_at_index g l) j)) c) :
    good_shift_structure φ (x ⊞₂ X.ζ N) (y ⊞₂ X.ζ N) c := by
  obtain ⟨M, Φ, hΦ, n, off, e⟩ := existence_of_qualifying_hom X g l hj
  rw [← transported_eq hΦ, (e hN hN' hx).2, (e hN hN' hy).2] at h
  exact (transported_eq hΦ).1
    (h.of_stab n.weight_inverse_exists (e hN hN' hx).1 (e hN hN' hy).1 (filtration_pair.iff_stab_step.1 (hφ M Φ hΦ n off)).2)
end cubic_rational_function_identity
theorem cancel_shifted_coincidence (g : transfer_structure_congruence p m) (s : Finset ℕ) {j : ℕ → ℕ} (hj : ∀ l ∈ s, j l ≤ m + 1)
    (hx : ∀ l ∈ s, X.Over {N | condition_at_index g l N} x) (hy : ∀ l ∈ s, X.Over {N | condition_at_index g l N} y)
    (h : witt_congruence_pair (x ⊞₂ X.ζ (⨆ l ∈ s, height_inv_real_le_two (probabilistic_independence_bounds.apply_group_element_at_index g l) (j l)))
      (y ⊞₂ X.ζ (⨆ l ∈ s, height_inv_real_le_two (probabilistic_independence_bounds.apply_group_element_at_index g l) (j l))) c) :
    witt_congruence_pair x y c := by
  induction s using Finset.induction_on with
  | empty => simpa [X.f_prime_additive.bot] using h
  | insert l s hl ih =>
    have hl' := Finset.mem_insert_self l s
    have sub {P : ℕ → Prop} (hP : ∀ a ∈ insert l s, P a) : ∀ a ∈ s, P a :=
      fun a ha => hP a (Finset.mem_insert_of_mem ha)
    rw [Finset.iSup_insert, sup_comm] at h
    refine ih (sub hj) (sub hx) (sub hy) (relation_downward_transfer (hj l hl') ?_ ?_ (hx l hl') (hy l hl') h)
    · exact Submodule.fg_biSup _ _ fun a _ => is_fg_module_map_teichmuller_3 _ _
    · exact iSup₂_le fun a ha =>
        (lattice_absorption_coefficients.norm_upper_bound_lattice_absorption_coefficients _ _).trans (lattice_absorption_coefficients.cross_index_norm_bound g fun e => hl (e ▸ ha))

variable (X) in
def divisibility_condition_algebra (k : ℕ →₀ ℤ) (B : theta_function_properties_trace_identities_and_valuation_bounds p m) : Prop := eventually_bounded_family (X.linear_map_from_multiset k) p fun _ (_ : Unit) => X.ζ B
namespace divisibility_condition_algebra
variable {k k' : ℕ →₀ ℤ} {B B' : theta_function_properties_trace_identities_and_valuation_bounds p m}
theorem divisibility_condition_intro (h : fg_or_eventually B) (e : diophantine_approximation_main_3 k B) : X.divisibility_condition_algebra k B := eventually_bounded_family.zero_base_norm_bound_properties fun _ _ => X.unnamed_witt_ring_over_predicate h e
theorem add (h : X.divisibility_condition_algebra k B) (h' : X.divisibility_condition_algebra k' B) : X.divisibility_condition_algebra (k + k') B := additive_closure h h'
theorem approximation_cong_scalar (e : ℕ) (h : X.divisibility_condition_algebra ((p ^ e : ℤ) • k) B) : X.divisibility_condition_algebra k B := scalar_multiple_descent e h
theorem map {g : transfer_structure_congruence p m} (hg : level_set_preservation_module_map_teichmuller g k k') (hB : fg_or_eventually B) (h : X.divisibility_condition_algebra k B) : X.divisibility_condition_algebra k' (map_submodule_by_linear g B) := by
  have exists_structure_with_range_property := X.preserves_under_action_witt_ring_over_predicate_3 (g := g) h
  simp only [X.equivariance_of_witt_ring_over_predicate_2 hg, X.zeta_mul_action g hB] at exists_structure_with_range_property
  exact exists_structure_with_range_property
theorem height_sup_le_bounded_arithmetic_instances_3 (hB : fg_or_eventually B) (hB' : fg_or_eventually B') (d : Disjoint B B') (h : X.divisibility_condition_algebra k B) (h' : X.divisibility_condition_algebra k B') :
    X.divisibility_condition_algebra k (B ⊔ B') := by
  rw [divisibility_condition_algebra, X.zeta_join_disjoint hB hB' d]; exact h.box h'
private theorem swap {A : theta_function_properties_trace_identities_and_valuation_bounds p m} (n : filtration_pair Ω) (hn : n.up = X.ζ A) (hA : fg_or_eventually A) (hB : fg_or_eventually B)
    (hB' : fg_or_eventually B') (sup : B' ⊔ A = B ⊔ A) (inf : B' ⊓ A = B ⊓ A) (transitive_via : n.good_matrix_predicate (X.ζ B'))
    (up : (X.linear_map_from_multiset k).good_matrix_predicate n.up)
    (mapped_G_satisfies_condition : n.good_matrix_predicate (X.linear_map_from_multiset k).up ∧ n.good_matrix_predicate (X.linear_map_from_multiset k).bounded_of_succ) (h : X.divisibility_condition_algebra k B) : X.divisibility_condition_algebra k B' := by
  obtain ⟨c, hc⟩ := h.box (eventually_bounded_family.zero_base_norm_bound_properties fun _ _ => up)
  have e : X.ζ B ⊞₂ n.up = X.ζ B' ⊞₂ n.up := by
    rw [hn, X.f_prime_additive.mod _ _ hB hA, X.f_prime_additive.mod _ _ hB' hA, sup, inf]
  exact ⟨c, hc.mono fun D hD i => filtration_pair.bounded_lattice_approximation.of_stab transitive_via mapped_G_satisfies_condition.1 mapped_G_satisfies_condition.2 (e ▸ hD i)⟩
private theorem erase_decompose {a : ℕ} (hB : B.FG) (off : B ≤ hyp 1 a) (line : B' ≤ closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds a))
    (h : X.divisibility_condition_algebra k (B ⊔ B')) :
    X.divisibility_condition_algebra (k.erase a) B := by
  obtain ⟨j, hj, rfl⟩ := lattice_absorption_coefficients.norm_decomposition_exists line
  have e : k + Finsupp.single a (-k a) = k.erase a := by
    rw [Finsupp.single_neg, ← sub_eq_add_neg, sub_eq_iff_eq_add, Finsupp.erase_add_single]
  obtain ⟨c, hc⟩ := e ▸ h.add (divisibility_condition_intro (.inl (hB.sup (is_fg_module_map_teichmuller_3 _ _)))
    (lattice_absorption_coefficients.finsupp_single_coprime_condition off line (-k a)))
  have w := over_of_support_condition (X := X) (𝒩 := {N | condition_at_index 1 a N}) (k := k.erase a) fun l hl =>
    lattice_absorption_coefficients.coprimality_at_distinct_index fun e => hl (e ▸ Finsupp.erase_same)
  refine ⟨c, hc.mono fun D hD i f hf affine_transform => ?_⟩
  simpa only [midpoint_zero_left] using downward_transfer (g := 1) hj hB off .integrable_zero_2 .integrable_zero_2 (.of_Over_pair w.1 w.2 f)
    (by rw [midpoint_zero_left]; exact hD i f hf affine_transform)
theorem proj (hB : B.FG) (a : ℕ) (h : X.divisibility_condition_algebra k B) : X.divisibility_condition_algebra (k.erase a) (B.map (existence_of_commuting_projection a)) := by
  have line : (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds a) : theta_function_properties_trace_identities_and_valuation_bounds p m).FG := Submodule.fg_span_singleton _
  have fg : ((B ⊔ closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds a)) ⊓ hyp 1 a).FG := submodule_fg_of_le_fg (hB.sup line) inf_le_left
  have adm : fg_or_eventually ((B ⊔ closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds a)) ⊓ hyp 1 a ⊔ B ⊓ closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds a)) :=
    .inl (fg.sup (submodule_fg_of_le_fg hB inf_le_left))
  have hc := lattice_absorption_coefficients.compl_pair_from_nat (p := p) (m := m) a
  rw [lattice_absorption_coefficients.map_decomposition_formula]
  refine erase_decompose fg inf_le_right (B' := B ⊓ closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds a)) inf_le_right ?_
  exact swap (X.coordinate_cell a) (X.coordinate_cell_up_is_zeta a) (.inl line) (.inl hB) adm (lattice_absorption_coefficients.lattice_absorption_join hc B)
    (lattice_absorption_coefficients.lattice_absorption_law hc B)
    (X.unnamed_witt_ring_over_predicate adm (lattice_absorption_coefficients.finsupp_single_coprime_condition inf_le_right inf_le_right 1)) (X.single_index_up_down_compatible k _).1
    (X.single_index_up_down_compatible _ k) h
theorem good_map_inter (hB : B.FG) (a : ℕ) (h : X.divisibility_condition_algebra k B) : X.divisibility_condition_algebra (k.erase a) (B ⊓ hyp 1 a) := by
  have fg : (B ⊓ hyp 1 a).FG := submodule_fg_of_le_fg hB inf_le_left
  have adm : fg_or_eventually (B ⊓ hyp 1 a ⊔ (B ⊔ hyp 1 a) ⊓ closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds a)) :=
    .inl (fg.sup (submodule_fg_of_le_fg (Submodule.fg_span_singleton _) inf_le_right))
  have hc := (lattice_absorption_coefficients.compl_pair_from_nat (p := p) (m := m) a).symm
  refine erase_decompose fg inf_le_right (B' := (B ⊔ hyp 1 a) ⊓ closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds a)) inf_le_right ?_
  refine swap (X.coordinate_cell a).neg_2 (X.single_index_downward_eq_zeta a) (.inr (hyp_satisfies_property 1 a)) (.inl hB) adm ?_ ?_
    (X.unnamed_witt_ring_over_predicate adm (lattice_absorption_coefficients.finsupp_single_coprime_condition inf_le_right inf_le_right 1)).symm
    (X.single_index_up_down_compatible k _).2
    ⟨(X.single_index_up_down_compatible _ k).1.symm, (X.single_index_up_down_compatible _ k).2.symm⟩ h
  all_goals rw [sup_comm (B ⊓ hyp 1 a)]
  exacts [lattice_absorption_coefficients.lattice_absorption_join hc B, lattice_absorption_coefficients.lattice_absorption_law hc B]
theorem height_bind_le (h : X.divisibility_condition_algebra k B) (ι : Type) : eventually_bounded_family (X.linear_map_from_multiset k) p fun _ (_ : ι) => X.ζ B :=
  h.comp fun _ _ => ()
end divisibility_condition_algebra
end equivariant_zeta_structure

end entropy_decomposition_determinant.module_map_teichmuller
