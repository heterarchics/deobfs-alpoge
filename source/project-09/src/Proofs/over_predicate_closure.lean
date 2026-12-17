module

public import Proofs.elementary_row_level_set
import Proofs.ideal_coefficient_bounds

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p m : ℕ} [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ) {ι : Type}

namespace equivariant_zeta_structure
def Over (𝒩 : Set (cost_structure p m)) (x : Ω.F) : Prop :=
  ∀ (M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (Φ : Ω.tomatroid_structure_entropy_decomposition_determinant_2.Hom M.tomatroid_structure_entropy_decomposition_determinant_2) (h : finite_strict_complete_distance.preserves_length Φ) (n : filtration_pair M),
    (∀ N ∈ 𝒩, n.is_orthogonal_all_levels (map_field_element h (X.ζ N))) → n.is_orthogonal_all_levels (map_field_element h x)
def unit_over_predicate (𝒩 : Set (cost_structure p m)) (φ : weighted_family Ω) : Prop :=
  ∀ (M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (Φ : Ω.tomatroid_structure_entropy_decomposition_determinant_2.Hom M.tomatroid_structure_entropy_decomposition_determinant_2) (h : finite_strict_complete_distance.preserves_length Φ) (n : filtration_pair M),
    (∀ N ∈ 𝒩, n.is_orthogonal_all_levels (map_field_element h (X.ζ N))) → n.commutes_with_all_tovs (hom_induces_alg_endo_subalgebra_map Φ φ)
variable {X} {𝒩 set_2 : Set (cost_structure p m)} {x y : Ω.F} {φ ψ : weighted_family Ω} {c : ℝ}
theorem Over.zeta {N : cost_structure p m} (h : N ∈ 𝒩) : X.Over 𝒩 (X.ζ N) := fun _ _ _ _ hn => hn N h
theorem Over.box (h : X.Over 𝒩 x) (h' : X.Over 𝒩 y) : X.Over 𝒩 (x ⊞₂ y) := fun M Φ l n hn => by
  rw [map_field_element, finite_strict_complete_distance.isometry_preserves_addition_matroid_filtration_valuation]
  exact n.H_dominates_image.mirror_add (h M Φ l n hn) (h' M Φ l n hn)
theorem Over.zero_2 : X.Over 𝒩 0 := fun M Φ l n _ => by
  rw [map_field_element, finite_strict_complete_distance.isometry_maps_zero_to_zero_matroid_filtration_valuation, ← normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2 n.up]
  exact n.H_dominates_image.mirror_smul_x n.H_dominates_image.mirror_point_n 0
theorem Over.stdBasis_x {u : (weighted_family Ω)ˣ} (hu : X.unit_over_predicate 𝒩 u.1) (h : X.Over 𝒩 x) : X.Over 𝒩 (units_to_order_iso u • x) :=
  fun M Φ l n hn => by
    rw [map_field_element_smul_units]
    exact filtration_pair.commutes_with_all_tovs.step_bound_transfer (hu M Φ l n hn) (h M Φ l n hn)
theorem unit_over_predicate.multiset_nil : X.unit_over_predicate 𝒩 1 := fun M Φ l n _ f => by
  rw [map_one]
  exact Commute.one_right _
theorem unit_over_predicate.mul (h : X.unit_over_predicate 𝒩 φ) (h' : X.unit_over_predicate 𝒩 ψ) : X.unit_over_predicate 𝒩 (φ * ψ) := fun M Φ l n hn => by
  rw [map_mul]
  exact (h M Φ l n hn).mul (h' M Φ l n hn)
theorem unit_over_predicate.mem_inv_x {u : (weighted_family Ω)ˣ} (h : X.unit_over_predicate 𝒩 u.1) : X.unit_over_predicate 𝒩 u⁻¹.1 :=
  fun M Φ l n hn => filtration_pair.commutes_with_all_tovs.mem_inv_x (u := Units.map (hom_induces_alg_endo_subalgebra_map Φ).toMonoidHom u) (h M Φ l n hn)
theorem unit_over_predicate.over_of_apply {N : filtration_pair Ω} (h : X.Over 𝒩 N.up) (h' : X.Over 𝒩 N.eval_composed_with_w_nonzero) (f : ℝ → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : X.unit_over_predicate 𝒩 (N.over_of_apply f) :=
  fun M Φ l n hn => by
    rw [N.map_commutes_with_tov l]
    exact filtration_pair.mem_of_stab_up_down_and_function (m := N.map l) (h M Φ l n hn) (h' M Φ l n hn) f
private theorem add_up_witt_ring_over_predicate_2 (k k' : ℕ →₀ ℤ) : (X.cell_as_element_of_omega (k + k')).up = (X.cell_as_element_of_omega k).up ⊞₂ (X.cell_as_element_of_omega k').up := by
  have add : linear_2 (k + k') = linear_2 k + linear_2 k' := funext fun v =>
    Finsupp.sum_add_index' (fun _ => by simp) fun _ _ _ => by rw [Int.cast_add, add_mul]
  refine .trans (congrArg X.C.tag_of ?_) (X.C.to_stepFunction_add _ _)
  rw [← MemLp.toLp_add]
  exact MemLp.toLp_congr _ _ (.of_eq add)
private theorem zero_up_witt_ring_over_predicate_2 : (X.cell_as_element_of_omega 0).up = 0 := by
  refine .trans (congrArg X.C.tag_of ?_) X.C.to_stepFunction_zero
  have zero : linear_2 0 = 0 := funext fun v => Finsupp.sum_zero_index
  exact Lp.ext ((MemLp.coeFn_toLp _).trans ((EventuallyEq.of_eq zero).trans (Lp.coeFn_zero ℝ 2 X.C.ν).symm))
private theorem neg_up (k : ℕ →₀ ℤ) : (X.cell_as_element_of_omega (-k)).up = (X.cell_as_element_of_omega k).eval_composed_with_w_nonzero := by rw [single_index_neg_eq_inverse]; rfl
private def over_add_subgroup_witt_ring_over_predicate_2 (X : equivariant_zeta_structure m Ω κ) (𝒩 : Set (cost_structure p m)) : AddSubgroup (ℕ →₀ ℤ) where
  carrier := {k | X.Over 𝒩 (X.cell_as_element_of_omega k).up ∧ X.Over 𝒩 (X.cell_as_element_of_omega (-k)).up}
  zero_mem' := by rw [Set.mem_ofPred_eq, neg_zero, zero_up_witt_ring_over_predicate_2]; exact ⟨.zero_2, .zero_2⟩
  add_mem' h h' := by rw [Set.mem_ofPred_eq, neg_add, add_up_witt_ring_over_predicate_2, add_up_witt_ring_over_predicate_2]; exact ⟨h.1.box h'.1, h.2.box h'.2⟩
  neg_mem' h := by rw [Set.mem_ofPred_eq, neg_neg]; exact h.symm
theorem over_n_and_up_down_n {k : ℕ →₀ ℤ} (h : ∀ l, k l ≠ 0 → to_subspace_family (single_finsupp_probabilistic_independence_bounds l) ∈ 𝒩 ∧ hyp 1 l ∈ 𝒩) :
    X.Over 𝒩 (X.cell_as_element_of_omega k).up ∧ X.Over 𝒩 (X.cell_as_element_of_omega k).eval_composed_with_w_nonzero := by
  rw [← neg_up]
  change k ∈ over_add_subgroup_witt_ring_over_predicate_2 X 𝒩
  rw [← Finsupp.sum_single k]
  refine sum_mem fun l hl => ?_
  obtain ⟨line, off⟩ := h l (Finsupp.mem_support_iff.1 hl)
  rw [← mul_one (k l), ← smul_eq_mul, ← Finsupp.smul_single]
  refine (over_add_subgroup_witt_ring_over_predicate_2 X 𝒩).zsmul_mem ⟨?_, ?_⟩ _
  · exact X.coordinate_cell_up_is_zeta l ▸ Over.zeta line
  · rw [neg_up]
    exact X.single_index_downward_eq_zeta l ▸ Over.zeta off

private theorem exists_lifted_element (X : equivariant_zeta_structure m Ω κ) (g : transfer_structure_congruence p m) (l : ℕ) {j : ℕ} (hj : j ≤ m + 1) :
    ∃ (M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (Φ : Ω.tomatroid_structure_entropy_decomposition_determinant_2.Hom M.tomatroid_structure_entropy_decomposition_determinant_2) (h : finite_strict_complete_distance.preserves_length Φ) (n : filtration_pair M),
      (∀ N ∈ {N | condition_at_index g l N}, n.is_orthogonal_all_levels (map_field_element h (X.ζ N))) ∧
      ∀ {N : cost_structure p m} {x : Ω.F}, N.FG → N ≤ hyp g l → X.Over {N | condition_at_index g l N} x → n.is_orthogonal_all_levels (map_field_element h (x ⊞₂ X.ζ N)) ∧
        map_field_element h (x ⊞₂ X.ζ (N ⊔ span_scaled_element (probabilistic_independence_bounds.step_update g l) j)) = map_field_element h (x ⊞₂ X.ζ N) ⊞₂ n.up := by
  obtain ⟨M, Φ, h, o, H_dominates_image, step_bound_transfer⟩ := X.multiplication_is_invariant g l j hj
  let n : filtration_pair M := ⟨map_field_element h (X.ζ (span_scaled_element (probabilistic_independence_bounds.step_update g l) j)), o, H_dominates_image⟩
  have off : ∀ N ∈ {N | condition_at_index g l N}, n.is_orthogonal_all_levels (map_field_element h (X.ζ N)) := fun N hN => step_bound_transfer N (.inr hN)
  refine ⟨M, Φ, h, n, off, fun {N x} hN hN' hx => ⟨(hx.box (.zeta (.inl ⟨hN, hN'⟩))) M Φ h n off, ?_⟩⟩
  rw [X.zeta_of_disjoint_join (.inl hN) (.inl (component_is_fg _ _)) (lattice_absorption_coefficients.basis_zero_one_disjoint hN' j)]
  simp only [map_field_element, finite_strict_complete_distance.isometry_preserves_addition_matroid_filtration_valuation]
  exact (n.H_dominates_image.add_assoc_under_relation (hx M Φ h n off) (off N (.inl ⟨hN, hN'⟩))).symm
section quadratic_fourier_condition
variable {g : transfer_structure_congruence p m} {l j : ℕ} (hj : j ≤ m + 1) {N : cost_structure p m} (hN : N.FG) (hN' : N ≤ hyp g l)
  (hx : X.Over {N | condition_at_index g l N} x) (hy : X.Over {N | condition_at_index g l N} y)
include hj hN hN' hx hy
theorem relation_downgrade (h : witt_congruence_pair (x ⊞₂ X.ζ (N ⊔ span_scaled_element (probabilistic_independence_bounds.step_update g l) j)) (y ⊞₂ X.ζ (N ⊔ span_scaled_element (probabilistic_independence_bounds.step_update g l) j)) c) :
    witt_congruence_pair (x ⊞₂ X.ζ N) (y ⊞₂ X.ζ N) c := by
  obtain ⟨M, Φ, log_cubed_bound, n, -, add⟩ := exists_lifted_element X g l hj
  rw [← preserved_under_map_module_map_teichmuller_2 log_cubed_bound, (add hN hN' hx).2, (add hN hN' hy).2] at h
  exact (preserved_under_map_module_map_teichmuller_2 log_cubed_bound).1 (h.relation_descend n.H_dominates_image (add hN hN' hx).1 (add hN hN' hy).1)
theorem relation_downgrade_phi (hφ : X.unit_over_predicate {N | condition_at_index g l N} φ)
    (h : good_shift_structure φ (x ⊞₂ X.ζ (N ⊔ span_scaled_element (probabilistic_independence_bounds.step_update g l) j)) (y ⊞₂ X.ζ (N ⊔ span_scaled_element (probabilistic_independence_bounds.step_update g l) j)) c) :
    good_shift_structure φ (x ⊞₂ X.ζ N) (y ⊞₂ X.ζ N) c := by
  obtain ⟨M, Φ, log_cubed_bound, n, off, add⟩ := exists_lifted_element X g l hj
  rw [← preserved_under_map_module_map_teichmuller_3 log_cubed_bound, (add hN hN' hx).2, (add hN hN' hy).2] at h
  exact (preserved_under_map_module_map_teichmuller_3 log_cubed_bound).1
    (h.relation_descend n.H_dominates_image (add hN hN' hx).1 (add hN hN' hy).1 (filtration_pair.mem_iff_stab_up_and_down_steps.1 (hφ M Φ log_cubed_bound n off)).2)
end quadratic_fourier_condition
theorem relation_downgrade_finset (g : transfer_structure_congruence p m) (s : Finset ℕ) {j : ℕ → ℕ} (hj : ∀ l ∈ s, j l ≤ m + 1)
    (hx : ∀ l ∈ s, X.Over {N | condition_at_index g l N} x) (hy : ∀ l ∈ s, X.Over {N | condition_at_index g l N} y)
    (h : witt_congruence_pair (x ⊞₂ X.ζ (⨆ l ∈ s, span_scaled_element (probabilistic_independence_bounds.step_update g l) (j l))) (y ⊞₂ X.ζ (⨆ l ∈ s, span_scaled_element (probabilistic_independence_bounds.step_update g l) (j l))) c) :
    witt_congruence_pair x y c := by
  induction s using Finset.induction_on with
  | empty => simpa [X.f_is_additive.bot] using h
  | insert l s hl ih =>
    have mem := Finset.mem_insert_self l s
    rw [Finset.iSup_insert, sup_comm] at h
    refine ih (fun a ha => hj a (Finset.mem_insert_of_mem ha)) (fun a ha => hx a (Finset.mem_insert_of_mem ha))
      (fun a ha => hy a (Finset.mem_insert_of_mem ha)) (relation_downgrade (hj l mem) ?_ ?_ (hx l mem) (hy l mem) h)
    · exact Submodule.fg_biSup _ _ fun a _ => component_is_fg _ _
    · exact iSup₂_le fun a ha => (lattice_absorption_coefficients.coeff_bounded_by_max _ _).trans (lattice_absorption_coefficients.cross_coefficient_bound g fun e => hl (e ▸ ha))

variable (X) in
def divisibility_condition_algebra (k : ℕ →₀ ℤ) (B : cost_structure p m) : Prop := uniformly_bounded_sequence (X.cell_as_element_of_omega k) p fun _ (_ : Unit) => X.ζ B
namespace divisibility_condition_algebra
variable {k k' : ℕ →₀ ℤ} {B B' : cost_structure p m}
theorem divisibility_condition_intro (h : fg_or_eventually B) (e : diophantine_approximation_main_4 k B) : X.divisibility_condition_algebra k B := uniformly_bounded_sequence.norm_at_zero_bound fun _ _ => X.single_index_compatible_with_zeta h e
theorem add (h : X.divisibility_condition_algebra k B) (h' : X.divisibility_condition_algebra k' B) : X.divisibility_condition_algebra (k + k') B := single_index_add_compatible h h'
theorem approx_scalar_family (e : ℕ) (h : X.divisibility_condition_algebra ((p ^ e : ℤ) • k) B) : X.divisibility_condition_algebra k B := power_multiple_index_descent e h
theorem map {g : transfer_structure_congruence p m} (hg : level_set_preservation_module_map_teichmuller g k k') (hB : fg_or_eventually B) (h : X.divisibility_condition_algebra k B) : X.divisibility_condition_algebra k' (map_scalar_mult g B) := by
  have indicator_weighted_sum_circuit_complexity_encoding := X.preserves_under_action_witt_ring_over_predicate_2 (g := g) h
  simp only [X.action_maps_single_index hg, X.action_on_zeta_equiv g hB] at indicator_weighted_sum_circuit_complexity_encoding
  exact indicator_weighted_sum_circuit_complexity_encoding
theorem sup_2 (hB : fg_or_eventually B) (hB' : fg_or_eventually B') (d : Disjoint B B') (h : X.divisibility_condition_algebra k B) (h' : X.divisibility_condition_algebra k B') :
    X.divisibility_condition_algebra k (B ⊔ B') := by
  rw [divisibility_condition_algebra, X.zeta_of_disjoint_join hB hB' d]
  exact uniformly_bounded_sequence.box h h'
private theorem swap {A : cost_structure p m} (n : filtration_pair Ω) (hn : n.up = X.ζ A) (hA : fg_or_eventually A) (hB : fg_or_eventually B) (hB' : fg_or_eventually B')
    (sup : B' ⊔ A = B ⊔ A) (inf : B' ⊓ A = B ⊓ A) (step_bound_transfer : n.is_orthogonal_all_levels (X.ζ B')) (up : (X.cell_as_element_of_omega k).is_orthogonal_all_levels n.up)
    (cond_exp_invariant_under_equivalence : n.is_orthogonal_all_levels (X.cell_as_element_of_omega k).up ∧ n.is_orthogonal_all_levels (X.cell_as_element_of_omega k).eval_composed_with_w_nonzero) (h : X.divisibility_condition_algebra k B) : X.divisibility_condition_algebra k B' := by
  obtain ⟨c, hc⟩ := uniformly_bounded_sequence.box h (uniformly_bounded_sequence.norm_at_zero_bound fun _ _ => up)
  have convolution_shift_identity_witt_vector_measure : X.ζ B ⊞₂ n.up = X.ζ B' ⊞₂ n.up := by rw [hn, X.f_is_additive.mod _ _ hB hA, X.f_is_additive.mod _ _ hB' hA, sup, inf]
  exact ⟨c, hc.mono fun D hD i => filtration_pair.bounded_lattice_approximation.relation_descend step_bound_transfer cond_exp_invariant_under_equivalence.1 cond_exp_invariant_under_equivalence.2 (convolution_shift_identity_witt_vector_measure ▸ hD i)⟩
private theorem divisibility_condition_erase {a : ℕ} (hB : B.FG) (off : B ≤ hyp 1 a) (line : B' ≤ to_subspace_family (single_finsupp_probabilistic_independence_bounds a)) (h : X.divisibility_condition_algebra k (B ⊔ B')) :
    X.divisibility_condition_algebra (k.erase a) B := by
  obtain ⟨j, hj, rfl⟩ := lattice_absorption_coefficients.nat_represented_by_coefficient line
  have erase : k.erase a = k + Finsupp.single a (-k a) := by
    rw [Finsupp.single_neg, ← sub_eq_add_neg, eq_sub_iff_add_eq, Finsupp.erase_add_single]
  obtain ⟨c, hc⟩ := h.add (divisibility_condition_intro (.inl (hB.sup (component_is_fg _ _))) (lattice_absorption_coefficients.finsupp_single_bound off line (-k a)))
  rw [← erase] at hc
  have line_condition := over_n_and_up_down_n (X := X) (𝒩 := {N | condition_at_index 1 a N}) (k := k.erase a) fun l hl =>
    lattice_absorption_coefficients.orthogonality_condition_lattice_absorption_coefficients fun e => hl (e ▸ Finsupp.erase_same)
  refine ⟨c, hc.mono fun D hD i f hf almost_everywhere_main_result => ?_⟩
  have relation_down := relation_downgrade_phi (g := 1) hj hB off .zero_2 .zero_2 (.over_of_apply line_condition.1 line_condition.2 f)
    (by rw [midpoint_zero_left]; exact hD i f hf almost_everywhere_main_result)
  simpa only [midpoint_zero_left] using relation_down
theorem proj (hB : B.FG) (a : ℕ) (h : X.divisibility_condition_algebra k B) : X.divisibility_condition_algebra (k.erase a) (B.map (frobenius_complement_map a)) := by
  have line : (to_subspace_family (single_finsupp_probabilistic_independence_bounds a) : cost_structure p m).FG := Submodule.fg_span_singleton _
  have fg : ((B ⊔ to_subspace_family (single_finsupp_probabilistic_independence_bounds a)) ⊓ hyp 1 a).FG := fg_downward_closed (hB.sup line) inf_le_left
  have adm : fg_or_eventually ((B ⊔ to_subspace_family (single_finsupp_probabilistic_independence_bounds a)) ⊓ hyp 1 a ⊔ B ⊓ to_subspace_family (single_finsupp_probabilistic_independence_bounds a)) := .inl (fg.sup (fg_downward_closed hB inf_le_left))
  rw [lattice_absorption_coefficients.map_decomposition_lattice_absorption_coefficients]
  refine divisibility_condition_erase fg inf_le_right (B' := B ⊓ to_subspace_family (single_finsupp_probabilistic_independence_bounds a)) inf_le_right ?_
  exact swap (X.coordinate_cell a) (X.coordinate_cell_up_is_zeta a) (.inl line) (.inl hB) adm (lattice_absorption_coefficients.lattice_absorption_join (lattice_absorption_coefficients.compl_pair_from_nat a) B)
    (lattice_absorption_coefficients.lattice_absorption_meet (lattice_absorption_coefficients.compl_pair_from_nat a) B) (X.single_index_compatible_with_zeta adm (lattice_absorption_coefficients.finsupp_single_bound inf_le_right inf_le_right 1))
    (X.single_index_up_down_compatible k _).1 (X.single_index_up_down_compatible _ k) h
theorem combine_x (hB : B.FG) (a : ℕ) (h : X.divisibility_condition_algebra k B) : X.divisibility_condition_algebra (k.erase a) (B ⊓ hyp 1 a) := by
  have fg : (B ⊓ hyp 1 a).FG := fg_downward_closed hB inf_le_left
  have adm : fg_or_eventually (B ⊓ hyp 1 a ⊔ (B ⊔ hyp 1 a) ⊓ to_subspace_family (single_finsupp_probabilistic_independence_bounds a)) :=
    .inl (fg.sup (fg_downward_closed (Submodule.fg_span_singleton _) inf_le_right))
  refine divisibility_condition_erase fg inf_le_right (B' := (B ⊔ hyp 1 a) ⊓ to_subspace_family (single_finsupp_probabilistic_independence_bounds a)) inf_le_right ?_
  refine swap (X.coordinate_cell a).tag_negate (X.single_index_downward_eq_zeta a) (.inr (hyp_preserves_fg 1 a)) (.inl hB) adm ?_ ?_
    (X.single_index_compatible_with_zeta adm (lattice_absorption_coefficients.finsupp_single_bound inf_le_right inf_le_right 1)).symm (X.single_index_up_down_compatible k _).2
    ⟨(X.single_index_up_down_compatible _ k).1.symm, (X.single_index_up_down_compatible _ k).2.symm⟩ h
  · rw [sup_comm (B ⊓ hyp 1 a)]
    exact lattice_absorption_coefficients.lattice_absorption_join (lattice_absorption_coefficients.compl_pair_from_nat a).symm B
  · rw [sup_comm (B ⊓ hyp 1 a)]
    exact lattice_absorption_coefficients.lattice_absorption_meet (lattice_absorption_coefficients.compl_pair_from_nat a).symm B
theorem flat_case_split (h : X.divisibility_condition_algebra k B) (ι : Type) : uniformly_bounded_sequence (X.cell_as_element_of_omega k) p fun _ (_ : ι) => X.ζ B := h.comp fun _ _ => ()
end divisibility_condition_algebra
end equivariant_zeta_structure

end entropy_decomposition_determinant.module_map_teichmuller
