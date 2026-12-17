module
public import Proofs.zeta_map_complementary_subgroups
public import Proofs.lattice_valuation_preservation

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space probabilistic_independence_bounds finite_strict_complete_distance
variable {p m : ℕ} [Fact p.Prime] {Ω M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} (φ : Ω.tomatroid_structure_entropy_decomposition_determinant_2.Hom M.tomatroid_structure_entropy_decomposition_determinant_2)
  (h : ∀ A : Ω.Sub Unit, neg_log (M := M) (φ.app Unit A) = neg_log A)

theorem map_preserves_module_map_teichmuller_2 (x : Ω.F) : norm_from_origin (cone_maps_to_cone φ h x) = norm_from_origin x := by
  rw [norm_from_origin, ← finite_strict_complete_distance.isometry_maps_zero_to_zero_matroid_filtration_valuation φ h, (isometry_is_isometry φ h).dist_eq, norm_from_origin]

theorem map_preserves_iff {x : Ω.F} : sub_equiv_mapped_inductive (cone_maps_to_cone φ h x) ↔ sub_equiv_mapped_inductive x := by
  rw [sub_equiv_mapped_inductive, sub_equiv_mapped_inductive, finite_strict_complete_distance.map_preserves_first_component, map_preserves_module_map_teichmuller_2]

theorem Cone.cone_maps_to_cone {gen : Set Ω.F} {bounded_annihilator_existence : Set M.F} (e : ∀ y ∈ gen, cone_maps_to_cone φ h y ∈ bounded_annihilator_existence) {y : Ω.F} (hy : Cone gen y) :
    Cone bounded_annihilator_existence (cone_maps_to_cone φ h y) := by
  induction hy with
  | gen hy => exact .gen (e _ hy)
  | zero => rw [finite_strict_complete_distance.isometry_maps_zero_to_zero_matroid_filtration_valuation]; exact .zero
  | box _ _ a b => rw [finite_strict_complete_distance.isometry_preserves_addition_matroid_filtration_valuation]; exact .box a b
  | smul c _ a => rw [finite_strict_complete_distance.isometry_preserves_smul_matroid_filtration_valuation]; exact .smul c a

theorem map_commutes_with_module_map_teichmuller (a b c : Ω.F) :
    (fun v => cone_maps_to_cone φ h (one_point_case_split_module_map_teichmuller a b c v)) = one_point_case_split_module_map_teichmuller (cone_maps_to_cone φ h a) (cone_maps_to_cone φ h b) (cone_maps_to_cone φ h c) := by
  funext v
  simp only [one_point_case_split_module_map_teichmuller, apply_ite (cone_maps_to_cone φ h)]

theorem sum_injective_under_map_module_map_teichmuller_2 {N : Finset (OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))} {z z' : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) → Ω.F}
    (e : limit_under_at_top_construction p N (fun v => cone_maps_to_cone φ h (z v)) = limit_under_at_top_construction p N fun v => cone_maps_to_cone φ h (z' v)) : limit_under_at_top_construction p N z = limit_under_at_top_construction p N z' :=
  matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2.map_injective_martingale_evaluation_projection_properties _ _ fun s => (isometry_is_isometry φ h).injective <| by
    rw [eval_at_point_probabilistic_independence_bounds, eval_at_point_probabilistic_independence_bounds, ← agg_commutes_with_hom, ← agg_commutes_with_hom, ← eval_at_point_probabilistic_independence_bounds, ← eval_at_point_probabilistic_independence_bounds, e]

omit [Fact p.Prime] in
theorem span_of_finite_set_is {s : Set (finsupp_zmod_p_pow p m)} (hs : s.Finite) : fg_or_eventually (Submodule.span _ s : bounded_val_structure p m) :=
  .inl (Submodule.fg_span hs)

omit [Fact p.Prime] in
theorem satisfies_module_map_teichmuller_2 (g : transfer_structure_congruence p m) (s : ZMod (p ^ (m + 1))) : fg_or_eventually (span_two_element_submodule g s) := span_of_finite_set_is (Set.toFinite _)

variable {κ : ℝ} {h_q : bounded_val_structure p m → Ω.F} {ζ : bounded_val_structure p m → M.F} (e : ∀ N, fg_or_eventually N → cone_maps_to_cone φ h (h_q N) = ζ N)
include e

theorem zeta_modular_properties.pull (mass : Ω.top_val = M.top_val) (z : zeta_modular_properties m κ ζ) : zeta_modular_properties m κ h_q where
  mass := mass.trans z.mass
  pos := z.pos
  bot := (isometry_is_isometry φ h).injective (by rw [e _ (.inl Submodule.fg_bot), z.bot, finite_strict_complete_distance.isometry_maps_zero_to_zero_matroid_filtration_valuation])
  top := (isometry_is_isometry φ h).injective (by rw [e _ (.inr top_submodule_contains_eventually_all_single_finsupp), z.top, finite_strict_complete_distance.isometry_maps_zero_to_zero_matroid_filtration_valuation])
  mod N N' a b := (isometry_is_isometry φ h).injective <| by
    rw [finite_strict_complete_distance.isometry_preserves_addition_matroid_filtration_valuation, finite_strict_complete_distance.isometry_preserves_addition_matroid_filtration_valuation, e _ a, e _ b, e _ (a.sup_2 b), e _ (a.combine_2 b), z.mod N N' a b]
  inner_product_formula N N' a b := by rw [← finite_strict_complete_distance.preserves_distance_matroid_filtration_valuation φ h, e _ (.inl a), e _ (.inl b), z.inner_product_formula N N' a b]
  pairing_self_intersection_formula N N' a b := by rw [← finite_strict_complete_distance.preserves_distance_matroid_filtration_valuation φ h, e _ (.inl a), e _ (.inr b), z.pairing_self_intersection_formula N N' a b]
  pairing_two_elements_formula N N' a b := by rw [← finite_strict_complete_distance.preserves_distance_matroid_filtration_valuation φ h, e _ (.inr a), e _ (.inr b), z.pairing_two_elements_formula N N' a b]

theorem pull_extend_from_level_one (g : transfer_structure_congruence p m) {y : Ω.F} (hy : Cone (h_q '' {N | matrix_split_data g N}) y) :
    Cone (ζ '' {N | matrix_split_data g N}) (cone_maps_to_cone φ h y) :=
  hy.cone_maps_to_cone φ h (by rintro _ ⟨N, hN, rfl⟩; exact ⟨N, hN, (e N hN.implies_module_map_teichmuller_3).symm⟩)

theorem zeta_flatness_and_base.pull (mass : Ω.top_val = M.top_val) (z : zeta_flatness_and_base m κ ζ) : zeta_flatness_and_base m κ h_q where
  tozeta_modular_properties := z.tozeta_modular_properties.pull φ h e mass
  flat g :=
    { zero := .zero
      smul := fun a _ hx => .smul a hx
      box := fun _ hx _ hy => .box hx hy
      add := fun x hx y hy w hw => by
        rw [← finite_strict_complete_distance.preserves_distance_matroid_filtration_valuation φ h, ← finite_strict_complete_distance.preserves_distance_matroid_filtration_valuation φ h w x, ← finite_strict_complete_distance.preserves_distance_matroid_filtration_valuation φ h w y, finite_strict_complete_distance.isometry_preserves_addition_matroid_filtration_valuation]
        exact (z.flat g).add _ (pull_extend_from_level_one φ h e g hx) _ (pull_extend_from_level_one φ h e g hy) _ (pull_extend_from_level_one φ h e g hw) }
  normal g y hy := (map_preserves_iff φ h).1 (z.normal g _ (pull_extend_from_level_one φ h e g hy))
  base g := by
    refine sum_injective_under_map_module_map_teichmuller_2 φ h ?_
    rw [map_commutes_with_module_map_teichmuller, map_commutes_with_module_map_teichmuller, e _ (satisfies_module_map_teichmuller_2 g 0), e _ (satisfies_module_map_teichmuller_2 g 1), e _ (span_of_finite_set_is (Set.finite_singleton _)),
      e _ (span_of_finite_set_is (Set.finite_singleton _)), e _ (span_of_finite_set_is (Set.finite_singleton _))]
    exact z.base g
  zeta_flatness g s := by
    refine (isometry_is_isometry φ h).injective ?_
    rw [← agg_commutes_with_hom, map_commutes_with_module_map_teichmuller, finite_strict_complete_distance.isometry_preserves_addition_matroid_filtration_valuation, e _ (satisfies_module_map_teichmuller_2 g _), e _ (satisfies_module_map_teichmuller_2 g _),
      e _ (span_of_finite_set_is (Set.finite_singleton _)), e _ (span_of_finite_set_is (Set.finite_singleton _)),
      e _ (span_of_finite_set_is (Set.toFinite _))]
    exact z.zeta_flatness g s

end entropy_decomposition_determinant.module_map_teichmuller
