module
public import Proofs.zeta_subgroup_relations
public import Proofs.submodule_lattice_preserve

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space probabilistic_independence_bounds finite_strict_complete_distance
variable {p m : ℕ} [Fact p.Prime] {Ω M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} (φ : Ω.tomatroid_structure_entropy_decomposition_determinant_4.Hom M.tomatroid_structure_entropy_decomposition_determinant_4)
  (h : ∀ A : Ω.Sub Unit, is_pow_of_succ (M := M) (φ.app Unit A) = is_pow_of_succ A)

theorem norm_preserved_under_map_module_map_teichmuller (x : Ω.F) : norm_from_origin (lift_filter_from_submodule φ h x) = norm_from_origin x := by
  rw [norm_from_origin, norm_from_origin, ← (map_is_isometry_matroid_filtration_valuation φ h).dist_eq x 0, finite_strict_complete_distance.map_preserves_zero_matroid_filtration_valuation]

theorem map_preserves_iff {x : Ω.F} : sub_equiv_mapped_inductive (lift_filter_from_submodule φ h x) ↔ sub_equiv_mapped_inductive x := by
  rw [sub_equiv_mapped_inductive, sub_equiv_mapped_inductive, finite_strict_complete_distance.map_preserves_matroid_filtration_valuation_4, norm_preserved_under_map_module_map_teichmuller]

theorem Cone.lift_filter_from_submodule {gen : Set Ω.F} {bounded_annihilator_existence : Set M.F} (e : ∀ y ∈ gen, lift_filter_from_submodule φ h y ∈ bounded_annihilator_existence)
    {y : Ω.F} (hy : Cone gen y) : Cone bounded_annihilator_existence (lift_filter_from_submodule φ h y) := by
  induction hy with
  | gen hg => exact .gen (e _ hg)
  | zero => exact finite_strict_complete_distance.map_preserves_zero_matroid_filtration_valuation φ h ▸ .zero
  | box _ _ ih ih' => exact finite_strict_complete_distance.map_preserves_addition_matroid_filtration_valuation φ h _ _ ▸ .box ih ih'
  | smul c _ ih => exact finite_strict_complete_distance.map_preserves_smul φ h c _ ▸ .smul c ih

theorem map_commutes_with_barycentric (a b c : Ω.F) :
    (fun v => lift_filter_from_submodule φ h (three_branch_moment_function a b c v)) = three_branch_moment_function (lift_filter_from_submodule φ h a) (lift_filter_from_submodule φ h b) (lift_filter_from_submodule φ h c) := by
  ext1 v; unfold three_branch_moment_function; split_ifs <;> rfl

theorem sum_injective_under_map_module_map_teichmuller_3 {N : Finset (OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))} {z z' : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) → Ω.F}
    (e : complex_place_gaussian_factor p N (fun v => lift_filter_from_submodule φ h (z v)) = complex_place_gaussian_factor p N fun v => lift_filter_from_submodule φ h (z' v)) :
    complex_place_gaussian_factor p N z = complex_place_gaussian_factor p N z' := by
  refine matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.projection_injectivity _ _ fun s => (map_is_isometry_matroid_filtration_valuation φ h).injective ?_
  simpa only [limit_component_identity, commorphism_preserves_weighted_sum] using congrArg (matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.support_pair · s) e

omit [Fact p.Prime] in
theorem span_finite_is_good {s : Set (finsupp_zmod_p_pow p m)} (hs : s.Finite) : fg_or_eventually (Submodule.span _ s : cost_structure p m) :=
  Or.inl (Submodule.fg_def.2 ⟨s, hs, rfl⟩)

omit [Fact p.Prime] in
theorem good_of_construction (g : transfer_structure_congruence p m) (s : ZMod (p ^ (m + 1))) : fg_or_eventually (span_two_element_submodule g s) :=
  span_finite_is_good ((Set.finite_singleton _).insert _)

variable {κ : ℝ} {h_q : cost_structure p m → Ω.F} {ζ : cost_structure p m → M.F}
  (e : ∀ N, fg_or_eventually N → lift_filter_from_submodule φ h (h_q N) = ζ N)
include e

private theorem pull_equals_approx {N : cost_structure p m} (hN : fg_or_eventually N) {y : Ω.F} (hy : ζ N = lift_filter_from_submodule φ h y) :
    h_q N = y :=
  (map_is_isometry_matroid_filtration_valuation φ h).injective ((e N hN).trans hy)

private theorem pairing_preserved_under_maps {N N' : cost_structure p m} (hN : fg_or_eventually N) (hN' : fg_or_eventually N') :
    inner_product_form (h_q N) (h_q N') = inner_product_form (ζ N) (ζ N') := by
  rw [← e N hN, ← e N' hN', finite_strict_complete_distance.map_preserves_distance_matroid_filtration_valuation]

private theorem maps_agree_on_spans (s : Set (finsupp_zmod_p_pow p m)) [Finite s] :
    lift_filter_from_submodule φ h (h_q (Submodule.span _ s)) = ζ (Submodule.span _ s) :=
  e _ (span_finite_is_good (Set.toFinite s))

theorem zeta_modular_properties.pull (mass : Ω.top_val = M.top_val) (z : zeta_modular_properties m κ ζ) : zeta_modular_properties m κ h_q where
  mass := mass.trans z.mass
  pos := z.pos
  bot := pull_equals_approx φ h e (.inl Submodule.fg_bot) (z.bot.trans (finite_strict_complete_distance.map_preserves_zero_matroid_filtration_valuation φ h).symm)
  top := pull_equals_approx φ h e (.inr top_satisfies_property_module_map_teichmuller) (z.top.trans (finite_strict_complete_distance.map_preserves_zero_matroid_filtration_valuation φ h).symm)
  mod N N' hN hN' := (map_is_isometry_matroid_filtration_valuation φ h).injective <| by
    rw [finite_strict_complete_distance.map_preserves_addition_matroid_filtration_valuation, finite_strict_complete_distance.map_preserves_addition_matroid_filtration_valuation, e N hN, e N' hN', e _ (hN.sup_2 hN'), e _ (hN.inf_2 hN')]
    exact z.mod N N' hN hN'
  inner_product_formula N N' hN hN' := (pairing_preserved_under_maps φ h e (.inl hN) (.inl hN')).trans (z.inner_product_formula N N' hN hN')
  pairing_of_limits_formula N C hN hC := (pairing_preserved_under_maps φ h e (.inl hN) (.inr hC)).trans (z.pairing_of_limits_formula N C hN hC)
  pairing_of_limits_via_join C C' hC hC' := (pairing_preserved_under_maps φ h e (.inr hC) (.inr hC')).trans (z.pairing_of_limits_via_join C C' hC hC')

theorem cone_transfer (g : transfer_structure_congruence p m) {y : Ω.F} (hy : Cone (h_q '' {N | matrix_split_data g N}) y) :
    Cone (ζ '' {N | matrix_split_data g N}) (lift_filter_from_submodule φ h y) := by
  refine Cone.lift_filter_from_submodule φ h ?_ hy
  rintro _ ⟨N, hN, rfl⟩
  exact ⟨N, hN, (e N hN.implies_module_map_teichmuller_5).symm⟩

theorem zeta_flatness_and_base.pull (mass : Ω.top_val = M.top_val) (z : zeta_flatness_and_base m κ ζ) : zeta_flatness_and_base m κ h_q where
  tozeta_modular_properties := zeta_modular_properties.pull φ h e mass z.tozeta_modular_properties
  flat g :=
    { zero := .zero
      smul a _ := .smul a
      box _ hx _ := .box hx
      add _ hx _ hy _ hw := by
        simpa only [← finite_strict_complete_distance.map_preserves_addition_matroid_filtration_valuation, finite_strict_complete_distance.map_preserves_distance_matroid_filtration_valuation] using (z.flat g).add _
          (cone_transfer φ h e g hx) _ (cone_transfer φ h e g hy) _ (cone_transfer φ h e g hw) }
  normal g y hy := (map_preserves_iff φ h).1 (z.normal g _ (cone_transfer φ h e g hy))
  base g := sum_injective_under_map_module_map_teichmuller_3 φ h <| by
    simpa only [map_commutes_with_barycentric, span_two_element_submodule, maps_agree_on_spans φ h e] using z.base g
  zeta_flatness g s := (map_is_isometry_matroid_filtration_valuation φ h).injective <| by
    simpa only [← commorphism_preserves_weighted_sum, map_commutes_with_barycentric, finite_strict_complete_distance.map_preserves_addition_matroid_filtration_valuation, span_two_element_submodule, maps_agree_on_spans φ h e] using
      z.zeta_flatness g s

end entropy_decomposition_determinant.module_map_teichmuller
