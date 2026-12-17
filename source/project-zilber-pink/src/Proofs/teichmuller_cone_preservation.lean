module
public import Proofs.zeta_subgroup_relations
public import Proofs.submodule_lattice_preserve

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space probabilistic_independence_bounds finite_strict_complete_distance
variable {p m : ℕ} [Fact p.Prime] {Ω M : finite_strict_complete_distance.{0} (positive_valuation_set p)} (φ : Ω.tomatroid_structure_entropy_decomposition_determinant_4.Hom M.tomatroid_structure_entropy_decomposition_determinant_4)
  (h : ∀ A : Ω.Sub Unit, theta_log_map (M := M) (φ.app Unit A) = theta_log_map A)

theorem norm_preserved_under_map_module_map_teichmuller (x : Ω.F) : p_adic_norm_formula (lift_filter_from_submodule φ h x) = p_adic_norm_formula x := by
  rw [p_adic_norm_formula, p_adic_norm_formula, ← (map_is_isometry_matroid_filtration_valuation φ h).dist_eq x 0, finite_strict_complete_distance.map_preserves_zero_matroid_filtration_valuation]

theorem map_preserves_iff {x : Ω.F} : sub_equiv_mapped_inductive (lift_filter_from_submodule φ h x) ↔ sub_equiv_mapped_inductive x := by
  rw [sub_equiv_mapped_inductive, sub_equiv_mapped_inductive, finite_strict_complete_distance.isometry_preserves_norm_probabilistic_independence_bounds_3, norm_preserved_under_map_module_map_teichmuller]

theorem Cone.lift_filter_from_submodule {gen : Set Ω.F} {bounded_annihilator_existence : Set M.F} (e : ∀ y ∈ gen, lift_filter_from_submodule φ h y ∈ bounded_annihilator_existence)
    {y : Ω.F} (hy : Cone gen y) : Cone bounded_annihilator_existence (lift_filter_from_submodule φ h y) := by
  induction hy with
  | gen hg => exact .gen (e _ hg)
  | zero => exact finite_strict_complete_distance.map_preserves_zero_matroid_filtration_valuation φ h ▸ .zero
  | box _ _ ih ih' => exact finite_strict_complete_distance.map_preserves_addition_matroid_filtration_valuation φ h _ _ ▸ .box ih ih'
  | smul c _ ih => exact finite_strict_complete_distance.map_preserves_smul φ h c _ ▸ .smul c ih

theorem map_commutes_with_barycentric (a b c : Ω.F) :
    (fun v => lift_filter_from_submodule φ h (one_point_case_split_module_map_teichmuller a b c v)) = one_point_case_split_module_map_teichmuller (lift_filter_from_submodule φ h a) (lift_filter_from_submodule φ h b) (lift_filter_from_submodule φ h c) := by
  ext1 v; unfold one_point_case_split_module_map_teichmuller; split_ifs <;> rfl

theorem sum_injective_under_map_module_map_teichmuller_3 {N : Finset (OnePoint (positive_valuation_set p))} {z z' : OnePoint (positive_valuation_set p) → Ω.F}
    (e : omega_comap p N (fun v => lift_filter_from_submodule φ h (z v)) = omega_comap p N fun v => lift_filter_from_submodule φ h (z' v)) :
    omega_comap p N z = omega_comap p N z' := by
  refine matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.projection_injectivity _ _ fun s => (map_is_isometry_matroid_filtration_valuation φ h).injective ?_
  simpa only [limit_component_identity, commorphism_preserves_weighted_sum] using congrArg (matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.box_sum_over_finite_set · s) e

omit [Fact p.Prime] in
theorem span_finite_is_good {s : Set (localization_at_prime_derivation_existence_localization p m)} (hs : s.Finite) : fg_or_eventually (Submodule.span _ s : theta_function_properties_trace_identities_and_valuation_bounds p m) :=
  Or.inl (Submodule.fg_def.2 ⟨s, hs, rfl⟩)

omit [Fact p.Prime] in
theorem good_of_construction (g : transfer_structure_congruence p m) (s : ZMod (p ^ (m + 1))) : fg_or_eventually (span_two_element_submodule g s) :=
  span_finite_is_good ((Set.finite_singleton _).insert _)

variable {κ : ℝ} {h_q : theta_function_properties_trace_identities_and_valuation_bounds p m → Ω.F} {ζ : theta_function_properties_trace_identities_and_valuation_bounds p m → M.F}
  (e : ∀ N, fg_or_eventually N → lift_filter_from_submodule φ h (h_q N) = ζ N)
include e

private theorem pull_equals_approx {N : theta_function_properties_trace_identities_and_valuation_bounds p m} (hN : fg_or_eventually N) {y : Ω.F} (hy : ζ N = lift_filter_from_submodule φ h y) :
    h_q N = y :=
  (map_is_isometry_matroid_filtration_valuation φ h).injective ((e N hN).trans hy)

private theorem pairing_preserved_under_maps {N N' : theta_function_properties_trace_identities_and_valuation_bounds p m} (hN : fg_or_eventually N) (hN' : fg_or_eventually N') :
    fin_sum_inclusion (h_q N) (h_q N') = fin_sum_inclusion (ζ N) (ζ N') := by
  rw [← e N hN, ← e N' hN', finite_strict_complete_distance.map_preserves_distance_matroid_filtration_valuation]

private theorem maps_agree_on_spans (s : Set (localization_at_prime_derivation_existence_localization p m)) [Finite s] :
    lift_filter_from_submodule φ h (h_q (Submodule.span _ s)) = ζ (Submodule.span _ s) :=
  e _ (span_finite_is_good (Set.toFinite s))

theorem zeta_modular_properties.pull (mass : Ω.lift_sum_formula = M.lift_sum_formula) (z : zeta_modular_properties m κ ζ) : zeta_modular_properties m κ h_q where
  mass := mass.trans z.mass
  pos := z.pos
  bot := pull_equals_approx φ h e (.inl Submodule.fg_bot) (z.bot.trans (finite_strict_complete_distance.map_preserves_zero_matroid_filtration_valuation φ h).symm)
  top := pull_equals_approx φ h e (.inr top_satisfies_property_module_map_teichmuller) (z.top.trans (finite_strict_complete_distance.map_preserves_zero_matroid_filtration_valuation φ h).symm)
  mod N N' hN hN' := (map_is_isometry_matroid_filtration_valuation φ h).injective <| by
    rw [finite_strict_complete_distance.map_preserves_addition_matroid_filtration_valuation, finite_strict_complete_distance.map_preserves_addition_matroid_filtration_valuation, e N hN, e N' hN', e _ (hN.height_sup_le_bounded_arithmetic_instances_3 hN'), e _ (hN.good_map_inter hN')]
    exact z.mod N N' hN hN'
  inner_product_formula N N' hN hN' := (pairing_preserved_under_maps φ h e (.inl hN) (.inl hN')).trans (z.inner_product_formula N N' hN hN')
  pairing_of_limits_formula N C hN hC := (pairing_preserved_under_maps φ h e (.inl hN) (.inr hC)).trans (z.pairing_of_limits_formula N C hN hC)
  pairing_of_limits_via_join C C' hC hC' := (pairing_preserved_under_maps φ h e (.inr hC) (.inr hC')).trans (z.pairing_of_limits_via_join C C' hC hC')

theorem cone_transfer (g : transfer_structure_congruence p m) {y : Ω.F} (hy : Cone (h_q '' {N | matrix_split_data g N}) y) :
    Cone (ζ '' {N | matrix_split_data g N}) (lift_filter_from_submodule φ h y) := by
  refine Cone.lift_filter_from_submodule φ h ?_ hy
  rintro _ ⟨N, hN, rfl⟩
  exact ⟨N, hN, (e N hN.implies_module_map_teichmuller_5).symm⟩

theorem zeta_flatness_and_base.pull (mass : Ω.lift_sum_formula = M.lift_sum_formula) (z : zeta_flatness_and_base m κ ζ) : zeta_flatness_and_base m κ h_q where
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
