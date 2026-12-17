module
public import Proofs.radical_ideal_nonvanishing
public import Proofs.krull_dim_transcendence
public import Proofs.nonzero_section_existence
public import Proofs.gaussian_theta_good_pair

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

theorem exists_tower_with_property (hN : integral_closure_weighted_homogeneous.integrally_closed_extension) (hN2 : integral_closure_weighted_homogeneous.span_avoidance_regular_quotient)
    (hB : integral_closure_weighted_homogeneous.height_bound_from_codimension_two) (algebra_map_injective_2 : integral_closure_weighted_homogeneous.smul_regular_spreading) {g M : ℕ} {c : ℝ} (hg : 2 ≤ g)
    (hL : good_pair_condition_gaussian_theta_transformations_3 g c M) (hF : ∀ g' ≤ g, all_properties_at_M g' M) : ∃ T : ConeData g M, T.cyclotomic_specialization_structure := by
  obtain ⟨hfin, pred_trace, hgr, -, log_height_rational_bound⟩ := hF g le_rfl
  have delta_bound_hypothesis := ideal_radical_nonvanishing_from_hypothesis hL hF
  obtain ⟨P⟩ := nonempty_integral_basis hN hfin hgr
  obtain ⟨σ₀, n₂, h_convolution, hn₂, h₀, h₂', hreg⟩ :=
    P.exists_two_sections_with_regular_smul hN2 delta_bound_hypothesis (structure_weighted_generators.height_bound_by_induction hB hg hL hF P)
  exact P.exists_specialization_at_prime_ideal algebra_map_injective_2 hL.to_nat_primrec hL.good_pair_M_div_four hfin pred_trace log_height_rational_bound delta_bound_hypothesis σ₀ n₂ h_convolution hn₂ h₀ h₂' hreg

theorem main_existence_theorem_gaussian_theta_transformations (hN : integral_closure_weighted_homogeneous.integrally_closed_extension) (hN2 : integral_closure_weighted_homogeneous.span_avoidance_regular_quotient)
    (hB : integral_closure_weighted_homogeneous.height_bound_from_codimension_two) (algebra_map_injective_2 : integral_closure_weighted_homogeneous.smul_regular_spreading) {g M : ℕ} {c : ℝ} (hg : 2 ≤ g)
    (hL : good_pair_condition_gaussian_theta_transformations_3 g c M) (hF : ∀ g' ≤ g, all_properties_at_M g' M) : Nonempty (ConeData g M) :=
  let ⟨T, _⟩ := exists_tower_with_property hN hN2 hB algebra_map_injective_2 hg hL hF
  ⟨T⟩

theorem auxiliary_conclusion_gaussian_theta_transformations_3 (hN : integral_closure_weighted_homogeneous.integrally_closed_extension) (hN2 : integral_closure_weighted_homogeneous.span_avoidance_regular_quotient)
    (hB : integral_closure_weighted_homogeneous.height_bound_from_codimension_two) (algebra_map_injective_2 : integral_closure_weighted_homogeneous.smul_regular_spreading) (hr : global_uniform_bound_gaussian_theta_transformations) (hf : all_properties_hold_eventually) :
    main_conjecture_gaussian_theta_transformations := by
  intro g hg
  obtain ⟨c, M₁, hL⟩ := prop_holds_for_divisible_M hr g
  choose M₂ hM₂ using hf
  refine ⟨max M₁ ((Finset.range (g + 1)).sup M₂), fun M hM hle h4 => ?_⟩
  refine main_existence_theorem_gaussian_theta_transformations hN hN2 hB algebra_map_injective_2 hg (hL M (le_trans (le_max_left _ _) hle) hM h4)
    fun g' hg' => hM₂ g' M hM ?_ h4
  exact le_trans (Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le hg'))) (le_trans (le_max_right _ _) hle)

end bounded_height_framework.gaussian_theta_transformations
