import Proofs.graded_module_annihilation
import Proofs.transcendence_basis_transfer_2
import Proofs.residue_ring_hom_props
import Proofs.derivation_adjoin_trace
import Proofs.reduction_valuation_finite_generation

set_option autoImplicit false
noncomputable section
namespace derivation_approximation_framework.option_matrix_weighted_approximation
open IntermediateField GT reduction_valuation_roth Submodule Set Filter
open transcendence_bounded_freeness.dual_pair_separation (dual_pair_separation p_basis_structure approximation_transfer_3 residue_field_of_W reduction_mod_W CompatibleResidueMapClass map_stab)
open transcendence_bounded_freeness.char_zero_reduction_valuation (good_ring def_bounded_approximation_arrays_2 GoodValuationFamily full_closure_structure_instance reduction_preserves_trace_and_discriminant_foundations_2)
open transcendence_bounded_freeness.char_zero_reduction_valuation.residue_ring_homomorphism (indicator_multiplicative_on_set residue_map_algebra_map_commutes)
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)

theorem m_theorem {K : Type} [Field K] [Algebra dual_algebraic_closure_Q K] (h : field_extension_finitely_generated dual_algebraic_closure_Q K) : good_ring dual_algebraic_closure_Q K :=
  { char_zero_extension dual_algebraic_closure_Q K with
    fg := h
    reg := fun a p => mem_bot.2 (minpoly.degree_eq_one_iff.1 (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible p.isIntegral))) }

theorem derivation_wronskian_property_transfer {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K}
    (h : tangent_space_structure z D) : dual_pair_separation z D := ⟨h.dual, h.tb.1, h.fin, h.adjoin_separable⟩

theorem fixed_point_consequence (fix : derivation_approximation_framework.algebraicity_criterion) (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) : derivation_approximation_framework.main_conclusion_three := by
  intro Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D sym_implies ht hD _ _ W hW m hm N ρ E V K D' h' perm_invariant_family_pointwise lt bounded_degree_exponent_type_polynomial_vanishing_cardinality_bo ch finite_vanishing_set_exists ld
  have := m_theorem sym_implies
  have := m_theorem h'.fg
  obtain ⟨D₀, h₀⟩ := (lifted_char_poly_eval dual_algebraic_closure_Q Ω sym_implies τ t ht).1.exists
  have := Module.Finite.iff_fg.2 perm_invariant_family_pointwise
  obtain ⟨g, hg⟩ : ∃ g : Fin (Module.finrank Ω V) → R, span Ω (range g) = V := ⟨V.subtype ∘ Module.finBasis Ω V, by
    rw [range_comp, ← Submodule.map_span, Module.Basis.span_eq, Submodule.map_top, Submodule.range_subtype]⟩
  unfold unique_min_weight_coeff set_indicator_representation at ld
  unfold graded_module_property set_indicator_representation at finite_vanishing_set_exists
  unfold set_indicator_representation
  filter_upwards [finite_vanishing_set_exists, ld, (full_closure_structure_instance W hW dual_algebraic_closure_Q Ω).1, (full_closure_structure_instance W hW dual_algebraic_closure_Q R).1, transcendence_bounded_freeness.char_zero_reduction_valuation.valuation_bound_submodule.eventually_prime_reduction_valuation_finite_generation, (reduction_preserves_trace_and_discriminant_foundations_2 W hW Ω R).2 τ t D₀ (derivation_wronskian_property_transfer h₀),
    (reduction_preserves_trace_and_discriminant_foundations_2 W hW R R).2 _ _ D' (derivation_wronskian_property_transfer h'), (eventually_gt_atTop (m * (N + ρ) + 1)).filter_mono (inf_le_left : approximation_transfer_3 ≤ atTop),
    (full_closure_structure_instance W hW Ω R).2.2.1 _ (finite_range g)] with p c1 c2 one_le_I1 three_le_two_pow_I1 pp large_exponent_constant degree_formula_local_embedding_approximation sigma_tendsto_at_top main_conclusion_quotients_generate_valuation_conditions _ C j J hC hp left_kernel_of_one_minus_eps
  replace c1 := c1 C j J hC hp left_kernel_of_one_minus_eps
  replace c2 := c2 C j J hC hp left_kernel_of_one_minus_eps
  obtain ⟨⟨_⟩, _, _⟩ := one_le_I1
  obtain ⟨⟨_⟩, -⟩ := three_le_two_pow_I1
  obtain ⟨E₀, f₀, -⟩ := large_exponent_constant
  obtain ⟨Δ, f, hΔ⟩ := degree_formula_local_embedding_approximation
  have : IsScalarTower (residue_field_of_W (W dual_algebraic_closure_Q p)) (residue_field_of_W (W Ω p)) (residue_field_of_W (W R p)) := .of_algebraMap_eq fun c => by
    obtain ⟨c, rfl⟩ := transcendence_bounded_freeness.char_zero_reduction_valuation.valuation_bound_submodule.residue_map_surjective_residue_ring_homomorphism _ c
    rw [← residue_map_algebra_map_commutes, ← residue_map_algebra_map_commutes, ← residue_map_algebra_map_commutes, ← IsScalarTower.algebraMap_apply]
  have int_mv_polynomial_eval : reduction_mod_W (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y =
      Sum.elim (algebraMap (residue_field_of_W (W Ω p)) (residue_field_of_W (W R p)) ∘ reduction_mod_W (W Ω p) ∘ t) (reduction_mod_W (W R p) ∘ y) := funext fun i => by
    rcases i with i | i
    · exact residue_map_algebra_map_commutes _
    · rfl
  rw [int_mv_polynomial_eval] at f hC
  have eval_at_point_derivation_wronskian_galois_invariance : map_stab (W Ω p) (W R p) V = span _ (range (reduction_mod_W (W R p) ∘ g)) :=
    (congrArg (map_stab (W Ω p) (W R p)) hg.symm).trans (main_conclusion_quotients_generate_valuation_conditions.1.trans (congrArg (span _) (range_comp _ _).symm))
  have hj : N + ρ < j := Nat.lt_of_mul_lt_mul_left (a := m) (by omega)
  have h1 : j ≤ (m - 1) * j := Nat.le_mul_of_pos_left j (by omega)
  have reduction_maps_element_into_image : ∀ {U : Submodule Ω R} {a b : R}, a ∈ W R p → b ∈ W R p → a * b ∈ U → reduction_mod_W _ a * reduction_mod_W _ b ∈ map_stab (W Ω p) (W R p) U :=
    fun p q h => subset_span ⟨_, h, indicator_multiplicative_on_set p q⟩
  refine fix p (residue_field_of_W (W dual_algebraic_closure_Q p)) (residue_field_of_W (W Ω p)) (residue_field_of_W (W R p)) τ κ _ _ E₀ Δ C pp f₀ f hC (map_stab _ _ E) (map_stab _ _ V) (fun i => map_stab _ _ (K i)) ρ J
    ?_ ?_ (by omega) (span_mono (image_mono bounded_degree_exponent_type_polynomial_vanishing_cardinality_bo)) (fun i hi v fatou_component η hη => ?_) c1 c2
  · rw [eval_at_point_derivation_wronskian_galois_invariance]
    exact fg_span (finite_range _)
  · rw [eval_at_point_derivation_wronskian_galois_invariance]
    exact ((finrank_range_le_card (reduction_mod_W (W R p) ∘ g)).trans_eq (Fintype.card_fin _)).trans_lt lt
  · obtain ⟨v, v1, v2, rfl⟩ := ((full_closure_structure_instance W hW Ω R).2.1 p _ _).1 fatou_component
    obtain ⟨η, e1, e2, rfl⟩ := ((full_closure_structure_instance W hW Ω R).2.1 p _ _).1 hη
    obtain ⟨a1, a2⟩ := ch i hi v v1 η e1
    refine ⟨reduction_maps_element_into_image v2 e2 a1, fun a => ?_⟩
    beta_reduce
    rw [(hΔ _ v v2).2, (hΔ _ η e2).2]
    exact ⟨reduction_maps_element_into_image (hΔ _ v v2).1 e2 (a2 a).1, reduction_maps_element_into_image v2 (hΔ _ η e2).1 (a2 a).2⟩

end derivation_approximation_framework.option_matrix_weighted_approximation
