import Proofs.graded_module_annihilation
import Proofs.transcendence_basis_transfer_3
import Proofs.residue_ring_hom_props
import Proofs.derivation_adjoin_trace
import Proofs.reduction_valuation_finite_generation

set_option autoImplicit false
noncomputable section
namespace derivation_approximation_framework.option_matrix_weighted_approximation
open IntermediateField GT reduction_valuation_roth Submodule Set Filter
open transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent (dual_basis_structure_galois_valuation_descent p_basis_structure approximation_transfer_3 lattice_structure real_span_lie CompatibleResidueMapClass d_minus)
open transcendence_bounded_freeness.char_zero_reduction_valuation (good_ring unit_congruence_pair GoodValuationFamily full_closure_structure_instance reduction_preserves_trace_and_discriminant_foundations_2)
open transcendence_bounded_freeness.char_zero_reduction_valuation.residue_ring_homomorphism (indicator_multiplicative_on_set residue_map_algebra_map_commutes)
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)

theorem m_theorem {K : Type} [Field K] [Algebra dual_algebraic_closure_Q K] (h : field_extension_finitely_generated dual_algebraic_closure_Q K) : good_ring dual_algebraic_closure_Q K :=
  { mv_poly_zero_coeff dual_algebraic_closure_Q K with
    fg := h
    reg := fun a p => mem_bot.2 (minpoly.degree_eq_one_iff.1 (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible p.isIntegral))) }

theorem adjugate_matrix_from_b {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K}
    (h : tangent_space_structure z D) : dual_basis_structure_galois_valuation_descent z D := ⟨h.dual, h.tb.1, h.fin, h.adjoin_separable⟩

theorem fixed_point_consequence (fix : derivation_approximation_framework.unique_fixed_point_nearby) (main_result_6_2 : derivation_approximation_framework.dense_implies_nonempty_extension) : derivation_approximation_framework.main_conclusion_three := by
  intro Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D sym_implies ht hD _ _ W hW m hm N ρ E V K D' h' perm_invariant_family_pointwise lt height_estimates ch orbit_set_is_closed ld
  have := m_theorem sym_implies
  have := m_theorem h'.fg
  obtain ⟨D₀, h₀⟩ := (main_result_6_2 dual_algebraic_closure_Q Ω sym_implies τ t ht).1.exists
  have := Module.Finite.iff_fg.2 perm_invariant_family_pointwise
  obtain ⟨g, hg⟩ : ∃ g : Fin (Module.finrank Ω V) → R, span Ω (range g) = V := ⟨V.subtype ∘ Module.finBasis Ω V, by
    rw [range_comp, ← Submodule.map_span, Module.Basis.span_eq, Submodule.map_top, Submodule.range_subtype]⟩
  unfold unique_min_weight_coeff set_indicator_representation at ld
  unfold algebraically_closed_in_subfield set_indicator_representation at orbit_set_is_closed
  unfold set_indicator_representation
  filter_upwards [orbit_set_is_closed, ld, (full_closure_structure_instance W hW dual_algebraic_closure_Q Ω).1, (full_closure_structure_instance W hW dual_algebraic_closure_Q R).1, transcendence_bounded_freeness.char_zero_reduction_valuation.theta_nonvanishing_bound.eventually_prime_reduction_valuation_finite_generation, (reduction_preserves_trace_and_discriminant_foundations_2 W hW Ω R).2 τ t D₀ (adjugate_matrix_from_b h₀),
    (reduction_preserves_trace_and_discriminant_foundations_2 W hW R R).2 _ _ D' (adjugate_matrix_from_b h'), (eventually_gt_atTop (m * (N + ρ) + 1)).filter_mono (inf_le_left : approximation_transfer_3 ≤ atTop),
    (full_closure_structure_instance W hW Ω R).2.2.1 _ (finite_range g)] with p c1 c2 one_le_I1 one_le_two_pow_nat pp nat_index_eq pair_two_eq_add sigma_tendsto_at_top prod_type_decidable _ C j J hC hp left_kernel_of_one_minus_eps
  replace c1 := c1 C j J hC hp left_kernel_of_one_minus_eps
  replace c2 := c2 C j J hC hp left_kernel_of_one_minus_eps
  obtain ⟨⟨_⟩, _, _⟩ := one_le_I1
  obtain ⟨⟨_⟩, -⟩ := one_le_two_pow_nat
  obtain ⟨E₀, f₀, -⟩ := nat_index_eq
  obtain ⟨Δ, f, hΔ⟩ := pair_two_eq_add
  have : IsScalarTower (lattice_structure (W dual_algebraic_closure_Q p)) (lattice_structure (W Ω p)) (lattice_structure (W R p)) := .of_algebraMap_eq fun c => by
    obtain ⟨c, rfl⟩ := transcendence_bounded_freeness.char_zero_reduction_valuation.theta_nonvanishing_bound.residue_map_surjective_residue_ring_homomorphism _ c
    rw [← residue_map_algebra_map_commutes, ← residue_map_algebra_map_commutes, ← residue_map_algebra_map_commutes, ← IsScalarTower.algebraMap_apply]
  have int_mv_polynomial_eval : real_span_lie (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y =
      Sum.elim (algebraMap (lattice_structure (W Ω p)) (lattice_structure (W R p)) ∘ real_span_lie (W Ω p) ∘ t) (real_span_lie (W R p) ∘ y) := funext fun i => by
    rcases i with i | i
    · exact residue_map_algebra_map_commutes _
    · rfl
  rw [int_mv_polynomial_eval] at f hC
  have eval_at_point_derivation_wronskian_galois_invariance : d_minus (W Ω p) (W R p) V = span _ (range (real_span_lie (W R p) ∘ g)) :=
    (congrArg (d_minus (W Ω p) (W R p)) hg.symm).trans (prod_type_decidable.1.trans (congrArg (span _) (range_comp _ _).symm))
  have hj : N + ρ < j := Nat.lt_of_mul_lt_mul_left (a := m) (by omega)
  have h1 : j ≤ (m - 1) * j := Nat.le_mul_of_pos_left j (by omega)
  have lower_half_digit : ∀ {U : Submodule Ω R} {a b : R}, a ∈ W R p → b ∈ W R p → a * b ∈ U → real_span_lie _ a * real_span_lie _ b ∈ d_minus (W Ω p) (W R p) U :=
    fun p q h => subset_span ⟨_, h, indicator_multiplicative_on_set p q⟩
  refine fix p (lattice_structure (W dual_algebraic_closure_Q p)) (lattice_structure (W Ω p)) (lattice_structure (W R p)) τ κ _ _ E₀ Δ C pp f₀ f hC (d_minus _ _ E) (d_minus _ _ V) (fun i => d_minus _ _ (K i)) ρ J
    ?_ ?_ (by omega) (span_mono (image_mono height_estimates)) (fun i hi v ratio_le_sum_cross η hη => ?_) c1 c2
  · rw [eval_at_point_derivation_wronskian_galois_invariance]
    exact fg_span (finite_range _)
  · rw [eval_at_point_derivation_wronskian_galois_invariance]
    exact ((finrank_range_le_card (real_span_lie (W R p) ∘ g)).trans_eq (Fintype.card_fin _)).trans_lt lt
  · obtain ⟨v, v1, v2, rfl⟩ := ((full_closure_structure_instance W hW Ω R).2.1 p _ _).1 ratio_le_sum_cross
    obtain ⟨η, e1, e2, rfl⟩ := ((full_closure_structure_instance W hW Ω R).2.1 p _ _).1 hη
    obtain ⟨a1, a2⟩ := ch i hi v v1 η e1
    refine ⟨lower_half_digit v2 e2 a1, fun a => ?_⟩
    beta_reduce
    rw [(hΔ _ v v2).2, (hΔ _ η e2).2]
    exact ⟨lower_half_digit (hΔ _ v v2).1 e2 (a2 a).1, lower_half_digit v2 (hΔ _ η e2).1 (a2 a).2⟩

end derivation_approximation_framework.option_matrix_weighted_approximation
