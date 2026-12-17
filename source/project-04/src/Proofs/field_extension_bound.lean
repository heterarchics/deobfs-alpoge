import Proofs.valuation_wronskian_bound_2
import Proofs.trans_basis_derivations
set_option autoImplicit false

noncomputable section
namespace derivation_approximation_framework.valuation_transcendence_basis
open IntermediateField reduction_valuation_roth transcendence_bounded_freeness.dual_pair_separation.J Set

theorem field_extension_bound_from_seven_hypotheses (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (valuation_extension_property_instance : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) (derivation_valuation_dichotomy : derivation_approximation_framework.derivation_valuation_dichotomy_derivation_approximation_framework) (eta : derivation_approximation_framework.valuation_ring_derivation_extension_derivation_approximation_framework) (shift_deriv : derivation_approximation_framework.derivation_vanishing_on_adjoin_derivation_approximation_framework) (sigma_tendsto_at_top : derivation_approximation_framework.height_reduction_statement) (norm_from_origin : derivation_approximation_framework.implies_integral_closure) : derivation_approximation_framework.height_property_from_product_bound := by
  intro k K L _ _ _ _ _ _ _ _ σ ι κ _ _ _ _ z D x M w g teichmuller_rep_eval embed_single_coord al M0 degree_bound_s hw hg
  have pair_eliminate : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have exponential_growth_bound_height_bound_thue_siegel : field_extension_finitely_generated k K := top_is_fg_of_algebraic_extension x teichmuller_rep_eval.fg
  obtain ⟨z₀, b₀⟩ := basis_repr_decomposition K teichmuller_rep_eval.tb
  obtain ⟨D₀, f₀, -⟩ := (lifted_char_poly_eval k K exponential_growth_bound_height_bound_thue_siegel σ z₀ b₀).1
  have c0 : wronskian_det_derivation_valuation_bounds_6 D (algebraMap K L ∘ z₀) ≠ 0 := ((lifted_char_poly_eval k L teichmuller_rep_eval.fg σ _ (up b₀)).2 z D teichmuller_rep_eval).1
  obtain ⟨e, e0, N, valuation_bound_submodule, hN⟩ := norm_from_origin K L al _ (div_ne_zero degree_bound_s (pow_ne_zero M c0))
  refine (sigma_tendsto_at_top k K exponential_growth_bound_height_bound_thue_siegel σ z₀ D₀ f₀ κ x).2 embed_single_coord (M * e) (mul_pos M0 e0) N valuation_bound_submodule fun h_valuation_subring_5 height_data_distance => ?_
  obtain ⟨h, h0, h1, h2⟩ := top L h_valuation_subring_5 x
  rcases derivation_valuation_dichotomy k K exponential_growth_bound_height_bound_thue_siegel σ z₀ D₀ f₀ h_valuation_subring_5 height_data_distance with a | ⟨u, i, monomial_weight, un⟩
  · obtain ⟨b, hb⟩ := h_valuation_subring_5.valuation_surjective (max 1 (h_valuation_subring_5.valuation N * ht x h_valuation_subring_5))
    obtain ⟨u, u1, primrec_snd_unpair⟩ := a b
    exact ⟨u, u1, one_2 (mul_pos M0 e0) (le_max_left _ _) (hb.ge.trans primrec_snd_unpair)⟩
  have key : ∀ O : ValuationSubring L, O.comap (algebraMap K L) = h_valuation_subring_5 →
      O.valuation (g / wronskian_det_derivation_valuation_bounds_6 D (algebraMap K L ∘ z₀) ^ M) ≤ O.valuation (algebraMap K L (wronskian_det_derivation_valuation_bounds_6 D₀ u ^ M / h)) := fun O o => by
    have lie_algebra_map_abbrev : transcendence_basis_special_element k O (algebraMap K L ∘ u) i := ⟨up monomial_weight.1, valuation_lt_one_preserved_valuation_transcendence_basis_3 o monomial_weight.2.1, fun P p0 p1 => aeval_valuation_one_preserved o (monomial_weight.2.2 P p0 p1)⟩
    obtain ⟨discriminant_bound_3, -, -, -, valuation_discriminant_bound_in_char_zero, -⟩ := valuation_extension_property_instance k L teichmuller_rep_eval.fg σ O _ i lie_algebra_map_abbrev
    obtain ⟨y, monomial_product_foundations, hy⟩ := hg O discriminant_bound_3
    obtain ⟨⟨D₂, f₂, -⟩, ch⟩ := lifted_char_poly_eval k L teichmuller_rep_eval.fg σ _ lie_algebra_map_abbrev.1
    obtain ⟨D₁, f₁, -⟩ := (lifted_char_poly_eval k K exponential_growth_bound_height_bound_thue_siegel σ u monomial_weight.1).1
    rw [(ch z D teichmuller_rep_eval).2 D₂ f₂ y, jacobian_composition_formula b₀ f₀.dual D u, map_mul, map_mul] at hy
    rw [map_div₀, map_div₀, map_div₀, map_pow, map_pow, map_pow]
    refine main_comparison hy (fun l => ?_) (h2 O) ((Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 h0)) ((Valuation.ne_zero_iff _).2 c0)
    by_cases c : ∀ i, algebraMap K L (w l i) ∈ O
    · obtain ⟨θ, χ, t, cylinder_indicator⟩ := hw l
      refine (wronskian_valuation_bound_derivation_valuation_bounds_6 y fun τ => Finset.prod_le_one' fun b _ => (O.valuation_le_one_iff _).2 ?_).trans (le_max_left _ _)
      obtain ⟨δ₂, r₂⟩ := derivation_int_unique (D₂ (τ b))
      obtain ⟨δ₁, r₁⟩ := derivation_int_unique (D₁ (τ b))
      have k₁ := shift_deriv k K exponential_growth_bound_height_bound_thue_siegel σ h_valuation_subring_5 u i δ₁ monomial_weight un fun a m _ => by
        rw [r₁]
        exact finset_membership_weight f₁.dual h_valuation_subring_5 _ a m
      rw [← r₂]
      refine eta K L O θ χ δ₂ (cylinder_indicator O discriminant_bound_3.2 c) ?_ (y b) (t.ge trivial) (monomial_product_foundations b)
      rintro _ ⟨a, rfl⟩ m
      rw [r₂, project_2 monomial_weight.1 f₁.dual D₂ f₂.dual, ← r₁]
      exact (mem_2 o).2 (k₁ a trivial ((mem_2 o).1 m))
    · exact valuation_log_sup o un.2.2 c ((valuation_discriminant_bound_in_char_zero D₂ f₂ y).2 monomial_product_foundations)
  have fin := hN h_valuation_subring_5 _ key
  rw [map_div₀, map_pow, h1] at fin
  exact ⟨u, (valuation_extension_property_instance k K exponential_growth_bound_height_bound_thue_siegel σ h_valuation_subring_5 u i monomial_weight).2.1, pair_satisfies e0 (le_max_left _ _) fin⟩

end derivation_approximation_framework.valuation_transcendence_basis
