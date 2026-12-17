import Proofs.valuation_wronskian_bound_2
import Proofs.trans_basis_derivations
set_option autoImplicit false

noncomputable section
namespace derivation_approximation_framework.valuation_transcendence_basis
open IntermediateField reduction_valuation_roth transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J Set

theorem field_extension_height_bound_main (main_result_6_2 : derivation_approximation_framework.dense_implies_nonempty_extension) (valuation_extension_property_instance : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) (div_valuation_eq_one : derivation_approximation_framework.derivation_valuation_dichotomy_derivation_approximation_framework) (eta : derivation_approximation_framework.valuation_ring_derivation_extension_derivation_approximation_framework) (shift_deriv : derivation_approximation_framework.analytic_divisor_factorization) (sigma_tendsto_at_top : derivation_approximation_framework.omitted_set_continuity) (hermitian_norm : derivation_approximation_framework.every_data_has_dense_range) : derivation_approximation_framework.height_property_from_product_bound := by
  intro k K L _ _ _ _ _ _ _ _ σ ι κ _ _ _ _ z D x M w g G_composition embed_single_coord al M0 g_at_base hw hg
  have pair_eliminate : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have exponential_growth_bound_height_bound_thue_siegel : field_extension_finitely_generated k K := top_is_fg_of_algebraic_extension x G_composition.fg
  obtain ⟨z₀, b₀⟩ := basis_repr_decomposition K G_composition.tb
  obtain ⟨D₀, f₀, -⟩ := (main_result_6_2 k K exponential_growth_bound_height_bound_thue_siegel σ z₀ b₀).1
  have c0 : wronskian_2x2 D (algebraMap K L ∘ z₀) ≠ 0 := ((main_result_6_2 k L G_composition.fg σ _ (up b₀)).2 z D G_composition).1
  obtain ⟨e, e0, N, theta_nonvanishing_bound, hN⟩ := hermitian_norm K L al _ (div_ne_zero g_at_base (pow_ne_zero M c0))
  refine (sigma_tendsto_at_top k K exponential_growth_bound_height_bound_thue_siegel σ z₀ D₀ f₀ κ x).2 embed_single_coord (M * e) (mul_pos M0 e0) N theta_nonvanishing_bound fun h_valuation_subring_6 height_data_distance => ?_
  obtain ⟨h, h0, h1, h2⟩ := top L h_valuation_subring_6 x
  rcases div_valuation_eq_one k K exponential_growth_bound_height_bound_thue_siegel σ z₀ D₀ f₀ h_valuation_subring_6 height_data_distance with a | ⟨u, i, adjugate_times_eval, un⟩
  · obtain ⟨b, hb⟩ := h_valuation_subring_6.valuation_surjective (max 1 (h_valuation_subring_6.valuation N * ht x h_valuation_subring_6))
    obtain ⟨u, u1, primrec_snd_unpair⟩ := a b
    exact ⟨u, u1, one_2 (mul_pos M0 e0) (le_max_left _ _) (hb.ge.trans primrec_snd_unpair)⟩
  have key : ∀ O : ValuationSubring L, O.comap (algebraMap K L) = h_valuation_subring_6 →
      O.valuation (g / wronskian_2x2 D (algebraMap K L ∘ z₀) ^ M) ≤ O.valuation (algebraMap K L (wronskian_2x2 D₀ u ^ M / h)) := fun O o => by
    have lie_algebra_map_abbrev : transcendence_basis_special_element k O (algebraMap K L ∘ u) i := ⟨up adjugate_times_eval.1, valuation_lt_one_preserved_valuation_transcendence_basis_3 o adjugate_times_eval.2.1, fun P p0 p1 => aeval_valuation_one_preserved o (adjugate_times_eval.2.2 P p0 p1)⟩
    obtain ⟨discriminant_bound_3, -, -, -, valuation_discriminant_bound_in_char_zero, -⟩ := valuation_extension_property_instance k L G_composition.fg σ O _ i lie_algebra_map_abbrev
    obtain ⟨y, monomial_product_foundations, hy⟩ := hg O discriminant_bound_3
    obtain ⟨⟨D₂, f₂, -⟩, ch⟩ := main_result_6_2 k L G_composition.fg σ _ lie_algebra_map_abbrev.1
    obtain ⟨D₁, f₁, -⟩ := (main_result_6_2 k K exponential_growth_bound_height_bound_thue_siegel σ u adjugate_times_eval.1).1
    rw [(ch z D G_composition).2 D₂ f₂ y, jacobian_composition_formula b₀ f₀.dual D u, map_mul, map_mul] at hy
    rw [map_div₀, map_div₀, map_div₀, map_pow, map_pow, map_pow]
    refine main_comparison hy (fun l => ?_) (h2 O) ((Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 h0)) ((Valuation.ne_zero_iff _).2 c0)
    by_cases c : ∀ i, algebraMap K L (w l i) ∈ O
    · obtain ⟨θ, χ, t, cylinder_indicator⟩ := hw l
      refine (wronskian_valuation_bound_derivation_valuation_bounds_6 y fun τ => Finset.prod_le_one' fun b _ => (O.valuation_le_one_iff _).2 ?_).trans (le_max_left _ _)
      obtain ⟨δ₂, r₂⟩ := derivation_int_unique (D₂ (τ b))
      obtain ⟨δ₁, r₁⟩ := derivation_int_unique (D₁ (τ b))
      have k₁ := shift_deriv k K exponential_growth_bound_height_bound_thue_siegel σ h_valuation_subring_6 u i δ₁ adjugate_times_eval un fun a m _ => by
        rw [r₁]
        exact composition_bound f₁.dual h_valuation_subring_6 _ a m
      rw [← r₂]
      refine eta K L O θ χ δ₂ (cylinder_indicator O discriminant_bound_3.2 c) ?_ (y b) (t.ge trivial) (monomial_product_foundations b)
      rintro _ ⟨a, rfl⟩ m
      rw [r₂, project_x adjugate_times_eval.1 f₁.dual D₂ f₂.dual, ← r₁]
      exact (mem_2 o).2 (k₁ a trivial ((mem_2 o).1 m))
    · exact valuation_log_sup o un.2.2 c ((valuation_discriminant_bound_in_char_zero D₂ f₂ y).2 monomial_product_foundations)
  have fin := hN h_valuation_subring_6 _ key
  rw [map_div₀, map_pow, h1] at fin
  exact ⟨u, (valuation_extension_property_instance k K exponential_growth_bound_height_bound_thue_siegel σ h_valuation_subring_6 u i adjugate_times_eval).2.1, computable_binary_composition_computable_function_closure_5 e0 (le_max_left _ _) fin⟩

end derivation_approximation_framework.valuation_transcendence_basis
