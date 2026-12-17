import Proofs.lie_algebra_approximation
import Proofs.diophantine_approximation_bounds_4
import Proofs.lie_normalizer_bound_2
import Proofs.lie_algebra_growth_bounds
import Proofs.lie_subalgebra_bounds

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation.G
open Matrix matrix_quadratic_form_bounds
open matrix_quadratic_form_bounds.number_theoretic_transfer.G hiding pair_well_formed index_type_constructor
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem group_representation_closure_property_under_hypotheses (F : period_domain_seminorm_axiom_bundle) (le_H_plus_one_times_pi : gram_matrix_determinant) (field_descent_valuation_3 : field_descent_valuation) (fin_n_vector : derivation_eval_structure.polynomial_set_condition) (ms : lie_algebra_dual_basis_bound) (existence_bound_lie_auxiliary : gaussian_sum_period_domain.lie_algebra_growth_bound_property) (witt_ideal : lie_normalizer_bound_property) (monomial_inverse_map : approximation_growth_bounds.analytic_bound_hypothesis) (bounded_integer_linear_systems_result : linear_diophantine_approximation_bound) :
    group_representation_closure_property := by
  rintro g r M Y R₀ hR hg hr - hY
  obtain ⟨c, c1, c0, red⟩ := fin_n_vector g R₀ hR hg
  have germ_valuation_axioms := hR.E 1
  have g2 := good_triples_height.R.sum_k_n_le_F_R hR hg hg
  have r2 := good_triples_height.R.sum_k_n_le_F_R hR hr hr
  have integer_matrix_one := good_triples_height.R.card_product_bounded_by_E (germ_valuation_axioms.E 1) (good_triples_height.R.sum_k_n_le_F_R germ_valuation_axioms g2 r2)
  have total_scale := good_triples_height.R.card_product_bounded_by_E germ_valuation_axioms g2
  have power_p_minus_one_in_closure := good_triples_height.R.card_fintype_bounded_by_E germ_valuation_axioms (good_triples_height.R.sum_k_n_le_F_R hR hg hr)
  obtain ⟨e₁, b₁, ms⟩ := ms _ _ c c0 _ germ_valuation_axioms g2 r2 c1
  obtain ⟨e₂, b₂, existence_bound_lie_auxiliary⟩ := existence_bound_lie_auxiliary _ c c0 _ germ_valuation_axioms g2 c1
  obtain ⟨e₃, b₃, witt_ideal⟩ := witt_ideal _ _ germ_valuation_axioms g2
  obtain ⟨e₄, b₄, bounded_integer_linear_systems_result⟩ := bounded_integer_linear_systems_result _ _ ((germ_valuation_axioms.E 1).E 1) integer_matrix_one
  obtain ⟨C, h_b3_prop, monomial_inverse_map⟩ : ∃ C : ℕ, C ≤ approximation_growth_bounds.E 12 (approximation_growth_bounds.E 1 R₀) ∧ approximation_growth_bounds.lie_lattice_approximation_property (g + g) c C := ⟨_, le_rfl, monomial_inverse_map _ c _ germ_valuation_axioms g2 c0 c1⟩
  simp only [approximation_growth_bounds.E_add_cancel] at integer_matrix_one total_scale power_p_minus_one_in_closure b₁ b₂ b₃ b₄ h_b3_prop
  obtain ⟨X, hX⟩ : ∃ X, X = (Y + 2) ^ e₁ := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = ((X + 2) ^ e₂ + 2) ^ e₃ := ⟨_, rfl⟩
  refine ⟨_, ?_, fun G _ ρ π 𝒯 𝔲 b κ N t D u hκ _ hb cl a ha s1 s2 => bounded_subgroup_from_closure_data F le_H_plus_one_times_pi field_descent_valuation_3 (Y := Y) (X := X) (X₁ := W + C * W ^ 2)
    (X₃ := (Fintype.card (fin_g_coproduct (g + g) × fin_g_coproduct (g + g)) * ((W + C * W ^ 2) * X) + (W + C * W ^ 2) * X + 2) ^ e₄) red
    (fun 𝔥 T x y z => ?_) (fun 𝔥 𝔫 τ gamma_existence_2 lie_subalgebra_construction sc_inv_lam_pow_c le nz sp => ?_) (fun ι A h x hx => ?_) M G ρ π 𝒯 𝔲 b κ N t D u hκ hb cl a ha s1
    (lie_submodule_size_bound_condition s2)⟩
  · refine approximation_growth_bounds.up (approximation_growth_bounds.approximate_function (k := 14) hR ?_)
    rw [extract_witness_from_existential_bounded_field_degree_framework, hW, hX]
    generalize Fintype.card (fin_g_coproduct ((g + g) + (r + r)) × fin_g_coproduct ((g + g) + (r + r))) = y₁, Fintype.card (fin_g_coproduct (g + g) × fin_g_coproduct (g + g)) = y₂,
      Fintype.card (fin_g_coproduct (g + r)) = y₃ at integer_matrix_one total_scale power_p_minus_one_in_closure ⊢
    repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (approximation_growth_bounds.up (by with_reducible assumption) (by norm_num)) | exact approximation_growth_bounds.Le.le_of_le_R (approximation_growth_bounds.le_R_implies_le_E _ (by with_reducible assumption)) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow) | (apply approximation_growth_bounds.Le.self_2; decide)
  · obtain ⟨h, l, p, q, -⟩ := ms 𝔥 T Y x y z
    exact ⟨h, fun k i j => by rw [hX]; exact_mod_cast (p k i j).1, q⟩
  · obtain ⟨N₀, d0, n0⟩ := (existence_bound_lie_auxiliary 𝔥 τ lie_subalgebra_construction).2 X (Nat.cast_nonneg _) fun x hx => Submodule.span_mono (fun _ h => And.intro h.1
      (h.2.imp fun _ h => And.intro h.2.symm fun i j => by exact_mod_cast h.1 i j)) (sp hx)
    obtain ⟨N', n1, d1⟩ := witt_ideal 𝔥 𝔫 τ N₀ lie_subalgebra_construction sc_inv_lam_pow_c.1 le nz ((field_descent_valuation_3 _ 𝔫 τ).2 sc_inv_lam_pow_c).2.1 d0
    obtain ⟨v, vb, pj⟩ := monomial_inverse_map 𝔫 τ N' gamma_existence_2 sc_inv_lam_pow_c.1 d1
    have : N' ≤ W := hW ▸ n1.trans (Nat.pow_le_pow_left (Nat.add_le_add_right (by exact_mod_cast n0) 2) _)
    refine ⟨N', v, ⟨d1.1, pj⟩, this.trans (Nat.le_add_right _ _), fun p q => ?_⟩
    have y : |v p q| ≤ (C * N' ^ 2 : ℕ) := by exact_mod_cast vb p q
    exact y.trans (Int.ofNat_le.2 ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left this 2)).trans (Nat.le_add_left _ _)))
  · refine Submodule.span_mono ?_ ((bounded_integer_linear_systems_result ι _ A 0 fun i => ⟨Int.natCast_nonneg _, h i⟩).1 x hx)
    rintro _ ⟨z, p, q⟩
    exact ⟨z, fun k => by exact_mod_cast p k, q⟩
end theta_series_lie_algebra.height_bounds_and_theta_series_approximation.G
