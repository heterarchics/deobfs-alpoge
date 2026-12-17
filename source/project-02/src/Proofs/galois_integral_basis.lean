import Proofs.scaled_span_lattice
import Proofs.valuation_subring_finset
import Proofs.semilinear_scalar_extension
import Proofs.witt_vector_span_map

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.field_setup

open Module reduced_basis_valuation IntermediateField main_theorems_and_valuation_conditions
open scoped NNReal Classical Matrix

open extended_scheme_cofinal_bounds.main_implication_framework integral_element_structure in
theorem inter_section_prop_j_h_k : prop_j_h_k := by
  intro o L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE K _ _ _ _ hx B hBI A A' n N d d' hN hA hF s π κ' ν' hν hle hκ nonvanishing_log_representation
  have : IsAlgClosed K := hx.closed
  obtain ⟨b₀⟩ := o.k.nonempty_scheme_height_bounds hB
  have hd : ext_is_good E n d := (hF b₀).adm
  obtain ⟨⟨h_last_bound, -⟩, hH⟩ := o.neg_low_s L Ω F t hB hg ρ r E η ξ hE
  obtain ⟨⟨hs0, -⟩, ⟨hg0, -⟩, -⟩ := hH n d hd
  have hc : ∀ (b : ring_hom_data L t) (V : ValuationSubring K), scheme_height_bounds.adjoin_simple_condition b.1 V →
      scheme_height_bounds.adjoin_simple_condition b.1 (V.comap (algebraMap F K)) := fun b V hV a ha => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact hV a ha
  have power_2 : ∀ V, weight_function_sieve_bilinear_intersection_axioms ((1 / N : ℚ) • sigma_embedding_combined t K E d) V ^ N = weight_function_sieve_bilinear_intersection_axioms (sigma_embedding_combined t K E d) V := fun V => by
    rw [← valuation_nsmul_divisor, smul_smul, mul_one_div_cancel (by exact_mod_cast hN.ne'), one_smul]
  have top : ∀ V : ValuationSubring K, weight_function_sieve_bilinear_intersection_axioms (mk_word (algebraMap F K ∘ fun i : d => i.1.g.2)) V =
      d.sup fun i => V.valuation (algebraMap F K i.g.2) := fun V => by
    obtain ⟨σ, -, h1, h2⟩ := comap_valuation_sup_achieved V (algebraMap F K) d fun i => i.g.2
    rw [h2, divisor_equiv_iff_valuation_eq.1 (valuation_preserved_under_algebra_map_semilinear_scalar_extension o.gen V d (fun i => i.g.2) hg0 h1.symm)]
  have key : ∀ (V : ValuationSubring K) (u x : F), (V.comap (algebraMap F K)).valuation u = value_group_s d _ →
      sign_of_bool d _ ^ 3 * level_weight t E _ = (V.comap (algebraMap F K)).valuation (x * u) ^ 3 *
        E.l.sup (V.comap (algebraMap F K)).valuation →
      weight_function_sieve_bilinear_intersection_axioms (sigma_embedding_combined t K E d) V * V.valuation (algebraMap F K x) = 1 := by
    intro V u x hu heq
    obtain ⟨σ, -, h1, h2⟩ := comap_valuation_sup_achieved V (algebraMap F K) d fun i => i.g.2
    obtain ⟨a, -, h3, -⟩ := comap_valuation_sup_achieved V (algebraMap F K) E.l fun q => q
    obtain ⟨τ, -, h5, reduction_coordinate_height_dichotomy⟩ := comap_valuation_sup_achieved V (algebraMap F K) {1, algebraMap Ω F t} fun q => q
    simp only [Finset.sup_insert, Finset.sup_singleton, map_one, ← IsScalarTower.algebraMap_apply] at h5 reduction_coordinate_height_dichotomy
    rw [sign_of_bool, level_weight, h1, h5, show E.l.sup _ = _ from h3, ← map_pow, ← map_pow, ← map_pow, ← map_mul, ← map_mul,
      comap_valuation_eq_iff_extended_scheme_cofinal_bounds] at heq
    have defect_function : weight_function_sieve_bilinear_intersection_axioms (sigma_embedding_t_component t K E) V ^ 3 = V.valuation (algebraMap F K a) / V.valuation (algebraMap F K τ) ^ E.k := by
      rw [← valuation_nsmul_divisor, sigma_embedding_t_component, smul_smul, divisor_equiv_iff_valuation_eq.1 (valuation_preserved_under_algebra_map_semilinear_scalar_extension o.gen V E.l (fun q => q) h_last_bound h3.symm), ← reduction_coordinate_height_dichotomy, ← valuation_of_integral_closure_singleton_omega,
        ← valuation_nsmul_divisor, ← valuation_sub_div]
      norm_num
    have n1 := divisor_valuation_ne_zero (mk_word (algebraMap F K ∘ fun i : d => i.1.g.2)) V
    have shift_two_2 := divisor_valuation_ne_zero (ef K t) V
    rw [top, h2] at n1
    rw [valuation_of_integral_closure_singleton_omega, reduction_coordinate_height_dichotomy] at shift_two_2
    refine value_group_pow_injective three_ne_zero ?_
    rw [sigma_embedding_combined, valuation_sub_div, S_bound_add_le_shift, top, h2, sigma_embedding_s_component, ← divisor_equiv_iff_valuation_eq.1 (valuation_preserved_under_algebra_map_semilinear_scalar_extension o.gen V d (fun i => i.s) hs0 hu), mul_pow, div_pow,
      mul_pow, defect_function]
    simp only [map_mul, map_pow, mul_pow] at heq
    field_simp
    rw [mul_comm (_ ^ E.k), heq]
    ac_rfl
  let T : multiplicative_submultiplicative F ρ →+ multiplicative_submultiplicative K s := (witt_vector_valuation_span.scaled_valuation_on_sum_type π).toAddMonoidHom.comp (extend_scalars_rho F K ρ)
  have hu : ∀ e, T (up F e) = up K (π *ᵥ e) := fun e => by
    have := extend_scalars_up_commutes (K := K) (1 : F) e
    rw [one_smul, map_one, one_smul] at this
    exact (congrArg (witt_vector_valuation_span.scaled_valuation_on_sum_type π) this).trans (witt_vector_valuation_span.matrix_linear_map_on_up π e)
  refine ⟨bounded_iff_exists_valuation_bound.2 ⟨1, one_ne_zero, fun V hV => ?_⟩, (e_image_finset d).image (π *ᵥ ·), (g_image_finset d).image T, (g_image_finset d').image T,
    d.image fun i => algebraMap F K i.φ, hν, nonvanishing_log_representation, hN, fun b V hV => ?_, ?_⟩
  · obtain ⟨b, hb⟩ := (o.valuation_extension_property_via_adjoin.under L Ω t hB K V).1.1 hV
    obtain ⟨u, x, z, m, p, l, -, -, h1, h2, -, -, hl⟩ := (hF b).submodule_family_from_aux _ (hc b V hb)
    rw [map_one, ← key V u x h1 h2]
    exact mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 hl.frobenius_twist_def)
  · obtain ⟨u, x, z, m, p, l, -, -, h1, h2, hp, ⟨c, p₀, hp₀, e1⟩, hl⟩ := (hF b).submodule_family_from_aux _ (hc b V hV)
    obtain ⟨X, hX⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F K x) hN
    obtain ⟨θ, hθ⟩ := divisor_equiv_exists (sigma_embedding_t_component t K E) V
    have ceiling_quotient_formula := key V u x h1 h2
    have diff_times_count : good_element_structure_derivation_valuation_approximation (sigma_embedding_s_component K d) V (algebraMap F K u) := valuation_preserved_under_algebra_map_semilinear_scalar_extension o.gen V d (fun i => i.s) hs0 h1
    refine ⟨1 * algebraMap F K u, θ, X, algebraMap F K z, algebraMap F K m, π *ᵥ p, T l, by rwa [one_mul], hθ,
      divisor_equiv_iff_valuation_eq.2 (value_group_pow_injective hN.ne' ?_), hle b p hp, ⟨c, _, Finset.mem_image_of_mem _ hp₀, by rw [e1, Matrix.mulVec_smul]⟩,
      ?_, ?_⟩
    · rw [← map_pow, hX, divisor_valuation_neg, inv_pow, power_2]
      exact eq_inv_of_mul_eq_one_right ceiling_quotient_formula
    · rw [sigma_embedding_combined, valuation_sub_div, S_bound_add_le_shift, div_mul_eq_mul_div, div_eq_one_iff_eq (divisor_valuation_ne_zero _ _), top] at ceiling_quotient_formula
      rw [g_image_finset, Finset.image_image, Finset.sup_image, hX, one_mul, map_mul, map_mul, divisor_equiv_iff_valuation_eq.1 diff_times_count, divisor_equiv_iff_valuation_eq.1 hθ, ceiling_quotient_formula]
      rfl
    · rw [hX, ← hu]
      refine hl.map (algebraMap F K) (fun _ h => h) T (fun a w => by simp [T, extend_scalars_rho_is_semiclinear]) (fun _ => rfl)
        (fun g => (witt_vector_valuation_span.twist_compatibility_with_matrix_map π hκ _).trans (coefficient_map_commutes E.κ g)) 1 ?_ ?_
        (fun g hg => by rw [span_eq_smul_span_one]; exact Submodule.subset_span (by simpa using hg)) (by rw [span_eq_smul_span_one, Finset.coe_image])
      · rintro _ ⟨e, he, rfl⟩
        exact ⟨_, hle b e he, (hu e).symm⟩
      · rintro _ ⟨i, hi, rfl⟩
        exact ⟨_, Finset.mem_image_of_mem _ hi, by ext <;> simp [ratio_pair, hA]⟩
  · refine nonempty_prop_monotone (o.integer_span_val L Ω F t hB hg ρ r E η ξ hE n d hd) fun b hb V hV => ?_
    obtain ⟨u, hu⟩ := (V.comap (algebraMap F K)).valuation_surjective (value_group_s d _)
    have := key V u 1 hu (by rw [one_mul, hu]; exact (hb.2.2.2.2 _ (hc b V hV)).2.2)
    exact divisor_equiv_iff_valuation_eq.2 (value_group_pow_injective hN.ne' (by rw [power_2]; simpa using this.symm))

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.field_setup
