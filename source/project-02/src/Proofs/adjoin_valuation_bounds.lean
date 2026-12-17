import Proofs.empty_module_5

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Val

open Module reduced_basis_valuation IntermediateField Polynomial
open scoped NNReal Classical

namespace aeval_adjoin_and_root_bound

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem aeval_commutes_with_adjoin (x : K) (p : k[X]) :
    aeval x p = algebraMap k⟮x⟯ K (aeval (AdjoinSimple.gen k x) p) := by
  rw [← Polynomial.aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]

theorem root_bound_inequality_aeval_adjoin_and_root_bound {g t : ℝ} (hg : 0 ≤ g) (ht : 0 ≤ t) (n : ℕ) (h : g ≤ t ^ (n + 1)) :
    g ^ (1 / (n + 1 : ℝ)) ≤ t := by
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  calc g ^ (1 / (n + 1 : ℝ)) ≤ (t ^ (n + 1)) ^ (1 / (n + 1 : ℝ)) :=
        Real.rpow_le_rpow hg h (by positivity)
    _ = t := by
        rw [one_div, show (n + 1 : ℝ) = ((n + 1 : ℕ) : ℝ) by push_cast; ring]
        exact Real.pow_rpow_inv_natCast ht (by omega)

end aeval_adjoin_and_root_bound

open aeval_adjoin_and_root_bound in
theorem val_trivial_statement : val_prop_11 := by
  intro hP hD hT hO hF k K _ _ _ _ X s b hb β w φ hφ c ρ hρ
  obtain ⟨pred_trace, hfin, -⟩ := hO k K X s b hb
  have : CharZero k := alg_closed_char_zero_with_transcendental_ext.char_zero_k (k := k) (F := K)
  have : FiniteDimensional k⟮X.x⟯ K := hfin
  have : CharZero k⟮X.x⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮X.x⟯).injective
  obtain ⟨w_measure, error_nonzero⟩ := (hD k K β X.x c).1 ρ hρ pred_trace inferInstance
  obtain ⟨ν, h_nu_exists, h_digit_map⟩ := hT k⟮X.x⟯ K w_measure (φ * minimal_poly_product X b ^ w)
  have h_extra_83 : local_data_structure_discriminant_height_main β X.x c ρ ν := by
    intro p
    rw [← error_nonzero p, aeval_commutes_with_adjoin, h_nu_exists]
  refine ⟨ν, h_extra_83, ?_⟩
  have hpos : ∀ j, 0 < max ρ (weight_function_sieve_bilinear_intersection_axioms β (c - b j)) := fun j => lt_of_lt_of_le hρ (le_max_left _ _)
  have hq_inv : 0 < ∏ j, max ρ (weight_function_sieve_bilinear_intersection_axioms β (c - b j)) := Finset.prod_pos fun j _ => hpos j
  have h_deriv_formula : (ν (minimal_poly_product X b) : ℝ) = ∏ j, max ρ (weight_function_sieve_bilinear_intersection_axioms β (c - b j)) := by
    unfold minimal_poly_product
    rw [map_prod, NNReal.coe_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    have h1 := h_extra_83 (Polynomial.X - C (b j))
    simp only [map_sub, aeval_X, aeval_C] at h1
    rw [h1, (hP k β c ρ hρ).lin (b j)]
  have hsup : (⨆ i : Fin (degree_2 X), val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) (sqrt_eight_lambda_eta X ((φ * minimal_poly_product X b ^ w) ^ (i.1 + 1))) c ρ ^
      (1 / (i.1 + 1 : ℝ))) ≤ ν (φ * minimal_poly_product X b ^ w) := by
    refine Real.iSup_le (fun i => ?_) (NNReal.coe_nonneg _)
    have htrace := (hF k K X s b hb w φ hφ (i.1 + 1)).1
    have hg : val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) (sqrt_eight_lambda_eta X ((φ * minimal_poly_product X b ^ w) ^ (i.1 + 1))) c ρ =
        w_measure (algebraMap k⟮X.x⟯ K (Algebra.trace k⟮X.x⟯ K ((φ * minimal_poly_product X b ^ w) ^ (i.1 + 1)))) := by
      rw [← error_nonzero, aeval_commutes_with_adjoin]
      unfold trace_via_adjoin_simple at htrace
      rw [htrace]
    refine root_bound_inequality_aeval_adjoin_and_root_bound (by rw [hg]; exact NNReal.coe_nonneg _) (NNReal.coe_nonneg _) i.1 ?_
    rw [hg, ← NNReal.coe_pow]
    exact_mod_cast h_digit_map (i.1 + 1)
  have hψ : (ν (φ * minimal_poly_product X b ^ w) : ℝ) = ν φ * (∏ j, max ρ (weight_function_sieve_bilinear_intersection_axioms β (c - b j))) ^ w := by
    rw [map_mul, map_pow, NNReal.coe_mul, NNReal.coe_pow, h_deriv_formula]
  unfold g_image_finset
  calc _ ≤ (ν (φ * minimal_poly_product X b ^ w) : ℝ) * (ρ / ∏ j, max ρ (weight_function_sieve_bilinear_intersection_axioms β (c - b j))) ^ w :=
        mul_le_mul_of_nonneg_right hsup (by positivity)
    _ = ν φ * ρ ^ w := by
        rw [hψ, div_pow, mul_assoc, mul_div_assoc', mul_comm (_ ^ w) (ρ ^ w), mul_div_assoc,
          div_self (pow_ne_zero _ hq_inv.ne'), mul_one]

end bounded_height_framework.scheme_height_bounds.Val
