import Proofs.empty_module_5

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Val

open Module reduced_basis_valuation IntermediateField Polynomial
open scoped NNReal Classical

namespace gauss_norm_nonneg

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem gauss_val_nonneg (hP : gauss_norm_exists) (β : Valuation k ℝ≥0) (p : k[X]) (c : k) {ρ : ℝ} (hρ : 0 < ρ) :
    0 ≤ val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) p c ρ := by
  obtain ⟨j, hj⟩ := (hP k β c ρ hρ).is_match_at p
  rw [hj]
  exact mul_nonneg (NNReal.coe_nonneg _) (pow_nonneg hρ.le _)

end gauss_norm_nonneg

open gauss_norm_nonneg in
theorem val_prop_12_valuation_main_theorems_3 : val_prop_12_valuation_main_theorems_2 := by
  intro hP hS hO hF k K _ _ _ _ X s b hb β N w hN hβ φ hφ c ρ hρ ν hν
  obtain ⟨-, hfd, -, -⟩ := hO k K X s b hb
  have hk : CharZero k := alg_closed_char_zero_with_transcendental_ext.char_zero_k (F := K)
  have hkx : CharZero k⟮X.x⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮X.x⟯).injective
  have pred_trace := fun i => ((hF k K X s b hb) w φ hφ i).1
  set ψ := φ * minimal_poly_product X b ^ w with hψ
  set G : ℝ := ⨆ i : Fin (degree_2 X), val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) (sqrt_eight_lambda_eta X (ψ ^ (i.1 + 1))) c ρ ^ (1 / (i.1 + 1 : ℝ))
  have h_min_spec : 0 ≤ G := Real.iSup_nonneg fun i => Real.rpow_nonneg (gauss_val_nonneg hP β _ c hρ) _
  have complex_sign_to_zmod2 : ∀ p : k[X],
      (ν (algebraMap k⟮X.x⟯ K (aeval (AdjoinSimple.gen k X.x) p)) : ℝ) = val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) p c ρ := by
    intro p
    rw [← Polynomial.aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
    exact hν p
  have hle : ν ψ ≤ G.toNNReal := by
    refine hS k⟮X.x⟯ K ℝ≥0 ν ψ _ N hN ?_ ?_
    · have h1 := hν (C (N.factorial : k))
      rw [aeval_C, (hP k β c ρ hρ).const, map_natCast] at h1
      have h2 : (β (N.factorial : k) : ℝ) = 1 := by exact_mod_cast hβ
      exact_mod_cast h1.trans h2
    · intro i hi
      rw [← pred_trace (i + 1)]
      rw [← NNReal.coe_le_coe, NNReal.coe_pow, complex_sign_to_zmod2, Real.coe_toNNReal _ h_min_spec]
      have hg := gauss_val_nonneg hP β (sqrt_eight_lambda_eta X (ψ ^ (i + 1))) c hρ
      have hi' : val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) (sqrt_eight_lambda_eta X (ψ ^ (i + 1))) c ρ ^ (1 / (i + 1 : ℝ)) ≤ G :=
        le_ciSup (f := fun j : Fin (degree_2 X) =>
          val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) (sqrt_eight_lambda_eta X (ψ ^ (j.1 + 1))) c ρ ^ (1 / (j.1 + 1 : ℝ))) (Finite.bddAbove_range _) ⟨i, hi⟩
      calc val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) (sqrt_eight_lambda_eta X (ψ ^ (i + 1))) c ρ
          = (val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) (sqrt_eight_lambda_eta X (ψ ^ (i + 1))) c ρ ^ (1 / (i + 1 : ℝ))) ^ (i + 1) := by
            rw [one_div, show (i + 1 : ℝ) = ((i + 1 : ℕ) : ℝ) by push_cast; ring,
              Real.rpow_inv_natCast_pow hg (Nat.succ_ne_zero i)]
        _ ≤ G ^ (i + 1) := pow_le_pow_left₀ (Real.rpow_nonneg hg _) hi' _
  have h_linear_map_2 : ∀ j, (ν (X.x - algebraMap k K (b j)) : ℝ) = max ρ (β (c - b j)) := by
    intro j
    have h1 := hν (Polynomial.X - C (b j))
    rwa [map_sub, aeval_X, aeval_C, (hP k β c ρ hρ).lin] at h1
  have hq_inv : 0 < ∏ j, max ρ (β (c - b j) : ℝ) :=
    Finset.prod_pos fun j _ => lt_of_lt_of_le hρ (le_max_left _ _)
  have log_bound_2 : (ν φ : ℝ) * (∏ j, max ρ (β (c - b j) : ℝ)) ^ w ≤ G := by
    have h1 : (ν ψ : ℝ) ≤ G := by
      have h2 := NNReal.coe_le_coe.mpr hle
      rwa [Real.coe_toNNReal _ h_min_spec] at h2
    rw [hψ, map_mul, map_pow, minimal_poly_product, map_prod, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_prod] at h1
    simpa only [h_linear_map_2] using h1
  show (ν φ : ℝ) * ρ ^ w ≤ G * (ρ / ∏ j, max ρ (β (c - b j) : ℝ)) ^ w
  calc (ν φ : ℝ) * ρ ^ w
      = ((ν φ : ℝ) * (∏ j, max ρ (β (c - b j) : ℝ)) ^ w) * (ρ / ∏ j, max ρ (β (c - b j) : ℝ)) ^ w := by
        rw [div_pow, mul_assoc, mul_div_assoc', mul_div_cancel_left₀ _ (pow_ne_zero _ hq_inv.ne')]
    _ ≤ G * (ρ / ∏ j, max ρ (β (c - b j) : ℝ)) ^ w :=
        mul_le_mul_of_nonneg_right log_bound_2 (pow_nonneg (div_nonneg hρ.le hq_inv.le) _)

end bounded_height_framework.scheme_height_bounds.Val
