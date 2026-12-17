import Proofs.empty_module_5

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Val

open Module reduced_basis_valuation IntermediateField Polynomial
open scoped NNReal Classical

namespace valuation_subring_and_trace_product

theorem valuation_of_unit_eq_one {K : Type} [Field K] (V : ValuationSubring K) {y : K} (hy : y ≠ 0)
    (h1 : y ∈ V) (h2 : y⁻¹ ∈ V) : V.valuation y = 1 := by
  have a := (V.valuation_le_one_iff y).mpr h1
  have c := (V.valuation_le_one_iff y⁻¹).mpr h2
  rw [map_inv₀] at c
  have kernel_nonzero : V.valuation y ≠ 0 := by simpa using hy
  exact le_antisymm a ((inv_le_one₀ (zero_lt_iff.mpr kernel_nonzero)).mp c)

theorem frame_valuation_product_bound {k K : Type} [Field k] [Field K] [Algebra k K] (X : Frame k K) {s : ℕ}
    (b : Fin s → k) (hb : Function.Injective b) (β : Valuation k ℝ≥0) (w : ℕ) (φ : K)
    (alternative_bound_from_bundle_holds : pairwise_sup_bound (weight_function_sieve_bilinear_intersection_axioms β) X b w φ ≤ 1) (i j' : Fin s) (hj' : j' ≠ i) (j : Fin (degree_2 X)) :
    val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) (sqrt_eight_lambda_eta X ((φ * minimal_poly_product X b ^ w) ^ (j.1 + 1))) (b i) (β (b i - b j')) ≤
      ((∏ l ∈ Finset.univ.erase i, max (β (b i - b j')) (β (b i - b l)) : ℝ≥0) ^ (w * (j.1 + 1)) : ℝ≥0) := by
  set ρ : ℝ := (β (b i - b j') : ℝ) with hρ
  have rho_pos : 0 < ρ := by
    rw [hρ, NNReal.coe_pos, pos_iff_ne_zero, Ne, Valuation.zero_iff, sub_eq_zero]
    exact fun h => hj' (hb h).symm
  set g := val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) (sqrt_eight_lambda_eta X ((φ * minimal_poly_product X b ^ w) ^ (j.1 + 1))) (b i) ρ with hg
  have hg0 : 0 ≤ g := Real.iSup_nonneg fun _ => mul_nonneg (NNReal.coe_nonneg _) (pow_nonneg rho_pos.le _)
  set M : ℝ := ∏ l ∈ Finset.univ.erase i, max ρ (β (b i - b l)) with hM
  have m_pos_x : 0 < M := Finset.prod_pos fun l _ => lt_max_of_lt_left rho_pos
  have H_product_rule : ∏ l, max ρ (weight_function_sieve_bilinear_intersection_axioms β (b i - b l)) = ρ * M := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [weight_function_sieve_bilinear_intersection_axioms, sub_self, map_zero, NNReal.coe_zero, max_eq_left rho_pos.le, hM]
  have hgs : g_image_finset (weight_function_sieve_bilinear_intersection_axioms β) X b w φ (b i) ρ ≤ 1 := by
    refine le_trans ?_ alternative_bound_from_bundle_holds
    exact le_ciSup (f := fun π : Fin s × Fin s => g_image_finset (weight_function_sieve_bilinear_intersection_axioms β) X b w φ (b π.1) (weight_function_sieve_bilinear_intersection_axioms β (b π.1 - b π.2)))
      (Set.finite_range _).bddAbove (i, j')
  have hsup : g ^ (1 / ((j.1 : ℝ) + 1)) ≤
      ⨆ i' : Fin (degree_2 X), val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) (sqrt_eight_lambda_eta X ((φ * minimal_poly_product X b ^ w) ^ (i'.1 + 1))) (b i) ρ ^ (1 / ((i'.1 : ℝ) + 1)) :=
    le_ciSup (f := fun i' : Fin (degree_2 X) =>
      val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) (sqrt_eight_lambda_eta X ((φ * minimal_poly_product X b ^ w) ^ (i'.1 + 1))) (b i) ρ ^ (1 / ((i'.1 : ℝ) + 1)))
      (Set.finite_range _).bddAbove j
  unfold g_image_finset at hgs
  rw [H_product_rule, div_mul_cancel_left₀ rho_pos.ne'] at hgs
  have bounded_integral_power_and_root : g ^ (1 / ((j.1 : ℝ) + 1)) ≤ M ^ w := by
    have h := le_trans (mul_le_mul_of_nonneg_right hsup (by positivity)) hgs
    rw [inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)] at h
    exact h
  have j_eq_j_prime : ((j.1 + 1 : ℕ) : ℝ)⁻¹ = 1 / ((j.1 : ℝ) + 1) := by push_cast; rw [one_div]
  have key : g = (g ^ (1 / ((j.1 : ℝ) + 1))) ^ (j.1 + 1) := by
    rw [← j_eq_j_prime, Real.rpow_inv_natCast_pow hg0 (Nat.succ_ne_zero _)]
  rw [key]
  calc (g ^ (1 / ((j.1 : ℝ) + 1))) ^ (j.1 + 1) ≤ (M ^ w) ^ (j.1 + 1) :=
        pow_le_pow_left₀ (by positivity) bounded_integral_power_and_root _
    _ = _ := by rw [← pow_mul, hM]; push_cast; rfl

theorem trace_equals_aeval {k K : Type} [Field k] [Field K] [Algebra k K] (X : Frame k K) {s : ℕ}
    (b : Fin s → k) (hx : ∀ c, X.x ≠ algebraMap k K c) (w : ℕ) (φ : K) (i : Fin s) (n : ℕ)
    (pred_trace : trace_via_adjoin_simple X ((φ * minimal_poly_product X b ^ w) ^ n)) :
    algebraMap k⟮X.x⟯ K (Algebra.trace k⟮X.x⟯ K ((φ * (X.x - algebraMap k K (b i)) ^ w) ^ n)) =
      aeval X.x (sqrt_eight_lambda_eta X ((φ * minimal_poly_product X b ^ w) ^ n)) /
        (∏ l ∈ Finset.univ.erase i, (X.x - algebraMap k K (b l))) ^ (w * n) := by
  set Q : k⟮X.x⟯ := ∏ l ∈ Finset.univ.erase i, (AdjoinSimple.gen k X.x - algebraMap k k⟮X.x⟯ (b l))
    with hQ
  have h_rat_in_o : algebraMap k⟮X.x⟯ K Q = ∏ l ∈ Finset.univ.erase i, (X.x - algebraMap k K (b l)) := by
    simp only [hQ, map_prod, map_sub, AdjoinSimple.algebraMap_gen, ← IsScalarTower.algebraMap_apply]
  have prod_ne_zero_2 : (∏ l ∈ Finset.univ.erase i, (X.x - algebraMap k K (b l))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l _ => sub_ne_zero.mpr (hx (b l))
  have hψ : (φ * (X.x - algebraMap k K (b i)) ^ w) ^ n = (Q ^ (w * n))⁻¹ • (φ * minimal_poly_product X b ^ w) ^ n := by
    rw [Algebra.smul_def, map_inv₀, map_pow, h_rat_in_o, minimal_poly_product,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    generalize ∏ l ∈ Finset.univ.erase i, (X.x - algebraMap k K (b l)) = P at prod_ne_zero_2 ⊢
    generalize X.x - algebraMap k K (b i) = t
    field_simp
    ring
  rw [hψ, LinearMap.map_smul, smul_eq_mul, map_mul, map_inv₀, map_pow, h_rat_in_o, ← pred_trace,
    ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen, div_eq_inv_mul]

end valuation_subring_and_trace_product

theorem valuation_extension_property_chain : val_prop_14 := by
  intro _ hPow witness_exists_3 height_with_unity_prepended h_theta_diff_2 k K _ _ _ _ X s b hB β N w V hN nf_exists hV φ hφ alternative_bound_from_bundle_holds
  have : CharZero k := alg_closed_char_zero_with_transcendental_ext.char_zero_k (F := K)
  obtain ⟨h_valuation_filtration, hfin, -⟩ := witness_exists_3 k K X s b hB
  have hx : ∀ c, X.x ≠ algebraMap k K c := fun c h => h_valuation_filtration (by rw [h]; exact isAlgebraic_algebraMap c)
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ
    (fun j => V.valuation (X.x - algebraMap k K (b j)))
    ⟨⟨0, by have := hB.two; omega⟩, Finset.mem_univ _⟩
  refine ⟨i, (V.valuation_le_one_iff _).mp ?_⟩
  have : CharZero k⟮X.x⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮X.x⟯).injective
  have noetherian_factorization : V.valuation (N.factorial : K) = 1 := by
    have transition_matrix_existence : (N.factorial : k) ≠ 0 := fun h => by rw [h, map_zero] at nf_exists; exact zero_ne_one nf_exists
    rw [← map_natCast (algebraMap k K)]
    refine valuation_subring_and_trace_product.valuation_of_unit_eq_one V ((_root_.map_ne_zero _).mpr transition_matrix_existence) ((hV _).mpr nf_exists.le) ?_
    rw [← map_inv₀, hV, map_inv₀, nf_exists, inv_one]
  refine hPow k⟮X.x⟯ K V.ValueGroup V.valuation (φ * (X.x - algebraMap k K (b i)) ^ w) 1 N hN noetherian_factorization ?_
  intro j hj
  rw [one_pow, V.valuation_le_one_iff]
  obtain ⟨pred_trace, total_coeff_degree⟩ := height_with_unity_prepended k K X s b hB w φ hφ (j + 1)
  rw [valuation_subring_and_trace_product.trace_equals_aeval X b hx w φ i (j + 1) pred_trace]
  refine h_theta_diff_2 k K β V X.x s (w * (j + 1)) b i _ hV hB.inj hB.two hx ?_
    (fun l => hi l (Finset.mem_univ l)) ?_
  · refine total_coeff_degree.trans ?_
    rw [mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  · intro j' hj'
    exact valuation_subring_and_trace_product.frame_valuation_product_bound X b hB.inj β w φ alternative_bound_from_bundle_holds i j' hj' ⟨j, hj⟩

end bounded_height_framework.scheme_height_bounds.Val
