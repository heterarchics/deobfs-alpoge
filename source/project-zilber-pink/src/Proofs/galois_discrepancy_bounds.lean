module
public import Proofs.galois_valuation_product
public import Proofs.jacobian_statistical_proximity
public import Proofs.weighted_integral_bounds
public import Proofs.convex_sum_rearrangement
public import Proofs.house_bound_representation
public import Proofs.zmod_lift_equidistribution

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace galois_discrepancy_bounds

theorem bound_on_under_hE (w : main_construction_data_additive_combinatorics_sieve L) {q : ℕ} [NeZero q] {X : saturation_set → uniform_ball w.D q} (hX : proper_analytic_action_data X) {Γ : Type} [Fintype Γ]
    (f : uniform_ball w.D q → Γ) {T : ℝ} (hq : (Fintype.card w.D : ℝ) * Real.log q ≤ T) :
    p_adic_norm_formula (gamma_condition w.W (f ∘ X)) ≤ √T := by
  have h1 : H (f ∘ X) ≤ H X := entropy_deterministic_map hX.1 (fun ω ω' h => by simp [Function.comp, h])
  rw [hX.H, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow] at h1
  rw [← Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 _), norm_sq_W_eq_H (hX.1.comp f)]
  exact Real.sqrt_le_sqrt (h1.trans hq)

theorem galois_card_eq_D_card (w : main_construction_data_additive_combinatorics_sieve L) : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = Fintype.card w.D := by
  rw [Fintype.card_eq_nat_card (α := L ≃ₐ[ℚ] L), IsGalois.card_aut_eq_finrank, Module.finrank_eq_card_basis w.b]

theorem tau_le_one (sc : sieve_parameter_context) : sc.τ ≤ 1 := by
  have hT := sc.sc_T_lower_bound
  have he := sc.chain_edge_lengths_positive
  have hTi : 1 / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h1 : sc.e / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith [sc.degree_bound_under_map_over_morphism]
  exact sc.tau_le_bound_2.trans (pow_le_one₀ (div_nonneg he.le (by linarith)) h1)

end galois_discrepancy_bounds

open galois_discrepancy_bounds

theorem counting_comparison_bound (w : main_construction_data_additive_combinatorics_sieve L) {sc : sieve_parameter_context} {M M₀ : ℕ} [NeZero M] [NeZero M₀]
    {a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : w.valuation_lifting sc M a) (J' : w.valuation_lifting sc M₀ a) (hc : w.supported_by_K_only ≤ sc.T) (hM : M₀ ≤ M)
    {X : saturation_set → uniform_ball w.D M} {X' : saturation_set → uniform_ball w.D M₀} (hX : proper_analytic_action_data X) (hX' : proper_analytic_action_data X') {ρ : ℝ}
    (hρ : probability_x (fun o => w.twisted_module_map 1 X o ≠ w.twisted_module_map 1 X' o) ≤ ρ) (algebra_map_eq_3 : ρ ≤ sc.τ / 4) {Γ : Type} [Fintype Γ]
    (f : 𝓞 L → Γ) (hf : Real.log (Fintype.card Γ) ≤ sc.T) :
    fin_sum_inclusion (w.product_over_galois_family J X) (gamma_condition w.W (f ∘ w.twisted_module_map 1 X)) ≤
      fin_sum_inclusion (w.product_over_galois_family J' X') (gamma_condition w.W (f ∘ w.twisted_module_map 1 X')) + 40 * (Fintype.card w.D : ℝ) * sc.e * √sc.T +
        2 * mutual_info_fano_fintype ρ sc.T * (p_adic_norm_formula (w.product_over_galois_family J X) + p_adic_norm_formula (w.product_over_galois_family J' X')) := by
  have hτ1 := tau_le_one sc
  have almost_every : ∀ τ : L ≃ₐ[ℚ] L, probability_x (fun o => w.twisted_module_map τ X o ≠ w.twisted_module_map τ X' o) ≤ sc.τ / 2 := fun τ => by
    refine le_trans (modular_update_probability.density_monotone_equidistribution_zeta_properties_3 fun o h => ?_) (hρ.trans (by linarith [sc.tau_positive]))
    intro h'
    exact h (by rw [main_construction_data_additive_combinatorics_sieve.galois_action_equivariance w τ X o, main_construction_data_additive_combinatorics_sieve.galois_action_equivariance w τ X' o, h'])
  have hdist : dist (w.product_over_galois_family J X) (w.product_over_galois_family J' X') ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (20 * sc.e) := by
    refine (dist_weighted_avg_le_sum_dist _ _ _).trans ?_
    calc ∑ τ ∈ Finset.univ, dist ((J τ).Y X) ((J' τ).Y X') ≤ ∑ alg_hom_2 ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), 20 * sc.e :=
          Finset.sum_le_sum fun τ _ => additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.field_sieve_data.y_distance_bound_low_disagreement w (J τ) hc (J' τ) hX hX' (almost_every τ)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hL : Loc (f ∘ w.twisted_module_map 1 X) := (w.loc_preserved_under_map_field_sieve_construction 1 hX.1).comp f
  have hL' : Loc (f ∘ w.twisted_module_map 1 X') := (w.loc_preserved_under_map_field_sieve_construction 1 hX'.1).comp f
  have hF : dist (gamma_condition w.W (f ∘ w.twisted_module_map 1 X)) (gamma_condition w.W (f ∘ w.twisted_module_map 1 X')) ≤ 2 * mutual_info_fano_fintype ρ sc.T :=
    additive_combinatorics_sieve.local_zeta_distance_bound w.W hL hL'
      (le_trans (modular_update_probability.density_monotone_equidistribution_zeta_properties_3 fun o h => by intro h'; apply h; simp only [Function.comp_apply, h']) hρ) (by linarith) hf
  have h_norm_sq_eq_bilinear : p_adic_norm_formula (gamma_condition w.W (f ∘ w.twisted_module_map 1 X')) ≤ √sc.T := by
    rw [← Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 _), norm_sq_W_eq_H hL']
    exact Real.sqrt_le_sqrt ((additive_combinatorics_sieve.entropy_upper_bound_log_card hL').trans hf)
  have hA := cross_inner_product_approx (w.product_over_galois_family J X) (gamma_condition w.W (f ∘ w.twisted_module_map 1 X)) (gamma_condition w.W (f ∘ w.twisted_module_map 1 X'))
  have hB := cross_inner_product_approx (gamma_condition w.W (f ∘ w.twisted_module_map 1 X')) (w.product_over_galois_family J X) (w.product_over_galois_family J' X')
  rw [hermitian_trace_form_symmetric (gamma_condition _ _) (w.product_over_galois_family J X), hermitian_trace_form_symmetric (gamma_condition _ _) (w.product_over_galois_family J' X')] at hB
  have he : 0 ≤ sc.e := sc.chain_edge_lengths_positive.le
  have hs : 0 ≤ √sc.T := Real.sqrt_nonneg _
  have hd : (0 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := Nat.cast_nonneg _
  have bilinear_form_add_left_pointwise_product_bilinear_shift : 0 ≤ mutual_info_fano_fintype ρ sc.T := Real.sqrt_nonneg _
  have h_37 : p_adic_norm_formula (w.product_over_galois_family J X) * dist (gamma_condition w.W (f ∘ w.twisted_module_map 1 X)) (gamma_condition w.W (f ∘ w.twisted_module_map 1 X')) ≤
      p_adic_norm_formula (w.product_over_galois_family J X) * (2 * mutual_info_fano_fintype ρ sc.T) := mul_le_mul_of_nonneg_left hF (norm_nonneg_normed_cone_structure_3 _)
  have h_not_in_ball : p_adic_norm_formula (gamma_condition w.W (f ∘ w.twisted_module_map 1 X')) * dist (w.product_over_galois_family J X) (w.product_over_galois_family J' X') ≤
      √sc.T * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (20 * sc.e)) :=
    mul_le_mul h_norm_sq_eq_bilinear hdist dist_nonneg hs
  have hA' := (le_abs_self _).trans hA
  have hB' := (le_abs_self _).trans hB
  have h3 : 0 ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * sc.e * √sc.T := mul_nonneg (mul_nonneg hd he) hs
  have h4 : √sc.T * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (20 * sc.e)) =
      20 * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * sc.e * √sc.T) := by ring
  have h5 : 0 ≤ mutual_info_fano_fintype ρ sc.T * p_adic_norm_formula (w.product_over_galois_family J' X') := mul_nonneg bilinear_form_add_left_pointwise_product_bilinear_shift (norm_nonneg_normed_cone_structure_3 _)
  rw [← galois_card_eq_D_card w]
  nlinarith

end additive_combinatorics_sieve.Field.field_galois_approximation
