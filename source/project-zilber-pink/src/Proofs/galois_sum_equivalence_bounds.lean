module
public import Proofs.galois_valuation_product
public import Proofs.weighted_integral_bounds
public import Proofs.norm_triangle_sieve_bound
public import Proofs.weighted_entropy_sections
public import Proofs.entropy_sieve_bound
public import Proofs.uniform_random_variable_equiv

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace additive_combinatorics_sieve.Field.field_galois_approximation.galois_sum_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem equiv_foldr_sum (w : main_construction_data_additive_combinatorics_sieve L) {q : ℕ} [NeZero q] {σ : Type} (x : σ → (saturation_set → uniform_ball w.D q) → w.W.M.F)
    (hx : ∀ i, Eqv (x i)) (l : List σ) : Eqv fun E => ((l.map fun i => x i E).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => intro g E _; simp [smul_zero_eq_zero_indexed_family_kernel_3]
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact Eqv.box (hx a) ih

theorem equiv_galois_sum_bounds (w : main_construction_data_additive_combinatorics_sieve L) {sc : sieve_parameter_context} {q : ℕ} [NeZero q] {a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (J : w.valuation_lifting sc q a) : Eqv fun E => w.product_over_galois_family J E := by
  unfold main_construction_data_additive_combinatorics_sieve.product_over_galois_family span_of_finset_pairwise
  exact equiv_foldr_sum w (fun τ' => (J τ').Y) (fun τ' => (J τ').eqv) _

theorem sum_independent_of_map (w : main_construction_data_additive_combinatorics_sieve L) {sc : sieve_parameter_context} {q : ℕ} [NeZero q] {a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (J : w.valuation_lifting sc q a) {X X' : saturation_set → uniform_ball w.D q} (hX : proper_analytic_action_data X) (hX' : proper_analytic_action_data X') {Γ : Type} (f : uniform_ball w.D q → Γ) :
    fin_sum_inclusion (w.product_over_galois_family J X) (gamma_condition w.W (f ∘ X)) = fin_sum_inclusion (w.product_over_galois_family J X') (gamma_condition w.W (f ∘ X')) :=
  Eqv.invariant_2 (x := fun E => w.product_over_galois_family J E) (y := fun E : saturation_set → uniform_ball w.D q => gamma_condition w.W (f ∘ E)) (equiv_galois_sum_bounds w J)
    (fun g E hE => W_equivariance g (hE.1.comp f)) hX' hX

theorem sum_bound_by_card_times_sqrt (w : main_construction_data_additive_combinatorics_sieve L) {sc : sieve_parameter_context} {q : ℕ} [NeZero q] {a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (J : w.valuation_lifting sc q a) {X : saturation_set → uniform_ball w.D q} (hX : proper_analytic_action_data X) :
    p_adic_norm_formula (w.product_over_galois_family J X) ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (2 * √sc.T) := by
  unfold main_construction_data_additive_combinatorics_sieve.product_over_galois_family
  refine (norm_triangle_and_sieve_bound.norm_finset_sum_triangle w _ _).trans ?_
  refine (Finset.sum_le_sum fun τ' _ => main_construction_data_additive_combinatorics_sieve.field_sieve_data.ball_bounds w (J τ') hX).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem sum_bound_uniform (w : main_construction_data_additive_combinatorics_sieve L) {sc sc' : sieve_parameter_context} {q q' : ℕ} [NeZero q] [NeZero q']
    {a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : w.valuation_lifting sc q a) (J' : w.valuation_lifting sc' q' a) {X : saturation_set → uniform_ball w.D q}
    {X' : saturation_set → uniform_ball w.D q'} (hX : proper_analytic_action_data X) (hX' : proper_analytic_action_data X') (hn : sc'.n = sc.n) (he : 100 * sc.e * sc.T ≤ 1)
    (coroot_commutes_with_other_e : 100 * sc'.e * sc'.T ≤ 1) :
    p_adic_norm_formula (w.product_over_galois_family J' X') ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (3 * √sc.T) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have almost_every : ∀ τ', p_adic_norm_formula ((J' τ').Y X') ≤ 3 * √sc.T := by
    intro τ'
    have h1 := main_construction_data_additive_combinatorics_sieve.field_sieve_data.squared_norm_approx_error_bound w (J τ') hX
    have h2 := main_construction_data_additive_combinatorics_sieve.field_sieve_data.squared_norm_approx_error_bound w (J' τ') hX'
    have h3 := main_construction_data_additive_combinatorics_sieve.field_sieve_data.ball_bounds w (J τ') hX
    have h4 : p_adic_norm_formula ((J τ').Y X) ^ 2 ≤ 4 * sc.T := by
      have := mul_le_mul h3 h3 (norm_nonneg_normed_cone_structure_3 _) (by positivity)
      nlinarith [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ sc.T)]
    have h5 : p_adic_norm_formula ((J' τ').Y X') ^ 2 ≤ (3 * √sc.T) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      have hg : weighted_integral_sum_additive_combinatorics_sieve sc'.n (a τ') (a τ') = weighted_integral_sum_additive_combinatorics_sieve sc.n (a τ') (a τ') := by rw [hn]
      have reduction_coordinate_height_dichotomy := (abs_le.mp h1).1
      have h7 := (abs_le.mp h2).2
      linarith
    exact abs_le_of_sq_le_sq' h5 (by positivity) |>.2
  unfold main_construction_data_additive_combinatorics_sieve.product_over_galois_family
  refine (norm_triangle_and_sieve_bound.norm_finset_sum_triangle w _ _).trans ?_
  refine (Finset.sum_le_sum fun τ' _ => almost_every τ').trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem log_bound_for_small_x_at_T20 {T x : ℝ} (hT : 100 ≤ T) (hx0 : 0 ≤ x) (hx : x ≤ (T ^ 40)⁻¹) :
    additive_combinatorics_sieve.mutual_info_fano_fintype x (T ^ 20) ≤ 2 * (T ^ 10)⁻¹ := by
  have valuation_subring_integral : 0 < T := by linarith
  have h_growth_bound_6 : (T ^ 40)⁻¹ = ((T ^ 20)⁻¹) ^ 2 := by rw [inv_pow, ← pow_mul]
  have hx2 : x ≤ 1 / 2 := by
    refine hx.trans ?_
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (2 : ℝ) ≤ T ^ 40 := by
      calc (2 : ℝ) ≤ T := by linarith
        _ ≤ T ^ 40 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hsx : √x ≤ (T ^ 20)⁻¹ := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (T ^ 20)⁻¹)]
    exact Real.sqrt_le_sqrt (h_growth_bound_6 ▸ hx)
  have hb := additive_combinatorics_sieve.binary_entropy_sqrt_bound hx0 hx2
  have h_prod_ne_zero : x * T ^ 20 ≤ (T ^ 20)⁻¹ := by
    calc x * T ^ 20 ≤ (T ^ 40)⁻¹ * T ^ 20 := mul_le_mul_of_nonneg_right hx (by positivity)
      _ = (T ^ 20)⁻¹ := by field_simp
  unfold additive_combinatorics_sieve.mutual_info_fano_fintype
  have key : Real.binEntropy x + x * T ^ 20 ≤ (2 * (T ^ 10)⁻¹) ^ 2 := by
    have : (2 * (T ^ 10)⁻¹) ^ 2 = 4 * (T ^ 20)⁻¹ := by
      rw [mul_pow, inv_pow, ← pow_mul] <;> norm_num
    rw [this]; linarith
  calc √(Real.binEntropy x + x * T ^ 20) ≤ √((2 * (T ^ 10)⁻¹) ^ 2) := Real.sqrt_le_sqrt key
    _ = 2 * (T ^ 10)⁻¹ := Real.sqrt_sq (by positivity)

end additive_combinatorics_sieve.Field.field_galois_approximation.galois_sum_bounds
