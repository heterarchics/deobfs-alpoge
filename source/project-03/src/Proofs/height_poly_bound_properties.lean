module
public import Proofs.dual_basis_determinant_heights

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.heights_valuations_kahler
open NumberField Module Polynomial IntermediateField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds valuation_height_bounds_3.matrix_filtration_data

section approximation_condition_weighted_triple_approximation
variable {F : Type} [Field F] [NumberField F]

private theorem ht_nonneg_iteration_height_bounds (x : F) : 0 ≤ ht x := by
  unfold ht
  exact div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem ht_zero_heights_valuations_kahler_3 : ht (0 : F) = 0 := by
  unfold ht
  rw [Height.logHeight₁_zero, zero_div]

private theorem ht_neg_heights_valuations_kahler (x : F) : ht (-x) = ht x := by
  unfold ht
  rw [Height.logHeight₁_neg]

private def poly_height_bound_heights_valuations_kahler_3 (N : ℕ) (H : ℝ) (p : F[X]) : Prop :=
  p.natDegree ≤ N ∧ ∀ j, ht (p.coeff j) ≤ N * (1 + H)

private theorem poly_height_bound_zero {N : ℕ} {H : ℝ} (hH : 0 ≤ H) : poly_height_bound_heights_valuations_kahler_3 N H (0 : F[X]) := by
  refine ⟨by simp, fun j => ?_⟩
  rw [coeff_zero, ht_zero_heights_valuations_kahler_3]
  positivity

private theorem poly_height_bound_neg_heights_valuations_kahler_3 {N : ℕ} {H : ℝ} {p : F[X]} (hp : poly_height_bound_heights_valuations_kahler_3 N H p) :
    poly_height_bound_heights_valuations_kahler_3 N H (-p) := by
  refine ⟨by rw [natDegree_neg]; exact hp.1, fun j => ?_⟩
  rw [coeff_neg, ht_neg_heights_valuations_kahler]
  exact hp.2 j

private theorem poly_height_bound_mul_X_pow {p : F[X]} {a k : ℕ} {h : ℝ} (hh : 0 ≤ h) (hd : p.natDegree ≤ a)
    (hc : ∀ j, ht (p.coeff j) ≤ h) :
    (X ^ k * p).natDegree ≤ k + a ∧ ∀ j, ht ((X ^ k * p).coeff j) ≤ h := by
  refine ⟨(natDegree_mul_le).trans (by have := natDegree_X_pow_le (R := F) k; omega), fun j => ?_⟩
  rw [coeff_X_pow_mul']
  split_ifs
  · exact hc _
  · rw [ht_zero_heights_valuations_kahler_3]; exact hh

end approximation_condition_weighted_triple_approximation

private theorem iterate_growth_bound_heights_valuations_kahler {G : ℕ → ℕ} (h_alg_indep_basis : growth_hierarchy_axioms_algebraic_independence_bounding) (hG : good_function_structure_probabilistic_independence_bounds G) (g : ℕ) :
    (g + 2) ^ 50 ≤ G^[3] g := by
  obtain ⟨hlt, -, -, -, h_forall_i_2, -⟩ := h_alg_indep_basis G hG
  have h2 : G^[2] g = G (G g) := by simp [Function.iterate_succ_apply']
  have h_thousand_le : 2 ≤ G g := by
    have := hG.2 g
    have : g + 2 ≤ (g + 2) ^ (g + 2) := Nat.le_self_pow (by omega) _
    omega
  have hA : g + 2 ≤ G^[2] g := by
    rw [h2]; have := hlt g; have := hlt (G g); omega
  have hB : 50 ≤ G^[2] g := by
    rw [h2]
    have h1 := hG.2 (G g)
    have : 4 ^ 4 ≤ (G g + 2) ^ (G g + 2) :=
      (Nat.pow_le_pow_left (by omega) 4).trans (Nat.pow_le_pow_right (by omega) (by omega))
    omega
  exact ((h_forall_i_2 2 g (g + 2) 50 hA hB).2.2.1)


private theorem poly_product_height_bound {F : Type} [Field F] [NumberField F] (hMul : polynomial_product_height_bound_heights_valuations_kahler_2)
    {g M : ℕ}
    (hM : (g + 2) ^ 50 ≤ M) {H : ℝ} (hH : 0 ≤ H) {p p' : F[X]} (hpd : p.natDegree ≤ (g + 2) ^ 12)
    (hph : ∀ j, ht (p.coeff j) ≤ ((g + 2) ^ 12 : ℕ) * (1 + H))
    (h_deriv_degree_2 : p'.natDegree ≤ g + (g + 2) ^ 12)
    (h_poly_height : ∀ j, ht (p'.coeff j) ≤ ((g + 2) ^ 12 : ℕ) * (1 + H)) : poly_height_bound_heights_valuations_kahler_3 M H (p * p') := by
  obtain ⟨B, b_def⟩ : ∃ B, B = (g + 2) ^ 12 := ⟨_, rfl⟩
  rw [← b_def] at hpd hph h_deriv_degree_2 h_poly_height
  have hgB : g + 2 ≤ B := b_def ▸ Nat.le_self_pow (by norm_num) _
  have h_cubic_bound_6 : 27 * B ^ 3 ≤ M := by
    have scaled_lambda_le_2 : (g + 2) ^ 50 = B ^ 3 * (g + 2) ^ 14 := by rw [b_def, ← pow_mul, ← pow_add]
    have one_minus_s_sq : 27 ≤ (g + 2) ^ 14 :=
      le_trans (by norm_num) (Nat.pow_le_pow_left (show 2 ≤ g + 2 by omega) 14)
    calc 27 * B ^ 3 ≤ (g + 2) ^ 14 * B ^ 3 := Nat.mul_le_mul_right _ one_minus_s_sq
      _ = (g + 2) ^ 50 := by rw [scaled_lambda_le_2, mul_comm]
      _ ≤ M := hM
  refine ⟨(natDegree_mul_le).trans ?_, fun j => ?_⟩
  · have : 3 * B ≤ 27 * B ^ 3 := by
      have hB1 : 1 ≤ B := by omega
      have : B ≤ B ^ 3 := Nat.le_self_pow (by norm_num) B
      omega
    omega
  · have b_lt_h : (0 : ℝ) ≤ (B : ℝ) * (1 + H) := by positivity
    refine (hMul F p p' B (g + B) _ _ b_lt_h b_lt_h hpd h_deriv_degree_2 hph h_poly_height j).trans ?_
    have g_plus_two_le_b : ((g : ℝ) + 2) ≤ B := by exact_mod_cast hgB
    have hB1 : (1 : ℝ) ≤ B := by linarith
    have hM' : (27 : ℝ) * (B : ℝ) ^ 3 ≤ M := by exact_mod_cast h_cubic_bound_6
    have e1 : ((B : ℝ) + ((g + B : ℕ) : ℝ) + 2) ^     2 ≤ 9 * (B : ℝ) ^ 2 := by
      push_cast
      nlinarith
    have e2 : 1 + (B : ℝ) * (1 + H) + (B : ℝ) * (1    + H) ≤ 3 * B * (1 + H) := by nlinarith
    calc ((B : ℝ) + ((g + B : ℕ) : ℝ) + 2) ^ 2 * (1   + (B : ℝ) * (1 + H) + (B : ℝ) * (1 + H))
        ≤ (9 * (B : ℝ) ^ 2) * (3 * B * (1 + H)) :=    by
          apply mul_le_mul e1 e2 (by positivity) (by  positivity)
      _ = (27 * (B : ℝ) ^ 3) * (1 + H) := by ring
      _ ≤ M * (1 + H) := by apply mul_le_mul_of_nonneg_right hM' (by linarith)

section Span
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem basis_eval_height_bound (𝓑 : witt_polynomial_data F K) {M : ℕ} {H : ℝ} {f : K} (c : Fin (𝓑.m + 1) → F[X])
    (hc : ∀ l, poly_height_bound_heights_valuations_kahler_3 M H (c l)) (hf : f = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l) :
    𝓑.representable_with_height_bound M (M * (1 + H)) (fun _ : Unit => (1 : K)) f :=
  ⟨fun l _ => c l, fun l _ => hc l, by simp [hf]⟩

private theorem basis_inv_eval_height_bound (𝓑 : witt_polynomial_data F K) {M : ℕ} {H : ℝ} {f : K}
    (c : Fin (𝓑.m + 1) → F[X]) (hc : ∀ l, poly_height_bound_heights_valuations_kahler_3 M H (c l))
    (hf : f = ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l)) :
    𝓑.representable_with_inverse_eval M (M * (1 + H)) (fun _ : Unit => (1 : K)) f :=
  ⟨fun l _ => c l, fun l _ => hc l, by simp [hf]⟩

end Span

theorem main_theorem_hypotheses_holds_heights_valuations_kahler : main_theorem_hypotheses_heights_valuations_kahler := by
  intro hL hT h_intro_48 hMul hypothesis_16 h_frobenius_limit_2 limit_of_frobenius_twists h_alg_indep_basis G hG F K _ _ _ _ 𝓑 P y g H hS
  have derivation_bound := hypothesis_16 hL h_intro_48
  have h_dual_derivations := h_frobenius_limit_2 hT h_intro_48
  have hH : 0 ≤ H := le_trans (by
    unfold bounded_level_bound
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ht_nonneg_iteration_height_bounds _) hS.height_le
  have hm : 𝓑.m ≤ g := by
    have h1 := hS.model.natDegree_eq
    have h2 := Module.finrank_eq_card_basis 𝓑.ω
    have h3 := hS.degree.1
    simp only [Fintype.card_fin] at h2
    omega
  obtain ⟨q_bracket_bound, c1, integral_valued_implies_bounded_denominator, denominator_bound_3, integral_bounded_denom, hc1, hc1_bound⟩ := derivation_bound F K 𝓑 g H hH hm hS.degree_index_bound hS.table
  obtain ⟨pm_identity, c2, norm_inv_two_rat_le_one, h_q2_nat_degree, h_norm_inv_two_real_le_one, norm_inv_two_complex_le_one, h_norm_inv_bound⟩ := h_dual_derivations F K 𝓑 g H hH hm hS.degree_index_bound hS.table
  obtain ⟨h_frobenius_limit, e, ht', h_omega_ge_half, hd', hD', h_trace_orth, term_xnfkze⟩ := limit_of_frobenius_twists F K 𝓑
  have hm' : h_frobenius_limit.m ≤ g := by
    have := Fintype.card_congr e
    simp only [Fintype.card_fin] at this
    omega
  have h_d_prime_le_six_d : ∀ l, h_frobenius_limit.d l ≤ g := fun l => (hd' l).symm ▸ hS.degree_index_bound _
  have coeff_height_bound : ∀ l l' a j, ht ((h_frobenius_limit.table l l' a).coeff j) ≤ H := by
    intro l l' a j
    obtain ⟨j', hj'⟩ := term_xnfkze l l' a j
    rw [hj']
    exact hS.table _ _ _ _
  obtain ⟨r1, d1, hr1, h_decomp_8, h_moller, moller_column_decomposition, h_last_22⟩ := derivation_bound F K h_frobenius_limit g H hH hm' h_d_prime_le_six_d coeff_height_bound
  obtain ⟨r2, d2, norm_inv_two_real_le_one, norm_inv_two_le_one, h_deriv_expr, modular_difference_expression_derivative, h_derivative_3⟩ := h_dual_derivations F K h_frobenius_limit g H hH hm' h_d_prime_le_six_d coeff_height_bound
  simp only [degree_height_exponent] at denominator_bound_3 integral_bounded_denom hc1 h_q2_nat_degree h_norm_inv_two_real_le_one norm_inv_two_complex_le_one h_decomp_8 h_moller moller_column_decomposition norm_inv_two_le_one h_deriv_expr modular_difference_expression_derivative
  have hM := iterate_growth_bound_heights_valuations_kahler h_alg_indep_basis hG g
  have b_lt_h : (0 : ℝ) ≤ (((g + 2) ^ 12 : ℕ) : ℝ) * (1 + H) := by positivity
  have height_of_finite_family_nonneg : 𝓑.t ≠ 0 := fun h => 𝓑.transcendental (h ▸ isAlgebraic_zero)
  have Q : poly_height_bound_heights_valuations_kahler_3 (G^[3] g) H (q_bracket_bound * pm_identity) := poly_product_height_bound hMul hM hH denominator_bound_3 integral_bounded_denom (by omega) h_norm_inv_two_real_le_one
  have R : poly_height_bound_heights_valuations_kahler_3 (G^[3] g) H (r1 * r2) := poly_product_height_bound hMul hM hH h_decomp_8 h_moller (by omega) h_deriv_expr
  refine ⟨q_bracket_bound * pm_identity, r1 * r2, mul_ne_zero integral_valued_implies_bounded_denominator norm_inv_two_rat_le_one, mul_ne_zero hr1 norm_inv_two_real_le_one, Q.1, R.1,
    fun j => ⟨Q.2 j, R.2 j⟩, ?_, ?_⟩
  · intro i
    cases i with
    | none =>
      refine ⟨basis_eval_height_bound 𝓑 (fun l => if l = 0 then q_bracket_bound * pm_identity else 0)
        (fun l => by split_ifs; exacts [Q, poly_height_bound_zero hH]) ?_,
        basis_inv_eval_height_bound 𝓑 (fun l => if l = 0 then r1 * r2 else 0)
        (fun l => by split_ifs; exacts [R, poly_height_bound_zero hH]) ?_⟩
      · rw [Fintype.sum_eq_single 0 (fun l hl => by simp [hl])]
        simp [witt_polynomial_data.basis_eval_none_gives_one, 𝓑.omega_zero_eq_one]
      · rw [Fintype.sum_eq_single 0 (fun l hl => by simp [hl])]
        simp [witt_polynomial_data.basis_scaled_eval, 𝓑.omega_zero_eq_one, 𝓑.d_zero]
    | some l =>
      refine ⟨basis_eval_height_bound 𝓑 (fun b => pm_identity * c1 l b)
        (fun b => poly_product_height_bound hMul hM hH h_q2_nat_degree h_norm_inv_two_real_le_one (by have := (hc1 l b).1; omega)
          (hc1 l b).2) ?_,
        basis_inv_eval_height_bound 𝓑 (fun a => -(r2 * d1 (e.symm l) (e.symm a)))
        (fun a => poly_height_bound_neg_heights_valuations_kahler_3 (poly_product_height_bound hMul hM hH norm_inv_two_le_one h_deriv_expr
          (by have := (moller_column_decomposition (e.symm l) (e.symm a)).1; omega) (moller_column_decomposition _ _).2)) ?_⟩
      · change aeval 𝓑.t (q_bracket_bound * pm_identity) * 𝓑.D (𝓑.ω l) = _
        rw [map_mul, mul_comm (aeval 𝓑.t q_bracket_bound), mul_assoc, hc1_bound l, Finset.mul_sum]
        simp only [map_mul, mul_assoc]
      · have elim_mem_z_a : h_frobenius_limit.ω (e.symm l) = 𝓑.ω l / 𝓑.t ^ 𝓑.d l := by rw [h_omega_ge_half, e.apply_symm_apply]
        have key : 𝓑.t ^ 2 * 𝓑.D (𝓑.ω l / 𝓑.t ^ 𝓑.d l) = -h_frobenius_limit.D (h_frobenius_limit.ω (e.symm l)) := by
          rw [hD', elim_mem_z_a, neg_neg]
        change aeval 𝓑.t⁻¹ (r1 * r2) * (𝓑.t ^ 2 * 𝓑.D (𝓑.ω l / 𝓑.t       ^ 𝓑.d l)) = _
        rw [key, ← ht', map_mul, mul_neg, mul_comm (aeval h_frobenius_limit.t r1), mul_assoc, h_last_22 (e.symm l),
          Finset.mul_sum, ← Finset.sum_neg_distrib, ← e.sum_comp]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [e.symm_apply_apply, h_omega_ge_half b]
        simp only [map_neg, map_mul]
        ring
  · intro a
    obtain ⟨l, j⟩ := a
    have hj : (j : ℕ) + 2 ≤ 𝓑.d l := by have := j.2; omega
    have h_partition_prop : (j : ℕ) ≤ g := by have := hS.degree_index_bound l; omega
    have h_k_le_g : 𝓑.d l - ((j : ℕ) + 2) ≤ g := by have := hS.degree_index_bound l; omega
    refine ⟨basis_eval_height_bound 𝓑 (fun b => q_bracket_bound * (X ^ (j : ℕ) * c2 l b))
      (fun b => poly_product_height_bound hMul hM hH denominator_bound_3 integral_bounded_denom
        (by have := (poly_height_bound_mul_X_pow (k := (j : ℕ)) b_lt_h (norm_inv_two_complex_le_one l b).1 (norm_inv_two_complex_le_one l b).2).1; omega)
        (poly_height_bound_mul_X_pow b_lt_h (norm_inv_two_complex_le_one l b).1 (norm_inv_two_complex_le_one l b).2).2) ?_,
      basis_inv_eval_height_bound 𝓑 (fun a => r1 * (X ^ (𝓑.d l - ((j : ℕ) + 2)) * d2 (e.symm l) (e.symm a)))
      (fun a => poly_product_height_bound hMul hM hH h_decomp_8 h_moller
        (by
          have := (poly_height_bound_mul_X_pow (k := 𝓑.d l - ((j : ℕ) + 2)) b_lt_h (modular_difference_expression_derivative (e.symm l) (e.symm a)).1
            (modular_difference_expression_derivative _ _).2).1
          omega)
        (poly_height_bound_mul_X_pow b_lt_h (modular_difference_expression_derivative _ _).1 (modular_difference_expression_derivative _ _).2).2) ?_⟩
    · change aeval 𝓑.t (q_bracket_bound * pm_identity) * (𝓑.t ^ (j : ℕ) * 𝓑.dual l) = _
      rw [show aeval 𝓑.t (q_bracket_bound * pm_identity) * (𝓑.t ^ (j : ℕ) * 𝓑.dual l) =
          aeval 𝓑.t q_bracket_bound * 𝓑.t ^ (j : ℕ) * (aeval 𝓑.t pm_identity * 𝓑.dual l) by rw [map_mul]; ring,
        h_norm_inv_bound l, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [map_mul, map_pow, aeval_X]
      ring
    · have h_is_unit_eval_2 : h_frobenius_limit.dual (e.symm l) = 𝓑.t ^ 𝓑.d l * 𝓑.dual l := by
        rw [h_trace_orth, e.apply_symm_apply]
      have key : 𝓑.t ^ 2 * (𝓑.t ^ (j : ℕ) * 𝓑.dual l) =
          h_frobenius_limit.t ^ (𝓑.d l - ((j : ℕ) + 2)) * h_frobenius_limit.dual (e.symm l) := by
        obtain ⟨k, hk⟩ : ∃ k, 𝓑.d l = (j : ℕ) + 2 + k := ⟨_, (Nat.add_sub_of_le hj).symm⟩
        rw [h_is_unit_eval_2, ht', show 𝓑.d l - ((j : ℕ) + 2) = k by omega,
          show 𝓑.t ^ 𝓑.d l = 𝓑.t ^ ((j : ℕ) + 2 + k) by rw [← hk], pow_add, inv_pow, pow_add]
        field_simp
      change aeval 𝓑.t⁻¹ (r1 * r2) * (𝓑.t ^ 2 * (𝓑.t ^ (j : ℕ) * 𝓑.dual l)) = _
      rw [key, ← ht', show aeval h_frobenius_limit.t (r1 * r2) *
            (h_frobenius_limit.t ^ (𝓑.d l - ((j : ℕ) + 2)) * h_frobenius_limit.dual (e.symm l)) =
          aeval h_frobenius_limit.t r1 * h_frobenius_limit.t ^ (𝓑.d l - ((j : ℕ) + 2)) *
            (aeval h_frobenius_limit.t r2 * h_frobenius_limit.dual (e.symm l)) by rw [map_mul]; ring,
        h_derivative_3 (e.symm l), Finset.mul_sum, ← e.sum_comp]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [e.symm_apply_apply, h_omega_ge_half b]
      simp only [map_mul, map_pow, aeval_X]
      ring

end valuation_height_bounds_3.heights_valuations_kahler
