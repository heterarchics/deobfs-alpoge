module
public import Proofs.field_sieve_galois_approximation
public import Proofs.antitone_gamma_e_bound

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem base_case_field_galois_approximation (w : main_construction_data_additive_combinatorics_sieve L) (ω : prime_weight_structure) {S : ℝ} (hS : 0 ≤ S) (n : ℕ) (V : Fin 2 → saturation_set → 𝓞 L) :
    w.approximation_with_fixed_radius ω S n 0 V 0 0 := by
  refine ⟨0, fun _ => 0, (Ext.IsRat.integrable_zero_2).mono (pow_nonneg hS 3) le_rfl, fun _ => le_rfl, by simp, ?_⟩
  intro P hP E hE
  have h7 : 7 ≤ (P : ℕ) := ω.prime_lower_bound_2 P hP
  have hz : w.omega_is_good.cone_module_from_family P n ((0 : Nat.Primes → Fin 2 → ℕ → ℝ → ℝ≥0) P) E = 0 := w.omega_is_good.zero_rational_approximation_construction P h7 hE.1
  rw [hz]
  change p_adic_norm_formula (w.truncated_composition_in_kernel P 0) ≤ 0
  unfold main_construction_data_additive_combinatorics_sieve.truncated_composition_in_kernel
  split_ifs
  · rw [(masking_structure.map_preserves_lattice_configuration_box_element_3 _ _ 0).2, norm_zero_normed_cone_structure_3]
  · rw [norm_zero_normed_cone_structure_3]

private theorem monotone_bounds_field_galois_approximation_2 {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S : ℝ} {n : ℕ} {a : Nat.Primes → Fin 2 → ℕ → ℝ → ℝ≥0}
    {V : Fin 2 → saturation_set → 𝓞 L} {B B' e e' : ℝ} (h : w.approximation_with_fixed_radius ω S n a V B e) (hB : B ≤ B') (he : e ≤ e') :
    w.approximation_with_fixed_radius ω S n a V B' e' := by
  obtain ⟨y, f, hy, hf, hs, hd⟩ := h
  exact ⟨y, f, hy.mono le_rfl hB, hf, hs.trans he, hd⟩

theorem main_construction_data_additive_combinatorics_sieve.inductive_step_field_galois_approximation_2 (w : main_construction_data_additive_combinatorics_sieve L) {ω : prime_weight_structure} {S G : ℝ} (hreg : w.ultrafilter_growth_data ω S G) {n : ℕ}
    {V : Fin 2 → saturation_set → 𝓞 L} {γ : ℝ → ℝ} (h_card_sum_2 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he₀ : 0 ≤ e)
    (he : e ≤ 1) {N i₀ : ℕ} (hi₀ : i₀ + 1 ≤ n) (hz : ∀ r < N, ∀ i, i₀ ≤ i → ∀ μ, fold_list γ e r i μ = 0)
    (hN : 4 * (N : ℝ) + 2 ≤ S) {h : ℝ} (hh : 0 ≤ h) (hG : N * (h + S ^ 30) ≤ G) (hswap : w.averaging_step ω S G n V)
    (reduce_polynomial_identity_to_S : ∀ r < N, ∀ B e', 0 ≤ B → B ≤ G → e' ≤ 4 * r / S →
      w.approximation_with_fixed_radius ω S n (fun _ => ![fold_list γ e r, fold_list γ e r]) V B e' →
        w.approximation_with_fixed_radius ω S n (fun _ => ![scaled_error_bound_gamma γ e (fold_list γ e r), error_bound_no_gamma e (fold_list γ e r)]) V (B + h) (e' + 2 / S)) :
    w.approximation_with_fixed_radius ω S n (fun _ => ![fold_list γ e N, fold_list γ e N]) V (N * (h + S ^ 30)) (4 * N / S) := by
  have hS : (0 : ℝ) < S := by linarith [hreg.1.1]
  have hT : 0 ≤ h + S ^ 30 := add_nonneg hh (pow_nonneg hS.le 30)
  have key : ∀ r, r ≤ N →
      w.approximation_with_fixed_radius ω S n (fun _ => ![fold_list γ e r, fold_list γ e r]) V (r * (h + S ^ 30)) (4 * r / S) := by
    intro r
    induction r with
    | zero =>
      intro _
      have h0 : (fun _ : Nat.Primes => ![fold_list γ e 0, fold_list γ e 0]) = 0 := by
        rw [zero_base_density_concentration_iteration]
        funext P k
        fin_cases k <;> rfl
      rw [h0]
      exact monotone_bounds_field_galois_approximation_2 (base_case_field_galois_approximation w ω hS.le n V) (by simp) (by simp)
    | succ r ih =>
      intro hr
      have hrN : r < N := by omega
      have hr1 : (r : ℝ) + 1 ≤ N := by exact_mod_cast hrN
      have hB0 : 0 ≤ (r : ℝ) * (h + S ^ 30) := mul_nonneg (Nat.cast_nonneg r) hT
      have hBN : (r : ℝ) * (h + S ^ 30) + h + S ^ 30 ≤ N * (h + S ^ 30) := by
        have := mul_le_mul_of_nonneg_right hr1 hT
        linarith
      have h_self_pow : 0 ≤ S ^ 30 := pow_nonneg hS.le 30
      have h1 := ih (by omega)
      have h2 := reduce_polynomial_identity_to_S r hrN _ _ hB0 (by linarith) le_rfl h1
      have hzr := hz r hrN
      have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ i μ, ((scaled_error_bound_gamma γ e (fold_list γ e r) i μ : ℝ≥0) : ℝ) ≤ S := by
        intro i μ
        rw [gamma_e_bound_pointwise_coe_eq_real]
        refine (iterate_step_gap_bounds.gamma_e_bound_le_C_plus_one (fun j => iterate_step_gap_bounds.upper_bound_N4 (hγ μ) he₀ r j) (hγ μ) he₀ (by positivity) i).trans ?_
        linarith
      have he1 : 4 * (r : ℝ) / S + 2 / S ≤ 1 := by
        rw [← add_div, div_le_one hS]
        linarith
      have h3 := hswap _ _ _ _ (summable_upper_bound_vanishing h_card_sum_2 hγ he₀ hi₀ hzr) (summable_lower_bound_vanishing h_card_sum_2 hγ he₀ hi₀ hzr) homogeneous_poly_eval_bound_galois_valuation_analytic_structure
        (lower_bound_le_upper_bound_additive_combinatorics_sieve he₀ r) (by linarith) he1 h2
      rw [recursive_step_average] at h3
      exact monotone_bounds_field_galois_approximation_2 h3 (le_of_eq (by push_cast; ring)) (le_of_eq (by push_cast; ring))
  exact key N le_rfl

theorem main_construction_data_additive_combinatorics_sieve.inductive_step_field_galois_approximation_3 (w : main_construction_data_additive_combinatorics_sieve L) {ω : prime_weight_structure} {S G : ℝ} (hreg : w.ultrafilter_growth_data ω S G) {n : ℕ}
    {V : Fin 2 → saturation_set → 𝓞 L} {γ : ℝ → ℝ} (h_card_sum_2 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he₀ : 0 ≤ e)
    (he : e ≤ 1) {N i₀ : ℕ} (hi₀ : i₀ + 1 ≤ n) (hz : ∀ r < N, ∀ i, i₀ ≤ i → ∀ μ, fold_list γ e r i μ = 0)
    (hN : 4 * (N : ℝ) + 2 ≤ S) {h : ℝ} (hh : 0 ≤ h) (hG : N * (h + S ^ 30) ≤ G) (hswap : w.averaging_step ω S G n V)
    {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] (h_last_component_13 : w.galois_twist_property ω S G n V β q)
    (reduce_polynomial_identity_to_S : ∀ r < N, ∀ B e', 0 ≤ B → B ≤ G → e' ≤ 4 * r / S →
      w.approximation_with_fixed_radius ω S n (fun _ => ![fold_list γ e r, fold_list γ e r]) V B e' →
        w.approximation_with_fixed_radius ω S n (fun _ => ![scaled_error_bound_gamma γ e (fold_list γ e r), error_bound_no_gamma e (fold_list γ e r)]) V (B + h) (e' + 2 / S)) :
    w.compatibility_condition_extension_data_boundedness ω S n (fun _ (_ : Unit) => fold_list γ e N) β (fun _ : Unit => q) (N * (h + S ^ 30) + S ^ 30)
      ((4 * N + 1) / S) := by
  have hS : (0 : ℝ) < S := by linarith [hreg.1.1]
  have hA := w.inductive_step_field_galois_approximation_2 hreg h_card_sum_2 hγ he₀ he hi₀ hz hN hh hG hswap reduce_polynomial_identity_to_S
  have hst : decreasing_truncated_sequence_prop n (fold_list γ e N) := summable_recursive_vanishing h_card_sum_2 hγ he₀ hi₀ (vanishing_shift_index he₀ hz)
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ i μ, ((fold_list γ e N i μ : ℝ≥0) : ℝ) ≤ S := by
    intro i μ
    rw [coe_eq_real_version]
    have := iterate_step_gap_bounds.upper_bound_N4 (hγ μ) he₀ N i
    linarith
  have he1 : 4 * (N : ℝ) / S ≤ 1 := by
    rw [div_le_one hS]
    linarith
  have hx := h_last_component_13 _ _ _ _ hst hst homogeneous_poly_eval_bound_galois_valuation_analytic_structure le_rfl hG he1 hA
  rw [add_div]
  exact hx

end additive_combinatorics_sieve.Field.field_galois_approximation
