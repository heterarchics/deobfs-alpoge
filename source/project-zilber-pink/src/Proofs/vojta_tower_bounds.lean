module
public import Proofs.field_galois_weight_data
public import Proofs.sieve_data_structure
import Proofs.galois_sieve_bounds
import Proofs.projection_module_properties
import Proofs.weighted_prime_exception
import Proofs.cone_module_approximation
import Proofs.entropy_independent_families
import Proofs.riemann_sum_norm_bounds
import Proofs.step_projection_volume

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.approximation_construction_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

theorem key_inequality_beta_T_k {T β : ℝ} {k : ℕ} (hT : 100 ≤ T) (hk : (k : ℝ) ≤ T ^ 60 + 1) (hβ : T ^ 62 ≤ β) :
    k * (10 * (β * (T ^ 190)⁻¹ + 3) * T) ≤ β ^ 2 * T ^ 30 / (β * T ^ 2) := by
  have analytic_approx_3 : (1 : ℝ) ≤ T := by linarith
  have valuation_subring_integral : (0 : ℝ) < T := by linarith
  have beta_ne_zero : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have e : β ^ 2 * T ^ 30 / (β * T ^ 2) = β * T ^ 28 := by
    field_simp
  rw [e]
  set e₁ := β * (T ^ 190)⁻¹ with he₁
  have he0 : 0 ≤ e₁ := by positivity
  have h_ramification_tower : e₁ * T ^ 61 ≤ β := by
    have h1 : e₁ * T ^ 190 = β := by rw [he₁]; field_simp
    calc e₁ * T ^ 61 ≤ e₁ * T ^ 190 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ analytic_approx_3 (by norm_num)) he0
      _ = β := h1
  have h_div_le_self : (1 : ℝ) ≤ T ^ 60 := one_le_pow₀ analytic_approx_3
  have transfer_prop_a : (k : ℝ) ≤ 2 * T ^ 60 := by linarith
  have h_lambda_shrink : 60 * T ^ 61 ≤ β := by
    have : T ^ 62 = T * T ^ 61 := by ring
    have h_q_pow_le_t_2 : 0 ≤ T ^ 61 := by positivity
    nlinarith
  have h_is_integral_16 : (100 : ℝ) ≤ T ^ 28 := by
    calc (100 : ℝ) ≤ T := hT
      _ = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ 28 := pow_le_pow_right₀ analytic_approx_3 (by norm_num)
  have hA : 0 ≤ 10 * (e₁ + 3) * T := by positivity
  calc (k : ℝ) * (10 * (e₁ + 3) * T) ≤ (2 * T ^ 60) * (10 * (e₁ + 3) * T) :=
        mul_le_mul_of_nonneg_right transfer_prop_a hA
    _ = 20 * (e₁ * T ^ 61) + 60 * T ^ 61 := by ring
    _ ≤ 20 * β + β := by linarith
    _ ≤ β * T ^ 28 := by nlinarith

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp]
  {N : ℕ} [NeZero N] {algebraic_closure_Q_in_C : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)]

theorem setup_bounds_T_lo {c' : ℕ} (hc : 2000 * (c' + 100) ≤ c) (sieve_card_bound : w.full_approximation_property_field_sieve_construction c sc g) :
    sc.T ^ 62 ≤ g.β ∧ (100 : ℝ) ≤ sc.lo := by
  have hT := sc.sc_T_lower_bound
  have analytic_approx_3 : (1 : ℝ) ≤ sc.T := by linarith
  have h_continuous_4 : sc.T ^ c ≤ g.β := sieve_card_bound.1.2.2.2.1
  have hlo : (g.β * sc.T) ^ c ≤ sc.lo := sieve_card_bound.1.2.2.2.2.1
  have h_c_ge_sixty_two : 62 ≤ c := by omega
  have h_lambda_shrink : sc.T ^ 62 ≤ g.β := (pow_le_pow_right₀ analytic_approx_3 h_c_ge_sixty_two).trans h_continuous_4
  have one_le_exp_beta : (1 : ℝ) ≤ g.β := (one_le_pow₀ analytic_approx_3).trans h_lambda_shrink
  have beta_in_t : (100 : ℝ) ≤ g.β * sc.T := by nlinarith
  refine ⟨h_lambda_shrink, ?_⟩
  calc (100 : ℝ) ≤ g.β * sc.T := beta_in_t
    _ ≤ (g.β * sc.T) ^ c := le_self_pow₀ (by linarith) (by omega)
    _ ≤ sc.lo := hlo

open Classical in
theorem lower_bound_sum_over_vectors {c' : ℕ} (hc' : 1 ≤ c') (hc : 2000 * (c' + 100) ≤ c) (sieve_card_bound : w.full_approximation_property_field_sieve_construction c sc g)
    (signed_divisors : structured_data w sc g c σ₀ σ₁ witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C) {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) {cN : Fin k → ℤ}
    {D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.W.M k} {R B : ℝ}
    (hI : sieve_data_structure_field_galois_approximation w sc.ω sc.n sc.T (g.β * sc.T ^ 2) sc.lo (sc.τ / 4) (sc.T ^ 900)⁻¹ (sc.T ^ 190)⁻¹
      (g.β * (sc.T ^ 190)⁻¹) R B signed_divisors.j signed_divisors.τ signed_divisors.b k signed_divisors.V cN D) :
    ∀ matrix_block_diagonal_support : partition_block, p_adic_norm_formula (matrix_block_diagonal_support.top w.W) ^ 2 ≤ 3 * sc.T →
      -(k * sum_additive_combinatorics_sieve_3 sc.n signed_divisors.b) - g.β ^ 2 * sc.T ^ 30 / (g.β * sc.T ^ 2) ≤ ∑ v, fin_sum_inclusion (D.z v) (matrix_block_diagonal_support.neg_2 w.W) := by
  intro matrix_block_diagonal_support hb_cast_k
  have h1 := lower_bound_on_inner_product_form hI matrix_block_diagonal_support hb_cast_k
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ (Finset.univ : Finset (Fin k))) => h1 v
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hT := sc.sc_T_lower_bound
  have hk' : (k : ℝ) ≤ sc.T ^ 60 + 1 := by
    rw [hk]; exact (Nat.ceil_lt_add_one (by positivity)).le
  have h_sum_bound_4 := key_inequality_beta_T_k hT hk' (setup_bounds_T_lo hc sieve_card_bound).1
  nlinarith

open Classical in
theorem upper_bound_coefficient_q {c' : ℕ} (hc' : 1 ≤ c') (hc : 2000 * (c' + 100) ≤ c) (sieve_card_bound : w.full_approximation_property_field_sieve_construction c sc g)
    (signed_divisors : structured_data w sc g c σ₀ σ₁ witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C) {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) {cN : Fin k → ℤ}
    {D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.W.M k} {R B : ℝ}
    (hI : sieve_data_structure_field_galois_approximation w sc.ω sc.n sc.T (g.β * sc.T ^ 2) sc.lo (sc.τ / 4) (sc.T ^ 900)⁻¹ (sc.T ^ 190)⁻¹
      (g.β * (sc.T ^ 190)⁻¹) R B signed_divisors.j signed_divisors.τ signed_divisors.b k signed_divisors.V cN D) :
    ∀ q : L × L, q ≠ 0 → |(D.prime_power_vanishing.box_sum_over_finite_set q).step_mean| ≤ k * g.β / sc.T ^ 100 := by
  intro q hq
  have : Infinite L := CharZero.infinite L
  rw [matrix_step_filtration_foundations.matrix_step_function_data_structure.equals_sum D hq]
  have hT := sc.sc_T_lower_bound
  have analytic_approx_3 : (1 : ℝ) ≤ sc.T := by linarith
  have beta_ne_zero : 0 ≤ g.β := g.beta_pos_x.le
  have boolean_component_weight : ∀ v, |(D.z v).step_mean| ≤ g.β * (sc.T ^ 190)⁻¹ := by
    intro v
    have hε : (sc.T ^ 190)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by linarith) (by norm_num))
    obtain ⟨P, hP, hQ⟩ := prime_weight_structure.weight_exception_sum_bound.exists _ (hI.almost_every v) hε
    obtain ⟨E, hE⟩ := hI.evasion_condition P hP
    have hd := hQ E hE
    have h_weighted_homog_sum : P ∈ w.multiplicative_submultiplicative := hI.hω hP
    have hm := (w.projection_preserves_norm_and_component h_weighted_homog_sum (D.z v)).1
    have h7 : 7 ≤ (P : ℕ) := by
      have h1 := hI.prime_lower_bound P hP
      have h2 := (setup_bounds_T_lo hc sieve_card_bound).2
      have h3 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by linarith
      exact_mod_cast h3
    have : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.prop.ne_zero⟩
    have fourier_parity : proper_analytic_action_data fun o (i : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) => E i o := by convert hE.1
    have hU := shifted_family_is_smooth (i := ((none : Option (σ₀ ⊕ σ₁)), signed_divisors.τ)) (j := (some (.inr signed_divisors.j), signed_divisors.τ))
      (by simp) fourier_parity ((cN v : ℤ) : ZMod ((P : ℕ) ^ sc.n))
    have g_lt_encard := main_construction_data_additive_combinatorics_sieve.has_zero_mean w.omega_is_good P h7 (fun α => hI.hb α) hU
    have hab := (step_function_structure_entropy_decomposition_determinant.abs_val_le_dist (L := (w.A.res P).M.Sub Unit) (by exact (w.A.res P).mass) _ _).trans hd
    rw [hm] at hab
    refine le_of_eq_of_le ?_ hab
    have h0 : ∀ x : ℝ, x = 0 → |(D.z v).step_mean| = |(D.z v).step_mean - x| := by
      intro x hx
      rw [hx, sub_zero]
    exact h0 _ g_lt_encard
  have hinv : g.β * (sc.T ^ 190)⁻¹ ≤ g.β / sc.T ^ 100 := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx_3 (by norm_num))) beta_ne_zero
  calc |∑ v, (D.z v).step_mean| ≤ ∑ v, |(D.z v).step_mean| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _v : Fin k, g.β * (sc.T ^ 190)⁻¹ := Finset.sum_le_sum fun v _ => boolean_component_weight v
    _ = k * (g.β * (sc.T ^ 190)⁻¹) := by simp
    _ ≤ k * (g.β / sc.T ^ 100) := by gcongr
    _ = k * g.β / sc.T ^ 100 := by ring

end additive_combinatorics_sieve.Field.field_galois_approximation.approximation_construction_bounds
