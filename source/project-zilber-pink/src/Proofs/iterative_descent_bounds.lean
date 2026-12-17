module

public import Proofs.iterate_step_bounds

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace iterative_descent_bounds

variable {V : Val} {period_domain_seminorm_axiom_bundle : Frame} {x c c₂ C C' T h i₀ i₁ v₀ K n : ℕ}

def atom_2 (W k : ℕ) : ℕ := W * 2 ^ (2 * k) * (k + 1)

def iterate_bound_arithmetic (V : Val) (period_domain_seminorm_axiom_bundle : Frame) (T h i₀ i₁ K b μ e A E D k₀ W₀ v₁ : ℕ) : Prop :=
  ∀ i W k, i₀ ≤ i → k₀ < k → k ≤ T → W₀ ≤ W → v₁ ≤ atom_2 W k → D * atom_2 W k ≤ 2 ^ T →
    ∃ W', W ≤ W' ∧ atom_2 W k ≤ atom_2 W' (k / μ) ∧ 2 * atom_2 W' (k / μ) ≤ A * atom_2 W k ∧
      ∀ p : box_parameter, i + (p.term_soudpy + E) ≤ i₁ → box_combined_bound period_domain_seminorm_axiom_bundle T h (i + e) p W' (2 ^ (2 * (k / μ))) (b * (k / μ)) →
        box_combined_bound period_domain_seminorm_axiom_bundle T h i (p + make_tuple K E (D * atom_2 W k)) W (2 ^ (2 * k)) (b * k)

lemma bounded_fiber_partition {γ L k k' : ℕ} (h_gamma_nonneg : 0 < γ) (h_zero_smul : 0 < L) (h : L * γ ≤ 2 ^ k') (hk : k' ≤ k) :
    ∃ B G, 0 < B ∧ 0 < G ∧ L * 2 ^ k' ≤ B ∧ γ * B ≤ 2 ^ (2 * k') ∧
      G * 2 ^ (2 * k') = 8 * 2 ^ (2 * k) ∧ 4 * 2 ^ (2 * k) ≤ G * (γ * B) ∧
      G * (γ * B) ≤ 8 * 2 ^ (2 * k) := by
  have hM : γ ≤ 2 ^ (2 * k') := (Nat.le_mul_of_pos_left γ h_zero_smul).trans
    (h.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have e : 2 ^ (2 * (k - k') + 3) * 2 ^ (2 * k') = 8 * 2 ^ (2 * k) := by
    rw [← pow_add, show 2 * (k - k') + 3 + 2 * k' = 2 * k + 3 by omega, pow_add]; ring
  have hb : γ ≤ γ * (2 ^ (2 * k') / γ) := Nat.le_mul_of_pos_right γ (Nat.div_pos hM h_gamma_nonneg)
  have hm := Nat.div_add_mod (2 ^ (2 * k')) γ
  have hl := Nat.mod_lt (2 ^ (2 * k')) h_gamma_nonneg
  have hd := Nat.mul_div_le (2 ^ (2 * k')) γ
  refine ⟨2 ^ (2 * k') / γ, 2 ^ (2 * (k - k') + 3), Nat.div_pos hM h_gamma_nonneg, by positivity,
    (Nat.le_div_iff_mul_le h_gamma_nonneg).2 ?_, hd, e, ?_, ?_⟩
  · rw [two_mul, pow_add]; linarith [Nat.mul_le_mul_left (2 ^ k') h]
  · nlinarith [Nat.mul_le_mul_left (2 ^ (2 * (k - k') + 3))
      (show 2 ^ (2 * k') ≤ 2 * (γ * (2 ^ (2 * k') / γ)) by linarith)]
  · rw [← e]; exact Nat.mul_le_mul_left _ hd

def nu_bound_definition (C μ : ℕ) : ℕ := 2 * μ * linear_bound_coefficient C + 1

lemma linear_bound_with_coefficient_C {μ X k k' : ℕ} (mu_is_nonzero : 0 < μ) (kappa_injective : 0 < k') (h1 : μ * k' ≤ k) (h2 : k ≤ 2 * μ * k')
    (hX : (4 * linear_bound_coefficient C + 2) * μ ≤ X) : linear_bound_coefficient C * k + 1 ≤ nu_bound_definition C μ * k' ∧
      nu_bound_definition C μ * k' + linear_bound_coefficient C * k + 1 ≤ X * k' ∧
      nu_bound_definition C μ * (k' + 1) ≤ 2 * (2 * linear_bound_coefficient C + 1) * (k + 1) := by
  unfold nu_bound_definition
  generalize linear_bound_coefficient C = c at *
  have a_le_t_minus_invR_times_J_with_Q : μ ≤ μ * k' := Nat.le_mul_of_pos_right μ kappa_injective
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [Nat.mul_le_mul_left c h1, Nat.mul_le_mul_left c h2,
    Nat.mul_le_mul_right k' hX, Nat.mul_le_mul_left c (a_le_t_minus_invR_times_J_with_Q.trans h1)]

set_option maxHeartbeats 1000000 in
lemma threshold_time (H : inductive_step_propagation x c c₂ C) (H' : section_data x C C') (E : flatness_parameters_condition V period_domain_seminorm_axiom_bundle x C T h i₀ i₁ v₀ K n)
    (c1 : 1 ≤ c) (cast_to_complex : c ≤ x) (xC : x ≤ C) (c_lower_bound : 1 ≤ c₂) {r μ l w₀ Λ κ k₀ W₀ v₁ : ℕ} (height_zero_real : 0 < r)
    (mu_is_nonzero : 0 < μ) (hX : (4 * linear_bound_coefficient C + 2) * μ ≤ x ^ r) (hl : Nat.log 2 T + 3 ≤ l) (hn : n ∣ w₀)
    (hw₀ : C' * (7 * T) ^ 5 ≤ w₀) (hT₀ : T ≤ w₀) (hΛ : theta_log_map (x ^ l * w₀ * (x ^ r * (linear_bound_coefficient C * T))) ≤ Λ)
    (hκ : κ * μ ≤ k₀) (h_kappa_ge_one : n ≤ κ) (h_softplus_cont_diff : r * C + 1 ≤ κ)
    (h_nu_bound : nu_bound_definition C μ * (4 * (x ^ l * w₀) * c₂ ^ r) ≤ 2 ^ κ) (hW₁ : 2 ^ (T / 2 + C) ≤ W₀)
    (hW₂ : 2 ^ (T / 2 + C') ≤ W₀) (hv₁ : (C' + 1) * v₀ ≤ v₁) :
    iterate_bound_arithmetic V period_domain_seminorm_axiom_bundle T h i₀ i₁ K (linear_bound_coefficient C) μ (3 * r) (32 * (2 * linear_bound_coefficient C + 1) * c ^ r) (3 * r + 3 * l)
      ((r * C + 2 + 2 * C' * l + 3 * 10 ^ 8) * Λ * (8 * nu_bound_definition C μ * x ^ r * linear_bound_coefficient C)) k₀ W₀ v₁ := by
  intro i W k hi hk h_length_bound_4 hW boolean_component_weight hD
  have n0 := E.2.2.2.1
  have K0 := E.2.2.2.2.2.1
  have cast_expansion_eq := E.2.2.1
  have x0 : 0 < x := by omega
  have main_hypothesis_bundle_derivations_valuations_frobenius := Nat.pow_le_pow_left cast_to_complex r
  have pow_pos_c_r : 0 < c ^ r := pow_pos (by omega) r
  have bounded_height_and_index : 0 < c₂ ^ r := pow_pos (by omega) r
  have h_coeff_ge : 60 ≤ linear_bound_coefficient C := by unfold linear_bound_coefficient; omega
  have h_lambda_2 : 0 < Λ := (aux_function_lower_bound _).trans hΛ
  obtain ⟨k', hk'⟩ : ∃ k', k / μ = k' := ⟨_, rfl⟩
  rw [hk']
  have mem_support_sum : μ * k' ≤ k := hk' ▸ Nat.mul_div_le k μ
  have transfer_prop_a : k < μ * (k' + 1) := hk' ▸ Nat.lt_mul_div_succ k mu_is_nonzero
  have h_kappa_trans : κ ≤ k' := hk' ▸ (Nat.le_div_iff_mul_le mu_is_nonzero).2 (by omega)
  have degree_le_x : k' ≤ k := hk' ▸ Nat.div_le_self k μ
  have kappa_injective : 0 < k' := by omega
  have hμ1 : μ ≤ μ * k' := Nat.le_mul_of_pos_right μ kappa_injective
  obtain ⟨L1, L2, pade_approximation_main⟩ := linear_bound_with_coefficient_C (C := C) (X := x ^ r) mu_is_nonzero kappa_injective mem_support_sum (by linarith) hX
  obtain ⟨w, norm_sq_bound_5, h_four_le_b_pow, h_cont_diff_8, h_nk_plus_k_bound, hwc⟩ :=
    exists_w_divisibility_bound (C := C) (r := r) n0 (by omega : n ≤ k') (by omega)
  set L := nu_bound_definition C μ with hL
  have h_zero_smul : 0 < L := by rw [hL]; unfold nu_bound_definition; omega
  have h_beta_3 : 0 < x ^ l * w₀ := by have := Nat.le_mul_of_pos_left w₀ (pow_pos x0 l); omega
  obtain ⟨B, G, e_base_sequence, germ_at_zero, h_log_le_3, gamma_in_basis, hG, wronskian_valuation_bounds, term_vzvylp⟩ := bounded_fiber_partition (γ := 4 * (x ^ l * w₀) * c₂ ^ r)
    (L := L) (Nat.mul_pos (by omega) bounded_height_and_index) h_zero_smul (h_nu_bound.trans (Nat.pow_le_pow_right (by norm_num) h_kappa_trans)) degree_le_x
  obtain ⟨R, hR⟩ : ∃ R, 8 * L * x ^ r * linear_bound_coefficient C * atom_2 W k = R := ⟨_, rfl⟩
  rw [mul_assoc _ (8 * L * x ^ r * linear_bound_coefficient C), hR] at hD ⊢
  have cardinality_bound_9 : k + 1 ≤ L * k' := by have := Nat.mul_le_mul_right k h_coeff_ge; omega
  have h_w_mem_t : w ≤ linear_bound_coefficient C * T := by have := Nat.mul_le_mul_left (linear_bound_coefficient C) (degree_le_x.trans h_length_bound_4); omega
  have hv₀ : (C' + 1) * v₀ ≤ atom_2 W k := hv₁.trans boolean_component_weight
  have hvol : atom_2 W k ≤ W * (L * w) * (G * (4 * (x ^ l * w₀) * c₂ ^ r * B)) := by
    have := Nat.mul_le_mul_left W (Nat.mul_le_mul (cardinality_bound_9.trans (Nat.mul_le_mul_left L h_nk_plus_k_bound))
      (show 2 ^ (2 * k) ≤ G * (4 * (x ^ l * w₀) * c₂ ^ r * B) by omega))
    unfold atom_2; linarith
  have many_hyp_implies : W * L * (G * (4 * (x ^ l * w₀) * c₂ ^ r * B)) * (x ^ r * w) ≤ R := by
    have := Nat.mul_le_mul_left (linear_bound_coefficient C) (show k' ≤ k + 1 by omega)
    have := Nat.mul_le_mul_left (W * L * x ^ r)
      (Nat.mul_le_mul (show w ≤ linear_bound_coefficient C * (k + 1) by omega) term_vzvylp)
    rw [← hR]; unfold atom_2; linarith
  have pfaffian_as_determinant_of_submatrix : x ^ r * w + 4 * k' + (2 * k + 3) ≤ 2 * (x ^ r * w) := by
    have := Nat.mul_le_mul_left (x ^ r) h_nk_plus_k_bound; have := Nat.mul_le_mul_right k h_coeff_ge; omega
  have one_point_weighted_sum_probabilistic_independence_bounds : c₂ ^ r * G * (2 * B) ≤ 4 * 2 ^ (2 * k) := by
    linarith [Nat.mul_le_mul_left (c₂ ^ r * G * B) (show 1 ≤ x ^ l * w₀ by omega)]
  have z_sub_x_ne_zero : 2 ^ (2 * k + 3) = 8 * 2 ^ (2 * k) := by rw [pow_add]; ring
  have card_prod_le_nb := Nat.le_mul_of_pos_right (r * C + 2 + 2 * C' * l + 3 * 10 ^ 8) h_lambda_2
  have hXC : C ≤ (r * C + 2 + 2 * C' * l + 3 * 10 ^ 8) * Λ := by
    have := Nat.le_mul_of_pos_left C height_zero_real; omega
  have h_ineq_bound_2 : 2 * C' ≤ (r * C + 2 + 2 * C' * l + 3 * 10 ^ 8) * Λ := by
    have := Nat.le_mul_of_pos_right (2 * C') (show 0 < l by omega); omega
  have h_proportionality := Nat.mul_le_mul_right v₀ (show C' ≤ C' + 1 by omega)
  have hxv := Nat.le_mul_of_pos_left (W * (L * w) * (G * (4 * (x ^ l * w₀) * c₂ ^ r * B)))
    (pow_pos x0 r)
  have prop_preserved_equiv := Nat.mul_le_mul_left (8 * (W * L * linear_bound_coefficient C * 2 ^ (2 * k)))
    (Nat.mul_le_mul main_hypothesis_bundle_derivations_valuations_frobenius (show k' ≤ k + 1 by omega))
  have h_derived_series_le := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 2 * k' ≤ 4 * k' by omega)
  have h_bound_51 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 2 * k + 3 ≤ 3 * T by omega)
  have hsA := Nat.mul_le_mul_left (10 ^ 8 * W * (c₂ ^ r * G * (2 * B) * (x ^ l * w₀)))
    (Nat.mul_le_mul (show L + 1 ≤ 2 * L by omega) pfaffian_as_determinant_of_submatrix)
  have h_succ_le_pow_two := Nat.mul_le_mul_left (10 * L * W * (c₂ ^ r * G * (2 * B) * (x ^ l * w₀))) pfaffian_as_determinant_of_submatrix
  have e1 : c ^ r * (W * L * G) * 2 ^ (2 * k') * (k' + 1) =
      8 * 2 ^ (2 * k) * (c ^ r * W * L * (k' + 1)) := by rw [← hG]; ring
  have e2 : c ^ r * (W * L * G) * 2 ^ (2 * k') * (linear_bound_coefficient C * k') =
      8 * 2 ^ (2 * k) * (c ^ r * W * L * (linear_bound_coefficient C * k')) := by rw [← hG]; ring
  have hle (q : box_parameter) : q.Le q := ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
  refine ⟨c ^ r * (W * L * G), ?_, ?_, ?_, fun p hp bounded_strip_region => ?_⟩
  · linarith [Nat.le_mul_of_pos_left (W * L * G) pow_pos_c_r,
      Nat.le_mul_of_pos_right W (Nat.mul_pos h_zero_smul germ_at_zero)]
  · have := Nat.le_mul_of_pos_left (L * (k' + 1)) pow_pos_c_r
    have := Nat.mul_le_mul_left L (show k' ≤ k' + 1 by omega)
    have := Nat.mul_le_mul_left (W * 2 ^ (2 * k))
      (show k + 1 ≤ 8 * (c ^ r * (L * (k' + 1))) by omega)
    unfold atom_2; rw [e1]; linarith
  · have := Nat.mul_le_mul_left (16 * c ^ r * (W * 2 ^ (2 * k))) pade_approximation_main
    unfold atom_2; rw [e1]; linarith
  have S := iterate_step_with_explicit_bounds H E c1 cast_to_complex xC c_lower_bound (U := W * L * G) (N := 2 * (2 * B * (x ^ l * w₀))) norm_sq_bound_5 h_four_le_b_pow
    h_cont_diff_8 hwc hi (by omega) (by linarith)
    (by linarith [Nat.le_mul_of_pos_right W (Nat.mul_pos h_zero_smul germ_at_zero)])
    (by linarith [Nat.mul_le_mul e_base_sequence (hT₀.trans (Nat.le_mul_of_pos_left w₀ (pow_pos x0 l)))])
    (by have := Nat.le_mul_of_pos_left v₀ (Nat.succ_pos C'); linarith)
    (by linarith) (by rw [e2, ← hR]; unfold atom_2; linarith)
    ((Nat.mul_le_mul_right R hXC).trans hD)
    ((rank_monotone_in_naturals ((Nat.mul_le_mul_left _ h_w_mem_t).trans (Nat.le_mul_of_pos_left _ h_beta_3))).trans hΛ) bounded_strip_region
  have shift_le_out := iterate_step_log_bound H' E (i := i + (p.term_soudpy + 3 * r)) (W := W * L)
    (N := 2 * (c₂ ^ r * G * (2 * B)))
    (τ := 2 * k + 3) (w := w₀ * (x ^ r * w)) (R := R) (by omega) (by omega) hl (by positivity)
    (by omega) (by omega) x0 (hn.mul_right _)
    (hw₀.trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos (pow_pos x0 r) (by omega))))
    (hW₂.trans (hW.trans (Nat.le_mul_of_pos_right W h_zero_smul))) (by linarith) (by linarith)
    (le_trans (le_of_eq (by ring)) ((Nat.mul_le_mul_right R h_ineq_bound_2).trans hD))
    ((rank_monotone_in_naturals ((mul_assoc _ _ _).symm.le.trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h_w_mem_t)))).trans hΛ)
  have Rx := compose_predicates (G := c₂ ^ r * G) (β := x ^ l * w₀) (L := L) (B := B) (n := 2 * B) (d := k')
    (τ₁ := 4 * k') (τ₂ := 2 * k + 3) (s := 2 * 10 ^ 8 * R) (a := 10 * R) (b := x ^ r * w)
    (b' := linear_bound_coefficient C * k) (N := 2 ^ (2 * k)) (W := W) (p := p + make_tuple K (3 * r) ((r * C + 2) * Λ * R))
    (q := make_tuple K (3 * l) (2 * C' * l * Λ * R)) (Nat.mul_pos bounded_height_and_index germ_at_zero) h_beta_3 e_base_sequence (by linarith) L1
    (L2.trans (Nat.mul_le_mul_left _ h_nk_plus_k_bound)) (by omega)
    (by linarith [Nat.mul_le_mul_left (4 * B * (x ^ l * w₀)) bounded_height_and_index, Nat.zero_le (B * (x ^ l * w₀))])
    (one_point_weighted_sum_probabilistic_independence_bounds.trans (by rw [z_sub_x_ne_zero]; omega))
    (by linarith) (by linarith)
    (polynomial_growth_bound_matrix_dominated_growth.mono S (hle _) (flat_subinterval_iterative_descent_bounds E.1 hi (by simp only [add_2_x, make_tuple]; omega))
      (le_of_eq (by ring)) le_rfl le_rfl le_rfl)
    (polynomial_growth_bound_matrix_dominated_growth.mono shift_le_out (hle _) (flat_subinterval_iterative_descent_bounds E.1 (by simp only [add_2_x, make_tuple]; omega)
      (by simp only [add_2_x, make_tuple]; omega))
      le_rfl (le_of_eq (by ring)) le_rfl (mul_assoc _ _ _).le)
    (flat_subinterval_iterative_descent_bounds E.1 hi (by simp only [add_2_x, make_tuple]; omega))
  refine box_combined_bound.mono Rx ?_ (flat_subinterval_iterative_descent_bounds E.1 hi (by simp only [add_2_x, make_tuple]; omega)) le_rfl le_rfl le_rfl
  have := Nat.le_mul_of_pos_left R (Nat.mul_pos K0 h_lambda_2)
  simp only [box_parameter.Le, add_2_x, cm_add, s_add, alpha_add, capital_S_add, make_tuple]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith [Nat.zero_le (Λ * R)]

end iterative_descent_bounds
end
end entropy_decomposition_determinant.circuit_complexity_encoding
