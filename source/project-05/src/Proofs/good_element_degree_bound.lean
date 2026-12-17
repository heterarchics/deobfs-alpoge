module
public import Proofs.local_galois_implications
public import Proofs.conjugate_norm_bounds

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_implications.Loc
open Polynomial bounded_height_framework.height_bound_implications.Core conjugate_norm_degree_bounds

def degree_bound_formula_local_embedding_approximation (δ k₂ c : ℕ) : ℕ := 40 * (c + 2) * (δ + 1) ^ 2 + 4 * k₂ + 8

section
variable {L η ζ A : Type} {E : ζ → Type} [Field L] [NumberField L] [Fintype η] [Fintype ζ] [Fintype A]
  [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] {𝒞 : local_data_structure_local_embedding_approximation_2 ℚ η ζ} (S : 𝒞.specialization_data_local_embedding_approximation (algebraMap ℚ L) A E) (a₀ : A)
  (τ : L →+* ℂ)

def local_data_structure_local_embedding_approximation_2.specialization_data_local_embedding_approximation.is_good_element_local_embedding_approximation (a : A) : Prop := τ (S.Θ a) = τ (S.Θ a₀) ∨ τ (S.Θ a) = starRingEnd ℂ (τ (S.Θ a₀))

def local_data_structure_local_embedding_approximation_2.specialization_data_local_embedding_approximation.is_good_section_local_embedding_approximation (i : ζ) (σ : E i) : Prop :=
  τ (S.ρ i σ) = τ (S.ρ i (S.s i a₀)) ∨ τ (S.ρ i σ) = starRingEnd ℂ (τ (S.ρ i (S.s i a₀)))

theorem local_data_structure_local_embedding_approximation_2.specialization_data_local_embedding_approximation.good_element_implies_good_section {a : A} (ha : S.is_good_element_local_embedding_approximation a₀ τ a) (i : ζ) : S.is_good_section_local_embedding_approximation a₀ τ i (S.s i a) := by
  have h1 := S.sc_nnreal i a
  have h2 := S.sc_nnreal i a₀
  rw [← aeval_def] at h1 h2
  unfold local_data_structure_local_embedding_approximation_2.specialization_data_local_embedding_approximation.is_good_section_local_embedding_approximation
  rw [← h1, ← h2]
  exact aeval_preserves_conjugate_pair τ _ ha

theorem local_data_structure_local_embedding_approximation_2.specialization_data_local_embedding_approximation.main_auxiliary_bound {δ k₁ k₂ c : ℕ} {B h NE : ℝ} (hB : 0 ≤ B) (hh : 0 ≤ h)
    (hA : Fintype.card A ≤ δ) (hE : ∀ i, Fintype.card (E i) ≤ δ) (hc : Fintype.card η + Fintype.card ζ ≤ c)
    (hD : 𝒞.D ≠ 0) (cone_hypothesis : 2 * B + 2 * δ + 2 ≤ NE)
    (hbe : ∀ a, ‖τ (aeval (S.Θ a) 𝒞.be / (𝒞.D : L))‖ ≤ Real.exp B)
    (hy : ∀ j a, ‖τ (aeval (S.Θ a) (𝒞.y j) / (𝒞.D : L))‖ ≤ Real.exp B)
    (hz : ∀ i σ, ‖τ (aeval (S.ρ i σ) (𝒞.off_diagonal_block i) / (𝒞.D : L))‖ ≤ Real.exp B)
    (hy0 : ∀ j, ‖τ (aeval (S.Θ a₀) (𝒞.y j) / (𝒞.D : L))‖ ≤ Real.exp h)
    (norm_nonneg_z : ∀ i, ‖τ (aeval (S.ρ i (S.s i a₀)) (𝒞.off_diagonal_block i) / (𝒞.D : L))‖ ≤ Real.exp h)
    {θ e' : ζ → ℚ[X]} {e : ℚ[X]} {β : ℚ}
    (hβ : ‖τ (aeval (S.Θ a₀) 𝒞.be / (𝒞.D : L))‖ ≤ β)
    (h_card_le_iterate_2 : Real.exp (-B) ≤ ‖τ (aeval (S.Θ a₀) 𝒞.be / (𝒞.D : L))‖)
    (h_log_height_bound_3 : ∀ i σ, ‖τ (aeval (S.ρ i σ) (θ i))‖ ≤ δ + 1)
    (h_tau_separated : ∀ i σ σ', σ ≠ σ' → 1 / 3 ≤ ‖τ (aeval (S.ρ i σ) (θ i)) - τ (aeval (S.ρ i σ') (θ i))‖)
    (h_exp_lower_bound_2 : ∀ i σ, Real.exp (-B - 2) ≤ ‖τ (aeval (S.ρ i σ) (e' i))‖)
    (h_tau_bound_4 : ∀ i σ, ‖τ (aeval (S.ρ i σ) (e' i))‖ ≤ 2)
    (h_norm_lower_bound : ∀ i σ, S.is_good_section_local_embedding_approximation a₀ τ i σ → 1 / 2 ≤ ‖τ (aeval (S.ρ i σ) (e' i))‖)
    (h_bad_section_bound : ∀ i σ, ¬ S.is_good_section_local_embedding_approximation a₀ τ i σ → ‖τ (aeval (S.ρ i σ) (e' i))‖ ≤ Real.exp (-B))
    (h_norm_bound_3 : ∀ a, S.is_good_element_local_embedding_approximation a₀ τ a → ‖τ (aeval (S.Θ a) e)‖ ≤ 2)
    (term_nyeocg : ∀ a, ¬ S.is_good_element_local_embedding_approximation a₀ τ a → ‖τ (aeval (S.Θ a) e)‖ ≤ Real.exp (-NE))
    (hsum : 1 / 2 ≤ ‖τ (∑ a, aeval (S.Θ a) e ^ k₂)‖)
    (T : local_data_structure_local_embedding_approximation_3 L η ζ A E) (hT : (S.local_data_update θ e' e 1 β).tendsto_cubic_bound T) (intro_hypothesis : T.valid_encoding_structure_conditional_midpoint_protocol k₁ k₂) :
    ∀ t ∈ T.triple_from_pair, ‖τ t‖ ≤ (2 * ((δ : ℝ) + 1) * Real.exp (h + 2 * δ + 3)) ^ ((3 * c + 5) * (δ + 1)) := by
  obtain ⟨hs, hvp, beta_in_t, hi, ha⟩ := hT
  dsimp only [local_data_structure_local_embedding_approximation_2.specialization_data_local_embedding_approximation.local_data_update, local_data_structure_local_embedding_approximation_2.local_data_update] at hs hvp beta_in_t hi ha
  rw [map_one] at hvp
  obtain ⟨h_exists_7, h_component_3, third_component_2⟩ := intro_hypothesis
  have hD' : (𝒞.D : L) ≠ 0 := by exact_mod_cast hD
  have h_t_choice : algebraMap ℚ L 𝒞.D = (𝒞.D : L) := eq_ratCast _ _
  have h_coefficient_eq_2 : ∀ i σ, T.sc_nnreal i σ = aeval (S.ρ i σ) (θ i) := fun i σ => by rw [(hi i σ).1, aeval_def]
  have h_ep_aeval : ∀ i σ, T.ep' i σ = aeval (S.ρ i σ) (e' i) := fun i σ => by rw [(hi i σ).2.1, aeval_def]
  have hypothesis_z : ∀ i σ, T.z i σ = aeval (S.ρ i σ) (𝒞.off_diagonal_block i) / (𝒞.D : L) := fun i σ => by
    rw [eq_div_iff hD', mul_comm, ← h_t_choice, (hi i σ).2.2, aeval_def]
  have h_poly_range_eq_aeval : ∀ a, T.case_2 a = aeval (S.Θ a) e := fun a => by rw [(ha a).1, aeval_def]
  have h_be_aeval_formula : ∀ a, T.be a = aeval (S.Θ a) 𝒞.be / (𝒞.D : L) := fun a => by
    rw [eq_div_iff hD', mul_comm, ← h_t_choice, (ha a).2.1, aeval_def]
  have hyT : ∀ j a, T.y j a = aeval (S.Θ a) (𝒞.y j) / (𝒞.D : L) := fun j a => by
    rw [eq_div_iff hD', mul_comm, ← h_t_choice, (ha a).2.2 j, aeval_def]
  have h_delta_nonneg : (0 : ℝ) ≤ δ := Nat.cast_nonneg δ
  have h3 : (1 : ℝ) ≤ 3 ^ δ := one_le_pow₀ (by norm_num)
  have h_prop_factorization : (3 : ℝ) ^ δ ≤ Real.exp (2 * δ) := three_pow_le_exp_2n δ
  have delta_cubed_bound : (δ : ℝ) + 1 ≤ 3 ^ δ := n_plus_one_le_three_pow_n δ
  have span_eps_eq_span_h : 1 ≤ Real.exp h := Real.one_le_exp hh
  have hb_applied : 1 ≤ Real.exp B := Real.one_le_exp hB
  have h_ratio_bound_3 : (4 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
  have h_lin_form_bound : Real.exp B * Real.exp (-B) = 1 := by rw [← Real.exp_add]; simp
  have cons_le_sum_pairs : 0 < ‖τ (aeval (S.Θ a₀) 𝒞.be / (𝒞.D : L))‖ := (Real.exp_pos _).trans_le h_card_le_iterate_2
  have prime_factor_result : (0 : ℝ) < β := cons_le_sum_pairs.trans_le hβ
  have hg' : ∀ i σ, (1 / 3 : ℝ) ^ δ ≤ ‖τ (T.g' i σ)‖ := by
    intro i σ
    unfold local_data_structure_local_embedding_approximation_3.g'
    rw [map_prod, norm_prod]
    calc (1 / 3 : ℝ) ^ δ ≤ (1 / 3) ^ (Finset.univ.erase σ).card :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num)
            ((Finset.card_erase_le).trans (by rw [Finset.card_univ]; exact hE i))
      _ = ∏ h_perm_sum ∈ Finset.univ.erase σ, (1 / 3 : ℝ) := (Finset.prod_const _).symm
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun σ' hσ' => by
          rw [map_sub, h_coefficient_eq_2, h_coefficient_eq_2]; exact h_tau_separated i σ σ' (Finset.ne_of_mem_erase hσ').symm
  have h_v_pos : (0 : ℝ) < (1 / 3) ^ δ := by positivity
  have inv_pow_rewrite : 1 / (1 / 3 : ℝ) ^ δ = 3 ^ δ := by rw [one_div_pow, one_div_one_div]
  have hia : ∀ i a, ‖τ (T.ia i a)‖ ≤ 3 ^ δ := fun i a => by
    rw [← inv_pow_rewrite]; exact inverse_norm_bound τ h_v_pos (by rw [(h_exists_7 i a).1, hvp]) (hg' i (T.s i a))
  have hib : ∀ i a, ‖τ (T.ib i a)‖ ≤ 3 ^ δ * Real.exp (B + 2) := by
    intro i a
    have ideal_restriction_norm_bound : Real.exp (-B - 2) * (1 / 3) ^ δ ≤ ‖τ (T.ep' i (T.s i a) * T.g' i (T.s i a))‖ := by
      rw [map_mul, norm_mul, h_ep_aeval]
      exact mul_le_mul (h_exp_lower_bound_2 _ _) (hg' _ _) h_v_pos.le (norm_nonneg _)
    refine (inverse_norm_bound τ (by positivity) (by rw [(h_exists_7 i a).2, hvp]) ideal_restriction_norm_bound).trans (le_of_eq ?_)
    rw [show -B - 2 = -(B + 2) by ring, Real.exp_neg, one_div_pow]
    field_simp <;> ring
  have h_norm_bound_22 : ∀ i a, S.is_good_element_local_embedding_approximation a₀ τ a → ‖τ (T.ib i a)‖ ≤ 2 * 3 ^ δ := by
    intro i a hb
    have ideal_restriction_norm_bound : 1 / 2 * (1 / 3) ^ δ ≤ ‖τ (T.ep' i (T.s i a) * T.g' i (T.s i a))‖ := by
      rw [map_mul, norm_mul, h_ep_aeval, hs]
      exact mul_le_mul (h_norm_lower_bound _ _ (S.good_element_implies_good_section a₀ τ hb i)) (by rw [← hs]; exact hg' _ _) h_v_pos.le
        (norm_nonneg _)
    refine (inverse_norm_bound τ (by positivity) (by rw [(h_exists_7 i a).2, hvp]) ideal_restriction_norm_bound).trans (le_of_eq ?_)
    rw [one_div_pow]
    field_simp <;> ring
  have norm_sq_le_bound : ‖τ T.fin_function_fin_equiv_combinatorics‖ ≤ 2 := by
    have h := inverse_norm_bound τ (by norm_num : (0 : ℝ) < 1 / 2) (by rw [third_component_2, hvp])
      (by simp only [h_poly_range_eq_aeval]; exact hsum)
    norm_num at h; exact h
  have h_tau_fixed_2 : ‖τ T.β‖ = β := by
    rw [beta_in_t, eq_ratCast, map_ratCast, ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_of_nonneg prime_factor_result.le]
  have q_le_u : ∀ a, ‖τ (T.rational_units_to_U_map a)‖ * β = ‖τ (T.be a)‖ := by
    intro a
    have h := congrArg (fun x => ‖τ x‖) (h_component_3 a)
    simp only [hvp, one_pow, mul_one, map_mul, norm_mul, h_tau_fixed_2] at h
    exact h
  have norm_tau_bound : ∀ a, ‖τ (T.rational_units_to_U_map a)‖ ≤ Real.exp (2 * B) := by
    intro a
    have h1 := q_le_u a
    rw [h_be_aeval_formula] at h1
    have h2 := hbe a
    have zero_character_bounded_denominator := norm_nonneg (τ (T.rational_units_to_U_map a))
    have : ‖τ (T.rational_units_to_U_map a)‖ * Real.exp (-B) ≤ Real.exp B :=
      (mul_le_mul_of_nonneg_left (h_card_le_iterate_2.trans hβ) zero_character_bounded_denominator).trans (h1.le.trans h2)
    rw [show 2 * B = B + B by ring, Real.exp_add]
    calc ‖τ (T.rational_units_to_U_map a)‖ = ‖τ (T.rational_units_to_U_map a)‖ * Real.exp (-B) * Real.exp B := by
          rw [mul_assoc, mul_comm (Real.exp (-B)), h_lin_form_bound, mul_one]
      _ ≤ Real.exp B * Real.exp B := mul_le_mul_of_nonneg_right this (Real.exp_pos B).le
  have h_norm_bound_18 : ∀ a, S.is_good_element_local_embedding_approximation a₀ τ a → ‖τ (T.rational_units_to_U_map a)‖ ≤ 1 := by
    intro a hb
    have h1 := q_le_u a
    rw [h_be_aeval_formula, norm_aeval_quotient_conjugate_invariant τ _ _ hb] at h1
    exact le_of_mul_le_mul_right (by linarith : ‖τ (T.rational_units_to_U_map a)‖ * β ≤ 1 * β) prime_factor_result
  set G := Real.exp (h + 2 * δ + 3) with hG
  have const_fn_bound : G = Real.exp h * Real.exp (2 * δ) * Real.exp 3 := by rw [hG, ← Real.exp_add, ← Real.exp_add]
  have implies_euclidean_plane : 1 ≤ Real.exp (2 * δ) := Real.one_le_exp (by positivity)
  have wronskian_valuation_bounds_2 : 4 * 3 ^ δ * Real.exp h ≤ G := by
    rw [const_fn_bound]
    have h_t_pow : 4 * 3 ^ δ ≤ Real.exp 3 * Real.exp (2 * δ) := mul_le_mul h_ratio_bound_3 h_prop_factorization (by positivity) (by positivity)
    calc 4 * 3 ^ δ * Real.exp h ≤ Real.exp 3 * Real.exp (2 * δ) * Real.exp h :=
          mul_le_mul_of_nonneg_right h_t_pow (Real.exp_pos h).le
      _ = Real.exp h * Real.exp (2 * δ) * Real.exp 3 := by ring
  have field_descent_to_valuation : (3 : ℝ) ^ δ ≤ G := by
    have : (3 : ℝ) ^ δ * 1 ≤ 3 ^ δ * (4 * Real.exp h) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have term_rpkfem : 2 * Real.exp h ≤ G := by
    have : 2 * Real.exp h ≤ 4 * 3 ^ δ * Real.exp h := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos h).le
    linarith
  have g_ge_two : (2 : ℝ) ≤ G := by linarith
  have h_eval_pair : ∀ j a, ‖τ (T.indexed_scalar_family j a)‖ ≤ G := by
    intro j a
    obtain ⟨w, hw, hw'⟩ := T.term_factorization_local_embedding_approximation j a
    rw [hw, map_mul, norm_mul, h_poly_range_eq_aeval]
    by_cases hb : S.is_good_element_local_embedding_approximation a₀ τ a
    · have h_one_le_pow : 2 * 3 ^ δ ≤ 2 * 3 ^ δ * Real.exp h := le_mul_of_one_le_right (by positivity) span_eps_eq_span_h
      have h_product_nonneg_4 : Real.exp h ≤ 2 * 3 ^ δ * Real.exp h :=
        le_mul_of_one_le_left (Real.exp_pos h).le (by linarith)
      have hwb : ‖τ w‖ ≤ 2 * 3 ^ δ * Real.exp h := by
        rcases hw' with rfl | rfl | rfl | ⟨l, rfl⟩ | ⟨i, rfl | rfl | rfl⟩
        · rw [map_one, norm_one]; linarith
        · rw [hvp, map_one, norm_one]; linarith
        · linarith [h_norm_bound_18 a hb]
        · rw [hyT, norm_aeval_quotient_conjugate_invariant τ _ _ hb]; linarith [hy0 l]
        · rw [h_coefficient_eq_2]; linarith [h_log_height_bound_3 i (T.s i a)]
        · linarith [hia i a]
        · linarith [h_norm_bound_22 i a hb]
      have he := h_norm_bound_3 a hb
      calc ‖τ (aeval (S.Θ a) e)‖ * ‖τ w‖ ≤ 2 * (2 * 3 ^ δ * Real.exp h) :=
            mul_le_mul he hwb (norm_nonneg _) (by norm_num)
        _ ≤ G := by linarith
    · have hwb : ‖τ w‖ ≤ 3 ^ δ * Real.exp (2 * B + 2) := by
        have hx : Real.exp B ≤ Real.exp (2 * B + 2) := Real.exp_le_exp.mpr (by linarith)
        have hx2 : Real.exp (2 * B) ≤ Real.exp (2 * B + 2) := Real.exp_le_exp.mpr (by linarith)
        have hx3 : Real.exp (B + 2) ≤ Real.exp (2 * B + 2) := Real.exp_le_exp.mpr (by linarith)
        have hx1 : 1 ≤ Real.exp (2 * B + 2) := Real.one_le_exp (by linarith)
        have hK1 : (3 : ℝ) ^ δ ≤ 3 ^ δ * Real.exp (2 * B + 2) := le_mul_of_one_le_right (by positivity) hx1
        have hKx : Real.exp (2 * B + 2) ≤ 3 ^ δ * Real.exp (2 * B + 2) :=
          le_mul_of_one_le_left (Real.exp_pos _).le h3
        have log_approx_bound : 3 ^ δ * Real.exp (B + 2) ≤ 3 ^ δ * Real.exp (2 * B + 2) :=
          mul_le_mul_of_nonneg_left hx3 (by positivity)
        rcases hw' with rfl | rfl | rfl | ⟨l, rfl⟩ | ⟨i, rfl | rfl | rfl⟩
        · rw [map_one, norm_one]; linarith
        · rw [hvp, map_one, norm_one]; linarith
        · linarith [norm_tau_bound a]
        · rw [hyT]; linarith [hy l a]
        · rw [h_coefficient_eq_2]; linarith [h_log_height_bound_3 i (T.s i a)]
        · linarith [hia i a]
        · linarith [hib i a]
      have he := term_nyeocg a hb
      have aeval_homogeneous_scaling_span_integrality_transcendence : Real.exp (-NE) * (3 ^ δ * Real.exp (2 * B + 2)) ≤ 1 := by
        calc Real.exp (-NE) * (3 ^ δ * Real.exp (2 * B + 2))
            ≤ Real.exp (-NE) * (Real.exp (2 * δ) * Real.exp (2 * B + 2)) := by gcongr
          _ = Real.exp (-NE + 2 * δ + (2 * B + 2)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          _ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      calc ‖τ (aeval (S.Θ a) e)‖ * ‖τ w‖ ≤ Real.exp (-NE) * (3 ^ δ * Real.exp (2 * B + 2)) :=
            mul_le_mul he hwb (norm_nonneg _) (by positivity)
        _ ≤ G := aeval_homogeneous_scaling_span_integrality_transcendence.trans (by linarith)
  have h_coeff_bound_4 : ∀ i σ, ‖τ (T.sc_nnreal i σ)‖ ≤ G := fun i σ => by rw [h_coefficient_eq_2]; linarith [h_log_height_bound_3 i σ]
  have ep_norm_bound : ∀ i σ, ‖τ (T.ep' i σ)‖ ≤ G := fun i σ => by rw [h_ep_aeval]; linarith [h_tau_bound_4 i σ]
  have h_norm_bound_10 : ∀ i σ, ‖τ (T.ep' i σ * T.z i σ)‖ ≤ G := by
    intro i σ
    rw [map_mul, norm_mul, h_ep_aeval, hypothesis_z]
    by_cases hb : S.is_good_section_local_embedding_approximation a₀ τ i σ
    · rw [norm_aeval_quotient_conjugate_invariant τ _ _ hb]
      calc _ ≤ 2 * Real.exp h := mul_le_mul (h_tau_bound_4 i σ) (norm_nonneg_z i) (norm_nonneg _) (by norm_num)
        _ ≤ G := term_rpkfem
    · calc _ ≤ Real.exp (-B) * Real.exp B := mul_le_mul (h_bad_section_bound i σ hb) (hz i σ) (norm_nonneg _) (by positivity)
        _ ≤ G := by rw [mul_comm, h_lin_form_bound]; linarith
  have tau_norm_bound : ‖τ T.fin_function_fin_equiv_combinatorics‖ ≤ G := by linarith
  exact T.term_norm_upper_bound τ δ c G (by linarith) hA hE hc h_eval_pair h_coeff_bound_4 ep_norm_bound h_norm_bound_10 tau_norm_bound

end

namespace conjugate_norm_degree_bounds

theorem degree_bound_lower_conjugate_norm_degree_bounds (δ k₂ c : ℕ) : (38 * δ + 4 * k₂ + 8 : ℝ) ≤ degree_bound_formula_local_embedding_approximation δ k₂ c := by
  unfold degree_bound_formula_local_embedding_approximation
  push_cast
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hd : (0 : ℝ) ≤ δ := Nat.cast_nonneg δ
  nlinarith [mul_nonneg hc (mul_nonneg hd hd), mul_nonneg hc hd, mul_nonneg hd hd]

theorem auxiliary_linear_bound_conjugate_norm_degree_bounds {δ k₂ c : ℕ} {B X n : ℝ} (hB : 0 ≤ B) (hX : X ≤ 2 * B + 2 * δ + 2 * k₂ + 2)
    (quadratic_form_real_part_nonnegativity : 0 ≤ n) (hn : n ≤ δ) : 2 * (X + 6 * n * (B + 2)) ≤ degree_bound_formula_local_embedding_approximation δ k₂ c * (B + 1) := by
  have hC := degree_bound_lower_conjugate_norm_degree_bounds δ k₂ c
  have h1 : n * B ≤ δ * B := mul_le_mul_of_nonneg_right hn hB
  have h2 : (38 * δ + 4 * k₂ + 8 : ℝ) * (B + 1) ≤ degree_bound_formula_local_embedding_approximation δ k₂ c * (B + 1) :=
    mul_le_mul_of_nonneg_right hC (by linarith)
  have hd : (0 : ℝ) ≤ δ := Nat.cast_nonneg δ
  have hk : (0 : ℝ) ≤ k₂ := Nat.cast_nonneg k₂
  nlinarith [mul_nonneg hd hB, mul_nonneg hk hB]

theorem exponential_bound_via_degree (δ k₂ c : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    (2 * ((δ : ℝ) + 1) * Real.exp (h + 2 * δ + 3)) ^ ((3 * c + 5) * (δ + 1)) ≤
      Real.exp (degree_bound_formula_local_embedding_approximation δ k₂ c * (h + 1)) := by
  have hd : (0 : ℝ) ≤ δ := Nat.cast_nonneg δ
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hk : (0 : ℝ) ≤ k₂ := Nat.cast_nonneg k₂
  have h2 : 2 * ((δ : ℝ) + 1) ≤ Real.exp (δ + 1) := by
    have h1 := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1) δ
    norm_num at h1
    have := two_pow_le_exp_power_of_two_bounds (δ + 1)
    push_cast at this
    rw [pow_succ] at this
    linarith
  have hbase : 2 * ((δ : ℝ) + 1) * Real.exp (h + 2 * δ + 3) ≤ Real.exp (h + 3 * δ + 4) := by
    calc _ ≤ Real.exp (δ + 1) * Real.exp (h + 2 * δ + 3) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = Real.exp (h + 3 * δ + 4) := by rw [← Real.exp_add]; congr 1; ring
  have h_one_le_mul : ((3 * c + 5 : ℝ) * (δ + 1)) * (3 * δ + 4) ≤ degree_bound_formula_local_embedding_approximation δ k₂ c := by
    unfold degree_bound_formula_local_embedding_approximation
    push_cast
    nlinarith [mul_nonneg hc (mul_nonneg hd hd), mul_nonneg hc hd, mul_nonneg hd hd]
  have hm0 : (0 : ℝ) ≤ (3 * c + 5) * (δ + 1) := by positivity
  have hm1 : ((3 * c + 5 : ℝ) * (δ + 1)) ≤ ((3 * c + 5 : ℝ) * (δ + 1)) * (3 * δ + 4) :=
    le_mul_of_one_le_right hm0 (by linarith)
  have e1 : ((3 * c + 5 : ℝ) * (δ + 1)) * h ≤ ((3 * c + 5 : ℝ) * (δ + 1)) * (3 * δ + 4) * h :=
    mul_le_mul_of_nonneg_right hm1 hh
  have e2 : ((3 * c + 5 : ℝ) * (δ + 1)) * (3 * δ + 4) * h ≤ degree_bound_formula_local_embedding_approximation δ k₂ c * h :=
    mul_le_mul_of_nonneg_right h_one_le_mul hh
  calc _ ≤ Real.exp (h + 3 * δ + 4) ^ ((3 * c + 5) * (δ + 1)) := pow_le_pow_left₀ (by positivity) hbase _
    _ = Real.exp ((((3 * c + 5) * (δ + 1) : ℕ) : ℝ) * (h + 3 * δ + 4)) := by rw [← Real.exp_nat_mul]
    _ ≤ _ := by
        rw [Real.exp_le_exp]
        push_cast
        nlinarith

end conjugate_norm_degree_bounds

theorem main_theorem_40 (h_coeff_bounded_2 : complex_approximation_polynomial) (δ k₁ k₂ c : ℕ) (hk : 0 < k₂) :
    ∀ (L η ζ A : Type) (E : ζ → Type) [Field L] [NumberField L] [IsGalois ℚ L]
    [Fintype η] [Fintype ζ] [Fintype A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (𝒞 : local_data_structure_local_embedding_approximation_2 ℚ η ζ)
    (S : 𝒞.specialization_data_local_embedding_approximation (algebraMap ℚ L) A E) (a₀ : A) (τ : L →+* ℂ) (B h : ℝ),
    Fintype.card A ≤ δ → (∀ i, Fintype.card (E i) ≤ δ) → Fintype.card η + Fintype.card ζ ≤ c → 𝒞.D ≠ 0 →
    0 ≤ B → 0 ≤ h →
    let v : ℚ[X] → L → ℝ := fun a x => ‖τ (aeval x a / (𝒞.D : L))‖
    (∀ a, ‖τ (S.Θ a)‖ ≤ Real.exp B ∧ v 𝒞.be (S.Θ a) ≤ Real.exp B ∧ (∀ j, v (𝒞.y j) (S.Θ a) ≤ Real.exp B) ∧
      ∀ a' ≠ a, Real.exp (-B) ≤ ‖τ (S.Θ a - S.Θ a')‖) →
    (∀ i σ, ‖τ (S.ρ i σ)‖ ≤ Real.exp B ∧ v (𝒞.off_diagonal_block i) (S.ρ i σ) ≤ Real.exp B ∧
      ∀ σ' ≠ σ, Real.exp (-B) ≤ ‖τ (S.ρ i σ - S.ρ i σ')‖) →
    Real.exp (-B) ≤ v 𝒞.be (S.Θ a₀) → (∀ j, v (𝒞.y j) (S.Θ a₀) ≤ Real.exp h) →
    (∀ i, v (𝒞.off_diagonal_block i) (S.ρ i (S.s i a₀)) ≤ Real.exp h) →
    ∃ θ e' e vp β, choice_admissibility δ ((degree_bound_formula_local_embedding_approximation δ k₂ c : ℕ) * (B + 1)) θ e' e vp β ∧ (S.local_data_update θ e' e vp β).span_relation_weighted_sum_generators k₂ ∧
      (∀ T, (S.local_data_update θ e' e vp β).tendsto_cubic_bound T → T.valid_encoding_structure_conditional_midpoint_protocol k₁ k₂ → ∀ t ∈ T.triple_from_pair, ‖τ t‖ ≤ Real.exp ((degree_bound_formula_local_embedding_approximation δ k₂ c : ℕ) * (h + 1))) ∧
      |(β : ℝ)| ≤ 2 * v 𝒞.be (S.Θ a₀) := by
  intro L η ζ A E _ _ _ _ _ _ _ _ 𝒞 S a₀ τ B h hA hE hc hD hB hh v hΘ hρ h_shift_bound hy0 norm_nonneg_z
  classical
  simp only [v] at hΘ hρ h_shift_bound hy0 norm_nonneg_z ⊢
  have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have h_prop_factorization : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have h_exp_bound_3 : Real.exp (-2) ≤ 1 / 3 := by
    rw [Real.exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h_prop_factorization
  have h_e4_nonzero : ∀ i, (1 : ℝ) ≤ Fintype.card (E i) := fun i => by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨S.s i a₀⟩
  have h_result_5 : (1 : ℝ) ≤ Fintype.card A := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨a₀⟩
  have h_card_bound_29 : ∀ i, (Fintype.card (E i) : ℝ) ≤ δ := fun i => by exact_mod_cast hE i
  have a_delta_bound : (Fintype.card A : ℝ) ≤ δ := by exact_mod_cast hA
  have h_delta_nonneg : (0 : ℝ) ≤ δ := Nat.cast_nonneg δ
  have transition_matrix_existence : (0 : ℝ) ≤ k₂ := Nat.cast_nonneg k₂
  have h_exists_poly_2 : ∀ i, ∃ b : ℚ[X], b.degree < Fintype.card (E i) ∧ entropy_height_bounds b (2 + 6 * Fintype.card (E i) * (B + 2)) ∧
      ∀ σ, ‖τ (aeval (S.ρ i σ) b) - counting_function_conjugate_norm_degree_bounds (fun σ => τ (S.ρ i σ)) (τ (S.ρ i σ))‖ ≤ Real.exp (-2) := fun i =>
    polynomial_interpolation_approximation h_coeff_bounded_2 (root_data_from_split_poly (𝒞.substitution_preserves_property i) (S.ρ i) (S.inj.2 i) (S.transfer_solution.2 i) (S.s i a₀)) τ B 2
      (counting_function_conjugate_norm_degree_bounds fun σ => τ (S.ρ i σ)) hB (by norm_num) (counting_function_conj_equivariant _)
      (conjugate_root_exists τ (𝒞.substitution_preserves_property i) (S.ρ i) (S.transfer_solution.2 i))
      (fun σ => ⟨(hρ i σ).1, (counting_function_norm_bound (fun σ => τ (S.ρ i σ)) σ).trans (by linarith [h_e4_nonzero i])⟩)
      (fun σ σ' kernel_nonzero => (hρ i σ).2.2 σ' (Ne.symm kernel_nonzero))
  choose θ h_theta_prop_2 h_theta_4 h_witness_82 using h_exists_poly_2
  have hr1 : |Real.exp (-B - 1)| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.mpr (by linarith)
  have h_exists_poly_3 : ∀ i, ∃ b : ℚ[X], b.degree < Fintype.card (E i) ∧
      entropy_height_bounds b ((B + 2) + 6 * Fintype.card (E i) * (B + 2)) ∧
      ∀ σ, ‖τ (aeval (S.ρ i σ) b) - conj_pair_weight (τ (S.ρ i (S.s i a₀))) 1 (Real.exp (-B - 1)) (τ (S.ρ i σ))‖ ≤
        Real.exp (-(B + 2)) := fun i =>
    polynomial_interpolation_approximation h_coeff_bounded_2 (root_data_from_split_poly (𝒞.substitution_preserves_property i) (S.ρ i) (S.inj.2 i) (S.transfer_solution.2 i) (S.s i a₀)) τ B (B + 2)
      (conj_pair_weight (τ (S.ρ i (S.s i a₀))) 1 (Real.exp (-B - 1))) hB (by linarith) (conj_pair_weight_conj_equivariant _ _ _)
      (conjugate_root_exists τ (𝒞.substitution_preserves_property i) (S.ρ i) (S.transfer_solution.2 i))
      (fun σ => ⟨(hρ i σ).1, (softplus_gaussian_expectation_norm_bound _ (by simp) hr1 _).trans (by linarith [h_e4_nonzero i])⟩)
      (fun σ σ' kernel_nonzero => (hρ i σ).2.2 σ' (Ne.symm kernel_nonzero))
  choose e' h_e_bound h_witness_87 h_choose_last using h_exists_poly_3
  obtain ⟨NE, cone_hypothesis⟩ : ∃ x : ℝ, x = 2 * B + 2 * δ + 2 * k₂ + 2 := ⟨_, rfl⟩
  obtain ⟨e, h_q1_exists, h_degree_lt, h_exists_b⟩ : ∃ b : ℚ[X], b.degree < Fintype.card A ∧
      entropy_height_bounds b (NE + 6 * Fintype.card A * (B + 2)) ∧
      ∀ a, ‖τ (aeval (S.Θ a) b) - conj_pair_weight (τ (S.Θ a₀)) 1 0 (τ (S.Θ a))‖ ≤ Real.exp (-NE) :=
    polynomial_interpolation_approximation h_coeff_bounded_2 (root_data_from_split_poly 𝒞.W S.Θ S.inj.1 S.transfer_solution.1 a₀) τ B NE (conj_pair_weight (τ (S.Θ a₀)) 1 0) hB
      (by rw [cone_hypothesis]; linarith) (conj_pair_weight_conj_equivariant _ _ _) (conjugate_root_exists τ 𝒞.W S.Θ S.transfer_solution.1)
      (fun a => ⟨(hΘ a).1, (softplus_gaussian_expectation_norm_bound _ (by simp) (by simp) _).trans (by linarith)⟩)
      (fun a a' kernel_nonzero => (hΘ a).2.2.2 a' (Ne.symm kernel_nonzero))
  obtain ⟨β, one_le_exp_beta, h_norm_sq_2, quot_bound⟩ := rational_approximation_exp_bound _ B hB h_shift_bound (hΘ a₀).2.1
  have prime_factor_result : (0 : ℝ) < β := ((Real.exp_pos _).trans_le h_shift_bound).trans_le one_le_exp_beta
  have beta_ne_zero_2 : β ≠ 0 := by exact_mod_cast prime_factor_result.ne'
  have h_log_height_bound_3 : ∀ i σ, ‖τ (aeval (S.ρ i σ) (θ i))‖ ≤ δ + 1 := by
    intro i σ
    have h1 := norm_sub_norm_le (τ (aeval (S.ρ i σ) (θ i))) (counting_function_conjugate_norm_degree_bounds (fun σ => τ (S.ρ i σ)) (τ (S.ρ i σ)))
    have h2 : ‖counting_function_conjugate_norm_degree_bounds (fun σ => τ (S.ρ i σ)) (τ (S.ρ i σ))‖ ≤ Fintype.card (E i) := counting_function_norm_bound _ σ
    linarith [h_witness_82 i σ, h_card_bound_29 i]
  have h_tau_separated : ∀ i σ σ', σ ≠ σ' → 1 / 3 ≤ ‖τ (aeval (S.ρ i σ) (θ i)) - τ (aeval (S.ρ i σ') (θ i))‖ := by
    intro i σ σ' kernel_nonzero
    have h3 : 1 ≤ ‖counting_function_conjugate_norm_degree_bounds (fun σ => τ (S.ρ i σ)) (τ (S.ρ i σ)) -
        counting_function_conjugate_norm_degree_bounds (fun σ => τ (S.ρ i σ)) (τ (S.ρ i σ'))‖ :=
      counting_function_separation (fun σ => τ (S.ρ i σ)) (τ.injective.comp (S.inj.2 i)) kernel_nonzero
    have h4 := norm_sub_le_norm_sub_add_norm_sub (counting_function_conjugate_norm_degree_bounds (fun σ => τ (S.ρ i σ)) (τ (S.ρ i σ)))
      (τ (aeval (S.ρ i σ) (θ i))) (counting_function_conjugate_norm_degree_bounds (fun σ => τ (S.ρ i σ)) (τ (S.ρ i σ')))
    have h5 := norm_sub_le_norm_sub_add_norm_sub (τ (aeval (S.ρ i σ) (θ i))) (τ (aeval (S.ρ i σ') (θ i)))
      (counting_function_conjugate_norm_degree_bounds (fun σ => τ (S.ρ i σ)) (τ (S.ρ i σ')))
    have reduction_coordinate_height_dichotomy := norm_sub_rev (counting_function_conjugate_norm_degree_bounds (fun σ => τ (S.ρ i σ)) (τ (S.ρ i σ))) (τ (aeval (S.ρ i σ) (θ i)))
    linarith [h_witness_82 i σ, h_witness_82 i σ']
  have h_exp_mono : Real.exp (-B - 1) = Real.exp (-B - 2) * Real.exp 1 := by rw [← Real.exp_add]; ring_nf
  have exp_neg_split : Real.exp (-B) = Real.exp (-B - 1) * Real.exp 1 := by rw [← Real.exp_add]; ring_nf
  have h_exp_eq : Real.exp (-(B + 2)) = Real.exp (-B - 2) := by ring_nf
  have hx0 : 0 < Real.exp (-B - 2) := Real.exp_pos _
  have hxa : Real.exp (-B - 2) ≤ 1 / 3 := (Real.exp_le_exp.mpr (by linarith)).trans h_exp_bound_3
  have hxe : 2 * Real.exp (-B - 2) ≤ Real.exp (-B - 2) * Real.exp 1 := by nlinarith
  have hee : Real.exp 1 + 1 ≤ Real.exp 1 * Real.exp 1 := by nlinarith
  have h_exp_bound_7 : Real.exp (-B - 2) * (Real.exp 1 + 1) ≤ Real.exp (-B - 2) * (Real.exp 1 * Real.exp 1) :=
    mul_le_mul_of_nonneg_left hee hx0.le
  have hB1 : Real.exp (-B) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h_good_section_approx : ∀ i σ, (S.is_good_section_local_embedding_approximation a₀ τ i σ → ‖τ (aeval (S.ρ i σ) (e' i)) - 1‖ ≤ Real.exp (-B - 2)) ∧
      (¬ S.is_good_section_local_embedding_approximation a₀ τ i σ → ‖τ (aeval (S.ρ i σ) (e' i)) - (Real.exp (-B - 1) : ℂ)‖ ≤ Real.exp (-B - 2)) := by
    intro i σ
    have h := h_choose_last i σ
    rw [h_exp_eq] at h
    constructor
    · intro hb
      have hb' : τ (S.ρ i σ) = τ (S.ρ i (S.s i a₀)) ∨ τ (S.ρ i σ) = starRingEnd ℂ (τ (S.ρ i (S.s i a₀))) := hb
      rwa [conj_pair_weight, ite_cond_eq_true _ _ (eq_true hb'), Complex.ofReal_one] at h
    · intro hb
      have hb' : ¬ (τ (S.ρ i σ) = τ (S.ρ i (S.s i a₀)) ∨
          τ (S.ρ i σ) = starRingEnd ℂ (τ (S.ρ i (S.s i a₀)))) := hb
      rwa [conj_pair_weight, ite_cond_eq_false _ _ (eq_false hb')] at h
  have hnr : ‖((Real.exp (-B - 1) : ℝ) : ℂ)‖ = Real.exp (-B - 2) * Real.exp 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, h_exp_mono]
  have h_norm_lower_bound : ∀ i σ, S.is_good_section_local_embedding_approximation a₀ τ i σ → 1 / 2 ≤ ‖τ (aeval (S.ρ i σ) (e' i))‖ := by
    intro i σ hb
    have h := (h_good_section_approx i σ).1 hb
    have := norm_sub_norm_le (1 : ℂ) (τ (aeval (S.ρ i σ) (e' i)))
    rw [norm_one, norm_sub_rev] at this
    linarith
  have h_bad_section_bound : ∀ i σ, ¬ S.is_good_section_local_embedding_approximation a₀ τ i σ → ‖τ (aeval (S.ρ i σ) (e' i))‖ ≤ Real.exp (-B) := by
    intro i σ hb
    have h := (h_good_section_approx i σ).2 hb
    have := norm_sub_norm_le (τ (aeval (S.ρ i σ) (e' i))) ((Real.exp (-B - 1) : ℝ) : ℂ)
    rw [hnr] at this
    rw [exp_neg_split, h_exp_mono]
    linarith
  have h_exp_lower_bound_2 : ∀ i σ, Real.exp (-B - 2) ≤ ‖τ (aeval (S.ρ i σ) (e' i))‖ := by
    intro i σ
    by_cases hb : S.is_good_section_local_embedding_approximation a₀ τ i σ
    · linarith [h_norm_lower_bound i σ hb]
    · have h := (h_good_section_approx i σ).2 hb
      have := norm_sub_norm_le ((Real.exp (-B - 1) : ℝ) : ℂ) (τ (aeval (S.ρ i σ) (e' i)))
      rw [hnr, norm_sub_rev] at this
      linarith
  have h_tau_bound_4 : ∀ i σ, ‖τ (aeval (S.ρ i σ) (e' i))‖ ≤ 2 := by
    intro i σ
    by_cases hb : S.is_good_section_local_embedding_approximation a₀ τ i σ
    · have h := (h_good_section_approx i σ).1 hb
      have := norm_sub_norm_le (τ (aeval (S.ρ i σ) (e' i))) 1
      rw [norm_one] at this
      linarith
    · linarith [h_bad_section_bound i σ hb]
  have exp_neg_ne_le_one : Real.exp (-NE) ≤ 1 := Real.exp_le_one_iff.mpr (by rw [cone_hypothesis]; linarith)
  have good_element_approx : ∀ a, S.is_good_element_local_embedding_approximation a₀ τ a → ‖τ (aeval (S.Θ a) e) - 1‖ ≤ Real.exp (-NE) := by
    intro a hb
    have hb' : τ (S.Θ a) = τ (S.Θ a₀) ∨ τ (S.Θ a) = starRingEnd ℂ (τ (S.Θ a₀)) := hb
    have h := h_exists_b a
    rwa [conj_pair_weight, ite_cond_eq_true _ _ (eq_true hb'), Complex.ofReal_one] at h
  have term_nyeocg : ∀ a, ¬ S.is_good_element_local_embedding_approximation a₀ τ a → ‖τ (aeval (S.Θ a) e)‖ ≤ Real.exp (-NE) := by
    intro a hb
    have hb' : ¬ (τ (S.Θ a) = τ (S.Θ a₀) ∨ τ (S.Θ a) = starRingEnd ℂ (τ (S.Θ a₀))) := hb
    have h := h_exists_b a
    rwa [conj_pair_weight, ite_cond_eq_false _ _ (eq_false hb'), Complex.ofReal_zero, sub_zero] at h
  have h_norm_bound_3 : ∀ a, S.is_good_element_local_embedding_approximation a₀ τ a → ‖τ (aeval (S.Θ a) e)‖ ≤ 2 := by
    intro a hb
    have h := good_element_approx a hb
    have := norm_sub_norm_le (τ (aeval (S.Θ a) e)) 1
    rw [norm_one] at this
    linarith
  have h_j_bound_5 : Fintype.card A * (k₂ * 2 ^ k₂) * Real.exp (-NE) ≤ 1 / 2 := by
    have hA2 : (Fintype.card A : ℝ) ≤ Real.exp δ := by
      have h1 := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1) δ
      norm_num at h1
      linarith [two_pow_le_exp_power_of_two_bounds δ]
    have transfer_prop_a : (k₂ : ℝ) * 2 ^ k₂ ≤ Real.exp (2 * k₂) := by
      have h1 := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1) k₂
      norm_num at h1
      have h2 := two_pow_le_exp_power_of_two_bounds k₂
      have h3 : (k₂ : ℝ) * 2 ^ k₂ ≤ 2 ^ k₂ * 2 ^ k₂ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h4 : (2 : ℝ) ^ k₂ * 2 ^ k₂ ≤ Real.exp k₂ * Real.exp k₂ := mul_le_mul h2 h2 (by positivity) (by positivity)
      rw [show (2 : ℝ) * k₂ = k₂ + k₂ by ring, Real.exp_add]
      linarith
    calc (Fintype.card A : ℝ) * (k₂ * 2 ^ k₂) * Real.exp (-NE)
        ≤ Real.exp δ * Real.exp (2 * k₂) * Real.exp (-NE) := by gcongr
      _ = Real.exp (-(2 * B + δ + 2)) := by rw [← Real.exp_add, ← Real.exp_add, cone_hypothesis]; congr 1; ring
      _ ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 1 / 2 := by linarith
  have sum_abs_nonneg := sum_powers_lower_bound (fun a => τ (aeval (S.Θ a) e)) (S.is_good_element_local_embedding_approximation a₀ τ) a₀ (Or.inl rfl)
    (Real.exp (-NE)) exp_neg_ne_le_one k₂ hk good_element_approx term_nyeocg h_j_bound_5
  have hsum : 1 / 2 ≤ ‖τ (∑ a, aeval (S.Θ a) e ^ k₂)‖ := by
    rw [map_sum]; simpa only [map_pow] using sum_abs_nonneg
  refine ⟨θ, e', e, 1, β, ?_, ?_, ?_, ?_⟩
  ·
    have spectrum_map_comp : (1 : ℝ) ≤ degree_bound_formula_local_embedding_approximation δ k₂ c := by have := degree_bound_lower_conjugate_norm_degree_bounds δ k₂ c; linarith
    refine ⟨?_, ?_, ?_⟩
    · rintro a ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ha)
      · exact ⟨(h_theta_prop_2 i).trans_le (by exact_mod_cast hE i), fun k => (coeff_logHeight_bound_conjugate_norm_degree_bounds (h_theta_4 i) k).trans
          (auxiliary_linear_bound_conjugate_norm_degree_bounds hB (by linarith) (by positivity) (h_card_bound_29 i))⟩
      · exact ⟨(h_e_bound i).trans_le (by exact_mod_cast hE i), fun k => (coeff_logHeight_bound_conjugate_norm_degree_bounds (h_witness_87 i) k).trans
          (auxiliary_linear_bound_conjugate_norm_degree_bounds hB (by linarith) (by positivity) (h_card_bound_29 i))⟩
      · rw [Set.mem_singleton_iff] at ha
        subst ha
        exact ⟨h_q1_exists.trans_le (by exact_mod_cast hA), fun k => (coeff_logHeight_bound_conjugate_norm_degree_bounds h_degree_lt k).trans
          (auxiliary_linear_bound_conjugate_norm_degree_bounds hB (by rw [cone_hypothesis]) (by positivity) a_delta_bound)⟩
    · rw [Height.logHeight₁_one]; exact mul_nonneg (by positivity) (by linarith)
    · exact quot_bound.trans (le_mul_of_one_le_left (by linarith) spectrum_map_comp)
  ·
    dsimp only [local_data_structure_local_embedding_approximation_2.specialization_data_local_embedding_approximation.span_relation_weighted_sum_generators, local_data_structure_local_embedding_approximation_2.specialization_data_local_embedding_approximation.local_data_update, local_data_structure_local_embedding_approximation_2.local_data_update]
    refine ⟨(_root_.map_ne_zero _).mpr hD, by simp, (_root_.map_ne_zero _).mpr beta_ne_zero_2, ?_, ?_, ?_⟩
    · intro i σ σ' hσ
      by_contra kernel_nonzero
      have h := h_tau_separated i σ σ' kernel_nonzero
      simp only [← aeval_def] at hσ
      rw [hσ, sub_self, norm_zero] at h
      linarith
    · intro i σ h0
      have h := h_exp_lower_bound_2 i σ
      rw [aeval_def, h0, map_zero, norm_zero] at h
      linarith
    · intro h0
      have h := hsum
      simp only [aeval_def] at h
      rw [h0, map_zero, norm_zero] at h
      linarith
  ·
    intro T hT intro_hypothesis t ht
    have h_bound_ne : 2 * B + 2 * δ + 2 ≤ NE := by rw [cone_hypothesis]; linarith
    exact (S.main_auxiliary_bound a₀ τ hB hh hA hE hc hD h_bound_ne (fun a => (hΘ a).2.1) (fun j a => (hΘ a).2.2.1 j)
      (fun i σ => (hρ i σ).2.1) hy0 norm_nonneg_z one_le_exp_beta h_shift_bound h_log_height_bound_3 h_tau_separated h_exp_lower_bound_2 h_tau_bound_4 h_norm_lower_bound h_bad_section_bound h_norm_bound_3 term_nyeocg hsum T hT intro_hypothesis
      t ht).trans (exponential_bound_via_degree δ k₂ c hh)
  ·
    rw [abs_of_pos prime_factor_result]; exact h_norm_sq_2

theorem opaque_theorem_9 : loc_prop_c := fun _ h_coeff_bounded_2 δ k₁ k₂ c hk => ⟨degree_bound_formula_local_embedding_approximation δ k₂ c, main_theorem_40 h_coeff_bounded_2 δ k₁ k₂ c hk⟩

end bounded_height_framework.height_bound_implications.Loc
