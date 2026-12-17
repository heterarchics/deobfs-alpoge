module

public import Proofs.bounded_approximation_arrays_3
public import Proofs.star_iteration_step

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.bounded_approximation_arrays
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {hyp : filter_family_structure → parameter_tuple_circuit_complexity_encoding → ℕ → Prop} {D diagonal_structure X : Type} [Fintype D] [Fintype diagonal_structure] [Fintype X]

lemma card_pairing_eq_2d_sq_plus_sigma : card (bounded_mv_polynomial_norm D diagonal_structure) = 2 * (card D * card D) + card diagonal_structure := by simp

lemma card_sum_eq_640_triple_product : card (nonvanishing_product_condition D diagonal_structure) + card (full_data_transcendence_bounded_freeness D diagonal_structure) = 640 * card (D × bounded_mv_polynomial_norm D diagonal_structure × bounded_mv_polynomial_norm D diagonal_structure) ∧
    card (full_data_transcendence_bounded_freeness D diagonal_structure) ≤ card (nonvanishing_product_condition D diagonal_structure) := by
  have kinds : card (restricted_triple_subtype D diagonal_structure) + (card (full_data_transcendence_bounded_freeness D diagonal_structure) + card (full_data_transcendence_bounded_freeness D diagonal_structure)) = card (D × bounded_mv_polynomial_norm D diagonal_structure × bounded_mv_polynomial_norm D diagonal_structure) := by
    rw [← Fintype.card_of_bijective (comparison_network_bijection (D := D) (diagonal_structure := diagonal_structure)), Fintype.card_sum, Fintype.card_sum]
  have sum : card (nonvanishing_product_condition D diagonal_structure) = card (restricted_triple_subtype D diagonal_structure) * 640 + card (full_data_transcendence_bounded_freeness D diagonal_structure) * 1279 := by
    simp only [Fintype.card_sigma, Fintype.card_fin, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      sum_const, card_univ, smul_eq_mul]
  omega

private lemma lagrange_decomposition_existence {d : ℕ} (hd : 0 < d) :
    ∃ a σ, 2 ^ a = 2 * (d * d) + σ ∧ 2 ^ a ≤ 8 * (d * d) ∧ 2 ^ a ≤ 2 * σ := by
  have low := Nat.lt_pow_succ_log_self one_lt_two (4 * (d * d))
  have high := Nat.pow_log_le_self 2 (x := 4 * (d * d)) (by positivity)
  refine ⟨Nat.log 2 (4 * (d * d)) + 1, 2 ^ (Nat.log 2 (4 * (d * d)) + 1) - 2 * (d * d), ?_, ?_, ?_⟩ <;> omega

section Count
variable (z_sub_x_ne_zero : card (bounded_mv_polynomial_norm D diagonal_structure) ≤ 8 * (card D * card D)) (h2 : card (bounded_mv_polynomial_norm D diagonal_structure) ≤ 2 * card diagonal_structure)

include z_sub_x_ne_zero in
lemma card_A_pow5_upper_bound : 40960 * card (nonvanishing_product_condition D diagonal_structure) ≤ (40960 * card D) ^ 5 := by
  have h := (Nat.le_add_right _ _).trans_eq (card_sum_eq_640_triple_product (D := D) (diagonal_structure := diagonal_structure)).1
  rw [Fintype.card_prod, Fintype.card_prod] at h
  calc 40960 * card (nonvanishing_product_condition D diagonal_structure)
      ≤ 40960 * (640 * (card D * (8 * (card D * card D) * (8 * (card D * card D))))) := by
        refine Nat.mul_le_mul_left _ (h.trans ?_)
        gcongr
    _ = 40960 ^ 2 * card D ^ 5 := by ring
    _ ≤ 40960 ^ 5 * card D ^ 5 := by gcongr; norm_num
    _ = (40960 * card D) ^ 5 := (mul_pow ..).symm

include z_sub_x_ne_zero h2 in
lemma card_A_real_upper_bound : (card (nonvanishing_product_condition D diagonal_structure) : ℝ) ≤ (1 - 4 * 40960⁻¹) * 640 * card (D × bounded_mv_polynomial_norm D diagonal_structure × bounded_mv_polynomial_norm D diagonal_structure) := by
  have part : card (D × bounded_mv_polynomial_norm D diagonal_structure × bounded_mv_polynomial_norm D diagonal_structure) ≤ 16 * card (full_data_transcendence_bounded_freeness D diagonal_structure) := by
    rw [Fintype.card_prod, Fintype.card_prod]
    calc card D * (card (bounded_mv_polynomial_norm D diagonal_structure) * card (bounded_mv_polynomial_norm D diagonal_structure)) ≤ card D * (8 * (card D * card D) * (2 * card diagonal_structure)) := by gcongr
      _ = 16 * card (full_data_transcendence_bounded_freeness D diagonal_structure) := by simp only [Fintype.card_prod]; ring
  have h_cast_le_4 := (Nat.cast_le (α := ℝ)).2 part
  have sum := congrArg (Nat.cast (R := ℝ)) (card_sum_eq_640_triple_product (D := D) (diagonal_structure := diagonal_structure)).1
  push_cast at h_cast_le_4 sum
  linarith

end Count

private lemma preserved_under_reindexing {aux_expression s : ℕ} {π : D → Equiv.Perm X} (h : invariant_point_nearby aux_expression s π) :
    invariant_point_nearby aux_expression s fun k : nonvanishing_product_condition D diagonal_structure => perm_from_sum_and_group π k.1 true * (perm_from_sum_and_group π k.1 false)⁻¹ := by
  obtain ⟨Y, _, e, h_distance_bound_2, comm⟩ := h
  have perm_in_subgroup : ∀ l : bounded_mv_polynomial_norm D diagonal_structure, perm_from_sum_elim π l ∈ computable_and_monotone e := by
    rintro (l | l)
    exacts [comm _, one_mem _]
  have h_mem_23 : ∀ (q : restricted_triple_subtype D diagonal_structure ⊕ full_data_transcendence_bounded_freeness D diagonal_structure) b, perm_from_sum_and_group π q b ∈ computable_and_monotone e := by
    rintro (k | g) (_ | _)
    exacts [perm_in_subgroup _, mul_mem (perm_in_subgroup _) (comm _), comm _, comm _]
  exact ⟨Y, _, e, h_distance_bound_2, fun k => mul_mem (h_mem_23 _ _) (inv_mem (h_mem_23 _ _))⟩

private lemma inequality_substitution_lemma {x x' d L c : ℕ} {δ Ψ ker_cod_restrict Φ w_field_2 : ℝ} (hδ : 0 ≤ δ) (hx : x' ≤ w_field_2) (hΦ : x * d * Ψ ≤ Φ)
    (h : x' * L ^ 2 * ker_cod_restrict ≤ (1 + δ) * x * Ψ + c * x' ^ 2) :
    x' * (d * (L * L) : ℕ) * ker_cod_restrict ≤ (1 + δ) * Φ + (d * c : ℕ) * w_field_2 ^ 2 :=
  calc x' * (d * (L * L) : ℕ) * ker_cod_restrict = d * (x' * L ^ 2 * ker_cod_restrict) := by push_cast; ring
    _ ≤ d * ((1 + δ) * x * Ψ + c * x' ^ 2) := by gcongr
    _ = (1 + δ) * (x * d * Ψ) + (d * c : ℕ) * x' ^ 2 := by push_cast;       ring
    _ ≤ (1 + δ) * Φ + (d * c : ℕ) * w_field_2 ^ 2 := by gcongr

private lemma quadratic_bound_by_B_squared {u B : ℕ} {δ Φ w_field_2 : ℝ} (h_delta_nonneg_2 : 0 ≤ δ) (hδ : δ ≤ 1) (h_log_height_nonneg_4 : 0 ≤ w_field_2) (hX : w_field_2 ≤ B)
    (hΦ : Φ ≤ B ^ 2) : (1 + δ) * Φ + u * w_field_2 ^ 2 ≤ ((u + 2) * B : ℕ) ^ 2 :=
  calc (1 + δ) * Φ + u * w_field_2 ^ 2 ≤ (1 + δ) * B ^ 2 + u * B ^ 2 := by gcongr
    _ ≤ (1 + 1 : ℝ) * B ^ 2 + u * B ^ 2 := by gcongr
    _ = (u + 2 : ℝ) * B ^ 2 := by ring
    _ ≤ (u + 2 : ℝ) ^ 2 * B ^ 2 := by
        gcongr
        exact le_self_pow₀ (by linarith [u.cast_nonneg (α := ℝ)]) two_ne_zero
    _ = ((u + 2) * B : ℕ) ^ 2 := by push_cast; ring

private lemma iterative_inequality_step {x A m u c t : ℕ} {δ y Ψ Φ w_field_2 : ℝ} (h_delta_nonneg_2 : 0 ≤ δ) (hδ : 4 * δ ≤ 1) (hΨ : 0 ≤ Ψ) (hΦ : 0 ≤ Φ)
    (hx : x ≤ w_field_2) (hy0 : 0 ≤ y) (hy : y ≤ w_field_2) (hm : m ≤ (1 - 4 * δ) * 640 * A) (ht : u + 2 * (m * c) ≤ t)
    (h : x * A * Ψ ≤ (1 + δ) * Φ + u * w_field_2 ^ 2) :
    x * m * ((1 + δ) * (Ψ / 640) + c * x + c * y) ≤ (1 - δ) * Φ + t * w_field_2 ^ 2 := by
  have hX : 0 ≤ w_field_2 := hy0.trans hy
  have ht' : (u + 2 * (m * c) : ℝ) ≤ t := by exact_mod_cast ht
  have pos : 0 ≤ 1 - 4 * δ := by linarith
  have once : (1 - 4 * δ) * (1 + δ) ≤ 1 := by nlinarith
  have LT_no_boundary_negative_pair : (1 - 4 * δ) * (1 + δ) * (1 + δ) ≤ 1 - δ := by nlinarith [mul_nonneg h_delta_nonneg_2 (mul_nonneg h_delta_nonneg_2 h_delta_nonneg_2)]
  have main : x * m * ((1 + δ) * (Ψ / 640)) ≤ (1 - δ) * Φ + u * w_field_2 ^ 2 :=
    calc x * m * ((1 + δ) * (Ψ / 640)) ≤ x * ((1 - 4 * δ) * 640 * A) * ((1 + δ) * (Ψ / 640)) := by gcongr
      _ = (1 - 4 * δ) * (1 + δ) * (x * A * Ψ) := by ring
      _ ≤ (1 - 4 * δ) * (1 + δ) * ((1 + δ) * Φ + u * w_field_2 ^ 2) := by gcongr
      _ = (1 - 4 * δ) * (1 + δ) * (1 + δ) * Φ + (1 - 4 * δ) * (1 + δ) * (u * w_field_2 ^ 2) := by ring
      _ ≤ (1 - δ) * Φ + 1 * (u * w_field_2 ^ 2) := by gcongr
      _ = (1 - δ) * Φ + u * w_field_2 ^ 2 := by ring
  calc x * m * ((1 + δ) * (Ψ / 640) + c * x + c * y)
      = x * m * ((1 + δ) * (Ψ / 640)) + m * c * (x * x + x * y) := by ring
    _ ≤ (1 - δ) * Φ + u * w_field_2 ^ 2 + m * c * (w_field_2 * w_field_2 + w_field_2 * w_field_2) := by gcongr
    _ = (1 - δ) * Φ + (u + 2 * (m * c)) * w_field_2 ^ 2 := by ring
    _ ≤ (1 - δ) * Φ + t * w_field_2 ^ 2 := by gcongr

private lemma card_X_lower_bound_via_equiv {X' C L : Type} [Fintype X'] [Fintype C] [Nonempty C] [Fintype L]
    (hL : 2 ≤ card L) (ε : X' × (C → L) ≃ X) : card X' * 2 ≤ card X := by
  rw [← Fintype.card_congr ε, Fintype.card_prod, Fintype.card_fun]
  exact Nat.mul_le_mul_left _ (hL.trans (Nat.le_self_pow Fintype.card_ne_zero _))

lemma main_existence_result_bounded_approximation_arrays (hh : ∀ 𝓕 p j, hyp 𝓕 p j → sym_preimage_set 𝓕 p j) {a : ℕ} (hL : card (bounded_mv_polynomial_norm D diagonal_structure) = 2 ^ a)
    (hL2 : 2 ≤ card (bounded_mv_polynomial_norm D diagonal_structure))
    (modified_energy_functional : (card (nonvanishing_product_condition D diagonal_structure) : ℝ) ≤ (1 - 4 * 40960⁻¹) * 640 * card (D × bounded_mv_polynomial_norm D diagonal_structure × bounded_mv_polynomial_norm D diagonal_structure)) (c : ℕ) :
    ∃ t f, inductive_step_condition_bounded_approximation_arrays hyp D (nonvanishing_product_condition D diagonal_structure) 1 (1 - 40960⁻¹) (1 / 2) c t f := by
  have hδ : (0 : ℝ) < 40960⁻¹ := by norm_num
  have h_card_bool_vec : card (bool_vec a) = 2 ^ a := by simp
  obtain ⟨c₁, merge⟩ := lift_complexity_bound D (bool_vec a) (bounded_mv_polynomial_norm D diagonal_structure) (Fin (2 * card D + 1)) (by simp)
    (Fintype.equivOfCardEq (h_card_bool_vec.trans hL.symm)) c hδ
  obtain ⟨c₂, cross⟩ := star D diagonal_structure c₁ hδ
  obtain ⟨t, h₁, card_bound_4, hd, h_energy_eq, h_factorization_13⟩ : ∃ t, c₁ ≤ t ∧ c₁ * c₂ + c₂ ≤ t ∧ card D + 1 ≤ t ∧
      card D * c₁ + 2 * (card (nonvanishing_product_condition D diagonal_structure) * c₂) ≤ t ∧ 6 + c₂ * (card D * c₁ + 3) ≤ t :=
    ⟨c₁ + (c₁ * c₂ + c₂) + (card D + 1) + (card D * c₁ + 2 * (card (nonvanishing_product_condition D diagonal_structure) * c₂)) + (6 + c₂ * (card D * c₁ + 3)),
      by omega, by omega, by omega, by omega, by omega⟩
  refine ⟨t, Module.finrank (ZMod 2) (Fin (2 * card D + 1) → bool_vec a),
    fun 𝒜 nR N K aux_expression s B w_field_2 Φ ok hy final_assembly_result sd hΦ H => ?_⟩
  have hX := H.predicate_implies_nonneg
  obtain ⟨X, _, _, π, Ψ, h_witness_35, sym, state, energy_functional⟩ := H
  obtain ⟨X', _, _, π', ε, v, lift, sym'⟩ := unfold sym (sd.feasibility_size_bound (by omega))
  obtain ⟨ker_cod_restrict, h_merge, h_result_3⟩ := merge 𝒜 X X' π π' ε v nR N K B Ψ lift state (sd.feasibility_load_bound h₁) (energy_functional.trans hΦ)
  have pair_of_fin2 : (card X' : ℝ) * 2 ≤ w_field_2 :=
    le_trans (by exact_mod_cast card_X_lower_bound_via_equiv (hL2.trans_eq (hL.trans h_card_bool_vec.symm)) ε) h_witness_35
  have card_le_bound : (card X' : ℝ) ≤ w_field_2 := by linarith
  have hXB : card X' ≤ B := by exact_mod_cast card_le_bound.trans sd.nodes
  have h_ineq_subst := inequality_substitution_lemma hδ.le card_le_bound energy_functional h_result_3
  rw [← Fintype.card_prod, ← Fintype.card_prod] at h_ineq_subst
  have load : c₂ * (c₁ * (K + 1) + 1) ≤ t * (K + 1) := le_trans (by nlinarith) (Nat.mul_le_mul_right _ card_bound_4)
  have state₂ := cross 𝒜 X' π' nR _ _ ((card D * c₁ + 2) * B) ker_cod_restrict ok (by omega)
    (hh _ _ _ (hy _ (Nat.le_add_right _ _) (by omega))) h_merge (load.trans_lt sd.load)
    (h_ineq_subst.trans (quadratic_bound_by_B_squared hδ.le (by norm_num) hX sd.nodes hΦ)) sd.count_with_offset
    (sd.feasibility_gamma_bound (Nat.mul_le_mul (by omega) hXB) (by omega))
  have count : N + 6 * B + c₂ * ((card D * c₁ + 2) * B + card X') ≤ N + t * B :=
    calc N + 6 * B + c₂ * ((card D * c₁ + 2) * B + card X') ≤ N + 6 * B + c₂ * ((card D * c₁ + 2) * B + B) := by gcongr
      _ = N + (6 + c₂ * (card D * c₁ + 3)) * B := by ring
      _ ≤ N + t * B := by gcongr
  obtain ⟨Y, _, e, h_distance_bound_2, comm⟩ := preserved_under_reindexing (diagonal_structure := diagonal_structure) sym'
  refine ⟨X', _, ‹_›, _, _, by linarith, ⟨Y, _, e, h_distance_bound_2.trans (Nat.le_mul_of_pos_left _ (by omega)), comm⟩,
    (state₂.perm_cond_apply (.refl _)).mono (by omega) (by gcongr; omega) count load le_rfl, ?_⟩
  have phi_zero : 0 ≤ Φ := le_trans (mul_nonneg (by positivity) state.nonneg_s) energy_functional
  exact iterative_inequality_step hδ.le (by norm_num) h_merge.nonneg_s phi_zero card_le_bound (by positivity) (sd.count_below_r_bound_bool (by omega)) modified_energy_functional h_energy_eq h_ineq_subst

lemma sigma_existence_with_bounds (hh : ∀ 𝓕 p j, hyp 𝓕 p j → sym_preimage_set 𝓕 p j) (D : Type) [Fintype D] (hD : 0 < card D) :
    ∃ σ, 0 < card (nonvanishing_product_condition D (Fin σ)) ∧ 40960 * card (nonvanishing_product_condition D (Fin σ)) ≤ (40960 * card D) ^ 5 ∧
      ∀ c, ∃ t f, inductive_step_condition_bounded_approximation_arrays hyp D (nonvanishing_product_condition D (Fin σ)) 1 (1 - 40960⁻¹) (1 / 2) c t f := by
  obtain ⟨a, σ, ha, z_sub_x_ne_zero, h2⟩ := lagrange_decomposition_existence hD
  have hL : card (bounded_mv_polynomial_norm D (Fin σ)) = 2 ^ a := by rw [card_pairing_eq_2d_sq_plus_sigma, Fintype.card_fin, ha]
  have iterated_deriv_eq := Nat.mul_pos hD hD
  have hσ : 0 < σ := by omega
  refine ⟨σ, lt_of_lt_of_le ?_ card_sum_eq_640_triple_product.2, card_A_pow5_upper_bound (hL ▸ z_sub_x_ne_zero), main_existence_result_bounded_approximation_arrays hh hL (by omega)
    (card_A_real_upper_bound (hL ▸ z_sub_x_ne_zero) (by rwa [hL, Fintype.card_fin]))⟩
  simp only [Fintype.card_prod, Fintype.card_fin]
  positivity

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.bounded_approximation_arrays
