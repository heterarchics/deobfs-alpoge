module

public import Proofs.bounded_approximation_arrays_6
public import Proofs.star_iteration_sieve_step

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {hyp : filter_family_structure → parameter_tuple_circuit_complexity_encoding → ℕ → Prop} {D automorphic_data_structure_automorphic_equivariance_bounds X : Type} [Fintype D] [Fintype automorphic_data_structure_automorphic_equivariance_bounds] [Fintype X]

lemma card_formula_bounded_approximation_arrays : card (good_structure_bundle D automorphic_data_structure_automorphic_equivariance_bounds) = 2 * (card D * card D) + card automorphic_data_structure_automorphic_equivariance_bounds := by
  simp [good_structure_bundle]

lemma card_relation : card (integral_power_series_subring D automorphic_data_structure_automorphic_equivariance_bounds) + card (hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds) = 640 * card (D × good_structure_bundle D automorphic_data_structure_automorphic_equivariance_bounds × good_structure_bundle D automorphic_data_structure_automorphic_equivariance_bounds) ∧
    card (hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds) ≤ card (integral_power_series_subring D automorphic_data_structure_automorphic_equivariance_bounds) := by
  have h := Fintype.card_of_bijective (sum_elim_bijective (D := D) (automorphic_data_structure_automorphic_equivariance_bounds := automorphic_data_structure_automorphic_equivariance_bounds))
  rw [Fintype.card_sum, Fintype.card_sum] at h
  have e : card (integral_power_series_subring D automorphic_data_structure_automorphic_equivariance_bounds) = card (m_def D automorphic_data_structure_automorphic_equivariance_bounds) * 640 + card (hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds) * 1279 := by
    rw [Fintype.card_congr ((Equiv.sumSigmaDistrib fun q : m_def D automorphic_data_structure_automorphic_equivariance_bounds ⊕ hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds =>
      Fin (q.elim (fun _ => 640) fun _ => 1279)).trans
      ((Equiv.sigmaEquivProd (m_def D automorphic_data_structure_automorphic_equivariance_bounds) (Fin 640)).sumCongr
        (Equiv.sigmaEquivProd (hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds) (Fin 1279)))),
      Fintype.card_sum, Fintype.card_prod (m_def D automorphic_data_structure_automorphic_equivariance_bounds), Fintype.card_prod (hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds), Fintype.card_fin,
      Fintype.card_fin]
  omega

private lemma exists_pow_two_bound {d : ℕ} (hd : 0 < d) :
    ∃ a σ, 2 ^ a = 2 * (d * d) + σ ∧ 2 ^ a ≤ 8 * (d * d) ∧ 2 ^ a ≤ 2 * σ := by
  obtain ⟨q, hq⟩ : ∃ q, q = d * d := ⟨_, rfl⟩
  have zero_character_bounded_denominator : 0 < q := hq ▸ Nat.mul_pos hd hd
  have h1 : 4 * q < 2 ^ (Nat.log 2 (4 * q) + 1) := Nat.lt_pow_succ_log_self one_lt_two _
  have h2 := Nat.pow_log_le_self 2 (by omega : 4 * q ≠ 0)
  rw [pow_succ] at h1
  rw [← hq]
  refine ⟨Nat.log 2 (4 * q) + 1, 2 ^ Nat.log 2 (4 * q) * 2 - 2 * q, ?_⟩
  rw [pow_succ]
  omega

section Count
variable (z_sub_x_ne_zero : card (good_structure_bundle D automorphic_data_structure_automorphic_equivariance_bounds) ≤ 8 * (card D * card D)) (h2 : card (good_structure_bundle D automorphic_data_structure_automorphic_equivariance_bounds) ≤ 2 * card automorphic_data_structure_automorphic_equivariance_bounds)

include z_sub_x_ne_zero in
lemma card_poly_bound : 40960 * card (integral_power_series_subring D automorphic_data_structure_automorphic_equivariance_bounds) ≤ (40960 * card D) ^ 5 := by
  have h := (card_relation (D := D) (automorphic_data_structure_automorphic_equivariance_bounds := automorphic_data_structure_automorphic_equivariance_bounds)).1
  have : card (integral_power_series_subring D automorphic_data_structure_automorphic_equivariance_bounds) ≤ 640 * card (D × good_structure_bundle D automorphic_data_structure_automorphic_equivariance_bounds × good_structure_bundle D automorphic_data_structure_automorphic_equivariance_bounds) := by omega
  simp only [Fintype.card_prod] at this
  nlinarith [Nat.mul_le_mul_left (card D) (Nat.mul_le_mul z_sub_x_ne_zero z_sub_x_ne_zero), Nat.zero_le (card D ^ 5)]

include z_sub_x_ne_zero h2 in
lemma card_real_bound :
    (card (integral_power_series_subring D automorphic_data_structure_automorphic_equivariance_bounds) : ℝ) ≤ (1 - 4 * 40960⁻¹) * 640 * card (D × good_structure_bundle D automorphic_data_structure_automorphic_equivariance_bounds × good_structure_bundle D automorphic_data_structure_automorphic_equivariance_bounds) := by
  have h := (card_relation (D := D) (automorphic_data_structure_automorphic_equivariance_bounds := automorphic_data_structure_automorphic_equivariance_bounds)).1
  have hk : card (D × good_structure_bundle D automorphic_data_structure_automorphic_equivariance_bounds × good_structure_bundle D automorphic_data_structure_automorphic_equivariance_bounds) ≤ 16 * card (hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds) := by
    simp only [Fintype.card_prod]
    nlinarith [Nat.mul_le_mul_left (card D) (Nat.mul_le_mul z_sub_x_ne_zero h2)]
  rify at h hk
  rw [show (1 - 4 * (40960 : ℝ)⁻¹) * 640 = 640 - 1 / 16 by norm_num]
  linarith

end Count

private lemma perm_conjugate_product_preserves_property {param_b_n_k_product s : ℕ} {π : D → Equiv.Perm X} (h : invariant_point_nearby param_b_n_k_product s π) :
    invariant_point_nearby param_b_n_k_product s fun k : integral_power_series_subring D automorphic_data_structure_automorphic_equivariance_bounds => eval_theta π k.1 true * (eval_theta π k.1 false)⁻¹ := by
  obtain ⟨Y, _, e, hY, hπ⟩ := h
  have divisibility_property_for_object : ∀ l : good_structure_bundle D automorphic_data_structure_automorphic_equivariance_bounds, perm_from_sum_elim π l ∈ main_structure_valuation_subgroup_factorization e := by
    rintro (l | l)
    exacts [hπ _, one_mem _]
  have hvs : ∀ (q : m_def D automorphic_data_structure_automorphic_equivariance_bounds ⊕ hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds) b, eval_theta π q b ∈ main_structure_valuation_subgroup_factorization e := by
    rintro (k | g) (_ | _)
    exacts [divisibility_property_for_object _, mul_mem (divisibility_property_for_object _) (hπ _), hπ _, hπ _]
  exact ⟨Y, _, e, hY, fun k => mul_mem (hvs _ _) (inv_mem (hvs _ _))⟩

private lemma inequality_scaling_bound {x x' d L c : ℕ} {δ Ψ ker_cod_restrict Φ w_field_2 : ℝ} (hδ : 0 ≤ δ) (hx : x' ≤ w_field_2)
    (hΦ : x * d * Ψ ≤ Φ) (h : x' * L ^ 2 * ker_cod_restrict ≤ (1 + δ) * x * Ψ + c * x' ^ 2) :
    x' * (d * (L * L) : ℕ) * ker_cod_restrict ≤ (1 + δ) * Φ + (d * c : ℕ) * w_field_2 ^ 2 := by
  push_cast
  have hd : (0 : ℝ) ≤ d := d.cast_nonneg
  have h1 := mul_le_mul_of_nonneg_left h hd
  have h2 : (1 + δ) * (x * d * Ψ) ≤ (1 + δ) * Φ := mul_le_mul_of_nonneg_left hΦ (by linarith)
  have h3 : (x' : ℝ) ^ 2 ≤ w_field_2 ^ 2 := pow_le_pow_left₀ x'.cast_nonneg hx 2
  have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hd c.cast_nonneg)
  linarith

private lemma quadratic_upper_bound_bounded_approximation_arrays {u B : ℕ} {δ Φ w_field_2 : ℝ} (h_delta_nonneg_3 : 0 ≤ δ) (hδ : δ ≤ 1) (h_log_height_nonneg_3 : 0 ≤ w_field_2)
    (hX : w_field_2 ≤ B) (hΦ : Φ ≤ B ^ 2) : (1 + δ) * Φ + u * w_field_2 ^ 2 ≤ ((u + 2) * B : ℕ) ^ 2 := by
  push_cast
  have hB : (0 : ℝ) ≤ B := h_log_height_nonneg_3.trans hX
  have hu : (0 : ℝ) ≤ u := u.cast_nonneg
  have h1 : (1 + δ) * Φ ≤ 2 * B ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hΦ (by linarith : (0 : ℝ) ≤ 1 + δ),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - δ) (sq_nonneg (B : ℝ))]
  have h2 : (u : ℝ) * w_field_2 ^ 2 ≤ u * B ^ 2 := by gcongr
  nlinarith [mul_nonneg (mul_nonneg hu (by linarith : (0 : ℝ) ≤ u + 3)) (sq_nonneg (B : ℝ)),
    sq_nonneg (B : ℝ)]

private lemma composite_inequality_with_delta {x A m u c t : ℕ} {δ y Ψ Φ w_field_2 : ℝ} (h_delta_nonneg_3 : 0 ≤ δ) (hδ : 4 * δ ≤ 1)
    (hΨ : 0 ≤ Ψ) (hΦ : 0 ≤ Φ) (hx : x ≤ w_field_2) (hy0 : 0 ≤ y) (hy : y ≤ w_field_2)
    (hm : m ≤ (1 - 4 * δ) * 640 * A) (ht : u + 2 * (m * c) ≤ t)
    (h : x * A * Ψ ≤ (1 + δ) * Φ + u * w_field_2 ^ 2) :
    x * m * ((1 + δ) * (Ψ / 640) + c * x + c * y) ≤ (1 - δ) * Φ + t * w_field_2 ^ 2 := by
  have hx0 : (0 : ℝ) ≤ x := x.cast_nonneg
  have unitary_inverse_product : (0 : ℝ) ≤ m * c := mul_nonneg m.cast_nonneg c.cast_nonneg
  have hu0 : (0 : ℝ) ≤ u := u.cast_nonneg
  have ht' : ((u + 2 * (m * c) : ℕ) : ℝ) ≤ t := by exact_mod_cast ht
  push_cast at ht'
  have e1 : (1 - 4 * δ) * (1 + δ) ≤ 1 := by nlinarith
  have e2 : (1 - 4 * δ) * (1 + δ) ^ 2 ≤ 1 - δ := by nlinarith [mul_nonneg h_delta_nonneg_3 (mul_nonneg h_delta_nonneg_3 h_delta_nonneg_3)]
  have s1 := mul_le_mul_of_nonneg_left hm (mul_nonneg hx0 hΨ)
  have s2 := mul_le_mul_of_nonneg_left h (by nlinarith : 0 ≤ (1 + δ) * (1 - 4 * δ))
  have cancellation_mod_three := mul_le_mul_of_nonneg_right e2 hΦ
  have existence_bound_nat_param := mul_le_mul_of_nonneg_right e1 (mul_nonneg hu0 (sq_nonneg w_field_2))
  have iterated_ack_right_bound := mul_le_mul_of_nonneg_left (mul_self_le_mul_self hx0 hx) unitary_inverse_product
  have e6_weight_finset := mul_le_mul_of_nonneg_left (mul_le_mul hx hy hy0 (hx0.trans hx)) unitary_inverse_product
  have e7_weight_finset := mul_le_mul_of_nonneg_right ht' (sq_nonneg w_field_2)
  have h_combined_bound := mul_le_mul_of_nonneg_left s1 (by linarith : (0 : ℝ) ≤ 1 + δ)
  linarith

private lemma card_X_lower_bound_via_equiv {X' C L : Type} [Fintype X'] [Fintype C] [Nonempty C] [Fintype L]
    (hL : 2 ≤ card L) (ε : X' × (C → L) ≃ X) : card X' * 2 ≤ card X := by
  rw [← Fintype.card_congr ε, Fintype.card_prod, Fintype.card_fun]
  exact Nat.mul_le_mul_left _ (hL.trans (Nat.le_self_pow Fintype.card_ne_zero _))

lemma existence_of_structured_decomposition_bounded_approximation_arrays (hh : ∀ 𝓕 p j, hyp 𝓕 p j → evaluation_structure_derivation_wronskian_galois_invariance 𝓕 p j) {a : ℕ} (hL : card (good_structure_bundle D automorphic_data_structure_automorphic_equivariance_bounds) = 2 ^ a)
    (hL2 : 2 ≤ card (good_structure_bundle D automorphic_data_structure_automorphic_equivariance_bounds))
    (power_param : (card (integral_power_series_subring D automorphic_data_structure_automorphic_equivariance_bounds) : ℝ) ≤ (1 - 4 * 40960⁻¹) * 640 * card (D × good_structure_bundle D automorphic_data_structure_automorphic_equivariance_bounds × good_structure_bundle D automorphic_data_structure_automorphic_equivariance_bounds)) (c : ℕ) :
    ∃ t f, inductive_step_property_bounded_approximation_arrays hyp D (integral_power_series_subring D automorphic_data_structure_automorphic_equivariance_bounds) 1 (1 - 40960⁻¹) (1 / 2) c t f := by
  have hδ : (0 : ℝ) < 40960⁻¹ := by norm_num
  have fiber_ratio_result : card (bool_vec a) = card (good_structure_bundle D automorphic_data_structure_automorphic_equivariance_bounds) := by rw [hL]; simp
  obtain ⟨c₁, h₁⟩ := lift_bound_transfer D (bool_vec a) (good_structure_bundle D automorphic_data_structure_automorphic_equivariance_bounds) (Fin (2 * card D + 1)) (by simp)
    (Fintype.equivOfCardEq fiber_ratio_result) c hδ
  obtain ⟨c₂, h₂⟩ := star D automorphic_data_structure_automorphic_equivariance_bounds c₁ hδ
  obtain ⟨t, ht⟩ : ∃ t, t = c₁ + (c₁ * c₂ + c₂) + (card D + 1) +
    (card D * c₁ + 2 * (card (integral_power_series_subring D automorphic_data_structure_automorphic_equivariance_bounds) * c₂)) + (6 + c₂ * (card D * c₁ + 3)) := ⟨_, rfl⟩
  refine ⟨t, Module.finrank (ZMod 2) (Fin (2 * card D + 1) → bool_vec a), ?_⟩
  rintro 𝒜 nR N K param_b_n_k_product s B w_field_2 Φ ok hy hk sd hΦ ⟨X, _, _, π, Ψ, h_witness_29, sym, subgroup_finiteness_property_base, energy_functional⟩
  obtain ⟨X', _, _, π', ε, v, lift, sym'⟩ :=
    sorting_network_permutation_bounds.unfold (F := Fin (2 * card D + 1) → bool_vec a) sym (sd.feasibility_size_bound (c := card D) (by omega))
  have unit_factor_two := card_X_lower_bound_via_equiv (by rwa [fiber_ratio_result]) ε
  have h_log_height_nonneg_3 : (0 : ℝ) ≤ card X := (card X).cast_nonneg
  have hX' : (card X' : ℝ) * 2 ≤ card X := by exact_mod_cast unit_factor_two
  have h_n_plus_one_x_lt_one : (card X' : ℝ) ≤ w_field_2 := by linarith [(card X').cast_nonneg (α := ℝ)]
  have h_card_bound_26 : card X' ≤ B := by exact_mod_cast h_n_plus_one_x_lt_one.trans sd.nodes
  have h_bound_product : c₂ * (c₁ * (K + 1) + 1) ≤ t * (K + 1) :=
    calc c₂ * (c₁ * (K + 1) + 1) ≤ (c₁ * c₂ + c₂) * (K + 1) := by nlinarith [Nat.zero_le (c₂ * K)]
      _ ≤ t * (K + 1) := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨ker_cod_restrict, ns', state_prop⟩ :=
    h₁ 𝒜 X X' π π' ε v nR N K B Ψ lift subgroup_finiteness_property_base (sd.feasibility_load_bound (by omega)) (energy_functional.trans hΦ)
  have hA : card (D × good_structure_bundle D automorphic_data_structure_automorphic_equivariance_bounds × good_structure_bundle D automorphic_data_structure_automorphic_equivariance_bounds) = card D * (card (good_structure_bundle D automorphic_data_structure_automorphic_equivariance_bounds) * card (good_structure_bundle D automorphic_data_structure_automorphic_equivariance_bounds)) := by
    simp only [Fintype.card_prod]
  have top_level_sigma_equals_base := inequality_scaling_bound (d := card D) hδ.le h_n_plus_one_x_lt_one energy_functional state_prop
  have tb := quadratic_upper_bound_bounded_approximation_arrays (u := card D * c₁) hδ.le (by norm_num) (by linarith) sd.nodes hΦ
  have s₁ := h₂ 𝒜 X' π' nR (N + 6 * B) (c₁ * (K + 1)) ((card D * c₁ + 2) * B) ker_cod_restrict ok (by omega)
    (hh _ _ _ (hy _ (by omega) (by omega))) ns' (lt_of_le_of_lt h_bound_product sd.load)
    (by rw [hA]; exact top_level_sigma_equals_base.trans tb)
    sd.nR_le_nb (sd.scaled_bound_feasibility_condition_bounds (Nat.mul_le_mul (by omega) h_card_bound_26) (by omega))
  obtain ⟨Y, _, e, hY, hc⟩ := perm_conjugate_product_preserves_property (automorphic_data_structure_automorphic_equivariance_bounds := automorphic_data_structure_automorphic_equivariance_bounds) sym'
  refine ⟨X', _, ‹_›, _, _, by linarith,
    ⟨Y, _, e, hY.trans (Nat.le_mul_of_pos_left _ (by omega)), hc⟩,
    (s₁.perm_cond_apply (Equiv.refl _)).mono (by omega) ?_ ?_ h_bound_product le_rfl, ?_⟩
  · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) h_card_bound_26)) _
  · have h1 : c₂ * ((card D * c₁ + 2) * B + card X') ≤ c₂ * (card D * c₁ + 3) * B :=
      calc _ ≤ c₂ * ((card D * c₁ + 2) * B + B) := by gcongr
        _ = _ := by ring
    have h2 : (6 + c₂ * (card D * c₁ + 3)) * B ≤ t * B := Nat.mul_le_mul_right _ (by omega)
    have h3 : (6 + c₂ * (card D * c₁ + 3)) * B = 6 * B + c₂ * (card D * c₁ + 3) * B := by ring
    omega
  · exact composite_inequality_with_delta (u := card D * c₁) hδ.le (by norm_num) ns'.s_nonneg
      (le_trans (mul_nonneg (by positivity) subgroup_finiteness_property_base.s_nonneg) energy_functional) h_n_plus_one_x_lt_one (by positivity)
      (sd.z_sigma_le_w_unit (by omega)) power_param (by omega) (by rw [hA]; exact top_level_sigma_equals_base)

lemma existence_of_large_subset_with_decomposition (hh : ∀ 𝓕 p j, hyp 𝓕 p j → evaluation_structure_derivation_wronskian_galois_invariance 𝓕 p j) (D : Type) [Fintype D]
    (hD : 0 < card D) :
    ∃ σ, 0 < card (integral_power_series_subring D (Fin σ)) ∧ 40960 * card (integral_power_series_subring D (Fin σ)) ≤ (40960 * card D) ^ 5 ∧
      ∀ c, ∃ t f, inductive_step_property_bounded_approximation_arrays hyp D (integral_power_series_subring D (Fin σ)) 1 (1 - 40960⁻¹) (1 / 2) c t f := by
  obtain ⟨a, σ, h1, h2, h3⟩ := exists_pow_two_bound hD
  have hL : card (good_structure_bundle D (Fin σ)) = 2 ^ a := by rw [card_formula_bounded_approximation_arrays, Fintype.card_fin, h1]
  have z_sub_x_ne_zero : card (good_structure_bundle D (Fin σ)) ≤ 8 * (card D * card D) := hL ▸ h2
  have h2' : card (good_structure_bundle D (Fin σ)) ≤ 2 * card (Fin σ) := by rw [hL, Fintype.card_fin]; exact h3
  have hL2 : 2 ≤ card (good_structure_bundle D (Fin σ)) := by
    have := Nat.mul_pos hD hD
    rw [card_formula_bounded_approximation_arrays]; omega
  have hP : 0 < card (D × good_structure_bundle D (Fin σ) × good_structure_bundle D (Fin σ)) := by
    rw [Fintype.card_prod, Fintype.card_prod]
    exact Nat.mul_pos hD (Nat.mul_pos (by omega) (by omega))
  obtain ⟨h4, h5⟩ := card_relation (D := D) (automorphic_data_structure_automorphic_equivariance_bounds := Fin σ)
  exact ⟨σ, by omega, card_poly_bound z_sub_x_ne_zero, fun c => existence_of_structured_decomposition_bounded_approximation_arrays hh hL hL2 (card_real_bound z_sub_x_ne_zero h2') c⟩

end
end entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays
