module

public import Proofs.bounded_approximation_arrays_3

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.bounded_approximation_arrays
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {D : Type} [Fintype D] {hyp : filter_family_structure → parameter_tuple_circuit_complexity_encoding → ℕ → Prop}

structure rational_point_constants_structure (c q C : ℕ) : Prop where
  reset : 2 * c + 412 ≤ q
  eq : C = 2 * 2 ^ q + c * (c + 8)

namespace rational_point_constants_structure
variable {c q C : ℕ} (h : rational_point_constants_structure c q C)
include h

lemma two_pow_q_le_C : 2 * 2 ^ q ≤ C := h.eq ▸ Nat.le_add_right _ _
lemma c_times_c_plus_8_le_C : c * (c + 8) ≤ C := h.eq ▸ Nat.le_add_left _ _
lemma q_le_C : q ≤ C := by
  have := Nat.lt_two_pow_self (n := q)
  have := h.two_pow_q_le_C
  omega
lemma norm_add_le_of_le_padic_norm_bounds_and_embeddings : c + 8 ≤ C := by
  have := h.reset
  have := h.q_le_C
  omega
lemma C_pow_I_positive (I : ℕ) : 0 < C ^ I := Nat.pow_pos (lt_of_lt_of_le (by omega) h.norm_add_le_of_le_padic_norm_bounds_and_embeddings)

lemma sum_weighted_bound (K : ℕ) : c * (K + 1) + 2 ≤ C * (K + 2) := by nlinarith [h.norm_add_le_of_le_padic_norm_bounds_and_embeddings]

lemma count_scaled (B : ℕ) : c * ((c + 8) * B) ≤ C * B := by
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ h.c_times_c_plus_8_le_C

lemma up_q_S_plus_z_pow_C_bound {z : ℕ} [Fact (2 ≤ z)] (Γ : growth_data_sorting_network_permutation_bounds (Fin z) z) : (Γ.up q).S + z ^ C ≤ C * (Γ.S + z ^ C) := by
  have hz : z ^ q ≤ z ^ C := pow_le_pow_of_le_sorting_network_permutation_bounds h.q_le_C
  have hq : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  calc (Γ.up q).S + z ^ C = 2 ^ q * (Γ.S + z ^ q) + 1 * (0 + z ^ C) := by simp [growth_data_sorting_network_permutation_bounds.up, growth_data_sorting_network_permutation_bounds.S_bound]
    _ ≤ 2 ^ q * (Γ.S + z ^ C) + 2 ^ q * (Γ.S + z ^ C) := by gcongr; exact Nat.zero_le _
    _ = 2 * 2 ^ q * (Γ.S + z ^ C) := by ring
    _ ≤ C * (Γ.S + z ^ C) := Nat.mul_le_mul_right _ h.two_pow_q_le_C

lemma c_bound {z : ℕ} [Fact (2 ≤ z)] (Γ : growth_data_sorting_network_permutation_bounds (Fin z) z) : Γ.S_bound c ≤ C * (Γ.S + z ^ C) := by
  have hq : c ≤ q := by have := h.reset; omega
  exact (gamma_monotone_bounded_approximation_arrays hq).trans ((Nat.le_add_right _ _).trans (h.up_q_S_plus_z_pow_C_bound Γ))

end rational_point_constants_structure

structure algorithm_parameter_constraint_structure (𝒜 : augmented_filter_structure) (C e I nR K param_b_n_k_product s B : ℕ) (x : ℝ) : Prop where
  k_add_bound : 𝒜.k + e * I ≤ 𝒜.km
  load : C ^ I * (K + 2) ≤ 𝒜.z
  finite_invariant_set_exists_valuation_homogeneous_polynomials_3 : C ^ I * param_b_n_k_product < 2 ^ s
  nodes : x ≤ B
  index : nR + C * I * B * 𝒜.z ≤ 𝒜.nb
  size : C ^ (I + 1) * B * (𝒜.Γ.S + 𝒜.z ^ C) ≤ 𝒜.nb
  count_below_r : (C * 2 ^ I * (𝒜.z * 𝒜.σ₁) : ℕ) ≤ x

namespace algorithm_parameter_constraint_structure
variable {𝒜 : augmented_filter_structure} {c q C e I nR K param_b_n_k_product s B : ℕ} {x : ℝ} (hc : rational_point_constants_structure c q C)
  (sd : algorithm_parameter_constraint_structure 𝒜 C e (I + 1) nR K param_b_n_k_product s B x)
include hc sd

omit sd in
lemma nR_c_c8_B_z_le_nR_C_I1_B_z (z : ℕ) : nR + c * ((c + 8) * B) * z + C * I * B * z ≤ nR + C * (I + 1) * B * z :=
  calc nR + c * ((c + 8) * B) * z + C * I * B * z ≤ nR + C * B * z + C * I * B * z := by
        have := hc.count_scaled B
        gcongr nR + ?_ * z + _
    _ = nR + C * (I + 1) * B * z := by ring

omit sd in
lemma C_pow_I_c_le_C_pow_I1 : C ^ I * (c * param_b_n_k_product) ≤ C ^ (I + 1) * param_b_n_k_product := by
  rw [pow_succ, mul_assoc]
  gcongr
  exact (Nat.le_add_right _ _).trans hc.norm_add_le_of_le_padic_norm_bounds_and_embeddings

lemma bound_c_power_i_times_expr_le_z : C ^ I * (c * (K + 1) + 2) ≤ 𝒜.z := by
  refine le_trans ?_ sd.load
  rw [pow_succ, mul_assoc]
  exact Nat.mul_le_mul_left _ (hc.sum_weighted_bound K)

lemma move (s' : ℕ) : feasibility_condition_bounded_approximation_arrays 𝒜 c nR K param_b_n_k_product (s + s') ((c + 8) * B) x where
  load := by
    have := Nat.le_mul_of_pos_left (c * (K + 1) + 2) (hc.C_pow_I_positive I)
    have := sd.bound_c_power_i_times_expr_le_z hc
    omega
  finite_invariant_set_exists_valuation_homogeneous_polynomials_3 := ((Nat.le_mul_of_pos_left _ (hc.C_pow_I_positive I)).trans (C_pow_I_c_le_C_pow_I1 hc)).trans_lt
    (sd.finite_invariant_set_exists_valuation_homogeneous_polynomials_3.trans_le (pow_two_mono_sorting_network_permutation_bounds (Nat.le_add_right _ _)))
  nodes := sd.nodes.trans (Nat.cast_le.2 (Nat.le_mul_of_pos_left _ (by omega)))
  index := (Nat.le_add_right _ _).trans ((nR_c_c8_B_z_le_nR_C_I1_B_z hc _).trans sd.index)
  size :=
    calc c * ((c + 8) * B) * 𝒜.Γ.S_bound c ≤ C * B * (C * (𝒜.Γ.S + 𝒜.z ^ C)) :=
          Nat.mul_le_mul (hc.count_scaled B) (hc.c_bound _)
      _ = C ^ 2 * B * (𝒜.Γ.S + 𝒜.z ^ C) := by ring
      _ ≤ C ^ (I + 1 + 1) * B * (𝒜.Γ.S + 𝒜.z ^ C) := by
          gcongr
          exacts [le_trans (by omega) hc.norm_add_le_of_le_padic_norm_bounds_and_embeddings, by omega]
      _ ≤ 𝒜.nb := sd.size
  count_below_r := by
    refine le_trans (Nat.cast_le.2 (Nat.mul_le_mul_right _ ?_)) sd.count_below_r
    exact ((Nat.le_add_right _ _).trans hc.norm_add_le_of_le_padic_norm_bounds_and_embeddings).trans (Nat.le_mul_of_pos_right _ (by positivity))

lemma hensel_derivative_val_one_factorization : algorithm_parameter_constraint_structure ((𝒜.next e).up q) C e I (nR + c * ((c + 8) * B) * 𝒜.z) (c * (K + 1)) (c * param_b_n_k_product) s B (x / 2) where
  k_add_bound := by simpa only [mul_add_one, add_assoc, add_comm e] using sd.k_add_bound
  load := bound_c_power_i_times_expr_le_z (𝒜 := 𝒜) hc sd
  finite_invariant_set_exists_valuation_homogeneous_polynomials_3 := (C_pow_I_c_le_C_pow_I1 hc).trans_lt sd.finite_invariant_set_exists_valuation_homogeneous_polynomials_3
  nodes := by
    have hx : 0 ≤ x := (Nat.cast_nonneg _).trans sd.count_below_r
    linarith [sd.nodes]
  index := (nR_c_c8_B_z_le_nR_C_I1_B_z hc _).trans sd.index
  size :=
    calc C ^ (I + 1) * B * ((𝒜.Γ.up q).S + 𝒜.z ^ C) ≤ C ^ (I + 1) * B * (C * (𝒜.Γ.S + 𝒜.z ^ C)) :=
          Nat.mul_le_mul_left _ (hc.up_q_S_plus_z_pow_C_bound _)
      _ = C ^ (I + 1 + 1) * B * (𝒜.Γ.S + 𝒜.z ^ C) := by ring
      _ ≤ 𝒜.nb := sd.size
  count_below_r := by
    have count_below_r := sd.count_below_r
    push_cast at count_below_r ⊢
    rw [pow_succ] at count_below_r
    linarith

end algorithm_parameter_constraint_structure

private lemma quadratic_bound_halving {c : ℕ} {l x : ℝ} (hl : l ≤ 1 / 8) :
    l * ((c + 8) * x) ^ 2 + c * x ^ 2 ≤ ((c + 8) * (x / 2)) ^ 2 := by
  have hc : (0 : ℝ) ≤ c := c.cast_nonneg
  calc l * ((c + 8) * x) ^ 2 + c * x ^ 2 ≤ 1 / 8 * ((c + 8) * x) ^ 2 + 1 / 8 * (c + 8) ^ 2 * x ^ 2 := by
        gcongr
        nlinarith [sq_nonneg (c : ℝ)]
    _ = ((c + 8) * (x / 2)) ^ 2 := by ring

lemma inductive_step_condition_bounded_approximation_arrays.quantize_step {c q C e f I : ℕ} {l w : ℝ} (h : inductive_step_condition_bounded_approximation_arrays hyp D D e l w 0 c f) (hl : l ≤ 1 / 8) (hw : w ≤ 1 / 2)
    (hc : rational_point_constants_structure c q C) {𝒜 : augmented_filter_structure} {nR N K param_b_n_k_product s s' B : ℕ} {x : ℝ} (ok : 𝒜.valid_encoding_structure_conditional_midpoint_protocol) (hy : 𝒜.wellformedness_conditions hyp)
    (sd : algorithm_parameter_constraint_structure 𝒜 C e (I + 1) nR K param_b_n_k_product s B x) (H : T_structure 𝒜 0 D nR N K param_b_n_k_product (s + s' + f) x (((c + 8) * x) ^ 2)) :
    T_structure ((𝒜.next e).up q) 0 D (nR + c * ((c + 8) * B) * 𝒜.z) (N + c * ((c + 8) * B)) (c * (K + 1)) (c * param_b_n_k_product) (s + s')
      (x / 2) (((c + 8) * (x / 2)) ^ 2) := by
  have hx := H.predicate_implies_nonneg
  have k_add_bound : 𝒜.k + e ≤ 𝒜.km := le_trans (by rw [mul_add_one]; omega) sd.k_add_bound
  have probabilistic_bound_universal_sigma : ((c + 8) * x) ^ 2 ≤ ((c + 8) * B : ℕ) ^ 2 := by
    push_cast
    gcongr
    exact sd.nodes
  have normalized_aeval := h 𝒜 nR N K param_b_n_k_product (s + s') ((c + 8) * B) x _ ok hy k_add_bound (sd.move hc s') probabilistic_bound_universal_sigma H
  exact (normalized_aeval.up (sd.move hc s').load hc.reset).mono le_rfl le_rfl le_rfl le_rfl le_rfl (by nlinarith) (quadratic_bound_halving hl)

lemma inductive_step_condition_bounded_approximation_arrays.iterate_preserves {c q C e f : ℕ} {l w : ℝ} (h : inductive_step_condition_bounded_approximation_arrays hyp D D e l w 0 c f) (hl : l ≤ 1 / 8) (hw : w ≤ 1 / 2)
    (hc : rational_point_constants_structure c q C) (I : ℕ) : ∀ (𝒜 : augmented_filter_structure) (nR N K param_b_n_k_product s B k' : ℕ) (x : ℝ), 𝒜.valid_encoding_structure_conditional_midpoint_protocol → 𝒜.wellformedness_conditions hyp →
    k' = 𝒜.k + e * I → algorithm_parameter_constraint_structure 𝒜 C e I nR K param_b_n_k_product s B x → T_structure 𝒜 0 D nR N K param_b_n_k_product (s + f * I) x (((c + 8) * x) ^ 2) →
    ∃ Γ : growth_data_sorting_network_permutation_bounds (Fin 𝒜.z) 𝒜.z, Γ.S ≤ C ^ I * (𝒜.Γ.S + 𝒜.z ^ C) ∧
      T_structure { 𝒜 with k := k', Γ := Γ } 0 D (nR + C * I * B * 𝒜.z) (N + C * I * B) (𝒜.z - 1) (C ^ I * param_b_n_k_product) s
        (x / 2 ^ I) (((c + 8) * x / 2 ^ I) ^ 2) := by
  induction I with
  | zero =>
    rintro 𝒜 nR N K param_b_n_k_product s B _ x _ _ rfl sd H
    have load := sd.load
    rw [pow_zero, one_mul] at load
    exact ⟨𝒜.Γ, by simp, H.mono le_rfl (Nat.le_add_right _ _) (Nat.le_add_right _ _) (by omega) (by simp) (by simp)
      (by simp)⟩
  | succ I ih =>
    intro 𝒜 nR N K param_b_n_k_product s B k' x ok hy hk sd H
    obtain ⟨Γ, hΓ, H'⟩ := ih ((𝒜.next e).up q) _ _ _ _ s B k' (x / 2) ok hy
      (by simp only [hk, mul_add_one, add_assoc, add_comm e]) (sd.hensel_derivative_val_one_factorization hc)
      (h.quantize_step hl hw hc ok hy sd (by rwa [add_assoc]))
    refine ⟨Γ, hΓ.trans ?_, H'.mono le_rfl (algorithm_parameter_constraint_structure.nR_c_c8_B_z_le_nR_C_I1_B_z hc _) ?_ le_rfl (algorithm_parameter_constraint_structure.C_pow_I_c_le_C_pow_I1 hc)
      (le_of_eq (by ring)) (le_of_eq (by ring))⟩
    · rw [pow_succ, mul_assoc]
      exact Nat.mul_le_mul_left _ (hc.up_q_S_plus_z_pow_C_bound _)
    · simpa only [mul_one] using algorithm_parameter_constraint_structure.nR_c_c8_B_z_le_nR_C_I1_B_z (nR := N) (I := I) (B := B) hc 1

lemma inductive_step_condition_bounded_approximation_arrays.complement_implies_zeta_complement {c e f : ℕ} {l w : ℝ} (h : inductive_step_condition_bounded_approximation_arrays hyp D D e l w 0 c f) (hl : l ≤ 1 / 8) (hw : w ≤ 1 / 2) :
    ∃ C, specialization_data_local_embedding_approximation hyp D C f e := by
  obtain ⟨C, hc⟩ : ∃ C, rational_point_constants_structure c (2 * c + 412) C := ⟨_, le_rfl, rfl⟩
  refine ⟨C, fun I 𝒜 nR N K param_b_n_k_product s B ok hy k_add_bound load finite_invariant_set_exists_valuation_homogeneous_polynomials_3 index size count_below_r H => ?_⟩
  have start : (B : ℝ) ^ 2 ≤ ((c + 8) * B) ^ 2 := by
    gcongr
    exact le_mul_of_one_le_left B.cast_nonneg (by linarith [c.cast_nonneg (α := ℝ)])
  obtain ⟨Γ, hΓ, H'⟩ := h.iterate_preserves hl hw hc I 𝒜 nR N K param_b_n_k_product s B _ B ok hy rfl
    ⟨k_add_bound, load, finite_invariant_set_exists_valuation_homogeneous_polynomials_3, le_rfl, index, size, Nat.cast_le.2 count_below_r⟩
    (H.mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl start)
  refine ⟨Γ, hΓ, H'.mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl ?_⟩
  gcongr
  exact_mod_cast hc.norm_add_le_of_le_padic_norm_bounds_and_embeddings

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.bounded_approximation_arrays
