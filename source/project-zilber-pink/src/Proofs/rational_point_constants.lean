module

public import Proofs.bounded_approximation_arrays_6

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays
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

lemma two_pow_q_leq_C : 2 * 2 ^ q ≤ C := by
  rw [h.eq]; exact Nat.le_add_right _ _
lemma c_times_c_plus_8_leq_C : c * (c + 8) ≤ C := by
  rw [h.eq]; exact Nat.le_add_left _ _
lemma q_leq_C : q ≤ C := by
  have := h.two_pow_q_leq_C; have : q < 2 ^ q := Nat.lt_two_pow_self; omega
lemma l_function_monotone_under_subsets : c + 8 ≤ C := by
  have := h.q_leq_C; have := h.reset; omega
lemma C_pow_pos (I : ℕ) : 0 < C ^ I :=
  Nat.pow_pos (by have := h.l_function_monotone_under_subsets; omega)

lemma K_bound (K : ℕ) : c * (K + 1) + 2 ≤ C * (K + 2) := by
  have := h.l_function_monotone_under_subsets; nlinarith

lemma B_bound (B : ℕ) : c * ((c + 8) * B) ≤ C * B := by
  rw [← mul_assoc]; exact Nat.mul_le_mul_right B h.c_times_c_plus_8_leq_C

lemma up_S_plus_z_pow_C_le_C_S_plus_z_pow_C {z : ℕ} [Fact (2 ≤ z)] (Γ : growth_data_sorting_network_permutation_bounds (Fin z) z) :
    (Γ.up q).S + z ^ C ≤ C * (Γ.S + z ^ C) := by
  show 2 ^ q * (Γ.S + z ^ q) + z ^ C ≤ _
  have h1 := Nat.mul_le_mul_left (2 ^ q) (Nat.add_le_add_left (real_pow_mono_int (z := z) h.q_leq_C) Γ.S)
  have h2 : z ^ C ≤ 2 ^ q * (Γ.S + z ^ C) :=
    (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have h3 := Nat.mul_le_mul_right (Γ.S + z ^ C) h.two_pow_q_leq_C
  rw [mul_assoc] at h3; omega

lemma and_le_E6 {z : ℕ} [Fact (2 ≤ z)] (Γ : growth_data_sorting_network_permutation_bounds (Fin z) z) : Γ.weight_function_sieve_bilinear_intersection_axioms c ≤ C * (Γ.S + z ^ C) :=
  (sorting_network_permutation_bounds.and_le_E6 (Γ := Γ) (by have := h.reset; omega : c ≤ q)).trans
    ((Nat.le_add_right _ _).trans (h.up_S_plus_z_pow_C_le_C_S_plus_z_pow_C Γ))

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
lemma nR_c8B_z_CIBz_le_nR_C_I_plus_1_B_z (z : ℕ) :
    nR + c * ((c + 8) * B) * z + C * I * B * z ≤ nR + C * (I + 1) * B * z := by
  have := Nat.mul_le_mul_right z (hc.B_bound B)
  have e : C * (I + 1) * B * z = C * I * B * z + C * B * z := by ring
  omega

omit sd in
lemma C_pow_I_times_c_w_leq_C_pow_I1_times_w : C ^ I * (c * param_b_n_k_product) ≤ C ^ (I + 1) * param_b_n_k_product := by
  rw [pow_succ, mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by have := hc.l_function_monotone_under_subsets; omega))

lemma C_pow_I_times_c_K1_plus_2_leq_Az : C ^ I * (c * (K + 1) + 2) ≤ 𝒜.z :=
  calc _ ≤ C ^ I * (C * (K + 2)) := Nat.mul_le_mul_left _ (hc.K_bound K)
    _ = C ^ (I + 1) * (K + 2) := by ring
    _ ≤ _ := sd.load

lemma move (s' : ℕ) : feasibility_condition_bounded_approximation_arrays 𝒜 c nR K param_b_n_k_product (s + s') ((c + 8) * B) x where
  load := lt_of_lt_of_le (by omega)
    ((Nat.le_mul_of_pos_left _ (hc.C_pow_pos I)).trans (C_pow_I_times_c_K1_plus_2_leq_Az hc sd))
  finite_invariant_set_exists_valuation_homogeneous_polynomials_3 := ((Nat.le_mul_of_pos_left _ (hc.C_pow_pos I)).trans (C_pow_I_times_c_w_leq_C_pow_I1_times_w hc)).trans_lt
    (sd.finite_invariant_set_exists_valuation_homogeneous_polynomials_3.trans_le (Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)))
  nodes := sd.nodes.trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (by omega)))
  index := (Nat.le_add_right _ _).trans ((nR_c8B_z_CIBz_le_nR_C_I_plus_1_B_z hc _).trans sd.index)
  size := calc _ ≤ C * B * (C * (𝒜.Γ.S + 𝒜.z ^ C)) :=
        Nat.mul_le_mul (hc.B_bound B) (hc.and_le_E6 _)
      _ = C ^ 2 * B * (𝒜.Γ.S + 𝒜.z ^ C) := by ring
      _ ≤ C ^ (I + 1 + 1) * B * (𝒜.Γ.S + 𝒜.z ^ C) := by
        have := hc.l_function_monotone_under_subsets; gcongr <;> omega
      _ ≤ _ := sd.size
  count_below_r := le_trans (by exact_mod_cast Nat.mul_le_mul_right _ ((Nat.le_add_right c 8).trans
    (hc.l_function_monotone_under_subsets.trans (Nat.le_mul_of_pos_right _ (by positivity))))) sd.count_below_r

lemma approximate_function : algorithm_parameter_constraint_structure ((𝒜.next e).up q) C e I (nR + c * ((c + 8) * B) * 𝒜.z) (c * (K + 1))
    (c * param_b_n_k_product) s B (x / 2) where
  k_add_bound := by have := sd.k_add_bound; rw [mul_add_one] at this; show 𝒜.k + e + e * I ≤ 𝒜.km; omega
  load := (C_pow_I_times_c_K1_plus_2_leq_Az hc sd).trans le_rfl
  finite_invariant_set_exists_valuation_homogeneous_polynomials_3 := (C_pow_I_times_c_w_leq_C_pow_I1_times_w hc).trans_lt sd.finite_invariant_set_exists_valuation_homogeneous_polynomials_3
  nodes := by have := (Nat.cast_nonneg _).trans sd.count_below_r; linarith [sd.nodes]
  index := (nR_c8B_z_CIBz_le_nR_C_I_plus_1_B_z hc _).trans sd.index
  size := calc _ ≤ C ^ (I + 1) * B * (C * (𝒜.Γ.S + 𝒜.z ^ C)) :=
        Nat.mul_le_mul_left _ (hc.up_S_plus_z_pow_C_le_C_S_plus_z_pow_C _)
      _ = C ^ (I + 1 + 1) * B * (𝒜.Γ.S + 𝒜.z ^ C) := by ring
      _ ≤ _ := sd.size
  count_below_r := by
    have := sd.count_below_r; show ((C * 2 ^ I * (𝒜.z * 𝒜.σ₁) : ℕ) : ℝ) ≤ x / 2
    rw [pow_succ] at this; push_cast at this ⊢; linarith

end algorithm_parameter_constraint_structure

private lemma quadratic_bound_with_half {c : ℕ} {l x : ℝ} (hl : l ≤ 1 / 8) :
    l * ((c + 8) * x) ^ 2 + c * x ^ 2 ≤ ((c + 8) * (x / 2)) ^ 2 := by
  nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg ((c + 8) * x)), sq_nonneg ((c : ℝ) * x),
    sq_nonneg x, c.cast_nonneg (α := ℝ)]

lemma inductive_step_property_bounded_approximation_arrays.quantize_step {c q C e f I : ℕ} {l w : ℝ} (h : inductive_step_property_bounded_approximation_arrays hyp D D e l w 0 c f) (hl : l ≤ 1 / 8)
    (hw : w ≤ 1 / 2) (hc : rational_point_constants_structure c q C) {𝒜 : augmented_filter_structure} {nR N K param_b_n_k_product s s' B : ℕ} {x : ℝ}
    (ok : 𝒜.base_change_data) (hy : 𝒜.lie_submodule_congruence_data hyp) (sd : algorithm_parameter_constraint_structure 𝒜 C e (I + 1) nR K param_b_n_k_product s B x)
    (H : integer_matrix_properties 𝒜 0 D nR N K param_b_n_k_product (s + s' + f) x (((c + 8) * x) ^ 2)) :
    integer_matrix_properties ((𝒜.next e).up q) 0 D (nR + c * ((c + 8) * B) * 𝒜.z) (N + c * ((c + 8) * B))
      (c * (K + 1)) (c * param_b_n_k_product) (s + s') (x / 2) (((c + 8) * (x / 2)) ^ 2) := by
  have hx := H.nonneg_param
  have mv := algorithm_parameter_constraint_structure.move hc sd s'
  refine ((h 𝒜 nR N K param_b_n_k_product (s + s') ((c + 8) * B) x _ ok hy ?_ mv ?_ H).up mv.load hc.reset).mono
    le_rfl le_rfl le_rfl le_rfl le_rfl (by nlinarith) (quadratic_bound_with_half hl)
  · exact (Nat.add_le_add_left (Nat.le_mul_of_pos_right e I.succ_pos) _).trans sd.k_add_bound
  · have h1 : (c + 8 : ℝ) * x ≤ (c + 8) * B := mul_le_mul_of_nonneg_left sd.nodes (by positivity)
    have h0 : 0 ≤ (c + 8 : ℝ) * x := mul_nonneg (by positivity) hx
    push_cast; nlinarith

lemma inductive_step_property_bounded_approximation_arrays.iterative_update_exists_gamma {c q C e f : ℕ} {l w : ℝ} (h : inductive_step_property_bounded_approximation_arrays hyp D D e l w 0 c f) (hl : l ≤ 1 / 8)
    (hw : w ≤ 1 / 2) (hc : rational_point_constants_structure c q C) (I : ℕ) :
    ∀ (𝒜 : augmented_filter_structure) (nR N K param_b_n_k_product s B k' : ℕ) (x : ℝ), 𝒜.base_change_data → 𝒜.lie_submodule_congruence_data hyp →
    k' = 𝒜.k + e * I → algorithm_parameter_constraint_structure 𝒜 C e I nR K param_b_n_k_product s B x →
    integer_matrix_properties 𝒜 0 D nR N K param_b_n_k_product (s + f * I) x (((c + 8) * x) ^ 2) →
    ∃ Γ : growth_data_sorting_network_permutation_bounds (Fin 𝒜.z) 𝒜.z, Γ.S ≤ C ^ I * (𝒜.Γ.S + 𝒜.z ^ C) ∧
      integer_matrix_properties { 𝒜 with k := k', Γ := Γ } 0 D (nR + C * I * B * 𝒜.z) (N + C * I * B) (𝒜.z - 1)
        (C ^ I * param_b_n_k_product) s (x / 2 ^ I) (((c + 8) * x / 2 ^ I) ^ 2) := by
  induction I with
  | zero =>
    intro 𝒜 nR N K param_b_n_k_product s B k' x ok hy hk sd H
    subst hk
    refine ⟨𝒜.Γ, by rw [pow_zero, one_mul]; exact Nat.le_add_right _ _, ?_⟩
    have := sd.load
    simp only [mul_zero, add_zero, zero_mul, pow_zero, one_mul, div_one] at H this ⊢
    exact H.mono le_rfl le_rfl le_rfl (by omega) le_rfl le_rfl le_rfl
  | succ I ih =>
    intro 𝒜 nR N K param_b_n_k_product s B k' x ok hy hk sd H
    rw [mul_add_one, ← add_assoc] at H
    obtain ⟨Γ, hΓ, H2⟩ := ih ((𝒜.next e).up q) _ _ _ _ s B k' _ ok hy
      (by rw [hk, mul_add_one]; show _ = 𝒜.k + e + e * I; omega) (sd.approximate_function hc)
      (inductive_step_property_bounded_approximation_arrays.quantize_step h hl hw hc ok hy sd H)
    have hN := algorithm_parameter_constraint_structure.nR_c8B_z_CIBz_le_nR_C_I_plus_1_B_z (nR := N) (B := B) (I := I) hc 1
    simp only [mul_one] at hN
    refine ⟨Γ, hΓ.trans ((Nat.mul_le_mul_left _ (hc.up_S_plus_z_pow_C_le_C_S_plus_z_pow_C _)).trans_eq (by ring)), ?_⟩
    exact H2.mono le_rfl (algorithm_parameter_constraint_structure.nR_c8B_z_CIBz_le_nR_C_I_plus_1_B_z hc _) hN le_rfl (algorithm_parameter_constraint_structure.C_pow_I_times_c_w_leq_C_pow_I1_times_w hc)
      (le_of_eq (by ring)) (le_of_eq (by ring))

lemma inductive_step_property_bounded_approximation_arrays.M_of {c e f : ℕ} {l w : ℝ} (h : inductive_step_property_bounded_approximation_arrays hyp D D e l w 0 c f) (hl : l ≤ 1 / 8)
    (hw : w ≤ 1 / 2) : ∃ C, weight_data_structure_analytic_structural_axioms hyp D C f e := by
  obtain ⟨C, hc⟩ : ∃ C, rational_point_constants_structure c (2 * c + 412) C := ⟨_, le_rfl, rfl⟩
  refine ⟨C, fun I 𝒜 nR N K param_b_n_k_product s B ok hy hk hK hY hR hS hH H => ?_⟩
  have hB : (0 : ℝ) ≤ B := B.cast_nonneg
  obtain ⟨Γ, hΓ, H'⟩ := inductive_step_property_bounded_approximation_arrays.iterative_update_exists_gamma h hl hw hc I 𝒜 nR N K param_b_n_k_product s B _ B ok hy rfl
    ⟨hk, hK, hY, le_rfl, hR, hS, by exact_mod_cast hH⟩
    (H.mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
      (by gcongr; exact le_mul_of_one_le_left hB (by linarith [c.cast_nonneg (α := ℝ)])))
  refine ⟨Γ, hΓ, H'.mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl ?_⟩
  gcongr
  exact_mod_cast hc.l_function_monotone_under_subsets

end
end entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays
