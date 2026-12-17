import Proofs.lattice_reduction_bounds
import Proofs.complexity_growth_bound
import Proofs.witt_vector_bound_composition
import Proofs.power_of_two_bounds_3
import Proofs.height_orthogonal_approximation
import Proofs.finite_place_norm_logs
import Proofs.counting_recurrence_bounds
import Proofs.volume_bound_restatement
import Proofs.place_height_matrix_bound
import Proofs.house_determinant_bound
import Proofs.place_ideal_product_bound
import Proofs.witt_filtration_existence
import Proofs.norm_ball_weighted_bounds
import Proofs.witt_vector_arithmetic_bound
import Proofs.witt_vector_approximation_6
import Proofs.valuation_frobenius_bounds
import Proofs.witt_vector_polynomial
import Proofs.abc_inequality_coprime

namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.witt_vector_filtration_2
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open power_of_two_bounds_2 E E.hydra_growth_complexity_bounds

theorem base_case_reduction_predicate : define_reduction_predicate five_argument_degree_bound :=
  main_proposition_proof _ _ _ main_result_unconditional_witt_vector_filtration_2
    (trivial_implication_witt_vector_filtration_2 (partial_fraction_decomposition_main_polynomial_system_degree_bounds uniform_approximation_bound_by_degree_height_and_lattice_definitions norm_height_bound_proof))
    (orthogonal_vector_height_bound hilbert_matrix_orthogonal_vector_proportionality height_reduction_two_coordinates_exists main_result_instance_polynomial_system_degree_bounds_3) base_case_bound_property_instance
        second_stage_bound_main_result norm_height_bound_proof

theorem combine_conjectures_to_existence (aux : main_witt_vector_conjecture) (adjoin_subalgebra : evaluation_factorization_conjecture) : main_existence_statement_witt_vector_filtration_2 :=
  main_hypothesis_chain_c_step (main_hypothesis_chain_a_witt_vector_filtration_2_2 aux adjoin_subalgebra differential_operator_height_bound_polynomial_system_degree_bounds_2 proves_main_lemma_statement
      frobenius_constant_coeff_ideal_membership_holds
    main_result_witt_vector_unconditional ideal_containment_final_result) main_result_instance_polynomial_system_degree_bounds_2
        witt_vector_identity_proof
    frobenius_constant_coeff_ideal_membership_holds

def bound_function_def_witt_vector_filtration_2 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ :=
  adjusted_parameter_sum (shifted_bound_function_height_and_lattice_definitions fun N q d t u => (2 ^ height_bound_witt_vector_filtration_2 N q d t u + 1) * (five_argument_degree_bound N q d t u + 1))

theorem derive_height_bound_from_existence (alg : main_existence_statement_witt_vector_filtration_2) : main_height_bound_statement_height_and_lattice_definitions bound_function_def_witt_vector_filtration_2 := by
  refine base_implies_transformed_property _ (strengthened_implies_base_approximation _
      (main_bound_composition_witt_vector_filtration_2 (fun N q d t u hN hd => ?_)
    main_result_proof_3 degree_bound_statement_instance discriminant_log_bound_holds base_case_reduction_predicate alg))
  obtain ⟨hL, hR, hs, hm, -⟩ := degree_bound_statement_instance N q d t u hN hd
  have bound := opaque_bound (N := N) (q := q) (d := d) (t := t) (u := u) (by omega)
  have card : Fintype.card (variable_type_height_and_lattice_definitions N q d) < Fintype.card (index_type_injections N q d) := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have h : grand_bound_to_the_eight N q d t u ≤ 5 * grand_bound_to_the_eight N q d t u ^ 2 :=
    (Nat.le_self_pow (by norm_num) _).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  generalize 5 * grand_bound_to_the_eight N q d t u ^ 2 = k at bound h ⊢
  have sq : k * k ≤ number_field_height_witt.combined_degree_bound_number_field_height_witt k :=
      sq k ▸ number_field_height_witt.shift_map_composition_number_field_height_witt.1 k
  have hk := (Nat.le_mul_self k).trans sq
  have pos := Nat.mul_pos ((Nat.zero_le _).trans_lt card) hd
  refine monotone_height_and_lattice_definitions_2 (number_field_height_witt.shift_map_composition_number_field_height_witt.2 d _ _ _ _ k _ _ (by omega)
      (by omega) (by omega) (Nat.succ_pos _) (by omega) (by omega)
    (multisorted_complexity_relation _ _ Unit _ _ _ _ (by rw [Fintype.card_prod, Fintype.card_fin]) ?_ pos pos
      ((Nat.mul_le_mul (by omega) (by omega)).trans sq) (Nat.succ_pos _) (by omega) (by omega)))
    (((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (by omega))).trans bound) bound
  rw [Fintype.card_prod, Fintype.card_fin]
  exact Nat.mul_le_mul_right d card.le

private theorem exponential_double_power_equiv_structure {x a y : ℕ} (h : x ≤ 2 ^ a) (ha : a ≤ 2 ^ y) : equiv_structure 0 y 0 x :=
  h.trans (Nat.pow_le_pow_right two_pos ha)

theorem bound_function_witt_vector_filtration_2 {N q d t u y : ℕ} (hN : 1 ≤ N) (hy : 20 ≤ y)
    (h : height_bound_witt_vector_filtration_2 N q d (2 * t + 1) u ≤ 2 ^ y) : equiv_structure 0 y 14 (bound_function_def_witt_vector_filtration_2 N q d t u) := by
  have s := size_constraints_satisfied (q := q) (d := d) (t := 2 * t + 1) (u := u) hN
  obtain ⟨s₁, s₂⟩ := double_inequality_scaled_volume_sandwich (q := q) (d := d) (t := 2 * t + 1) (u := u) hN
  have c := @tower_bound_large_y 0 y hy
  have hQ := exponential_double_power_equiv_structure le_rfl h
  rw [height_bound_witt_vector_filtration_2] at h
  have hC := exponential_double_power_equiv_structure (y := y) (s.sequence_selector_def scaled_volume_lower_bound_witt_vector_filtration_2).2 (by omega)
  have hu := exponential_double_power_equiv_structure (y := y) s.U_bound_by (by omega)
  have hd := exponential_double_power_equiv_structure (y := y) ((Nat.le_succ d).trans s.degree_index_bound) (by omega)
  have hN' := exponential_double_power_equiv_structure (y := y) s.lattice_norm_exp_bound (by omega)
  have hr := exponential_double_power_equiv_structure (y := y) s.r_le (by omega)
  have ht := (exponential_double_power_equiv_structure (y := y) s.neighborhood_ordering_transitivity (by omega)).add (c 1)
  exact equiv_structure.mono ((((((hQ.add (c 1)).mul (hC.add (c 1))).add (hu.add (c 1))).add
      (((c 6).mul (hd.pow 2)).mul
    (hN'.pow 2))).add (ht.weight_dominate (by omega))).add ((((c 8).mul hN').mul hr).mul ht)) (by decide)

theorem main_complexity_inequality {n R d t : ℕ} (hn : 2 ≤ n) : composite_function_stage1 bound_function_def_witt_vector_filtration_2 six_times_product_bound
    (exp_poly_linear_combo two_d_times_d_plus_one)
    (cubic_exp_bound six_times_product_bound) (fun _ _ d => d) two_d_plus_two n R d t ≤ complexity_bound_exp n R d t := by
  obtain ⟨W, hW⟩ : ∃ W, W = (d + 1) ^ 7 * (t + 1) ^ 6 * (Nat.log 2 ((d + 1) * (t + 1)) + 1) ^ 7 :=
      ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = (16 * (n + R + 1)) ^ (3 * n + 38) * W := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = 109 + (Nat.log 2 G + 1) := ⟨_, rfl⟩
  have W₁ : (d + 1) * (t + 1) ≤ W := hW ▸ (Nat.mul_le_mul (Nat.le_self_pow (by norm_num) _)
    (Nat.le_self_pow (by norm_num) _)).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have W₂ : d + t + 1 ≤ W := le_trans (by nlinarith only [Nat.zero_le (d * t)]) W₁
  have g₁ : (n + R + 1) ^ 2 ≤ G := hG ▸ ((Nat.pow_le_pow_left (by omega) 2).trans
    (Nat.pow_le_pow_right (by omega) (by omega))).trans (Nat.le_mul_of_pos_right _ (by omega))
  have g₂ : W ≤ G := hG ▸ Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
  have g₃ : n * n + R * n + 2 * n + R ≤ (n + R + 1) ^ 2 := by
    nlinarith only [Nat.zero_le (R * R), Nat.zero_le (R * n)]
  have s₁ : n ^ 2 * (t + 1) - 1 + 1 = n ^ 2 * (t + 1) :=
      Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity))
  have s₂ := Nat.sub_add_cancel (show 1 ≤ 2 * (n + R + 1) * (n ^ 2 * (t + 1)) from Nat.succ_le_of_lt
      (by positivity))
  have G₁ : 2 ^ 109 * G ≤ 2 ^ y := by
    rw [hy, pow_add]
    exact Nat.mul_le_mul_left _ (Nat.lt_pow_succ_log_self one_lt_two G).le
  have h : ∀ N t' u, 1 ≤ N → N ≤ 2 ^ n → t' + 1 ≤ 2 * (n + R + 1) * (n ^ 2 * (t + 1)) →
      u ≤ 2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) →
          equiv_structure 0 y 14 (bound_function_def_witt_vector_filtration_2 N (R ^ n) d t' u) :=
    fun N t' u h₁ h₂ h₃ h₄ => bound_function_witt_vector_filtration_2 h₁ (by omega)
      ((opaque_function_polynomial_bound hn h₁ h₂ (by linarith only [h₃]) h₄).trans (by rwa [← hW, ← hG]))
  generalize bound_function_def_witt_vector_filtration_2 = good_element_condition_valuation_integrality_spectral_2 at h
  have sum := Finset.sum_le_card_nsmul (Finset.range n) _ _ fun k hk => h (n.choose k)
    (2 * (n + R + 1) * (n ^ 2 * (t + 1) - 1 + 1) - 1) _ (Nat.choose_pos (Finset.mem_range.1 hk).le)
    (Nat.choose_le_two_pow n k) (by rw [s₁, s₂]) (Nat.sub_le _ 1)
  rw [Finset.card_range, smul_eq_mul] at sum
  have c := @tower_bound_large_y 0 y (by omega)
  have two : ∀ x : ℕ, x ≤ 2 ^ x := fun _ => Nat.lt_two_pow_self.le
  have pow : ∀ x : ℕ, x ^ n ≤ 2 ^ (x * n) := fun x =>
      (Nat.pow_le_pow_left (two x) n).trans_eq (pow_mul 2 x n).symm
  have hn' := exponential_double_power_equiv_structure (y := y) (two n) (by omega)
  have hR := exponential_double_power_equiv_structure (y := y) (two R) (by omega)
  have ht := exponential_double_power_equiv_structure (y := y) (two t) (by omega)
  have hd := exponential_double_power_equiv_structure (y := y) (two d) (by omega)
  have hq := exponential_double_power_equiv_structure (y := y) (pow R) (by omega)
  have h₂ := exponential_double_power_equiv_structure (y := y) (pow 2) (by omega)
  have h₄ := exponential_double_power_equiv_structure (y := y) (pow 4) (by omega)
  have hF := exponential_double_power_equiv_structure (y := y) ((Nat.factorial_le_pow n).trans (pow n)) (by omega)
  have hS := ((hn'.pow 2).mul (ht.add (c 1))).weight_dominate (Nat.sub_le _ 1)
  have hX := (hn'.mul (show equiv_structure 0 y 14 _ from le_rfl)).weight_dominate sum
  have hM : equiv_structure 0 y 12 (six_times_product_bound n R d) := equiv_structure.mono
    ((c 6).mul ((((hn'.add (c 1)).pow 2).mul ((hd.add (c 1)).pow 2)).mul ((hq.add hd).add (c 2))))
        (by decide)
  have hΓ := equiv_structure.mono (c' := 30)
    (((((((hM.add (((h₂.mul hn').add (hn'.pow 2)).add
        (hn'.mul (((c 2).mul hd).mul (hd.add (c 1)))))).add (c 1)).mul
    (((hn'.add hR).add (c 2)).pow 2)).mul (hd.add (c 1))).mul (hF.add (c 1))).mul
        (hS.add (c 1))).mul ((c 1).add
    hX)) (by decide)
  refine le_trans (equiv_structure.mono (c' := 40)
    ((((((c 8).mul (hn'.pow 2)).mul (ht.add (c 1))).mul
        (((((((hM.add ((hn'.mul hM).add ((((c 16).mul (hq.add (c
    1))).mul h₂).mul ((hn'.add (c 1)).pow 3)))).add (((c 2).mul hd).add (c 2))).add (c 1)).mul
        (hd.add (c 1))).mul
    ((hn'.add hR).add (c 1))).mul (hd.add (c 1))).mul (hq.add (c 1)))).mul (hΓ.add (c 1))).add
        ((h₄.mul hn').mul
    ((((c 2).mul hd).add hn').add (c 1)))) (by decide))
    (Nat.pow_le_pow_right two_pos ?_)
  calc 2 ^ (y + 40) = (2 ^ 5) ^ 30 * 2 ^ Nat.log 2 G := by rw [hy]; ring
    _ ≤ (16 * (n + R + 1)) ^ 32 * G := Nat.mul_le_mul ((Nat.pow_le_pow_left (by omega) 30).trans
        (Nat.pow_le_pow_right (by omega) (by norm_num))) (Nat.pow_log_le_self 2 (by omega))
    _ = _ := by rw [hG, hW, ← mul_assoc, ← pow_add, add_comm 32]

theorem derive_polynomial_growth_condition (aux : main_witt_vector_conjecture) (adjoin_subalgebra : evaluation_factorization_conjecture) : poly_growth_condition :=
  fun n R d t hn K _ _ hd L T h_infinite_place main_upper_bound_expression hF x hx h₁ h₂ =>
    explicit_bound_from_heights (derive_height_bound_from_existence (combine_conjectures_to_existence aux adjoin_subalgebra)) is_polynomial_system_degree_bounds
        final_namespace_assembly
    diophantine_approximation_existence_holds log_product_bound_via_six_times_product lattice_reduction_bound_via_exp_poly_combo implies_polynomial_system_degree_bounds determinant_valuation_bound_polynomial_system_degree_bounds_3 determinant_ultrametric_bound_polynomial_system_degree_bounds_3 minor_orthogonality_existence_main_result span_equality_bound_via_cubic_exp
    opaque_main_result_polynomial_system_degree_bounds orthogonal_vector_height_bound_polynomial_system_degree_bounds_3 degree_function_property
        integral_scaling_property main_result_height_axioms_conjunction
    n R d t hn K hd L T h_infinite_place main_upper_bound_expression hF x hx h₁ (lt_of_le_of_lt
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (main_complexity_inequality hn))
      (zero_le_one.trans (main_result_height_axioms_conjunction.2.2.2.2.2.2.1 K n R L T).2.2.2)) h₂)

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.witt_vector_filtration_2
