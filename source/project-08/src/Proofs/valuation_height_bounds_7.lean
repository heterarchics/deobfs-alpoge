module
public import Proofs.product_formula_heights
public import Proofs.transcendental_derivation

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial IntermediateField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds Finset

section approximation_condition_weighted_triple_approximation
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem height_nonneg_height_reduction_main_theorem (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem height_trivial_elements_le_zero {x : F} (h : x = 0 ∨ x = 1) : ht x ≤ 0 := by
  rcases h with rfl | rfl <;> simp [ht]

private theorem condition_monotone_in_parameters {t y f : K} {g g' : ℕ} {H H' : ℝ} (h : homogeneous_eval_membership_relation F t y g H f) (hg : g ≤ g')
    (hH : H ≤ H') : homogeneous_eval_membership_relation F t y g' H' f := by
  obtain ⟨A, B, hB, hA, h_l1_norm_height, h_remaining_5, h_m_bound, he⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, h_l1_norm_height.trans hg,
    fun i j => (h_remaining_5 i j).trans hH, fun j => (h_m_bound j).trans hH, he⟩

private theorem valuation_bound_nonneg_heights_valuations_kahler {t y f : K} {g : ℕ} {H : ℝ} (h : homogeneous_eval_membership_relation F t y g H f) : 0 ≤ H := by
  obtain ⟨A, -, -, -, -, h_remaining_5, -, -⟩ := h
  have := h_remaining_5 (A.natDegree + 1) 0
  rwa [coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), coeff_zero, ht, Height.logHeight₁_zero,
    zero_div] at this

private theorem valuation_condition_base_t (t y : K) : homogeneous_eval_membership_relation F t y 1 0 t := by
  refine ⟨C X, 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => height_trivial_elements_le_zero ?_,
    fun j => height_trivial_elements_le_zero ?_, by simp⟩
  · rw [coeff_C]; split_ifs <;> simp
  · rw [coeff_C]; split_ifs
    · rw [coeff_X]; split_ifs <;> simp
    · simp
  · rw [coeff_one]; split_ifs <;> simp

private theorem valuation_condition_base_y (t y : K) : homogeneous_eval_membership_relation F t y 1 0 y := by
  refine ⟨X, 1, one_ne_zero, ⟨natDegree_X_le, fun i => ?_⟩, by simp, fun i j => height_trivial_elements_le_zero ?_,
    fun j => height_trivial_elements_le_zero ?_, by simp⟩
  · rw [coeff_X]; split_ifs <;> simp
  · rw [coeff_X]; split_ifs
    · rw [coeff_one]; split_ifs <;> simp
    · simp
  · rw [coeff_one]; split_ifs <;> simp

private theorem preserved_under_mul_pow {t y f : K} {g j : ℕ} {H : ℝ} (h : homogeneous_eval_membership_relation F t y g H f) (hj : j ≤ g) :
    homogeneous_eval_membership_relation F t y (2 * g) H (t ^ j * f) := by
  have hH : 0 ≤ H := valuation_bound_nonneg_heights_valuations_kahler h
  obtain ⟨A, B, hB, hA, h_l1_norm_height, h_remaining_5, h_m_bound, he⟩ := h
  refine ⟨C (X ^ j) * A, B, hB, ⟨?_, fun i => ?_⟩, h_l1_norm_height.trans (by omega), fun i l => ?_, h_m_bound, ?_⟩
  · exact (natDegree_C_mul_le _ _).trans (hA.1.trans (by omega))
  · rw [coeff_C_mul]
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X_pow]
    have := hA.2 i
    omega
  · rw [coeff_C_mul, coeff_X_pow_mul']
    split_ifs
    · exact h_remaining_5 _ _
    · rw [ht, Height.logHeight₁_zero, zero_div]; exact hH
  · rw [eval₂_mul, eval₂_C, ← he]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, aeval_X]
    ring

omit [NumberField F] in
private theorem aeval_t_in_adjoin_t (O : upper_range_set F K) {t : K} (t_in_o : t ∈ O.1) (p : F[X]) : aeval t p ∈ O.1 :=
    by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n c => rw [aeval_monomial]; exact mul_mem (O.2.1 c) (O.1.pow_mem t_in_o n)

omit [NumberField F] in
private theorem eval₂_mem (O : upper_range_set F K) {t y : K} (t_in_o : t ∈ O.1) (h_key_input : y ∈ O.1) (A : F[X][X]) :
    A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y ∈ O.1 := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq => rw [eval₂_add]; exact add_mem hp hq
  | monomial n c => rw [eval₂_monomial]; exact mul_mem (aeval_t_in_adjoin_t O t_in_o c) (O.1.pow_mem h_key_input n)

private theorem approximation_transcendental_denominator (hV : ultrafilter_limit_field_axioms) {t y f : K} {g : ℕ} {H : ℝ} (h : homogeneous_eval_membership_relation F t y g H f)
    (ht : Transcendental F t) : ∃ b : K, b ≠ 0 ∧ homogeneous_eval_membership_relation F t y g H b ∧
      ∀ O : upper_range_set F K, t ∈ O.1 → y ∈ O.1 → valuation_apply_x O b ≠ 0 → f ∈ O.1 := by
  have hH : 0 ≤ H := valuation_bound_nonneg_heights_valuations_kahler h
  obtain ⟨A, B, hB, hA, h_l1_norm_height, h_remaining_5, h_m_bound, he⟩ := h
  have h_b_stable : aeval t B ≠ 0 := fun h0 => ht ⟨B, hB, h0⟩
  refine ⟨aeval t B, h_b_stable, ⟨C B, 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i l => ?_,
    fun l => ?_, by simp⟩, ?_⟩
  · rw [coeff_C]; split_ifs <;> simp [h_l1_norm_height]
  · rw [coeff_C]; split_ifs
    · exact h_m_bound l
    · rw [coeff_zero, diophantine_approximation_height_bounds.ht, Height.logHeight₁_zero, zero_div]; exact hH
  · exact (height_trivial_elements_le_zero (by rw [coeff_one]; split_ifs <;> simp)).trans hH
  · intro O t_in_o h_key_input hb
    obtain ⟨-, -, -, hinv⟩ := (hV F K).1 O
    have hf : f = (aeval t B)⁻¹ * A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y := by
      rw [← he, inv_mul_cancel_left₀ h_b_stable]
    rw [hf]
    exact mul_mem (hinv _ hb) (eval₂_mem O t_in_o h_key_input A)

end approximation_condition_weighted_triple_approximation

section Values
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem valuative_ring_hom_mul (hV : ultrafilter_limit_field_axioms) (O : upper_range_set F K) {a b : K} (ha : a ∈ O.1) (hb : b ∈ O.1)
    :
    valuation_apply_x O (a * b) = valuation_apply_x O a * valuation_apply_x O b := by
  obtain ⟨φ, hφ, -, -⟩ := (hV F K).1 O
  have h := map_mul φ ⟨a, ha⟩ ⟨b, hb⟩
  rw [hφ, hφ, hφ] at h
  exact h

private theorem valuative_ring_hom_div (hV : ultrafilter_limit_field_axioms) (O : upper_range_set F K) {a b : K} (ha : a ∈ O.1) (hb : b ∈ O.1)
    (corollary_Q : valuation_apply_x O b ≠ 0) : b⁻¹ ∈ O.1 ∧ valuation_apply_x O (a / b) = valuation_apply_x O a / valuation_apply_x O b := by
  obtain ⟨-, -, hc, hinv⟩ := (hV F K).1 O
  have main_hypothesis_chain_two_unconditional : b⁻¹ ∈ O.1 := hinv b corollary_Q
  refine ⟨main_hypothesis_chain_two_unconditional, ?_⟩
  have hb' : b ≠ 0 := by
    rintro rfl
    apply corollary_Q
    simpa using hc 0
  have hv1 : valuation_apply_x O (1 : K) = 1 := by simpa using hc 1
  have h1 := valuative_ring_hom_mul hV O hb main_hypothesis_chain_two_unconditional
  rw [mul_inv_cancel₀ hb', hv1] at h1
  rw [div_eq_mul_inv, valuative_ring_hom_mul hV O ha main_hypothesis_chain_two_unconditional, div_eq_mul_inv, eq_inv_of_mul_eq_one_right h1.symm]

end Values

section Counting

private theorem encard_union_le_sum {ι α : Type} (T : Finset ι) (s : ι → Set α) (c : ℕ∞)
    (h : ∀ i ∈ T, (s i).encard ≤ c) : (⋃ i ∈ T, s i).encard ≤ T.card * c := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem ha]
    calc (s a ∪ ⋃ i ∈ T, s i).encard
        ≤ (s a).encard + (⋃ i ∈ T, s i).encard := Set.encard_union_le _ _
      _ ≤ c + T.card * c := add_le_add (h a (Finset.mem_insert_self _ _))
          (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
      _ = ((T.card + 1 : ℕ) : ℕ∞) * c := by push_cast; ring

private theorem nat_degree_matrix_det_bound {F n : Type} [Field F] [Fintype n] [DecidableEq n] (M : Matrix n n
    F[X]) (e : ℕ)
    (h : ∀ i j, (M i j).natDegree ≤ e) : M.det.natDegree ≤ Fintype.card n * e := by
  rw [Matrix.det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine (natDegree_smul_le _ _).trans ?_
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ i, (M (σ i) i).natDegree ≤ ∑ _i : n, e := Finset.sum_le_sum fun i _ => h _ _
    _ = Fintype.card n * e := by simp

end Counting


section Bounds

private theorem iterate_growth_closure (h_alg_indep_basis : growth_hierarchy_axioms_algebraic_independence_bounding) {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) :
    (∀ i j x, i ≤ j → x ≤ G^[i] b → x ≤ G^[j] b) ∧
    (∀ i x y, x ≤ G^[i] b → y ≤ G^[i] b → x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b ∧
      x ^ y ≤ G^[i + 1] b ∧ G x ≤ G^[i + 1] b) ∧ 4 ≤ G^[1] b := by
  obtain ⟨-, -, -, hmono, h_forall_i_2, -⟩ := h_alg_indep_basis G hG
  refine ⟨fun i j x hij hx => hx.trans (hmono i j b b hij le_rfl), fun i x y hx hy => ?_, ?_⟩
  · obtain ⟨h1, h2, h3, -, -, reduction_coordinate_height_dichotomy⟩ := h_forall_i_2 i b x y hx hy
    exact ⟨h1, h2, h3, reduction_coordinate_height_dichotomy⟩
  · rw [Function.iterate_one]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G b := hG.2 b

private theorem count_scaled (h_alg_indep_basis : growth_hierarchy_axioms_algebraic_independence_bounding) {G G' : ℕ → ℕ} (hlift : Lift G G') (g : ℕ) :
    G g + g * G g + g * G g + 2 * g * g * (2 * g) + G (2 * g) + G (G (G (2 * g))) + G (G (G (2 *
        g))) ≤ G' g := by
  obtain ⟨hG, hG'⟩ := hlift
  obtain ⟨up, cl, h4⟩ := iterate_growth_closure h_alg_indep_basis hG g
  have g_at_base : g ≤ G^[0] g := le_rfl
  have g1 : g ≤ G^[1] g := up 0 1 g (by norm_num) g_at_base
  have a1 : G g ≤ G^[1] g := (cl 0 g g g_at_base g_at_base).2.2.2
  have sc_lower_bound : 2 ≤ G^[1] g := le_trans (by norm_num) h4
  have a2 : g * G g ≤ G^[2] g := (cl 1 g (G g) g1 a1).2.1
  have g_plus_2_le_iter : 2 * g ≤ G^[2] g := (cl 1 2 g sc_lower_bound g1).2.1
  have h_cubic_bound_7 : 2 * g * g ≤ G^[3] g := (cl 2 (2 * g) g g_plus_2_le_iter (up 0 2 g (by norm_num) g_at_base)).2.1
  have a_le_t_minus_invR_times_J_with_Q : 2 * g * g * (2 * g) ≤ G^[4] g := (cl 3 _ _ h_cubic_bound_7 (up 2 3 _ (by norm_num) g_plus_2_le_iter)).2.1
  have ackermann_bound_by_A : G (2 * g) ≤ G^[3] g := (cl 2 _ _ g_plus_2_le_iter g_plus_2_le_iter).2.2.2
  have poly_struct_invariance : G (G (2 * g)) ≤ G^[4] g := (cl 3 _ _ ackermann_bound_by_A ackermann_bound_by_A).2.2.2
  have iterate_ack_four_le_ack_six : G (G (G (2 * g))) ≤ G^[5] g := (cl 4 _ _ poly_struct_invariance poly_struct_invariance).2.2.2
  have s1 : G g + g * G g ≤ G^[6] g := (cl 5 _ _ (up 1 5 _ (by norm_num) a1) (up 2 5 _ (by norm_num)
      a2)).1
  have s2 : G g + g * G g + g * G g ≤ G^[7] g := (cl 6 _ _ s1 (up 2 6 _ (by norm_num) a2)).1
  have main_theorem_chain_2_main_implication_chains : G g + g * G g + g * G g + 2 * g * g * (2 * g) ≤ G^[8] g :=
    (cl 7 _ _ s2 (up 4 7 _ (by norm_num) a_le_t_minus_invR_times_J_with_Q)).1
  have main_theorem_chain_3_main_implication_chains : G g + g * G g + g * G g + 2 * g * g * (2 * g) + G (2 * g) ≤ G^[9] g :=
    (cl 8 _ _ main_theorem_chain_2_main_implication_chains (up 3 8 _ (by norm_num) ackermann_bound_by_A)).1
  have hypotheses_implication_chain : G g + g * G g + g * G g + 2 * g * g * (2 * g) + G (2 * g) + G (G (G (2 * g))) ≤ G^[10] g
      :=
    (cl 9 _ _ main_theorem_chain_3_main_implication_chains (up 5 9 _ (by norm_num) iterate_ack_four_le_ack_six)).1
  have e6_weight_finset := (cl 10 _ _ hypotheses_implication_chain (up 5 10 _ (by norm_num) iterate_ack_four_le_ack_six)).1
  exact (up 11 99 _ (by norm_num) e6_weight_finset).trans (hG' g)

private theorem lift_bound_explicit_two (h_alg_indep_basis : growth_hierarchy_axioms_algebraic_independence_bounding) {G G' : ℕ → ℕ} (hlift : Lift G G') (g : ℕ) :
    2 * G (G (G (2 * g))) * (2 + G (G (2 * g)) * (1 + G (2 * g)) + G g + G g ^ 3) ≤ G' g := by
  obtain ⟨hG, hG'⟩ := hlift
  obtain ⟨up, cl, h4⟩ := iterate_growth_closure h_alg_indep_basis hG g
  have g_at_base : g ≤ G^[0] g := le_rfl
  have g1 : g ≤ G^[1] g := up 0 1 g (by norm_num) g_at_base
  have a1 : G g ≤ G^[1] g := (cl 0 g g g_at_base g_at_base).2.2.2
  have sc_lower_bound : 2 ≤ G^[1] g := le_trans (by norm_num) h4
  have unit_witt_vector : 1 ≤ G^[1] g := le_trans (by norm_num) h4
  have existence_of_witness_in_G_C : 3 ≤ G^[1] g := le_trans (by norm_num) h4
  have g_plus_2_le_iter : 2 * g ≤ G^[2] g := (cl 1 2 g sc_lower_bound g1).2.1
  have ackermann_bound_by_A : G (2 * g) ≤ G^[3] g := (cl 2 _ _ g_plus_2_le_iter g_plus_2_le_iter).2.2.2
  have poly_struct_invariance : G (G (2 * g)) ≤ G^[4] g := (cl 3 _ _ ackermann_bound_by_A ackermann_bound_by_A).2.2.2
  have iterate_ack_four_le_ack_six : G (G (G (2 * g))) ≤ G^[5] g := (cl 4 _ _ poly_struct_invariance poly_struct_invariance).2.2.2
  have c1 : 2 * G (G (G (2 * g))) ≤ G^[6] g := (cl 5 _ _ (up 1 5 _ (by norm_num) sc_lower_bound) iterate_ack_four_le_ack_six).2.1
  have c2 : 1 + G (2 * g) ≤ G^[4] g := (cl 3 _ _ (up 1 3 _ (by norm_num) unit_witt_vector) ackermann_bound_by_A).1
  have matrix_divisibility_implies_subspace_preservation : G (G (2 * g)) * (1 + G (2 * g)) ≤ G^[5] g := (cl 4 _ _ poly_struct_invariance c2).2.1
  have four_element_fin_vector : 2 + G (G (2 * g)) * (1 + G (2 * g)) ≤ G^[6] g := (cl 5 _ _ (up 1 5 _ (by norm_num) sc_lower_bound)
      matrix_divisibility_implies_subspace_preservation).1
  have shifted_cl_index : 2 + G (G (2 * g)) * (1 + G (2 * g)) + G g ≤ G^[7] g :=
    (cl 6 _ _ four_element_fin_vector (up 1 6 _ (by norm_num) a1)).1
  have main_result_65 : G g ^ 3 ≤ G^[2] g := (cl 1 _ _ a1 existence_of_witness_in_G_C).2.2.1
  have main_classification_result : 2 + G (G (2 * g)) * (1 + G (2 * g)) + G g + G g ^ 3 ≤ G^[8] g :=
    (cl 7 _ _ shifted_cl_index (up 2 7 _ (by norm_num) main_result_65)).1
  have secondary_classification_result := (cl 8 _ _ (up 6 8 _ (by norm_num) c1) main_classification_result).2.1
  exact (up 9 99 _ (by norm_num) secondary_classification_result).trans (hG' g)

private theorem lift_dominates (h_alg_indep_basis : growth_hierarchy_axioms_algebraic_independence_bounding) {G G' : ℕ → ℕ} (hlift : Lift G G') (g : ℕ) : G g ≤ G' g :=
    by
  obtain ⟨hG, hG'⟩ := hlift
  obtain ⟨up, -, -⟩ := iterate_growth_closure h_alg_indep_basis hG g
  have a1 : G g ≤ G^[1] g := by rw [Function.iterate_one]
  exact (up 1 99 _ (by norm_num) a1).trans (hG' g)

end Bounds


section absolute_value_and_determinant_bounds
variable {L F : Type} [Field L] [Field F]

private theorem valuation_maps_one_to_one_valuation_ring_hom_and_derivations (z : valuation_data_diophantine_approximation_framework_2 L F) : z.val 1 = 1 := by
  simp only [valuation_data_diophantine_approximation_framework_2.val, z.A.one_mem, dite_true]
  exact map_one z.φ

private theorem valuation_preserves_multiplication_valuation_ring_hom_and_derivations (z : valuation_data_diophantine_approximation_framework_2 L F) {x y : L} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  simp only [valuation_data_diophantine_approximation_framework_2.val, hx, hy, z.A.mul_mem hx hy, dite_true]
  exact map_mul z.φ ⟨x, hx⟩ ⟨y, hy⟩

private theorem rel_inv_eq_inv_val (z : valuation_data_diophantine_approximation_framework_2 L F) {x : L} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) :
    z.val x⁻¹ = (z.val x)⁻¹ := by
  have h : z.val x * z.val x⁻¹ = 1 := by rw [← valuation_preserves_multiplication_valuation_ring_hom_and_derivations z hx hx', mul_inv_cancel₀ h0, valuation_maps_one_to_one_valuation_ring_hom_and_derivations]
  exact eq_inv_of_mul_eq_one_right h

private theorem valuation_map_div (z : valuation_data_diophantine_approximation_framework_2 L F) {x y : L} (hx : x ∈ z.A) (hy : y ∈ z.A) (hy' : y⁻¹ ∈ z.A)
    (h0 : y ≠ 0) :
    z.val (x / y) = z.val x / z.val y := by
  rw [div_eq_mul_inv, valuation_preserves_multiplication_valuation_ring_hom_and_derivations z hx hy', rel_inv_eq_inv_val z hy hy' h0, div_eq_mul_inv]

end absolute_value_and_determinant_bounds

theorem lift_preserves_height_bound_instance_heights_valuations_kahler : lift_preserves_height_bound_heights_valuations_kahler := by
  classical
  intro h_alg_indep_basis hV h_deformation G G' hlift hrep hcov F K _ _ _ _ 𝓑 P₀ y g H₀ hS hgen
  have hK := hS.to_multilinear_map
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have h_mem_ideal : 0 ≤ H₀ := by
    have h0 : 0 ≤ bounded_level_bound P₀ := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => height_nonneg_height_reduction_main_theorem _
    exact h0.trans hS.height_le
  obtain ⟨hlt, -, -, -, -⟩ := h_alg_indep_basis G hlift.1
  obtain ⟨hli, -, h_valuation_bound_2, -, -⟩ := h_deformation F K 𝓑
  have card_ge_two : 1 < Fintype.card 𝓑.witt_polynomial_data_index_type := lt_of_lt_of_le (by norm_num) (hgen.trans h_valuation_bound_2)
  obtain ⟨a₀, a₁, ha⟩ := Fintype.exists_pair_of_one_lt_card card_ge_two
  have h_circle_map_ne_zero : 𝓑.s a₀ ≠ 0 := hli.ne_zero a₀
  have hr : Transcendental F (𝓑.s a₁ * (𝓑.s a₀)⁻¹) := by
    intro halg
    obtain ⟨c, hc⟩ := hK.2 _ halg
    have h2 : LinearIndependent F ![𝓑.s a₀, 𝓑.s a₁] := by
      have := hli.comp ![a₀, a₁] (by intro i j h; fin_cases i <;> fin_cases j <;> simp_all
          [eq_comm])
      convert this using 1
      ext i; fin_cases i <;> rfl
    have := (LinearIndependent.pair_iff.1 h2 c (-1) (by
      rw [Algebra.smul_def, hc, inv_mul_cancel_right₀ h_circle_map_ne_zero, neg_one_smul, add_neg_cancel])).2
    norm_num at this
  have norm_quotient_ge_one : 𝓑.D (𝓑.s a₁ * (𝓑.s a₀)⁻¹) ≠ 0 := derivation_nonzero_on_transcendental_heights_valuations_kahler hK 𝓑.D 𝓑.det_t_eq_one hr
  have hm : 𝓑.m + 1 ≤ g := by
    have h1 := hS.model.natDegree_eq
    rw [Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin] at h1
    rw [← h1]
    exact hS.degree.1
  have hg2 : 2 ≤ g := (hgen.trans h_valuation_bound_2).trans hS.card_le
  have homog_eval_member : ∀ a, homogeneous_eval_membership_relation F 𝓑.t y (2 * g) H₀ (𝓑.s a) := fun a =>
    preserved_under_mul_pow (hS.basis a.1).2 (by have := a.2.isLt; have := hS.degree_index_bound a.1; omega)
  have eval_membership : homogeneous_eval_membership_relation F 𝓑.t y (2 * g) H₀ 𝓑.t := condition_monotone_in_parameters (valuation_condition_base_t _ _) (by omega) h_mem_ideal
  have h_representable : homogeneous_eval_membership_relation F 𝓑.t y (2 * g) H₀ y := condition_monotone_in_parameters (valuation_condition_base_y _ _) (by omega) h_mem_ideal
  have total_coeff_degree : ∀ n, g ≤ n → bounded_bivariate_polynomial P₀ n := fun n hn =>
    ⟨hS.degree.1.trans hn, fun i => (hS.degree.2 i).trans hn⟩
  have hR := fun (n : ℕ) (H : ℝ) (hn : g ≤ n) (hH : H₀ ≤ H) =>
    hrep F K P₀ 𝓑.t y 𝓑.D n H hS.model 𝓑.det_t_eq_one (total_coeff_degree n hn) (hS.height_le.trans hH)
  have hg₂ : 2 * g ≤ G (2 * g) := (hlt _).le
  have hg₃ : G (2 * g) ≤ G (G (2 * g)) := (hlt _).le
  have hG₂ : (1 : ℝ) ≤ G (2 * g) := by exact_mod_cast (Nat.zero_lt_of_lt (hlt (2 * g)))
  have g3_exists : (1 : ℝ) ≤ G (G (2 * g)) := by exact_mod_cast (Nat.zero_lt_of_lt (hlt _))
  have hH₂ : H₀ ≤ G (2 * g) * (1 + H₀) := by nlinarith
  have h_def_4 : G (2 * g) * (1 + H₀) ≤ G (G (2 * g)) * (1 + G (2 * g) * (1 + H₀)) := by nlinarith
  have hinv : homogeneous_eval_membership_relation F 𝓑.t y (G (2 * g)) (G (2 * g) * (1 + H₀)) (𝓑.s a₀)⁻¹ :=
    ((hR (2 * g) H₀ (by omega) le_rfl).2 _ _ (homog_eval_member a₀) (homog_eval_member a₀)).1 _ (Or.inr (Or.inr (Or.inl
        rfl)))
  have h_r_le_r_prime : homogeneous_eval_membership_relation F 𝓑.t y (G (G (2 * g))) (G (G (2 * g)) * (1 + G (2 * g) * (1 + H₀)))
      (𝓑.s a₁ * (𝓑.s a₀)⁻¹) :=
    ((hR (G (2 * g)) (G (2 * g) * (1 + H₀)) (by omega) hH₂).2 _ _
      (condition_monotone_in_parameters (homog_eval_member a₁) hg₂ hH₂) hinv).1 _ (Or.inr (Or.inl rfl))
  have h_remaining_12 := hR (G (G (2 * g))) (G (G (2 * g)) * (1 + G (2 * g) * (1 + H₀))) (by omega) (hH₂.trans
      h_def_4)
  have jacobian_nondegenerate := (h_remaining_12.2 _ _ h_r_le_r_prime (condition_monotone_in_parameters eval_membership (hg₂.trans hg₃) (hH₂.trans h_def_4))).2.2 norm_quotient_ge_one
  have h_eval_factorization_2 := (h_remaining_12.2 _ _ h_r_le_r_prime (condition_monotone_in_parameters h_representable (hg₂.trans hg₃) (hH₂.trans h_def_4))).2.2 norm_quotient_ge_one
  have zero_set_exists := ((hR (2 * g) H₀ (by omega) le_rfl).2 _ _ (homog_eval_member a₀) (homog_eval_member a₀)).2.1 h_circle_map_ne_zero
  have hR₁ := hR g H₀ le_rfl le_rfl
  choose h_theta_bound_2 choose_approx_denom h_transcendental_denom denominator_bound_3 using fun l => approximation_transcendental_denominator hV (hS.basis l).1 𝓑.transcendental
  choose build_step_result h_boundary h_triangle_ineq_2 h_approx_denom using fun l => approximation_transcendental_denominator hV (hS.basis l).2 𝓑.transcendental
  obtain ⟨Ξ, S, hcard, h_stabilizer_3, hSc, hcov'⟩ := hcov F K 𝓑 P₀ y g H₀ hS
  set Δ := (Matrix.of fun l l' => 𝓑.table l l' 0).det with hΔ
  set r' := 𝓑.s a₁ * (𝓑.s a₀)⁻¹ with hr'
  set g₃ := G (G (2 * g)) with g3_def
  set H₃ : ℝ := G (G (2 * g)) * (1 + G (2 * g) * (1 + H₀)) with h3_def
  let B₁ : Set (upper_range_set F K) := {O | ¬ (𝓑.t ∈ O.1 ∧ y ∈ O.1 ∧ ∀ f ∈ O.1, 𝓑.D f ∈ O.1)}
  let B₂ : Set (upper_range_set F K) := ⋃ l ∈ (Finset.univ : Finset (Fin (𝓑.m + 1))), {O | valuation_apply_x O (h_theta_bound_2 l) = 0
      ∨
    (G g : ℝ) * (1 + H₀ + ht (valuation_apply_x O 𝓑.t) + ht (valuation_apply_x O y)) < ht (valuation_apply_x O (h_theta_bound_2 l))}
  let B₃ : Set (upper_range_set F K) := ⋃ l ∈ (Finset.univ : Finset (Fin (𝓑.m + 1))), {O | valuation_apply_x O (build_step_result l) = 0
      ∨
    (G g : ℝ) * (1 + H₀ + ht (valuation_apply_x O 𝓑.t) + ht (valuation_apply_x O y)) < ht (valuation_apply_x O (build_step_result l))}
  let B₄ : Set (upper_range_set F K) := {O | Δ.eval (valuation_apply_x O 𝓑.t) = 0}
  let vanishing_set : Set (upper_range_set F K) := {O | valuation_apply_x O (𝓑.s a₀) = 0 ∨
    (G (2 * g) : ℝ) * (1 + H₀ + ht (valuation_apply_x O 𝓑.t) + ht (valuation_apply_x O y)) < ht (valuation_apply_x O (𝓑.s a₀))}
  let upper_set_2 : Set (upper_range_set F K) := {O | (G g₃ : ℝ) * (1 + H₃ + ht (valuation_apply_x O r')) < ht (valuation_apply_x O 𝓑.t)}
  let upper_range_subset : Set (upper_range_set F K) := {O | (G g₃ : ℝ) * (1 + H₃ + ht (valuation_apply_x O r')) < ht (valuation_apply_x O y)}
  have hfin : FiniteDimensional F⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  have hrank : finrank F⟮𝓑.t⟯ K = 𝓑.m + 1 := by
    rw [Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
  have hc₁ : B₁.encard ≤ G g := hR₁.1
  have hc₂ : B₂.encard ≤ (g : ℕ∞) * G g := by
    refine (encard_union_le_sum _ _ _ fun l _ => (hR₁.2 _ _ (h_transcendental_denom l) (h_transcendental_denom l)).2.1 (choose_approx_denom l)).trans
        ?_
    rw [Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_left (by exact_mod_cast hm) _
  have hc₃ : B₃.encard ≤ (g : ℕ∞) * G g := by
    refine (encard_union_le_sum _ _ _ fun l _ => (hR₁.2 _ _ (h_triangle_ineq_2 l) (h_triangle_ineq_2 l)).2.1 (h_boundary l)).trans
        ?_
    rw [Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_left (by exact_mod_cast hm) _
  have hc₄ : B₄.encard ≤ ((2 * g * g * (2 * g) : ℕ) : ℕ∞) := by
    have hsub : B₄ ⊆ ⋃ c ∈ Δ.roots.toFinset, {O : upper_range_set F K | valuation_apply_x O 𝓑.t = c} := by
      intro O hO
      have h_comap_bound : Δ.eval (valuation_apply_x O 𝓑.t) = 0 := hO
      exact Set.mem_biUnion (Multiset.mem_toFinset.2 ((mem_roots (witt_polynomial_data.table_zero_det_nonzero 𝓑)).2
          h_comap_bound)) rfl
    have h_nat_degree_bound_2 : Δ.natDegree ≤ (𝓑.m + 1) * (2 * g) := by
      have := nat_degree_matrix_det_bound (Matrix.of fun l l' => 𝓑.table l l' 0) (2 * g) (by
        intro l l'
        by_cases h0 : 𝓑.table l l' 0 = 0
        · simp [h0]
        · have h1 := 𝓑.hermite_degree_bound l l' 0 h0
          have h2 := hS.degree_index_bound l
          have h3 := hS.degree_index_bound l'
          simp only [Matrix.of_apply]
          omega)
      rwa [Fintype.card_fin] at this
    have hroots : Δ.roots.toFinset.card ≤ (𝓑.m + 1) * (2 * g) :=
      (Multiset.toFinset_card_le _).trans ((card_roots' _).trans h_nat_degree_bound_2)
    refine (Set.encard_le_encard hsub).trans ((encard_union_le_sum _ _ _ fun c _ => (hV F K).2 _
      𝓑.transcendental hfin c).trans ?_)
    rw [hrank]
    have : Δ.roots.toFinset.card * (2 * (𝓑.m + 1)) ≤ 2 * g * g * (2 * g) := by
      calc Δ.roots.toFinset.card * (2 * (𝓑.m + 1)) ≤ ((𝓑.m + 1) * (2 * g)) * (2 * (𝓑.m + 1)) :=
            Nat.mul_le_mul_right _ hroots
        _ ≤ (g * (2 * g)) * (2 * g) := Nat.mul_le_mul (Nat.mul_le_mul_right _ hm) (by omega)
        _ = 2 * g * g * (2 * g) := by ring
    exact_mod_cast this
  have h_model_bounded : vanishing_set.encard ≤ G (2 * g) := zero_set_exists
  have c6_ne_zero : upper_set_2.encard ≤ G g₃ := jacobian_nondegenerate
  have h_eq_2 : upper_range_subset.encard ≤ G g₃ := h_eval_factorization_2
  have homogeneous_component_id := lift_dominates h_alg_indep_basis hlift g
  have hN1 : (1 : ℝ) ≤ G g := by exact_mod_cast (Nat.zero_lt_of_lt (hlt g))
  refine ⟨Ξ, S, B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ vanishing_set ∪ upper_set_2 ∪ upper_range_subset, hcard.trans homogeneous_component_id, fun u hu => ⟨(h_stabilizer_3 u hu).1,
    condition_monotone_in_parameters (h_stabilizer_3 u hu).2 homogeneous_component_id (mul_le_mul_of_nonneg_right (by exact_mod_cast homogeneous_component_id) (by
        linarith))⟩,
    fun c hc => ⟨(hSc c hc).1, (hSc c hc).2.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast homogeneous_component_id) (by linarith))⟩, ?_, ?_⟩
  · have hu : ∀ (s t : Set (upper_range_set F K)) (a b : ℕ∞), s.encard ≤ a → t.encard ≤ b → (s ∪ t).encard ≤
      a + b :=
      fun s t a b hs ht => (Set.encard_union_le s t).trans (add_le_add hs ht)
    refine le_trans ?_ (Nat.cast_le.2 (count_scaled h_alg_indep_basis hlift g))
    push_cast
    push_cast at hc₄
    exact hu _ _ _ _ (hu _ _ _ _ (hu _ _ _ _ (hu _ _ _ _ (hu _ _ _ _ (hu _ _ _ _ hc₁ hc₂) hc₃) hc₄)
        h_model_bounded) c6_ne_zero) h_eq_2
  · intro L _ _ D ι z O S' E hO h_xj_in_o coeff_complex_height_bound hD h_not_in_v choose_witness_2 hS' hE h_j_bound_2
    simp only [Set.mem_union, not_or] at hO
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, reduction_coordinate_height_dichotomy⟩, h7⟩ := hO
    obtain ⟨t_in_o, h_key_input, closed_under_d⟩ : 𝓑.t ∈ O.1 ∧ y ∈ O.1 ∧ ∀ f ∈ O.1, 𝓑.D f ∈ O.1 := not_not.1 h1
    have h_moller_result : ∀ l, 𝓑.ω l ∈ O.1 := fun l =>
      denominator_bound_3 l O t_in_o h_key_input fun hz => h2 (Set.mem_iUnion₂.2 ⟨l, Finset.mem_univ l, Or.inl hz⟩)
    have h_derivation_vanishes : ∀ l, 𝓑.dual l ∈ O.1 := fun l =>
      h_approx_denom l O t_in_o h_key_input fun hz => h3 (Set.mem_iUnion₂.2 ⟨l, Finset.mem_univ l, Or.inl hz⟩)
    have delta_in_o : Δ.eval (valuation_apply_x O 𝓑.t) ≠ 0 := h4
    have h_tensor_nonzero_2 : valuation_apply_x O (𝓑.s a₀) ≠ 0 := fun hz => h5 (Or.inl hz)
    have h_height_bound_3 : ht (valuation_apply_x O 𝓑.t) ≤ G g₃ * (1 + H₃ + ht (valuation_apply_x O r')) := not_lt.1 reduction_coordinate_height_dichotomy
    have height_bound_4 : ht (valuation_apply_x O y) ≤ G g₃ * (1 + H₃ + ht (valuation_apply_x O r')) := not_lt.1 h7
    have h_remainder_6 : ∀ a, 𝓑.s a ∈ O.1 := fun a => show 𝓑.t ^ (a.2 : ℕ) * 𝓑.dual a.1 ∈ O.1 from
      O.1.toSubring.mul_mem (O.1.toSubring.pow_mem t_in_o _) (h_derivation_vanishes _)
    have fixed_element_is_scalar : witt_vector_construction 𝓑 y (ht (valuation_apply_x O 𝓑.t) + ht (valuation_apply_x O y) + ∑ l, ht (valuation_apply_x O (𝓑.ω l)) +
        ∑ l, ht (valuation_apply_x O (𝓑.dual l))) O := by
      have h_orthogonal_nilpotent : 0 ≤ ∑ l, ht (valuation_apply_x O (𝓑.ω l)) := Finset.sum_nonneg fun _ _ => height_nonneg_height_reduction_main_theorem _
      have moller_character_formula : 0 ≤ ∑ l, ht (valuation_apply_x O (𝓑.dual l)) := Finset.sum_nonneg fun _ _ => height_nonneg_height_reduction_main_theorem _
      have height_of_finite_family_nonneg := height_nonneg_height_reduction_main_theorem (valuation_apply_x O 𝓑.t)
      have hy0 := height_nonneg_height_reduction_main_theorem (valuation_apply_x O y)
      refine ⟨closed_under_d, delta_in_o, ?_⟩
      rintro f (rfl | rfl | ⟨l, rfl⟩ | ⟨l, rfl⟩)
      · exact ⟨t_in_o, by linarith⟩
      · exact ⟨h_key_input, by linarith⟩
      · have := Finset.single_le_sum (f := fun l => ht (valuation_apply_x O (𝓑.ω l))) (fun _ _ => height_nonneg_height_reduction_main_theorem _)
          (Finset.mem_univ l)
        exact ⟨h_moller_result l, by linarith⟩
      · have := Finset.single_le_sum (f := fun l => ht (valuation_apply_x O (𝓑.dual l))) (fun _ _ => height_nonneg_height_reduction_main_theorem
          _)
          (Finset.mem_univ l)
        exact ⟨h_derivation_vanishes l, by linarith⟩
    have hq : ∀ u ∈ Ξ, valuation_apply_x O (𝓑.D u / u) = valuation_apply_x O (𝓑.D u) / valuation_apply_x O u := fun u hu =>
      (valuative_ring_hom_div hV O (choose_witness_2 u hu).2.1 (choose_witness_2 u hu).1 (choose_witness_2 u hu).2.2).2
    have h_z_nonzero : valuation_apply_x O (0 : K) = 0 := by
      obtain ⟨-, -, hc0, -⟩ := (hV F K).1 O
      have := hc0 0
      rwa [map_zero] at this
    have hc := hcov' O _ fixed_element_is_scalar fun u hu => (choose_witness_2 u hu).2.2
    have h_ratio_in_oval := height_bound_via_local_approximation Ξ (fun u => valuation_apply_x O (𝓑.D u) / valuation_apply_x O u) (fun u w => w
        (valuation_apply_x O u) = 1)
      (x₁ := valuation_apply_x O (𝓑.s a₁)) h_tensor_nonzero_2 S (N := G g) (Nat.zero_lt_of_lt (hlt g)) E
      (fun w ν hν h_sum_eq_12 => by
        obtain ⟨u, hu, hb⟩ := (hc w).1 ν hν h_sum_eq_12
        refine ⟨u, hu, ?_, ?_⟩ <;> rw [← hq u hu] <;> exact hb _)
      (fun w hw hS1 => by
        obtain ⟨u, hu, hu1, hb⟩ := (hc w).2 hw hS1
        refine ⟨u, hu, ?_, ?_, hu1⟩ <;> rw [map_div₀, hu1, div_one] <;> exact (hb _ a₀).1)
      (fun a b ha hb hU => by
        have h_witness_46 : ∀ u ∈ Ξ, z.val (D (ι u) / ι u) = valuation_apply_x O (𝓑.D u) / valuation_apply_x O u := by
          intro u hu
          obtain ⟨h_u_good, h_mem_o, hu0⟩ := choose_witness_2 u hu
          have e1 := h_xj_in_o u h_u_good
          have e2 := h_xj_in_o _ h_mem_o
          have u_ne_zero : u ≠ 0 := fun h => hu0 (by rw [h, h_z_nonzero])
          have dual_alg_hom : ι u ≠ 0 := (map_ne_zero ι).2 u_ne_zero
          rw [hD u, valuation_map_div z e2.1 e1.1 (h_not_in_v _ e1.1 (by rw [e1.2]; exact hu0)) dual_alg_hom, e1.2, e2.2]
        have aeval_homogeneous_scaling_span_integrality_transcendence := h_j_bound_2 (fun _ v => ι (a v)) (fun _ w => ι (b w))
          (fun _ v => Finset.mem_map_of_mem _ (ha v)) (fun _ w => Finset.mem_map_of_mem _ (hb w))
              (by
            intro w hw _
            have hu := hU w fun c hc => by
              have := hw _ (hS' c hc)
              rw [(coeff_complex_height_bound c).2] at this
              exact this.le
            rw [(h_xj_in_o _ (choose_witness_2 _ (hb w)).1).2]
            exact hu)
        simp only [Finset.univ_unique, Finset.sum_singleton] at aeval_homogeneous_scaling_span_integrality_transcendence
        convert aeval_homogeneous_scaling_span_integrality_transcendence using 2 <;> funext v
        · exact (h_witness_46 _ (ha v)).symm
        · exact (h_witness_46 _ (hb v)).symm)
    have hrv : valuation_apply_x O r' = valuation_apply_x O (𝓑.s a₁) / valuation_apply_x O (𝓑.s a₀) := by
      rw [hr', ← div_eq_mul_inv]
      exact (valuative_ring_hom_div hV O (h_remainder_6 a₁) (h_remainder_6 a₀) h_tensor_nonzero_2).2
    have valuation_bound_submodule_2 : (0 : ℝ) ≤ G g := by positivity
    have h_finite_support : ∑ c ∈ S, ht c ≤ G g * (G g * (1 + H₀)) := by
      calc ∑ c ∈ S, ht c ≤ ∑ c ∈ S, ((G g : ℝ) * (1 + H₀)) := Finset.sum_le_sum fun c hc => (hSc c
          hc).2
        _ = S.card * (G g * (1 + H₀)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ G g * (G g * (1 + H₀)) := mul_le_mul_of_nonneg_right
            (by exact_mod_cast (Nat.le_add_left S.card Ξ.card).trans hcard) (mul_nonneg valuation_bound_submodule_2 (by
                linarith))
    have nonvanishing_log_representation : Real.log (G g) ≤ G g := (Real.log_le_sub_one_of_pos (by linarith)).trans (by
        linarith)
    have h_inv_two_real_le_one : ht (valuation_apply_x O r') ≤ G g + G g * (G g * (G g * (1 + H₀))) + E := by
      rw [hrv]
      nlinarith [mul_le_mul_of_nonneg_left h_finite_support valuation_bound_submodule_2]
    have hconst' : (2 : ℝ) * G g₃ * (2 + g₃ * (1 + G (2 * g)) + G g + G g ^ 3) ≤ G' g := by
      exact_mod_cast lift_bound_explicit_two h_alg_indep_basis hlift g
    have h_g3_nonneg : (0 : ℝ) ≤ g₃ := by positivity
    have g_nonneg_2 : (0 : ℝ) ≤ G (2 * g) := by positivity
    have h_poly_coeff_nonneg : (0 : ℝ) ≤ G g₃ := by positivity
    have key : 1 + H₃ + ht (valuation_apply_x O r') ≤ (2 + g₃ * (1 + G (2 * g)) + G g + G g ^ 3) * (1 + H₀ + E)
        := by
      rw [h3_def]
      nlinarith [mul_nonneg h_g3_nonneg h_mem_ideal, mul_nonneg h_g3_nonneg hE, mul_nonneg (mul_nonneg h_g3_nonneg g_nonneg_2) hE,
        mul_nonneg valuation_bound_submodule_2 h_mem_ideal, mul_nonneg valuation_bound_submodule_2 hE, mul_nonneg (pow_nonneg valuation_bound_submodule_2 3) hE]
    calc ht (valuation_apply_x O 𝓑.t) + ht (valuation_apply_x O y) ≤ 2 * G g₃ * (1 + H₃ + ht (valuation_apply_x O r')) := by linarith
      _ ≤ 2 * G g₃ * ((2 + g₃ * (1 + G (2 * g)) + G g + G g ^ 3) * (1 + H₀ + E)) :=
          mul_le_mul_of_nonneg_left key (by positivity)
      _ = 2 * G g₃ * (2 + g₃ * (1 + G (2 * g)) + G g + G g ^ 3) * (1 + H₀ + E) := by ring
      _ ≤ G' g * (1 + H₀ + E) := mul_le_mul_of_nonneg_right hconst' (by linarith)

end valuation_height_bounds_4.heights_valuations_kahler
