module
public import Proofs.valuation_ring_transcendental_bounds
public import Proofs.transcendental_height_bounds
public import Proofs.sylvester_coeff_height_bound

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler.valuation_ring_transcendental_bounds
open valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial IntermediateField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {G : ℕ → ℕ}


lemma derivation_nonzero_implies_transcendental_valuation_ring_transcendental_bounds {D : Derivation F K K} {a : K} (algebra_map_prod : D a ≠ 0) :
    Transcendental F a := by
  intro halg
  have hsep : (minpoly F a).Separable := (minpoly.irreducible halg.isIntegral).separable
  have h1 := hsep.aeval_derivative_ne_zero (minpoly.aeval F a)
  have h2 := D.map_aeval (minpoly F a) a
  rw [minpoly.aeval, map_zero, smul_eq_mul] at h2
  exact (mul_ne_zero h1 algebra_map_prod) h2.symm

lemma iterate_monotone_valuation_ring_transcendental_bounds (hG : good_function_structure_probabilistic_independence_bounds G) {i j : ℕ} (b : ℕ) (hij : i ≤ j) :
    G^[i] b ≤ G^[j] b :=
  (growth_hierarchy_axioms_holds G hG).2.2.2.1 i j b b hij le_rfl

lemma iterate_closure_under_ops_valuation_ring_transcendental_bounds (hG : good_function_structure_probabilistic_independence_bounds G) {i b x z : ℕ} (hx : x ≤ G^[i] b) (hz : z ≤ G^[i] b) :
    x + z ≤ G^[i + 1] b ∧ x * z ≤ G^[i + 1] b ∧ x ^ z ≤ G^[i + 1] b := by
  obtain ⟨h1, h2, h3, -⟩ := (growth_hierarchy_axioms_holds G hG).2.2.2.2.1 i b x z hx hz
  exact ⟨h1, h2, h3⟩

lemma small_value_iterate_bound (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) {x : ℕ} (hx : x ≤ 10 ^ 9) : x ≤ G^[3] b :=
  hx.trans ((growth_hierarchy_axioms_holds G hG).2.2.2.2.2.1 b)

omit [NumberField F] in
lemma eval_eval_map_commute_valuation_ring_transcendental_bounds (Ψ : F[X][X]) (x z : F) :
    Ψ.evalEval x z = (Ψ.map (evalRingHom x)).eval z := by
  simp only [evalEval, eval_map]
  exact (Polynomial.hom_eval₂ Ψ (RingHom.id _) (evalRingHom x) (C z)).trans (by simp)

lemma root_height_bound_valuation_ring_transcendental_bounds {c : F[X]} (hc : c ≠ 0) {x : F} (hx : c.eval x = 0) {D : ℕ}
    {M : ℝ} (hD : c.natDegree ≤ D) (hM : ∀ i, ht (c.coeff i) ≤ M) : ht x ≤ (D + 1) * (1 + M) := by
  have h1 := log_height_root_bound_valuation_ring_transcendental_bounds hc hx
  have omega1_relation : 0 ≤ M := (ht_nonneg_heights_valuations_kahler_3 _).trans (hM 0)
  have nonvanishing_log_representation : Real.log (c.natDegree + 1) ≤ c.natDegree := by
    have := Real.log_le_sub_one_of_pos (x := (c.natDegree : ℝ) + 1) (by positivity); linarith
  have hsum : ∑ i ∈ Finset.range (c.natDegree + 1), ht (c.coeff i) ≤ (c.natDegree + 1) * M := by
    calc _ ≤ ∑ i ∈ Finset.range (c.natDegree + 1), M := Finset.sum_le_sum fun i _ => hM i
      _ = _ := by simp
  have hD' : (c.natDegree : ℝ) ≤ D := by exact_mod_cast hD
  nlinarith [mul_le_mul_of_nonneg_right hD' omega1_relation]

lemma eval_height_bound_valuation_ring_transcendental_bounds {q : F[X]} {D : ℕ} {h : ℝ} (hq : q.natDegree ≤ D)
    (hh : ∀ j, ht (q.coeff j) ≤ h) (h0 : 0 ≤ h) (x : F) :
    ht (q.eval x) ≤ 2 * (D + 1) ^ 3 * (1 + h + ht x) := by
  have hS := coeff_bound_implies_height_bound_valuation_ring_transcendental_bounds hq hh h0
  have h1 := eval_eval_height_bound hS x 0
  rw [evalEval_C, height_zero_at_zero_and_one.1] at h1
  have hx := ht_nonneg_heights_valuations_kahler_3 x
  have nonvanishing_log_representation : Real.log ((D : ℝ) + 1) ≤ D := by
    have := Real.log_le_sub_one_of_pos (x := (D : ℝ) + 1) (by positivity); linarith
  have e1 : (1 : ℝ) ≤ D + 1 := by linarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
  have e2 : ((D : ℝ) + 1) ^ 2 ≤ (D + 1) ^ 3 := pow_le_pow_right₀ e1 (by norm_num)
  have eval_rename_sum_inr_eq_aeval_map : ((D : ℝ) + 1) ^ 2 * D ≤ (D + 1) ^ 3 := by nlinarith
  have bounded_rational_projection_from_linear_map : (D : ℝ) ≤ (D + 1) ^ 3 := by nlinarith
  have a1 : ((D : ℝ) + 1) ^ 2 * h ≤ (D + 1) ^ 3 * h := mul_le_mul_of_nonneg_right e2 h0
  have a2 : ((D : ℝ) + 1) ^ 2 * D * ht x ≤ (D + 1) ^ 3 * ht x := mul_le_mul_of_nonneg_right eval_rename_sum_inr_eq_aeval_map hx
  have a3 : 0 ≤ ((D : ℝ) + 1) ^ 3 * h := by positivity
  have a_le_t_minus_invR_times_J_with_Q : 0 ≤ ((D : ℝ) + 1) ^ 3 * ht x := by positivity
  nlinarith

lemma algebra_map_satisfies_valuation_ring_transcendental_bounds {t y : K} {g : ℕ} {H : ℝ} (hH : 0 ≤ H) (c : F) (hc : ht c ≤ H) :
    homogeneous_eval_membership_relation F t y g H (algebraMap F K c) := by
  refine ⟨C (C c), 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => ?_, fun j => ?_, ?_⟩
  · rw [coeff_C]; split_ifs <;> simp
  · rw [coeff_C]; split_ifs
    · rw [coeff_C]; split_ifs
      · exact hc
      · rw [height_zero_at_zero_and_one.1]; exact hH
    · rw [coeff_zero, height_zero_at_zero_and_one.1]; exact hH
  · rw [coeff_one]; split_ifs
    · rw [height_zero_at_zero_and_one.2]; exact hH
    · rw [height_zero_at_zero_and_one.1]; exact hH
  · simp

lemma valuation_add_algebra_map (hV : ultrafilter_limit_field_axioms) {O : upper_range_set F K} {f : K} (hf : f ∈ O.1) (c : F) :
    valuation_apply_x O (f + algebraMap F K c) = valuation_apply_x O f + c := by
  obtain ⟨φ, hφ, hc, -⟩ := (hV F K).1 O
  have c_choice : algebraMap F K c ∈ O.1 := O.2.1 c
  have := map_add φ ⟨f, hf⟩ ⟨_, c_choice⟩
  rw [hφ, hφ, hφ, hc] at this
  exact this

omit [NumberField F] in
lemma valuation_zero_outside_ordering {O : upper_range_set F K} {f : K} (hf : f ∉ O.1) : valuation_apply_x O f = 0 := by
  simp [valuation_apply_x, hf]


lemma encard_bound_for_ordering_split (hV : ultrafilter_limit_field_axioms) (hG : good_function_structure_probabilistic_independence_bounds G) {P : F[X][X]} {t y : K} {g : ℕ} {H : ℝ}
    (hM : entropy_axioms_full P t y) (hP : bounded_bivariate_polynomial P g) (h_height_bound_15 : bounded_level_bound P ≤ H) {D : Derivation F K K}
    {a b : K} (ha : homogeneous_eval_membership_relation F t y g H a) (hb : homogeneous_eval_membership_relation F t y g H b) (algebra_map_prod : D a ≠ 0) :
    {O : upper_range_set F K | G^[20] g * (1 + H + ht (valuation_apply_x O a)) < ht (valuation_apply_x O b)}.encard ≤ G^[20] g := by
  classical
  have hH : 0 ≤ H := (coeff_height_le_bound P 0 0).1.trans h_height_bound_15
  have pred_trace := derivation_nonzero_implies_transcendental_valuation_ring_transcendental_bounds algebra_map_prod
  have ha0 : a ≠ 0 := fun h => pred_trace (h ▸ isAlgebraic_zero)
  have h_z_nonzero : ∀ O : upper_range_set F K, valuation_apply_x O 0 = 0 := fun O => by
    simpa using ((hV F K).1 O).choose_spec.2.1 0
  have mono : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => iterate_monotone_valuation_ring_transcendental_bounds hG g h
  have norm_pos_x : ∀ i, 0 ≤ ((G^[i] g : ℕ) : ℝ) := fun i => Nat.cast_nonneg _
  have main_theorem_chain_2_main_implication_chains : ∀ {x : ℕ}, x ≤ 10 ^ 9 → x ≤ G^[3] g := fun hx => small_value_iterate_bound hG g hx
  have eta2_over_eta3_cubed : g ≤ G^[3] g := by simpa using mono (i := 0) (j := 3) (by norm_num)
  by_cases corollary_Q : b = 0
  · subst corollary_Q
    refine (Set.encard_le_encard (t := ∅) fun O hO => ?_).trans (by simp)
    simp only [Set.mem_ofPred_eq, h_z_nonzero, height_zero_at_zero_and_one.1] at hO
    have := ht_nonneg_heights_valuations_kahler_3 (valuation_apply_x O a)
    exact absurd hO (not_lt.mpr (mul_nonneg (norm_pos_x 20) (by linarith)))
  obtain ⟨hfin, hrank⟩ := entropy_axioms_full.finite_2 hM
  have hP0 : P ≠ 0 := fun h => by have := hM.natDegree_pos; simp [h] at this
  have lead_coeff_ne_zero : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP0
  obtain ⟨Ψ, has_fderiv_at, h_aux_poly, h_psi_factorization⟩ := transcendental_auxiliary_polynomial_exists hG hM hP h_height_bound_15 ha pred_trace
  obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ : ∃ i, Ψ.coeff i ≠ 0 := by
    by_contra h; simp only [not_exists, ne_eq, not_not] at h; exact has_fderiv_at (Polynomial.ext fun n => by simp [h n])
  set ring_hom_valuation_descend := G^[3] g with valuation_descend
  set existence_of_good_step := G^[6] g with zeta_derivation
  set S := (Ψ.coeff i0).roots.toFinset with hS
  set lie_algebra_map_structure : Set (upper_range_set F K) := {O | valuation_apply_x O b = 0 ∨
    existence_of_good_step * (1 + H + ht (valuation_apply_x O t) + ht (valuation_apply_x O y)) < ht (valuation_apply_x O b)} with h_sum_elim_comp
  set lift_family_to : Set (upper_range_set F K) := {O | valuation_apply_x O a = 0 ∨
    existence_of_good_step * (1 + H + ht (valuation_apply_x O t) + ht (valuation_apply_x O y)) < ht (valuation_apply_x O a)} with h_nonneg_product_12
  set Ti : Set (upper_range_set F K) := {O | t ∉ O.1} with hTi
  set lie_algebra_height_and_submodule : Set (upper_range_set F K) := {O | P.leadingCoeff.eval (valuation_apply_x O t) = 0} with h_local_bound_3
  set polynomial_closure : F → Set (upper_range_set F K) := fun c => {O | valuation_apply_x O (a + algebraMap F K (-c)) = 0} with hZc
  have hsub : {O : upper_range_set F K | G^[20] g * (1 + H + ht (valuation_apply_x O a)) < ht (valuation_apply_x O b)} ⊆
      lie_algebra_map_structure ∪ lift_family_to ∪ Ti ∪ lie_algebra_height_and_submodule ∪ ⋃ c ∈ S, polynomial_closure c := by
    intro O hO
    simp only [Set.mem_ofPred_eq] at hO
    by_contra hn
    simp only [Set.mem_union, not_or] at hn
    obtain ⟨⟨⟨⟨h_decomp_4, term_shnezf⟩, image_subset_x⟩, h_nested⟩, h_formally_rational⟩ := hn
    simp only [h_sum_elim_comp, h_nonneg_product_12, hTi, h_local_bound_3, Set.mem_ofPred_eq, not_or, not_lt, not_not] at h_decomp_4 term_shnezf image_subset_x h_nested
    have h_key_input := root_in_open_set_if_leading_coeff_nonzero hV hM image_subset_x h_nested
    have h_aeval_integral : a ∈ O.1 := by
      by_contra h; exact term_shnezf.1 (valuation_zero_outside_ordering h)
    have hψ : (Ψ.coeff i0).eval (valuation_apply_x O a) ≠ 0 := by
      intro h0; apply h_formally_rational; rw [Set.mem_iUnion₂]
      refine ⟨valuation_apply_x O a, ?_, ?_⟩
      · rw [hS, Multiset.mem_toFinset, mem_roots kernel_preservation_bounded_height_polynomials_and_eigenform_exi]; exact h0
      · show valuation_apply_x O (a + algebraMap F K (-(valuation_apply_x O a))) = 0
        rw [valuation_add_algebra_map hV h_aeval_integral]; ring
    have hrel := (iterated_eval_in_valuation_ring hV h_aeval_integral image_subset_x Ψ).2
    rw [h_psi_factorization, h_z_nonzero] at hrel
    have hc0 : Ψ.map (evalRingHom (valuation_apply_x O a)) ≠ 0 := fun h => hψ (by
      have := congrArg (fun p => coeff p i0) h; simpa [coeff_map] using this)
    have hcx : (Ψ.map (evalRingHom (valuation_apply_x O a))).eval (valuation_apply_x O t) = 0 := by
      rw [← eval_eval_map_commute_valuation_ring_transcendental_bounds]; exact hrel.symm
    have hcd : (Ψ.map (evalRingHom (valuation_apply_x O a))).natDegree ≤ ring_hom_valuation_descend := natDegree_map_le.trans h_aux_poly.1.1
    have h_nonneg_prod_2 : (0 : ℝ) ≤ ring_hom_valuation_descend * (1 + H) := mul_nonneg (norm_pos_x 3) (by linarith)
    have hvt := root_height_bound_valuation_ring_transcendental_bounds hc0 hcx hcd (fun i => by
      rw [coeff_map]; exact eval_height_bound_valuation_ring_transcendental_bounds (h_aux_poly.1.2 i) (fun j => h_aux_poly.2 i j) h_nonneg_prod_2 _)
    have h_t_2 : eval_poly_in_poly t y P = 0 := hM.root
    have h_iterated_eval := (iterated_eval_in_valuation_ring hV image_subset_x h_key_input P).2
    rw [h_t_2, h_z_nonzero] at h_iterated_eval
    have h_map_ne_zero : P.map (evalRingHom (valuation_apply_x O t)) ≠ 0 := fun h => h_nested (by
      have := congrArg (fun p => coeff p P.natDegree) h; simpa [coeff_map] using this)
    have eval_tensor_zero : (P.map (evalRingHom (valuation_apply_x O t))).eval (valuation_apply_x O y) = 0 := by
      rw [← eval_eval_map_commute_valuation_ring_transcendental_bounds]; exact h_iterated_eval.symm
    have hvy := root_height_bound_valuation_ring_transcendental_bounds h_map_ne_zero eval_tensor_zero (natDegree_map_le.trans hP.1) (fun i => by
      rw [coeff_map]
      exact eval_height_bound_valuation_ring_transcendental_bounds (hP.2 i) (fun j => (coeff_height_le_bound P i j).2.trans h_height_bound_15) hH _)
    have hvb := h_decomp_4.2
    set X := 1 + H + ht (valuation_apply_x O a) with hX
    have hva := ht_nonneg_heights_valuations_kahler_3 (valuation_apply_x O a)
    have h_v_ne_zero := ht_nonneg_heights_valuations_kahler_3 (valuation_apply_x O t)
    have hX1 : 1 ≤ X := by linarith
    set e : ℝ := (ring_hom_valuation_descend : ℝ) + 1 with he
    have he1 : 1 ≤ e := by linarith [norm_pos_x 3]
    have choice_I2_lower_bound : 1 + (ring_hom_valuation_descend : ℝ) * (1 + H) + ht (valuation_apply_x O a) ≤ e * X := by
      have := mul_nonneg (norm_pos_x 3) hva; rw [he, hX]; nlinarith
    have choice_alpha_exponential_bound : 2 * e ^ 3 * (1 + (ring_hom_valuation_descend : ℝ) * (1 + H) + ht (valuation_apply_x O a)) ≤ 2 * e ^ 4 * X := by
      calc _ ≤ 2 * e ^ 3 * (e * X) := by gcongr
        _ = _ := by ring
    have choice_lower_bound : 1 ≤ e ^ 4 * X := one_le_mul_of_one_le_of_one_le (one_le_pow₀ he1) hX1
    have h_residue_trdeg : ht (valuation_apply_x O t) ≤ 3 * e ^ 5 * X := by
      calc _ ≤ e * (1 + 2 * e ^ 3 * (1 + (ring_hom_valuation_descend : ℝ) * (1 + H) + ht (valuation_apply_x O a))) := hvt
        _ ≤ e * (3 * e ^ 4 * X) := by gcongr; linarith
        _ = _ := by ring
    set m : ℝ := (g : ℝ) + 1 with hm
    have hm1 : 1 ≤ m := by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    set U := (1 + 3 * e ^ 5) * X with hU
    have aeval_ring_hom_transcendence_composite_result : 1 + H + ht (valuation_apply_x O t) ≤ U := by rw [hU]; nlinarith
    have bounded_height_and_index_main_implication : 0 ≤ e ^ 5 := by positivity
    have extension_defect : 1 ≤ U := by rw [hU]; nlinarith
    have j_cusp_form_discriminant_decay : 1 ≤ m ^ 3 * U := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm1) extension_defect
    have h_height_bound_26 : ht (valuation_apply_x O y) ≤ 3 * m ^ 4 * U := by
      calc _ ≤ m * (1 + 2 * m ^ 3 * (1 + H + ht (valuation_apply_x O t))) := hvy
        _ ≤ m * (1 + 2 * m ^ 3 * U) := by gcongr
        _ ≤ m * (3 * m ^ 3 * U) := by gcongr; linarith
        _ = _ := by ring
    have hN : ht (valuation_apply_x O b) ≤ (existence_of_good_step : ℝ) * (1 + 3 * e ^ 5 + 3 * m ^ 4 * (1 + 3 * e ^ 5)) * X := by
      calc _ ≤ (existence_of_good_step : ℝ) * (1 + H + ht (valuation_apply_x O t) + ht (valuation_apply_x O y)) := hvb
        _ ≤ (existence_of_good_step : ℝ) * (X + 3 * e ^ 5 * X + 3 * m ^ 4 * U) := by
          gcongr
          linarith
        _ = _ := by rw [hU]; ring
    have nat : existence_of_good_step * (1 + 3 * (ring_hom_valuation_descend + 1) ^ 5 + 3 * (g + 1) ^ 4 * (1 + 3 * (ring_hom_valuation_descend + 1) ^ 5)) ≤ G^[20] g := by
      have a_le_t_minus_invR_times_J_with_Q := (iterate_closure_under_ops_valuation_ring_transcendental_bounds hG (le_refl ring_hom_valuation_descend) (main_theorem_chain_2_main_implication_chains (x := 1) (by norm_num))).1
      have ackermann_bound_by_A := (iterate_closure_under_ops_valuation_ring_transcendental_bounds hG a_le_t_minus_invR_times_J_with_Q ((main_theorem_chain_2_main_implication_chains (x := 5) (by norm_num)).trans (mono (by norm_num)))).2.2
      have iterate_ack_four_le_ack_six := (iterate_closure_under_ops_valuation_ring_transcendental_bounds hG ((main_theorem_chain_2_main_implication_chains (x := 3) (by norm_num)).trans (mono (by norm_num))) ackermann_bound_by_A).2.1
      have a7 := (iterate_closure_under_ops_valuation_ring_transcendental_bounds hG ((main_theorem_chain_2_main_implication_chains (x := 1) (by norm_num)).trans (mono (by norm_num))) iterate_ack_four_le_ack_six).1
      have complex_expression_le_bound := (iterate_closure_under_ops_valuation_ring_transcendental_bounds hG eta2_over_eta3_cubed (main_theorem_chain_2_main_implication_chains (x := 1) (by norm_num))).1
      have bound_le_two_pow_threshold := (iterate_closure_under_ops_valuation_ring_transcendental_bounds hG complex_expression_le_bound ((main_theorem_chain_2_main_implication_chains (x := 4) (by norm_num)).trans (mono (by norm_num)))).2.2
      have poly_struct_invariance := (iterate_closure_under_ops_valuation_ring_transcendental_bounds hG ((main_theorem_chain_2_main_implication_chains (x := 3) (by norm_num)).trans (mono (by norm_num))) bound_le_two_pow_threshold).2.1
      have h_bound_le_threshold := (iterate_closure_under_ops_valuation_ring_transcendental_bounds hG (poly_struct_invariance.trans (mono (by norm_num))) a7).2.1
      have combined_symplectic_specialization_result := (iterate_closure_under_ops_valuation_ring_transcendental_bounds hG (a7.trans (mono (by norm_num))) h_bound_le_threshold).1
      have h_derivation_bound := (iterate_closure_under_ops_valuation_ring_transcendental_bounds hG (mono (i := 6) (j := 9) (by norm_num)) combined_symplectic_specialization_result).2.1
      exact h_derivation_bound.trans (mono (by norm_num))
    have chain_rule_bound : ((existence_of_good_step : ℕ) : ℝ) * (1 + 3 * e ^ 5 + 3 * m ^ 4 * (1 + 3 * e ^ 5)) ≤ G^[20] g := by
      have := (Nat.cast_le (α := ℝ)).mpr nat
      rw [he, hm]; push_cast at this ⊢; exact this
    have : ht (valuation_apply_x O b) ≤ (G^[20] g : ℝ) * X :=
      hN.trans (mul_le_mul_of_nonneg_right chain_rule_bound (by linarith))
    linarith
  have h_g_dominates : g ≤ G g := ((growth_hierarchy_axioms_holds G hG).1 g).le
  have param_bound_2 : ∀ c ∈ S, (polynomial_closure c).encard ≤ G^[7] g := by
    intro c _
    set H1 := H + ht (-c) with one_le_h
    have hc1 : 0 ≤ ht (-c) := ht_nonneg_heights_valuations_kahler_3 _
    have height_ge_one : 0 ≤ H1 := by linarith
    have hrep := is_difference_add hG height_ge_one (condition_monotone_in_parameters ha le_rfl (by linarith))
      (algebra_map_satisfies_valuation_ring_transcendental_bounds (t := t) (y := y) (g := g) height_ge_one (-c) (by linarith))
    have kernel_nonzero : a + algebraMap F K (-c) ≠ 0 := by
      intro h; apply pred_trace
      rw [map_neg, ← sub_eq_add_neg, sub_eq_zero] at h
      rw [h]; exact isAlgebraic_algebraMap c
    have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ G g := by
      exact_mod_cast Nat.succ_le_of_lt ((Nat.zero_le g).trans_lt ((growth_hierarchy_axioms_holds G hG).1 g))
    have h_height_sum_bound_2 : bounded_level_bound P ≤ G g * (1 + H1) := by nlinarith
    have := encard_bound_for_valuations_with_height_condition hV hG hM ⟨hP.1.trans h_g_dominates, fun i => (hP.2 i).trans h_g_dominates⟩ h_height_sum_bound_2
      hrep kernel_nonzero
    rw [show G^[7] g = G^[6] (G g) from Function.iterate_succ_apply G 6 g]
    exact (Set.encard_le_encard fun O hO => Or.inl hO).trans this
  have hn : finrank F⟮t⟯ K ≤ g := hrank ▸ hP.1
  have h_log_nonneg_7 : P.leadingCoeff.natDegree ≤ g := hP.2 _
  have h_encard_bound_3 : lie_algebra_map_structure.encard ≤ existence_of_good_step := encard_bound_for_valuations_with_height_condition hV hG hM hP h_height_bound_15 hb corollary_Q
  have h_encard_bound_5 : lift_family_to.encard ≤ existence_of_good_step := encard_bound_for_valuations_with_height_condition hV hG hM hP h_height_bound_15 ha ha0
  have h_comm : Ti.encard ≤ (2 * finrank F⟮t⟯ K : ℕ) := encard_poles_of_transcendental_bound hV hM.transcendental hfin
  have h_encard_bound_8 : lie_algebra_height_and_submodule.encard ≤ (P.leadingCoeff.natDegree * (2 * finrank F⟮t⟯ K) : ℕ) :=
    encard_zeros_of_eval_bound hV hM.transcendental hfin lead_coeff_ne_zero
  have encard_bound_2 : (⋃ c ∈ S, polynomial_closure c).encard ≤ (S.card * G^[7] g : ℕ) := by
    refine (Finset.set_encard_biUnion_le S polynomial_closure).trans ?_
    refine (Finset.sum_le_card_nsmul S _ _ param_bound_2).trans ?_
    simp [nsmul_eq_mul]
  have h_encard_le_card : S.card ≤ ring_hom_valuation_descend :=
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (h_aux_poly.1.2 i0))
  have u1 := Set.encard_union_le lie_algebra_map_structure lift_family_to
  have primrec_snd_unpair := Set.encard_union_le (lie_algebra_map_structure ∪ lift_family_to) Ti
  have witt_vector_generator_root_height_bounds_3_2 := Set.encard_union_le (lie_algebra_map_structure ∪ lift_family_to ∪ Ti) lie_algebra_height_and_submodule
  have u4 := Set.encard_union_le (lie_algebra_map_structure ∪ lift_family_to ∪ Ti ∪ lie_algebra_height_and_submodule) (⋃ c ∈ S, polynomial_closure c)
  have total : (lie_algebra_map_structure ∪ lift_family_to ∪ Ti ∪ lie_algebra_height_and_submodule ∪ ⋃ c ∈ S, polynomial_closure c).encard ≤ ((existence_of_good_step + existence_of_good_step + 2 * finrank F⟮t⟯ K +
      P.leadingCoeff.natDegree * (2 * finrank F⟮t⟯ K) + S.card * G^[7] g : ℕ) : ℕ∞) := by
    simp only [Nat.cast_add]
    exact u4.trans (add_le_add (witt_vector_generator_root_height_bounds_3_2.trans (add_le_add (primrec_snd_unpair.trans (add_le_add
      (u1.trans (add_le_add h_encard_bound_3 h_encard_bound_5)) h_comm)) h_encard_bound_8)) encard_bound_2)
  have t1 := (iterate_closure_under_ops_valuation_ring_transcendental_bounds hG (le_refl existence_of_good_step) (le_refl existence_of_good_step)).1
  have t2 := (iterate_closure_under_ops_valuation_ring_transcendental_bounds hG (main_theorem_chain_2_main_implication_chains (x := 2) (by norm_num)) (hn.trans eta2_over_eta3_cubed)).2.1
  have bound_on_bind_one_pow_lie_lattice_entry_bounds := (iterate_closure_under_ops_valuation_ring_transcendental_bounds hG ((h_log_nonneg_7.trans eta2_over_eta3_cubed).trans (mono (by norm_num))) t2).2.1
  have symplectic_action_implies_matrix_en := (iterate_closure_under_ops_valuation_ring_transcendental_bounds hG (h_encard_le_card.trans (mono (i := 3) (j := 7) (by norm_num)))
    (le_refl (G^[7] g))).2.1
  have height_decrease_and_nor_bound_conclusion := (iterate_closure_under_ops_valuation_ring_transcendental_bounds hG t1 (t2.trans (mono (by norm_num)))).1
  have relation_implies_algebraicity_lie_lattice_entry_bounds := (iterate_closure_under_ops_valuation_ring_transcendental_bounds hG height_decrease_and_nor_bound_conclusion (bound_on_bind_one_pow_lie_lattice_entry_bounds.trans (mono (by norm_num)))).1
  have roundtrip := (iterate_closure_under_ops_valuation_ring_transcendental_bounds hG relation_implies_algebraicity_lie_lattice_entry_bounds (symplectic_action_implies_matrix_en.trans (mono (by norm_num)))).1
  exact (Set.encard_le_encard hsub).trans (total.trans (by exact_mod_cast roundtrip.trans (mono (by norm_num))))

end valuation_height_bounds_4.heights_valuations_kahler.valuation_ring_transcendental_bounds
