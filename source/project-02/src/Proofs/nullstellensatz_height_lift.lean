module
public import Proofs.matrix_block_valuation_bounds
public import Proofs.wronskian_derivations_test
public import Proofs.fast_growing_iterate_bounds
public import Proofs.valuation_ring_hom_properties_6

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_framework_2.modular_forms_eisenstein_galois
open diophantine_approximation_height_bounds Module bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.Field bounded_height_framework.V.adelic_transcendence_setup bounded_height_framework.V.adelic_transcendence_setup.finite_places_bijection
open bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois (var_selector main_hypotheses_bundle_main_approximation_theorem)
open bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.valuation_algebraic_properties_and_monotonicity (val_map_det det_mem_valuation_subring_intermediate_field_integral_subalgebra valuation_val_mul val_add_height_bound_valuation_framework ring_hom_preserves_one_discriminant_height_main valuation_zero_at_zero_valuation_residue_field_approximation val_inverse)
open Fintype (card)

private theorem evaluation_divisibility_monotone {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g h : ℕ} (hgh : g ≤ h)
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant h y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans hgh, hb.2.trans (Nat.pow_le_pow_right (by norm_num) hgh)⟩, he⟩

private theorem ht_nonneg_derivation_lift_properties_4 (x : ℚ) : 0 ≤ ht x := by
  unfold ht
  positivity

private theorem mono_exponent_x {X : reduction_problem_data} {g h e e' : ℕ} {J : ℝ} (hgh : g ≤ h) (he : e' ≤ e)
    (hX : X.valuation_compatibility_state_machine_expansion g e J) : X.valuation_compatibility_state_machine_expansion h e' J := by
  obtain ⟨hS, hT, h_smooth_number_bound, hG⟩ := hX
  have left_kernel_of_one_minus_eps : (0 : ℝ) ≤ J := le_trans (Nat.cast_nonneg _) h_smooth_number_bound.1
  have h_in_adjoin : (g : ℝ) ≤ h := Nat.cast_le.2 hgh
  have coroot_commutes_with_other_e : (e' : ℝ) ≤ e := Nat.cast_le.2 he
  unfold reduction_problem_data.has_nat_size at hS
  refine ⟨?_, ⟨fun l => (hT.1 l).trans (mul_le_mul_of_nonneg_right h_in_adjoin left_kernel_of_one_minus_eps),
    fun i => (hT.2 i).trans (mul_le_mul_of_nonneg_right h_in_adjoin left_kernel_of_one_minus_eps)⟩,
    ⟨coroot_commutes_with_other_e.trans h_smooth_number_bound.1, fun k => le_trans (mul_le_mul_of_nonneg_right coroot_commutes_with_other_e (ht_nonneg_derivation_lift_properties_4 _)) (h_smooth_number_bound.2 k)⟩,
    fun f hf => hG f (evaluation_divisibility_monotone he hf)⟩
  exact ⟨hS.indep, hS.base, hS.top, hS.card_le.trans hgh, fun j => evaluation_divisibility_monotone hgh (hS.size.1 j),
    fun l => evaluation_divisibility_monotone hgh (hS.size.2.1 l), fun i => evaluation_divisibility_monotone hgh (hS.size.2.2 i)⟩

private theorem derivation_det_nonzero_exists_sigma (expansion : derivation_span_by_transcendence_basis) (X : reduction_problem_data) {κ : Type} [Fintype κ]
    [DecidableEq κ] {v : κ → Derivation ℚ X.K X.K} (h0 : ∀ a, ∀ x ∈ X.κ, v a x = 0)
    (hli : LinearIndependent X.K v) :
    ∃ σ : κ → Fin X.s, (Matrix.of fun a k => v a (X.T (σ k))).det ≠ 0 := by
  classical
  set V : Matrix κ (Fin X.s) X.K := Matrix.of fun a j => v a (X.T j) with hV
  have height_bound_bilinear : LinearIndependent X.K V.row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hcj : ∀ j, ∑ a, c a * v a (X.T j) = 0 := fun j => by
      have := congrFun hc j
      simpa [hV, Matrix.row, Finset.sum_apply] using this
    have hE : (∑ a, c a • v a) = 0 := by
      have k_nonneg : ∀ x ∈ X.κ, (∑ a, c a • v a) x = 0 := fun x hx => by
        rw [bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois.valuation_dimension_and_covering_bounds.sum_derivations_apply_pointwise_growth_derivations_and_transcendence]
        exact Finset.sum_eq_zero fun a _ => by rw [Derivation.smul_apply, h0 a x hx, smul_zero]
      rw [expansion X.K X.κ X.s X.T X.D X.basis ⟨X.vertical, X.dual⟩ _ k_nonneg]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois.valuation_dimension_and_covering_bounds.sum_derivations_apply_pointwise_growth_derivations_and_transcendence]
      simp only [Derivation.smul_apply, smul_eq_mul]
      rw [hcj j, zero_smul]
    exact Fintype.linearIndependent_iff.1 hli c hE
  have hr : V.rank = card κ := by
    rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card height_bound_bilinear]
  obtain ⟨ι', p, hp, h_deformation, h_ring_extension⟩ := exists_linearIndependent' X.K V.col
  have : Finite ι' := Finite.of_injective p hp
  let _ : Fintype ι' := Fintype.ofFinite ι'
  have hcard : card ι' = card κ := by
    rw [← finrank_span_eq_card h_ring_extension, h_deformation, ← Matrix.rank_eq_finrank_span_cols, hr]
  let eq : κ ≃ ι' := (Fintype.equivOfCardEq hcard).symm
  refine ⟨p ∘ eq, ?_⟩
  have hunit := (Matrix.linearIndependent_cols_iff_isUnit
    (A := Matrix.of fun a k => v a (X.T ((p ∘ eq) k)))).1 (h_ring_extension.comp eq eq.injective)
  exact ((Matrix.isUnit_iff_isUnit_det _).1 hunit).ne_zero

private def test_functions (X : reduction_problem_data) : Fin 3 → Fin X.s → X.K
  | 0, j => X.T j
  | 1, j => 1 + X.T j
  | 2, j => 1 + (X.T j)⁻¹

private def three_element_inverse_map (X : reduction_problem_data) : Fin 3 → Fin X.s → X.K
  | 0, j => (X.T j)⁻¹
  | 1, j => (1 + X.T j)⁻¹
  | 2, j => -((X.T j)⁻¹ ^ 2) / (1 + (X.T j)⁻¹)

private theorem test_functions_in_set (X : reduction_problem_data) {g : ℕ} {Φ : Finset X.K} (hΦ : X.fiber_data_structure g Φ) (m : Fin 3)
    (j : Fin X.s) : test_functions X m j ∈ Φ := by
  match m with
  | 0 => exact (hΦ.2.2 j).1
  | 1 => exact (hΦ.2.2 j).2.1
  | 2 => exact (hΦ.2.2 j).2.2

private theorem three_element_inverse_map_nonzero (X : reduction_problem_data) {g : ℕ} {Φ : Finset X.K} (hΦ : X.fiber_data_structure g Φ) (m : Fin 3)
    (j : Fin X.s) : three_element_inverse_map X m j ≠ 0 := by
  have h0 := hΦ.2.1 _ (hΦ.2.2 j).1
  have h1 := hΦ.2.1 _ (hΦ.2.2 j).2.1
  have h2 := hΦ.2.1 _ (hΦ.2.2 j).2.2
  match m with
  | 0 => exact inv_ne_zero h0
  | 1 => exact inv_ne_zero h1
  | 2 => exact div_ne_zero (neg_ne_zero.2 (pow_ne_zero _ (inv_ne_zero h0))) h2

private theorem derivation_ratio_formula (X : reduction_problem_data) (d : Derivation ℚ X.K X.K) (m : Fin 3) (j : Fin X.s) :
    d (test_functions X m j) / test_functions X m j = three_element_inverse_map X m j * d (X.T j) := by
  match m with
  | 0 => simp [test_functions, three_element_inverse_map, div_eq_inv_mul]
  | 1 => simp [test_functions, three_element_inverse_map, div_eq_inv_mul]
  | 2 =>
    simp only [test_functions, three_element_inverse_map, map_add, Derivation.map_one_eq_zero, zero_add, Derivation.leibniz_inv,
      smul_eq_mul]
    ring

private theorem nonzero_composition (X : reduction_problem_data) {g : ℕ} {Φ : Finset X.K} (hΦ : X.fiber_data_structure g Φ) {κ : Type}
    [Fintype κ] [DecidableEq κ] {v : κ → Derivation ℚ X.K X.K} {σ : κ → Fin X.s}
    (hσ : (Matrix.of fun a k => v a (X.T (σ k))).det ≠ 0) (ch : κ → Fin 3) :
    wronskian_determinant_diophantine_approximation_framework_2_2 v (fun k => test_functions X (ch k) (σ k)) ≠ 0 := by
  have hM : (Matrix.of fun a k => v a (test_functions X (ch k) (σ k)) / test_functions X (ch k) (σ k)) =
      Matrix.of fun a k => three_element_inverse_map X (ch k) (σ k) * (Matrix.of fun a k => v a (X.T (σ k))) a k := by
    ext a k
    simp only [Matrix.of_apply]
    exact derivation_ratio_formula X (v a) _ _
  rw [wronskian_determinant_diophantine_approximation_framework_2_2, hM, Matrix.det_mul_row]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => three_element_inverse_map_nonzero X hΦ _ _) hσ

private theorem exists_for_three_element (X : reduction_problem_data) (E : Finset Nat.Primes) (w : Option Nat.Primes) (j : Fin X.s)
    (h1 : X.z.val (1 + X.T j) = 1 + X.z.val (X.T j))
    (h2 : X.z.val (1 + (X.T j)⁻¹) = 1 + (X.z.val (X.T j))⁻¹) :
    ∃ m : Fin 3, X.valid_row_add_condition E w (test_functions X m j) := by
  rcases w with _ | q
  · exact ⟨0, fun q hq => by cases hq⟩
  · rcases bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois.valuation_dimension_and_covering_bounds.padic_norm_trichotomy q (X.z.val (X.T j)) with h' | h' | h'
    · refine ⟨0, fun q' hq' _ => ?_⟩
      obtain rfl := Option.some_inj.1 hq'
      simp [weighted_norm_adelic_transcendence_setup, test_functions, h']
    · refine ⟨1, fun q' hq' _ => ?_⟩
      obtain rfl := Option.some_inj.1 hq'
      simp [weighted_norm_adelic_transcendence_setup, test_functions, h1, h']
    · refine ⟨2, fun q' hq' _ => ?_⟩
      obtain rfl := Option.some_inj.1 hq'
      simp [weighted_norm_adelic_transcendence_setup, test_functions, h2, h']

open Classical in
private def local_height_candidate (X : reduction_problem_data) (E : Finset Nat.Primes) (Φ : Finset X.K) {κ : Type} [Fintype κ]
    [DecidableEq κ] (v : κ → Derivation ℚ X.K X.K) (w : Option Nat.Primes) (F : κ → Φ) : ℝ :=
  weighted_norm_adelic_transcendence_setup w (if ∀ k, X.valid_row_add_condition E w (F k) then X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 v fun k => (F k : X.K)) else 0)

open Classical in
private theorem local_height_as_supremum (nonempty_extension_existence_valuation_ideal_multiplicative_properties : main_hypotheses_bundle_main_approximation_theorem) (X : reduction_problem_data) (E : Finset Nat.Primes) (Φ : Finset X.K) {κ : Type}
    [Fintype κ] [DecidableEq κ] (v : κ → Derivation ℚ X.K X.K) (w : Option Nat.Primes)
    (hA : ∀ a, ∀ f ∈ Φ, v a f / f ∈ X.z.A) :
    X.max_det_norm E Φ v w = ⨆ F : κ → Φ, local_height_candidate X E Φ v w F := by
  simp only [reduction_problem_data.max_det_norm, height_correction_term_height_correction_bilinear_congruence]
  refine iSup_congr fun F => ?_
  rw [nonempty_extension_existence_valuation_ideal_multiplicative_properties.1, local_height_candidate]
  congr 1
  split_ifs with h
  · rw [wronskian_determinant_diophantine_approximation_framework_2_2, val_map_det X.z (Matrix.of fun a k => v a (F k) / F k) (fun a k => hA a _ (F k).2),
      ← Matrix.det_transpose (Matrix.map _ _)]
    congr 1
    ext b a
    simp [h b, reduction_problem_data.row]
  · obtain ⟨b, hb⟩ := not_forall.1 h
    exact Matrix.det_eq_zero_of_row_eq_zero b fun a => by simp [hb]

private theorem weighted_abs_nonneg (nonempty_extension_existence_valuation_ideal_multiplicative_properties : main_hypotheses_bundle_main_approximation_theorem) (w : Option Nat.Primes) (x : ℚ) : 0 ≤ weighted_norm_adelic_transcendence_setup w x := by
  rw [← nonempty_extension_existence_valuation_ideal_multiplicative_properties.1]
  exact AbsoluteValue.nonneg _ _

private theorem weighted_abs_mul (nonempty_extension_existence_valuation_ideal_multiplicative_properties : main_hypotheses_bundle_main_approximation_theorem) (w : Option Nat.Primes) (x y : ℚ) :
    weighted_norm_adelic_transcendence_setup w (x * y) = weighted_norm_adelic_transcendence_setup w x * weighted_norm_adelic_transcendence_setup w y := by
  rw [← nonempty_extension_existence_valuation_ideal_multiplicative_properties.1, ← nonempty_extension_existence_valuation_ideal_multiplicative_properties.1, ← nonempty_extension_existence_valuation_ideal_multiplicative_properties.1, map_mul]

private theorem weighted_abs_pos (nonempty_extension_existence_valuation_ideal_multiplicative_properties : main_hypotheses_bundle_main_approximation_theorem) (w : Option Nat.Primes) {x : ℚ} (hx : x ≠ 0) : 0 < weighted_norm_adelic_transcendence_setup w x := by
  rw [← nonempty_extension_existence_valuation_ideal_multiplicative_properties.1]
  exact (var_selector w).pos hx

private theorem weighted_abs_zero (nonempty_extension_existence_valuation_ideal_multiplicative_properties : main_hypotheses_bundle_main_approximation_theorem) (w : Option Nat.Primes) : weighted_norm_adelic_transcendence_setup w 0 = 0 := by
  rw [← nonempty_extension_existence_valuation_ideal_multiplicative_properties.1]
  exact map_zero _

private theorem main_height_bound_nullstellensatz_lift_framework (nonempty_extension_existence_valuation_ideal_multiplicative_properties : main_hypotheses_bundle_main_approximation_theorem) (expansion : derivation_span_by_transcendence_basis) {G G' : ℕ → ℕ}
    (h_iso : Lift G G') (sizes : has_nat_size.entropy_admissibility G) (values : evaluation_at_maximal_ideal G) (bounded_length_list_set : axiom_jacobian_criterion G) (X : reduction_problem_data)
    (E : Finset Nat.Primes) (Φ : Finset X.K) (g : ℕ) {κ : Type} [Fintype κ] [DecidableEq κ]
    (v : κ → Derivation ℚ X.K X.K) (J : ℝ) (hX : X.valuation_compatibility_state_machine_expansion g (G' g) J) (hΦ : X.fiber_data_structure g Φ)
    (frame_derivative_formula : X.admissible_data_condition_linear_recurrence_and_polynomial_bounds g v) :
    (∀ f : κ → X.K, (∀ k, f k ∈ Φ) → wronskian_determinant_diophantine_approximation_framework_2_2 v f ∈ X.z.A) ∧
    (∀ w, 0 < X.max_det_norm E Φ v w ∧ (∃ f : κ → X.K, (∀ k, f k ∈ Φ ∧ X.valid_row_add_condition E w (f k)) ∧ wronskian_determinant_diophantine_approximation_framework_2_2 v f ≠ 0 ∧
        X.max_det_norm E Φ v w = weighted_norm_adelic_transcendence_setup w (X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 v f))) ∧
      ∀ f : κ → X.K, (∀ k, f k ∈ Φ ∧ X.valid_row_add_condition E w (f k)) → weighted_norm_adelic_transcendence_setup w (X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 v f)) ≤
        X.max_det_norm E Φ v w) ∧
    (Function.support fun w => Real.log (X.max_det_norm E Φ v w)).Finite ∧ |X.atom_2 E Φ v| ≤ G' g * J := by
  classical
  have hG : good_function_structure_probabilistic_independence_bounds G := h_iso.1
  have left_kernel_of_one_minus_eps : (0 : ℝ) ≤ J := le_trans (Nat.cast_nonneg _) hX.2.2.1.1
  have hS : field_extension_data g X.totranscendence_data_diophantine_approximation_framework_2 X.y X.c X.w := hX.1
  have hsg : X.s ≤ g := by have := hS.card_le; omega
  have h_card_pair_sum : card κ ≤ X.s := (bounded_length_list_set X g κ v hX.1 frame_derivative_formula).1
  let B : alg_indep_data_algebraic_independence_bounding := { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := hS.indep }
  have hentry : ∀ a, ∀ f ∈ Φ, bounded_dependence_with_constant (G^[3] g) X.y (v a f / f) := by
    intro a f hf
    have rational_in_zmultiples_implies_zero : bounded_dependence_with_constant g X.y f := hΦ.1.2 f hf
    have hf1 : bounded_dependence_with_constant (G g) X.y f := evaluation_divisibility_monotone (hG.lower_tail_sup g).le rational_in_zmultiples_implies_zero
    have hd : bounded_dependence_with_constant (G g) X.y (v a f) := (bounded_length_list_set X g κ v hX.1 frame_derivative_formula).2.1 a f rational_in_zmultiples_implies_zero
    have hi : bounded_dependence_with_constant (G (G g)) X.y f⁻¹ := (sizes.1 B (G g) f f hf1 hf1).2.2.2.1
    have hd' : bounded_dependence_with_constant (G (G g)) X.y (v a f) := evaluation_divisibility_monotone (hG.lower_tail_sup _).le hd
    rw [div_eq_mul_inv]
    exact (sizes.1 B (G (G g)) (v a f) f⁻¹ hd' hi).2.1
  have h_bounded_dependence_23 : ∀ f : κ → X.K, (∀ k, f k ∈ Φ) → bounded_dependence_with_constant (G^[4] g) X.y (wronskian_determinant_diophantine_approximation_framework_2_2 v f) := fun f hf =>
    (sizes.2.1 B (G^[3] g) κ).2 (Matrix.of fun a k => v a (f k) / f k)
      ((h_card_pair_sum.trans hsg).trans (hG.le_iterate_self 3 g)) fun a k => hentry a (f k) (hf k)
  have mem_adjoin : ∀ x, ∀ i ≤ 99, bounded_dependence_with_constant (G^[i] g) X.y x → x ∈ X.z.A := fun x i hi hx =>
    hX.2.2.2 x (evaluation_divisibility_monotone (h_iso.le le_rfl hi) hx)
  have shift_in_subalgebra : ∀ a, ∀ f ∈ Φ, v a f / f ∈ X.z.A := fun a f hf =>
    mem_adjoin _ 3 (by norm_num) (hentry a f hf)
  have h_wronskian_mem : ∀ f : κ → X.K, (∀ k, f k ∈ Φ) → wronskian_determinant_diophantine_approximation_framework_2_2 v f ∈ X.z.A := fun f hf =>
    mem_adjoin _ 4 (by norm_num) (h_bounded_dependence_23 f hf)
  have h_extra_prop_2 : G (G^[4] g) = G^[5] g := (Function.iterate_succ_apply' G 4 g).symm
  have h_val_compat_4 : X.valuation_compatibility_state_machine_expansion (G^[4] g) (G (G^[4] g)) J :=
    mono_exponent_x (hG.le_iterate_self 4 g) (h_iso.le (le_of_eq h_extra_prop_2) (by norm_num)) hX
  have complex_sign_to_zmod2 := (values X (G^[4] g) J).2 h_val_compat_4
  have hT : ∀ j, X.z.val (1 + X.T j) = 1 + X.z.val (X.T j) ∧
      X.z.val (1 + (X.T j)⁻¹) = 1 + (X.z.val (X.T j))⁻¹ := fun j => by
    have h_mem_4 := X.mem.2.2 j
    have valuation_subring_integral_2 : X.z.val (X.T j) ≠ 0 :=
      (complex_sign_to_zmod2 _ (evaluation_divisibility_monotone (hG.le_iterate_self 4 g) (hΦ.1.2 _ (hΦ.2.2 j).1))).1 (hΦ.2.1 _ (hΦ.2.2 j).1)
    obtain ⟨h_compat, hiv⟩ := val_inverse X.z X.isLocal h_mem_4 valuation_subring_integral_2
    refine ⟨by rw [val_add_height_bound_valuation_framework X.z X.z.A.one_mem h_mem_4, ring_hom_preserves_one_discriminant_height_main], ?_⟩
    rw [val_add_height_bound_valuation_framework X.z X.z.A.one_mem h_compat, ring_hom_preserves_one_discriminant_height_main, hiv]
  obtain ⟨σ, hσ⟩ := derivation_det_nonzero_exists_sigma expansion X frame_derivative_formula.1 frame_derivative_formula.2.1
  have hpos : ∀ w, ∃ F : κ → Φ, (∀ k, X.valid_row_add_condition E w (F k)) ∧
      X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 v fun k => (F k : X.K)) ≠ 0 := fun w => by
    choose m hm using fun j => exists_for_three_element X E w j (hT j).1 (hT j).2
    have hf : ∀ k, test_functions X (m (σ k)) (σ k) ∈ Φ := fun k => test_functions_in_set X hΦ _ _
    exact ⟨fun k => ⟨test_functions X (m (σ k)) (σ k), hf k⟩, fun k => hm _,
      (complex_sign_to_zmod2 _ (h_bounded_dependence_23 _ hf)).1 (nonzero_composition X hΦ hσ fun k => m (σ k))⟩
  have hvol := fun w => local_height_as_supremum nonempty_extension_existence_valuation_ideal_multiplicative_properties X E Φ v w shift_in_subalgebra
  have hbdd : ∀ w, BddAbove (Set.range (local_height_candidate X E Φ v w)) := fun w => (Set.finite_range _).bddAbove
  have exists_orthogonal_nilpotent_element : ∀ w (F : κ → Φ), (∀ k, X.valid_row_add_condition E w (F k)) →
      local_height_candidate X E Φ v w F = weighted_norm_adelic_transcendence_setup w (X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 v fun k => (F k : X.K))) := fun w F h => by
    simp only [local_height_candidate, h, implies_true, ↓reduceIte]
  have hlocal : ∀ w, 0 < X.max_det_norm E Φ v w ∧ ∃ F : κ → Φ, (∀ k, X.valid_row_add_condition E w (F k)) ∧
      X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 v fun k => (F k : X.K)) ≠ 0 ∧
      X.max_det_norm E Φ v w = weighted_norm_adelic_transcendence_setup w (X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 v fun k => (F k : X.K))) := fun w => by
    obtain ⟨F₀, hF₀, h_pos_witness⟩ := hpos w
    have hlt : 0 < X.max_det_norm E Φ v w := by
      rw [hvol w]
      exact lt_of_lt_of_le (by rw [exists_orthogonal_nilpotent_element w F₀ hF₀]; exact weighted_abs_pos nonempty_extension_existence_valuation_ideal_multiplicative_properties w h_pos_witness) (le_ciSup (hbdd w) F₀)
    refine ⟨hlt, ?_⟩
    have : Nonempty (κ → Φ) := ⟨F₀⟩
    obtain ⟨F, hF⟩ := exists_eq_ciSup_of_finite (f := local_height_candidate X E Φ v w)
    have h_f : X.max_det_norm E Φ v w = local_height_candidate X E Φ v w F := by rw [hvol w, hF]
    have hFa : ∀ k, X.valid_row_add_condition E w (F k) := by
      by_contra hn
      have h0 : local_height_candidate X E Φ v w F = 0 := by simp only [local_height_candidate, hn, ↓reduceIte, weighted_abs_zero nonempty_extension_existence_valuation_ideal_multiplicative_properties]
      rw [h_f, h0] at hlt
      exact lt_irrefl _ hlt
    refine ⟨F, hFa, fun h0 => ?_, by rw [h_f, exists_orthogonal_nilpotent_element w F hFa]⟩
    rw [h_f, exists_orthogonal_nilpotent_element w F hFa, h0, weighted_abs_zero nonempty_extension_existence_valuation_ideal_multiplicative_properties] at hlt
    exact lt_irrefl _ hlt
  have h_det_norm_pos : ∀ w, 0 < X.max_det_norm E Φ v w ∧ (∃ f : κ → X.K, (∀ k, f k ∈ Φ ∧ X.valid_row_add_condition E w (f k)) ∧
      wronskian_determinant_diophantine_approximation_framework_2_2 v f ≠ 0 ∧ X.max_det_norm E Φ v w = weighted_norm_adelic_transcendence_setup w (X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 v f))) ∧
      ∀ f : κ → X.K, (∀ k, f k ∈ Φ ∧ X.valid_row_add_condition E w (f k)) → weighted_norm_adelic_transcendence_setup w (X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 v f)) ≤
        X.max_det_norm E Φ v w := fun w => by
    obtain ⟨hlt, F, hFa, hF0, h_f⟩ := hlocal w
    refine ⟨hlt, ⟨fun k => F k, fun k => ⟨(F k).2, hFa k⟩, fun h0 => hF0 (by rw [h0, valuation_zero_at_zero_valuation_residue_field_approximation]), h_f⟩, ?_⟩
    intro f hf
    rw [hvol w]
    refine le_ciSup_of_le (hbdd w) (fun k => ⟨f k, (hf k).1⟩) ?_
    rw [exists_orthogonal_nilpotent_element w _ fun k => (hf k).2]
  let N : Finset (κ → Φ) := Finset.univ.filter fun F => X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 v fun k => (F k : X.K)) ≠ 0
  obtain ⟨hfin, hsum, hbound⟩ := bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois.valuation_dimension_and_covering_bounds.log_sum_bound_via_decomposition N
    (fun w => X.max_det_norm E Φ v w) (fun _ => 1) (fun w => X.max_det_norm E Φ v w)
    (fun F w => weighted_norm_adelic_transcendence_setup w (X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 v fun k => (F k : X.K))))
    (fun F => 2 * ht (X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 v fun k => (F k : X.K))))
    (fun w => (one_mul _).symm) (fun _ => one_pos) (fun w => (hlocal w).1)
    (fun w => by
      obtain ⟨-, F, -, hF0, h_f⟩ := hlocal w
      exact ⟨F, Finset.mem_filter.2 ⟨Finset.mem_univ _, hF0⟩, h_f⟩)
    (by simp) (by simp)
    (fun F hF => (nonempty_extension_existence_valuation_ideal_multiplicative_properties.2.2 _ (Finset.mem_filter.1 hF).2).1)
    (fun F hF => (nonempty_extension_existence_valuation_ideal_multiplicative_properties.2.2 _ (Finset.mem_filter.1 hF).2).2.2)
  refine ⟨h_wronskian_mem, h_det_norm_pos, hfin, ?_⟩
  have hx : card (κ → Φ) ≤ G^[1] g := by
    rw [Fintype.card_fun, Fintype.card_coe]
    exact hG.two_pow_q_le_C (i := 0) hΦ.1.1 (h_card_pair_sum.trans hsg)
  have h2 : 2 ≤ G^[5] g := by have := hG.iterate_growth_bound_growing_function_iteration_bounds 5 g; omega
  have H_product_rule : card (κ → Φ) * (2 * G^[5] g) ≤ G' g :=
    h_iso.le (hG.entropy_subadditive (i := 6) (hG.up hx (by norm_num)) (hG.entropy_subadditive (i := 5) h2 le_rfl)) (by norm_num)
  have h_approx_bound_16 : ∀ F ∈ N, 2 * ht (X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 v fun k => (F k : X.K))) ≤ 2 * ((G^[5] g : ℕ) * J) := by
    intro F _
    have := (complex_sign_to_zmod2 _ (h_bounded_dependence_23 _ fun k => (F k).2)).2.1
    rw [h_extra_prop_2] at this
    linarith
  calc |X.atom_2 E Φ v| = |∑ᶠ w, Real.log (X.max_det_norm E Φ v w)| := rfl
    _ ≤ ∑ F ∈ N, 2 * ht (X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 v fun k => (F k : X.K))) := hbound
    _ ≤ ∑ F ∈ N, 2 * ((G^[5] g : ℕ) * J) := Finset.sum_le_sum h_approx_bound_16
    _ = N.card * (2 * ((G^[5] g : ℕ) * J)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ card (κ → Φ) * (2 * ((G^[5] g : ℕ) * J)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast (Finset.card_le_univ N)
    _ = ((card (κ → Φ) * (2 * G^[5] g) : ℕ) : ℝ) * J := by push_cast; ring
    _ ≤ G' g * J := mul_le_mul_of_nonneg_right (by exact_mod_cast H_product_rule) left_kernel_of_one_minus_eps

private theorem wronskian_change_of_basis_nullstellensatz_lift_framework {K : Type} [Field K] [CharZero K] {κ κ' : Type} [Fintype κ] [DecidableEq κ]
    [Fintype κ'] [DecidableEq κ'] (u : κ' → Derivation ℚ K K) (v : κ → Derivation ℚ K K) (e : κ' ≃ κ)
    (C : κ' → κ → K) (hC : ∀ a', ∑ a, C a' a • v a = u a') (f : κ' → K) :
    wronskian_determinant_diophantine_approximation_framework_2_2 u f = (Matrix.of fun a' b' => C a' (e b')).det * wronskian_determinant_diophantine_approximation_framework_2_2 v (f ∘ e.symm) := by
  have hM : (Matrix.of fun a' i => u a' (f i) / f i) =
      (Matrix.of fun a' b' => C a' (e b')) * Matrix.of fun b' i => v (e b') (f i) / f i := by
    ext a' i
    simp only [Matrix.of_apply, Matrix.mul_apply]
    rw [← hC a', bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois.valuation_dimension_and_covering_bounds.sum_derivations_apply_pointwise_growth_derivations_and_transcendence, Finset.sum_div]
    refine (Fintype.sum_equiv e _ _ fun b' => ?_).symm
    rw [Derivation.smul_apply, smul_eq_mul]
    ring
  have hN : (Matrix.of fun b' i => v (e b') (f i) / f i).det = wronskian_determinant_diophantine_approximation_framework_2_2 v (f ∘ e.symm) := by
    rw [wronskian_determinant_diophantine_approximation_framework_2_2, ← Matrix.det_submatrix_equiv_self e.symm (Matrix.of fun b' i => v (e b') (f i) / f i)]
    congr 1
    ext a k
    simp
  rw [wronskian_determinant_diophantine_approximation_framework_2_2, hM, Matrix.det_mul, hN]

private theorem lower_bound_on_limit (nonempty_extension_existence_valuation_ideal_multiplicative_properties : main_hypotheses_bundle_main_approximation_theorem) (expansion : derivation_span_by_transcendence_basis) {G G' : ℕ → ℕ}
    (h_iso : Lift G G') (sizes : has_nat_size.entropy_admissibility G) (values : evaluation_at_maximal_ideal G) (bounded_length_list_set : axiom_jacobian_criterion G) (X : reduction_problem_data)
    (E : Finset Nat.Primes) (Φ : Finset X.K) (g : ℕ) {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ']
    [DecidableEq κ'] (v : κ → Derivation ℚ X.K X.K) (u : κ' → Derivation ℚ X.K X.K) (J : ℝ)
    (hX : X.valuation_compatibility_state_machine_expansion g (G' g) J) (hΦ : X.fiber_data_structure g Φ) (frame_derivative_formula : X.admissible_data_condition_linear_recurrence_and_polynomial_bounds g v) (hu : X.admissible_data_condition_linear_recurrence_and_polynomial_bounds g u)
    (h_deformation : Submodule.span X.K (Set.range u) = Submodule.span X.K (Set.range v)) :
    X.atom_2 E Φ u ≤ X.atom_2 E Φ v := by
  classical
  obtain ⟨hAv, h_fderiv_dot, valuation_subring_cond_2, -⟩ := main_height_bound_nullstellensatz_lift_framework nonempty_extension_existence_valuation_ideal_multiplicative_properties expansion h_iso sizes values bounded_length_list_set X E Φ g v J hX hΦ frame_derivative_formula
  obtain ⟨-, h_lo, h_lift_result_6, -⟩ := main_height_bound_nullstellensatz_lift_framework nonempty_extension_existence_valuation_ideal_multiplicative_properties expansion h_iso sizes values bounded_length_list_set X E Φ g u J hX hΦ hu
  have hcard : card κ' = card κ := by
    have h := congrArg (fun W : Submodule X.K (Derivation ℚ X.K X.K) => finrank X.K W) h_deformation
    simp only [finrank_span_eq_card hu.2.1, finrank_span_eq_card frame_derivative_formula.2.1] at h
    exact h
  let e : κ' ≃ κ := Fintype.equivOfCardEq hcard
  have hmem : ∀ a', ∃ c : κ → X.K, ∑ a, c a • v a = u a' := fun a' =>
    (Submodule.mem_span_range_iff_exists_fun X.K).1 (h_deformation ▸ Submodule.subset_span ⟨a', rfl⟩)
  choose C hC using hmem
  have h_bounded_dependence_14 : ∀ a' a, bounded_dependence_with_constant (G g) X.y (C a' a) := fun a' =>
    (bounded_length_list_set X g κ v hX.1 frame_derivative_formula).2.2.1 (C a') fun i => by rw [hC a']; exact hu.2.2 a' i
  have hCA : ∀ a' a, C a' a ∈ X.z.A := fun a' a =>
    hX.2.2.2 _ (evaluation_divisibility_monotone (h_iso.le (i := 1) le_rfl (by norm_num)) (h_bounded_dependence_14 a' a))
  have h_det_factorization := det_mem_valuation_subring_intermediate_field_integral_subalgebra X.z (Matrix.of fun a' b' => C a' (e b')) fun a' b' => hCA a' (e b')
  set c : ℚ := X.z.val (Matrix.of fun a' b' => C a' (e b')).det with hc
  have hlocal : ∀ w, X.max_det_norm E Φ u w ≤ weighted_norm_adelic_transcendence_setup w c * X.max_det_norm E Φ v w ∧ c ≠ 0 := fun w => by
    obtain ⟨hlt, ⟨f, hf, -, hfv⟩, -⟩ := h_lo w
    have hfe : ∀ k, (f ∘ e.symm) k ∈ Φ ∧ X.valid_row_add_condition E w ((f ∘ e.symm) k) := fun k => hf (e.symm k)
    have complex_sign_to_zmod2 : X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 u f) = c * X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 v (f ∘ e.symm)) := by
      rw [wronskian_change_of_basis_nullstellensatz_lift_framework u v e C hC f, valuation_val_mul X.z h_det_factorization (hAv _ fun k => (hfe k).1)]
    refine ⟨?_, fun h0 => ?_⟩
    · rw [hfv, complex_sign_to_zmod2, weighted_abs_mul nonempty_extension_existence_valuation_ideal_multiplicative_properties]
      exact mul_le_mul_of_nonneg_left ((h_fderiv_dot w).2.2 _ hfe) (weighted_abs_nonneg nonempty_extension_existence_valuation_ideal_multiplicative_properties w c)
    · rw [hfv, complex_sign_to_zmod2, h0, zero_mul, weighted_abs_zero nonempty_extension_existence_valuation_ideal_multiplicative_properties] at hlt
      exact lt_irrefl _ hlt
  have hc0 : c ≠ 0 := (hlocal none).2
  obtain ⟨h_card_bound_58, c_witness_2, -⟩ := nonempty_extension_existence_valuation_ideal_multiplicative_properties.2.2 c hc0
  have hle : (fun w => Real.log (X.max_det_norm E Φ u w)) ≤
      fun w => Real.log (weighted_norm_adelic_transcendence_setup w c) + Real.log (X.max_det_norm E Φ v w) := fun w => by
    dsimp only
    rw [← Real.log_mul (weighted_abs_pos nonempty_extension_existence_valuation_ideal_multiplicative_properties w hc0).ne' (h_fderiv_dot w).1.ne']
    exact Real.log_le_log (h_lo w).1 (hlocal w).1
  calc X.atom_2 E Φ u = ∑ᶠ w, Real.log (X.max_det_norm E Φ u w) := rfl
    _ ≤ ∑ᶠ w, (Real.log (weighted_norm_adelic_transcendence_setup w c) + Real.log (X.max_det_norm E Φ v w)) :=
        finsum_le_finsum h_lift_result_6 ((h_card_bound_58.union valuation_subring_cond_2).subset (Function.support_add _ _)) hle
    _ = ∑ᶠ w, Real.log (weighted_norm_adelic_transcendence_setup w c) + ∑ᶠ w, Real.log (X.max_det_norm E Φ v w) := finsum_add_distrib h_card_bound_58 valuation_subring_cond_2
    _ = X.atom_2 E Φ v := by rw [c_witness_2, zero_add]; rfl

theorem lift_preservation_b : prop_lift_preservation_b := by
  intro nonempty_extension_existence_valuation_ideal_multiplicative_properties expansion G G' h_iso sizes values bounded_length_list_set X E Φ g κ _ _ v J hX hΦ frame_derivative_formula
  obtain ⟨-, h1, h2, h3⟩ := main_height_bound_nullstellensatz_lift_framework nonempty_extension_existence_valuation_ideal_multiplicative_properties expansion h_iso sizes values bounded_length_list_set X E Φ g v J hX hΦ frame_derivative_formula
  refine ⟨h1, h2, h3, fun κ' _ _ v' hv' h_deformation => le_antisymm ?_ ?_⟩
  · exact lower_bound_on_limit nonempty_extension_existence_valuation_ideal_multiplicative_properties expansion h_iso sizes values bounded_length_list_set X E Φ g v v' J hX hΦ frame_derivative_formula hv' h_deformation
  · exact lower_bound_on_limit nonempty_extension_existence_valuation_ideal_multiplicative_properties expansion h_iso sizes values bounded_length_list_set X E Φ g v' v J hX hΦ hv' frame_derivative_formula h_deformation.symm

end bounded_height_framework.V.height_bound_framework_2.modular_forms_eisenstein_galois
