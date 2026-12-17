import Proofs.empty_module_5

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Val.valuation_reduction_and_lagrange_identities

open Module reduced_basis_valuation IntermediateField Polynomial
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem aeval_product_roots_equals_minimal_poly_product (X : Frame k K) {s : ℕ} (b : Fin s → k) :
    aeval X.x (∏ j, (Polynomial.X - C (b j))) = minimal_poly_product X b := by
  simp [minimal_poly_product, map_prod]

variable [alg_closed_char_zero_with_transcendental_ext k K]

theorem valuation_negativity_condition (hC : conjecture_bundle_reduced_basis_valuation) (X : Frame k K) {η : K} (hη : η ∈ X.R 2 0) (y : valuation_subring_data_reduced_basis_valuation k K) :
    y.upper_tail_sup (-(2 * X.K y)) η := by
  have h := (hC.valuation_ring_membership k K _ η).mp hη y
  simpa [Frame.R] using h

theorem valuation_multiplicativity_valuation_reduction_and_lagrange_identities (hC : conjecture_bundle_reduced_basis_valuation) (y : valuation_subring_data_reduced_basis_valuation k K) {ι : Type} (t : Finset ι) (f : ι → K)
    (h : ∀ i ∈ t, y.upper_tail_sup 0 (f i)) : y.upper_tail_sup 0 (∏ i ∈ t, f i) ∧ y.val (∏ i ∈ t, f i) = ∏ i ∈ t, y.val (f i) := by
  induction t using Finset.induction_on with
  | empty => exact ⟨by simpa using y.zero_algebraMap hC.trivial_on_base (1 : k), by simpa using y.ring_hom_preserves_one_discriminant_height_main hC⟩
  | insert j t hj ih =>
    have hj' := h j (Finset.mem_insert_self j t)
    obtain ⟨ih1, ih2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    refine ⟨by simpa using y.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio hj' ih1, ?_⟩
    rw [y.valuation_val_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx hj' ih1, ih2]

theorem valuation_shift_invariance_valuation_reduction_and_lagrange_identities (hC : conjecture_bundle_reduced_basis_valuation) (X : Frame k K) (y : valuation_subring_data_reduced_basis_valuation k K) (hy : y.upper_tail_sup 0 X.x) (a : k) :
    y.upper_tail_sup 0 (X.x - algebraMap k K a) :=
  y.val_sub_valuation_algebraic_properties_3 hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hy (y.zero_algebraMap hC.trivial_on_base a)

theorem valuation_product_with_root_factor (hC : conjecture_bundle_reduced_basis_valuation) (hO : l_function_analytic) (X : Frame k K) {s : ℕ} (b : Fin s → k)
    (hB : tower_solution X b) {η : K} (hη : η ∈ X.R 2 0) (y : valuation_subring_data_reduced_basis_valuation k K) (hy : y.upper_tail_sup 0 X.x) :
    y.upper_tail_sup 0 (η * minimal_poly_product X b ^ 2) := by
  obtain ⟨-, -, -, -, hy'⟩ := hO k K X s b hB
  have h1 : y.upper_tail_sup 1 (X.x - algebraMap k K (y.val X.x)) := y.val_reduction_step hC hy
  obtain ⟨-, -, hK, h_valuation_power, -⟩ := (hy' y).2 (y.val X.x) h1
  have h_valuation_neg := valuation_negativity_condition hC X hη y
  by_cases hc : y.val X.x ∈ Set.range b
  · obtain ⟨i, hi⟩ := hc
    have hsplit : minimal_poly_product X b = (X.x - algebraMap k K (b i)) *
        ∏ j ∈ Finset.univ.erase i, (X.x - algebraMap k K (b j)) :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    have he : y.upper_tail_sup (y.to_fin_conversion (X.x - algebraMap k K (b i))) (X.x - algebraMap k K (b i)) := Or.inr le_rfl
    have h_prod_bound := (valuation_multiplicativity_valuation_reduction_and_lagrange_identities hC y (Finset.univ.erase i) (fun j => X.x - algebraMap k K (b j))
      fun j _ => valuation_shift_invariance_valuation_reduction_and_lagrange_identities hC X y hy (b j)).1
    have h_deriv_formula := y.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio he h_prod_bound
    rw [← hsplit] at h_deriv_formula
    have h_approx := y.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio h_deriv_formula h_deriv_formula
    rw [← pow_two] at h_approx
    have cubic_diophantine_bound_for_helper_fn := y.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio h_valuation_neg h_approx
    rw [hK, ← hi] at cubic_diophantine_bound_for_helper_fn
    exact y.val_mono_valuation_algebraic_properties_3 (by omega) cubic_diophantine_bound_for_helper_fn
  · have hK0 := h_valuation_power hc
    rw [hK0] at h_valuation_neg
    have h_deriv_formula : y.upper_tail_sup 0 (minimal_poly_product X b) := (valuation_multiplicativity_valuation_reduction_and_lagrange_identities hC y Finset.univ (fun j => X.x - algebraMap k K (b j))
      fun j _ => valuation_shift_invariance_valuation_reduction_and_lagrange_identities hC X y hy (b j)).1
    have h_approx := y.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio h_deriv_formula h_deriv_formula
    rw [← pow_two] at h_approx
    simpa using y.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio h_valuation_neg h_approx

theorem val_eta_times_polynomial_sq (hC : conjecture_bundle_reduced_basis_valuation) (hO : l_function_analytic) (X : Frame k K) {s : ℕ} (b : Fin s → k)
    (hB : tower_solution X b) {η : K} (hη : η ∈ X.R 2 0) {c : k} (hc : c ∉ Set.range b) (y : valuation_subring_data_reduced_basis_valuation k K)
    (hy : y.upper_tail_sup 1 (X.x - algebraMap k K c)) :
    y.val (η * minimal_poly_product X b ^ 2) = y.val η * (∏ j, (c - b j)) ^ 2 := by
  obtain ⟨-, -, -, -, hy'⟩ := hO k K X s b hB
  obtain ⟨hx, hxv, -, h_valuation_power, -⟩ := (hy' y).2 c hy
  have h_valuation_neg := valuation_negativity_condition hC X hη y
  rw [h_valuation_power hc] at h_valuation_neg
  have h_cc_nonzero : y.upper_tail_sup 0 η := by simpa using h_valuation_neg
  obtain ⟨hd, h_forall_k_j⟩ : y.upper_tail_sup 0 (minimal_poly_product X b) ∧ y.val (minimal_poly_product X b) = ∏ j, y.val (X.x - algebraMap k K (b j)) :=
    valuation_multiplicativity_valuation_reduction_and_lagrange_identities hC y Finset.univ (fun j => X.x - algebraMap k K (b j))
    fun j _ => valuation_shift_invariance_valuation_reduction_and_lagrange_identities hC X y hx (b j)
  have residue_map_dvd : y.val (minimal_poly_product X b) = ∏ j, (c - b j) := by
    rw [h_forall_k_j]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [y.val_subtraction hC hx (y.zero_algebraMap hC.trivial_on_base (b j)), hxv,
      y.val_algebraMap_eq_id hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx]
  rw [y.valuation_val_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx h_cc_nonzero (y.place_vanishes_at_power hC hd 2),
    y.ring_hom_preserves_pow_discriminant_height_main hC hd, residue_map_dvd]

theorem partial_fraction_product_identity {s : ℕ} (b r : Fin s → k) {c : k} (hc : c ∉ Set.range b) :
    (∑ i, r i / (c - b i)) * (∏ j, (c - b j)) ^ 2 =
      (∑ i, r i * ∏ j ∈ Finset.univ.erase i, (c - b j)) * ∏ j, (c - b j) := by
  rw [pow_two, ← mul_assoc]
  congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : c - b i ≠ 0 := sub_ne_zero.mpr fun h => hc ⟨i, h.symm⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  field_simp

theorem lagrange_basis_eval_at_node {s : ℕ} (b r : Fin s → k) (i : Fin s) :
    (fraction_ring_representation b r).eval (b i) = r i * ∏ j ∈ Finset.univ.erase i, (b i - b j) := by
  simp only [fraction_ring_representation, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  rw [Finset.sum_eq_single i]
  · intro l _ hl
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨fun h => hl h.symm, Finset.mem_univ i⟩) (sub_self _),
      mul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem h_vanishes_on_U (hC : conjecture_bundle_reduced_basis_valuation) (hO : l_function_analytic) (h_intro_var_11 : frame_element_degree_bound) (h_quad_relation : frame_polynomial_evaluation_formula) (hRS : frame_residue_sum_formula)
    (X : Frame k K) {s : ℕ} (b : Fin s → k) (hB : tower_solution X b) {η : K} (hη : η ∈ X.R 2 0) :
    trace_via_adjoin_simple X (η * minimal_poly_product X b) ∧
      sqrt_eight_lambda_eta X (η * minimal_poly_product X b) = fraction_ring_representation b (fun i => int_to_zmod_reduction X (b i) η) ∧
      sqrt_eight_lambda_eta X (η * minimal_poly_product X b ^ 2) = fraction_ring_representation b (fun i => int_to_zmod_reduction X (b i) η) * ∏ j, (Polynomial.X - C (b j)) ∧
      ∀ u, prod_mk_2 X b u η = ∑ i, u i * int_to_zmod_reduction X (b i) η := by
  have : IsAlgClosed k := alg_closed_char_zero_with_transcendental_ext.h_alg_closed (F := K)
  obtain ⟨hT, -, -, -, -⟩ := hO k K X s b hB
  set r : Fin s → k := fun i => int_to_zmod_reduction X (b i) η with hr
  set P : k[X] := ∏ j, (Polynomial.X - C (b j)) with hP
  have hreg : ∀ y : valuation_subring_data_reduced_basis_valuation k K, y.upper_tail_sup 0 X.x → y.upper_tail_sup 0 (η * minimal_poly_product X b ^ 2) :=
    valuation_product_with_root_factor hC hO X b hB hη
  have key : sqrt_eight_lambda_eta X (η * minimal_poly_product X b ^ 2) = fraction_ring_representation b r * P := by
    apply eq_of_infinite_eval_eq
    refine Set.Infinite.mono ?_ (Set.finite_range b).infinite_compl
    intro c hc
    have hc' : c ∉ Set.range b := hc
    show (sqrt_eight_lambda_eta X (η * minimal_poly_product X b ^ 2)).eval c = (fraction_ring_representation b r * P).eval c
    rw [h_quad_relation k K X s b hB _ hreg c hc']
    have bilinear_form_sub_left : (∑ᶠ (y : valuation_subring_data_reduced_basis_valuation k K) (_ : y.upper_tail_sup 1 (X.x - algebraMap k K c)), y.val (η * minimal_poly_product X b ^ 2)) =
        ∑ᶠ (y : valuation_subring_data_reduced_basis_valuation k K) (_ : y.upper_tail_sup 1 (X.x - algebraMap k K c)), y.val η * (∏ j, (c - b j)) ^ 2 :=
      finsum_congr fun y => finsum_congr fun hy => val_eta_times_polynomial_sq hC hO X b hB hη hc' y hy
    rw [bilinear_form_sub_left]
    have hm : (∑ᶠ (y : valuation_subring_data_reduced_basis_valuation k K) (_ : y.upper_tail_sup 1 (X.x - algebraMap k K c)), y.val η) * (∏ j, (c - b j)) ^ 2 =
        ∑ᶠ (y : valuation_subring_data_reduced_basis_valuation k K) (_ : y.upper_tail_sup 1 (X.x - algebraMap k K c)), y.val η * (∏ j, (c - b j)) ^ 2 := by
      rw [finsum_mul]
      refine finsum_congr fun y => ?_
      rw [finsum_eq_if, finsum_eq_if]
      split_ifs <;> simp
    rw [← hm, ((hRS k K X s b hB η hη).2 c hc'), partial_fraction_product_identity b r hc']
    simp [hP, fraction_ring_representation, eval_finsetSum, eval_prod]
  have hinj : Function.Injective (aeval (R := k) (AdjoinSimple.gen k X.x)) := by
    rw [← transcendental_iff_injective,
      ← transcendental_algebraMap_iff (algebraMap k⟮X.x⟯ K).injective, AdjoinSimple.algebraMap_gen]
    exact hT
  have hd : algebraMap k⟮X.x⟯ K (aeval (AdjoinSimple.gen k X.x) P) = minimal_poly_product X b := by
    rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen, hP, aeval_product_roots_equals_minimal_poly_product]
  have moller_character_formula : aeval (AdjoinSimple.gen k X.x) P ≠ 0 := by
    intro h
    have hP0 : P ≠ 0 := (monic_prod_of_monic _ _ fun j _ => monic_X_sub_C (b j)).ne_zero
    exact hP0 (hinj (h.trans (map_zero _).symm))
  have trace_adjoin_simple : trace_via_adjoin_simple X (η * minimal_poly_product X b ^ 2) := (h_intro_var_11 k K X _ hreg).1
  have h_trace_eq_4 : Algebra.trace k⟮X.x⟯ K (η * minimal_poly_product X b ^ 2) =
      aeval (AdjoinSimple.gen k X.x) P * Algebra.trace k⟮X.x⟯ K (η * minimal_poly_product X b) := by
    rw [← hd, show η * (algebraMap k⟮X.x⟯ K (aeval (AdjoinSimple.gen k X.x) P)) ^ 2 =
      algebraMap k⟮X.x⟯ K (aeval (AdjoinSimple.gen k X.x) P) *
        (η * algebraMap k⟮X.x⟯ K (aeval (AdjoinSimple.gen k X.x) P)) by ring,
      ← Algebra.smul_def, map_smul, smul_eq_mul]
  have transpose_bound : Algebra.trace k⟮X.x⟯ K (η * minimal_poly_product X b) = aeval (AdjoinSimple.gen k X.x) (fraction_ring_representation b r) := by
    have h := trace_adjoin_simple
    rw [trace_via_adjoin_simple, key, map_mul, h_trace_eq_4] at h
    apply mul_left_cancel₀ moller_character_formula
    rw [← h, mul_comm]
  have trace_adjoin_simple_2 : trace_via_adjoin_simple X (η * minimal_poly_product X b) := Classical.epsilon_spec (p := fun p =>
    aeval (AdjoinSimple.gen k X.x) p = Algebra.trace k⟮X.x⟯ K (η * minimal_poly_product X b)) ⟨fraction_ring_representation b r, transpose_bound.symm⟩
  have h_sqrt_eta_eq : sqrt_eight_lambda_eta X (η * minimal_poly_product X b) = fraction_ring_representation b r := hinj (by rw [trace_adjoin_simple_2, transpose_bound])
  refine ⟨trace_adjoin_simple_2, h_sqrt_eta_eq, key, fun u => ?_⟩
  simp only [prod_mk_2, h_sqrt_eta_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hQ : ∏ j ∈ Finset.univ.erase i, (b i - b j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj =>
    sub_ne_zero.mpr fun h => Finset.ne_of_mem_erase hj (hB.inj h).symm
  rw [lagrange_basis_eval_at_node, mul_div_assoc, mul_div_assoc, div_self hQ, mul_one]

end bounded_height_framework.scheme_height_bounds.Val.valuation_reduction_and_lagrange_identities

namespace bounded_height_framework.scheme_height_bounds.Val

theorem main_implication_chain_one_holds : val_prop_7 := by
  intro hC hO h_intro_var_11 h_quad_relation hRS k K _ _ _ _ X s b hB η hη
  exact valuation_reduction_and_lagrange_identities.h_vanishes_on_U hC hO h_intro_var_11 h_quad_relation hRS X b hB hη

end bounded_height_framework.scheme_height_bounds.Val
