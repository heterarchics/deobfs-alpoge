import Proofs.matrix_ring_hom_properties

set_option autoImplicit false
noncomputable section
namespace bilinear_form_shift_operator
open Matrix Complex
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev definable_x {R : Type} (x : ι × ι → R) (j : ι) : ι → R := fun i => x (i, j)

theorem matrix_mul_column_commutes {R : Type} [CommRing R] (A : Matrix ι ι R) (x : ι × ι → R) (j : ι) : definable_x (extract_witness_from_existential_bounded_field_degree_framework A *ᵥ x) j = A *ᵥ definable_x x j := by
  ext i
  simp [extract_witness_from_existential_bounded_field_degree_framework, mulVec, dotProduct, blockDiagonal_apply, Fintype.sum_prod_type]

theorem block_matrix_bilinear_form_decomp (E : Matrix ι ι ℤ) (x y : ι × ι → ℝ) : alternating_bilinear_form_siegel_parabolic_covering (extract_witness_from_existential_bounded_field_degree_framework E) x y = ∑ j, alternating_bilinear_form_siegel_parabolic_covering E (definable_x x j) (definable_x y j) := by
  have : (extract_witness_from_existential_bounded_field_degree_framework E).map (Int.cast : ℤ → ℝ) = extract_witness_from_existential_bounded_field_degree_framework (E.map Int.cast) := blockDiagonal_map _ _ Int.cast_zero
  simp only [alternating_bilinear_form_siegel_parabolic_covering, this, ← matrix_mul_column_commutes, dotProduct, Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem quadratic_form_decomposition_bilinear_form_shift_operator (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (x : ι × ι → ℝ) :
    norm_sq_of_bounded_degree (extract_witness_from_existential_bounded_field_degree_framework E) (extract_witness_from_existential_bounded_field_degree_framework J) x = ∑ j, norm_sq_of_bounded_degree E J (definable_x x j) := by simp only [norm_sq_of_bounded_degree, block_matrix_bilinear_form_decomp, matrix_mul_column_commutes]

theorem product_over_columns_bilinear_form_shift_operator (E : Matrix ι ι ℤ) (x y : ι × ι → ℝ) :
    exp_decay_factor (alternating_bilinear_form_siegel_parabolic_covering (extract_witness_from_existential_bounded_field_degree_framework E) x y / 2) = ∏ j, exp_decay_factor (alternating_bilinear_form_siegel_parabolic_covering E (definable_x x j) (definable_x y j) / 2) := by
  simp only [exp_decay_factor, block_matrix_bilinear_form_decomp, Finset.sum_div, ofReal_sum, Finset.mul_sum, exp_sum]

theorem matrix_product_trace_bound (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) (y p : ι × ι → ℝ) :
    structure_morphism_data (extract_witness_from_existential_bounded_field_degree_framework E) y (nat_poly_bound_growth_bound_predicates θ) p = ∏ j, structure_morphism_data E (definable_x y j) θ (definable_x p j) := by
  simp only [structure_morphism_data, product_over_columns_bilinear_form_shift_operator, Finset.prod_mul_distrib]
  rfl

theorem block_matrix_square_neg_one {R : Type} [CommRing R] {A : Matrix ι ι R} (h : A * A = -1) : extract_witness_from_existential_bounded_field_degree_framework A * extract_witness_from_existential_bounded_field_degree_framework A = -1 := by
  rw [extract_witness_from_existential_bounded_field_degree_framework, ← blockDiagonal_mul, ← blockDiagonal_one, ← blockDiagonal_neg]
  exact congrArg _ (funext fun _ => h)

theorem block_matrix_preserves_relation {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} (h : hermitian_complex_structure E J) : hermitian_complex_structure (extract_witness_from_existential_bounded_field_degree_framework E) (extract_witness_from_existential_bounded_field_degree_framework J) where
  ad_L_anticommutes_with := by
    rw [extract_witness_from_existential_bounded_field_degree_framework, blockDiagonal_transpose, ← blockDiagonal_neg]
    exact congrArg _ (funext fun _ => h.ad_L_anticommutes_with)
  teichm_ller_lift := by
    rw [extract_witness_from_existential_bounded_field_degree_framework, det_blockDiagonal, Finset.prod_const]
    exact h.teichm_ller_lift.pow _
  sq := block_matrix_square_neg_one h.sq
  sym x y := by simp only [block_matrix_bilinear_form_decomp, matrix_mul_column_commutes, h.sym (definable_x x _)]
  pos x hx := by
    obtain ⟨⟨i, j⟩, hp⟩ := Function.ne_iff.1 hx
    rw [quadratic_form_decomposition_bilinear_form_shift_operator]
    refine Finset.sum_pos' (fun l _ => ?_) ⟨j, Finset.mem_univ _, h.pos _ fun h => hp (congrFun h i)⟩
    obtain e | e := eq_or_ne (definable_x x l) 0
    exacts [by simp [e, norm_sq_of_bounded_degree, alternating_bilinear_form_siegel_parabolic_covering], (h.pos _ e).le]

omit [DecidableEq ι] in
theorem product_one_plus_abs_bound {f : ι → ℂ} {η : ℝ} (h : ∀ j, ‖f j‖ ≤ Real.exp η) :
    ‖∏ j, f j‖ ≤ Real.exp (Fintype.card ι * η) := by
  rw [norm_prod, Real.exp_nat_mul, ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => h j

theorem block_matrix_theta_preservation {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {θ : (ι → ℝ) → ℂ} (T : section_retraction_structure E J θ) : section_retraction_structure (extract_witness_from_existential_bounded_field_degree_framework E) (extract_witness_from_existential_bounded_field_degree_framework J) (nat_poly_bound_growth_bound_predicates θ) := by
  refine ⟨block_matrix_preserves_relation T.to_mvpolynomial, ⟨continuous_finset_prod _ fun j _ => T.jet_implies.cont.comp (by fun_prop), fun q w => ?_⟩,
    fun a => ?_, fun x => Finset.prod_congr rfl fun j _ => T.even (definable_x x j), fun h => T.ne (funext fun x => ?_)⟩
  · convert Differentiable.fun_finset_prod (u := Finset.univ) fun j _ => T.jet_implies.matrix_eq_entrywise (definable_x q j) (definable_x w j) using 2 with t
    rw [matrix_product_trace_bound, quadratic_form_decomposition_bilinear_form_shift_operator, Finset.prod_mul_distrib, Finset.mul_sum, Finset.sum_div, ofReal_sum, exp_sum]
    simp only [cons_bit, ← matrix_mul_column_commutes]
    rfl
  · have : ∀ j, ∃ s : ℂ, s ^ 2 = 1 ∧ structure_morphism_data E (definable_x (evaluate_over_D a) j) θ = s • θ := fun j =>
      (T.affine_transform (definable_x a j)).elim (fun h => ⟨1, by simp, h.trans (by simp)⟩) fun h => ⟨-1, by simp, h.trans (by simp)⟩
    choose s s1 hs using this
    have e : structure_morphism_data (extract_witness_from_existential_bounded_field_degree_framework E) (evaluate_over_D a) (nat_poly_bound_growth_bound_predicates θ) = (∏ j, s j) • nat_poly_bound_growth_bound_predicates θ := funext fun p => by
      simp only [matrix_product_trace_bound, hs, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
      rfl
    rw [e]
    exact (sq_eq_one_iff.1 (by simp [← Finset.prod_pow, s1] : (∏ j, s j) ^ 2 = 1)).imp
      (by rw [·, one_smul]) (by rw [·, neg_one_smul])
  · obtain ⟨j, -, h⟩ := Finset.prod_eq_zero_iff.1 (congrFun h fun p => x p.1)
    exact h

theorem complex_sum_bounded_by : symmetric_maps_and_von_mangoldt_structure := by
  refine fun ι _ _ E J θ => ⟨fun x y => ⟨?_, kronecker_mul_compat x y⟩, block_matrix_preserves_relation, fun h => ⟨block_matrix_square_neg_one h.1, fun p q => ?_⟩, block_matrix_theta_preservation,
    fun k η D => ⟨mul_nonneg (Nat.cast_nonneg _) D.nonneg, fun N a triangular_action_conditions => .prod _ fun j _ => D.int N (definable_x a j) triangular_action_conditions,
      fun σ N a triangular_action_conditions => ?_, fun x => product_one_plus_abs_bound fun j => D.sup _, fun a => prod_mem fun j _ => D.mem (definable_x a j),
      D.ne.elim fun a h => ⟨fun p => a p.1, Finset.prod_ne_zero_iff.2 fun _ _ => h⟩⟩,
    fun N σ u ⟨⟨κ, e, h⟩, h'⟩ => ⟨⟨∏ _j : ι, κ, fun p => e p.1, fun a => ?_⟩, fun a b => ?_⟩⟩
  · rw [block_matrix_bilinear_form_decomp, Matrix.mul_assoc]
    simp [alternating_bilinear_form_siegel_parabolic_covering, Matrix.trace, mul_apply, dotProduct, mulVec, orbit_embedding, map_to_real_x, map_int_to_rat]
  · rw [extract_witness_from_existential_bounded_field_degree_framework, blockDiagonal_apply]
    split_ifs
    exacts [h.2 _ _, by simp]
  · rw [nat_poly_bound_growth_bound_predicates, map_prod]
    exact product_one_plus_abs_bound fun j => D.conj σ N (definable_x a j) triangular_action_conditions
  · rw [nat_poly_bound_growth_bound_predicates, map_prod, matrix_product_trace_bound, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => (h (definable_x a j)).trans (by rw [← matrix_mul_column_commutes]; rfl)
  · rw [product_over_columns_bilinear_form_shift_operator, product_over_columns_bilinear_form_shift_operator, map_prod]
    exact Finset.prod_congr rfl fun j _ => (h' (definable_x a j) (definable_x b j)).trans (by rw [← matrix_mul_column_commutes, ← matrix_mul_column_commutes]; rfl)

end bilinear_form_shift_operator
