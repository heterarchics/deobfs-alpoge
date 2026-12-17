import Proofs.block_matrix_projections
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace theta_series_lie_algebra.pade_approximation_main
open Matrix Complex matrix_quadratic_form_bounds Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {k m n : Type}
theorem push {V : Type} [AddCommGroup V] [Module ℚ V] {U : Submodule ℚ (Matrix m n ℚ)} {N : ℕ} (h : bounded_rational_submodule U N)
    (Ψ : Matrix m n ℚ →ₗ[ℚ] V) {s : Set V} (hs : ∀ B : Matrix m n ℤ, (∀ i j, |B i j| ≤ N) → conditional_vector_map ℚ B ∈ U → Ψ (conditional_vector_map ℚ B) ∈ s) :
    ∀ A ∈ U, Ψ A ∈ Submodule.span ℚ s := fun _ hA => Submodule.span_le (p := (Submodule.span ℚ s).comap Ψ) |>.2
  (by rintro _ ⟨hB, B, h1, rfl⟩; exact Submodule.subset_span (hs B h1 hB)) (h hA)
theorem matrix_product_entry_bound_bounded_integer_lifts_and_rational_submodules [Fintype m] {A : Matrix k m ℤ} {B : Matrix m n ℤ} {X Y : ℕ} (h : ∀ i j, |A i j| ≤ X)
    (h' : ∀ i j, |B i j| ≤ Y) (i j) : |(A * B) i j| ≤ (Fintype.card m * (X * Y) : ℕ) := dot_product_bound_derivation_property_equivalence (h i) fun l => h' l j
theorem trace_transpose_product_bound [Fintype m] [Fintype n] {A B : Matrix m n ℤ} {X Y : ℕ} (h : ∀ i j, |A i j| ≤ X)
    (h' : ∀ i j, |B i j| ≤ Y) : |(Aᵀ * B).trace| ≤ (Fintype.card (m × n) * (X * Y) : ℕ) :=
  transpose_kronecker_product A B ▸ dot_product_bound_derivation_property_equivalence (fun _ => h _ _) fun _ => h' _ _
theorem real_matrix_product_entry_bound [Fintype m] {A : Matrix k m ℝ} {B : Matrix m n ℝ} {X Y : ℝ} (h : ∀ i j, |A i j| ≤ X)
    (h' : ∀ i j, |B i j| ≤ Y) (i j) : |(A * B) i j| ≤ Fintype.card m * (X * Y) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (X * Y) fun l _ => ?_).trans_eq (by simp))
  rw [abs_mul]
  exact mul_le_mul (h i l) (h' l j) (abs_nonneg _) ((abs_nonneg _).trans (h i l))
def q_to_real_matrix_map : Matrix m n ℚ →ₗ[ℚ] Matrix m n ℝ := (Algebra.linearMap ℚ ℝ).mapMatrix
theorem rat_matrix_to_real_map_equality (x : Matrix m n ℚ) : map_to_real_x x = q_to_real_matrix_map x := rfl
theorem map_smul_is_smul (c : ℚ) (x : Matrix m n ℚ) : q_to_real_matrix_map (c • x) = (c : ℝ) • q_to_real_matrix_map x := by rw [map_smul, Rat.cast_smul_eq_qsmul]
theorem scalar_mult_mem_closure {K : Submodule ℚ (Matrix m n ℚ)} {x : Matrix m n ℚ} (h : x ∈ K) : map_to_real_x x ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ K :=
  Submodule.subset_span ⟨x, h, rfl⟩
theorem scalar_extend_map_linear {K V : Type} [Field K] [AddCommGroup V] [Module K V] {U : Submodule ℚ (Matrix m n ℚ)} (N : Submodule K V)
    (T : Matrix m n K →ₗ[K] V) (h : ∀ x ∈ U, T (x.map (Rat.cast : ℚ → K)) ∈ N) : ∀ x ∈ extend_scalars_submodule_theta_series_lie_algebra K U, T x ∈ N := fun _ hx =>
  Submodule.span_le (p := N.comap T) |>.2 (Set.image_subset_iff.2 h) hx
theorem complex_scalar_real_part_in_span {U : Submodule ℚ (Matrix m n ℚ)} {Y : Matrix m n ℂ} (h : Y ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ U) (c : ℂ) : (c • Y).map re ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ U := by
  induction h using Submodule.span_induction generalizing c with
  | mem Y h =>
    obtain ⟨x, hx, rfl⟩ := h
    exact Set.mem_of_eq_of_mem (Matrix.ext fun i j => by simp [map_to_real_x]) ((extend_scalars_submodule_theta_series_lie_algebra ℝ U).smul_mem c.re (scalar_mult_mem_closure hx))
  | zero => exact Set.mem_of_eq_of_mem (Matrix.ext fun i j => by simp) (extend_scalars_submodule_theta_series_lie_algebra ℝ U).zero_mem
  | add x y _ _ hx hy =>
    exact Set.mem_of_eq_of_mem (by rw [smul_add]; rfl) ((extend_scalars_submodule_theta_series_lie_algebra ℝ U).add_mem (hx c) (hy c))
  | smul a x _ hx => exact smul_smul c a x ▸ hx (c * a)
theorem bounded_ratio_by_degree_k {A : Matrix m n ℚ} {B : Matrix m n ℤ} {q Y : ℕ} (h : int_matrix_to_ring_linear_map ℚ B = (q : ℚ) • A)
    (hA : ∀ i j, |map_to_real_x A i j| ≤ Y) (i j) : |B i j| ≤ (q * Y : ℕ) := by
  have h1 : (B i j : ℚ) = q * A i j := congrFun (congrFun h i) j
  have h0 : |(A i j : ℝ)| ≤ Y := hA i j
  have h2 : |A i j| ≤ Y := by exact_mod_cast h0
  have h3 : |(B i j : ℚ)| ≤ q * Y := by
    rw [h1, abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  exact_mod_cast h3
end
theorem J_matrix_entry_bound (i j) : |J (Fin g) ℤ i j| ≤ (1 : ℕ) := by
  rcases i with i | i <;> rcases j with j | j <;> simp [J, one_apply] <;> split_ifs <;> simp
theorem integral_span_base_change (K : Type) [CommRing K] : conditional_vector_map K (J (Fin g) ℤ) = J (Fin g) K := by
  ext (i | i) (j | j) <;> simp [J, one_apply]
theorem pair_op_commutes_with_ring_hom_map {K K' : Type} [Field K] [Field K'] (f : K →+* K') (x y : is_product_function g r K) :
    (make_tuple x y).map f = make_tuple (x.map f) (y.map f) := by
  have left_kernel_of_one_minus_eps : (J (Fin g) K).map f = J (Fin g) K' := by
    ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite f]
  simp only [make_tuple, Matrix.map_sub _ (map_sub f), Matrix.map_mul, left_kernel_of_one_minus_eps, transpose_map]
theorem rational_cast_commutes (x y : is_product_function g r ℚ) : q_to_real_matrix_map (make_tuple x y) = make_tuple (q_to_real_matrix_map x) (q_to_real_matrix_map y) := pair_op_commutes_with_ring_hom_map (Rat.castHom ℝ) x y
theorem pair_op_preserves_span_extension {B : Submodule ℚ (is_product_function g r ℚ)} {L : Sub r} (h : ∀ v ∈ B, ∀ v' ∈ B, make_tuple v v' ∈ L) :
    ∀ x ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B, ∀ y ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B, make_tuple x y ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ L := fun x hx => scalar_extend_map_linear _ (bilinear_form_from_column ℝ x) fun y hy =>
  scalar_extend_map_linear _ ((bilinear_form_from_column ℝ).flip (map_to_real_x y)) (fun z hz => Set.mem_of_eq_of_mem (rational_cast_commutes z y).symm (scalar_mult_mem_closure (h z hz y hy))) x hx

theorem rho_decomposition_unique (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) (le_H_plus_one_times_pi : gram_matrix_determinant) (s1 : zero_block_matrix) (cancellation_mod_three : sl2_triple_structure_matrix_determinant_diophantine_approximation) (existence_bound_nat_param : group_element_matrix_bound) (iterated_ack_right_bound : ring_hom_row_transfer) (m1 : seminorm_axioms) (double_poly_map : symplectic_embedding_axioms) (stabilizer_axioms : stabilizer_classification_axioms)
    (g r : ℕ) {c : ℝ} (hc : 0 < c) : ∃ f, Poly f ∧ ∀ (𝔨 𝔪 : Lie (g + r)) T (γ : multiplicative_submultiplicative g) b s N, s.IsSymm →
      compatible_data (six_zero_instance (omega_is_good γ.1) b s) 𝔨 𝔪 → bounded_rational_submodule 𝔪.toSubmodule N → compatible_tau_lie 𝔨 T → hermite_reduction_conditions c (delta_i T) → central_element g r ∈ 𝔨.normalizer →
      bounded_rational_submodule (zeta_eval_pair 𝔨).toSubmodule (f N) ∧ bounded_rational_submodule (poly_q_is 𝔨) (f N) ∧ bounded_rational_submodule (p_ne_two_jet_integral_uniqueness 𝔨) (f N) := by
  obtain ⟨c1, hc1, h4⟩ := existence_bound_nat_param g c hc
  obtain ⟨c2, norm_inv_two_complex_le_one, h1⟩ := s1 (fin_g_coproduct g) c1 hc1
  have hc3 : 0 < min (min c1 c2) 1 := by positivity
  obtain ⟨height_zero_real, proj_onto_set, hr0⟩ := truncated_composition_in_kernel s1 cancellation_mod_three iterated_ack_right_bound (fin_g_coproduct g) (fin_g_coproduct g) hc3
  obtain ⟨r1, projection_recovery, hr1⟩ := truncated_composition_in_kernel s1 cancellation_mod_three iterated_ack_right_bound (fin_g_coproduct g) (Fin r) hc3
  obtain ⟨f_i_nonzero, schmidt_subspace_bound_quadratic_form_packing_bounds, rational_in_zmultiples_implies_zero⟩ := uniform_bound_for_intersection (block_submodule_construction (g := g) (r := r) m1 ⊥ ⊤ ⊤)
  obtain ⟨f1, eval_composition_with_selector, hf1⟩ := uniform_bound_for_intersection (block_submodule_construction (g := g) (r := r) m1 ⊥ ⊥ ⊤)
  obtain ⟨f2, pf2, hf2⟩ := uniform_bound_for_intersection (block_submodule_construction (g := g) (r := r) m1 ⊥ ⊥ ⊥)
  have kappa_injective := schmidt_subspace_bound_quadratic_form_packing_bounds.comp (bound_composed_is_poly (fin_g_coproduct (g + r) × fin_g_coproduct (g + r)))
  have matrix_right_inverse := eval_composition_with_selector.comp (bound_composed_is_poly (fin_g_coproduct (g + r) × fin_g_coproduct (g + r)))
  have n0 := Poly.const (Fintype.card (fin_g_coproduct g))
  refine ⟨_, ((proj_onto_set.comp ((Poly.const (Fintype.card (fin_g_coproduct g × fin_g_coproduct g))).mul
      ((n0.mul ((n0.mul ((Poly.const 1).mul kappa_injective)).mul (.const 1))).mul kappa_injective))).add
    (projection_recovery.comp ((Poly.const (Fintype.card (fin_g_coproduct g × Fin r))).mul ((n0.mul ((Poly.const 1).mul matrix_right_inverse)).mul matrix_right_inverse)))).add
    (pf2.comp (bound_composed_is_poly (fin_g_coproduct (g + r) × fin_g_coproduct (g + r)))), fun 𝔨 𝔪 T γ b s N hs matrix_conjugate hm hN hr hw => ?_⟩
  have hγ := ((choice_q_H_pi_bound g).2.1 γ).1
  have hu := SymplecticGroup.symplectic_det hγ
  have hp := hN.2.1
  obtain ⟨-, a2, a3, -⟩ := stabilizer_axioms g r T hN.1
  obtain ⟨t1, -, -, opaque_implication_3⟩ := a3 𝔨 hp hw
  obtain ⟨n1, shift_two, -⟩ := (a2 _ _ _ t1).2.1 (opaque_implication_3 hN).1
  have w_is_grade_zero := (h4 _ hr).1
  have w_of_EE_identity := (cancellation_mod_three _ Unit c1 _ _ hc1 w_is_grade_zero).1 _ hc3 ((min_le_left _ _).trans (min_le_left _ _))
  have w_of_WEx_identity := (cancellation_mod_three _ Unit c2 _ _ norm_inv_two_complex_le_one (h1 _ _ w_is_grade_zero).2).1 _ hc3 ((min_le_left _ _).trans (min_le_right _ _))
  have W_cubed_zero := (cancellation_mod_three (Fin r) Unit 1 1 (fun _ => 1) one_pos ⟨isSymm_one, fun _ => one_pos, fun i j => by
    rw [one_apply]; split_ifs <;> simp, fun m => by simp [dotProduct, sq]⟩).1 _ hc3 (min_le_right _ _)
  have e := rational_submodule_has_bounded_dual hm
  have i_two_ge_one : γ.1 * γ⁻¹.1 = 1 := by rw [← Submonoid.coe_mul, mul_inv_cancel]; rfl
  have delta_x_expansion_sum := SymplecticGroup.mem_iff'.1 γ.2
  have delta_eq_difference := SymplecticGroup.mem_iff.1 γ⁻¹.2
  have hz : conditional_vector_map ℚ γ⁻¹.1 = (omega_is_good γ.1)⁻¹ := (norm_inv_unit γ).symm
  refine ⟨bound_matrix_monotone (hr0 _ _ _ _ (J _ ℤ) (J _ ℤ) _ {z | conditional_vector_map ℚ z ∈ zeta_eval_pair 𝔨 ∧ ∀ i j, |(γ.1 * z * γ⁻¹.1) i j| ≤ f_i_nonzero (bound_composed (fin_g_coproduct (g + r) × fin_g_coproduct (g + r)) N)} _
      w_of_EE_identity w_of_WEx_identity (fun _ h => h.1) (fun x hx => ?_) (fun x hx y hy => ?_) fun x hx => ?_)
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)),
    bound_matrix_monotone (hr1 _ _ _ _ (J _ ℤ) 1 _ {z | conditional_vector_map ℚ z ∈ poly_q_is 𝔨 ∧ ∀ i j, |(γ.1 * z) i j| ≤ f1 (bound_composed (fin_g_coproduct (g + r) × fin_g_coproduct (g + r)) N)} _
      w_of_EE_identity W_cubed_zero (fun _ h => h.1) (fun x hx => ?_) (fun x hx y hy => ?_) fun x hx => ?_)
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)), bound_matrix_monotone (fun x hx => ?_) (Nat.le_add_left _ _)⟩
  · have h2 := (matrix_conjugate _).1 ((diagonal_component_membership m1 hp).1 hx)
    rw [conjugation_transform_law double_poly_map hγ b hs 0 (t1.1 x hx)] at h2
    refine Set.mem_of_eq_of_mem ?_ (push (rational_in_zmultiples_implies_zero _ _ e) (mulRightLinearMap _ ℚ (omega_is_good γ.1) ∘ₗ
      mulLeftLinearMap _ ℚ (omega_is_good γ.1)⁻¹ ∘ₗ coefficient_with_base ℚ) (fun B hB hB' => ?_) _
      ⟨h2, (mem_affine_group_iff_exists_triple m1).2 ⟨0, rfl, _, trivial, _, trivial, _, rfl⟩⟩)
    · show x = (omega_is_good γ.1)⁻¹ * coefficient_with_base ℚ _ * omega_is_good γ.1
      rw [top_left_block_of_block_matrix, Matrix.mul_assoc, nonsing_inv_mul_cancel_right _ _ hu, nonsing_inv_mul_cancel_left _ _ hu]
    · obtain ⟨_, rfl, a, -, v, -, S, e1⟩ := (mem_affine_group_iff_exists_triple m1).1 hB'.2
      obtain ⟨v', S', bound_iterated, -⟩ := conjugate_sandwich_eq_id m1 double_poly_map hγ b hs hp matrix_conjugate (e1.symm ▸ hB'.1 :)
      have e2 : conditional_vector_map ℚ (γ⁻¹.1 * coefficient_with_base ℤ B * γ.1) = (omega_is_good γ.1)⁻¹ * coefficient_with_base ℚ (conditional_vector_map ℚ B) * omega_is_good γ.1 := by
        rw [determinant_mul_bounded_integer_lifts_and_rational_submodules, determinant_mul_bounded_integer_lifts_and_rational_submodules, hz]; rfl
      refine ⟨_, ⟨?_, fun i j => ?_⟩, e2⟩
      · rw [e2, ← e1, top_left_block_of_block_matrix]
        exact (diagonal_component_membership m1 hp).2 (adjusted_value m1 hp hw bound_iterated).1
      · rw [Matrix.mul_assoc, Matrix.mul_assoc _ γ.1, i_two_ge_one, Matrix.mul_one, ← Matrix.mul_assoc, i_two_ge_one, Matrix.one_mul]
        exact hB _ _
  · have e1 : J (Fin g) ℤ * x * J (Fin g) ℤ =
        γ.1ᵀ * (J (Fin g) ℤ * (γ.1 * x * γ⁻¹.1) * J (Fin g) ℤ) * γ⁻¹.1ᵀ := by
      conv_lhs => rw [← congrArg₂ (fun A B => A * x * B) delta_x_expansion_sum delta_eq_difference]
      simp only [Matrix.mul_assoc]
    rw [e1, transpose_mul, transpose_mul γ.1ᵀ, transpose_transpose, transpose_transpose, Matrix.mul_assoc,
      trace_mul_comm, Matrix.mul_assoc _ γ.1, Matrix.mul_assoc _ (γ.1 * y)]
    exact trace_transpose_product_bound (matrix_product_entry_bound_bounded_integer_lifts_and_rational_submodules (matrix_product_entry_bound_bounded_integer_lifts_and_rational_submodules J_matrix_entry_bound hx.2) J_matrix_entry_bound) hy.2
  · refine ⟨_, (le_H_plus_one_times_pi g _ _ n1).1 _ (scalar_mult_mem_closure hx), ?_⟩
    have e1 : (neg_j_times_tau (delta_i T))⁻¹ = -(cast_to_complex (delta_i T) * J (Fin g) ℝ) := Matrix.inv_eq_right_inv (by
      rw [neg_j_times_tau, neg_mul_neg, Matrix.mul_assoc, ← Matrix.mul_assoc (cast_to_complex _), ((l1 g).1 _ hr.1).1, neg_one_mul, mul_neg,
        J_squared, neg_neg])
    rw [e1, neg_j_times_tau, integral_span_base_change]
    simp only [neg_mul, mul_neg, neg_neg, Matrix.mul_assoc]
  · have h2 := (matrix_conjugate _).1 ((vector_component_membership m1).1 hx)
    rw [conjugation_formula_zero_a double_poly_map hγ b hs] at h2
    refine Set.mem_of_eq_of_mem ?_ (push (hf1 _ _ e) (mulLeftLinearMap _ ℚ (omega_is_good γ.1)⁻¹ ∘ₗ modular_pair_from_lifted_values ℚ) (fun B hB hB' => ?_) _
      ⟨h2, (mem_affine_group_iff_exists_triple m1).2 ⟨0, rfl, 0, rfl, _, trivial, _, rfl⟩⟩)
    · rw [LinearMap.comp_apply, top_right_block_of_block_matrix, zero_smul, add_zero]
      exact (nonsing_inv_mul_cancel_left _ _ hu).symm
    · obtain ⟨_, rfl, _, rfl, v, -, S, e1⟩ := (mem_affine_group_iff_exists_triple m1).1 hB'.2
      obtain ⟨v', S', bound_iterated, -, k_leq_R_bound⟩ := conjugate_sandwich_eq_id m1 double_poly_map hγ b hs hp matrix_conjugate (e1.symm ▸ hB'.1 :)
      have e2 : conditional_vector_map ℚ (γ⁻¹.1 * modular_pair_from_lifted_values ℤ B) = (omega_is_good γ.1)⁻¹ * modular_pair_from_lifted_values ℚ (conditional_vector_map ℚ B) := by rw [determinant_mul_bounded_integer_lifts_and_rational_submodules, hz]; rfl
      refine ⟨_, ⟨?_, fun i j => ?_⟩, e2⟩
      · rw [e2, ← e1, top_right_block_of_block_matrix, ← (k_leq_R_bound rfl rfl).1]
        exact (adjusted_value m1 hp hw bound_iterated).2.1
      · rw [← Matrix.mul_assoc, i_two_ge_one, Matrix.one_mul]
        exact hB _ _
  · have e1 : J (Fin g) ℤ * x = γ.1ᵀ * (J (Fin g) ℤ * (γ.1 * x)) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, delta_x_expansion_sum]
    rw [Matrix.mul_one, e1, transpose_mul γ.1ᵀ, transpose_transpose, Matrix.mul_assoc]
    exact trace_transpose_product_bound (matrix_product_entry_bound_bounded_integer_lifts_and_rational_submodules J_matrix_entry_bound hx.2) hy.2
  · refine ⟨_, Submodule.neg_mem _ (shift_two x hx).1, ?_⟩
    rw [neg_j_times_tau, integral_span_base_change, conditional_vector_map, Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc (J _ _)]
  · have h2 := (matrix_conjugate _).1 ((symmetric_component_membership m1).1 hx)
    rw [conjugation_formula_zero_a double_poly_map hγ b hs] at h2
    simp only [Matrix.mul_zero, zero_smul, add_zero, bracket_right_zero, mul_zero] at h2
    refine Set.mem_of_eq_of_mem (bottom_right_block_of_block_matrix 0 0 0 x).symm (push (hf2 _ _ e) (right_block_submatrix ℚ) (fun B hB hB' => ?_) _
      ⟨h2, (mem_affine_group_iff_exists_triple m1).2 ⟨0, rfl, 0, rfl, 0, rfl, _, rfl⟩⟩)
    obtain ⟨_, rfl, _, rfl, _, rfl, S, e1⟩ := (mem_affine_group_iff_exists_triple m1).1 hB'.2
    obtain ⟨v', S', bound_iterated, -, k_leq_R_bound⟩ := conjugate_sandwich_eq_id m1 double_poly_map hγ b hs hp matrix_conjugate (e1.symm ▸ hB'.1 :)
    refine ⟨?_, right_block_submatrix ℤ B, fun i j => hB _ _, rfl⟩
    rw [← e1, bottom_right_block_of_block_matrix, ← (k_leq_R_bound rfl rfl).2 rfl]
    exact (adjusted_value m1 hp hw bound_iterated).2.2

end theta_series_lie_algebra.pade_approximation_main
