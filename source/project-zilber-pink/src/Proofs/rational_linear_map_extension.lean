import Mathlib
import Proofs.bilinear_form_module
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace theta_series_lie_algebra.good_uniformization_hypotheses
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds matrix_quadratic_form_bounds.good_uniformization_hypotheses
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {k m n : Type} [Fintype m] (l : ℝ →ₗ[ℚ] ℚ)
theorem linear_map_rational_smul_good_uniformization_hypotheses (q : ℚ) (x : ℝ) : l (q * x) = q * l x := by rw [← Rat.smul_def, map_smul, smul_eq_mul]
theorem map_commutes_with_matrix_mul_left (A : Matrix k m ℚ) (y : Matrix m n ℝ) : (map_to_real_x A * y).map l = A * y.map l := by
  ext i j
  simp only [map_apply, Matrix.mul_apply, map_sum, map_to_real_x, linear_map_rational_smul_good_uniformization_hypotheses]
theorem map_commutes_with_matrix_mul_right (y : Matrix k m ℝ) (A : Matrix m n ℚ) : (y * map_to_real_x A).map l = y.map l * A := by
  ext i j
  simp only [map_apply, Matrix.mul_apply, map_sum, map_to_real_x, mul_comm (y _ _), linear_map_rational_smul_good_uniformization_hypotheses, mul_comm (l _)]
theorem rat_det_mul (A : Matrix k m ℚ) (B : Matrix m n ℚ) : map_to_real_x (A * B) = map_to_real_x A * map_to_real_x B :=
  Matrix.map_mul (f := Rat.castHom ℝ)
theorem trace_map_commutes_with_rational_matrix [Fintype n] (μ : Matrix m n ℝ) (A : Matrix m n ℚ) :
    ((map_to_real_x (μ.map l))ᵀ * map_to_real_x A).trace = l (μᵀ * map_to_real_x A).trace := by
  have h1 : ∀ Z : Matrix n n ℚ, (map_to_real_x Z).trace = (Z.trace : ℚ) := fun Z => by simp [trace, map_to_real_x]
  have h2 : ∀ Z : Matrix n n ℝ, l Z.trace = (Z.map l).trace := fun Z => by simp [trace]
  rw [h2, map_commutes_with_matrix_mul_right, ← h1, rat_det_mul]
  rfl
theorem extend_rational_linear_map_good_uniformization_hypotheses [Fintype n] (ν : Matrix m n ℚ →ₗ[ℚ] ℚ) : ∃ ν' : Matrix m n ℝ →ₗ[ℝ] ℝ, ∀ x, ν' (map_to_real_x x) = ν x := by
  classical
  refine ⟨∑ i, ∑ j, (ν (single i j 1) : ℝ) • entryLinearMap ℝ ℝ i j, fun x => ?_⟩
  conv_rhs => rw [matrix_eq_sum_single x]
  simp only [map_sum, LinearMap.sum_apply, LinearMap.smul_apply, Rat.cast_sum, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show single i j (x i j) = x i j • single i j (1 : ℚ) by rw [smul_single, smul_eq_mul, mul_one], map_smul,
    smul_eq_mul, Rat.cast_mul, mul_comm]
  rfl
end
theorem bilinear_form_map_commutes (l : ℝ →ₗ[ℚ] ℚ) (b : is_product_function g r ℚ) (y : is_product_function g r ℝ) : (make_tuple (map_to_real_x b) y).map l = make_tuple b (y.map l) := by
  have left_kernel_of_one_minus_eps : Matrix.J (Fin g) ℝ = map_to_real_x (Matrix.J (Fin g) ℚ) := by
    ext (i | i) (j | j) <;> simp [map_to_real_x, Matrix.J, one_apply, apply_ite (Rat.cast : ℚ → ℝ)]
  rw [make_tuple, Matrix.map_sub _ (map_sub l), left_kernel_of_one_minus_eps, map_commutes_with_matrix_mul_right, map_commutes_with_matrix_mul_right, show (map_to_real_x b)ᵀ = map_to_real_x bᵀ from rfl, ← rat_det_mul, map_commutes_with_matrix_mul_left]
  rfl
theorem bracket_is_symmetric {R : Type} [Field R] (x y : is_product_function g r R) : (make_tuple x y)ᵀ = make_tuple x y := by
  simp only [make_tuple, transpose_sub, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul, Matrix.mul_neg,
    Matrix.mul_assoc]
  abel

theorem invariant_decomposition_hypotheses_hold_good_uniformization_hypotheses : invariant_decomposition_hypotheses := by
  intro mean R_valuation_height_diophantine_approximation integrality_conditions_main translation_by_divisor jet_implies G g r d e _ _ h S Γ hc hconn X B y W 𝔫 hn
  obtain ⟨p0, hp0⟩ := hconn.nonempty
  have hb := fun γ => scalar_mult_mem_closure (W.mem γ)
  let N : Submodule ℝ (neighborhood_structure r ℝ) := Submodule.span ℝ {A | (∃ x ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B, ∃ x' ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B, A = make_tuple x x') ∨
    ∃ p ∈ S, ∃ q ∈ S, A = X.s₂ p.2.1 - X.s₂ q.2.1 ∨
      A = X.s₁ p.2.1 - X.s₁ q.2.1 + (2 : ℝ)⁻¹ • make_tuple (X.v p.2.1 - X.v q.2.1) y}
  have n1 : ∀ x ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B, ∀ x' ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B, make_tuple x x' ∈ N := fun x hx x' hx' =>
    Submodule.subset_span (.inl ⟨x, hx, x', hx', rfl⟩)
  have shift_two : ∀ p ∈ S, ∀ q ∈ S, X.s₂ p.2.1 - X.s₂ q.2.1 ∈ N ∧
      X.s₁ p.2.1 - X.s₁ q.2.1 + (2 : ℝ)⁻¹ • make_tuple (X.v p.2.1 - X.v q.2.1) y ∈ N := fun p hp q hq =>
    ⟨Submodule.subset_span (.inr ⟨p, hp, q, hq, .inl rfl⟩), Submodule.subset_span (.inr ⟨p, hp, q, hq, .inr rfl⟩)⟩
  have symmetric_x : ∀ A ∈ N, Aᵀ = A := fun A hA => by
    refine Submodule.span_le (p := LinearMap.eqLocus (transposeLinearEquiv _ _ ℝ ℝ).toLinearMap LinearMap.id)
      |>.2 ?_ hA
    rintro A (⟨x, -, x', -, rfl⟩ | ⟨p, hp, q, hq, rfl | rfl⟩)
    · exact bracket_is_symmetric x x'
    · exact (X.ran p hp).2.2.2.2.sub (X.ran q hq).2.2.2.2
    · exact ((X.ran p hp).2.2.2.1.sub (X.ran q hq).2.2.2.1).add (IsSymm.smul (bracket_is_symmetric _ _) _)
  have degree_triple : ∀ γ, map_to_real_x (X.c γ) + make_tuple (map_to_real_x (X.b γ)) y ∈ N := fun γ => by
    obtain ⟨h1, -, h2⟩ := X.law γ p0 hp0
    have h3 : X.s₁ (extend_action γ.1 p0.2.1) - _ + (2 : ℝ)⁻¹ • make_tuple (X.v (extend_action γ.1 p0.2.1) - _) y ∈ N :=
      (shift_two _ (hc.u_range_countable γ.1 γ.2 p0 hp0) p0 hp0).2
    have h4 := stab_implies_mul_in_span W.lift_matrix_invariance γ _ (W.pt p0 hp0).1
    have h5 : make_tuple (coord_is_special ℝ (X.π γ) * X.v p0.2.1) y = make_tuple (X.v p0.2.1) y := by
      conv_lhs => rw [← W.inv γ, block_inverse_of_invertible_blocks]
    rw [Matrix.mul_sub, W.inv] at h4
    refine Set.mem_of_eq_of_mem ?_ (N.sub_mem h3 (N.smul_mem (2 : ℝ)⁻¹ (n1 _ (hb γ) _ h4)))
    rw [h1, h2]
    simp only [bilinear_map_equality, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at h5 ⊢
    rw [h5]
    module
  have key : ∀ (l : neighborhood_structure r ℝ →ₗ[ℝ] ℝ) (μ : is_product_function g r ℚ →ₗ[ℚ] ℚ), (∀ x ∈ B, ∀ x' ∈ B, l (map_to_real_x (make_tuple x x')) = 0) →
      (∀ γ, l (map_to_real_x (X.c γ)) = μ (X.b γ)) → ∀ A ∈ N, l A = 0 := fun l μ h1 h2 A hA => by
    obtain ⟨μ', hμ⟩ := extend_rational_linear_map_good_uniformization_hypotheses μ
    have h3 : ∀ x ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B, ∀ x' ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B, l (make_tuple x x') = 0 := fun x hx =>
      scalar_extend_map_linear ⊥ (l ∘ₗ bilinear_form_from_column ℝ x) fun x' hx' => scalar_extend_map_linear ⊥ (l ∘ₗ (bilinear_form_from_column ℝ).flip (map_to_real_x x'))
        (fun z hz => (congrArg l (rational_cast_commutes z x')).symm.trans (h1 z hz x' hx')) x hx
    obtain ⟨-, h4⟩ := jet_implies G g r d e h S Γ hc hconn X B y W l (μ' + l ∘ₗ (bilinear_form_from_column ℝ).flip y) h3 fun γ => by
      rw [map_add, h2, ← hμ]
      rfl
    refine Submodule.span_le (p := LinearMap.ker l) |>.2 ?_ hA
    rintro A (⟨x, hx, x', hx', rfl⟩ | ⟨p, hp, q, hq, rfl | rfl⟩)
    exacts [h3 x hx x' hx', (h4 p hp q hq).1, (h4 p hp q hq).2]
  obtain ⟨L, hL⟩ := (integrality_conditions_main _ _).2 N fun μ hμ l => key (traceLinearMap _ ℝ ℝ ∘ₗ mulLeftLinearMap _ ℝ (map_to_real_x (μ.map l))ᵀ)
    (-(l ∘ₗ (traceLinearMap _ ℝ ℝ ∘ₗ mulLeftLinearMap _ ℝ μᵀ ∘ₗ (bilinear_form_from_column ℝ).flip y).restrictScalars ℚ ∘ₗ q_to_real_matrix_map _ _))
    (fun x hx x' hx' => (trace_map_commutes_with_rational_matrix l μ _).trans (by
      rw [rational_cast_commutes, hμ _ (n1 _ (scalar_mult_mem_closure hx) _ (scalar_mult_mem_closure hx')), map_zero, Rat.cast_zero]))
    fun γ => (trace_map_commutes_with_rational_matrix l μ _).trans (congrArg _ (by
      have := hμ _ (degree_triple γ)
      rw [Matrix.mul_add, trace_add] at this
      rw [eq_neg_of_add_eq_zero_left this, map_neg]
      rfl))
  obtain ⟨p_adic_prime_nonzero, h_last_bound_4⟩ : ∃ l : ℝ →ₗ[ℚ] ℚ, l 1 = 1 := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero (α := ℝ))
  have zero_character_bounded_denominator : ∀ A : neighborhood_structure r ℚ, (map_to_real_x A).map p_adic_prime_nonzero = A := fun A => by
    ext i j
    have := linear_map_rational_smul_good_uniformization_hypotheses p_adic_prime_nonzero (A i j) 1
    rwa [mul_one, h_last_bound_4, mul_one] at this
  have hmem : ∀ A ∈ N, A.map p_adic_prime_nonzero ∈ L := fun A hA => ((integrality_conditions_main _ _).1 L A).1 (hL ▸ hA) p_adic_prime_nonzero
  have exists_integer_valued_element_sharing_kernel : ∀ γ : multiplicative_submultiplicative g, map_to_real_x (coord_is_special ℚ γ) = coord_is_special ℝ γ := fun γ => by
    ext i j
    simp [map_to_real_x, coord_is_special]
  have boolean_component_weight : ∀ γ, coord_is_special ℚ (X.π γ) * y.map p_adic_prime_nonzero = y.map p_adic_prime_nonzero := fun γ => by rw [← map_commutes_with_matrix_mul_left, exists_integer_valued_element_sharing_kernel, W.inv]
  have square_cubic_bound : ∀ γ, X.c γ + make_tuple (X.b γ) (y.map p_adic_prime_nonzero) ∈ L := fun γ => by
    have := hmem _ (degree_triple γ)
    rwa [Matrix.map_add _ (map_add p_adic_prime_nonzero), zero_character_bounded_denominator, bilinear_form_map_commutes] at this
  generalize y.map p_adic_prime_nonzero = v₁ at boolean_component_weight square_cubic_bound
  have triple_product_cubic_bound : ∀ x ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B, make_tuple x (y - map_to_real_x v₁) ∈ N := fun x hx => submodule_membership_via_dual N _ fun l hl =>
    vanishing_on_span_from_relation W.preservation_under_map_congruence_adic_lifting (l ∘ₗ (bilinear_form_from_column ℝ).flip (y - map_to_real_x v₁)) 0 0 (fun γ => by
      have h1 := hl _ (N.sub_mem (degree_triple γ) (hL ▸ scalar_mult_mem_closure (square_cubic_bound γ)))
      rw [map_add_is_add, rational_cast_commutes, add_sub_add_left_eq_sub, bilinear_map_equality, bilinear_map_equality, ← map_sub] at h1
      exact h1.trans (sub_zero 0).symm) x hx
  obtain ⟨Y, t1, t2, sum_bounded_by_next_growth⟩ := translation_by_divisor G g r d e h S Γ hc hconn X v₁
  have h_map_ring_hom_eq : Y.π = X.π := congrArg equivariant_projection.π t1
  have term_soudpy : Y.pr = X.pr := congrArg equivariant_projection.pr t1
  have prime_bound : Y.b = X.b := funext fun γ => by rw [(sum_bounded_by_next_growth γ).1, boolean_component_weight, add_sub_cancel_right]
  have e_map_i_idempotent : ∀ γ, Y.c γ = X.c γ + make_tuple (X.b γ) v₁ := fun γ => by
    have h1 : make_tuple v₁ (X.b γ + v₁) = -make_tuple (X.b γ) v₁ := by
      rw [bilinear_map_equality, map_add, ← bilinear_map_equality, ← bilinear_map_equality, antisymmetric_symmetric_maps_and_von_mangoldt_structure v₁ (X.b γ), show make_tuple v₁ v₁ = 0 from sub_self _, add_zero]
    rw [(sum_bounded_by_next_growth γ).2, boolean_component_weight, h1]
    module
  have h_forall_k_j : ∀ p ∈ S, ∀ q ∈ S, X.v p.2.1 - X.v q.2.1 ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B := fun p hp q hq => by
    have := (extend_scalars_submodule_theta_series_lie_algebra ℝ B).sub_mem (W.pt p hp).1 (W.pt q hq).1
    rwa [sub_sub_sub_cancel_right] at this
  have pfaffian_as_determinant_of_submatrix := (R_valuation_height_diophantine_approximation G d e h S Γ hc hconn g X.toequivariant_projection).2 𝔫 hn
  refine ⟨v₁, Y, L, ⟨t1, t2, sum_bounded_by_next_growth⟩, ⟨by rw [h_map_ring_hom_eq, term_soudpy]; exact hn, ⟨hn.sp, fun A hA => ?_, fun a ha x hx => ?_,
    fun x hx x' hx' => ?_⟩, ⟨Y.cocycle_property, mean G d e h S Γ hc hconn g Y.toequivariant_projection, h_map_ring_hom_eq ▸ W.lift_matrix_invariance,
    fun γ => ⟨prime_bound ▸ W.mem γ, e_map_i_idempotent γ ▸ square_cubic_bound γ⟩, by rw [h_map_ring_hom_eq, prime_bound]; exact W.preservation_under_map_congruence_adic_lifting, fun l μ h1 h2 A hA => ?_⟩,
    fun p hp q hq => ?_, fun p hp => ⟨fun x hx => ⟨term_soudpy ▸ (W.pt p hp).2 _ (scalar_mult_mem_closure hx), ?_⟩, fun a ha => ?_⟩⟩, boolean_component_weight⟩
  · have := congrArg (fun Z => Z.map p_adic_prime_nonzero) (symmetric_x _ (hL ▸ scalar_mult_mem_closure hA))
    exact (zero_character_bounded_denominator Aᵀ).symm.trans (this.trans (zero_character_bounded_denominator A))
  · obtain ⟨s, t, rfl, -⟩ := pfaffian_as_determinant_of_submatrix a ha
    rw [Matrix.sum_mul]
    refine B.sum_mem fun γ _ => ?_
    rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul]
    exact B.smul_mem _ (B.sub_mem (W.lift_matrix_invariance γ x hx) hx)
  · have := hmem _ (n1 _ (scalar_mult_mem_closure hx) _ (scalar_mult_mem_closure hx'))
    rwa [← rational_cast_commutes, zero_character_bounded_denominator] at this
  · obtain ⟨l', hl'⟩ := extend_rational_linear_map_good_uniformization_hypotheses l
    have := key l' (-μ - l ∘ₗ (bilinear_form_from_column ℚ).flip v₁) (fun x hx x' hx' => by rw [hl', h1 x hx x' hx', Rat.cast_zero])
      (fun γ => by
        have h3 := h2 γ
        rw [e_map_i_idempotent, prime_bound, map_add] at h3
        rw [hl']
        refine congrArg _ (show _ = -μ _ - l (make_tuple _ _) by linarith)) _ (hL ▸ scalar_mult_mem_closure hA)
    rwa [hl', Rat.cast_eq_zero] at this
  · rw [hL, (t2 _).1, (t2 _).1, (t2 _).2.1, (t2 _).2.1, (t2 _).2.2, (t2 _).2.2, sub_sub_sub_cancel_right]
    refine ⟨h_forall_k_j p hp q hq, Set.mem_of_eq_of_mem ?_ (N.sub_mem (shift_two p hp q hq).2
      (N.smul_mem (2 : ℝ)⁻¹ (triple_product_cubic_bound _ (h_forall_k_j p hp q hq)))), (shift_two p hp q hq).1⟩
    rw [antisymmetric_symmetric_maps_and_von_mangoldt_structure (map_to_real_x v₁), antisymmetric_symmetric_maps_and_von_mangoldt_structure (map_to_real_x v₁)]
    simp only [bilinear_map_equality, map_sub, LinearMap.sub_apply]
    module
  · rw [hL, (t2 _).1, antisymmetric_symmetric_maps_and_von_mangoldt_structure, ← sub_add_sub_cancel _ y, bilinear_map_equality, map_add]
    exact N.neg_mem (N.add_mem (n1 _ (scalar_mult_mem_closure hx) _ (W.pt p hp).1) (triple_product_cubic_bound _ (scalar_mult_mem_closure hx)))
  · obtain ⟨s, t, rfl, -⟩ := pfaffian_as_determinant_of_submatrix a ha
    rw [(t2 _).1, show toR _ = q_to_real_matrix_map _ _ _ from rfl, map_sum, Matrix.sum_mul]
    refine Submodule.sum_mem _ fun γ _ => ?_
    have h1 := (extend_scalars_submodule_theta_series_lie_algebra ℝ B).sub_mem (stab_implies_mul_in_span W.lift_matrix_invariance γ _ (W.pt p hp).1) (W.pt p hp).1
    rw [Matrix.mul_sub, W.inv, sub_sub_sub_cancel_right] at h1
    rw [show q_to_real_matrix_map _ _ _ = map_to_real_x _ from rfl, map_smul_is_smul, map_sub_is_sub, ← map_one_is_one_good_uniformization_hypotheses ℚ, exists_integer_valued_element_sharing_kernel, exists_integer_valued_element_sharing_kernel, map_one_is_one_good_uniformization_hypotheses, Matrix.smul_mul,
      Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, ← map_commutes_with_coe, boolean_component_weight, sub_sub_sub_cancel_right]
    exact Submodule.smul_mem _ _ h1

end theta_series_lie_algebra.good_uniformization_hypotheses
