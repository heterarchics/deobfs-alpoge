import Proofs.automorphic_forms_symplectic

set_option autoImplicit false
noncomputable section
namespace automorphic_forms.group_action_on_matroid
open Matrix Complex
open matrix_quadratic_form_bounds (triplet_structure matrix_over multiplicative_submultiplicative multiplicative_action_instance den is_eigenvalue_condition symm_implies cast_to_complex)
variable {g : ℕ}

theorem factorial_power_bound_inductive_growth_and_conjugacy_bounds {l m n : Type} [Fintype m] (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    (A * B).map ofReal = A.map ofReal * B.map ofReal := Matrix.map_mul (f := ofRealHom)
theorem identity_map_ofReal {n : Type} [DecidableEq n] : (1 : Matrix n n ℝ).map ofReal = 1 := Matrix.map_one _ ofReal_zero ofReal_one
def rational_num_bound (u : matrix_over g ℝ) (τ : triplet_structure g) : triplet_structure g := (u.map ofReal).toBlocks₁₁ * τ + (u.map ofReal).toBlocks₁₂
theorem row_at_label (u : matrix_over g ℝ) (τ : triplet_structure g) : u.map ofReal * fromRows τ (1 : triplet_structure g) = fromRows (rational_num_bound u τ) (lower_left_block_action u τ) := by
  conv_lhs => rw [← fromBlocks_toBlocks (u.map ofReal)]
  rw [fromBlocks_mul_fromRows, mul_one, mul_one]; rfl
theorem four_point_cayley_matrix (A B : triplet_structure g) : fromCols A (1 : triplet_structure g) * J (Fin g) ℂ * fromRows B (1 : triplet_structure g) = B - A := by
  rw [Matrix.mul_assoc, J, fromBlocks_mul_fromRows, fromCols_mul_fromRows]
  simp [neg_add_eq_sub]
theorem ad_L_anticommutes_with {τ : triplet_structure g} (h : τ.IsSymm) : τ - τᴴ = (2 * I) • (τ.map im).map ofReal := by
  ext i j
  simp only [Matrix.sub_apply, conjTranspose_apply, h.apply i j, Matrix.smul_apply, map_apply, smul_eq_mul]
  exact (sub_conj _).trans (by push_cast; ring)
theorem differentiable_det_of_matrix_entries {E n : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype n] [DecidableEq n] {A : E → Matrix n n ℂ}
    (h : ∀ i j, Differentiable ℂ fun x => A x i j) : Differentiable ℂ fun x => (A x).det := by
  simp only [det_apply']
  exact Differentiable.fun_sum fun σ _ x =>
    ((HasFDerivAt.finsetProd fun i _ => (h _ _ x).hasFDerivAt).differentiableAt).const_mul _

theorem index_type_constructor (l1 : matrix_quadratic_form_bounds.inverse_sq_list) {u : matrix_over g ℝ} (hu : u ∈ symplecticGroup (Fin g) ℝ) {τ : triplet_structure g} (h : τ ∈ symm_implies g) :
    IsUnit (lower_left_block_action u τ).det ∧ extend_y_to_sum_type u τ ∈ symm_implies g ∧ cast_to_complex (extend_y_to_sum_type u τ) = u * cast_to_complex τ * u⁻¹ ∧
      ‖(lower_left_block_action u τ).det‖ ^ 2 * ((extend_y_to_sum_type u τ).map im).det = (τ.map im).det := by
  obtain ⟨-, -, p, -, c⟩ := (l1 g).1 τ h
  have d := SymplecticGroup.symplectic_det hu
  have s := SymplecticGroup.mem_iff'.1 hu
  have inv_apply_2 : u⁻¹.map ofReal * (u.map ofReal * fromRows τ (1 : triplet_structure g)) = fromRows τ (1 : triplet_structure g) := by
    rw [← Matrix.mul_assoc, ← factorial_power_bound_inductive_growth_and_conjugacy_bounds, nonsing_inv_mul _ d, identity_map_ofReal, Matrix.one_mul]
  have e : (u * cast_to_complex τ * u⁻¹).map ofReal * fromRows (rational_num_bound u τ) (lower_left_block_action u τ) = I • fromRows (rational_num_bound u τ) (lower_left_block_action u τ) := by
    rw [← row_at_label, factorial_power_bound_inductive_growth_and_conjugacy_bounds, factorial_power_bound_inductive_growth_and_conjugacy_bounds, Matrix.mul_assoc, inv_apply_2, Matrix.mul_assoc, (c _).2 rfl, Matrix.mul_smul]
  have p' : (-(J (Fin g) ℝ * (u * cast_to_complex τ * u⁻¹))).PosDef := by
    convert p.conjTranspose_mul_mul_same (B := u⁻¹)
      (mulVec_injective_iff_isUnit.2 (isUnit_nonsing_inv_iff.2 ((isUnit_iff_isUnit_det _).2 d))) using 1
    have : u⁻¹ᵀ * J (Fin g) ℝ = J (Fin g) ℝ * u := by
      nth_rewrite 1 [← s]
      rw [← mul_assoc, ← mul_assoc, ← transpose_mul, mul_nonsing_inv _ d, transpose_one, one_mul]
    rw [conjTranspose_eq_transpose_of_trivial, matrix_quadratic_form_bounds.neg_j_times_tau, mul_neg, neg_mul, ← mul_assoc u⁻¹ᵀ, this]
    simp only [mul_assoc]
  generalize u * cast_to_complex τ * u⁻¹ = Y at e p'
  have one_point_to_pair_snd : Y.toBlocks₂₁.PosDef := by
    convert p'.submatrix Sum.inl_injective using 1
    ext i j; simp [J, mul_apply, toBlocks₂₁, one_apply]
  have e2 : Y.toBlocks₂₁.map ofReal * rational_num_bound u τ + Y.toBlocks₂₂.map ofReal * lower_left_block_action u τ = I • lower_left_block_action u τ := by
    rw [← fromBlocks_toBlocks (Y.map ofReal), fromBlocks_mul_fromRows] at e
    exact congrArg toRows₂ e
  obtain ⟨σ, g_inverse_lipschitz, eventually_property_c_at_top⟩ : ∃ σ : triplet_structure g, rational_num_bound u τ = σ * lower_left_block_action u τ ∧ σ.map im = Y.toBlocks₂₁⁻¹ :=
    ⟨I • Y.toBlocks₂₁⁻¹.map ofReal - (Y.toBlocks₂₁⁻¹ * Y.toBlocks₂₂).map ofReal, by
      rw [factorial_power_bound_inductive_growth_and_conjugacy_bounds, sub_mul, smul_mul_assoc, ← mul_smul_comm, ← e2, mul_add, mul_assoc, add_sub_cancel_right, ← mul_assoc,
        ← factorial_power_bound_inductive_growth_and_conjugacy_bounds, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 one_point_to_pair_snd.isUnit), identity_map_ofReal, one_mul], by ext; simp⟩
  have bounded_height_and_index_main_implication : u.map ofReal * fromRows τ (1 : triplet_structure g) = fromRows σ (1 : triplet_structure g) * lower_left_block_action u τ := by
    rw [row_at_label, fromRows_mul, one_mul, g_inverse_lipschitz]
  have q : IsUnit (lower_left_block_action u τ).det := by
    rw [bounded_height_and_index_main_implication, ← Matrix.mul_assoc, row_at_label, fromRows_mul] at inv_apply_2
    exact isUnit_det_of_left_inverse (congrArg toRows₂ inv_apply_2)
  have q' := (isUnit_iff_isUnit_det _).2 q
  rw [show extend_y_to_sum_type u τ = σ from (congrArg (· * _) g_inverse_lipschitz).trans (mul_nonsing_inv_cancel_right _ _ q)]
  have k : ∀ A B Q : triplet_structure g, fromCols A (1 : triplet_structure g) * uᵀ.map ofReal = Q * fromCols B (1 : triplet_structure g) →
      Q * (σ - B) * lower_left_block_action u τ = τ - A := fun A B Q a => by
    rw [← four_point_cayley_matrix, ← four_point_cayley_matrix, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← a, Matrix.mul_assoc, ← bounded_height_and_index_main_implication]
    nth_rewrite 2 [← map_J _ ofRealHom]
    rw [← s]
    erw [factorial_power_bound_inductive_growth_and_conjugacy_bounds, factorial_power_bound_inductive_growth_and_conjugacy_bounds, map_J _ ofRealHom]
    simp only [Matrix.mul_assoc]
  have khatri_rao_transpose := k τᵀ σᵀ (lower_left_block_action u τ)ᵀ (by
    simpa only [transpose_mul, transpose_fromRows, transpose_one, transpose_map] using congrArg transpose bounded_height_and_index_main_implication)
  have scaled_k_pow8 := k τᴴ σᴴ (lower_left_block_action u τ)ᴴ (by
    have := congrArg conjTranspose bounded_height_and_index_main_implication
    rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_fromRows_eq_fromCols_conjTranspose,
      conjTranspose_fromRows_eq_fromCols_conjTranspose, conjTranspose_one,
      show (u.map ofReal)ᴴ = uᵀ.map ofReal by ext; simp] at this)
  rw [h.1.eq, sub_self, q'.mul_left_eq_zero, ((isUnit_transpose _).2 q').mul_right_eq_zero, sub_eq_zero] at khatri_rao_transpose
  have hσ : σ ∈ symm_implies g := ⟨khatri_rao_transpose.symm, eventually_property_c_at_top ▸ one_point_to_pair_snd.inv⟩
  refine ⟨q, hσ, ((((l1 g).1 σ hσ).2.2.2.2 _).1 ?_).symm, ?_⟩
  · rw [← row_at_label, bounded_height_and_index_main_implication, ← Matrix.mul_assoc, ← Matrix.smul_mul] at e
    exact (mul_nonsing_inv_cancel_right _ _ q).symm.trans (by rw [e, mul_nonsing_inv_cancel_right _ _ q])
  · rw [ad_L_anticommutes_with h.1, ad_L_anticommutes_with hσ.1, mul_smul_comm, smul_mul_assoc] at scaled_k_pow8
    have := congrArg det (smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) scaled_k_pow8)
    rw [det_mul, det_mul, det_conjTranspose, mul_right_comm, star_def, conj_mul'] at this
    erw [← ofRealHom.map_det, ← ofRealHom.map_det] at this
    exact ofReal_injective (by push_cast; exact this)

theorem rational_conjugation_uniqueness (l1 : matrix_quadratic_form_bounds.inverse_sq_list) : galois_height_theory := by
  refine fun g => ⟨fun δ τ => ?_, fun δ => ?_, fun τ => ?_, fun u hu => ?_⟩
  · have : (delta_to_real_matrix δ).map ofReal = δ.1.map (Int.cast : ℤ → ℂ) := by ext; simp [delta_to_real_matrix]
    simp only [extend_y_to_sum_type, lower_left_block_action, this]
    exact ⟨rfl, rfl⟩
  · have := congrArg (·.map (Int.castRingHom ℝ)) (SymplecticGroup.mem_iff'.1 δ.2)
    simp only [Matrix.map_mul, map_J] at this
    exact SymplecticGroup.mem_iff'.2 this
  · have := row_at_label 1 τ
    rw [identity_map_ofReal, Matrix.one_mul, fromRows_ext_iff] at this
    change rational_num_bound 1 τ * _ = _
    rw [← this.1, ← this.2, inv_one, mul_one]
  have a : ∀ A B : triplet_structure g, ∀ i j, Differentiable ℂ fun x : Fin g → Fin g → ℂ => (A * Matrix.of x + B) i j := fun A B i j => by
    simp only [Matrix.add_apply, mul_apply, of_apply]
    fun_prop
  have b : Differentiable ℂ fun x : Fin g → Fin g → ℂ => (lower_left_block_action u (Matrix.of x)).det := differentiable_det_of_matrix_entries (a _ _)
  refine ⟨b.differentiableOn, fun p q => ?_, fun τ h => ?_⟩
  · simp only [smooth_decay_condition, extend_y_to_sum_type, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.mul_apply (N := _ • _), Matrix.smul_apply, adjugate_apply,
      smul_eq_mul]
    refine DifferentiableOn.fun_sum fun k _ => (a _ _ _ _).differentiableOn.mul (.mul
      (b.differentiableOn.inv fun x h => (index_type_constructor l1 hu h).1.ne_zero) (Differentiable.differentiableOn ?_))
    refine differentiable_det_of_matrix_entries fun i j => ?_
    simp only [updateRow_apply]
    split_ifs
    exacts [differentiable_const _, a _ _ _ _]
  · obtain ⟨q, c1, c2, abs_le_one_cases⟩ := index_type_constructor l1 hu h
    refine ⟨c1, c2, abs_le_one_cases, fun v _ => ?_⟩
    have := row_at_label (v * u) τ
    rw [factorial_power_bound_inductive_growth_and_conjugacy_bounds, Matrix.mul_assoc, row_at_label, ← nonsing_inv_mul_cancel_right _ (rational_num_bound u τ) q] at this
    nth_rewrite 3 [← one_mul (lower_left_block_action u τ)] at this
    rw [← fromRows_mul, ← Matrix.mul_assoc, row_at_label, fromRows_mul, fromRows_ext_iff] at this
    refine ⟨?_, this.2.symm⟩
    change rational_num_bound _ _ * _ = rational_num_bound _ _ * _
    rw [← this.1, ← this.2, Matrix.mul_inv_rev, mul_assoc, mul_nonsing_inv_cancel_left _ _ q]
    rfl

end automorphic_forms.group_action_on_matroid
