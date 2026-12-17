import Proofs.vandermonde_matrix_algebra
import Proofs.block_matrix_projections
import Proofs.theta_series_quadratic
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace theta_series_lie_algebra.derivation_eval_structure
open Matrix Complex matrix_quadratic_form_bounds
open theta_series_lie_algebra.lie_algebra_height_and_submodule (extract_witness_from_existential_bounded_field_degree_framework Ext)
open theta_series_lie_algebra.pade_approximation_main (bounded_rational_matrix_lie_algebra_height_and_submodule conditional_vector_map matrix_linear_equiv_pi bound_composed int_to_complex_vec bezout_coprime_data derivation_frame_existence)
variable {g r : ℕ}
variable {g₀ g₁ : ℕ}

theorem functor_property_preservation_holds : direct_sum_construction := fun g₀ g₁ τ₀ h₀ τ₁ h₁ y => by
  rw [B.complex_lift_theta_series_quadratic_forms, B.complex_lift_theta_series_quadratic_forms, B.complex_lift_theta_series_quadratic_forms, torus_fourier_theta_series.base_scale_factor, torus_fourier_theta_series.base_scale_factor, torus_fourier_theta_series.base_scale_factor,
    tsum_mul_tsum_of_summable_norm (torus_fourier_theta_series.term_series_abs_summable h₀ _) (torus_fourier_theta_series.term_series_abs_summable h₁ _), ← (Fin.appendEquiv g₀ g₁).tsum_eq]
  refine tsum_congr fun n => ?_
  rw [torus_fourier_theta_series.term, torus_fourier_theta_series.term, torus_fourier_theta_series.term, ← B.exp_addition_formula]
  congr 1
  simp [dotProduct, mulVec, Fin.sum_univ_add, torus_fourier_theta_series.int_vec_to_complex_entry]
  ring

section sign_form
variable {R : Type} [CommRing R] {a b c d e f : ℕ}
def sign_form (A : Matrix (Fin a) (Fin c) R) (B : Matrix (Fin b) (Fin d) R) : Matrix (Fin (a + b)) (Fin (c + d)) R :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks A 0 0 B)
variable (A A' : Matrix (Fin a) (Fin c) R) (B B' : Matrix (Fin b) (Fin d) R)
theorem block_diag_matrix_injective {X Y : Matrix (Fin (a + b)) (Fin (c + d)) R}
    (h : ∀ x y, X (finSumFinEquiv x) (finSumFinEquiv y) = Y (finSumFinEquiv x) (finSumFinEquiv y)) : X = Y :=
  Matrix.ext (finSumFinEquiv.surjective.forall.2 fun x => finSumFinEquiv.surjective.forall.2 (h x))
theorem block_diag_mul_structure_compatibility_and_submodule_decomposition_3 (C : Matrix (Fin c) (Fin e) R) (D : Matrix (Fin d) (Fin f) R) : sign_form A B * sign_form C D = sign_form (A * C) (B * D) := by
  simp [sign_form, fromBlocks_multiply]
theorem block_diag_add_structure_compatibility_and_submodule_decomposition : sign_form A B + sign_form A' B' = sign_form (A + A') (B + B') := block_diag_matrix_injective (by rintro (x | x) (y | y) <;> simp [sign_form])
theorem block_diag_sub_structure_compatibility_and_submodule_decomposition : sign_form A B - sign_form A' B' = sign_form (A - A') (B - B') := block_diag_matrix_injective (by rintro (x | x) (y | y) <;> simp [sign_form])
theorem antiDiag_neg : -sign_form A B = sign_form (-A) (-B) := block_diag_matrix_injective (by rintro (x | x) (y | y) <;> simp [sign_form])
theorem antiDiag_smul (t : R) : t • sign_form A B = sign_form (t • A) (t • B) := block_diag_matrix_injective (by rintro (x | x) (y | y) <;> simp [sign_form])
theorem antiDiag_transpose : (sign_form A B)ᵀ = sign_form Aᵀ Bᵀ := block_diag_matrix_injective (by rintro (x | x) (y | y) <;> simp [sign_form])
theorem antiDiag_map {S : Type} [CommRing S] {φ : R → S} (h : φ 0 = 0) : (sign_form A B).map φ = sign_form (A.map φ) (B.map φ) :=
  block_diag_matrix_injective (by rintro (x | x) (y | y) <;> simp [sign_form, h])
theorem antiDiag_inv {A : Matrix (Fin a) (Fin a) R} {B : Matrix (Fin b) (Fin b) R} (h : IsUnit A.det) (h' : IsUnit B.det) :
    (sign_form A B)⁻¹ = sign_form A⁻¹ B⁻¹ := inv_eq_right_inv (by rw [block_diag_mul_structure_compatibility_and_submodule_decomposition_3, mul_nonsing_inv _ h, mul_nonsing_inv _ h']; simp [sign_form])
theorem fromBlocks_antiDiag_decomposition (A₁ A₂ A₃ A₄ : Matrix (Fin a) (Fin a) R) (B₁ B₂ B₃ B₄ : Matrix (Fin b) (Fin b) R) :
    fromBlocks (sign_form A₁ B₁) (sign_form A₂ B₂) (sign_form A₃ B₃) (sign_form A₄ B₄) =
      up (Fin.castAdd b) (fromBlocks A₁ A₂ A₃ A₄) + up (Fin.natAdd a) (fromBlocks B₁ B₂ B₃ B₄) := by
  refine Eq.trans ?_ (reindex_fromBlocks_eq_up_add finSumFinEquiv _ _)
  ext (i | i) (j | j) <;> induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [sign_form]
theorem split {n : Type} (X : Matrix (fin_g_coproduct (a + b)) n R) : X = core_morphism_map R (Fin.castAdd b : Fin a → _) * ((core_morphism_map R (Fin.castAdd b : Fin a → _))ᵀ * X) +
    core_morphism_map R (Fin.natAdd a : Fin b → _) * ((core_morphism_map R (Fin.natAdd a : Fin b → _))ᵀ * X) := by
  conv_lhs => rw [← Matrix.one_mul X, ← up_one_add_up_one_eq_one a b]
  simp only [up, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]
theorem mul_antiDiag_col_split {m : Type} (X : Matrix m (Fin (r + r)) R) (x j) :
    (X * (digit_weighted_with_piecewise_gamma r).map (Int.cast : ℤ → R) : Matrix m (Fin r) R) x j = X x (Fin.castAdd r j) + X x (Fin.natAdd r j) := by
  simp [digit_weighted_with_piecewise_gamma, Matrix.mul_apply, Fin.sum_univ_add, Matrix.one_apply, -Fin.natAdd_eq_addNat]
theorem small_nats_distinct_mod_p_private (x : Fin a) (y : Fin b) : Fin.castAdd b x ≠ Fin.natAdd a y := fun e => by
  have := congrArg Fin.val e; have := x.2; simp at *; omega
theorem ideal_elements_square_zero {n : Type} (X : Matrix (fin_g_coproduct a) n R) (Y : Matrix (fin_g_coproduct b) n R) :
    (core_morphism_map R (Fin.castAdd b : Fin a → _))ᵀ * (core_morphism_map R (Fin.castAdd b : Fin a → _) * X + core_morphism_map R (Fin.natAdd a : Fin b → _) * Y) = X ∧
      (core_morphism_map R (Fin.natAdd a : Fin b → _))ᵀ * (core_morphism_map R (Fin.castAdd b : Fin a → _) * X + core_morphism_map R (Fin.natAdd a : Fin b → _) * Y) = Y := by
  simp only [Matrix.mul_add, ← Matrix.mul_assoc, vandermonde_transpose_mul_self_eq_one (Fin.castAdd_injective a b), vandermonde_transpose_mul_self_eq_one (Fin.natAdd_injective b a),
    vandermonde_transpose_mul_disjoint_eq_zero small_nats_distinct_mod_p_private, vandermonde_transpose_mul_disjoint_eq_zero fun x y => (small_nats_distinct_mod_p_private y x).symm]
  simp
theorem blockDiag_mul_blockEmbed {n : Type} (C : matrix_over a R) (D : matrix_over b R) (X : Matrix (fin_g_coproduct a) n R) (Y : Matrix (fin_g_coproduct b) n R) :
    (up (Fin.castAdd b) C + up (Fin.natAdd a) D) * (core_morphism_map R (Fin.castAdd b : Fin a → _) * X + core_morphism_map R (Fin.natAdd a : Fin b → _) * Y) =
      core_morphism_map R (Fin.castAdd b : Fin a → _) * (C * X) + core_morphism_map R (Fin.natAdd a : Fin b → _) * (D * Y) := by
  rw [Matrix.add_mul, up, up, Matrix.mul_assoc, Matrix.mul_assoc _ _ (_ + _), (ideal_elements_square_zero X Y).1, (ideal_elements_square_zero X Y).2, Matrix.mul_assoc,
    Matrix.mul_assoc]
theorem symplectic_form_block_decomposition_structure_compatibility_and_submodule_decomposition {m n : Type} (X' : Matrix (fin_g_coproduct a) m R) (Y' : Matrix (fin_g_coproduct b) m R) (X : Matrix (fin_g_coproduct a) n R) (Y : Matrix (fin_g_coproduct b) n R) :
    (core_morphism_map R (Fin.castAdd b : Fin a → _) * X' + core_morphism_map R (Fin.natAdd a : Fin b → _) * Y')ᵀ * J (Fin (a + b)) R *
      (core_morphism_map R (Fin.castAdd b : Fin a → _) * X + core_morphism_map R (Fin.natAdd a : Fin b → _) * Y) =
      X'ᵀ * J (Fin a) R * X + Y'ᵀ * J (Fin b) R * Y := by
  rw [transpose_add, transpose_mul, transpose_mul, Matrix.add_mul, Matrix.mul_assoc, vandermonde_transpose_commutes_with_J, Matrix.mul_assoc, vandermonde_transpose_commutes_with_J,
    Matrix.add_mul]
  simp only [Matrix.mul_assoc, (ideal_elements_square_zero X Y).1, (ideal_elements_square_zero X Y).2]
def symplectic_block_embed (a : ℕ) (C : matrix_over b R) : matrix_over (a + b) R := up (Fin.castAdd b) 1 + up (Fin.natAdd a) C
theorem blockDiag_mul_structure_compatibility_and_submodule_decomposition (C C' : matrix_over a R) (D D' : matrix_over b R) :
    (up (Fin.castAdd b) C + up (Fin.natAdd a) D) * (up (Fin.castAdd b) C' + up (Fin.natAdd a) D') =
      up (Fin.castAdd b) (C * C') + up (Fin.natAdd a) (D * D') := by
  simp only [mul_add, add_mul, up_mul_of_injective (Fin.castAdd_injective a b), up_mul_of_injective (Fin.natAdd_injective b a), up_mul_disjoint_eq_zero small_nats_distinct_mod_p_private,
    up_mul_disjoint_eq_zero fun x y => (small_nats_distinct_mod_p_private y x).symm, add_zero, zero_add]
theorem symplectic_block_embed_mem {C : matrix_over b R} (h : C ∈ symplecticGroup (Fin b) R) : symplectic_block_embed a C ∈ symplecticGroup (Fin (a + b)) R := by
  have left_kernel_of_one_minus_eps : J (Fin (a + b)) R = up (Fin.castAdd b) (J _ R) + up (Fin.natAdd a) (J _ R) := by
    rw [← mul_one (J (Fin (a + b)) R), ← up_one_add_up_one_eq_one a b, mul_add, scalar_mul_commutes_with_lift (vandermonde_commutes_with_J _), scalar_mul_commutes_with_lift (vandermonde_commutes_with_J _), mul_one, mul_one]
  rw [SymplecticGroup.mem_iff, left_kernel_of_one_minus_eps, symplectic_block_embed, transpose_add, choice_T_tau_plus_16, choice_T_tau_plus_16, blockDiag_mul_structure_compatibility_and_submodule_decomposition, blockDiag_mul_structure_compatibility_and_submodule_decomposition, SymplecticGroup.mem_iff.1 h]
  simp
end sign_form

theorem block_diag_sum_smul {R : Type} [Field R] (p q : theta_series_lie_algebra.is_product_function g₀ r R) (p' q' : theta_series_lie_algebra.is_product_function g₁ r R) :
    make_tuple (core_morphism_map R (Fin.castAdd g₁ : Fin g₀ → _) * p + core_morphism_map R (Fin.natAdd g₀ : Fin g₁ → _) * p') (core_morphism_map R (Fin.castAdd g₁ : Fin g₀ → _) * q + core_morphism_map R (Fin.natAdd g₀ : Fin g₁ → _) * q') =
      make_tuple p q + make_tuple p' q' := by unfold make_tuple; rw [symplectic_form_block_decomposition_structure_compatibility_and_submodule_decomposition, symplectic_form_block_decomposition_structure_compatibility_and_submodule_decomposition]; abel
theorem eval_additivity_on_pair {τ₀ : triplet_structure g₀} {τ₁ : triplet_structure g₁} (h₀ : τ₀ ∈ symm_implies g₀) (h₁ : τ₁ ∈ symm_implies g₁) :
    cast_to_complex (sign_form τ₀ τ₁) = up (Fin.castAdd g₁) (cast_to_complex τ₀) + up (Fin.natAdd g₀) (cast_to_complex τ₁) := by
  simp only [cast_to_complex, antiDiag_map _ _ zero_re, antiDiag_map _ _ zero_im, antiDiag_inv h₀.2.det_pos.ne'.isUnit h₁.2.det_pos.ne'.isUnit, block_diag_mul_structure_compatibility_and_submodule_decomposition_3,
    block_diag_add_structure_compatibility_and_submodule_decomposition, antiDiag_neg, fromBlocks_antiDiag_decomposition]
theorem vec_mul_block_diag (T₀ : triplet_structure (g₀ + r)) (T₁ : triplet_structure (g₁ + r)) : delta_i (combine_integrals T₀ T₁) = sign_form (delta_i T₀) (delta_i T₁) :=
  block_diag_matrix_injective (by rintro (x | x) (y | y) <;> simp [sign_form, delta_i, combine_integrals, box_add_rearrangement])
theorem pairing_decomposition_formula {T₀ : triplet_structure (g₀ + r)} {T₁ : triplet_structure (g₁ + r)} (h₀ : T₀ ∈ extended_siegel_domain g₀ r) (h₁ : T₁ ∈ extended_siegel_domain g₁ r) : combine_tori T₀ T₁ =
    scaled_y0 (sign_form (delta_i T₀) (delta_i T₁)) (core_morphism_map ℝ (Fin.castAdd g₁ : Fin g₀ → _) * abs_ev T₀ + core_morphism_map ℝ (Fin.natAdd g₀ : Fin g₁ → _) * abs_ev T₁) (at_5 T₀ + at_5 T₁) := by
  have e2 : twist_unit (combine_integrals T₀ T₁) = sign_form (twist_unit T₀) (twist_unit T₁) := block_diag_matrix_injective (by rintro (x | x) (y | y) <;> simp [sign_form, twist_unit, combine_integrals, box_add_rearrangement, -Fin.natAdd_eq_addNat])
  have g_inverse_lipschitz : (combine_integrals T₀ T₁).submatrix (Fin.natAdd _) (Fin.natAdd _) = sign_form (T₀.submatrix (Fin.natAdd _) (Fin.natAdd _))
      (T₁.submatrix (Fin.natAdd _) (Fin.natAdd _)) := block_diag_matrix_injective (by rintro (x | x) (y | y) <;> simp [sign_form, combine_integrals, box_add_rearrangement, -Fin.natAdd_eq_addNat])
  have u₀ : IsUnit ((delta_i T₀).map im).det := h₀.2.2.det_pos.ne'.isUnit
  have u₁ : IsUnit ((delta_i T₁).map im).det := h₁.2.2.det_pos.ne'.isUnit
  have eventually_property_c_at_top : abs_ev (combine_integrals T₀ T₁) = fromRows (sign_form (abs_ev T₀).toRows₁ (abs_ev T₁).toRows₁) (sign_form (abs_ev T₀).toRows₂ (abs_ev T₁).toRows₂) := by
    simp only [abs_ev, vec_mul_block_diag, e2, antiDiag_map _ _ zero_re, antiDiag_map _ _ zero_im, antiDiag_inv u₀ u₁, block_diag_mul_structure_compatibility_and_submodule_decomposition_3, block_diag_sub_structure_compatibility_and_submodule_decomposition, antiDiag_neg,
      toRows₁_fromRows, toRows₂_fromRows]
  have bounded_height_and_index_main_implication : at_5 (combine_integrals T₀ T₁) = sign_form (at_5 T₀) (at_5 T₁) := by
    simp only [at_5, e2, g_inverse_lipschitz, eventually_property_c_at_top, toRows₂_fromRows, real_cast_bound_at_level, antiDiag_map _ _ ofReal_zero, antiDiag_transpose, block_diag_mul_structure_compatibility_and_submodule_decomposition_3, block_diag_add_structure_compatibility_and_submodule_decomposition, antiDiag_smul]
  rw [combine_tori, pull, vec_mul_block_diag, eventually_property_c_at_top, bounded_height_and_index_main_implication, show real_cast_bound_at_level (map_to_real_x ((digit_weighted_with_piecewise_gamma r).map Int.cast)) = (digit_weighted_with_piecewise_gamma r).map Int.cast by ext; simp [real_cast_bound_at_level, map_to_real_x],
    show map_to_real_x ((digit_weighted_with_piecewise_gamma r).map Int.cast) = (digit_weighted_with_piecewise_gamma r).map Int.cast by ext; simp [map_to_real_x]]
  congr 1
  · refine (split _).trans ?_
    rw [transpose_vandermonde_submatrix, transpose_vandermonde_submatrix]
    congr 2 <;> ext (x | x) j <;> simp [mul_antiDiag_col_split, sign_form, -Fin.natAdd_eq_addNat]
  · ext i j
    rw [← transpose_transpose (sign_form _ _), ← transpose_mul, mul_antiDiag_col_split, transpose_apply, transpose_apply, mul_antiDiag_col_split, mul_antiDiag_col_split]
    simp [sign_form, -Fin.natAdd_eq_addNat]

theorem bounded_denominator_characterization {m n : Type} [Fintype m] [Fintype n] {D : ℕ} {α : Matrix m n ℚ} :
    is_clearable_by_scaling D α ↔ 0 < D ∧ ∃ X, D ≤ X ∧ bounded_rational_matrix_lie_algebra_height_and_submodule X ((D : ℚ) • α) :=
  and_congr_right fun _ => ⟨fun ⟨A, h⟩ => ⟨D + Finset.univ.sup fun p : m × n => (A p.1 p.2).natAbs, Nat.le_add_right _ _, A,
    fun i j => by
      have : (A i j).natAbs ≤ _ := Finset.le_sup (f := fun p : m × n => (A p.1 p.2).natAbs) (Finset.mem_univ (i, j))
      rw [Int.abs_eq_natAbs]; exact_mod_cast this.trans (Nat.le_add_left _ _), h⟩, fun ⟨_, _, A, _, h⟩ => ⟨A, h⟩⟩
theorem scaled_boundedness_componentwise {D X : ℕ} (h : D ≤ X) {a : matrix_over g ℚ} {v : theta_series_lie_algebra.is_product_function g r ℚ} {v' : Matrix (Fin r) (fin_g_coproduct g) ℚ} {S : neighborhood_structure r ℚ} :
    bounded_rational_matrix_lie_algebra_height_and_submodule X ((D : ℚ) • fromBlocks_2 a v v' S 1 1) ↔
      bounded_rational_matrix_lie_algebra_height_and_submodule X ((D : ℚ) • a) ∧ bounded_rational_matrix_lie_algebra_height_and_submodule X ((D : ℚ) • v) ∧ bounded_rational_matrix_lie_algebra_height_and_submodule X ((D : ℚ) • v') ∧ bounded_rational_matrix_lie_algebra_height_and_submodule X ((D : ℚ) • S) := by
  have h1 := pade_approximation_main.bounded_integer_lift_iff_entrywise.1 (((pade_approximation_main.bounded_integer_lift_one (n := Fin r)).smul D).mono ((mul_one D).trans_le h))
  simp only [pade_approximation_main.bounded_integer_lift_iff_entrywise, (g_inverse_lipschitz g r).surjective.forall, Matrix.smul_apply, pade_approximation_main.fromBlocks_decomp] at h1 ⊢
  refine ⟨fun H => ⟨fun i j => H (.inl i) (.inl j), fun i j => H (.inl i) (.inr (.inr j)),
    fun i j => H (.inr (.inl i)) (.inl j), fun i j => H (.inr (.inl i)) (.inr (.inr j))⟩, fun ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ => ?_⟩
  have z : ∃ z : ℤ, |z| ≤ X ∧ (z : ℚ) = (D : ℚ) • (0 : ℚ) := ⟨0, by simp, by simp⟩
  rintro (i | i | i) (j | j | j)
  exacts [a1 i j, z, a2 i j, a3 i j, h1 i j, a_le_t_minus_invR_times_J_with_Q i j, z, z, h1 i j]

end theta_series_lie_algebra.derivation_eval_structure
