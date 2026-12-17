import Proofs.symplectic_block_decomposition

set_option autoImplicit false

noncomputable section
namespace theta_series_lie_algebra.analytic_coordinate_subalgebra
open Matrix Complex matrix_quadratic_form_bounds Module theta_series_lie_algebra.galois_descent_framework
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {R n : Type} [Field R]
def stack_matrix (p : Matrix (fin_g_coproduct g) n R) (q t : Matrix (Fin r) n R) : Matrix (fin_g_coproduct (g + r)) n R :=
  (fromRows p (fromRows q t)).submatrix (g_inverse_lipschitz g r).symm id

omit [Field R] in
theorem stack_matrix_entry (p : Matrix (fin_g_coproduct g) n R) (q t : Matrix (Fin r) n R) (x y) :
    stack_matrix p q t (g_inverse_lipschitz g r x) y = fromRows p (fromRows q t) x y := by simp [stack_matrix]

omit [Field R] in
theorem stack_matrix_injective {A B : Matrix (fin_g_coproduct (g + r)) n R} (h : ∀ x y, A (g_inverse_lipschitz g r x) y = B (g_inverse_lipschitz g r x) y) : A = B := by
  ext i j
  obtain ⟨i, rfl⟩ := (g_inverse_lipschitz g r).surjective i
  exact h i j

omit [Field R] in
theorem stack_matrix_cancel {p p' : Matrix (fin_g_coproduct g) n R} {q t q' t' : Matrix (Fin r) n R} (h : stack_matrix p q t = stack_matrix p' q' t') :
    p = p' ∧ q = q' ∧ t = t' := by
  have k := fun x y => (stack_matrix_entry p q t x y).symm.trans
    ((congrFun (congrFun h (g_inverse_lipschitz g r x)) y).trans (stack_matrix_entry p' q' t' x y))
  exact ⟨Matrix.ext fun x y => k (.inl x) y, Matrix.ext fun x y => k (.inr (.inl x)) y,
    Matrix.ext fun x y => k (.inr (.inr x)) y⟩

theorem stack_matrix_smul (s : R) (p : Matrix (fin_g_coproduct g) n R) (q t : Matrix (Fin r) n R) :
    s • stack_matrix p q t = stack_matrix (s • p) (s • q) (s • t) := stack_matrix_injective fun x y => by
  rw [Matrix.smul_apply, stack_matrix_entry, stack_matrix_entry]
  rcases x with x | x | x <;> rfl

theorem stack_matrix_add (p p' : Matrix (fin_g_coproduct g) n R) (q t q' t' : Matrix (Fin r) n R) :
    stack_matrix p q t + stack_matrix p' q' t' = stack_matrix (p + p') (q + q') (t + t') := stack_matrix_injective fun x y => by
  rw [Matrix.add_apply, stack_matrix_entry, stack_matrix_entry, stack_matrix_entry]
  rcases x with x | x | x <;> rfl

theorem sp_group_action_on_stack (a : matrix_over g R) (v : is_product_function g r R) (v' : Matrix (Fin r) (fin_g_coproduct g) R) (S c d : theta_series_lie_algebra.neighborhood_structure r R)
    (p : Matrix (fin_g_coproduct g) n R) (q t : Matrix (Fin r) n R) :
    fromBlocks_2 a v v' S c d * stack_matrix p q t = stack_matrix (a * p + v * t) (v' * p + (c * q + S * t)) (d * t) := by
  rw [fromBlocks_2, stack_matrix, reindex_apply, submatrix_mul_equiv, fromBlocks_mul_fromRows, fromBlocks_mul_fromRows,
    fromCols_mul_fromRows, fromRows_mul, stack_matrix]
  congr 1
  ext (x | x | x) y <;> simp

theorem jacobi_element_action_on_stack (c : R) (a : matrix_over g R) (v : is_product_function g r R) (S : theta_series_lie_algebra.neighborhood_structure r R) (p : Matrix (fin_g_coproduct g) n R) (q t : Matrix (Fin r) n R) :
    submodule_of_sub c a v S * stack_matrix p q t = stack_matrix (a * p + v * t) (-(vᵀ * J (Fin g) R * p) - c • q + S * t) (c • t) := by
  rw [submodule_of_sub, sp_group_action_on_stack]
  simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.neg_mul, neg_smul, sub_eq_add_neg, add_assoc]

theorem unipotent_element_action_on_stack (γ : matrix_over g R) (b : is_product_function g r R) (c : theta_series_lie_algebra.neighborhood_structure r R) (p : Matrix (fin_g_coproduct g) n R) (q t : Matrix (Fin r) n R) :
    six_zero_instance γ b c * stack_matrix p q t = stack_matrix (γ * p + b * t)
      (-(bᵀ * J (Fin g) R * γ * p) + (q + (c - (2 : R)⁻¹ • (bᵀ * J (Fin g) R * b)) * t)) t := by
  rw [six_zero_instance, sp_group_action_on_stack]
  simp only [Matrix.one_mul, Matrix.neg_mul]

theorem commutator_zero_right (p : is_product_function g r R) : make_tuple p 0 = 0 := map_zero (bilinear_form_from_column g r R p)
theorem zero_left_stack_matrix_and_group_action (p : is_product_function g r R) : make_tuple 0 p = 0 := by simp [make_tuple]

theorem ring_hom_commutes_with_block_matrix_decomposition_3 {S : Type} [Field S] (f : R →+* S) (γ : matrix_over g R) (b : is_product_function g r R) (c : theta_series_lie_algebra.neighborhood_structure r R) :
    (six_zero_instance γ b c).map f = six_zero_instance (γ.map f) (b.map f) (c.map f) := by
  refine matrix_ext_on_blocks fun x y => ?_
  simp only [six_zero_instance, fromBlocks_2, Matrix.map_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  rw [← map_j_ideal f, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul]
  generalize bᵀ * J (Fin g) R * γ = w
  generalize bᵀ * J (Fin g) R * b = w'
  rcases x with x | x | x <;> rcases y with y | y | y <;> simp [one_apply, apply_ite f, map_ofNat]

theorem symplectic_map_ring_hom {S : Type} [Field S] (f : R →+* S) {γ : matrix_over g R} (h : γ ∈ symplecticGroup (Fin g) R) :
    γ.map f ∈ symplecticGroup (Fin g) S := by
  rw [SymplecticGroup.mem_iff] at h ⊢
  rw [← map_j_ideal f, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, h]
end

theorem castAdd_ne_natAdd_stack_matrix_and_group_action (i : Fin g) (j : Fin r) : Fin.castAdd r i ≠ Fin.natAdd g j := fun h => by
  have := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at this
  omega

theorem symm_T_submatrix_block_decomp {T : triplet_structure (g + r)} (h : T.IsSymm) :
    (extract_row_from_torus T).submatrix id (Fin.castAdd r) = stack_matrix (extract_row_from_torus (delta_i T)) (twist_unit T)ᵀ 0 := stack_matrix_injective fun x y => by
  rw [stack_matrix_entry]
  rcases x with (x | x) | x | x <;> simp [extract_row_from_torus, g_inverse_lipschitz, delta_i, twist_unit, one_apply, h.apply, (castAdd_ne_natAdd_stack_matrix_and_group_action _ _).symm]

theorem submatrix_id_natAdd_g_block_decomp (T : triplet_structure (g + r)) : (extract_row_from_torus T).submatrix id (Fin.natAdd g) =
    stack_matrix (fromRows (twist_unit T) 0) (T.submatrix (Fin.natAdd g) (Fin.natAdd g)) 1 := stack_matrix_injective fun x y => by
  rw [stack_matrix_entry]
  rcases x with (x | x) | x | x <;> simp [extract_row_from_torus, g_inverse_lipschitz, twist_unit, one_apply, castAdd_ne_natAdd_stack_matrix_and_group_action]

theorem low_matrix_is_zero_block (R : Type) [Field R] : (Matrix.of fun a j => low R g j a) = stack_matrix (0 : is_product_function g r R) 1 0 :=
  stack_matrix_injective fun x y => by
    rw [stack_matrix_entry]
    rcases x with (x | x) | x | x <;> simp [low, g_inverse_lipschitz, Pi.single_apply, one_apply, castAdd_ne_natAdd_stack_matrix_and_group_action]

theorem conjugate_preserves_block_matrix {n : Type} (p : Matrix (fin_g_coproduct g) n ℂ) (q t : Matrix (Fin r) n ℂ) :
    matrix_conjugate (stack_matrix p q t) = stack_matrix (matrix_conjugate p) (matrix_conjugate q) (matrix_conjugate t) := stack_matrix_injective fun x y => by
  rw [matrix_conjugate, Matrix.map_apply, stack_matrix_entry, stack_matrix_entry]
  rcases x with x | x | x <;> rfl

theorem conjugate_fixes_real_matrix {m n : Type} (A : Matrix m n ℝ) : matrix_conjugate (real_cast_bound_at_level A) = real_cast_bound_at_level A := by ext; simp [matrix_conjugate, real_cast_bound_at_level]

theorem decomposition_stack_matrix_and_group_action {T : triplet_structure (g + r)} (h : T ∈ extended_siegel_domain g r) : twist_unit T = real_cast_bound_at_level (abs_ev T).toRows₁ - delta_i T * real_cast_bound_at_level (abs_ev T).toRows₂ := by
  have k := mul_nonsing_inv_cancel_left ((delta_i T).map im) ((twist_unit T).map im)
    ((isUnit_iff_isUnit_det _).1 (show ((delta_i T).map im).PosDef from h.2.2).isUnit)
  rw [abs_ev, toRows₁_fromRows, toRows₂_fromRows]
  generalize ((delta_i T).map im)⁻¹ * (twist_unit T).map im = V at k
  ext a b
  have := congrFun (congrFun k a) b
  apply Complex.ext
  · simp [real_cast_bound_at_level, Matrix.mul_apply]
  · simpa [real_cast_bound_at_level, Matrix.mul_apply] using this.symm

theorem row_extension_split (v : is_product_function g r ℝ) : real_cast_bound_at_level v = fromRows (real_cast_bound_at_level v.toRows₁) (real_cast_bound_at_level v.toRows₂) := by
  ext (i | i) j <;> rfl

theorem transpose_J_fromRows_identity {n k : Type} (p q : Matrix (Fin g) n ℂ) (x y : Matrix (Fin g) k ℂ) :
    (fromRows p q)ᵀ * J (Fin g) ℂ * fromRows x y = qᵀ * x - pᵀ * y := by
  simp only [transpose_fromRows, J, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp [sub_eq_add_neg]

theorem transpose_J_identity {T : triplet_structure (g + r)} (h : T ∈ extended_siegel_domain g r) : (real_cast_bound_at_level (abs_ev T))ᵀ * J (Fin g) ℂ * extract_row_from_torus (delta_i T) = -(twist_unit T)ᵀ := by
  rw [decomposition_stack_matrix_and_group_action h, row_extension_split (abs_ev T), extract_row_from_torus, transpose_J_fromRows_identity, transpose_sub, transpose_mul, (show (delta_i T).IsSymm from h.2.1).eq,
    Matrix.mul_one, neg_sub]

def U (T : triplet_structure (g + r)) : matrix_over (g + r) ℂ := six_zero_instance 1 (real_cast_bound_at_level (abs_ev T)) (at_5 T)
def congruence_vanishing_with_moment_data (T : triplet_structure (g + r)) : matrix_over (g + r) ℂ := submodule_of_sub I (real_cast_bound_at_level (cast_to_complex (delta_i T))) (I • real_cast_bound_at_level (abs_ev T) - real_cast_bound_at_level (cast_to_complex (delta_i T) * abs_ev T))
  ((2 * I) • at_5 T - (2 : ℂ)⁻¹ • real_cast_bound_at_level (make_tuple (abs_ev T) (cast_to_complex (delta_i T) * abs_ev T)))

def eisenstein_lambert_series (T : triplet_structure (g + r)) : matrix_over (g + r) ℂ := submodule_of_sub I (real_cast_bound_at_level (cast_to_complex (delta_i T))) 0 0

theorem mul_block_matrix {n : Type} (T : triplet_structure (g + r)) (p : Matrix (fin_g_coproduct g) n ℂ) (q t : Matrix (Fin r) n ℂ) :
    eisenstein_lambert_series T * stack_matrix p q t = stack_matrix (real_cast_bound_at_level (cast_to_complex (delta_i T)) * p) (-I • q) (I • t) := by
  rw [eisenstein_lambert_series, jacobi_element_action_on_stack]
  simp

theorem U_mul_block_matrix {n : Type} (T : triplet_structure (g + r)) (p : Matrix (fin_g_coproduct g) n ℂ) (q : Matrix (Fin r) n ℂ) :
    U T * stack_matrix p q 0 = stack_matrix p (q - (real_cast_bound_at_level (abs_ev T))ᵀ * J (Fin g) ℂ * p) 0 := by
  rw [U, unipotent_element_action_on_stack]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, add_zero, neg_add_eq_sub]

theorem U_mul_specific_block_equals_submatrix {T : triplet_structure (g + r)} (h : T ∈ extended_siegel_domain g r) :
    U T * stack_matrix (-(extract_row_from_torus (delta_i T) * real_cast_bound_at_level (abs_ev T).toRows₂) : is_product_function g r ℂ) 0 (1 : theta_series_lie_algebra.neighborhood_structure r ℂ) =
      (extract_row_from_torus T).submatrix id (Fin.natAdd g) := by
  rw [submatrix_id_natAdd_g_block_decomp]
  refine (unipotent_element_action_on_stack 1 (real_cast_bound_at_level (abs_ev T)) (at_5 T) _ 0 1).trans ?_
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg, neg_neg, zero_add, ← Matrix.mul_assoc, transpose_J_identity h]
  congr 1
  · rw [decomposition_stack_matrix_and_group_action h, row_extension_split (abs_ev T), extract_row_from_torus, fromRows_mul]
    ext (i | i) j <;> simp [neg_add_eq_sub]
  · rw [at_5, decomposition_stack_matrix_and_group_action h, row_extension_split (abs_ev T), transpose_J_fromRows_identity]
    simp only [transpose_sub, transpose_mul, (show (delta_i T).IsSymm from h.2.1).eq, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.neg_mul, Matrix.mul_assoc]
    module

theorem U_mul_equals_mul_U (l1 : inverse_sq_list) (double_poly_map : symplectic_embedding_axioms) {T : triplet_structure (g + r)} (h : T ∈ extended_siegel_domain g r) :
    U T * eisenstein_lambert_series T = congruence_vanishing_with_moment_data T * U T := by
  refine (((double_poly_map g r).1 ℂ).2.2 1 (one_mem _) _ _).2.2 I (real_cast_bound_at_level (cast_to_complex (delta_i T))) 0 0
    (antisymmetric_map ofRealHom ((l1 g).1 (delta_i T) h.2).2.1) |>.trans ?_
  refine congrArg (· * U T) (block_matrix_congruence (by simp) ?_ ?_)
  · simp only [complexify_preserves_matrix_mul, Matrix.one_mul, inv_one, Matrix.mul_one]
    abel
  · simp only [complexify_preserves_matrix_mul, map_additive_real, Matrix.one_mul, inv_one, Matrix.mul_one, commutator_zero_right]
    abel

theorem torus_element_satisfies_condition (l1 : inverse_sq_list) (double_poly_map : symplectic_embedding_axioms) {T : triplet_structure (g + r)} (h : T ∈ extended_siegel_domain g r) : almost_complex_structure_condition T (congruence_vanishing_with_moment_data T) := by
  have lift_ring_hom_2 : real_cast_bound_at_level (cast_to_complex (delta_i T)) * extract_row_from_torus (delta_i T) = I • extract_row_from_torus (delta_i T) := (((l1 g).1 (delta_i T) h.2).2.2.2.2 _).2 rfl
  have span_covers_top : ∀ {n : Type} (μ : ℂ) (X : Matrix (fin_g_coproduct (g + r)) n ℂ), eisenstein_lambert_series T * X = μ • X →
      congruence_vanishing_with_moment_data T * (U T * X) = μ • (U T * X) := fun μ X e => by
    rw [← Matrix.mul_assoc, ← U_mul_equals_mul_U l1 double_poly_map h, Matrix.mul_assoc, e, Matrix.mul_smul]
  have e1 := span_covers_top I (stack_matrix (extract_row_from_torus (delta_i T)) 0 0) (by rw [mul_block_matrix, stack_matrix_smul]; simp [lift_ring_hom_2])
  have e2 := span_covers_top I (stack_matrix (-(extract_row_from_torus (delta_i T) * real_cast_bound_at_level (abs_ev T).toRows₂) : is_product_function g r ℂ) 0 (1 : theta_series_lie_algebra.neighborhood_structure r ℂ)) (by
    rw [mul_block_matrix, stack_matrix_smul]
    simp [← Matrix.mul_assoc, lift_ring_hom_2])
  have g_inverse_lipschitz := span_covers_top (-I) (stack_matrix (matrix_conjugate (extract_row_from_torus (delta_i T))) 0 0) (by
    have := congrArg matrix_conjugate lift_ring_hom_2
    rw [conj_map_sylvester, conjugate_fixes_real_matrix, conjugate_smul_complex, conj_I] at this
    rw [mul_block_matrix, stack_matrix_smul]
    simp [this])
  have eventually_property_c_at_top := span_covers_top (-I) (stack_matrix (0 : is_product_function g r ℂ) 1 0) (by rw [mul_block_matrix, stack_matrix_smul]; simp)
  have k := congrArg matrix_conjugate (transpose_J_identity h)
  rw [conj_map_sylvester, conj_map_sylvester, show matrix_conjugate (real_cast_bound_at_level (abs_ev T))ᵀ = (real_cast_bound_at_level (abs_ev T))ᵀ from conjugate_fixes_real_matrix (abs_ev T)ᵀ,
    show matrix_conjugate (J (Fin g) ℂ) = J (Fin g) ℂ from map_j_ideal _] at k
  rw [U_mul_block_matrix, transpose_J_identity h, zero_sub, neg_neg, ← symm_T_submatrix_block_decomp h.1] at e1
  rw [U_mul_specific_block_equals_submatrix h] at e2
  rw [U_mul_block_matrix, k, show 0 - matrix_conjugate (-(twist_unit T)ᵀ) = matrix_conjugate (twist_unit T)ᵀ by ext; simp [matrix_conjugate], ← trivial_power, ← conjugate_preserves_block_matrix, ← symm_T_submatrix_block_decomp h.1] at g_inverse_lipschitz
  rw [U_mul_block_matrix, Matrix.mul_zero, sub_zero, ← low_matrix_is_zero_block] at eventually_property_c_at_top
  refine ⟨?_, fun i => funext fun a => congrFun (congrFun g_inverse_lipschitz a) i, fun j => funext fun a => congrFun (congrFun eventually_property_c_at_top a) j⟩
  ext a b
  induction b using Fin.addCases with
  | left b => exact congrFun (congrFun e1 a) b
  | right b => exact congrFun (congrFun e2 a) b

def seminorm_structure (T : triplet_structure (g + r)) : Matrix (fin_g_coproduct (g + r)) (Fin (g + r)) ℂ := Matrix.of fun a =>
  Fin.addCases (fun i => star (extract_row_from_torus T a (Fin.castAdd r i))) fun j => low ℂ g j a

theorem full_matrix_from_cols (T : triplet_structure (g + r)) : lifted_char_poly_eval T = fromCols (extract_row_from_torus T) (seminorm_structure T) := rfl

theorem torus_condition_iff_block_eq (T : triplet_structure (g + r)) (A : matrix_over (g + r) ℂ) :
    almost_complex_structure_condition T A ↔ A * extract_row_from_torus T = I • extract_row_from_torus T ∧ A * seminorm_structure T = -I • seminorm_structure T := by
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ⟨fun i => funext fun a => ?_, fun j => funext fun a => ?_⟩⟩
  · ext a b
    induction b using Fin.addCases with
    | left b =>
      simp only [seminorm_structure, Matrix.mul_apply, Matrix.smul_apply, of_apply, Fin.addCases_left]
      exact congrFun (h.1 b) a
    | right b =>
      simp only [seminorm_structure, Matrix.mul_apply, Matrix.smul_apply, of_apply, Fin.addCases_right]
      exact congrFun (h.2 b) a
  · have := congrFun (congrFun h a) (Fin.castAdd r i)
    simp only [seminorm_structure, Matrix.mul_apply, Matrix.smul_apply, of_apply, Fin.addCases_left] at this
    exact this
  · have := congrFun (congrFun h a) (Fin.natAdd g j)
    simp only [seminorm_structure, Matrix.mul_apply, Matrix.smul_apply, of_apply, Fin.addCases_right] at this
    exact this

theorem torus_condition_implies_det_nonzero {T : triplet_structure (g + r)} {A : matrix_over (g + r) ℂ} (h : almost_complex_structure_condition T A) : (lifted_char_poly_eval T).det ≠ 0 := by
  obtain ⟨h1, h2⟩ := (torus_condition_iff_block_eq T A).1 h
  intro h0
  obtain ⟨x, x0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  rw [full_matrix_from_cols, fromCols_mulVec] at hx
  have k := congrArg (A *ᵥ ·) hx
  simp only [mulVec_add, mulVec_mulVec, h1, h2, Matrix.smul_mulVec, mulVec_zero] at k
  have matrix_right_inverse : extract_row_from_torus T *ᵥ (x ∘ Sum.inl) = 0 :=
    of_stab (t := 2 * I) (by simp) (by linear_combination (norm := module) k + I • hx)
  rw [matrix_right_inverse, zero_add] at hx
  have matrix_left_inverse : ∀ i, x (.inr (Fin.castAdd r i)) = 0 := fun i => by
    simpa [seminorm_structure, mulVec, dotProduct, Fin.sum_univ_add, extract_row_from_torus, low, one_apply, apply_ite (starRingEnd ℂ)] using
      congrFun hx (.inr (Fin.castAdd r i))
  apply x0
  funext a
  rcases a with a | a
  · simpa [extract_row_from_torus, fromRows_mulVec] using congrFun matrix_right_inverse (.inr a)
  · induction a using Fin.addCases with
    | left i => exact matrix_left_inverse i
    | right j =>
      simpa [seminorm_structure, mulVec, dotProduct, Fin.sum_univ_add, matrix_left_inverse, low, Pi.single_apply] using
        congrFun hx (.inl (Fin.natAdd g j))

theorem weight_condition_iff {T : triplet_structure (g + r)} (d : (lifted_char_poly_eval T).det ≠ 0) (A : matrix_over (g + r) ℂ) : almost_complex_structure_condition T A ↔ A = to_onnf_abbrev T := by
  have e : A * lifted_char_poly_eval T = lifted_char_poly_eval T * (fromBlocks (I • 1) 0 0 (-I • 1) : matrix_over (g + r) ℂ) ↔ almost_complex_structure_condition T A := by
    rw [torus_condition_iff_block_eq, full_matrix_from_cols, mul_fromCols, fromCols_mul_fromBlocks, fromCols_ext_iff]
    simp
  rw [← e, to_onnf_abbrev]
  exact ⟨fun h => by rw [← h, mul_nonsing_inv_cancel_right _ _ d.isUnit],
    fun h => by rw [h, nonsing_inv_mul_cancel_right _ _ d.isUnit]⟩

theorem canonical_solution_eigenvalue {T : triplet_structure (g + r)} (d : (lifted_char_poly_eval T).det ≠ 0) : tau_matrix T * to_onnf_abbrev T = -I • tau_matrix T := by
  have : tau_matrix T * lifted_char_poly_eval T * (fromBlocks (I • 1) 0 0 (-I • 1) : matrix_over (g + r) ℂ) = -I • (tau_matrix T * lifted_char_poly_eval T) := by
    rw [full_matrix_from_cols, mul_fromCols, matrix_product_nilpotent, fromCols_mul_fromBlocks]
    ext i (j | j) <;> simp
  rw [to_onnf_abbrev, ← Matrix.mul_assoc, ← Matrix.mul_assoc, this, Matrix.smul_mul, mul_nonsing_inv_cancel_right _ _ d.isUnit]

theorem main_inductive_step_property {G : ℕ} (T T' : triplet_structure G) : tau_matrix T' * extract_row_from_torus T = T - T' := by
  simp [tau_matrix, extract_row_from_torus, fromCols_mul_fromRows, sub_eq_add_neg]

theorem inj_on {T T' : triplet_structure (g + r)} (d : (lifted_char_poly_eval T).det ≠ 0) (d' : (lifted_char_poly_eval T').det ≠ 0) (e : to_onnf_abbrev T = to_onnf_abbrev T') : T = T' := by
  have h := Matrix.mul_assoc (tau_matrix T') (to_onnf_abbrev T') (extract_row_from_torus T)
  rw [canonical_solution_eigenvalue d', ← e, ((torus_condition_iff_block_eq T _).1 ((weight_condition_iff d _).2 rfl)).1, Matrix.smul_mul, Matrix.mul_smul, main_inductive_step_property] at h
  exact sub_eq_zero.1 (of_stab (t := 2 * I) (by simp) (by linear_combination (norm := module) -h))

theorem integral_closed_mul {α β : matrix_over (g + r) ℚ} (h : stabilizes_low_vectors α) (k : stabilizes_low_vectors β) : stabilizes_low_vectors (α * β) :=
  ⟨mul_mem h.1 k.1, fun j => by rw [← mulVec_mulVec, k.2, h.2]⟩

theorem main_existence_result_stack_matrix_and_group_action (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) (double_poly_map : symplectic_embedding_axioms) (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) : complex_conjugation_axioms := by
  intro g r
  have A : ∀ T ∈ extended_siegel_domain g r, (lifted_char_poly_eval T).det ≠ 0 ∧ to_onnf_abbrev T = congruence_vanishing_with_moment_data T := fun T h =>
    ⟨torus_condition_implies_det_nonzero (torus_element_satisfies_condition l1 double_poly_map h), ((weight_condition_iff (torus_condition_implies_det_nonzero (torus_element_satisfies_condition l1 double_poly_map h)) _).1 (torus_element_satisfies_condition l1 double_poly_map h)).symm⟩
  have B : ∀ T ∈ extended_siegel_domain g r, ∀ α, stabilizes_low_vectors α → mobius_transform_matrix_quadratic_form_bounds α T ∈ extended_siegel_domain g r ∧ to_onnf_abbrev (mobius_transform_matrix_quadratic_form_bounds α T) = theta_series_lie_algebra.toC α * to_onnf_abbrev T * (theta_series_lie_algebra.toC α)⁻¹ := by
    intro T h α hα
    obtain ⟨γ, hγ, b, c, hc, rfl⟩ := (((double_poly_map g r).1 ℚ).1 α).1 hα
    obtain ⟨t1, t2, -⟩ := (ad_J_is_idempotent_cubed g r).1 T h
    have sum_bounded_by_next_growth := ((ad_J_is_idempotent_cubed g r).2.1 (delta_i T) h.2 (abs_ev T) (at_5 T) t2).2.2.2.2 γ hγ b c hc
    rw [t1] at sum_bounded_by_next_growth
    obtain ⟨s1, s2, -⟩ := ((choice_q_H_pi_bound g).2.2.2 γ hγ).2 (delta_i T) h.2
    have bs : (make_tuple (map_to_real_x b) (toR γ * abs_ev T)).IsSymm := by
      simp only [make_tuple, Matrix.IsSymm, transpose_sub, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul,
        Matrix.mul_neg, Matrix.mul_assoc]
      abel
    obtain ⟨u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, u4, -⟩ := (ad_J_is_idempotent_cubed g r).2.1 _ s1 (toR γ * abs_ev T + map_to_real_x b) _
      (t2.add (((hc.map (Rat.cast : ℚ → ℝ)).add (bs.smul (2 : ℝ)⁻¹)).map ofReal))
    have cone_u_mem : mobius_transform_matrix_quadratic_form_bounds (six_zero_instance γ b c) T ∈ extended_siegel_domain g r := sum_bounded_by_next_growth ▸ u1
    have h_snd_unpair : delta_i (mobius_transform_matrix_quadratic_form_bounds (six_zero_instance γ b c) T) = mobius_transform_matrix_quadratic_form_bounds γ (delta_i T) := sum_bounded_by_next_growth ▸ double_submodule_via_product
    have psi_beta_transform : abs_ev (mobius_transform_matrix_quadratic_form_bounds (six_zero_instance γ b c) T) = toR γ * abs_ev T + map_to_real_x b := sum_bounded_by_next_growth ▸ triple_product_of_t_minus_one_is_zero
    have d_tau_bound_additive : at_5 (mobius_transform_matrix_quadratic_form_bounds (six_zero_instance γ b c) T) = at_5 T + real_cast_bound_at_level (map_to_real_x c + (2 : ℝ)⁻¹ • make_tuple (map_to_real_x b) (toR γ * abs_ev T)) := sum_bounded_by_next_growth ▸ u4
    have hd := SymplecticGroup.symplectic_det (symplectic_map_ring_hom (Rat.castHom ℂ) hα.1)
    have hγ' : real_cast_bound_at_level (toR γ) ∈ symplecticGroup (Fin g) ℂ := symplectic_map_ring_hom (Rat.castHom ℂ) hγ
    have eα : theta_series_lie_algebra.toC (six_zero_instance γ b c) = six_zero_instance (real_cast_bound_at_level (toR γ)) (real_cast_bound_at_level (map_to_real_x b)) (real_cast_bound_at_level (map_to_real_x c)) := ring_hom_commutes_with_block_matrix_decomposition_3 (Rat.castHom ℂ) γ b c
    generalize mobius_transform_matrix_quadratic_form_bounds (six_zero_instance γ b c) T = T' at *
    obtain ⟨g_at_base, -, gl_int_to_matrix_R⟩ := (double_poly_map g r).1 ℂ
    have matrix_right_inverse : theta_series_lie_algebra.toC (six_zero_instance γ b c) * U T = U T' * six_zero_instance (real_cast_bound_at_level (toR γ)) (0 : is_product_function g r ℂ) 0 := by
      rw [eα, U, U, (gl_int_to_matrix_R _ hγ' _ _).2.1, (gl_int_to_matrix_R 1 (one_mem _) _ _).2.1, psi_beta_transform, d_tau_bound_additive, ← complexify_preserves_matrix_mul, ← map_additive_real]
      simp only [Matrix.mul_one, Matrix.one_mul, commutator_zero_right, smul_zero, add_zero]
      generalize make_tuple (map_to_real_x b) (toR γ * abs_ev T) = β
      generalize toR γ * abs_ev T = w
      congr 1 <;> ext <;> simp [real_cast_bound_at_level] <;> ring
    have matrix_left_inverse : six_zero_instance (real_cast_bound_at_level (toR γ)) (0 : is_product_function g r ℂ) 0 * eisenstein_lambert_series T = eisenstein_lambert_series T' * six_zero_instance (real_cast_bound_at_level (toR γ)) (0 : is_product_function g r ℂ) 0 := by
      rw [eisenstein_lambert_series, eisenstein_lambert_series, (gl_int_to_matrix_R _ hγ' _ _).2.2 I (real_cast_bound_at_level (cast_to_complex (delta_i T))) 0 0 (antisymmetric_map ofRealHom ((l1 g).1 (delta_i T) h.2).2.1), h_snd_unpair, s2, complexify_preserves_matrix_mul,
        complexify_preserves_matrix_mul, inv_eq_right_inv (B := real_cast_bound_at_level (toR γ)⁻¹) (by
          rw [← complexify_preserves_matrix_mul, mul_nonsing_inv _ (show IsUnit (toR γ).det from
            SymplecticGroup.symplectic_det (symplectic_map_ring_hom (Rat.castHom ℝ) hγ))]
          exact Matrix.map_one _ ofReal_zero ofReal_one)]
      simp [commutator_zero_right]
    have unit_shift_lemma : IsUnit (U T).det := SymplecticGroup.symplectic_det ((g_at_base _).2 ⟨1, one_mem _, _, _, t2, rfl⟩).1
    have pair_four_eq_neg_2 : congruence_vanishing_with_moment_data T' * theta_series_lie_algebra.toC (six_zero_instance γ b c) * U T = theta_series_lie_algebra.toC (six_zero_instance γ b c) * congruence_vanishing_with_moment_data T * U T := by
      rw [mul_assoc, matrix_right_inverse, ← mul_assoc, ← U_mul_equals_mul_U l1 double_poly_map cone_u_mem, mul_assoc, ← matrix_left_inverse, ← mul_assoc, ← matrix_right_inverse, mul_assoc, U_mul_equals_mul_U l1 double_poly_map h,
        mul_assoc]
    have K_difference_in_span := congrArg (· * (U T)⁻¹) pair_four_eq_neg_2
    simp only [mul_nonsing_inv_cancel_right _ _ unit_shift_lemma] at K_difference_in_span
    refine ⟨cone_u_mem, ?_⟩
    rw [(A T h).2, (A T' cone_u_mem).2, ← K_difference_in_span]
    exact (mul_nonsing_inv_cancel_right _ _ hd).symm
  refine fun T h => ⟨(A T h).1, weight_condition_iff (A T h).1, (A T h).2, fun α hα =>
    ⟨(B T h α hα).1, (B T h α hα).2, fun β hβ => ?_⟩⟩
  refine inj_on (A _ (B T h _ (integral_closed_mul hβ hα)).1).1 (A _ (B _ (B T h α hα).1 β hβ).1).1 ?_
  rw [(B T h _ (integral_closed_mul hβ hα)).2, (B _ (B T h α hα).1 β hβ).2, (B T h α hα).2, toC_mul_real_matrices, Matrix.mul_inv_rev]
  simp only [mul_assoc]

end theta_series_lie_algebra.analytic_coordinate_subalgebra
