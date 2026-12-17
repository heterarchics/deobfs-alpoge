import Mathlib
import Proofs.holomorphic_domain_equivalence
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation
open Matrix Complex
open W hiding exists_good_decomposition_basis_existence_decomposition all_decomposable bounded_element_approximation parametric_transfer_property bounded_element_norm_inequality step_5_property morphism_data_spectral_diophantine_framework existence_of_galois_span_family dimension_bound_statement linear_independence_span_bound transfer_property_matrix_determinant_diophantine_approximation extension_rank_statement main_hypothesis_bundle_patching_and_fixed_points algebraic_closure derivation_galois_valuation_integrality projections_sum_norm_bound norm_lower_bound_polynomial_coefficients jet_extension_local
open matrix_entrywise_analytic_complex_structure_analytic_matrices (shift_le_out integer_cast_bound_at_level uniformly_expressible_family inner_product_of_Z_up proj_second_component)

open Metric

def quadratic_form_eval_matrix_determinant_diophantine_approximation_2 {m : ℕ} (Q : sq_matrix m ℝ) (v : Fin m → ℝ) : ℝ := v ⬝ᵥ Q *ᵥ v
def int_to_real_vector {m : ℕ} (a : Fin m → ℤ) : Fin m → ℝ := fun k => (a k : ℝ)
def matrix_column {m : ℕ} (P : sq_matrix m ℤ) (i : Fin m) : Fin m → ℤ := fun k => P k i
def matrix_map_to_real {m : ℕ} (P : sq_matrix m ℤ) : sq_matrix m ℝ := P.map (Int.cast : ℤ → ℝ)

theorem matrix_vec_mul_commutes_with_cast_matrix_determinant_diophantine_approximation {m : ℕ} (P : sq_matrix m ℤ) (a : Fin m → ℤ) :
    int_to_real_vector (P *ᵥ a) = matrix_map_to_real P *ᵥ int_to_real_vector a := by
  ext k
  simp [int_to_real_vector, matrix_map_to_real, Matrix.mulVec, dotProduct]

theorem quadratic_form_change_of_basis_matrix_determinant_diophantine_approximation {m : ℕ} (Q A : sq_matrix m ℝ) (v : Fin m → ℝ) :
    quadratic_form_eval_matrix_determinant_diophantine_approximation_2 (Aᵀ * Q * A) v = quadratic_form_eval_matrix_determinant_diophantine_approximation_2 Q (A *ᵥ v) := by
  simp only [quadratic_form_eval_matrix_determinant_diophantine_approximation_2, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

theorem matrix_mul_column_decomposition {m : ℕ} (A B : sq_matrix m ℤ) (j : Fin m) : matrix_column (A * B) j = A *ᵥ matrix_column B j := by
  ext k
  simp [matrix_column, Matrix.mul_apply, Matrix.mulVec, dotProduct]

theorem det_is_unit_for_special_matrix {m : ℕ} (P : gl_int m) : IsUnit P.1.det := (Matrix.isUnit_iff_isUnit_det _).mp P.isUnit

theorem det_commutes_with_cast {m : ℕ} (P : sq_matrix m ℤ) : (matrix_map_to_real P).det = ((P.det : ℤ) : ℝ) := by
  have h := (Int.castRingHom ℝ).map_det P
  simpa [matrix_map_to_real] using h.symm

theorem det_squared_is_one {m : ℕ} (P : gl_int m) : (matrix_map_to_real P.1).det ^ 2 = 1 := by
  rw [det_commutes_with_cast]
  rcases Int.isUnit_iff.mp (det_is_unit_for_special_matrix P) with h1 | h1 <;> simp [h1]

theorem det_expansion_first_row_zero {m : ℕ} {R : Type} [CommRing R] (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    (h : ∀ i : Fin m, M i.succ 0 = 0) : M.det = M 0 0 * (M.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp [h]

theorem quadratic_form_eval_matrix_determinant_diophantine_approximation_3 {m : ℕ} (Q : sq_matrix m ℝ) : quadratic_form_eval_matrix_determinant_diophantine_approximation_2 Q = fun v => ∑ i, v i * ∑ j, Q i j * v j := by
  funext v
  simp [quadratic_form_eval_matrix_determinant_diophantine_approximation_2, dotProduct, Matrix.mulVec]

theorem posdef_lower_bound_matrix_determinant_diophantine_approximation {m : ℕ} (Q : sq_matrix m ℝ) (hQ : Q.PosDef) :
    ∃ c > 0, ∀ v : Fin m → ℝ, c * ‖v‖ ^ 2 ≤ quadratic_form_eval_matrix_determinant_diophantine_approximation_2 Q v := by
  rcases isEmpty_or_nonempty (Fin m) with hm | hm
  · refine ⟨1, one_pos, fun v => ?_⟩
    have : v = 0 := Subsingleton.elim _ _
    simp [this, quadratic_form_eval_matrix_determinant_diophantine_approximation_2]
  · have hcont : Continuous (quadratic_form_eval_matrix_determinant_diophantine_approximation_2 Q) := by
      rw [quadratic_form_eval_matrix_determinant_diophantine_approximation_3]
      fun_prop
    have hsne : (sphere (0 : Fin m → ℝ) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
    obtain ⟨u, hu, exists_orthogonal_nilpotent_element⟩ := (isCompact_sphere (0 : Fin m → ℝ) 1).exists_isMinOn hsne hcont.continuousOn
    have hu0 : u ≠ 0 := by
      intro h
      rw [h] at hu
      simp at hu
    have hpos : 0 < quadratic_form_eval_matrix_determinant_diophantine_approximation_2 Q u := by
      have := hQ.dotProduct_mulVec_pos hu0
      simpa [quadratic_form_eval_matrix_determinant_diophantine_approximation_2] using this
    refine ⟨quadratic_form_eval_matrix_determinant_diophantine_approximation_2 Q u, hpos, fun v => ?_⟩
    rcases eq_or_ne v 0 with rfl | boolean_component_weight
    · simp [quadratic_form_eval_matrix_determinant_diophantine_approximation_2]
    · have hn : 0 < ‖v‖ := norm_pos_iff.mpr boolean_component_weight
      set w := ‖v‖⁻¹ • v with h_w_def
      have hw : w ∈ sphere (0 : Fin m → ℝ) 1 := by
        simp [w, norm_smul, hn.ne']
      have h1 : quadratic_form_eval_matrix_determinant_diophantine_approximation_2 Q u ≤ quadratic_form_eval_matrix_determinant_diophantine_approximation_2 Q w := exists_orthogonal_nilpotent_element hw
      have hvw : v = ‖v‖ • w := by simp [w, smul_smul, hn.ne']
      have h2 : quadratic_form_eval_matrix_determinant_diophantine_approximation_2 Q v = ‖v‖ ^ 2 * quadratic_form_eval_matrix_determinant_diophantine_approximation_2 Q w := by
        conv_lhs => rw [hvw]
        simp only [quadratic_form_eval_matrix_determinant_diophantine_approximation_2, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        ring
      rw [h2]
      nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖v‖)]

theorem posdef_sublevel_set_finite {m : ℕ} (Q : sq_matrix m ℝ) (hQ : Q.PosDef) (R : ℝ) :
    {a : Fin m → ℤ | quadratic_form_eval_matrix_determinant_diophantine_approximation_2 Q (int_to_real_vector a) ≤ R}.Finite := by
  obtain ⟨c, hc, co_intertwining⟩ := posdef_lower_bound_matrix_determinant_diophantine_approximation Q hQ
  obtain ⟨N, hN⟩ := exists_nat_ge (Real.sqrt (|R| / c))
  apply (Set.finite_Icc (fun _ : Fin m => -(N : ℤ)) (fun _ => (N : ℤ))).subset
  intro a ha
  have ha' : quadratic_form_eval_matrix_determinant_diophantine_approximation_2 Q (int_to_real_vector a) ≤ R := ha
  have hn : ‖int_to_real_vector a‖ ≤ N := by
    have h1 : c * ‖int_to_real_vector a‖ ^ 2 ≤ |R| := (co_intertwining _).trans (ha'.trans (le_abs_self R))
    have h2 : ‖int_to_real_vector a‖ ^ 2 ≤ |R| / c := by
      rw [le_div_iff₀ hc]
      linarith
    have h3 : ‖int_to_real_vector a‖ ≤ Real.sqrt (|R| / c) := Real.le_sqrt_of_sq_le h2
    linarith
  have hk : ∀ k, |(a k : ℝ)| ≤ N := fun k => by
    have := (norm_le_pi_norm (int_to_real_vector a) k).trans hn
    simpa [int_to_real_vector, Real.norm_eq_abs] using this
  rw [Set.mem_Icc]
  refine ⟨fun k => ?_, fun k => ?_⟩
  · have := (abs_le.mp (hk k)).1
    exact_mod_cast this
  · have := (abs_le.mp (hk k)).2
    exact_mod_cast this

theorem posdef_minimizer_exists {m : ℕ} (Q : sq_matrix (m + 1) ℝ) (hQ : Q.PosDef) : ∃ P₀ : gl_int (m + 1), ∀ P : gl_int (m + 1), ∀ i,
    quadratic_form_eval_matrix_determinant_diophantine_approximation_2 Q (int_to_real_vector (matrix_column P₀.1 0)) ≤ quadratic_form_eval_matrix_determinant_diophantine_approximation_2 Q (int_to_real_vector (matrix_column P.1 i)) := by
  let f : (Fin (m + 1) → ℤ) → ℝ := fun a => quadratic_form_eval_matrix_determinant_diophantine_approximation_2 Q (int_to_real_vector a)
  let R := f (matrix_column (1 : gl_int (m + 1)).1 0)
  let T : Set (Fin (m + 1) → ℤ) := {a | f a ≤ R} ∩ {a | ∃ P : gl_int (m + 1), ∃ i, matrix_column P.1 i = a}
  have hT : T.Finite := (posdef_sublevel_set_finite Q hQ R).subset Set.inter_subset_left
  have kernel_nonzero : T.Nonempty := ⟨matrix_column (1 : gl_int (m + 1)).1 0, show f _ ≤ R from le_refl _, 1, 0, rfl⟩
  obtain ⟨a, ⟨h_ceil_bound_3, P₁, i₁, hP₁⟩, exists_orthogonal_nilpotent_element⟩ := Set.exists_min_image T f hT kernel_nonzero
  let σ := Equiv.swap (0 : Fin (m + 1)) i₁
  have hd : IsUnit (P₁.1.submatrix id σ).det := by
    rw [Matrix.det_permute']
    exact (Units.isUnit _).mul (det_is_unit_for_special_matrix P₁)
  refine ⟨Matrix.nonsingInvUnit _ hd, fun P i => ?_⟩
  have hc : matrix_column (Matrix.nonsingInvUnit _ hd).1 0 = a := by
    rw [← hP₁]
    ext k
    simp [matrix_column, Matrix.nonsingInvUnit, σ]
  rw [hc]
  by_cases h : f (matrix_column P.1 i) ≤ R
  · exact exists_orthogonal_nilpotent_element _ ⟨h, P, i, rfl⟩
  · push_neg at h
    exact h_ceil_bound_3.trans h.le

theorem product_bound_by_det : ∀ m : ℕ, ∀ Q : sq_matrix m ℝ, Q.PosDef →
    ∃ P : gl_int m, ∏ i, quadratic_form_eval_matrix_determinant_diophantine_approximation_2 Q (int_to_real_vector (matrix_column P.1 i)) ≤ 2 ^ (m * m) * Q.det := by
  intro m
  induction m with
  | zero => intro Q _; exact ⟨1, by simp⟩
  | succ m ih =>
    intro Q hQ
    obtain ⟨P₀, hP₀⟩ := posdef_minimizer_exists Q hQ
    set A := matrix_map_to_real P₀.1 with hA
    have lex_value_group : IsUnit A.det := by
      rw [hA, det_commutes_with_cast]
      rcases Int.isUnit_iff.mp (det_is_unit_for_special_matrix P₀) with h1 | h1 <;> simp [h1]
    have frac_ring_injective : Function.Injective A.mulVec :=
      Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det A).mpr lex_value_group)
    set Q₁ := Aᵀ * Q * A with hQ₁
    have h_pos_def_6 : Q₁.PosDef := by
      have := hQ.conjTranspose_mul_mul_same frac_ring_injective
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using this
    have hsym : ∀ i j, Q₁ i j = Q₁ j i := fun i j => by
      have := h_pos_def_6.isHermitian.apply i j
      simpa using this.symm
    have qf_eval_positive : ∀ v, v ≠ 0 → 0 < quadratic_form_eval_matrix_determinant_diophantine_approximation_2 Q₁ v := fun v boolean_component_weight => by
      have := h_pos_def_6.dotProduct_mulVec_pos boolean_component_weight
      simpa [quadratic_form_eval_matrix_determinant_diophantine_approximation_2] using this
    have h_qf_nonneg : ∀ v, 0 ≤ quadratic_form_eval_matrix_determinant_diophantine_approximation_2 Q₁ v := fun v => by
      have := h_pos_def_6.posSemidef.dotProduct_mulVec_nonneg v
      simpa [quadratic_form_eval_matrix_determinant_diophantine_approximation_2] using this
    set l := Q₁ 0 0 with hl
    have h_delta_eq_3 : l = quadratic_form_eval_matrix_determinant_diophantine_approximation_2 Q (int_to_real_vector (matrix_column P₀.1 0)) := by
      have e0 : int_to_real_vector (matrix_column P₀.1 0) = A *ᵥ Pi.single 0 1 := by
        ext k
        simp [int_to_real_vector, matrix_column, A, matrix_map_to_real]
      rw [e0, ← quadratic_form_change_of_basis_matrix_determinant_diophantine_approximation]
      simp [quadratic_form_eval_matrix_determinant_diophantine_approximation_2, Q₁, l]
    have h_lam_pos : 0 < l := h_pos_def_6.diag_pos
    set Q' : sq_matrix m ℝ := Matrix.of fun i j => Q₁ i.succ j.succ - Q₁ i.succ 0 * Q₁ 0 j.succ / l with hQ'
    set β : (Fin m → ℝ) → ℝ := fun w => (∑ j, Q₁ 0 j.succ * w j) / l with hβ
    have fiber_product_construction : ∀ (t : ℝ) (w : Fin m → ℝ), quadratic_form_eval_matrix_determinant_diophantine_approximation_2 Q₁ (Fin.cons t w) = l * (t + β w) ^ 2 + quadratic_form_eval_matrix_determinant_diophantine_approximation_2 Q' w := by
      intro t w
      set S := ∑ j, Q₁ 0 j.succ * w j with hS
      have e1 : ∑ i, w i * (Q₁ i.succ 0 * t + ∑ j, Q₁ i.succ j.succ * w j) =
          t * S + ∑ i, w i * ∑ j, Q₁ i.succ j.succ * w j := by
        rw [hS, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hsym i.succ 0]
        ring
      have e2 : ∑ i, w i * ∑ j, Q' i j * w j = ∑ i, w i * ∑ j, Q₁ i.succ j.succ * w j - S * S / l := by
        have opaque_X_property_from_group_data : ∀ i, w i * ∑ j, Q' i j * w j =
            w i * ∑ j, Q₁ i.succ j.succ * w j - (Q₁ 0 i.succ * w i) * S / l := by
          intro i
          have : ∑ j, Q' i j * w j = ∑ j, Q₁ i.succ j.succ * w j - Q₁ i.succ 0 * S / l := by
            rw [hS, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [hQ', Matrix.of_apply]
            ring
          rw [this, hsym i.succ 0]
          ring
        simp only [opaque_X_property_from_group_data, Finset.sum_sub_distrib]
        congr 1
        rw [← Finset.sum_div, ← Finset.sum_mul]
      simp only [quadratic_form_eval_matrix_determinant_diophantine_approximation_2, dotProduct, Matrix.mulVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rw [e1, e2]
      simp only [hβ]
      rw [← hS]
      field_simp
      ring
    have is_hermitian_2 : Q'.IsHermitian := by
      ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, hQ', Matrix.of_apply]
      rw [hsym j.succ i.succ, hsym j.succ 0, hsym 0 i.succ]
      ring
    have q_pos_def : Q'.PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos is_hermitian_2 fun w hw => ?_
      have kernel_nonzero : (Fin.cons (-β w) w : Fin (m + 1) → ℝ) ≠ 0 := by
        intro h
        apply hw
        funext j
        have := congrFun h j.succ
        simpa using this
      have h1 := qf_eval_positive _ kernel_nonzero
      rw [fiber_product_construction] at h1
      simp only [neg_add_cancel, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add] at h1
      simpa [quadratic_form_eval_matrix_determinant_diophantine_approximation_2] using h1
    have h_quadratic_nonneg : ∀ v, 0 ≤ quadratic_form_eval_matrix_determinant_diophantine_approximation_2 Q' v := fun v => by
      have := q_pos_def.posSemidef.dotProduct_mulVec_nonneg v
      simpa [quadratic_form_eval_matrix_determinant_diophantine_approximation_2] using this
    have hz : ∀ i : Fin m, (0 : Fin (m + 1)) ≠ i.succ := fun i => (Fin.succ_ne_zero i).symm
    have differentiability_of_matrix_determinant : Q.det = l * Q'.det := by
      have det_eq_2 : Q₁.det = Q.det := by
        have hsq := det_squared_is_one P₀
        rw [← hA] at hsq
        rw [hQ₁, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
        calc A.det * Q.det * A.det = Q.det * A.det ^ 2 := by ring
          _ = Q.det := by rw [hsq, mul_one]
      let E : sq_matrix (m + 1) ℝ := Matrix.of fun i j =>
        if j = 0 then (if i = 0 then 1 else -(Q₁ i 0 / l)) else (if i = j then 1 else 0)
      have hE : E.det = 1 := by
        rw [← Matrix.det_transpose, det_expansion_first_row_zero _ (fun i => by simp [E, Fin.succ_ne_zero, hz])]
        have hsub : (Eᵀ.submatrix Fin.succ Fin.succ) = 1 := by
          ext i j
          simp [E, Matrix.one_apply, Fin.succ_ne_zero, hz, eq_comm]
        rw [hsub]
        simp [E]
      have h_adjoin_le_q : (E * Q₁).det = l * Q'.det := by
        rw [det_expansion_first_row_zero]
        · congr 1
          · simp [E, Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero, hz, l]
          · congr 1
            ext i j
            simp [E, Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero, hz, hQ']
            ring
        · intro i
          simp [E, Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero, hz]
          field_simp
          ring
      rw [← det_eq_2, ← h_adjoin_le_q, Matrix.det_mul E Q₁, hE, one_mul]
    obtain ⟨P', hP'⟩ := ih Q' q_pos_def
    set r : Fin m → ℤ := fun j => round (-(β (int_to_real_vector (matrix_column P'.1 j)))) with hr
    let B : sq_matrix (m + 1) ℤ := Matrix.of (Fin.cons (Fin.cons 1 r) (fun i => Fin.cons 0 (P'.1 i)))
    have h_l1_norm_height : IsUnit B.det := by
      rw [det_expansion_first_row_zero B (fun i => by simp [B])]
      have hsub : B.submatrix Fin.succ Fin.succ = P'.1 := by
        ext i j
        simp [B]
      rw [hsub]
      simpa [B] using det_is_unit_for_special_matrix P'
    let bounded_unit : gl_int (m + 1) := Matrix.nonsingInvUnit B h_l1_norm_height
    refine ⟨P₀ * bounded_unit, ?_⟩
    have hcol : ∀ j, quadratic_form_eval_matrix_determinant_diophantine_approximation_2 Q (int_to_real_vector (matrix_column (P₀ * bounded_unit).1 j)) = quadratic_form_eval_matrix_determinant_diophantine_approximation_2 Q₁ (int_to_real_vector (matrix_column B j)) := by
      intro j
      show quadratic_form_eval_matrix_determinant_diophantine_approximation_2 Q (int_to_real_vector (matrix_column (P₀.1 * B) j)) = _
      rw [matrix_mul_column_decomposition, matrix_vec_mul_commutes_with_cast_matrix_determinant_diophantine_approximation, hQ₁, quadratic_form_change_of_basis_matrix_determinant_diophantine_approximation]
    have diag_conjugator_low_eigenvalue : ∀ j, l ≤ quadratic_form_eval_matrix_determinant_diophantine_approximation_2 Q₁ (int_to_real_vector (matrix_column B j)) := fun j => by
      rw [← hcol, h_delta_eq_3]
      exact hP₀ _ j
    have hc0 : quadratic_form_eval_matrix_determinant_diophantine_approximation_2 Q₁ (int_to_real_vector (matrix_column B 0)) = l := by
      have e : int_to_real_vector (matrix_column B 0) = Fin.cons (1 : ℝ) 0 := by
        ext k
        refine Fin.cases ?_ (fun k => ?_) k <;> simp [B, int_to_real_vector, matrix_column]
      rw [e, fiber_product_construction]
      simp [hβ, quadratic_form_eval_matrix_determinant_diophantine_approximation_2]
    have hcs : ∀ j, quadratic_form_eval_matrix_determinant_diophantine_approximation_2 Q₁ (int_to_real_vector (matrix_column B j.succ)) =
        l * ((r j : ℝ) + β (int_to_real_vector (matrix_column P'.1 j))) ^ 2 + quadratic_form_eval_matrix_determinant_diophantine_approximation_2 Q' (int_to_real_vector (matrix_column P'.1 j)) := by
      intro j
      have e : int_to_real_vector (matrix_column B j.succ) = Fin.cons (r j : ℝ) (int_to_real_vector (matrix_column P'.1 j)) := by
        ext k
        refine Fin.cases ?_ (fun k => ?_) k <;> simp [B, int_to_real_vector, matrix_column]
      rw [e, fiber_product_construction]
    have hb : ∀ j, quadratic_form_eval_matrix_determinant_diophantine_approximation_2 Q₁ (int_to_real_vector (matrix_column B j.succ)) ≤ 2 * quadratic_form_eval_matrix_determinant_diophantine_approximation_2 Q' (int_to_real_vector (matrix_column P'.1 j)) := by
      intro j
      have hs : |(r j : ℝ) + β (int_to_real_vector (matrix_column P'.1 j))| ≤ 1 / 2 := by
        have := abs_sub_round (-(β (int_to_real_vector (matrix_column P'.1 j))))
        rw [abs_sub_comm] at this
        simpa [hr, sub_neg_eq_add] using this
      have h_matroid_closure : ((r j : ℝ) + β (int_to_real_vector (matrix_column P'.1 j))) ^ 2 ≤ 1 / 4 := by
        have := abs_le.mp hs
        nlinarith
      have h1 := diag_conjugator_low_eigenvalue j.succ
      have h2 := hcs j
      have h3 := mul_le_mul_of_nonneg_left h_matroid_closure h_lam_pos.le
      have h4 := h_quadratic_nonneg (int_to_real_vector (matrix_column P'.1 j))
      linarith
    rw [Fin.prod_univ_succ]
    simp only [hcol]
    rw [hc0]
    have house_pow_le_pow_house : (2 : ℝ) ^ m * 2 ^ (m * m) ≤ 2 ^ ((m + 1) * (m + 1)) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
    have derivative_map_eq := q_pos_def.det_pos
    calc l * ∏ j : Fin m, quadratic_form_eval_matrix_determinant_diophantine_approximation_2 Q₁ (int_to_real_vector (matrix_column B j.succ))
        ≤ l * ∏ j : Fin m, (2 * quadratic_form_eval_matrix_determinant_diophantine_approximation_2 Q' (int_to_real_vector (matrix_column P'.1 j))) := by
          apply mul_le_mul_of_nonneg_left _ h_lam_pos.le
          exact Finset.prod_le_prod₀ (fun j _ => h_qf_nonneg _) (fun j _ => hb j)
      _ = l * (2 ^ m * ∏ j : Fin m, quadratic_form_eval_matrix_determinant_diophantine_approximation_2 Q' (int_to_real_vector (matrix_column P'.1 j))) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ l * (2 ^ m * (2 ^ (m * m) * Q'.det)) := by gcongr
      _ = (2 ^ m * 2 ^ (m * m)) * (l * Q'.det) := by ring
      _ ≤ 2 ^ ((m + 1) * (m + 1)) * (l * Q'.det) := by gcongr
      _ = 2 ^ ((m + 1) * (m + 1)) * Q.det := by rw [differentiability_of_matrix_determinant]

theorem diagram_dim_positive (D : data_bundle_almost_complex_lattice_automorphic) (hS : irreducibility_and_nonzero D) : 0 < D.n := by
  rcases Nat.eq_zero_or_pos D.n with h | h
  · exfalso
    apply hS.1
    funext i
    have := i.2
    exact absurd this (by omega)
  · exact h

theorem diagram_form_posdef (D : data_bundle_almost_complex_lattice_automorphic) {y : vec_2 D.n ℝ} (hy : y ∈ D.X) : (D.real_quadratic_operator y).PosDef := by
  have h1 : y ∈ special_mu_set D.L := connectedComponentIn_subset (special_mu_set D.L) D.y₀ hy
  simp only [special_mu_set, Set.mem_ofPred_eq] at h1
  exact h1.2

theorem diagram_fiber_det_equals_lattice_det (D : data_bundle_almost_complex_lattice_automorphic) {y : vec_2 D.n ℝ} (hy : y ∈ D.X) :
    (D.real_quadratic_operator y).det = |(((transpose_relation D.L ℤ).det : ℤ) : ℝ)| := by
  have hpos := (diagram_form_posdef D hy).det_pos
  have h1 : y ∈ special_mu_set D.L := connectedComponentIn_subset (special_mu_set D.L) D.y₀ hy
  simp only [special_mu_set, Set.mem_ofPred_eq] at h1
  obtain ⟨h3, -⟩ := h1
  set A := ad D.L ℝ y with hA
  have homogeneous_ideal_mem : A ^ 2 * A ^ 2 = -(A ^ 2) := by
    rw [← pow_add, show (2 : ℕ) + 2 = 3 + 1 from rfl, pow_succ, h3, neg_mul, ← pow_two]
  have hT : (1 + (2 : ℝ) • A ^ 2) * (1 + (2 : ℝ) • A ^ 2) = 1 := by
    calc (1 + (2 : ℝ) • A ^ 2) * (1 + (2 : ℝ) • A ^ 2) = 1 + (4 : ℝ) • (A ^ 2 + A ^ 2 * A ^ 2) := by
          simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul]
          module
      _ = 1 := by rw [homogeneous_ideal_mem, add_neg_cancel, smul_zero, add_zero]
  have h_moller_2 : (1 + (2 : ℝ) • A ^ 2).det * (1 + (2 : ℝ) • A ^ 2).det = 1 := by
    rw [← Matrix.det_mul, hT, Matrix.det_one]
  have h_det_abs_one : |(1 + (2 : ℝ) • A ^ 2).det| = 1 := by
    have h := abs_mul_abs_self (1 + (2 : ℝ) • A ^ 2).det
    rw [h_moller_2] at h
    rcases mul_self_eq_one_iff.mp h with h' | h'
    · exact h'
    · have := abs_nonneg (1 + (2 : ℝ) • A ^ 2).det
      linarith
  have hK : transpose_relation D.L ℝ = matrix_map_to_real (transpose_relation D.L ℤ) := by
    ext i j
    simp [transpose_relation, matrix_map_to_real]
  rw [← abs_of_pos hpos]
  show |(-(transpose_relation D.L ℝ * (1 + (2 : ℝ) • A ^ 2))).det| = _
  rw [Matrix.det_neg, Matrix.det_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, h_det_abs_one,
    mul_one, hK, det_commutes_with_cast]

theorem product_lower_bound_by_min_matrix_determinant_diophantine_approximation {n : ℕ} (f : Fin n → ℝ) {μ : ℝ} (hμ : 0 < μ) (hf : ∀ i, μ ≤ f i) (j : Fin n) :
    f j * μ ^ (n - 1) ≤ ∏ i, f i := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j)]
  apply mul_le_mul_of_nonneg_left _ (hμ.le.trans (hf j))
  have hc : (Finset.univ.erase j).card = n - 1 := by simp [Finset.card_erase_of_mem]
  calc μ ^ (n - 1) = ∏ _i ∈ Finset.univ.erase j, μ := by rw [Finset.prod_const, hc]
    _ ≤ ∏ i ∈ Finset.univ.erase j, f i := Finset.prod_le_prod₀ (fun i _ => hμ.le) (fun i _ => hf i)

theorem cast_compose_round {m : ℕ} (a : Fin m → ℤ) : int_to_rat_coe (cast_vec_int_to_rat a) = int_to_real_vector a := by
  ext k
  simp [int_to_rat_coe, cast_vec_int_to_rat, int_to_real_vector]

theorem reduced_basis_bound (N : ℕ) (D : data_bundle_almost_complex_lattice_automorphic) (X : ℕ) (hn : D.n ≤ N) (hS : irreducibility_and_nonzero D) (hX : |(transpose_relation D.L ℤ).det| ≤ X)
    (Z : ℕ) (y : vec_2 D.n ℝ) (hT : section_data D Z y) :
      ∃ P : gl_int D.n, ∀ i, evaluation_norm_bound D y (int_to_rat_coe (cast_vec_int_to_rat (P.1ᵀ i))) ≤ (X + Z + 2) ^ (N * N + N + 1) := by
  obtain ⟨hy, h_log_height_bound_2⟩ := hT
  have hQ := diagram_form_posdef D hy
  obtain ⟨P, hP⟩ := product_bound_by_det D.n (D.real_quadratic_operator y) hQ
  refine ⟨P, fun i => ?_⟩
  have hnpos := diagram_dim_positive D hS
  have e : ∀ i, evaluation_norm_bound D y (int_to_rat_coe (cast_vec_int_to_rat (P.1ᵀ i))) = quadratic_form_eval_matrix_determinant_diophantine_approximation_2 (D.real_quadratic_operator y) (int_to_real_vector (matrix_column P.1 i)) := by
    intro i
    rw [cast_compose_round]
    rfl
  have log_height_from_proj : ∀ a : Fin D.n → ℤ, a ≠ 0 → 1 ≤ (Z : ℝ) * quadratic_form_eval_matrix_determinant_diophantine_approximation_2 (D.real_quadratic_operator y) (int_to_real_vector a) := by
    intro a ha
    have := h_log_height_bound_2 a ha
    rw [cast_compose_round] at this
    exact this
  have one_point_weighted_sum_probabilistic_independence_bounds : (1 : ℝ) ≤ Z := by
    have kernel_nonzero : (Pi.single (⟨0, hnpos⟩ : Fin D.n) (1 : ℤ) : Fin D.n → ℤ) ≠ 0 := by
      intro h
      have := congrFun h ⟨0, hnpos⟩
      simp at this
    have h1 := log_height_from_proj _ kernel_nonzero
    rcases Nat.eq_zero_or_pos Z with hz | hz
    · rw [hz] at h1
      simp at h1
      linarith
    · exact_mod_cast hz
  have norm_sum_pos : (0 : ℝ) < Z := by linarith
  have hcol : ∀ i, matrix_column P.1 i ≠ 0 := by
    intro i h
    have hc : matrix_column P.1 i = P.1 *ᵥ Pi.single i 1 := by
      ext k
      simp [matrix_column, Matrix.mulVec_single_one]
    have h2 : (P⁻¹).1 *ᵥ (P.1 *ᵥ Pi.single i 1) = Pi.single i 1 := by
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
    rw [← hc, h, Matrix.mulVec_zero] at h2
    have := congrFun h2 i
    simp at this
  have diag_conjugator_low_eigenvalue : ∀ i, 1 / (Z : ℝ) ≤ quadratic_form_eval_matrix_determinant_diophantine_approximation_2 (D.real_quadratic_operator y) (int_to_real_vector (matrix_column P.1 i)) := by
    intro i
    rw [div_le_iff₀ norm_sum_pos]
    have := log_height_from_proj _ (hcol i)
    linarith
  have differentiability_of_matrix_determinant : (D.real_quadratic_operator y).det ≤ X := by
    rw [diagram_fiber_det_equals_lattice_det D hy]
    have : |(((transpose_relation D.L ℤ).det : ℤ) : ℝ)| = ((|(transpose_relation D.L ℤ).det| : ℤ) : ℝ) := by push_cast; rfl
    rw [this]
    exact_mod_cast hX
  have hb := (product_lower_bound_by_min_matrix_determinant_diophantine_approximation _ (by positivity) diag_conjugator_low_eigenvalue i).trans
    (hP.trans (mul_le_mul_of_nonneg_left differentiability_of_matrix_determinant (by positivity)))
  rw [e]
  set q := quadratic_form_eval_matrix_determinant_diophantine_approximation_2 (D.real_quadratic_operator y) (int_to_real_vector (matrix_column P.1 i))
  set n := D.n
  have hq : q ≤ 2 ^ (n * n) * X * (Z : ℝ) ^ (n - 1) := by
    have h_z_pow_eq : (0 : ℝ) < (Z : ℝ) ^ (n - 1) := by positivity
    rw [one_div, inv_pow] at hb
    have := mul_le_mul_of_nonneg_right hb h_z_pow_eq.le
    rwa [mul_assoc, inv_mul_cancel₀ h_z_pow_eq.ne', mul_one] at this
  set b : ℝ := X + Z + 2
  have h_log_height_nonneg_3 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have h_z_nonneg : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  have h1b : (1 : ℝ) ≤ b := by show (1 : ℝ) ≤ X + Z + 2; linarith
  have h_witness_72 : (X : ℝ) ≤ b := by show (X : ℝ) ≤ X + Z + 2; linarith
  have h_combined_conditions : (Z : ℝ) ≤ b := by show (Z : ℝ) ≤ X + Z + 2; linarith
  have h2b : (2 : ℝ) ≤ b := by show (2 : ℝ) ≤ X + Z + 2; linarith
  calc q ≤ 2 ^ (n * n) * X * (Z : ℝ) ^ (n - 1) := hq
    _ ≤ b ^ (n * n) * b ^ 1 * b ^ (n - 1) := by gcongr; rw [pow_one]; exact h_witness_72
    _ = b ^ (n * n + 1 + (n - 1)) := by rw [pow_add, pow_add]
    _ ≤ b ^ (N * N + N + 1) := by
        apply pow_le_pow_right₀ h1b
        have : n * n ≤ N * N := Nat.mul_le_mul hn hn
        omega

theorem uniform_exponent_bound_matrix_determinant_diophantine_approximation (N : ℕ) : ∃ c : ℕ, ∀ (D : data_bundle_almost_complex_lattice_automorphic) (X : ℕ), D.n ≤ N → irreducibility_and_nonzero D → |(transpose_relation D.L ℤ).det| ≤ X →
    ∀ (Z : ℕ) (y : vec_2 D.n ℝ), section_data D Z y →
      ∃ P : gl_int D.n, ∀ i, evaluation_norm_bound D y (int_to_rat_coe (cast_vec_int_to_rat (P.1ᵀ i))) ≤ (X + Z + 2) ^ c :=
  ⟨N * N + N + 1, fun D X hn hS hX Z y hT => reduced_basis_bound N D X hn hS hX Z y hT⟩

def diagram_row_as_real_matrix (D : data_bundle_almost_complex_lattice_automorphic) (i : Fin D.n) : sq_matrix D.n ℝ := (D.L.c i).map (Int.cast : ℤ → ℝ)
def diagram_bilinear_form (D : data_bundle_almost_complex_lattice_automorphic) (a b : vec_2 D.n ℝ) : ℝ := a ⬝ᵥ transpose_relation D.L ℝ *ᵥ b

theorem ad_as_linear_combination (D : data_bundle_almost_complex_lattice_automorphic) (x : vec_2 D.n ℝ) : ad D.L ℝ x = ∑ i, x i • diagram_row_as_real_matrix D i := rfl

theorem basis_cross_product_expansion (D : data_bundle_almost_complex_lattice_automorphic) (i j : Fin D.n) :
    diagram_row_as_real_matrix D i * diagram_row_as_real_matrix D j - diagram_row_as_real_matrix D j * diagram_row_as_real_matrix D i = ∑ k, ((D.L.c i k j : ℤ) : ℝ) • diagram_row_as_real_matrix D k := by
  ext p q
  have h := congrFun (congrFun (D.L.jac i j) p) q
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
  simp only [diagram_row_as_real_matrix, Matrix.sub_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]
  exact_mod_cast h

theorem ad_jacobi_identity_matrix_determinant_diophantine_approximation (D : data_bundle_almost_complex_lattice_automorphic) (v w : vec_2 D.n ℝ) :
    ad D.L ℝ (ad D.L ℝ v *ᵥ w) = ad D.L ℝ v * ad D.L ℝ w - ad D.L ℝ w * ad D.L ℝ v := by
  have e1 : ad D.L ℝ v * ad D.L ℝ w = ∑ i, ∑ j, (v i * w j) • (diagram_row_as_real_matrix D i * diagram_row_as_real_matrix D j) := by
    rw [ad_as_linear_combination, ad_as_linear_combination, Finset.sum_mul_sum]
    simp only [smul_mul_smul_comm]
  have e2 : ad D.L ℝ w * ad D.L ℝ v = ∑ i, ∑ j, (v i * w j) • (diagram_row_as_real_matrix D j * diagram_row_as_real_matrix D i) := by
    rw [ad_as_linear_combination, ad_as_linear_combination, Finset.sum_mul_sum, Finset.sum_comm]
    simp only [smul_mul_smul_comm, mul_comm (w _) (v _)]
  have g_inverse_lipschitz : ∑ i, ∑ j, (v i * w j) • (diagram_row_as_real_matrix D i * diagram_row_as_real_matrix D j - diagram_row_as_real_matrix D j * diagram_row_as_real_matrix D i) =
      ∑ k, (∑ i, ∑ j, v i * w j * (D.L.c i k j : ℝ)) • diagram_row_as_real_matrix D k := by
    simp only [basis_cross_product_expansion, Finset.smul_sum, smul_smul, Finset.sum_smul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [Finset.sum_comm]
  rw [e1, e2, ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib, ← smul_sub]
  rw [g_inverse_lipschitz, ad_as_linear_combination]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  simp only [Matrix.mulVec, dotProduct, ad_as_linear_combination, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, diagram_row_as_real_matrix,
    Matrix.map_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem klein_form_as_trace (D : data_bundle_almost_complex_lattice_automorphic) (a b : vec_2 D.n ℝ) : diagram_bilinear_form D a b = (ad D.L ℝ a * ad D.L ℝ b).trace := by
  rw [ad_as_linear_combination, ad_as_linear_combination, Finset.sum_mul_sum]
  simp only [smul_mul_smul_comm, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  simp only [diagram_bilinear_form, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have : (transpose_relation D.L ℝ) i j = (diagram_row_as_real_matrix D i * diagram_row_as_real_matrix D j).trace := by
    simp only [transpose_relation, Matrix.of_apply, diagram_row_as_real_matrix, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply]
    push_cast
    rfl
  rw [this]
  ring

theorem bilinear_form_symmetric_matrix_determinant_diophantine_approximation (D : data_bundle_almost_complex_lattice_automorphic) (a b : vec_2 D.n ℝ) : diagram_bilinear_form D a b = diagram_bilinear_form D b a := by
  rw [klein_form_as_trace, klein_form_as_trace, Matrix.trace_mul_comm]

theorem ad_skew_symmetric_form (D : data_bundle_almost_complex_lattice_automorphic) (v a b : vec_2 D.n ℝ) :
    diagram_bilinear_form D (ad D.L ℝ v *ᵥ a) b = -diagram_bilinear_form D a (ad D.L ℝ v *ᵥ b) := by
  rw [klein_form_as_trace, klein_form_as_trace, ad_jacobi_identity_matrix_determinant_diophantine_approximation, ad_jacobi_identity_matrix_determinant_diophantine_approximation]
  simp only [sub_mul, mul_sub, Matrix.trace_sub]
  have h1 := Matrix.trace_mul_cycle (ad D.L ℝ a) (ad D.L ℝ b) (ad D.L ℝ v)
  simp only [mul_assoc] at h1 ⊢
  rw [← h1]
  ring

theorem ad_additive_matrix_determinant_diophantine_approximation (D : data_bundle_almost_complex_lattice_automorphic) (x z : vec_2 D.n ℝ) : ad D.L ℝ (x + z) = ad D.L ℝ x + ad D.L ℝ z := by
  simp only [ad_as_linear_combination, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem ad_subtractive_matrix_determinant_diophantine_approximation (D : data_bundle_almost_complex_lattice_automorphic) (x z : vec_2 D.n ℝ) : ad D.L ℝ (x - z) = ad D.L ℝ x - ad D.L ℝ z := by
  simp only [ad_as_linear_combination, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

theorem ad_action_antisymmetric (D : data_bundle_almost_complex_lattice_automorphic) (x z : vec_2 D.n ℝ) : ad D.L ℝ x *ᵥ z = -(ad D.L ℝ z *ᵥ x) := by
  ext k
  simp only [ad_as_linear_combination, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, diagram_row_as_real_matrix, Matrix.map_apply,
    smul_eq_mul, Pi.neg_apply, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [D.L.alt j i k]
  push_cast
  ring

theorem ad_leibniz_rule_matrix_determinant_diophantine_approximation (D : data_bundle_almost_complex_lattice_automorphic) (y u w : vec_2 D.n ℝ) :
    ad D.L ℝ y *ᵥ (ad D.L ℝ u *ᵥ w) = ad D.L ℝ (ad D.L ℝ y *ᵥ u) *ᵥ w + ad D.L ℝ u *ᵥ (ad D.L ℝ y *ᵥ w) := by
  rw [ad_jacobi_identity_matrix_determinant_diophantine_approximation, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  abel

def involution_element_definition (D : data_bundle_almost_complex_lattice_automorphic) (y : vec_2 D.n ℝ) : sq_matrix D.n ℝ := 1 + (2 : ℝ) • ad D.L ℝ y ^ 2

theorem ad_cube_negation (D : data_bundle_almost_complex_lattice_automorphic) {y : vec_2 D.n ℝ} (hy : y ∈ D.X) : ad D.L ℝ y ^ 3 = -ad D.L ℝ y := by
  have h1 : y ∈ special_mu_set D.L := connectedComponentIn_subset (special_mu_set D.L) D.y₀ hy
  simp only [special_mu_set, Set.mem_ofPred_eq] at h1
  exact h1.1

theorem involution_element_is_unit (D : data_bundle_almost_complex_lattice_automorphic) {y : vec_2 D.n ℝ} (hy : y ∈ D.X) : involution_element_definition D y * involution_element_definition D y = 1 := by
  have h3 := ad_cube_negation D hy
  set A := ad D.L ℝ y
  have homogeneous_ideal_mem : A ^ 2 * A ^ 2 = -(A ^ 2) := by
    rw [← pow_add, show (2 : ℕ) + 2 = 3 + 1 from rfl, pow_succ, h3, neg_mul, ← pow_two]
  calc involution_element_definition D y * involution_element_definition D y = 1 + (4 : ℝ) • (A ^ 2 + A ^ 2 * A ^ 2) := by
        simp only [involution_element_definition, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul]
        module
    _ = 1 := by rw [homogeneous_ideal_mem, add_neg_cancel, smul_zero, add_zero]

theorem inverse_via_involution (D : data_bundle_almost_complex_lattice_automorphic) (y : vec_2 D.n ℝ) : D.real_quadratic_operator y = -(transpose_relation D.L ℝ * involution_element_definition D y) := rfl

theorem ad_triple_product_simplification (D : data_bundle_almost_complex_lattice_automorphic) {y : vec_2 D.n ℝ} (hy : y ∈ D.X) (v : vec_2 D.n ℝ) :
    ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ v)) = -(ad D.L ℝ y *ᵥ v) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.neg_mulVec, ← ad_cube_negation D hy]
  simp only [pow_succ, pow_zero, one_mul, mul_assoc]

theorem ad_negation_matrix_determinant_diophantine_approximation (D : data_bundle_almost_complex_lattice_automorphic) (x : vec_2 D.n ℝ) : ad D.L ℝ (-x) = -ad D.L ℝ x := by
  simp only [ad_as_linear_combination, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]

theorem ad_scalar_linearity (D : data_bundle_almost_complex_lattice_automorphic) (t : ℝ) (x : vec_2 D.n ℝ) : ad D.L ℝ (t • x) = t • ad D.L ℝ x := by
  simp only [ad_as_linear_combination, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

theorem jacobi_identity_triple_product (D : data_bundle_almost_complex_lattice_automorphic) {y : vec_2 D.n ℝ} (hy : y ∈ D.X) (u w : vec_2 D.n ℝ) :
    ad D.L ℝ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ u)) *ᵥ (ad D.L ℝ y *ᵥ w) +
      ad D.L ℝ (ad D.L ℝ y *ᵥ u) *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)) = 0 := by
  have d : ∀ a b, ad D.L ℝ y *ᵥ (ad D.L ℝ a *ᵥ b) =
      ad D.L ℝ (ad D.L ℝ y *ᵥ a) *ᵥ b + ad D.L ℝ a *ᵥ (ad D.L ℝ y *ᵥ b) := fun a b => ad_leibniz_rule_matrix_determinant_diophantine_approximation D y a b
  have abs_le_one_cases := ad_triple_product_simplification D hy
  have e1 := d u w
  have e2 := d (ad D.L ℝ y *ᵥ u) w
  have g_inverse_lipschitz := d u (ad D.L ℝ y *ᵥ w)
  have eventually_property_c_at_top := d (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ u)) w
  have bounded_height_and_index_main_implication := d (ad D.L ℝ y *ᵥ u) (ad D.L ℝ y *ᵥ w)
  have nonzero_weight_existence_main_implication_chains_2 := d u (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w))
  have exp_cancel : ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ u *ᵥ w)) =
      ad D.L ℝ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ u)) *ᵥ w + (2 : ℝ) • (ad D.L ℝ (ad D.L ℝ y *ᵥ u) *ᵥ (ad D.L ℝ y *ᵥ w))
        + ad D.L ℝ u *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)) := by
    rw [e1, Matrix.mulVec_add, e2, g_inverse_lipschitz]
    module
  have iterated_ad_eq : ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ u *ᵥ w))) =
      ad D.L ℝ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ u))) *ᵥ w
        + (3 : ℝ) • (ad D.L ℝ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ u)) *ᵥ (ad D.L ℝ y *ᵥ w))
        + (3 : ℝ) • (ad D.L ℝ (ad D.L ℝ y *ᵥ u) *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)))
        + ad D.L ℝ u *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w))) := by
    rw [exp_cancel, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, eventually_property_c_at_top, bounded_height_and_index_main_implication, nonzero_weight_existence_main_implication_chains_2]
    module
  have h := abs_le_one_cases (ad D.L ℝ u *ᵥ w)
  rw [iterated_ad_eq, e1, abs_le_one_cases u, abs_le_one_cases w, ad_negation_matrix_determinant_diophantine_approximation, Matrix.neg_mulVec, Matrix.mulVec_neg] at h
  have h3 : (3 : ℝ) • (ad D.L ℝ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ u)) *ᵥ (ad D.L ℝ y *ᵥ w) +
      ad D.L ℝ (ad D.L ℝ y *ᵥ u) *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w))) = 0 := by
    linear_combination (norm := module) h
  have h_g3_fixed := congrArg (fun z => (3 : ℝ)⁻¹ • z) h3
  simpa [smul_smul] using h_g3_fixed

theorem adjoint_product_equality (D : data_bundle_almost_complex_lattice_automorphic) {y : vec_2 D.n ℝ} (hy : y ∈ D.X) (u w : vec_2 D.n ℝ) :
    ad D.L ℝ (ad D.L ℝ y *ᵥ u) *ᵥ (ad D.L ℝ y *ᵥ w) =
      ad D.L ℝ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ u)) *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)) := by
  have h := jacobi_identity_triple_product D hy (ad D.L ℝ y *ᵥ u) w
  rw [ad_triple_product_simplification D hy, ad_negation_matrix_determinant_diophantine_approximation, Matrix.neg_mulVec] at h
  linear_combination (norm := module) -h

theorem scalar_mul_matVec_commute {m : ℕ} (t : ℝ) (M : sq_matrix m ℝ) (v : Fin m → ℝ) : (t • M) *ᵥ v = t • (M *ᵥ v) := by
  ext i
  simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem exp_map_action_formula (D : data_bundle_almost_complex_lattice_automorphic) (y z : vec_2 D.n ℝ) :
    involution_element_definition D y *ᵥ z = z + (2 : ℝ) • (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ z)) := by
  rw [involution_element_definition, Matrix.add_mulVec, Matrix.one_mulVec, scalar_mul_matVec_commute, pow_two, ← Matrix.mulVec_mulVec]

theorem adjoint_nested_expansion (D : data_bundle_almost_complex_lattice_automorphic) (y u w : vec_2 D.n ℝ) : ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ u *ᵥ w)) =
    ad D.L ℝ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ u)) *ᵥ w + (2 : ℝ) • (ad D.L ℝ (ad D.L ℝ y *ᵥ u) *ᵥ (ad D.L ℝ y *ᵥ w))
      + ad D.L ℝ u *ᵥ (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)) := by
  rw [ad_leibniz_rule_matrix_determinant_diophantine_approximation D y u w, Matrix.mulVec_add, ad_leibniz_rule_matrix_determinant_diophantine_approximation D y (ad D.L ℝ y *ᵥ u) w, ad_leibniz_rule_matrix_determinant_diophantine_approximation D y u (ad D.L ℝ y *ᵥ w)]
  module

theorem exp_map_preserves_product (D : data_bundle_almost_complex_lattice_automorphic) {y : vec_2 D.n ℝ} (hy : y ∈ D.X) (u w : vec_2 D.n ℝ) :
    involution_element_definition D y *ᵥ (ad D.L ℝ u *ᵥ w) = ad D.L ℝ (involution_element_definition D y *ᵥ u) *ᵥ (involution_element_definition D y *ᵥ w) := by
  rw [exp_map_action_formula, exp_map_action_formula, exp_map_action_formula, adjoint_nested_expansion, ad_additive_matrix_determinant_diophantine_approximation, ad_scalar_linearity, Matrix.add_mulVec, scalar_mul_matVec_commute, Matrix.mulVec_add,
    Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, ← adjoint_product_equality D hy]
  module

theorem exp_map_conjugates_adjoint (D : data_bundle_almost_complex_lattice_automorphic) {y : vec_2 D.n ℝ} (hy : y ∈ D.X) (v : vec_2 D.n ℝ) :
    ad D.L ℝ (involution_element_definition D y *ᵥ v) = involution_element_definition D y * ad D.L ℝ v * involution_element_definition D y := by
  have H : ∀ w, (involution_element_definition D y * ad D.L ℝ v * involution_element_definition D y) *ᵥ w = ad D.L ℝ (involution_element_definition D y *ᵥ v) *ᵥ w := by
    intro w
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, exp_map_preserves_product D hy, Matrix.mulVec_mulVec w (involution_element_definition D y) (involution_element_definition D y),
      involution_element_is_unit D hy, Matrix.one_mulVec]
  ext i j
  have := congrFun (H (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one] using this.symm

theorem exp_map_preserves_bilinear_form (D : data_bundle_almost_complex_lattice_automorphic) {y : vec_2 D.n ℝ} (hy : y ∈ D.X) (a b : vec_2 D.n ℝ) :
    diagram_bilinear_form D (involution_element_definition D y *ᵥ a) (involution_element_definition D y *ᵥ b) = diagram_bilinear_form D a b := by
  rw [klein_form_as_trace, klein_form_as_trace, exp_map_conjugates_adjoint D hy, exp_map_conjugates_adjoint D hy]
  have hθ := involution_element_is_unit D hy
  set θ := involution_element_definition D y
  have e : θ * ad D.L ℝ a * θ * (θ * ad D.L ℝ b * θ) = θ * (ad D.L ℝ a * ad D.L ℝ b) * θ := by
    calc θ * ad D.L ℝ a * θ * (θ * ad D.L ℝ b * θ) = θ * ad D.L ℝ a * (θ * θ) * ad D.L ℝ b * θ := by
          simp only [mul_assoc]
      _ = θ * (ad D.L ℝ a * ad D.L ℝ b) * θ := by rw [hθ, mul_one]; simp only [mul_assoc]
  rw [e, Matrix.trace_mul_cycle, hθ, one_mul]

def skew_form_def (D : data_bundle_almost_complex_lattice_automorphic) (y a b : vec_2 D.n ℝ) : ℝ := a ⬝ᵥ D.real_quadratic_operator y *ᵥ b

theorem skew_form_neg_bilinear (D : data_bundle_almost_complex_lattice_automorphic) (y a b : vec_2 D.n ℝ) : skew_form_def D y a b = -diagram_bilinear_form D a (involution_element_definition D y *ᵥ b) := by
  simp only [skew_form_def, inverse_via_involution, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, dotProduct_neg, diagram_bilinear_form]

theorem skew_form_symmetry (D : data_bundle_almost_complex_lattice_automorphic) {y : vec_2 D.n ℝ} (hy : y ∈ D.X) (a b : vec_2 D.n ℝ) :
    skew_form_def D y a b = skew_form_def D y b a := by
  rw [skew_form_neg_bilinear, skew_form_neg_bilinear, ← exp_map_preserves_bilinear_form D hy a, Matrix.mulVec_mulVec, involution_element_is_unit D hy, Matrix.one_mulVec,
    bilinear_form_symmetric_matrix_determinant_diophantine_approximation]

theorem skew_form_adjoint_anticipation (D : data_bundle_almost_complex_lattice_automorphic) {y : vec_2 D.n ℝ} (hy : y ∈ D.X) (v a b : vec_2 D.n ℝ) :
    skew_form_def D y (ad D.L ℝ v *ᵥ a) b = -skew_form_def D y a (ad D.L ℝ (involution_element_definition D y *ᵥ v) *ᵥ b) := by
  rw [skew_form_neg_bilinear, skew_form_neg_bilinear, ad_skew_symmetric_form, exp_map_conjugates_adjoint D hy]
  have e : involution_element_definition D y *ᵥ ((involution_element_definition D y * ad D.L ℝ v * involution_element_definition D y) *ᵥ b) = ad D.L ℝ v *ᵥ (involution_element_definition D y *ᵥ b) := by
    rw [Matrix.mulVec_mulVec, ← mul_assoc, ← mul_assoc, involution_element_is_unit D hy, one_mul, ← Matrix.mulVec_mulVec]
  rw [e]

theorem cauchy_schwarz_posdef_matrix_determinant_diophantine_approximation {m : ℕ} (M : sq_matrix m ℝ) (hs : ∀ a b, a ⬝ᵥ M *ᵥ b = b ⬝ᵥ M *ᵥ a) (hp : ∀ v, 0 ≤ v ⬝ᵥ M *ᵥ v)
    (a b : Fin m → ℝ) : (a ⬝ᵥ M *ᵥ b) ^ 2 ≤ (a ⬝ᵥ M *ᵥ a) * (b ⬝ᵥ M *ᵥ b) := by
  set A := a ⬝ᵥ M *ᵥ a
  set B := a ⬝ᵥ M *ᵥ b
  set C := b ⬝ᵥ M *ᵥ b
  have hq : ∀ t : ℝ, 0 ≤ A + 2 * t * B + t ^ 2 * C := by
    intro t
    have h := hp (a + t • b)
    have e : (a + t • b) ⬝ᵥ M *ᵥ (a + t • b) = A + 2 * t * B + t ^ 2 * C := by
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
        smul_dotProduct, smul_eq_mul, A, B, C, hs b a]
      ring
    linarith
  have hC : 0 ≤ C := hp b
  rcases eq_or_lt_of_le hC with valuation_compat_2 | h_aeval_eq_4
  · by_cases hB : B = 0
    · rw [hB, ← valuation_compat_2]; simp
    · exfalso
      have h := hq (-(A + 1) / (2 * B))
      have e : A + 2 * (-(A + 1) / (2 * B)) * B + (-(A + 1) / (2 * B)) ^ 2 * C = -1 := by
        rw [← valuation_compat_2]; field_simp; ring
      linarith
  · have h := hq (-B / C)
    have e : A + 2 * (-B / C) * B + (-B / C) ^ 2 * C = A - B ^ 2 / C := by
      field_simp; ring
    rw [e] at h
    have : B ^ 2 / C ≤ A := by linarith
    rw [div_le_iff₀ h_aeval_eq_4] at this
    linarith

theorem skew_form_nonneg (D : data_bundle_almost_complex_lattice_automorphic) {y : vec_2 D.n ℝ} (hy : y ∈ D.X) (v : vec_2 D.n ℝ) : 0 ≤ skew_form_def D y v v := by
  have := (diagram_form_posdef D hy).posSemidef.dotProduct_mulVec_nonneg v
  simpa [skew_form_def] using this

theorem cauchy_schwarz_skew_form (D : data_bundle_almost_complex_lattice_automorphic) {y : vec_2 D.n ℝ} (hy : y ∈ D.X) (a b : vec_2 D.n ℝ) :
    diagram_bilinear_form D a b ^ 2 ≤ skew_form_def D y a a * skew_form_def D y b b := by
  have h := cauchy_schwarz_posdef_matrix_determinant_diophantine_approximation (D.real_quadratic_operator y) (fun a b => skew_form_symmetry D hy a b) (fun v => skew_form_nonneg D hy v) a (involution_element_definition D y *ᵥ b)
  have e1 : a ⬝ᵥ D.real_quadratic_operator y *ᵥ (involution_element_definition D y *ᵥ b) = -diagram_bilinear_form D a b := by
    rw [← skew_form_def, skew_form_neg_bilinear, Matrix.mulVec_mulVec, involution_element_is_unit D hy, Matrix.one_mulVec]
  have e2 : (involution_element_definition D y *ᵥ b) ⬝ᵥ D.real_quadratic_operator y *ᵥ (involution_element_definition D y *ᵥ b) = skew_form_def D y b b := by
    rw [← skew_form_def, skew_form_neg_bilinear, skew_form_neg_bilinear, Matrix.mulVec_mulVec, involution_element_is_unit D hy, Matrix.one_mulVec, bilinear_form_symmetric_matrix_determinant_diophantine_approximation]
  rw [e1, e2, neg_sq] at h
  simpa [skew_form_def] using h

theorem posdef_cholesky_decomposition_matrix_determinant_diophantine_approximation : ∀ m : ℕ, ∀ Q : sq_matrix m ℝ, Q.PosDef → ∃ R : sq_matrix m ℝ, Q = Rᵀ * R := by
  intro m
  induction m with
  | zero => intro Q _; exact ⟨0, by ext i; exact i.elim0⟩
  | succ m ih =>
    intro Q hQ
    have hsym : ∀ i j, Q i j = Q j i := fun i j => by
      have := hQ.isHermitian.apply i j
      simpa using this.symm
    have q_pos_2 : ∀ v, v ≠ 0 → 0 < quadratic_form_eval_matrix_determinant_diophantine_approximation_2 Q v := fun v boolean_component_weight => by
      have := hQ.dotProduct_mulVec_pos boolean_component_weight
      simpa [quadratic_form_eval_matrix_determinant_diophantine_approximation_2] using this
    set l := Q 0 0 with hl
    have h_lam_pos : 0 < l := hQ.diag_pos
    set Q' : sq_matrix m ℝ := Matrix.of fun i j => Q i.succ j.succ - Q i.succ 0 * Q 0 j.succ / l with hQ'
    set β : (Fin m → ℝ) → ℝ := fun w => (∑ j, Q 0 j.succ * w j) / l with hβ
    have fiber_product_construction : ∀ (t : ℝ) (w : Fin m → ℝ), quadratic_form_eval_matrix_determinant_diophantine_approximation_2 Q (Fin.cons t w) = l * (t + β w) ^ 2 + quadratic_form_eval_matrix_determinant_diophantine_approximation_2 Q' w := by
      intro t w
      set S := ∑ j, Q 0 j.succ * w j with hS
      have e1 : ∑ i, w i * (Q i.succ 0 * t + ∑ j, Q i.succ j.succ * w j) =
          t * S + ∑ i, w i * ∑ j, Q i.succ j.succ * w j := by
        rw [hS, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hsym i.succ 0]
        ring
      have e2 : ∑ i, w i * ∑ j, Q' i j * w j = ∑ i, w i * ∑ j, Q i.succ j.succ * w j - S * S / l := by
        have opaque_X_property_from_group_data : ∀ i, w i * ∑ j, Q' i j * w j =
            w i * ∑ j, Q i.succ j.succ * w j - (Q 0 i.succ * w i) * S / l := by
          intro i
          have : ∑ j, Q' i j * w j = ∑ j, Q i.succ j.succ * w j - Q i.succ 0 * S / l := by
            rw [hS, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [hQ', Matrix.of_apply]
            ring
          rw [this, hsym i.succ 0]
          ring
        simp only [opaque_X_property_from_group_data, Finset.sum_sub_distrib]
        congr 1
        rw [← Finset.sum_div, ← Finset.sum_mul]
      simp only [quadratic_form_eval_matrix_determinant_diophantine_approximation_2, dotProduct, Matrix.mulVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rw [e1, e2]
      simp only [hβ]
      rw [← hS]
      field_simp
      ring
    have is_hermitian_2 : Q'.IsHermitian := by
      ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, hQ', Matrix.of_apply]
      rw [hsym j.succ i.succ, hsym j.succ 0, hsym 0 i.succ]
      ring
    have q_pos_def : Q'.PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos is_hermitian_2 fun w hw => ?_
      have kernel_nonzero : (Fin.cons (-β w) w : Fin (m + 1) → ℝ) ≠ 0 := by
        intro h
        apply hw
        funext j
        have := congrFun h j.succ
        simpa using this
      have h1 := q_pos_2 _ kernel_nonzero
      rw [fiber_product_construction] at h1
      simp only [neg_add_cancel, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add] at h1
      simpa [quadratic_form_eval_matrix_determinant_diophantine_approximation_2] using h1
    obtain ⟨S, hS⟩ := ih Q' q_pos_def
    have group_action_jet_smoothness : Real.sqrt l * Real.sqrt l = l := Real.mul_self_sqrt h_lam_pos.le
    have h_sqrt_log_nonneg : Real.sqrt l ≠ 0 := (Real.sqrt_pos.mpr h_lam_pos).ne'
    let R : sq_matrix (m + 1) ℝ := Matrix.of (Fin.cons (Fin.cons (Real.sqrt l) (fun j => Q 0 j.succ / Real.sqrt l))
      (fun i => Fin.cons 0 (S i)))
    refine ⟨R, ?_⟩
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
    · simp [R, group_action_jet_smoothness, l]
    · simp only [R, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, zero_mul, Finset.sum_const_zero, add_zero]
      field_simp
    · simp only [R, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, mul_zero, Finset.sum_const_zero, add_zero]
      rw [hsym i.succ 0]
      field_simp
    · simp only [R, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ]
      have h2 : Q' i j = ∑ k, S k i * S k j := by
        rw [hS]; simp [Matrix.mul_apply]
      rw [← h2]
      simp only [hQ', Matrix.of_apply]
      rw [hsym i.succ 0]
      field_simp
      rw [Real.sq_sqrt h_lam_pos.le]
      ring

theorem matrix_mul_norm_bound_matrix_determinant_diophantine_approximation {m : ℕ} (N : sq_matrix m ℝ) (z : Fin m → ℝ) :
    (N *ᵥ z) ⬝ᵥ (N *ᵥ z) ≤ (Nᵀ * N).trace * (z ⬝ᵥ z) := by
  have e : (Nᵀ * N).trace = ∑ i, ∑ j, N i j ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    simp [sq]
  rw [e, Finset.sum_mul]
  simp only [dotProduct, Matrix.mulVec]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (N i) z
  simpa [sq] using h

theorem adjoint_weighted_antisymmetry (D : data_bundle_almost_complex_lattice_automorphic) {y : vec_2 D.n ℝ} (hy : y ∈ D.X) (v : vec_2 D.n ℝ) :
    (ad D.L ℝ v)ᵀ * D.real_quadratic_operator y = -(D.real_quadratic_operator y * ad D.L ℝ (involution_element_definition D y *ᵥ v)) := by
  ext i j
  have h := skew_form_adjoint_anticipation D hy v (Pi.single i 1) (Pi.single j 1)
  simp only [skew_form_def, Matrix.mulVec_single_one, Matrix.col_apply] at h
  have e1 : ((ad D.L ℝ v)ᵀ * D.real_quadratic_operator y) i j = (ad D.L ℝ v).col i ⬝ᵥ (D.real_quadratic_operator y).col j := by
    simp [Matrix.mul_apply, dotProduct]
  have e2 : (D.real_quadratic_operator y * ad D.L ℝ (involution_element_definition D y *ᵥ v)) i j =
      Pi.single i 1 ⬝ᵥ D.real_quadratic_operator y *ᵥ (ad D.L ℝ (involution_element_definition D y *ᵥ v)).col j := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [Matrix.neg_apply, e1, e2]
  exact h

theorem bilinear_form_cauchy_schwarz_matrix_determinant_diophantine_approximation (D : data_bundle_almost_complex_lattice_automorphic) {y : vec_2 D.n ℝ} (hy : y ∈ D.X) (v w : vec_2 D.n ℝ) :
    skew_form_def D y (ad D.L ℝ v *ᵥ w) (ad D.L ℝ v *ᵥ w) ≤ skew_form_def D y v v * skew_form_def D y w w := by
  have hpd := diagram_form_posdef D hy
  obtain ⟨R, hR⟩ := posdef_cholesky_decomposition_matrix_determinant_diophantine_approximation D.n (D.real_quadratic_operator y) hpd
  have differentiability_of_matrix_determinant : IsUnit R.det := by
    have h := hpd.det_pos
    rw [hR, Matrix.det_mul, Matrix.det_transpose] at h
    exact isUnit_iff_ne_zero.mpr (fun h0 => by rw [h0, mul_zero] at h; exact lt_irrefl _ h)
  have h1 : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R differentiability_of_matrix_determinant
  have h2 : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R differentiability_of_matrix_determinant
  set T := ad D.L ℝ v
  set N := R * T * R⁻¹
  have hnq : ∀ z, skew_form_def D y z z = (R *ᵥ z) ⬝ᵥ (R *ᵥ z) := by
    intro z
    have := quadratic_form_change_of_basis_matrix_determinant_diophantine_approximation 1 R z
    simp only [Matrix.mul_one] at this
    rw [skew_form_def, hR]
    simpa [quadratic_form_eval_matrix_determinant_diophantine_approximation_2] using this
  have hN : N *ᵥ (R *ᵥ w) = R *ᵥ (T *ᵥ w) := by
    simp only [N, Matrix.mulVec_mulVec, mul_assoc, h2, mul_one]
  have hF := matrix_mul_norm_bound_matrix_determinant_diophantine_approximation N (R *ᵥ w)
  rw [hN, ← hnq, ← hnq] at hF
  have pred_trace : (Nᵀ * N).trace = skew_form_def D y v v := by
    have hadj := adjoint_weighted_antisymmetry D hy v
    have e : Nᵀ * N = (R⁻¹)ᵀ * (Tᵀ * D.real_quadratic_operator y * T) * R⁻¹ := by
      simp only [N, Matrix.transpose_mul, hR, mul_assoc]
    have obtain_second_component : Tᵀ * D.real_quadratic_operator y * T = -(D.real_quadratic_operator y * ad D.L ℝ (involution_element_definition D y *ᵥ v) * T) := by
      rw [hadj, Matrix.neg_mul]
    have option_equiv_eq : (R⁻¹)ᵀ * Rᵀ = 1 := by rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
    have g_inverse_lipschitz : (R⁻¹)ᵀ * (Tᵀ * D.real_quadratic_operator y * T) * R⁻¹ = -(R * (ad D.L ℝ (involution_element_definition D y *ᵥ v) * T) * R⁻¹) := by
      rw [obtain_second_component, hR]
      calc (R⁻¹)ᵀ * -(Rᵀ * R * ad D.L ℝ (involution_element_definition D y *ᵥ v) * T) * R⁻¹
          = -(((R⁻¹)ᵀ * Rᵀ) * R * (ad D.L ℝ (involution_element_definition D y *ᵥ v) * T) * R⁻¹) := by
            simp only [Matrix.mul_neg, Matrix.neg_mul, mul_assoc]
        _ = -(R * (ad D.L ℝ (involution_element_definition D y *ᵥ v) * T) * R⁻¹) := by rw [option_equiv_eq, one_mul]
    rw [e, g_inverse_lipschitz, Matrix.trace_neg, Matrix.trace_mul_cycle, h2, one_mul, ← klein_form_as_trace, bilinear_form_symmetric_matrix_determinant_diophantine_approximation, skew_form_neg_bilinear]
  rw [pred_trace] at hF
  exact hF

theorem bilinear_form_add_right_matrix_determinant_diophantine_approximation (D : data_bundle_almost_complex_lattice_automorphic) (a b c : vec_2 D.n ℝ) : diagram_bilinear_form D a (b + c) = diagram_bilinear_form D a b + diagram_bilinear_form D a c := by
  simp [diagram_bilinear_form, Matrix.mulVec_add, dotProduct_add]
theorem bilinear_form_smul_right_matrix_determinant_diophantine_approximation (D : data_bundle_almost_complex_lattice_automorphic) (a b : vec_2 D.n ℝ) (t : ℝ) : diagram_bilinear_form D a (t • b) = t * diagram_bilinear_form D a b := by
  simp [diagram_bilinear_form, Matrix.mulVec_smul, dotProduct_smul]
theorem bilinear_form_add_left_matrix_determinant_diophantine_approximation (D : data_bundle_almost_complex_lattice_automorphic) (a b c : vec_2 D.n ℝ) : diagram_bilinear_form D (a + b) c = diagram_bilinear_form D a c + diagram_bilinear_form D b c := by
  simp [diagram_bilinear_form, add_dotProduct]

theorem bilinear_form_expansion_matrix_determinant_diophantine_approximation (D : data_bundle_almost_complex_lattice_automorphic) (x w : vec_2 D.n ℝ) :
    skew_form_def D x w w = -diagram_bilinear_form D w w + 2 * diagram_bilinear_form D (ad D.L ℝ x *ᵥ w) (ad D.L ℝ x *ᵥ w) := by
  rw [skew_form_neg_bilinear, exp_map_action_formula, bilinear_form_add_right_matrix_determinant_diophantine_approximation, bilinear_form_smul_right_matrix_determinant_diophantine_approximation, bilinear_form_symmetric_matrix_determinant_diophantine_approximation D w (ad D.L ℝ x *ᵥ (ad D.L ℝ x *ᵥ w)),
    ad_skew_symmetric_form]
  ring

theorem adjoint_action_vanishes (D : data_bundle_almost_complex_lattice_automorphic) (y : vec_2 D.n ℝ) : ad D.L ℝ y *ᵥ y = 0 := by
  have h := ad_action_antisymmetric D y y
  have : (2 : ℝ) • (ad D.L ℝ y *ᵥ y) = 0 := by rw [two_smul]; nth_rewrite 2 [h]; exact add_neg_cancel _
  have h2 := congrArg (fun z => (2 : ℝ)⁻¹ • z) this
  simpa [smul_smul] using h2

theorem projection_fixpoint_matrix_determinant_diophantine_approximation (D : data_bundle_almost_complex_lattice_automorphic) (y : vec_2 D.n ℝ) : involution_element_definition D y *ᵥ y = y := by
  rw [exp_map_action_formula, adjoint_action_vanishes, Matrix.mulVec_zero, smul_zero, add_zero]

theorem weighted_form_add_left (D : data_bundle_almost_complex_lattice_automorphic) (y a b c : vec_2 D.n ℝ) : skew_form_def D y (a + b) c = skew_form_def D y a c + skew_form_def D y b c := by
  simp [skew_form_def, add_dotProduct]
theorem weighted_form_add_right (D : data_bundle_almost_complex_lattice_automorphic) (y a b c : vec_2 D.n ℝ) : skew_form_def D y a (b + c) = skew_form_def D y a b + skew_form_def D y a c := by
  simp [skew_form_def, Matrix.mulVec_add, dotProduct_add]
theorem weighted_form_sub_left (D : data_bundle_almost_complex_lattice_automorphic) (y a b c : vec_2 D.n ℝ) : skew_form_def D y (a - b) c = skew_form_def D y a c - skew_form_def D y b c := by
  simp [skew_form_def, sub_dotProduct]
theorem weighted_form_sub_right (D : data_bundle_almost_complex_lattice_automorphic) (y a b c : vec_2 D.n ℝ) : skew_form_def D y a (b - c) = skew_form_def D y a b - skew_form_def D y a c := by
  simp [skew_form_def, Matrix.mulVec_sub, dotProduct_sub]

theorem adjoint_action_norm_bound (D : data_bundle_almost_complex_lattice_automorphic) {y : vec_2 D.n ℝ} (hy : y ∈ D.X) (w : vec_2 D.n ℝ) :
    skew_form_def D y (ad D.L ℝ y *ᵥ w) (ad D.L ℝ y *ᵥ w) ≤ skew_form_def D y w w := by
  have hadj : ∀ a b, skew_form_def D y (ad D.L ℝ y *ᵥ a) b = -skew_form_def D y a (ad D.L ℝ y *ᵥ b) := by
    intro a b
    have := skew_form_adjoint_anticipation D hy y a b
    rwa [projection_fixpoint_matrix_determinant_diophantine_approximation] at this
  have abs_le_one_cases := ad_triple_product_simplification D hy w
  have hneg : ∀ a b, skew_form_def D y a (-b) = -skew_form_def D y a b := fun a b => by simp [skew_form_def, Matrix.mulVec_neg]
  have h1 : skew_form_def D y (ad D.L ℝ y *ᵥ w) (ad D.L ℝ y *ᵥ w) =
      -skew_form_def D y w (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)) := hadj w (ad D.L ℝ y *ᵥ w)
  have h2 : skew_form_def D y (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)) (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)) =
      -skew_form_def D y w (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)) := by
    rw [hadj (ad D.L ℝ y *ᵥ w) (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)), abs_le_one_cases, hneg, neg_neg, h1]
  have h3 := skew_form_nonneg D hy (w + ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w))
  rw [weighted_form_add_left, weighted_form_add_right, weighted_form_add_right, h2,
    skew_form_symmetry D hy (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ w)) w] at h3
  rw [h1]
  linarith

theorem cauchy_schwarz_inner_bound (D : data_bundle_almost_complex_lattice_automorphic) {y : vec_2 D.n ℝ} (hy : y ∈ D.X) (a b : vec_2 D.n ℝ) {s : ℝ} (hs : 0 ≤ s)
    (h : skew_form_def D y a a * skew_form_def D y b b ≤ s ^ 2) : diagram_bilinear_form D a b ≤ s := by
  have h1 := (cauchy_schwarz_skew_form D hy a b).trans h
  nlinarith

theorem weighted_form_perturbation_bound (D : data_bundle_almost_complex_lattice_automorphic) {y : vec_2 D.n ℝ} (hy : y ∈ D.X) (x w : vec_2 D.n ℝ) :
    skew_form_def D x w w ≤ (1 + 4 * √(skew_form_def D y (x - y) (x - y)) + 2 * skew_form_def D y (x - y) (x - y)) * skew_form_def D y w w := by
  set d := skew_form_def D y (x - y) (x - y)
  set s := skew_form_def D y w w
  have hd : 0 ≤ d := skew_form_nonneg D hy _
  have hs : 0 ≤ s := skew_form_nonneg D hy _
  have hx : ad D.L ℝ x = ad D.L ℝ y + ad D.L ℝ (x - y) := by rw [← ad_additive_matrix_determinant_diophantine_approximation]; congr 1; abel
  set a := ad D.L ℝ y *ᵥ w
  set b := ad D.L ℝ (x - y) *ᵥ w
  have hxw : ad D.L ℝ x *ᵥ w = a + b := by rw [hx, Matrix.add_mulVec]
  have ha : skew_form_def D y a a ≤ s := adjoint_action_norm_bound D hy w
  have hb : skew_form_def D y b b ≤ d * s := bilinear_form_cauchy_schwarz_matrix_determinant_diophantine_approximation D hy (x - y) w
  have ha0 : 0 ≤ skew_form_def D y a a := skew_form_nonneg D hy _
  have corollary_Q : 0 ≤ skew_form_def D y b b := skew_form_nonneg D hy _
  have theorem_aux : 0 ≤ √d := Real.sqrt_nonneg d
  have hsq : √d ^ 2 = d := Real.sq_sqrt hd
  have hab : diagram_bilinear_form D a b ≤ s * √d := by
    apply cauchy_schwarz_inner_bound D hy a b (by positivity)
    calc skew_form_def D y a a * skew_form_def D y b b ≤ s * (d * s) := mul_le_mul ha hb corollary_Q hs
      _ = (s * √d) ^ 2 := by rw [mul_pow, hsq]; ring
  have h_place_height : diagram_bilinear_form D b b ≤ d * s := by
    apply cauchy_schwarz_inner_bound D hy b b (by positivity)
    calc skew_form_def D y b b * skew_form_def D y b b ≤ (d * s) * (d * s) := mul_le_mul hb hb corollary_Q (by positivity)
      _ = (d * s) ^ 2 := by ring
  have hy' := bilinear_form_expansion_matrix_determinant_diophantine_approximation D y w
  have hx' := bilinear_form_expansion_matrix_determinant_diophantine_approximation D x w
  rw [hxw, bilinear_form_add_left_matrix_determinant_diophantine_approximation, bilinear_form_add_right_matrix_determinant_diophantine_approximation, bilinear_form_add_right_matrix_determinant_diophantine_approximation, bilinear_form_symmetric_matrix_determinant_diophantine_approximation D b a] at hx'
  have : skew_form_def D x w w = s + 2 * (2 * diagram_bilinear_form D a b + diagram_bilinear_form D b b) := by
    rw [hx']
    have : s = -diagram_bilinear_form D w w + 2 * diagram_bilinear_form D a a := hy'
    rw [this]
    ring
  rw [this]
  nlinarith

theorem ad_int_commutes_with_real_map (D : data_bundle_almost_complex_lattice_automorphic) (v : vec_2 D.n ℤ) : ad D.L ℝ (int_to_real_vector v) = matrix_map_to_real (ad D.L ℤ v) := by
  ext p q
  simp only [ad, int_to_real_vector, matrix_map_to_real, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum,
    Int.cast_mul, Int.cast_id]

theorem map_mul_is_multiplicative_matrix_determinant_diophantine_approximation {m : ℕ} (A B : sq_matrix m ℤ) : matrix_map_to_real (A * B) = matrix_map_to_real A * matrix_map_to_real B := by
  ext i j
  simp only [matrix_map_to_real, Matrix.map_apply, Matrix.mul_apply, Int.cast_sum, Int.cast_mul]

theorem ad_commutes_with_matrix_on_basis (D : data_bundle_almost_complex_lattice_automorphic) (g : sq_matrix D.n ℝ) (h : ∀ i, g * diagram_row_as_real_matrix D i = ad D.L ℝ (g *ᵥ Pi.single i 1) * g)
    (x : vec_2 D.n ℝ) : g * ad D.L ℝ x = ad D.L ℝ (g *ᵥ x) * g := by
  have hx : g *ᵥ x = ∑ i, x i • (g *ᵥ Pi.single i 1) := by
    ext k
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.single_apply, mul_comm]
  have hsum : ∀ (f : Fin D.n → vec_2 D.n ℝ), ad D.L ℝ (∑ i, f i) = ∑ i, ad D.L ℝ (f i) := by
    intro f
    simp only [ad_as_linear_combination, Finset.sum_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
  rw [hx, hsum, ad_as_linear_combination D x, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, h i, ad_scalar_linearity, smul_mul_assoc]

theorem ad_commutes_with_mapped_gamma (D : data_bundle_almost_complex_lattice_automorphic) (γ : gl_int D.n) (h : ∀ x, γ.1 * ad D.L ℤ x = ad D.L ℤ (γ.1 *ᵥ x) * γ.1) (x : vec_2 D.n ℝ) :
    matrix_map_to_real γ.1 * ad D.L ℝ x = ad D.L ℝ (matrix_map_to_real γ.1 *ᵥ x) * matrix_map_to_real γ.1 := by
  apply ad_commutes_with_matrix_on_basis
  intro i
  have hi := congrArg matrix_map_to_real (h (Pi.single i 1))
  have e1 : diagram_row_as_real_matrix D i = ad D.L ℝ (int_to_real_vector (Pi.single i 1)) := by
    rw [ad_int_commutes_with_real_map]
    ext p q
    simp [diagram_row_as_real_matrix, matrix_map_to_real, ad, Pi.single_apply, Matrix.sum_apply]
  have e2 : matrix_map_to_real γ.1 *ᵥ Pi.single i 1 = int_to_real_vector (γ.1 *ᵥ Pi.single i 1) := by
    rw [matrix_vec_mul_commutes_with_cast_matrix_determinant_diophantine_approximation]
    congr 1
    ext k
    simp [int_to_real_vector, Pi.single_apply]
  rw [e1, e2, ad_int_commutes_with_real_map, ad_int_commutes_with_real_map]
  rw [← map_mul_is_multiplicative_matrix_determinant_diophantine_approximation, ← map_mul_is_multiplicative_matrix_determinant_diophantine_approximation, hi]

theorem map_gamma_inverse_is_unit {m : ℕ} (γ : gl_int m) : matrix_map_to_real γ.1 * matrix_map_to_real (γ⁻¹).1 = 1 ∧ matrix_map_to_real (γ⁻¹).1 * matrix_map_to_real γ.1 = 1 := by
  constructor
  · rw [← map_mul_is_multiplicative_matrix_determinant_diophantine_approximation, ← Units.val_mul, mul_inv_cancel, Units.val_one]; simp [matrix_map_to_real]
  · rw [← map_mul_is_multiplicative_matrix_determinant_diophantine_approximation, ← Units.val_mul, inv_mul_cancel, Units.val_one]; simp [matrix_map_to_real]

theorem pairing_invariant_under_gamma (D : data_bundle_almost_complex_lattice_automorphic) (γ : gl_int D.n) (h : ∀ x, γ.1 * ad D.L ℤ x = ad D.L ℤ (γ.1 *ᵥ x) * γ.1) (a b : vec_2 D.n ℝ) :
    diagram_bilinear_form D (matrix_map_to_real γ.1 *ᵥ a) (matrix_map_to_real γ.1 *ᵥ b) = diagram_bilinear_form D a b := by
  obtain ⟨h1, h2⟩ := map_gamma_inverse_is_unit γ
  set g := matrix_map_to_real γ.1
  set g' := matrix_map_to_real (γ⁻¹).1
  have hc : ∀ x, ad D.L ℝ (g *ᵥ x) = g * ad D.L ℝ x * g' := by
    intro x
    rw [ad_commutes_with_mapped_gamma D γ h x, mul_assoc, h1, mul_one]
  rw [klein_form_as_trace, klein_form_as_trace, hc, hc]
  have e : g * ad D.L ℝ a * g' * (g * ad D.L ℝ b * g') = g * (ad D.L ℝ a * ad D.L ℝ b) * g' := by
    calc g * ad D.L ℝ a * g' * (g * ad D.L ℝ b * g') = g * ad D.L ℝ a * (g' * g) * ad D.L ℝ b * g' := by
          simp only [mul_assoc]
      _ = g * (ad D.L ℝ a * ad D.L ℝ b) * g' := by rw [h2, mul_one]; simp only [mul_assoc]
  rw [e, Matrix.trace_mul_cycle, h2, one_mul]

theorem quadratic_form_invariant_under_gamma (D : data_bundle_almost_complex_lattice_automorphic) (γ : gl_int D.n) (h : ∀ x, γ.1 * ad D.L ℤ x = ad D.L ℤ (γ.1 *ᵥ x) * γ.1) (y v : vec_2 D.n ℝ) :
    skew_form_def D (matrix_map_to_real γ.1 *ᵥ y) (matrix_map_to_real γ.1 *ᵥ v) (matrix_map_to_real γ.1 *ᵥ v) = skew_form_def D y v v := by
  rw [bilinear_form_expansion_matrix_determinant_diophantine_approximation, bilinear_form_expansion_matrix_determinant_diophantine_approximation]
  have e : ad D.L ℝ (matrix_map_to_real γ.1 *ᵥ y) *ᵥ (matrix_map_to_real γ.1 *ᵥ v) = matrix_map_to_real γ.1 *ᵥ (ad D.L ℝ y *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ad_commutes_with_mapped_gamma D γ h y]
  rw [e, pairing_invariant_under_gamma D γ h, pairing_invariant_under_gamma D γ h]

theorem height_bound_under_gamma_shift (D : data_bundle_almost_complex_lattice_automorphic) {y : vec_2 D.n ℝ} (hy : y ∈ D.X) (γ : gl_int D.n)
    (h : ∀ x, γ.1 * ad D.L ℤ x = ad D.L ℤ (γ.1 *ᵥ x) * γ.1) (v : vec_2 D.n ℝ) :
    skew_form_def D y v v ≤ (1 + 4 * √(skew_form_def D y (matrix_map_to_real γ.1 *ᵥ y - y) (matrix_map_to_real γ.1 *ᵥ y - y)) +
      2 * skew_form_def D y (matrix_map_to_real γ.1 *ᵥ y - y) (matrix_map_to_real γ.1 *ᵥ y - y)) * skew_form_def D y (matrix_map_to_real γ.1 *ᵥ v) (matrix_map_to_real γ.1 *ᵥ v) := by
  have := weighted_form_perturbation_bound D hy (matrix_map_to_real γ.1 *ᵥ y) (matrix_map_to_real γ.1 *ᵥ v)
  rwa [quadratic_form_invariant_under_gamma D γ h] at this

theorem gamma_in_group_implies_adjoint_and_norm (D : data_bundle_almost_complex_lattice_automorphic) {M : ℕ} {γ : gl_int D.n} (hγ : γ ∈ D.tag_of M) :
    (∀ x, γ.1 * ad D.L ℤ x = ad D.L ℤ (γ.1 *ᵥ x) * γ.1) ∧ congruent_mod_n M γ.1 1 := by
  induction hγ using Subgroup.closure_induction with
  | mem g hg => exact ⟨hg.1.1, hg.2⟩
  | one => exact ⟨fun x => by simp, fun i j => by simp⟩
  | mul g k _ _ hg hk =>
    refine ⟨fun x => ?_, fun i j => ?_⟩
    · rw [Units.val_mul, mul_assoc, hk.1 x, ← mul_assoc, hg.1, mul_assoc, Matrix.mulVec_mulVec]
    · have e : (g * k).1 - 1 = g.1 * (k.1 - 1) + (g.1 - 1) := by rw [Units.val_mul]; noncomm_ring
      rw [e, Matrix.add_apply, Matrix.mul_apply]
      exact dvd_add (Finset.dvd_sum fun l _ => dvd_mul_of_dvd_right (hk.2 l j) _) (hg.2 i j)
  | inv g _ hg =>
    refine ⟨fun x => ?_, fun i j => ?_⟩
    · have h1 : g.1 * (g⁻¹).1 = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      have h2 : (g⁻¹).1 * g.1 = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have hx := hg.1 ((g⁻¹).1 *ᵥ x)
      rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec] at hx
      calc (g⁻¹).1 * ad D.L ℤ x = (g⁻¹).1 * (ad D.L ℤ x * g.1) * (g⁻¹).1 := by
            rw [mul_assoc, mul_assoc, h1, mul_one]
        _ = (g⁻¹).1 * (g.1 * ad D.L ℤ ((g⁻¹).1 *ᵥ x)) * (g⁻¹).1 := by rw [hx]
        _ = ad D.L ℤ ((g⁻¹).1 *ᵥ x) * (g⁻¹).1 := by simp only [← mul_assoc]; rw [h2, one_mul]
    · have h2 : (g⁻¹).1 * g.1 = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have e : (g⁻¹).1 - 1 = -((g⁻¹).1 * (g.1 - 1)) := by rw [mul_sub, h2, mul_one]; abel
      rw [e, Matrix.neg_apply, Matrix.mul_apply, dvd_neg]
      exact Finset.dvd_sum fun l _ => dvd_mul_of_dvd_right (hg.2 l j) _

theorem quadratic_form_scalar_homogeneity_matrix_determinant_diophantine_approximation (D : data_bundle_almost_complex_lattice_automorphic) (y v : vec_2 D.n ℝ) (t : ℝ) : skew_form_def D y (t • v) (t • v) = t ^ 2 * skew_form_def D y v v := by
  simp [skew_form_def, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct]
  ring

theorem quadratic_form_negation_invariance (D : data_bundle_almost_complex_lattice_automorphic) (y v : vec_2 D.n ℝ) : skew_form_def D y (-v) (-v) = skew_form_def D y v v := by
  simp [skew_form_def, Matrix.mulVec_neg]

theorem quadratic_form_triangle_inequality_matrix_determinant_diophantine_approximation (D : data_bundle_almost_complex_lattice_automorphic) {y : vec_2 D.n ℝ} (hy : y ∈ D.X) (a b : vec_2 D.n ℝ) :
    skew_form_def D y (a - b) (a - b) ≤ 2 * skew_form_def D y a a + 2 * skew_form_def D y b b := by
  have h := skew_form_nonneg D hy (a + b)
  have e1 : skew_form_def D y (a + b) (a + b) = skew_form_def D y a a + 2 * skew_form_def D y a b + skew_form_def D y b b := by
    rw [weighted_form_add_left, weighted_form_add_right, weighted_form_add_right, skew_form_symmetry D hy b a]; ring
  have e2 : skew_form_def D y (a - b) (a - b) = skew_form_def D y a a - 2 * skew_form_def D y a b + skew_form_def D y b b := by
    rw [weighted_form_sub_left, weighted_form_sub_right, weighted_form_sub_right, skew_form_symmetry D hy b a]; ring
  rw [e2]
  rw [e1] at h
  have := skew_form_nonneg D hy a
  have := skew_form_nonneg D hy b
  linarith

theorem sqrt_linear_bound (d : ℝ) (hd : 0 ≤ d) : 1 + 4 * √d + 2 * d ≤ 3 + 4 * d := by
  have h := Real.sq_sqrt hd
  have h0 := Real.sqrt_nonneg d
  nlinarith [sq_nonneg (√d - 1)]

theorem height_bound_gamma_action_squared (D : data_bundle_almost_complex_lattice_automorphic) {y : vec_2 D.n ℝ} (hy : y ∈ D.X) {M : ℕ} {γ : gl_int D.n} (hγ : γ ∈ D.tag_of M)
    (u : vec_2 D.n ℝ) : skew_form_def D y (matrix_map_to_real γ.1 *ᵥ u) (matrix_map_to_real γ.1 *ᵥ u) ≤
      16 * (1 + skew_form_def D y (matrix_map_to_real γ.1 *ᵥ y - y) (matrix_map_to_real γ.1 *ᵥ y - y)) ^ 2 * skew_form_def D y u u := by
  set d := skew_form_def D y (matrix_map_to_real γ.1 *ᵥ y - y) (matrix_map_to_real γ.1 *ᵥ y - y)
  have hd : 0 ≤ d := skew_form_nonneg D hy _
  have hA := (gamma_in_group_implies_adjoint_and_norm D hγ).1
  have hA' := (gamma_in_group_implies_adjoint_and_norm D (inv_mem hγ)).1
  obtain ⟨h1, h2⟩ := map_gamma_inverse_is_unit γ
  set d' := skew_form_def D y (matrix_map_to_real (γ⁻¹).1 *ᵥ y - y) (matrix_map_to_real (γ⁻¹).1 *ᵥ y - y)
  have hd' : 0 ≤ d' := skew_form_nonneg D hy _
  have hinv := height_bound_under_gamma_shift D hy γ hA (matrix_map_to_real (γ⁻¹).1 *ᵥ y - y)
  have e : matrix_map_to_real γ.1 *ᵥ (matrix_map_to_real (γ⁻¹).1 *ᵥ y - y) = -(matrix_map_to_real γ.1 *ᵥ y - y) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]; abel
  rw [e, quadratic_form_negation_invariance] at hinv
  have hF := sqrt_linear_bound d hd
  have h_d_le_dd : d' ≤ (3 + 4 * d) * d := by
    have : d' ≤ (1 + 4 * √d + 2 * d) * d := hinv
    nlinarith
  have h_inv_sq_le_b_sq := height_bound_under_gamma_shift D hy γ⁻¹ hA' (matrix_map_to_real γ.1 *ᵥ u)
  rw [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec] at h_inv_sq_le_b_sq
  have hF' := sqrt_linear_bound d' hd'
  have hu := skew_form_nonneg D hy u
  have reduce_polynomial_identity_to_S : skew_form_def D y (matrix_map_to_real γ.1 *ᵥ u) (matrix_map_to_real γ.1 *ᵥ u) ≤ (3 + 4 * d') * skew_form_def D y u u :=
    h_inv_sq_le_b_sq.trans (mul_le_mul_of_nonneg_right hF' hu)
  have : 3 + 4 * d' ≤ 16 * (1 + d) ^ 2 := by nlinarith
  exact reduce_polynomial_identity_to_S.trans (mul_le_mul_of_nonneg_right this hu)

theorem map_sub_one_matrix_determinant_diophantine_approximation {m : ℕ} (A : sq_matrix m ℤ) : matrix_map_to_real (A - 1) = matrix_map_to_real A - 1 := by
  ext i j
  simp [matrix_map_to_real, Matrix.one_apply]

theorem gamma_order_polynomial_bound (N : ℕ) (D : data_bundle_almost_complex_lattice_automorphic) (X : ℕ) (hn : D.n ≤ N) (hS : irreducibility_and_nonzero D) (hX : |(transpose_relation D.L ℤ).det| ≤ X)
    (M Z : ℕ) (y : vec_2 D.n ℝ) (hT : section_data D Z y) (γ : gl_int D.n) (hγ : γ ∈ D.tag_of M) (kernel_nonzero : γ ≠ 1) :
    (M : ℝ) ≤ (X + Z + 2) ^ (N * N + N + 8) * (1 + coercion_difference D y (multiplicative_action_instance γ y)) ^ (N * N + N + 8) := by
  obtain ⟨P, hP⟩ := reduced_basis_bound N D X hn hS hX Z y hT
  have hy := hT.1
  have log_height_from_proj : ∀ a : Fin D.n → ℤ, a ≠ 0 → 1 ≤ (Z : ℝ) * skew_form_def D y (int_to_real_vector a) (int_to_real_vector a) := by
    intro a ha
    have := hT.2 a ha
    rw [cast_compose_round] at this
    exact this
  set b : ℝ := X + Z + 2
  set d := coercion_difference D y (multiplicative_action_instance γ y)
  have iterated_deriv_eq : d = skew_form_def D y (matrix_map_to_real γ.1 *ᵥ y - y) (matrix_map_to_real γ.1 *ᵥ y - y) := rfl
  have hd : 0 ≤ d := skew_form_nonneg D hy _
  have h_log_height_nonneg_3 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have h_z_nonneg : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  have h1b : (1 : ℝ) ≤ b := by show (1 : ℝ) ≤ X + Z + 2; linarith
  have h2b : (2 : ℝ) ≤ b := by show (2 : ℝ) ≤ X + Z + 2; linarith
  have h_combined_conditions : (Z : ℝ) ≤ b := by show (Z : ℝ) ≤ X + Z + 2; linarith
  rcases Nat.eq_zero_or_pos M with omega1_relation | m_pos_x
  · rw [omega1_relation, Nat.cast_zero]; positivity
  have strong_kernel_prop := (gamma_in_group_implies_adjoint_and_norm D hγ).2
  set G : sq_matrix D.n ℤ := γ.1 - 1
  obtain ⟨i, hi⟩ : ∃ i, G *ᵥ matrix_column P.1 i ≠ 0 := by
    by_contra cubic_diophantine_bound_for_helper_fn
    push_neg at cubic_diophantine_bound_for_helper_fn
    apply kernel_nonzero
    have all_evals_vanish : G * P.1 = 0 := by
      ext k i
      have := congrFun (cubic_diophantine_bound_for_helper_fn i) k
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, matrix_column] using this
    have hG : G = 0 := by
      have : G = G * P.1 * (P⁻¹).1 := by
        rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
      rw [this, all_evals_vanish, zero_mul]
    apply Units.ext
    rw [Units.val_one]
    exact sub_eq_zero.mp hG
  set v := matrix_column P.1 i
  set w := G *ᵥ v
  have eval_homogeneous_division_equivalence : ∀ k, (M : ℤ) ∣ w k := by
    intro k
    simp only [w, Matrix.mulVec, dotProduct]
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left (strong_kernel_prop k j) _
  set a : Fin D.n → ℤ := fun k => w k / M
  have hwa : int_to_real_vector w = (M : ℝ) • int_to_real_vector a := by
    ext k
    simp only [int_to_real_vector, Pi.smul_apply, smul_eq_mul, a]
    rw [← Int.cast_natCast, ← Int.cast_mul, Int.mul_ediv_cancel' (eval_homogeneous_division_equivalence k)]
  have ha0 : a ≠ 0 := by
    intro h
    apply hi
    ext k
    have := Int.mul_ediv_cancel' (eval_homogeneous_division_equivalence k)
    have hk := congrFun h k
    simp only [a, Pi.zero_apply] at hk
    rw [hk, mul_zero] at this
    simp [w, ← this]
  have hw1 := log_height_from_proj a ha0
  have hwv : int_to_real_vector w = matrix_map_to_real γ.1 *ᵥ int_to_real_vector v - int_to_real_vector v := by
    rw [matrix_vec_mul_commutes_with_cast_matrix_determinant_diophantine_approximation, map_sub_one_matrix_determinant_diophantine_approximation, Matrix.sub_mulVec, Matrix.one_mulVec]
  have boolean_component_weight : skew_form_def D y (int_to_real_vector v) (int_to_real_vector v) ≤ b ^ (N * N + N + 1) := by
    have := hP i
    rw [cast_compose_round] at this
    exact this
  have cons_le_sum_pairs := skew_form_nonneg D hy (int_to_real_vector v)
  have bound_monotone_exponent := height_bound_gamma_action_squared D hy hγ (int_to_real_vector v)
  rw [← iterated_deriv_eq] at bound_monotone_exponent
  have embed_extended_into_augmented := quadratic_form_triangle_inequality_matrix_determinant_diophantine_approximation D hy (matrix_map_to_real γ.1 *ᵥ int_to_real_vector v) (int_to_real_vector v)
  rw [← hwv, hwa, quadratic_form_scalar_homogeneity_matrix_determinant_diophantine_approximation] at embed_extended_into_augmented
  set q := skew_form_def D y (int_to_real_vector a) (int_to_real_vector a)
  have zero_character_bounded_denominator : 0 ≤ q := skew_form_nonneg D hy _
  have h_nat_decomp : (1 : ℝ) ≤ M := by exact_mod_cast m_pos_x
  have hbe : (0 : ℝ) ≤ b ^ (N * N + N + 1) := by positivity
  have h_sq_le_mq_bound : (1 : ℝ) ≤ (1 + d) ^ 2 := by nlinarith
  have hM2 : (M : ℝ) ^ 2 * q ≤ 34 * (1 + d) ^ 2 * b ^ (N * N + N + 1) := by
    have h1 : skew_form_def D y (matrix_map_to_real γ.1 *ᵥ int_to_real_vector v) (matrix_map_to_real γ.1 *ᵥ int_to_real_vector v) ≤ 16 * (1 + d) ^ 2 * b ^ (N * N + N + 1) :=
      bound_monotone_exponent.trans (mul_le_mul_of_nonneg_left boolean_component_weight (by positivity))
    nlinarith
  have hM3 : (M : ℝ) ^ 2 ≤ 34 * (1 + d) ^ 2 * b ^ (N * N + N + 1) * Z := by
    have : (M : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 * (Z * q) := le_mul_of_one_le_right (by positivity) hw1
    nlinarith
  have m_le_m_sq : (M : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
  have im_lower_bound_relaxation : (34 : ℝ) ≤ b ^ 6 := by
    have : (2 : ℝ) ^ 6 ≤ b ^ 6 := pow_le_pow_left₀ (by norm_num) h2b 6
    norm_num at this
    linarith
  have hfin : (M : ℝ) ≤ b ^ (N * N + N + 8) * (1 + d) ^ 2 := by
    calc (M : ℝ) ≤ 34 * (1 + d) ^ 2 * b ^ (N * N + N + 1) * Z := m_le_m_sq.trans hM3
      _ ≤ b ^ 6 * (1 + d) ^ 2 * b ^ (N * N + N + 1) * b := by gcongr
      _ = b ^ (N * N + N + 8) * (1 + d) ^ 2 := by ring
  calc (M : ℝ) ≤ b ^ (N * N + N + 8) * (1 + d) ^ 2 := hfin
    _ ≤ b ^ (N * N + N + 8) * (1 + d) ^ (N * N + N + 8) := by
        gcongr
        · linarith
        · omega

def matrix_all_entries_divisible {m : ℕ} (d : ℤ) (A : sq_matrix m ℤ) : Prop := ∀ i j, d ∣ A i j

theorem matrix_div_sum {m : ℕ} {d : ℤ} {A B : sq_matrix m ℤ} (hA : matrix_all_entries_divisible d A) (hB : matrix_all_entries_divisible d B) : matrix_all_entries_divisible d (A + B) :=
  fun i j => by rw [Matrix.add_apply]; exact dvd_add (hA i j) (hB i j)
theorem matrix_div_neg {m : ℕ} {d : ℤ} {A : sq_matrix m ℤ} (hA : matrix_all_entries_divisible d A) : matrix_all_entries_divisible d (-A) :=
  fun i j => by rw [Matrix.neg_apply]; exact (hA i j).neg_right
theorem matrix_div_product {m : ℕ} {d e : ℤ} {A B : sq_matrix m ℤ} (hA : matrix_all_entries_divisible d A) (hB : matrix_all_entries_divisible e B) : matrix_all_entries_divisible (d * e) (A * B) :=
  fun i j => by rw [Matrix.mul_apply]; exact Finset.dvd_sum fun k _ => mul_dvd_mul (hA i k) (hB k j)
theorem matrix_div_transitive {m : ℕ} {d e : ℤ} {A : sq_matrix m ℤ} (h : d ∣ e) (hA : matrix_all_entries_divisible e A) : matrix_all_entries_divisible d A :=
  fun i j => h.trans (hA i j)
theorem matrix_div_smul {m : ℕ} {d : ℤ} {A : sq_matrix m ℤ} (c : ℤ) (hA : matrix_all_entries_divisible d A) : matrix_all_entries_divisible d (c • A) :=
  fun i j => by rw [Matrix.smul_apply, smul_eq_mul]; exact dvd_mul_of_dvd_right (hA i j) c

theorem binomial_expansion_divisibility {m : ℕ} {d : ℤ} {X : sq_matrix m ℤ} (hX : matrix_all_entries_divisible d X) (q : ℕ) :
    matrix_all_entries_divisible (d ^ 2) ((1 + X) ^ q - 1 - (q : ℤ) • X) := by
  induction q with
  | zero => intro i j; simp
  | succ q ih =>
    have e : (1 + X) ^ (q + 1) - 1 - ((q + 1 : ℕ) : ℤ) • X =
        (1 + X) * ((1 + X) ^ q - 1 - (q : ℤ) • X) + (q : ℤ) • (X * X) := by
      rw [pow_succ']
      push_cast
      simp only [add_smul, one_smul, mul_sub, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc,
        smul_add]
      abel
    rw [e]
    refine matrix_div_sum ?_ (matrix_div_smul _ (by rw [sq]; exact matrix_div_product hX hX))
    have h1 : matrix_all_entries_divisible (1 : ℤ) (1 + X) := fun i j => one_dvd _
    simpa using matrix_div_product h1 ih

theorem matrix_three_power_all_divides_zero {m : ℕ} {X : sq_matrix m ℤ} (h : ∀ t : ℕ, matrix_all_entries_divisible (3 ^ t) X) : X = 0 := by
  ext i j
  have hd := h (X i j).natAbs i j
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
  rw [Int.natAbs_pow]
  exact Nat.lt_pow_self (by norm_num)

theorem matrix_three_power_boost {m : ℕ} {X : sq_matrix m ℤ} {t : ℕ} (ht : 1 ≤ t) (hX : matrix_all_entries_divisible (3 ^ t) X) (q : ℕ)
    (hq : (1 + X) ^ q = 1) (hq3 : q.Coprime 3 ∨ q = 3) : matrix_all_entries_divisible (3 ^ (t + 1)) X := by
  intro i j
  obtain ⟨h, hh⟩ := hX i j
  have h_div_le_one : (3 : ℤ) ∣ 3 ^ t := dvd_pow_self 3 (by omega)
  have h_neq : (3 : ℤ) ^ t ≠ 0 := pow_ne_zero _ (by norm_num)
  suffices (3 : ℤ) ∣ h by
    obtain ⟨k, hk⟩ := this
    rw [hh, hk, pow_succ]
    exact ⟨k, by ring⟩
  rcases hq3 with co_intertwining | rfl
  · have hR := binomial_expansion_divisibility hX q i j
    rw [hq] at hR
    have e : ((1 : sq_matrix m ℤ) - 1 - (q : ℤ) • X) i j = -(q * X i j) := by
      rw [sub_self, zero_sub, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    rw [e, dvd_neg, hh, ← pow_mul, show t * 2 = t + t by ring, pow_add,
      show (q : ℤ) * (3 ^ t * h) = 3 ^ t * (q * h) by ring] at hR
    have h2 := (mul_dvd_mul_iff_left h_neq).mp hR
    have h3 : (3 : ℤ) ∣ q * h := h_div_le_one.trans h2
    rcases Int.prime_three.dvd_or_dvd h3 with h4 | h4
    · exfalso
      have h5 : (3 : ℕ) ∣ q := by exact_mod_cast h4
      have reduction_coordinate_height_dichotomy := Nat.Coprime.coprime_dvd_left h5 co_intertwining
      norm_num at reduction_coordinate_height_dichotomy
    · exact h4
  · have g_inverse_lipschitz : (1 + X) ^ 3 = 1 + (3 : ℤ) • X + (3 : ℤ) • (X * X) + X * X * X := by
      simp only [pow_succ, pow_zero, one_mul, add_mul, mul_add, mul_one]
      module
    rw [g_inverse_lipschitz] at hq
    have hq' : (3 : ℤ) • X = -((3 : ℤ) • (X * X) + X * X * X) := by
      rw [← sub_eq_zero]
      have : 1 + (3 : ℤ) • X + (3 : ℤ) • (X * X) + X * X * X - 1 = 0 := by rw [hq, sub_self]
      rw [← this]
      abel
    have h_idempotent_eq : matrix_all_entries_divisible (3 ^ (t + t)) (X * X) := by rw [pow_add]; exact matrix_div_product hX hX
    have moller_column_decomposition : matrix_all_entries_divisible (3 ^ (t + 2)) ((3 : ℤ) • (X * X)) := by
      intro a b
      rw [Matrix.smul_apply, smul_eq_mul]
      have : (3 : ℤ) ^ (t + 2) ∣ 3 * 3 ^ (t + t) := by
        rw [← pow_succ']
        exact pow_dvd_pow 3 (by omega)
      exact this.trans (mul_dvd_mul_left 3 (h_idempotent_eq a b))
    have modular_difference_expression_derivative : matrix_all_entries_divisible (3 ^ (t + 2)) (X * X * X) := by
      have := matrix_div_product h_idempotent_eq hX
      refine matrix_div_transitive ?_ this
      rw [← pow_add]
      exact pow_dvd_pow 3 (by omega)
    have hsum := (matrix_div_neg (matrix_div_sum moller_column_decomposition modular_difference_expression_derivative)) i j
    rw [← hq', Matrix.smul_apply, smul_eq_mul, hh, pow_succ, pow_succ,
      show (3 : ℤ) * (3 ^ t * h) = (3 ^ t * 3) * h by ring] at hsum
    exact (mul_dvd_mul_iff_left (mul_ne_zero h_neq (by norm_num))).mp hsum

theorem matrix_three_div_order_one_implies_zero {m : ℕ} {X : sq_matrix m ℤ} (hX : matrix_all_entries_divisible 3 X) (q : ℕ) (hq : (1 + X) ^ q = 1)
    (hq3 : q.Coprime 3 ∨ q = 3) : X = 0 := by
  apply matrix_three_power_all_divides_zero
  intro t
  induction t with
  | zero => intro i j; simp
  | succ t ih =>
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h; simpa using hX
    · exact matrix_three_power_boost h ih q hq hq3

theorem matrix_three_div_pow_minus_one {m : ℕ} {X : sq_matrix m ℤ} (hX : matrix_all_entries_divisible 3 X) (k : ℕ) : matrix_all_entries_divisible 3 ((1 + X) ^ k - 1) := by
  have h := binomial_expansion_divisibility hX k
  have : (1 + X) ^ k - 1 = ((1 + X) ^ k - 1 - (k : ℤ) • X) + (k : ℤ) • X := by abel
  rw [this]
  exact matrix_div_sum (matrix_div_transitive (dvd_pow_self 3 (by norm_num)) h) (matrix_div_smul _ hX)

theorem matrix_three_cong_one_order_one_is_one {m : ℕ} (g : sq_matrix m ℤ) (hg : matrix_all_entries_divisible 3 (g - 1)) (k : ℕ) (hk : 0 < k) (hgk : g ^ k = 1) : g = 1 := by
  have hX : ∀ j, matrix_all_entries_divisible 3 ((1 + (g ^ j - 1)) - 1) := by
    intro j
    have e : g ^ j = (1 + (g - 1)) ^ j := by abel_nf
    rw [add_sub_cancel, e]
    exact matrix_three_div_pow_minus_one hg j
  have hX' : ∀ j, matrix_all_entries_divisible 3 (g ^ j - 1) := fun j => by simpa using hX j
  obtain ⟨s, r, hr, h_ker_finrank_eq⟩ : ∃ s r, r.Coprime 3 ∧ k = 3 ^ s * r :=
    ⟨k.factorization 3, k / 3 ^ k.factorization 3,
      Nat.coprime_ordCompl Nat.prime_three hk.ne' |>.symm, (Nat.ordProj_mul_ordCompl_eq_self k 3).symm⟩
  subst h_ker_finrank_eq
  have h1 : g ^ (3 ^ s) = 1 := by
    have hm := matrix_three_div_order_one_implies_zero (hX' (3 ^ s)) r (by rw [add_sub_cancel, ← pow_mul, hgk]) (Or.inl hr)
    exact sub_eq_zero.mp hm
  clear hgk hk
  induction s with
  | zero => simpa using h1
  | succ s ih =>
    apply ih
    have hm := matrix_three_div_order_one_implies_zero (hX' (3 ^ s)) 3 (by rw [add_sub_cancel, ← pow_mul, ← pow_succ, h1]) (Or.inr rfl)
    exact sub_eq_zero.mp hm

theorem schur_complement_posdef_det {m : ℕ} (Q : sq_matrix (m + 1) ℝ) (hQ : Q.PosDef) :
    (Matrix.of fun i j : Fin m => Q i.succ j.succ - Q i.succ 0 * Q 0 j.succ / Q 0 0).PosDef ∧
    Q.det = Q 0 0 * (Matrix.of fun i j : Fin m => Q i.succ j.succ - Q i.succ 0 * Q 0 j.succ / Q 0 0).det := by
    have hsym : ∀ i j, Q i j = Q j i := fun i j => by
      have := hQ.isHermitian.apply i j
      simpa using this.symm
    have q_pos_2 : ∀ v, v ≠ 0 → 0 < quadratic_form_eval_matrix_determinant_diophantine_approximation_2 Q v := fun v boolean_component_weight => by
      have := hQ.dotProduct_mulVec_pos boolean_component_weight
      simpa [quadratic_form_eval_matrix_determinant_diophantine_approximation_2] using this
    set l := Q 0 0 with hl
    have h_lam_pos : 0 < l := hQ.diag_pos
    set Q' : sq_matrix m ℝ := Matrix.of fun i j => Q i.succ j.succ - Q i.succ 0 * Q 0 j.succ / l with hQ'
    set β : (Fin m → ℝ) → ℝ := fun w => (∑ j, Q 0 j.succ * w j) / l with hβ
    have fiber_product_construction : ∀ (t : ℝ) (w : Fin m → ℝ), quadratic_form_eval_matrix_determinant_diophantine_approximation_2 Q (Fin.cons t w) = l * (t + β w) ^ 2 + quadratic_form_eval_matrix_determinant_diophantine_approximation_2 Q' w := by
      intro t w
      set S := ∑ j, Q 0 j.succ * w j with hS
      have e1 : ∑ i, w i * (Q i.succ 0 * t + ∑ j, Q i.succ j.succ * w j) =
          t * S + ∑ i, w i * ∑ j, Q i.succ j.succ * w j := by
        rw [hS, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hsym i.succ 0]
        ring
      have e2 : ∑ i, w i * ∑ j, Q' i j * w j = ∑ i, w i * ∑ j, Q i.succ j.succ * w j - S * S / l := by
        have opaque_X_property_from_group_data : ∀ i, w i * ∑ j, Q' i j * w j =
            w i * ∑ j, Q i.succ j.succ * w j - (Q 0 i.succ * w i) * S / l := by
          intro i
          have : ∑ j, Q' i j * w j = ∑ j, Q i.succ j.succ * w j - Q i.succ 0 * S / l := by
            rw [hS, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [hQ', Matrix.of_apply]
            ring
          rw [this, hsym i.succ 0]
          ring
        simp only [opaque_X_property_from_group_data, Finset.sum_sub_distrib]
        congr 1
        rw [← Finset.sum_div, ← Finset.sum_mul]
      simp only [quadratic_form_eval_matrix_determinant_diophantine_approximation_2, dotProduct, Matrix.mulVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rw [e1, e2]
      simp only [hβ]
      rw [← hS]
      field_simp
      ring
    have is_hermitian_2 : Q'.IsHermitian := by
      ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, hQ', Matrix.of_apply]
      rw [hsym j.succ i.succ, hsym j.succ 0, hsym 0 i.succ]
      ring
    have q_pos_def : Q'.PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos is_hermitian_2 fun w hw => ?_
      have kernel_nonzero : (Fin.cons (-β w) w : Fin (m + 1) → ℝ) ≠ 0 := by
        intro h
        apply hw
        funext j
        have := congrFun h j.succ
        simpa using this
      have h1 := q_pos_2 _ kernel_nonzero
      rw [fiber_product_construction] at h1
      simp only [neg_add_cancel, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add] at h1
      simpa [quadratic_form_eval_matrix_determinant_diophantine_approximation_2] using h1
    have hz : ∀ i : Fin m, (0 : Fin (m + 1)) ≠ i.succ := fun i => (Fin.succ_ne_zero i).symm
    refine ⟨q_pos_def, ?_⟩
    have differentiability_of_matrix_determinant : Q.det = l * Q'.det := by
        let E : sq_matrix (m + 1) ℝ := Matrix.of fun i j =>
          if j = 0 then (if i = 0 then 1 else -(Q i 0 / l)) else (if i = j then 1 else 0)
        have hE : E.det = 1 := by
          rw [← Matrix.det_transpose, det_expansion_first_row_zero _ (fun i => by simp [E, Fin.succ_ne_zero, hz])]
          have hsub : (Eᵀ.submatrix Fin.succ Fin.succ) = 1 := by
            ext i j
            simp [E, Matrix.one_apply, Fin.succ_ne_zero, hz, eq_comm]
          rw [hsub]
          simp [E]
        have h_adjoin_le_q : (E * Q).det = l * Q'.det := by
          rw [det_expansion_first_row_zero]
          · congr 1
            · simp [E, Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero, hz, l]
            · congr 1
              ext i j
              simp [E, Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero, hz, hQ']
              ring
          · intro i
            simp [E, Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero, hz]
            field_simp
            ring
        rw [← h_adjoin_le_q, Matrix.det_mul E Q, hE, one_mul]
    exact differentiability_of_matrix_determinant

theorem hadamann_inequality_posdef : ∀ m : ℕ, ∀ G : sq_matrix m ℝ, G.PosDef → G.det ≤ ∏ i, G i i := by
  intro m
  induction m with
  | zero => intro G _; simp
  | succ m ih =>
    intro G hG
    obtain ⟨hpd, differentiability_of_matrix_determinant⟩ := schur_complement_posdef_det G hG
    have hsym : ∀ i j, G i j = G j i := fun i j => by
      have := hG.isHermitian.apply i j
      simpa using this.symm
    have hl : 0 < G 0 0 := hG.diag_pos
    rw [differentiability_of_matrix_determinant, Fin.prod_univ_succ]
    apply mul_le_mul_of_nonneg_left _ hl.le
    refine (ih _ hpd).trans (Finset.prod_le_prod₀ (fun i _ => hpd.diag_pos.le) (fun i _ => ?_))
    simp only [Matrix.of_apply]
    rw [hsym i.succ 0]
    have : 0 ≤ G 0 i.succ * G 0 i.succ / G 0 0 := div_nonneg (mul_self_nonneg _) hl.le
    linarith

theorem lattice_vector_coefficient_bound (D : data_bundle_almost_complex_lattice_automorphic) {y : vec_2 D.n ℝ} (hy : y ∈ D.X) (h_bezout_identity : 1 ≤ (D.real_quadratic_operator y).det) (P : gl_int D.n) {T R : ℝ}
    (hT : 0 ≤ T) (hR : 0 ≤ R) (hP : ∀ j, skew_form_def D y (int_to_real_vector (matrix_column P.1 j)) (int_to_real_vector (matrix_column P.1 j)) ≤ T)
    (v : Fin D.n → ℤ) (boolean_component_weight : skew_form_def D y (int_to_real_vector v) (int_to_real_vector v) ≤ R) (i : Fin D.n) :
    |((((P⁻¹).1 *ᵥ v) i : ℤ) : ℝ)| ≤ (R + T) ^ D.n := by
  set a := (P⁻¹).1 *ᵥ v with ha
  have hPa : P.1 *ᵥ a = v := by
    rw [ha, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  set U := P.1.updateCol i v with submatrix_def
  have hU : U.det = P.1.det * a i := by
    rw [submatrix_def, ← Matrix.cramer_apply, ← hPa, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
      Matrix.adjugate_mul]
    have : (P.1.det • (1 : sq_matrix D.n ℤ)) *ᵥ a = P.1.det • a := by
      ext k
      simp [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.one_apply]
    rw [this, Pi.smul_apply, smul_eq_mul]
  have hdP : P.1.det ^ 2 = 1 := by
    rcases Int.isUnit_iff.mp (det_is_unit_for_special_matrix P) with h1 | h1 <;> simp [h1]
  have hai : a i ^ 2 = U.det ^ 2 := by rw [hU, mul_pow, hdP, one_mul]
  have hRT : 0 ≤ R + T := by linarith
  have hbound : ((U.det : ℤ) : ℝ) ^ 2 ≤ (R + T) ^ D.n := by
    by_cases h0 : U.det = 0
    · rw [h0]; simp; positivity
    · set compatible_lift_data := matrix_map_to_real U
      have hdU : compatible_lift_data.det = (U.det : ℝ) := det_commutes_with_cast U
      have hinj : Function.Injective compatible_lift_data.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det compatible_lift_data).mpr (isUnit_iff_ne_zero.mpr (by rw [hdU]; exact_mod_cast h0)))
      have hG := (diagram_form_posdef D hy).conjTranspose_mul_mul_same hinj
      rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hG
      have hH := hadamann_inequality_posdef D.n _ hG
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdU] at hH
      have hdiag : ∀ j, (compatible_lift_dataᵀ * D.real_quadratic_operator y * compatible_lift_data) j j ≤ R + T := by
        intro j
        have e : (compatible_lift_dataᵀ * D.real_quadratic_operator y * compatible_lift_data) j j = skew_form_def D y (compatible_lift_data *ᵥ Pi.single j 1) (compatible_lift_data *ᵥ Pi.single j 1) := by
          rw [skew_form_def, ← quadratic_form_eval_matrix_determinant_diophantine_approximation_2, ← quadratic_form_change_of_basis_matrix_determinant_diophantine_approximation]
          simp [quadratic_form_eval_matrix_determinant_diophantine_approximation_2, Matrix.mulVec_single_one]
        have e2 : compatible_lift_data *ᵥ Pi.single j 1 = if j = i then int_to_real_vector v else int_to_real_vector (matrix_column P.1 j) := by
          ext k
          simp only [compatible_lift_data, Matrix.mulVec_single_one, Matrix.col_apply, matrix_map_to_real, Matrix.map_apply, submatrix_def,
            Matrix.updateCol_apply]
          split_ifs <;> simp [int_to_real_vector, matrix_column]
        rw [e, e2]
        split_ifs
        · linarith
        · linarith [hP j]
      have H_product_rule : ∏ j, (compatible_lift_dataᵀ * D.real_quadratic_operator y * compatible_lift_data) j j ≤ (R + T) ^ D.n := by
        calc ∏ j, (compatible_lift_dataᵀ * D.real_quadratic_operator y * compatible_lift_data) j j ≤ ∏ _j : Fin D.n, (R + T) :=
              Finset.prod_le_prod₀ (fun j _ => hG.diag_pos.le) (fun j _ => hdiag j)
          _ = (R + T) ^ D.n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hsq : (0 : ℝ) ≤ (U.det : ℝ) ^ 2 := sq_nonneg _
      nlinarith
  have habs : |(a i : ℝ)| ≤ (a i : ℝ) ^ 2 := by
    have h1 : |a i| ≤ |a i| ^ 2 := Int.le_self_sq _
    rw [sq_abs] at h1
    have h2 : ((|a i| : ℤ) : ℝ) ≤ ((a i ^ 2 : ℤ) : ℝ) := by exact_mod_cast h1
    simpa using h2
  calc |(a i : ℝ)| ≤ (a i : ℝ) ^ 2 := habs
    _ = ((U.det : ℤ) : ℝ) ^ 2 := by exact_mod_cast hai
    _ ≤ (R + T) ^ D.n := hbound

theorem lattice_transformation_metric_bound (D : data_bundle_almost_complex_lattice_automorphic) {y : vec_2 D.n ℝ} (hy : y ∈ D.X) {M : ℕ} {γ : gl_int D.n} (hγ : γ ∈ D.tag_of M)
    {δ : ℝ} (h_delta_nonneg_3 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hd : skew_form_def D y (matrix_map_to_real γ.1 *ᵥ y - y) (matrix_map_to_real γ.1 *ᵥ y - y) ≤ δ) (u : vec_2 D.n ℝ) :
    skew_form_def D y (matrix_map_to_real γ.1 *ᵥ u) (matrix_map_to_real γ.1 *ᵥ u) ≤ (1 + 26 * √δ) * skew_form_def D y u u := by
  set d := skew_form_def D y (matrix_map_to_real γ.1 *ᵥ y - y) (matrix_map_to_real γ.1 *ᵥ y - y)
  have moller_character_formula : 0 ≤ d := skew_form_nonneg D hy _
  have hA := (gamma_in_group_implies_adjoint_and_norm D hγ).1
  have hA' := (gamma_in_group_implies_adjoint_and_norm D (inv_mem hγ)).1
  obtain ⟨h1, h2⟩ := map_gamma_inverse_is_unit γ
  set d' := skew_form_def D y (matrix_map_to_real (γ⁻¹).1 *ᵥ y - y) (matrix_map_to_real (γ⁻¹).1 *ᵥ y - y)
  have hd' : 0 ≤ d' := skew_form_nonneg D hy _
  have hinv := height_bound_under_gamma_shift D hy γ hA (matrix_map_to_real (γ⁻¹).1 *ᵥ y - y)
  have e : matrix_map_to_real γ.1 *ᵥ (matrix_map_to_real (γ⁻¹).1 *ᵥ y - y) = -(matrix_map_to_real γ.1 *ᵥ y - y) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]; abel
  rw [e, quadratic_form_negation_invariance] at hinv
  have hF := sqrt_linear_bound d moller_character_formula
  have h_d_le_dd : d' ≤ 7 * δ := by
    have : d' ≤ (1 + 4 * √d + 2 * d) * d := hinv
    nlinarith
  have h_inv_sq_le_b_sq := height_bound_under_gamma_shift D hy γ⁻¹ hA' (matrix_map_to_real γ.1 *ᵥ u)
  rw [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec] at h_inv_sq_le_b_sq
  have hu := skew_form_nonneg D hy u
  have hs : √d' ≤ 3 * √δ := by
    rw [show (3 : ℝ) * √δ = √(9 * δ) by rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have h_comp_witness : δ ≤ √δ := by
    have h := Real.sq_sqrt h_delta_nonneg_3
    have h0 := Real.sqrt_nonneg δ
    have : √δ ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hδ1
    nlinarith
  have hfac : 1 + 4 * √d' + 2 * d' ≤ 1 + 26 * √δ := by nlinarith
  exact h_inv_sq_le_b_sq.trans (mul_le_mul_of_nonneg_right hfac hu)

theorem iterate_norm_growth_bound_matrix_determinant_diophantine_approximation (D : data_bundle_almost_complex_lattice_automorphic) {y : vec_2 D.n ℝ} (hy : y ∈ D.X) {M : ℕ} {γ : gl_int D.n} (hγ : γ ∈ D.tag_of M)
    {δ : ℝ} (h_delta_nonneg_3 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hd : skew_form_def D y (matrix_map_to_real γ.1 *ᵥ y - y) (matrix_map_to_real γ.1 *ᵥ y - y) ≤ δ) (v : Fin D.n → ℤ) (j : ℕ) :
    skew_form_def D y (int_to_real_vector ((γ ^ j).1 *ᵥ v)) (int_to_real_vector ((γ ^ j).1 *ᵥ v)) ≤
      (1 + 26 * √δ) ^ j * skew_form_def D y (int_to_real_vector v) (int_to_real_vector v) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : int_to_real_vector ((γ ^ (j + 1)).1 *ᵥ v) = matrix_map_to_real γ.1 *ᵥ int_to_real_vector ((γ ^ j).1 *ᵥ v) := by
      rw [pow_succ', Units.val_mul, ← Matrix.mulVec_mulVec, matrix_vec_mul_commutes_with_cast_matrix_determinant_diophantine_approximation]
    rw [e]
    have h := lattice_transformation_metric_bound D hy hγ h_delta_nonneg_3 hδ1 hd (int_to_real_vector ((γ ^ j).1 *ᵥ v))
    have hpos : 0 ≤ 1 + 26 * √δ := by positivity
    calc _ ≤ (1 + 26 * √δ) * skew_form_def D y (int_to_real_vector ((γ ^ j).1 *ᵥ v)) (int_to_real_vector ((γ ^ j).1 *ᵥ v)) := h
      _ ≤ (1 + 26 * √δ) * ((1 + 26 * √δ) ^ j * skew_form_def D y (int_to_real_vector v) (int_to_real_vector v)) :=
          mul_le_mul_of_nonneg_left ih hpos
      _ = (1 + 26 * √δ) ^ (j + 1) * skew_form_def D y (int_to_real_vector v) (int_to_real_vector v) := by ring

theorem one_plus_eps_pow_le_three (ε : ℝ) (hε : 0 ≤ ε) (j : ℕ) (hj : ε * j ≤ 1) : (1 + ε) ^ j ≤ 3 := by
  have h1 : (1 + ε) ^ j ≤ Real.exp ε ^ j := by
    apply pow_le_pow_left₀ (by linarith)
    have := Real.add_one_le_exp ε
    linarith
  have h2 : Real.exp ε ^ j = Real.exp (j * ε) := (Real.exp_nat_mul ε j).symm
  have h3 : Real.exp (j * ε) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
  have h4 := Real.exp_one_lt_d9
  linarith

theorem periodic_element_exists (D : data_bundle_almost_complex_lattice_automorphic) {y : vec_2 D.n ℝ} (hy : y ∈ D.X) (h_bezout_identity : 1 ≤ (D.real_quadratic_operator y).det) (P : gl_int D.n) {T : ℝ}
    (hT : 0 ≤ T) (hP : ∀ j, skew_form_def D y (int_to_real_vector (matrix_column P.1 j)) (int_to_real_vector (matrix_column P.1 j)) ≤ T)
    (γ : gl_int D.n) (K J : ℕ) (hK : (4 * T) ^ D.n ≤ K) (left_kernel_of_one_minus_eps : J = (2 * K + 1) ^ D.n)
    (h_stability : ∀ j ≤ J, ∀ i, skew_form_def D y (int_to_real_vector ((γ ^ j).1 *ᵥ matrix_column P.1 i))
      (int_to_real_vector ((γ ^ j).1 *ᵥ matrix_column P.1 i)) ≤ 3 * T) (i : Fin D.n) :
    ∃ k, 1 ≤ k ∧ k ≤ J ∧ (γ ^ k).1 *ᵥ matrix_column P.1 i = matrix_column P.1 i := by
  set box : Finset (Fin D.n → ℤ) := Finset.Icc (fun _ => -(K : ℤ)) (fun _ => (K : ℤ))
  have hcard : box.card = (2 * K + 1) ^ D.n := by
    rw [Pi.card_Icc]
    simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    omega
  let f : ℕ → Fin D.n → ℤ := fun j => (P⁻¹).1 *ᵥ ((γ ^ j).1 *ᵥ matrix_column P.1 i)
  have hmaps : ∀ j ∈ Finset.range (J + 1), f j ∈ box := by
    intro j hj
    have hj' : j ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Finset.mem_Icc]
    have hc := lattice_vector_coefficient_bound D hy h_bezout_identity P hT (by linarith) (hP) _ (h_stability j hj' i)
    have hb : ∀ k, |((f j k : ℤ) : ℝ)| ≤ K := fun k => by
      have := hc k
      have e : (3 * T + T) = 4 * T := by ring
      rw [e] at this
      exact this.trans hK
    refine ⟨fun k => ?_, fun k => ?_⟩
    · have := (abs_le.mp (hb k)).1; exact_mod_cast this
    · have := (abs_le.mp (hb k)).2; exact_mod_cast this
  have hlt : box.card < (Finset.range (J + 1)).card := by rw [hcard, Finset.card_range, ← left_kernel_of_one_minus_eps]; omega
  obtain ⟨delta_x_expansion_sum, hj1, delta_eq_difference, hj2, kernel_nonzero, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
  have h_injective_2 : ∀ u w : Fin D.n → ℤ, (P⁻¹).1 *ᵥ u = (P⁻¹).1 *ᵥ w → u = w := by
    intro u w h
    have := congrArg (fun z => P.1 *ᵥ z) h
    simpa [Matrix.mulVec_mulVec, ← Units.val_mul] using this
  have hfix : ∀ a b, a < b → (γ ^ a).1 *ᵥ matrix_column P.1 i = (γ ^ b).1 *ᵥ matrix_column P.1 i →
      (γ ^ (b - a)).1 *ᵥ matrix_column P.1 i = matrix_column P.1 i := by
    intro a b hab h
    have e : γ ^ b = γ ^ a * γ ^ (b - a) := by rw [← pow_add]; congr 1; omega
    rw [e, Units.val_mul, ← Matrix.mulVec_mulVec] at h
    have := congrArg (fun z => (γ ^ a)⁻¹.1 *ᵥ z) h
    simpa [Matrix.mulVec_mulVec, ← Units.val_mul] using this.symm
  have hJ1 : delta_x_expansion_sum ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj1)
  have hJ2 : delta_eq_difference ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj2)
  have heq' := h_injective_2 _ _ heq
  rcases lt_or_gt_of_ne kernel_nonzero with h | h
  · exact ⟨delta_eq_difference - delta_x_expansion_sum, by omega, by omega, hfix delta_x_expansion_sum delta_eq_difference h heq'⟩
  · exact ⟨delta_x_expansion_sum - delta_eq_difference, by omega, by omega, hfix delta_eq_difference delta_x_expansion_sum h heq'.symm⟩

theorem lower_bound_on_diophantine_approx (N : ℕ) (D : data_bundle_almost_complex_lattice_automorphic) (X : ℕ) (hn : D.n ≤ N) (hS : irreducibility_and_nonzero D) (hX : |(transpose_relation D.L ℤ).det| ≤ X)
    (M Z : ℕ) (y : vec_2 D.n ℝ) (hT : section_data D Z y) (γ : gl_int D.n) (hγ : γ ∈ D.tag_of M) (kernel_nonzero : γ ≠ 1) (h3 : 3 ∣ M) :
    1 ≤ (X + Z + 2) ^ (10 + ((N * N + N + 1 + 2) * N + 3) * (2 * N)) * coercion_difference D y (multiplicative_action_instance γ y) := by
  obtain ⟨P, hP0⟩ := reduced_basis_bound N D X hn hS hX Z y hT
  have hy := hT.1
  set b : ℝ := X + Z + 2 with hb
  set T : ℝ := b ^ (N * N + N + 1) with ht_def
  have hP : ∀ j, skew_form_def D y (int_to_real_vector (matrix_column P.1 j)) (int_to_real_vector (matrix_column P.1 j)) ≤ T := by
    intro j
    have := hP0 j
    rw [cast_compose_round] at this
    exact this
  have h_log_height_nonneg_3 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have h_z_nonneg : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  have h1b : (1 : ℝ) ≤ b := by rw [hb]; linarith
  have h2b : (2 : ℝ) ≤ b := by rw [hb]; linarith
  have valuation_subring_integral : 0 ≤ T := by positivity
  have analytic_approx_3 : 1 ≤ T := one_le_pow₀ h1b
  have h_bezout_identity : 1 ≤ (D.real_quadratic_operator y).det := by
    rw [diagram_fiber_det_equals_lattice_det D hy]
    have hpos := (diagram_form_posdef D hy).det_pos
    rw [diagram_fiber_det_equals_lattice_det D hy] at hpos
    have h_measure_bound : (transpose_relation D.L ℤ).det ≠ 0 := by
      intro h0; rw [h0] at hpos; simp at hpos
    have := Int.one_le_abs h_measure_bound
    have h' : ((1 : ℤ) : ℝ) ≤ ((|(transpose_relation D.L ℤ).det| : ℤ) : ℝ) := by exact_mod_cast this
    simpa using h'
  set A : ℝ := (4 * T) ^ D.n
  have h_poly_coeff_nonneg : 0 ≤ A := by positivity
  set K : ℕ := ⌈A⌉₊
  set J : ℕ := (2 * K + 1) ^ D.n
  have hK : A ≤ K := Nat.le_ceil A
  have hJ1 : 1 ≤ J := Nat.one_le_pow _ _ (by omega)
  have one_le_j_2 : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
  set B : ℝ := b ^ ((N * N + N + 1 + 2) * N + 3)
  have h_dim_formula_bound : 4 * T ≤ b ^ (N * N + N + 1 + 2) := by
    rw [pow_add, ht_def]
    have : (4 : ℝ) ≤ b ^ 2 := by nlinarith
    nlinarith [one_le_pow₀ (n := N * N + N + 1) h1b]
  have hA : A ≤ b ^ ((N * N + N + 1 + 2) * N) := by
    calc A = (4 * T) ^ D.n := rfl
      _ ≤ (b ^ (N * N + N + 1 + 2)) ^ D.n := pow_le_pow_left₀ (by positivity) h_dim_formula_bound _
      _ ≤ (b ^ (N * N + N + 1 + 2)) ^ N := pow_le_pow_right₀ (one_le_pow₀ h1b) hn
      _ = b ^ ((N * N + N + 1 + 2) * N) := by rw [← pow_mul]
  have hKr : (K : ℝ) ≤ 2 * b ^ ((N * N + N + 1 + 2) * N) := by
    have := Nat.ceil_lt_add_one h_poly_coeff_nonneg
    have h1 : (1 : ℝ) ≤ b ^ ((N * N + N + 1 + 2) * N) := one_le_pow₀ h1b
    linarith
  have h2K : ((2 * K + 1 : ℕ) : ℝ) ≤ B := by
    push_cast
    have h1 : (1 : ℝ) ≤ b ^ ((N * N + N + 1 + 2) * N) := one_le_pow₀ h1b
    have z_sub_x_ne_zero : (8 : ℝ) ≤ b ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h2b 3
      norm_num at this; linarith
    calc 2 * (K : ℝ) + 1 ≤ 5 * b ^ ((N * N + N + 1 + 2) * N) := by linarith
      _ ≤ b ^ 3 * b ^ ((N * N + N + 1 + 2) * N) := by nlinarith
      _ = B := by
          show b ^ 3 * b ^ ((N * N + N + 1 + 2) * N) = b ^ ((N * N + N + 1 + 2) * N + 3)
          rw [← pow_add, Nat.add_comm 3]
  have hJB : (J : ℝ) ≤ B ^ N := by
    have hB1 : (1 : ℝ) ≤ B := one_le_pow₀ h1b
    calc (J : ℝ) = ((2 * K + 1 : ℕ) : ℝ) ^ D.n := by rw [show J = (2 * K + 1) ^ D.n from rfl]; push_cast; ring
      _ ≤ B ^ D.n := pow_le_pow_left₀ (by positivity) h2K _
      _ ≤ B ^ N := pow_le_pow_right₀ hB1 hn
  have hc : (26 * (J : ℝ)) ^ 2 ≤ b ^ (10 + ((N * N + N + 1 + 2) * N + 3) * (2 * N)) := by
    have eval_sum_result : (676 : ℝ) ≤ b ^ 10 := by
      have : (2 : ℝ) ^ 10 ≤ b ^ 10 := pow_le_pow_left₀ (by norm_num) h2b 10
      norm_num at this; linarith
    calc (26 * (J : ℝ)) ^ 2 = 676 * (J : ℝ) ^ 2 := by ring
      _ ≤ b ^ 10 * (B ^ N) ^ 2 := by gcongr
      _ = b ^ (10 + ((N * N + N + 1 + 2) * N + 3) * (2 * N)) := by
          rw [← pow_mul, ← pow_mul, ← pow_add]; ring_nf
  by_contra hlt
  push_neg at hlt
  set d := coercion_difference D y (multiplicative_action_instance γ y)
  have moller_character_formula : 0 ≤ d := skew_form_nonneg D hy _
  set δ : ℝ := (1 / (26 * (J : ℝ))) ^ 2
  have h_delta_nonneg_3 : 0 ≤ δ := by positivity
  have h_pos_2 : (0 : ℝ) < 26 * J := by positivity
  have hδ1 : δ ≤ 1 := by
    have : 1 / (26 * (J : ℝ)) ≤ 1 := by rw [div_le_one h_pos_2]; linarith
    have h0 : 0 ≤ 1 / (26 * (J : ℝ)) := by positivity
    nlinarith
  have nat_degree_le_delta : d ≤ δ := by
    have hbc : 0 < b ^ (10 + ((N * N + N + 1 + 2) * N + 3) * (2 * N)) := by positivity
    have h1 : d * (26 * (J : ℝ)) ^ 2 ≤ 1 := by
      calc d * (26 * (J : ℝ)) ^ 2 ≤ d * b ^ (10 + ((N * N + N + 1 + 2) * N + 3) * (2 * N)) :=
            mul_le_mul_of_nonneg_left hc moller_character_formula
        _ ≤ 1 := by linarith
    rw [show δ = 1 / (26 * (J : ℝ)) ^ 2 by show (1 / (26 * (J : ℝ))) ^ 2 = 1 / (26 * (J : ℝ)) ^ 2; rw [div_pow, one_pow]]
    rw [le_div_iff₀ (by positivity)]
    exact h1
  have hsq : √δ = 1 / (26 * (J : ℝ)) := Real.sqrt_sq (by positivity)
  have h_stability : ∀ j ≤ J, ∀ i, skew_form_def D y (int_to_real_vector ((γ ^ j).1 *ᵥ matrix_column P.1 i))
      (int_to_real_vector ((γ ^ j).1 *ᵥ matrix_column P.1 i)) ≤ 3 * T := by
    intro j hj i
    have h := iterate_norm_growth_bound_matrix_determinant_diophantine_approximation D hy hγ h_delta_nonneg_3 hδ1 nat_degree_le_delta (matrix_column P.1 i) j
    have hε : 26 * √δ * j ≤ 1 := by
      rw [hsq]
      have : (j : ℝ) ≤ J := by exact_mod_cast hj
      rw [show 26 * (1 / (26 * (J : ℝ))) * j = j / J by field_simp]
      rw [div_le_one (by linarith)]
      exact this
    have h_g3_fixed := one_plus_eps_pow_le_three (26 * √δ) (by positivity) j hε
    have kernel_preservation_bounded_height_polynomials_and_eigenform_existence := skew_form_nonneg D hy (int_to_real_vector (matrix_column P.1 i))
    calc _ ≤ (1 + 26 * √δ) ^ j * skew_form_def D y (int_to_real_vector (matrix_column P.1 i)) (int_to_real_vector (matrix_column P.1 i)) := h
      _ ≤ 3 * T := mul_le_mul h_g3_fixed (hP i) kernel_preservation_bounded_height_polynomials_and_eigenform_existence (by norm_num)
  have hfix : ∀ i, ∃ k, 1 ≤ k ∧ k ≤ J ∧ (γ ^ k).1 *ᵥ matrix_column P.1 i = matrix_column P.1 i :=
    fun i => periodic_element_exists D hy h_bezout_identity P valuation_subring_integral hP γ K J hK rfl h_stability i
  have gamma_pow_fixes_col : ∀ i, (γ ^ J.factorial).1 *ᵥ matrix_column P.1 i = matrix_column P.1 i := by
    intro i
    obtain ⟨k, from_membership, h_inv_k_le_h_j, hk⟩ := hfix i
    obtain ⟨m, hm⟩ := Nat.dvd_factorial from_membership h_inv_k_le_h_j
    rw [hm, pow_mul]
    clear hm
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, Units.val_mul, ← Matrix.mulVec_mulVec, hk, ih]
  have hL : (γ ^ J.factorial).1 = 1 := by
    have h1 : (γ ^ J.factorial).1 * P.1 = P.1 := by
      ext k i
      have := congrFun (gamma_pow_fixes_col i) k
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, matrix_column] using this
    calc (γ ^ J.factorial).1 = (γ ^ J.factorial).1 * P.1 * (P⁻¹).1 := by
          rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
      _ = 1 := by rw [h1, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have strong_kernel_prop := (gamma_in_group_implies_adjoint_and_norm D hγ).2
  have h_forall_k_j : matrix_all_entries_divisible 3 (γ.1 - 1) := by
    intro i j
    have := strong_kernel_prop i j
    exact (Int.natCast_dvd_natCast.mpr h3).trans this
  have hg := matrix_three_cong_one_order_one_is_one γ.1 h_forall_k_j J.factorial (Nat.factorial_pos J) (by rw [← Units.val_pow_eq_pow_val, hL])
  exact kernel_nonzero (Units.ext (by rw [hg, Units.val_one]))

theorem spectral_and_orbit_bound_instance : spectral_and_orbit_bound := by
  unfold spectral_and_orbit_bound uniform_property_wrapper
  intro N
  refine ⟨(N * N + N + 1) + (N * N + N + 8) + (10 + ((N * N + N + 1 + 2) * N + 3) * (2 * N)), ?_⟩
  intro D X hn hS hX M Z y hT
  have h_log_height_nonneg_3 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have h_z_nonneg : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  have h1b : (1 : ℝ) ≤ X + Z + 2 := by linarith
  refine ⟨?_, ?_⟩
  · obtain ⟨P, hP⟩ := reduced_basis_bound N D X hn hS hX Z y hT
    exact ⟨P, fun i => (hP i).trans (pow_le_pow_right₀ h1b (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))⟩
  · intro γ hγ kernel_nonzero h3
    have moller_character_formula : 0 ≤ coercion_difference D y (multiplicative_action_instance γ y) := skew_form_nonneg D hT.1 _
    constructor
    · have h := lower_bound_on_diophantine_approx N D X hn hS hX M Z y hT γ hγ kernel_nonzero h3
      exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1b (Nat.le_add_left _ _)) moller_character_formula)
    · have h := gamma_order_polynomial_bound N D X hn hS hX M Z y hT γ hγ kernel_nonzero
      refine h.trans ?_
      have h_deriv_ext_alg_closed : (1 : ℝ) ≤ 1 + coercion_difference D y (multiplicative_action_instance γ y) := by linarith
      exact mul_le_mul (pow_le_pow_right₀ h1b (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)))
        (pow_le_pow_right₀ h_deriv_ext_alg_closed (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))) (by positivity) (by positivity)

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation
