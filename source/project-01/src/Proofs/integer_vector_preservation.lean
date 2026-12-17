import Proofs.empty_module_29
import Proofs.primitive_root_unity
import Proofs.quadratic_fourier_lattice
import Proofs.theta_transformation_2
import Proofs.unitary_lattice_bounds

set_option linter.unusedSectionVars false
open Module Matrix ring_automorphism_lifting.K vanishing_ideal_cone_geometry galois_stabilizer_arithmetic
noncomputable section
namespace lattice_reindexing_linear_maps.K.dual_basis_structure_galois_valuation_descent

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

def all_components_integer (x : Fin g → ℚ) : Prop := ∀ i, ∃ k : ℤ, x i = k

theorem pair_components_integer_iff {a : pair_of_rational_vectors (Fin g)} : a ∈ growth_condition_transcendence_degree_bounds_6 (Fin g) ↔ all_components_integer a.1 ∧ all_components_integer a.2 := by
  rw [mem_lattice_iff_pair]
  constructor
  · rintro ⟨l, rfl⟩
    exact ⟨fun i => ⟨l.1 i, rfl⟩, fun i => ⟨l.2 i, rfl⟩⟩
  · rintro ⟨h1, h2⟩
    choose u hu using h1
    choose v ratio_le_sum_cross using h2
    exact ⟨(u, v), Prod.ext (funext hu) (funext ratio_le_sum_cross)⟩

theorem not_integer_multiple (A : Matrix (Fin g) (Fin g) ℤ) {x : Fin g → ℚ} (h : all_components_integer x) :
    all_components_integer (A.map Int.cast *ᵥ x) := by
  choose u hu using h
  exact fun i => ⟨∑ j, A i j * u j, by simp [mulVec, dotProduct, hu]⟩

theorem integer_vec_add_preserves_integrality {x y : Fin g → ℚ} (h : all_components_integer x) (h' : all_components_integer y) : all_components_integer (x + y) := fun i => by
  obtain ⟨a, e⟩ := h i
  obtain ⟨b, e'⟩ := h' i
  exact ⟨a + b, by simp [e, e']⟩

theorem integer_vec_sub_preserves_integrality {x y : Fin g → ℚ} (h : all_components_integer x) (h' : all_components_integer y) : all_components_integer (x - y) := fun i => by
  obtain ⟨a, e⟩ := h i
  obtain ⟨b, e'⟩ := h' i
  exact ⟨a - b, by simp [e, e']⟩

theorem transformed_theta_nonzero {R : Type} [CommRing R] (A B : Matrix (Fin g) (Fin g) ℤ) :
    ((A * B).map Int.cast : Matrix _ _ R) = A.map Int.cast * B.map Int.cast :=
  Matrix.map_mul (f := Int.castRingHom R)

theorem not_one_iff_zero {R : Type} [CommRing R] {A B : Matrix (Fin g) (Fin g) ℤ} (h : A * B = 1) :
    (A.map Int.cast * B.map Int.cast : Matrix _ _ R) = 1 := by
  rw [← transformed_theta_nonzero, h, Matrix.map_one _ Int.cast_zero Int.cast_one]

theorem nonzero_poly_nonvanishing {A B : Matrix (Fin g) (Fin g) ℤ} (h : B * A = 1) {x : Fin g → ℚ} :
    all_components_integer x ↔ all_components_integer (A.map Int.cast *ᵥ x) := by
  refine ⟨not_integer_multiple A, fun k => ?_⟩
  have := not_integer_multiple B k
  rwa [mulVec_mulVec, not_one_iff_zero h, one_mulVec] at this

theorem real_cast_commutes_matrix_vec_mul (A : Matrix (Fin g) (Fin g) ℤ) (x : Fin g → ℚ) :
    cast_to_complex (fun i => ((A.map Int.cast *ᵥ x : Fin g → ℚ) i : ℝ)) = A.map Int.cast *ᵥ cast_to_complex fun i => x i := by
  funext i; simp [cast_to_complex, mulVec, dotProduct]

theorem conjugated_form_is_positive_definite (s : symmetric_positive_definite_imaginary Ω) {U W : Matrix (Fin g) (Fin g) ℤ} (h : W * U = 1) :
    symmetric_positive_definite_imaginary ((U.map Int.cast)ᵀ * Ω * U.map Int.cast) := by
  refine ⟨?_, ?_⟩
  · unfold Matrix.IsSymm
    rw [transpose_mul, transpose_mul, transpose_transpose, s.1.eq, Matrix.mul_assoc]
  · have e : ((U.map Int.cast)ᵀ * Ω * U.map Int.cast : Matrix _ _ ℂ).map Complex.im =
        (U.map Int.cast : Matrix _ _ ℝ)ᴴ * Ω.map Complex.im * U.map Int.cast := by
      ext i j
      simp [Matrix.mul_apply, Finset.sum_mul]
    rw [e]
    refine s.2.conjTranspose_mul_mul_same fun x y k => ?_
    have := congrArg ((W.map Int.cast : Matrix _ _ ℝ) *ᵥ ·) k
    simpa only [mulVec_mulVec, not_one_iff_zero h, one_mulVec] using this

theorem hermitian_form_invariant_under_conjugation {U W : Matrix (Fin g) (Fin g) ℤ} (h : W * U = 1) (h' : U * W = 1)
    (z : Fin g → ℂ) :
    root_element ((U.map Int.cast)ᵀ * Ω * U.map Int.cast) ((U.map Int.cast)ᵀ *ᵥ z) = root_element Ω z := by
  let e : (Fin g → ℤ) ≃ (Fin g → ℤ) := ⟨(U *ᵥ ·), (W *ᵥ ·),
    fun x => by simp only [mulVec_mulVec, h, one_mulVec],
    fun x => by simp only [mulVec_mulVec, h', one_mulVec]⟩
  unfold ring_automorphism_lifting.K.root_element
  rw [← e.tsum_eq (fun l : Fin g → ℤ =>
    ex ((fun i => (l i : ℂ)) ⬝ᵥ (Ω *ᵥ (fun i => (l i : ℂ)) + 2 • z)))]
  refine tsum_congr fun l => ?_
  have k : (fun i => (e l i : ℂ)) = U.map Int.cast *ᵥ fun i => (l i : ℂ) := by
    funext i; simp [e, mulVec, dotProduct]
  rw [k, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_smul, ← mulVec_add,
    dotProduct_mulVec, vecMul_transpose]

theorem hermitian_form_transformed_pair {U W : Matrix (Fin g) (Fin g) ℤ} (h : W * U = 1) (h' : U * W = 1)
    (a : pair_of_rational_vectors (Fin g)) : relation_data_fast_growing_bounds_algebraic ((U.map Int.cast)ᵀ * Ω * U.map Int.cast) (replace_form a) =
      relation_data_fast_growing_bounds_algebraic Ω (replace_form (U.map Int.cast *ᵥ a.1, Wᵀ.map Int.cast *ᵥ a.2)) := by
  have h2 : Uᵀ * Wᵀ = 1 := by rw [← transpose_mul, h, transpose_one]
  have k : affine_transform ((U.map Int.cast)ᵀ * Ω * U.map Int.cast) (replace_form a) = (U.map Int.cast)ᵀ *ᵥ
      affine_transform Ω (replace_form (U.map Int.cast *ᵥ a.1, Wᵀ.map Int.cast *ᵥ a.2)) := by
    simp only [affine_transform, replace_form, real_cast_commutes_matrix_vec_mul]
    rw [mulVec_add, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, ← transpose_map (M := U),
      not_one_iff_zero h2, one_mulVec]
  unfold relation_data_fast_growing_bounds_algebraic
  rw [k, hermitian_form_invariant_under_conjugation h h', dotProduct_mulVec, vecMul_transpose]
  simp only [replace_form, real_cast_commutes_matrix_vec_mul]

theorem positive_definite_with_rational_decomposition (d : 2 ∣ r) (z : r ≠ 0) (s : symmetric_positive_definite_imaginary Ω) {U : Matrix (Fin g) (Fin g) ℤ} (u : IsUnit U) :
    symmetric_positive_definite_imaginary ((U.map Int.cast)ᵀ * Ω * U.map Int.cast) ∧
      ∃ M, monomial_map_structure M ∧ fin_function_fin_equiv_combinatorics r ((U.map Int.cast)ᵀ * Ω * U.map Int.cast) = M (fin_function_fin_equiv_combinatorics r Ω) := by
  obtain ⟨W, h', h⟩ := isUnit_iff_exists.1 u
  have h2 : Uᵀ * Wᵀ = 1 := by rw [← transpose_mul, h, transpose_one]
  refine ⟨conjugated_form_is_positive_definite s h, ?_⟩
  obtain ⟨M, m, k⟩ := unitary_transfer_theorem d z (fun a : pair_of_rational_vectors (Fin g) =>
    (U.map Int.cast *ᵥ a.1, Wᵀ.map Int.cast *ᵥ a.2)) (fun _ => 0)
    (fun a a' m => by
      simp only [pair_components_integer_iff, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub]
      rw [← mulVec_sub, ← mulVec_sub, ← mulVec_smul, ← mulVec_smul, ← nonzero_poly_nonvanishing h, ← nonzero_poly_nonvanishing h2])
    (by
      simp only [Prod.fst_zero, Prod.snd_zero, mulVec_zero]
      exact nsmul_mem (zero_mem _) _)
    (fun _ _ => ⟨0, by simp⟩)
    (fun Ω s => ⟨_, 1, conjugated_form_is_positive_definite s h, one_ne_zero, fun a => by
      simp [hermitian_form_transformed_pair h h', complex_exp_at_zero_equals_one]⟩)
  exact ⟨M, m, (k Ω _ 1 s fun a => by simp [hermitian_form_transformed_pair h h', complex_exp_at_zero_equals_one]).trans (one_smul _ _)⟩

theorem symmetric_matrix_dot_product_parity {B : Matrix (Fin g) (Fin g) ℤ} (b : B.IsSymm) (l : Fin g → ℤ) :
    ∃ k : ℤ, l ⬝ᵥ B *ᵥ l = l ⬝ᵥ B.diag + 2 * k := by
  have : ((l ⬝ᵥ B *ᵥ l - l ⬝ᵥ B.diag : ℤ) : ZMod 2) = 0 := by
    have sq : ∀ x : ZMod 2, x * x = x := by decide
    have ad : ∀ x : ZMod 2, x + x = 0 := by decide
    have e : ∑ p : Fin g × Fin g, (if p.1 = p.2 then 0 else
        (l p.1 : ZMod 2) * (B p.1 p.2 * l p.2)) = 0 := by
      refine Finset.sum_ninvolution Prod.swap (fun p => ?_) (fun p k e => k ?_) (by simp) (by simp)
      · by_cases q : p.1 = p.2
        · simp [q]
        · simp only [Prod.fst_swap, Prod.snd_swap, if_neg q, if_neg (Ne.symm q)]
          rw [b.apply p.1 p.2]
          convert ad _ using 2
          ring
      · exact if_pos (congrArg Prod.snd e)
    rw [Fintype.sum_prod_type] at e
    rw [← e]
    simp only [dotProduct, mulVec, Int.cast_sub, Int.cast_sum, Int.cast_mul, diag_apply]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, sub_eq_iff_eq_add, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i), if_pos rfl, zero_add, add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun j k => (if_neg (Finset.ne_of_mem_erase k).symm).symm
    · rw [mul_left_comm, sq, mul_comm]
  obtain ⟨k, e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 this
  exact ⟨k, by push_cast at e; linarith⟩

theorem positive_def_preserved_under_symmetric_shift (s : symmetric_positive_definite_imaginary Ω) {B : Matrix (Fin g) (Fin g) ℤ} (b : B.IsSymm) :
    symmetric_positive_definite_imaginary (Ω + B.map Int.cast) := by
  refine ⟨s.1.add (b.map _), ?_⟩
  convert s.2 using 1
  ext i j
  simp

theorem quadratic_form_shift_identity {B : Matrix (Fin g) (Fin g) ℤ} (b : B.IsSymm) (z : Fin g → ℂ) :
    root_element (Ω + B.map Int.cast) z = root_element Ω (z + fun i => (B i i : ℂ) / 2) := by
  unfold ring_automorphism_lifting.K.root_element
  refine tsum_congr fun l => ?_
  obtain ⟨k, e⟩ := symmetric_matrix_dot_product_parity b l
  have e' : (fun i => (l i : ℂ)) ⬝ᵥ B.map Int.cast *ᵥ (fun i => (l i : ℂ)) =
      (fun i => (l i : ℂ)) ⬝ᵥ (2 • fun i => (B i i : ℂ) / 2) + 2 * k := by
    have := congrArg (Int.cast : ℤ → ℂ) e
    simp only [dotProduct, mulVec, Int.cast_add, Int.cast_sum, Int.cast_mul, diag_apply,
      Int.cast_ofNat] at this
    simp only [dotProduct, mulVec, map_apply, this, two_smul, Pi.add_apply, add_halves]
  rw [add_mulVec, dotProduct_add, dotProduct_add, e', smul_add, dotProduct_add, dotProduct_add,
    ← mul_one (ex (_ + (_ + _))), ← complex_exp_two_mul_integer k, ← complex_exp_add_complex_exponential_fundamentals]
  congr 1
  ring

theorem theta_function_transformation_law_analytic_bounds_quadratic_forms {B : Matrix (Fin g) (Fin g) ℤ} (b : B.IsSymm) (a : pair_of_rational_vectors (Fin g)) :
    relation_data_fast_growing_bounds_algebraic (Ω + B.map Int.cast) (replace_form a) = ex ((-(a.1 ⬝ᵥ fun i => (B i i : ℚ) / 2) : ℚ) : ℂ) *
      relation_data_fast_growing_bounds_algebraic Ω (replace_form (a.1, B.map Int.cast *ᵥ a.1 + a.2 + fun i => (B i i : ℚ) / 2)) := by
  have k : affine_transform Ω (replace_form (a.1, B.map Int.cast *ᵥ a.1 + a.2 + fun i => (B i i : ℚ) / 2)) =
      affine_transform (Ω + B.map Int.cast) (replace_form a) + fun i => (B i i : ℂ) / 2 := by
    funext i
    simp [affine_transform, replace_form, cast_to_complex, mulVec, dotProduct, add_mul, Finset.sum_add_distrib, add_assoc]
  unfold relation_data_fast_growing_bounds_algebraic
  rw [k, quadratic_form_shift_identity b, ← mul_assoc, ← complex_exp_add_complex_exponential_fundamentals, dotProduct_add]
  congr 2
  simp [replace_form, cast_to_complex, dotProduct]

theorem lattice_invariant_existence (d : 2 ∣ r) (z : r ≠ 0) (s : symmetric_positive_definite_imaginary Ω) {B : Matrix (Fin g) (Fin g) ℤ} (b : B.IsSymm) :
    symmetric_positive_definite_imaginary (Ω + B.map Int.cast) ∧ ∃ M, monomial_map_structure M ∧ fin_function_fin_equiv_combinatorics r (Ω + B.map Int.cast) = M (fin_function_fin_equiv_combinatorics r Ω) := by
  refine ⟨positive_def_preserved_under_symmetric_shift s b, ?_⟩
  obtain ⟨M, m, k⟩ := unitary_transfer_theorem d z (fun a : pair_of_rational_vectors (Fin g) =>
    (a.1, B.map Int.cast *ᵥ a.1 + a.2 + fun i => (B i i : ℚ) / 2))
    (fun a => -(a.1 ⬝ᵥ fun i => (B i i : ℚ) / 2))
    (fun a a' m => by
      simp only [pair_components_integer_iff, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub]
      refine and_congr_right fun h => ?_
      have h' := not_integer_multiple B h
      rw [add_sub_add_right_eq_sub, add_sub_add_comm, ← mulVec_sub, smul_add, ← mulVec_smul]
      exact ⟨integer_vec_add_preserves_integrality h', fun k => by simpa using integer_vec_sub_preserves_integrality k h'⟩)
    (pair_components_integer_iff.2 ⟨fun i => ⟨0, by simp⟩, fun i => ⟨B i i, by simp; ring⟩⟩)
    (fun a h => by
      obtain ⟨t, rfl⟩ := d
      choose u hu using (pair_components_integer_iff.1 h).1
      refine ⟨-∑ i, t * u i * B i i, ?_⟩
      simp only [dotProduct, Int.cast_neg, Int.cast_sum, Int.cast_mul, ← hu, mul_neg,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
      ring)
    (fun Ω s => ⟨_, 1, positive_def_preserved_under_symmetric_shift s b, one_ne_zero, fun a => by rw [theta_function_transformation_law_analytic_bounds_quadratic_forms b, one_mul]⟩)
  exact ⟨M, m, (k Ω _ 1 s fun a => by rw [theta_function_transformation_law_analytic_bounds_quadratic_forms b, one_mul]).trans (one_smul _ _)⟩

theorem diagonal_entry_scaling_existence (d : 2 ∣ r) (z : r ≠ 0) (s : symmetric_positive_definite_imaginary Ω) (i : Fin g) : ∃ (Ω' : _) (c : ℂ) (M : _), symmetric_positive_definite_imaginary Ω' ∧ monomial_map_structure M ∧
    ‖c‖ ^ 2 = ‖Ω i i‖ ∧ c ≠ 0 ∧ fin_function_fin_equiv_combinatorics r Ω' = c • M (fin_function_fin_equiv_combinatorics r Ω) := by
  have e : ∀ a : pair_of_rational_vectors (Fin g), replace_form (Function.update a.1 i (a.2 i), Function.update a.2 i (-a.1 i)) =
      (Function.update (replace_form a).1 i ((replace_form a).2 i), Function.update (replace_form a).2 i (-(replace_form a).1 i)) := by
    intro a
    ext j <;> by_cases q : j = i <;> simp [replace_form, q]
  obtain ⟨M, m, k⟩ := unitary_transfer_theorem d z (fun a : pair_of_rational_vectors (Fin g) =>
    (Function.update a.1 i (a.2 i), Function.update a.2 i (-a.1 i))) (fun _ => 0)
    (fun a a' m => by
      simp only [pair_components_integer_iff, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub]
      constructor
      · rintro ⟨h1, h2⟩
        constructor <;> intro j <;> by_cases q : j = i
        · simpa [q] using h2 i
        · simpa [q] using h1 j
        · obtain ⟨t, e⟩ := h1 i
          exact ⟨-t, by simp [q] at e ⊢; linarith⟩
        · simpa [q] using h2 j
      · rintro ⟨h1, h2⟩
        constructor <;> intro j <;> by_cases q : j = i
        · obtain ⟨t, e⟩ := h2 i
          exact ⟨-t, by simp [q] at e ⊢; linarith⟩
        · simpa [q] using h1 j
        · simpa [q] using h1 i
        · simpa [q] using h2 j)
    (pair_components_integer_iff.2 ⟨fun i => ⟨0, by simp⟩, fun i => ⟨0, by simp⟩⟩)
    (fun _ _ => ⟨0, by simp⟩)
    (fun Ω s => by
      obtain ⟨Ω', c, s', -, c0, k⟩ := theta_transformation_law_analytic_bounds_quadratic_forms s i
      exact ⟨Ω', c, s', c0, fun a => by simp [k, e, complex_exp_at_zero_equals_one]⟩)
  obtain ⟨Ω', c, s', c1, c0, k'⟩ := theta_transformation_law_analytic_bounds_quadratic_forms s i
  exact ⟨Ω', c, M, s', m, c1, c0, k Ω Ω' c s fun a => by simp [k', e, complex_exp_at_zero_equals_one]⟩

end lattice_reindexing_linear_maps.K.dual_basis_structure_galois_valuation_descent

end
