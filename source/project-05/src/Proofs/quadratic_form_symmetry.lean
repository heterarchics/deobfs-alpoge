import Proofs.quadratic_form_lattice_matrix

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν]

structure symmetry_data_matrix_quadratic_forms_3 (ν : Type) [Fintype ν] where
  map : phase_space_pair ν ≃ₗ[ℝ] phase_space_pair ν
  pair_to_index : (ν → ℤ) × (ν → ℤ)
  h_energy_surjective : ∀ l, ∃ l', map (cast_integer_to_real_pair l) = cast_integer_to_real_pair l'
  sym_inv_x : ∀ l, ∃ l', map.symm (cast_integer_to_real_pair l) = cast_integer_to_real_pair l'
  sym_map : ∀ a b, symplectic_form_gaussian_sum_identities (map a) (map b) = symplectic_form_gaussian_sum_identities a b

def symmetry_data_matrix_quadratic_forms_3.scaled_congruence_condition (T : symmetry_data_matrix_quadratic_forms_3 ν) (Ω W : Matrix ν ν ℂ) (κ : ℂ) : Prop :=
  κ ≠ 0 ∧ (∃ A : Matrix ν ν ℂ, A.det ^ 4 = κ ^ 8 ∧ ∀ a,
    shifted_momentum W (T.map a) = A *ᵥ shifted_momentum Ω a) ∧
    ∀ a, gauss_sum_shifted Ω a = κ * gauss_kernel_twist 1 (scaled_lattice_vector_matrix_quadratic_forms_3 2 T.pair_to_index) (gauss_sum_shifted W) (T.map a)

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ}

private theorem unit_is_two_sided_invertible {U : Matrix ν ν ℤ} (hU : IsUnit U.det) :
    ∃ U', U * U' = 1 ∧ U' * U = 1 :=
  ⟨U⁻¹, mul_nonsing_inv U hU, nonsing_inv_mul U hU⟩

private theorem matrix_map_preserves_inverse {R : Type} [CommRing R] {U U' : Matrix ν ν ℤ} (h : U * U' = 1) :
    U.map ((↑) : ℤ → R) * U'.map (↑) = 1 := by
  have h1 := map_mul (Int.castRingHom R).mapMatrix U U'
  rw [h, map_one] at h1
  exact h1.symm

omit [DecidableEq ν] in
private theorem matrix_vec_mul_coe_commute {R : Type} [CommRing R] (U : Matrix ν ν ℤ) (l : ν → ℤ) :
    (fun i => ((U *ᵥ l) i : R)) = U.map (↑) *ᵥ fun i => (l i : R) := by
  funext i
  simp [mulVec, dotProduct]

omit [DecidableEq ν] in
private theorem integer_matrix_commutes_with_rounding (U : Matrix ν ν ℤ) (x : ν → ℝ) :
    embed_real_to_complex_gaussian_sum_identities (U.map (↑) *ᵥ x) = U.map (↑) *ᵥ embed_real_to_complex_gaussian_sum_identities x := by
  funext i
  simp [embed_real_to_complex_gaussian_sum_identities, mulVec, dotProduct]

private theorem symmetric_matrix_quadratic_form_parity_matrix_quadratic_forms_3 {S : Matrix ν ν ℤ} (hS : S.IsSymm) (l : ν → ℤ) :
    Even (l ⬝ᵥ S *ᵥ l - l ⬝ᵥ S.diag) := by
  let f : ν × ν → ZMod 2 :=
    fun p => l p.1 * (S p.1 p.2 * l p.2) - if p.1 = p.2 then (l p.1 * S p.1 p.2 : ZMod 2) else 0
  have h : ∑ p, f p = 0 := by
    refine Finset.sum_involution (fun p _ => p.swap) (fun p _ => ?_) (fun p _ hp e => hp ?_)
      (fun _ _ => Finset.mem_univ _) fun _ _ => rfl
    · have : f p.swap = f p := by
        simp only [f, Prod.fst_swap, Prod.snd_swap, hS.apply p.1 p.2]
        obtain h | h := eq_or_ne p.1 p.2
        · simp only [h]
        · rw [ite_eq_right h, ite_eq_right h.symm]
          ring
      rw [this, CharTwo.add_self_eq_zero]
    · have h : p.2 = p.1 := congrArg Prod.fst e
      simp only [f, h, ite_true]
      generalize (l p.1 : ZMod 2) = x
      generalize (S p.1 p.1 : ZMod 2) = y
      revert x y
      decide
  rw [← ZMod.intCast_eq_zero_iff_even, ← h, Fintype.sum_prod_type]
  simp [f, dotProduct, mulVec, Finset.mul_sum]

omit [Fintype ν] [DecidableEq ν] in
theorem add_symm_integer_preserves_positive_definite (h : valid_kahler_potential Ω) {S : Matrix ν ν ℤ} (hS : S.IsSymm) :
    valid_kahler_potential (Ω + S.map (↑)) := by
  refine ⟨h.1.add (hS.map _), ?_⟩
  convert h.2 using 1
  ext i j
  simp

theorem conjugate_unimodular_preserves_positive_definite (h : valid_kahler_potential Ω) {U : Matrix ν ν ℤ} (hU : IsUnit U.det) :
    valid_kahler_potential ((U.map (↑))ᵀ * Ω * U.map (↑)) := by
  obtain ⟨U', h1, h2⟩ := unit_is_two_sided_invertible hU
  refine ⟨?_, ?_⟩
  · rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, h.1.eq, Matrix.mul_assoc]
  · have h3 : Function.Injective (U.map ((↑) : ℤ → ℝ)).mulVec := fun x y e => by
      simpa [mulVec_mulVec, matrix_map_preserves_inverse h2] using congrArg (U'.map ((↑) : ℤ → ℝ)).mulVec e
    convert h.2.conjTranspose_mul_mul_same h3 using 1
    ext i j
    simp [mul_apply, Finset.sum_mul]

omit [Fintype ν] [DecidableEq ν] in
theorem exists_positive_definite_decomposition_symm (h : valid_kahler_potential Ω) {S : Matrix ν ν ℤ} (hS : S.IsSymm) :
    ∃ W : Matrix ν ν ℂ, valid_kahler_potential W ∧ W + S.map (↑) = Ω := by
  refine ⟨_, add_symm_integer_preserves_positive_definite h hS.neg, ?_⟩
  ext i j
  simp

theorem exists_positive_definite_decomposition_congruence (h : valid_kahler_potential Ω) {U : Matrix ν ν ℤ} (hU : IsUnit U.det) :
    ∃ W : Matrix ν ν ℂ, valid_kahler_potential W ∧ (U.map (↑))ᵀ * W * U.map (↑) = Ω := by
  obtain ⟨U', h1, h2⟩ := unit_is_two_sided_invertible hU
  refine ⟨_, conjugate_unimodular_preserves_positive_definite h (isUnit_det_of_left_inverse h1), ?_⟩
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, Matrix.mul_assoc, matrix_map_preserves_inverse h2,
    transpose_one,
    Matrix.one_mul, Matrix.mul_one]

theorem exists_tame_bound_symm_shift {S : Matrix ν ν ℤ} (hS : S.IsSymm) :
    ∃ T : symmetry_data_matrix_quadratic_forms_3 ν, ∀ Ω : Matrix ν ν ℂ, valid_kahler_potential Ω → T.scaled_congruence_condition Ω (Ω + S.map (↑)) 1 := by
  let R : Matrix ν ν ℝ := S.map (↑)
  let T : symmetry_data_matrix_quadratic_forms_3 ν :=
    { map :=
        { toFun := fun a => (a.1, a.2 - R *ᵥ a.1)
          invFun := fun a => (a.1, a.2 + R *ᵥ a.1)
          map_add' := fun a b => Prod.ext rfl (by
            simp only [Prod.fst_add, Prod.snd_add, mulVec_add]; abel)
          map_smul' := fun c a => Prod.ext rfl (by simp [mulVec_smul, smul_sub])
          left_inv := fun a => by simp
          right_inv := fun a => by simp }
      pair_to_index := (0, -S.diag)
      h_energy_surjective := fun l => ⟨(l.1, l.2 - S *ᵥ l.1), Prod.ext rfl (by
        funext i
        simp [cast_integer_to_real_pair, R, mulVec, dotProduct])⟩
      sym_inv_x := fun l => ⟨(l.1, l.2 + S *ᵥ l.1), Prod.ext rfl (by
        funext i
        change (cast_integer_to_real_pair l).2 i + (R *ᵥ (cast_integer_to_real_pair l).1) i = _
        simp [cast_integer_to_real_pair, R, mulVec, dotProduct])⟩
      sym_map := fun a b => by
        have h : a.1 ⬝ᵥ R *ᵥ b.1 = (R *ᵥ a.1) ⬝ᵥ b.1 := by
          rw [dotProduct_mulVec, ← mulVec_transpose, (hS.map _ : R.IsSymm).eq]
        simp [symplectic_form_gaussian_sum_identities, h] }
  refine ⟨T, fun Ω _ => ?_⟩
  have hper : ∀ a, shifted_momentum (Ω + S.map (↑)) (T.map a) = shifted_momentum Ω a := fun a => by
    change (Ω + S.map (↑)) *ᵥ embed_real_to_complex_gaussian_sum_identities a.1 + embed_real_to_complex_gaussian_sum_identities
      (a.2 - R *ᵥ a.1) = Ω *ᵥ embed_real_to_complex_gaussian_sum_identities a.1 + embed_real_to_complex_gaussian_sum_identities a.2
    rw [sub_eq_add_neg, complex_map_additive, complex_map_neg, integer_matrix_commutes_with_rounding, add_mulVec]
    abel
  refine ⟨one_ne_zero, ⟨1, by simp, fun a => by rw [hper, one_mulVec]⟩, fun a => ?_⟩
  let d : ν → ℂ := fun i => (S i i : ℂ) / 2
  have h1 : shifted_momentum (Ω + S.map (↑)) (scaled_lattice_vector_matrix_quadratic_forms_3 2 T.pair_to_index) = -d := by
    funext i
    simp [shifted_momentum, scaled_lattice_vector_matrix_quadratic_forms_3, T, cast_integer_to_real_pair, embed_real_to_complex_gaussian_sum_identities, d, mulVec, dotProduct,
      div_eq_inv_mul]
  have h2 : (T.map a + scaled_lattice_vector_matrix_quadratic_forms_3 2 T.pair_to_index).1 = a.1 := by
    funext i
    simp [scaled_lattice_vector_matrix_quadratic_forms_3, T, cast_integer_to_real_pair]
  have h3 : ((symplectic_form_gaussian_sum_identities (scaled_lattice_vector_matrix_quadratic_forms_3 2 T.pair_to_index) (T.map a) : ℝ) : ℂ) = embed_real_to_complex_gaussian_sum_identities a.1 ⬝ᵥ d := by
    simp [symplectic_form_gaussian_sum_identities, scaled_lattice_vector_matrix_quadratic_forms_3, T, cast_integer_to_real_pair, embed_real_to_complex_gaussian_sum_identities, d, dotProduct, div_eq_inv_mul,
      mul_comm]
  have h4 : gauss_sum_theta (Ω + S.map (↑)) (shifted_momentum Ω a + -d) = gauss_sum_theta Ω
    (shifted_momentum Ω a) := tsum_congr fun l => by
    obtain ⟨k, hk⟩ := symmetric_matrix_quadratic_form_parity_matrix_quadratic_forms_3 hS l
    have h5 : (fun i => (l i : ℂ)) ⬝ᵥ S.map (↑) *ᵥ (fun i => (l i : ℂ)) - (fun i =>
      (l i : ℂ)) ⬝ᵥ (2 • d) = 2 * k := by
      have reduction_coordinate_height_dichotomy : 2 • d = fun i => (S i i : ℂ) :=
        funext fun i => by simp only [d, Pi.smul_apply, nsmul_eq_mul]; ring
      rw [reduction_coordinate_height_dichotomy]
      simpa [dotProduct, mulVec, two_mul] using congrArg ((↑) : ℤ → ℂ) hk
    rw [← mul_one (complex_exponential_factor (_ ⬝ᵥ (Ω *ᵥ _ + _))), ← complex_exp_even_integer k, ← is_additive_to_multiplicative, ← h5]
    congr 1
    simp only [add_mulVec, dotProduct_add, smul_add, smul_neg, dotProduct_neg]
    ring
  rw [one_mul, gauss_kernel_twist, gauss_sum_shifted, gauss_sum_shifted, bilinear_form_additive_gaussian_sum_identities, hper, h1, h2, h3, h4,
    ← mul_assoc, ← is_additive_to_multiplicative]
  congr 2
  simp

theorem exists_tame_bound_unimodular_congruence {U : Matrix ν ν ℤ} (hU : IsUnit U.det) :
    ∃ T : symmetry_data_matrix_quadratic_forms_3 ν, ∀ Ω : Matrix ν ν ℂ, valid_kahler_potential Ω →
      T.scaled_congruence_condition Ω ((U.map (↑))ᵀ * Ω * U.map (↑)) 1 := by
  obtain ⟨U', h1, h2⟩ := unit_is_two_sided_invertible hU
  let R : Matrix ν ν ℝ := U.map (↑)
  let R' : Matrix ν ν ℝ := U'.map (↑)
  have h3 : R * R' = 1 := matrix_map_preserves_inverse h1
  have h4 : R' * R = 1 := matrix_map_preserves_inverse h2
  let T : symmetry_data_matrix_quadratic_forms_3 ν :=
    { map :=
        { toFun := fun a => (R' *ᵥ a.1, Rᵀ *ᵥ a.2)
          invFun := fun a => (R *ᵥ a.1, R'ᵀ *ᵥ a.2)
          map_add' := fun a b => Prod.ext (mulVec_add ..) (mulVec_add ..)
          map_smul' := fun c a => Prod.ext (mulVec_smul ..) (mulVec_smul ..)
          left_inv := fun a => by
            simp only [mulVec_mulVec, ← transpose_mul, h3, transpose_one, one_mulVec]
          right_inv := fun a => by
            simp only [mulVec_mulVec, ← transpose_mul, h4, transpose_one, one_mulVec] }
      pair_to_index := 0
      h_energy_surjective := fun l => ⟨(U' *ᵥ l.1, Uᵀ *ᵥ l.2),
        Prod.ext (matrix_vec_mul_coe_commute U' l.1).symm (matrix_vec_mul_coe_commute Uᵀ l.2).symm⟩
      sym_inv_x := fun l => ⟨(U *ᵥ l.1, U'ᵀ *ᵥ l.2),
        Prod.ext (matrix_vec_mul_coe_commute U l.1).symm (matrix_vec_mul_coe_commute U'ᵀ l.2).symm⟩
      sym_map := fun a b => by
        have h : ∀ x y : ν → ℝ, (R' *ᵥ x) ⬝ᵥ (Rᵀ *ᵥ y) = x ⬝ᵥ y := fun x y => by
          rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, h3, one_mulVec]
        change (R' *ᵥ a.1) ⬝ᵥ (Rᵀ *ᵥ b.2) - (Rᵀ *ᵥ a.2) ⬝ᵥ (R' *ᵥ b.1) = _
        rw [h, dotProduct_comm (Rᵀ *ᵥ a.2), h, symplectic_form_gaussian_sum_identities, dotProduct_comm b.1] }
  refine ⟨T, fun Ω _ => ?_⟩
  have hper : ∀ a, shifted_momentum ((U.map (↑))ᵀ * Ω * U.map (↑)) (T.map a) =
    (U.map (↑))ᵀ *ᵥ shifted_momentum Ω a := fun a => by
    change _ *ᵥ embed_real_to_complex_gaussian_sum_identities (R' *ᵥ a.1) + embed_real_to_complex_gaussian_sum_identities (Uᵀ.map (↑) *ᵥ a.2) = _
    rw [integer_matrix_commutes_with_rounding, integer_matrix_commutes_with_rounding, mulVec_mulVec, Matrix.mul_assoc, matrix_map_preserves_inverse h1,
      Matrix.mul_one, shifted_momentum, mulVec_add,
      mulVec_mulVec, transpose_map]
  refine ⟨one_ne_zero, ⟨(U.map (↑))ᵀ, ?_, hper⟩, fun a => ?_⟩
  · rw [det_transpose, ← Int.cast_det]
    rcases Int.isUnit_iff.1 hU with h | h <;> rw [h] <;> norm_num
  · have h5 : scaled_lattice_vector_matrix_quadratic_forms_3 2 T.pair_to_index = 0 := by
      ext i <;> simp [scaled_lattice_vector_matrix_quadratic_forms_3, T, cast_integer_to_real_pair]
    have reduction_coordinate_height_dichotomy : embed_real_to_complex_gaussian_sum_identities (T.map a).1 ⬝ᵥ (U.map (↑))ᵀ *ᵥ shifted_momentum Ω a = embed_real_to_complex_gaussian_sum_identities a.1 ⬝ᵥ
      shifted_momentum Ω a := by
      change embed_real_to_complex_gaussian_sum_identities (R' *ᵥ a.1) ⬝ᵥ _ = _
      rw [integer_matrix_commutes_with_rounding, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, matrix_map_preserves_inverse h1,
        one_mulVec]
    let e : (ν → ℤ) ≃ (ν → ℤ) :=
      ⟨U.mulVec, U'.mulVec, fun l => by rw [mulVec_mulVec, h2, one_mulVec],
        fun l => by rw [mulVec_mulVec, h1, one_mulVec]⟩
    have h7 : gauss_sum_theta ((U.map (↑))ᵀ * Ω * U.map (↑)) ((U.map (↑))ᵀ *ᵥ shifted_momentum Ω a) =
      gauss_sum_theta Ω (shifted_momentum Ω a) := by
      refine Eq.trans (tsum_congr fun l => ?_) (e.tsum_eq _)
      change _ = complex_exponential_factor ((fun i => ((U *ᵥ l) i : ℂ)) ⬝ᵥ (Ω *ᵥ (fun i => ((U *ᵥ l) i : ℂ)) + _))
      rw [matrix_vec_mul_coe_commute, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_smul, ← mulVec_add,
        dotProduct_mulVec,
        vecMul_transpose, mulVec_mulVec]
    rw [one_mul, gauss_kernel_twist, h5, add_zero, gauss_sum_shifted, gauss_sum_shifted, hper, reduction_coordinate_height_dichotomy, h7]
    simp [symplectic_form_gaussian_sum_identities, complex_exp_zero]

end matrix_quadratic_forms

end
