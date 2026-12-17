module
public import Proofs.automorphism_uniform_density
public import Proofs.theta_integer_matrix_transform
public import Proofs.congr_matrix_symmetry
public import Proofs.gaussian_theta_transforms_2

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

private theorem int_matrix_inverse_maps_to_ring {R : Type*} [Ring R] {U V : Matrix (Fin g) (Fin g) ℤ} (h : U * V = 1) :
    U.map ((↑) : ℤ → R) * V.map ((↑) : ℤ → R) = 1 := by
  have := congrArg (Int.castRingHom R).mapMatrix h
  rwa [map_mul, map_one] at this

private theorem imaginary_part_congruence_transform (U : Matrix (Fin g) (Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)).map Complex.im =
      (U.map ((↑) : ℤ → ℝ))ᵀ * τ.map Complex.im * U.map ((↑) : ℤ → ℝ) := by
  ext i j
  simp [Matrix.mul_apply, Complex.im_sum, Finset.sum_mul]

private theorem preserves_property_under_integer_conjugation {U V : Matrix (Fin g) (Fin g) ℤ} (hVU : V * U = 1)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ) :
    symmetric_positive_definite_complex_matrix ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)) := by
  refine ⟨?_, ?_⟩
  · have h := hτ.1
    unfold Matrix.IsSymm at h ⊢
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, h, Matrix.mul_assoc]
  · rw [imaginary_part_congruence_transform]
    have hinj : Function.Injective (U.map ((↑) : ℤ → ℝ)).mulVec := by
      intro x y hxy
      have h1 := congrArg (V.map ((↑) : ℤ → ℝ)).mulVec hxy
      simp only [Matrix.mulVec_mulVec, int_matrix_inverse_maps_to_ring hVU, Matrix.one_mulVec] at h1
      exact h1
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hτ.2.conjTranspose_mul_mul_same hinj

private def conjugation_linear_map_gaussian_theta_transformations (U : Matrix (Fin g) (Fin g) ℤ) :
    (extended_domain_as_option g → ℂ) →ₗ[ℂ] extended_domain_as_option g → ℂ where
  toFun := extend_action_with_factor (fun τ => (U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)) fun _ => 1
  map_add' x y := by
    funext o
    cases o with
    | none => simp [extend_action_with_factor]
    | some p =>
      simp only [extend_action_with_factor, Option.elim_some, Pi.add_apply, matrix_from_extended_function, matrix_from_symmetric_function, matrix_to_symmetric_form, add_smul,
        Finset.sum_add_distrib, Matrix.mul_add, Matrix.add_mul]
      split_ifs <;> simp [add_div]
  map_smul' c x := by
    funext o
    cases o with
    | none => simp [extend_action_with_factor]
    | some p =>
      simp only [extend_action_with_factor, Option.elim_some, Pi.smul_apply, matrix_from_extended_function, matrix_from_symmetric_function, matrix_to_symmetric_form,
        RingHom.id_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.smul_apply]
      split_ifs <;> ring

private theorem fderiv_of_conjugation_map (U : Matrix (Fin g) (Fin g) ℤ) (x : extended_domain_as_option g → ℂ) :
    fderiv ℂ (extend_action_with_factor (fun τ => (U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)) fun _ => 1) x =
      LinearMap.toContinuousLinearMap (conjugation_linear_map_gaussian_theta_transformations U) :=
  (LinearMap.toContinuousLinearMap (conjugation_linear_map_gaussian_theta_transformations U)).fderiv

private def int_to_fin_mod_gaussian_theta_transformations_3 (M : ℕ) [NeZero M] (x : ℤ) : Fin M := ⟨(x : ZMod M).val, ZMod.val_lt _⟩

private theorem int_to_fin_mod_congruent (M : ℕ) [NeZero M] (x : ℤ) : ((int_to_fin_mod_gaussian_theta_transformations_3 M x : ℕ) : ℤ) ≡ x [ZMOD M] := by
  rw [← ZMod.intCast_eq_intCast_iff]
  simp [int_to_fin_mod_gaussian_theta_transformations_3]

private theorem fin_eq_int_to_fin_mod_of_congruent {M : ℕ} [NeZero M] {x : Fin M} {y : ℤ} (h : ((x : ℕ) : ℤ) ≡ y [ZMOD M]) :
    x = int_to_fin_mod_gaussian_theta_transformations_3 M y := by
  rw [← ZMod.intCast_eq_intCast_iff] at h
  refine Fin.ext ?_
  simp only [int_to_fin_mod_gaussian_theta_transformations_3, ← h]
  simp [ZMod.val_natCast, Nat.mod_eq_of_lt x.2]

private def matrix_vec_mul_mod (M : ℕ) [NeZero M] (A : Matrix (Fin g) (Fin g) ℤ) (a : Fin g → Fin M) : Fin g → Fin M :=
  fun i => int_to_fin_mod_gaussian_theta_transformations_3 M ((A *ᵥ fun k => ((a k : ℕ) : ℤ)) i)

private theorem matrix_vec_mul_mod_congruent (M : ℕ) [NeZero M] (A : Matrix (Fin g) (Fin g) ℤ) (a : Fin g → Fin M)
    (i : Fin g) : ((matrix_vec_mul_mod M A a i : ℕ) : ℤ) ≡ (A *ᵥ fun k => ((a k : ℕ) : ℤ)) i [ZMOD M] :=
  int_to_fin_mod_congruent M _

private theorem matrix_mod_inverse_roundtrip (M : ℕ) [NeZero M] {A B : Matrix (Fin g) (Fin g) ℤ} (h : A * B = 1)
    (a : Fin g → Fin M) : matrix_vec_mul_mod M A (matrix_vec_mul_mod M B a) = a := by
  funext i
  symm
  refine fin_eq_int_to_fin_mod_of_congruent ?_
  have hs : (A *ᵥ fun k => ((matrix_vec_mul_mod M B a k : ℕ) : ℤ)) i ≡ (A *ᵥ B *ᵥ fun k => ((a k : ℕ) : ℤ)) i [ZMOD M] :=
    Int.ModEq.sum (s := Finset.univ) (f := fun k => A i k * ((matrix_vec_mul_mod M B a k : ℕ) : ℤ))
      (g := fun k => A i k * (B *ᵥ fun k => ((a k : ℕ) : ℤ)) k) fun k _ => (matrix_vec_mul_mod_congruent M B a k).mul_left _
  rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec] at hs
  exact hs.symm

private def perm_of_invertible_matrix (M : ℕ) [NeZero M] {A B : Matrix (Fin g) (Fin g) ℤ} (hAB : A * B = 1)
    (hBA : B * A = 1) : Equiv.Perm (Fin g → Fin M) where
  toFun := matrix_vec_mul_mod M A
  invFun := matrix_vec_mul_mod M B
  left_inv a := matrix_mod_inverse_roundtrip M hBA a
  right_inv a := matrix_mod_inverse_roundtrip M hAB a

private theorem mod_half_congruence_preserved {M : ℕ} [NeZero M] (h4 : 4 ∣ M) (A : Matrix (Fin g) (Fin g) ℤ)
    (a : Fin g → Fin M) (s : Fin g → Fin 2) (h : ∀ k, (a k : ℕ) % (M / 2) = (s k : ℕ) * (M / 4)) (j : Fin g) :
    (matrix_vec_mul_mod M A a j : ℕ) % (M / 2) = (matrix_vec_mul_mod 2 A s j : ℕ) * (M / 4) := by
  obtain ⟨m, rfl⟩ := h4
  have hm : 0 < m := by
    have := NeZero.ne (4 * m)
    omega
  have e2 : 4 * m / 2 = 2 * m := by omega
  have bounded_rational_projection_from_linear_map : 4 * m / 4 = m := by omega
  rw [e2, bounded_rational_projection_from_linear_map] at h ⊢
  have eval_homogeneous_scaling_integral_nullstellensatz : ∀ k, (s k : ℕ) * m < 2 * m := fun k => by
    have := (s k).2
    nlinarith
  have ha : ∀ k, ((a k : ℕ) : ℤ) ≡ (((s k : ℕ) * m : ℕ) : ℤ) [ZMOD ((2 * m : ℕ) : ℤ)] := fun k =>
    Int.natCast_modEq_iff.2 (by
      unfold Nat.ModEq
      rw [h k, Nat.mod_eq_of_lt (eval_homogeneous_scaling_integral_nullstellensatz k)])
  have hx : ((matrix_vec_mul_mod (4 * m) A a j : ℕ) : ℤ) ≡ (A *ᵥ fun k => ((a k : ℕ) : ℤ)) j [ZMOD ((2 * m : ℕ) : ℤ)] :=
    (matrix_vec_mul_mod_congruent (4 * m) A a j).of_dvd (Int.natCast_dvd_natCast.2 ⟨2, by ring⟩)
  have hsum : (A *ᵥ fun k => ((a k : ℕ) : ℤ)) j ≡ (m : ℤ) * (A *ᵥ fun k => ((s k : ℕ) : ℤ)) j
      [ZMOD ((2 * m : ℕ) : ℤ)] := by
    have h1 := Int.ModEq.sum (s := Finset.univ) (f := fun k => A j k * ((a k : ℕ) : ℤ))
      (g := fun k => A j k * (((s k : ℕ) * m : ℕ) : ℤ)) fun k _ => (ha k).mul_left _
    have h2 : ∑ k, A j k * (((s k : ℕ) * m : ℕ) : ℤ) = (m : ℤ) * (A *ᵥ fun k => ((s k : ℕ) : ℤ)) j := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast
      ring
    rw [← h2]
    exact h1
  have hy : (m : ℤ) * ((matrix_vec_mul_mod 2 A s j : ℕ) : ℤ) ≡ (m : ℤ) * (A *ᵥ fun k => ((s k : ℕ) : ℤ)) j
      [ZMOD ((2 * m : ℕ) : ℤ)] := by
    have := (matrix_vec_mul_mod_congruent 2 A s j).mul_left' (c := (m : ℤ))
    have e : ((2 * m : ℕ) : ℤ) = (m : ℤ) * ((2 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [e]
    exact this
  have hfin : ((matrix_vec_mul_mod (4 * m) A a j : ℕ) : ℤ) ≡ (((matrix_vec_mul_mod 2 A s j : ℕ) * m : ℕ) : ℤ)
      [ZMOD ((2 * m : ℕ) : ℤ)] := by
    have := (hx.trans hsum).trans hy.symm
    push_cast at this ⊢
    rw [mul_comm ((matrix_vec_mul_mod 2 A s j : ℕ) : ℤ) (m : ℤ)]
    exact this
  have hlt : (matrix_vec_mul_mod 2 A s j : ℕ) * m < 2 * m := by
    have := (matrix_vec_mul_mod 2 A s j).2
    nlinarith
  have := Int.natCast_modEq_iff.1 hfin
  unfold Nat.ModEq at this
  rw [this, Nat.mod_eq_of_lt hlt]

private theorem mod_two_congruence_preserved {M : ℕ} [NeZero M] (h2 : 2 ∣ M) (A : Matrix (Fin g) (Fin g) ℤ)
    (a b : Fin g → Fin M) (h : ∀ k, (a k : ℕ) % 2 = (b k : ℕ) % 2) (j : Fin g) :
    (matrix_vec_mul_mod M A a j : ℕ) % 2 = (matrix_vec_mul_mod M A b j : ℕ) % 2 := by
  have key : ∀ c : Fin g → Fin M,
      ((matrix_vec_mul_mod M A c j : ℕ) : ℤ) ≡ (A *ᵥ fun k => ((c k : ℕ) : ℤ)) j [ZMOD ((2 : ℕ) : ℤ)] := fun c =>
    (matrix_vec_mul_mod_congruent M A c j).of_dvd (Int.natCast_dvd_natCast.2 h2)
  have hab : (A *ᵥ fun k => ((a k : ℕ) : ℤ)) j ≡ (A *ᵥ fun k => ((b k : ℕ) : ℤ)) j [ZMOD ((2 : ℕ) : ℤ)] :=
    Int.ModEq.sum (s := Finset.univ) (f := fun k => A j k * ((a k : ℕ) : ℤ))
      (g := fun k => A j k * ((b k : ℕ) : ℤ)) fun k _ => (Int.natCast_modEq_iff.2 (h k)).mul_left _
  exact Int.natCast_modEq_iff.1 (((key a).trans hab).trans (key b).symm)

private theorem root_of_unity_power_neg_one {M : ℕ} (hM : 0 < M) : root_of_unity_exponential M ^ (4 * M ^ 2) = -1 := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [root_of_unity_exponential, ← Complex.exp_nat_mul]
  have e : ((4 * M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) = Real.pi * I := by
    push_cast
    field_simp
    ring
  rw [e, Complex.exp_pi_mul_I]

private theorem root_of_unity_exp_formula_gaussian_theta_transformations {M : ℕ} (hM : 0 < M) (k : ℕ) :
    root_of_unity_exponential M ^ (8 * M * k) = exp (2 * Real.pi * I / M) ^ k := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [pow_mul, root_of_unity_exponential, ← Complex.exp_nat_mul]
  congr 2
  push_cast
  field_simp

private theorem matrix_vec_mul_real_division (A : Matrix (Fin g) (Fin g) ℤ) (M : ℕ) (a : Fin g → Fin M) :
    A.map ((↑) : ℤ → ℝ) *ᵥ (fun j => ((a j : ℕ) : ℝ) / M) =
      fun j => ((A *ᵥ fun k => ((a k : ℕ) : ℤ)) j : ℝ) / M := by
  funext i
  simp [Matrix.mulVec, dotProduct, Finset.sum_div, mul_div_assoc]

private theorem transpose_matrix_vec_mul_complex_division (U : Matrix (Fin g) (Fin g) ℤ) (M : ℕ)
    (b : Fin g → Fin M) :
    (U.map ((↑) : ℤ → ℂ))ᵀ *ᵥ (fun j => (0 : Fin g → ℂ) j + ((b j : ℕ) : ℂ) / M) =
      fun j => (0 : Fin g → ℂ) j + ((Uᵀ *ᵥ fun k => ((b k : ℕ) : ℤ)) j : ℂ) / M := by
  funext i
  simp [Matrix.mulVec, dotProduct, Finset.sum_div, mul_div_assoc]

theorem unit_det_conjugation_action {M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) {U : Matrix (Fin g) (Fin g) ℤ}
    (hU : IsUnit U.det) : ∃ Γ : automorphism_data_structure g M, ∀ τ, Γ.act τ = (U.map ((↑) : ℤ → ℂ))ᵀ * τ * (U.map ((↑) : ℤ → ℂ)) := by
  classical
  have : NeZero M := ⟨hM.ne'⟩
  have hUV : U * U⁻¹ = 1 := Matrix.mul_nonsing_inv U hU
  have hVU : U⁻¹ * U = 1 := Matrix.nonsing_inv_mul U hU
  have transpose_inv_mul : Uᵀ * (U⁻¹)ᵀ = 1 := by rw [← Matrix.transpose_mul, hVU, Matrix.transpose_one]
  have inv_transpose_mul : (U⁻¹)ᵀ * Uᵀ = 1 := by rw [← Matrix.transpose_mul, hUV, Matrix.transpose_one]
  have hsym : ∀ τ : Matrix (Fin g) (Fin g) ℂ, τ.IsSymm →
      ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)).IsSymm := fun τ hτ => by
    unfold Matrix.IsSymm at hτ ⊢
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hτ, Matrix.mul_assoc]
  have h_rk_apply : ∀ τ : Matrix (Fin g) (Fin g) ℂ,
      ((U⁻¹).map ((↑) : ℤ → ℂ))ᵀ * ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)) *
        (U⁻¹).map ((↑) : ℤ → ℂ) = τ := fun τ => by
    have h1 := int_matrix_inverse_maps_to_ring (R := ℂ) hUV
    simp only [← Matrix.mul_assoc]
    rw [← Matrix.transpose_mul, h1, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_assoc, h1,
      Matrix.mul_one]
  have h_symm_matrix_prop : ∀ τ : Matrix (Fin g) (Fin g) ℂ, τ.IsSymm →
      (((U⁻¹).map ((↑) : ℤ → ℂ))ᵀ * τ * (U⁻¹).map ((↑) : ℤ → ℂ)).IsSymm := fun τ hτ => by
    unfold Matrix.IsSymm at hτ ⊢
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hτ, Matrix.mul_assoc]
  have z_solve_eq : ∀ τ : Matrix (Fin g) (Fin g) ℂ,
      (U.map ((↑) : ℤ → ℂ))ᵀ * (((U⁻¹).map ((↑) : ℤ → ℂ))ᵀ * τ * (U⁻¹).map ((↑) : ℤ → ℂ)) *
        U.map ((↑) : ℤ → ℂ) = τ := fun τ => by
    have h1 := int_matrix_inverse_maps_to_ring (R := ℂ) hVU
    simp only [← Matrix.mul_assoc]
    rw [← Matrix.transpose_mul, h1, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_assoc, h1,
      Matrix.mul_one]
  have h_admissible_representability : ∀ c : derivation_rank_kernel_structure g M, ∃ k : ℕ, ∀ (s : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ)
      (z : Fin g → ℂ),
      shifted_lattice_sum s τ (fun j => ((U⁻¹ *ᵥ fun k => ((c.1 k : ℕ) : ℤ)) j : ℝ) / M)
          (fun j => z j + ((Uᵀ *ᵥ fun k => ((c.2 k : ℕ) : ℤ)) j : ℂ) / M) =
        exp (2 * Real.pi * I / M) ^ k * rational_point_lattice_term s M τ z (matrix_vec_mul_mod M U⁻¹ c.1, matrix_vec_mul_mod M Uᵀ c.2) := by
    intro c
    obtain ⟨d, k, hd, h⟩ := modular_decomposition_gaussian_theta_transformations hM (U⁻¹ *ᵥ fun k => ((c.1 k : ℕ) : ℤ))
      (Uᵀ *ᵥ fun k => ((c.2 k : ℕ) : ℤ))
    have hdc : d = (matrix_vec_mul_mod M U⁻¹ c.1, matrix_vec_mul_mod M Uᵀ c.2) :=
      Prod.ext (funext fun j => fin_eq_int_to_fin_mod_of_congruent (hd j).1) (funext fun j => fin_eq_int_to_fin_mod_of_congruent (hd j).2)
    subst hdc
    exact ⟨k, h⟩
  choose kf hkf using h_admissible_representability
  have h_det_eq_6 : (U.map ((↑) : ℤ → ℂ)).det = root_of_unity_exponential M ^ (if U.det = 1 then 0 else 4 * M ^ 2) := by
    have e : (U.map ((↑) : ℤ → ℂ)).det = (U.det : ℂ) := (RingHom.map_det (Int.castRingHom ℂ) U).symm
    rw [e]
    rcases Int.isUnit_iff.1 hU with h | h
    · simp [h]
    · simp [h, root_of_unity_power_neg_one hM]
  have hvol : ∀ d : ℂ, d = 1 ∨ d = -1 → d = root_of_unity_exponential M ^ (if d = 1 then 0 else 4 * M ^ 2) := by
    intro d hd
    rcases hd with h | h
    · simp [h]
    · have kernel_nonzero : (-1 : ℂ) ≠ 1 := by norm_num
      simp [h, kernel_nonzero, root_of_unity_power_neg_one          hM]
  have h_scalar_det_zero := det_fderiv_congruence_is_unit hU 0
  rw [fderiv_of_conjugation_map] at h_scalar_det_zero
  refine ⟨{
    map := extend_action_with_factor (fun τ => (U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)) fun _ => 1
    contDiffOn := (congr_integer_map_smooth U).contDiffOn
    mapsTo := fun x hx => by
      change symmetric_positive_definite_complex_matrix (matrix_from_extended_function _)
      rw [extend_action_preserves_matrix hsym]
      exact preserves_property_under_integer_conjugation hVU hx
    surjOn := fun y hy => by
      change symmetric_positive_definite_complex_matrix (matrix_from_extended_function y) at hy
      refine ⟨extend_action_with_factor (fun τ => ((U⁻¹).map ((↑) : ℤ → ℂ))ᵀ * τ * (U⁻¹).map ((↑) : ℤ → ℂ)) (fun _ => 1) y, ?_, ?_⟩
      · change symmetric_positive_definite_complex_matrix (matrix_from_extended_function _)
        rw [extend_action_preserves_matrix h_symm_matrix_prop]
        exact preserves_property_under_integer_conjugation hUV hy
      · have hy' : matrix_to_symmetric_form (matrix_from_extended_function y) = fun p => y (some p) :=
          symmetric_matrix_construction_injective (symmetric_form_involutive (symmetric_matrix_construction_is_symmetric _))
        funext o
        cases o with
        | none => simp [extend_action_with_factor]
        | some p =>
          change matrix_to_symmetric_form ((U.map ((↑) : ℤ → ℂ))ᵀ * matrix_from_extended_function (extend_action_with_factor _ _ y) * U.map ((↑) : ℤ → ℂ)) p =
            y (some p)
          rw [extend_action_preserves_matrix h_symm_matrix_prop, z_solve_eq, hy']
    act := fun τ => (U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)
    factor := fun _ => 1
    matrix_commutes := fun x => extend_action_preserves_matrix hsym _ x.1
    map_none := fun x => extend_action_none_case _ _ x.1
    scalar_nonzero_from_nonzero_component := fun _ _ => one_ne_zero
    perm := Equiv.prodCongr (perm_of_invertible_matrix M hVU hUV) (perm_of_invertible_matrix M transpose_inv_mul inv_transpose_mul)
    rank_kernel_perm := Equiv.prodCongr (perm_of_invertible_matrix 2 hVU hUV) (perm_of_invertible_matrix 2 transpose_inv_mul inv_transpose_mul)
    exponent := fun c => 8 * M * kf c
    n_degree := if LinearMap.det ((LinearMap.toContinuousLinearMap (conjugation_linear_map_gaussian_theta_transformations U) :
        (extended_domain_as_option g → ℂ) →L[ℂ] extended_domain_as_option g → ℂ) : (extended_domain_as_option g → ℂ) →ₗ[ℂ] extended_domain_as_option g → ℂ) = 1 then 0
      else 4 * M ^ 2
    degree_3 := if U.det = 1 then 0 else 4 * M ^ 2
    perm_preserves_quadrant := fun a s h j =>
      ⟨mod_half_congruence_preserved h4 U⁻¹ a.1 s.1 (fun k => (h k).1) j, mod_half_congruence_preserved h4 Uᵀ a.2 s.2 (fun k => (h k).2) j⟩
    perm_preserves_parity := fun a b h j =>
      ⟨mod_two_congruence_preserved (dvd_trans ⟨2, rfl⟩ h4) U⁻¹ a.1 b.1 (fun k => (h k).1) j,
        mod_two_congruence_preserved (dvd_trans ⟨2, rfl⟩ h4) Uᵀ a.2 b.2 (fun k => (h k).2) j⟩
    gaussian_sum_scaling := fun τ hτ c => by
      have hτ' := preserves_property_under_integer_conjugation hVU hτ
      have h0 := quadratic_form_conjugation_invariance hVU hUV hτ' (fun j => ((c.1 j : ℕ) : ℝ) / M)
        (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)
      rw [h_rk_apply] at h0
      rw [theta_series_zero_linear_term, theta_series_zero_linear_term, eq_zero_gaussian_theta_transformations, eq_zero_gaussian_theta_transformations, rational_point_lattice_term, h0,
        matrix_vec_mul_real_division, transpose_matrix_vec_mul_complex_division, hkf, root_of_unity_exp_formula_gaussian_theta_transformations hM,
        mul_one]
      rfl
    determinant_factorization_via_embedding := fun τ hτ E => by
      have hτ' := preserves_property_under_integer_conjugation hVU hτ
      have height_bound_bilinear : ∀ i j, rational_point_lattice_term {j} M τ 0 (E i) = root_of_unity_exponential M ^ (8 * M * kf (E i)) *
          ∑ k, rational_point_lattice_term {k} M ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)) 0
            (matrix_vec_mul_mod M U⁻¹ (E i).1, matrix_vec_mul_mod M Uᵀ (E i).2) * (U.map ((↑) : ℤ → ℂ))ᵀ k j := by
        intro i j
        have h1 := theta_transform_under_integer_matrix hVU hUV hτ' (fun j => (((E i).1 j : ℕ) : ℝ) / M)
          (fun j => (0 : Fin g → ℂ) j + (((E i).2 j : ℕ) : ℂ) / M) j
        rw [h_rk_apply] at h1
        rw [rational_point_lattice_term, h1, matrix_vec_mul_real_division, transpose_matrix_vec_mul_complex_division,
          root_of_unity_exp_formula_gaussian_theta_transformations hM, Finset.mul_sum]
        simp only [hkf]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Matrix.transpose_apply, Matrix.map_apply]
        ring
      have h_matrix_def : (Matrix.of fun i j => rational_point_lattice_term {j} M τ 0 (E i)) = Matrix.of fun i j =>
          root_of_unity_exponential M ^ (8 * M * kf (E i)) *
            ((Matrix.of fun i k => rational_point_lattice_term {k} M ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)) 0
              (matrix_vec_mul_mod M U⁻¹ (E i).1, matrix_vec_mul_mod M Uᵀ (E i).2)) * (U.map ((↑) : ℤ → ℂ))ᵀ) i j := by
        ext i j
        rw [Matrix.of_apply, Matrix.of_apply, height_bound_bilinear, Matrix.mul_apply]
        rfl
      rw [determinant_of_column_matrix, determinant_of_column_matrix, h_matrix_def, Matrix.det_mul_column, Matrix.det_mul,
        Matrix.det_transpose, h_det_eq_6, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, one_pow, mul_one, pow_add]
      ring_nf
      rfl
    det_fderiv_eq := fun x => by
      rw [fderiv_of_conjugation_map, one_pow, mul_one]
      exact hvol _ h_scalar_det_zero }, fun τ => rfl⟩

end bounded_height_framework_2.gaussian_theta_transformations
