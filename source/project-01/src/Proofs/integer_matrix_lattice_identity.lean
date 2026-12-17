import Proofs.alternating_decomposition
import Mathlib.Analysis.Complex.Cardinality

namespace matrix_quadratic_forms_2

open Matrix

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E e : Matrix κ κ ℤ} {N t k g : ℕ}

theorem idempotent_matrix_is_invertible (he : e * e = e) :
    ∃ (r : ℕ) (A : Matrix (Fin r) κ ℤ) (B : Matrix κ (Fin r) ℤ), B * A = e ∧ A * B = 1 := by
  obtain ⟨r, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ κ) (LinearMap.range e.mulVecLin)
  let a : (κ → ℤ) →ₗ[ℤ] (Fin r → ℤ) := b.equivFun.toLinearMap ∘ₗ e.mulVecLin.rangeRestrict
  let c : (Fin r → ℤ) →ₗ[ℤ] (κ → ℤ) := (LinearMap.range e.mulVecLin).subtype ∘ₗ b.equivFun.symm.toLinearMap
  refine ⟨r, LinearMap.toMatrix' a, LinearMap.toMatrix' c, ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp]
    have : c ∘ₗ a = Matrix.toLin' e := by
      refine LinearMap.ext fun x => ?_
      simp [a, c, Matrix.toLin'_apply]
    rw [this, LinearMap.toMatrix'_toLin']
  · rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    congr 1
    refine LinearMap.ext fun x => ?_
    have : e.mulVecLin.rangeRestrict (c x) = b.equivFun.symm x := by
      obtain ⟨y, hy⟩ := (b.equivFun.symm x).2
      refine Subtype.ext ?_
      change e *ᵥ (b.equivFun.symm x).1 = _
      rw [← hy, mulVecLin_apply, mulVec_mulVec, he]
    change b.equivFun (e.mulVecLin.rangeRestrict (c x)) = x
    rw [this, LinearEquiv.apply_symm_apply]

theorem membership_in_orbit_characterization {Ω : Matrix (Fin g) (Fin g) ℂ} {z : Fin g → ℂ} :
    z ∈ lattice_from_period_matrix_abelian_variety_classification Ω ↔ ∃ m : Fin g ⊕ Fin g → ℤ, extend_omega Ω *ᵥ (fun i => (m i : ℂ)) = z := Iff.rfl

omit [DecidableEq κ] in
theorem star_analytic_gauge_data.map_gl_mul_inv {P : Matrix (Fin g) κ ℂ} (p : star_analytic_gauge_data P j) {ι : Type} {X Y : Matrix κ ι ℝ}
    (h : P * X.map ((↑) : ℝ → ℂ) = P * Y.map ((↑) : ℝ → ℂ)) : X = Y := by
  ext a b
  refine congrFun (p.2.1 (a₁ := fun i => X i b) (a₂ := fun i => Y i b) ?_) a
  funext c
  exact congrFun (congrFun h c) b

theorem star_analytic_gauge_data.special_index_squares_to_negative_one {P : Matrix (Fin g) κ ℂ} (p : star_analytic_gauge_data P j) : j * j = -1 := by
  refine p.map_gl_mul_inv ?_
  have h1 : (j * j).map ((↑) : ℝ → ℂ) = j.map ((↑) : ℝ → ℂ) * j.map ((↑) : ℝ → ℂ) :=
    Matrix.map_mul (f := Complex.ofRealHom)
  have h2 : (-1 : Matrix κ κ ℝ).map ((↑) : ℝ → ℂ) = -1 := by
    ext a b
    by_cases h : a = b <;> simp [h]
  rw [h1, h2, ← Matrix.mul_assoc, p.1, Matrix.smul_mul, p.1, smul_smul]
  simp

theorem countable_lattice_fixed_point_is_identity {Λ : AddSubgroup (Fin g → ℂ)} (c : (Λ : Set (Fin g → ℂ)).Countable)
    {T : Matrix (Fin g) (Fin g) ℂ} (h : ∀ z, T *ᵥ z - z ∈ Λ) : T = 1 := by
  refine Matrix.ext_iff_mulVec.2 fun z => ?_
  by_contra hz
  rw [one_mulVec, ← sub_eq_zero] at hz
  have inj : Function.Injective fun s : ℂ => s • (T *ᵥ z - z) := smul_left_injective ℂ hz
  have : (Set.univ : Set ℂ).Countable := by
    refine (c.preimage_of_injOn (f := fun s : ℂ => s • (T *ᵥ z - z)) inj.injOn).mono fun s _ => ?_
    have := h (s • z)
    rwa [mulVec_smul, ← smul_sub] at this
  exact not_countable_complex this

theorem rectangular_lattice_product_is_identity {h : ℕ} {Λ : AddSubgroup (Fin g → ℂ)} (c : (Λ : Set (Fin g → ℂ)).Countable)
    {M : Matrix (Fin h) (Fin g) ℂ} {Q : Matrix (Fin g) (Fin h) ℂ} (H : ∀ z, Q *ᵥ M *ᵥ z - z ∈ Λ) : Q * M = 1 :=
  countable_lattice_fixed_point_is_identity c fun z => mulVec_mulVec z Q M ▸ H z

section section_name_68

variable {α β γ : Type} [Fintype β]

theorem int_matrix_map_mul_matrix_quadratic_forms_2 (R : Type) [Ring R] (X : Matrix α β ℤ) (Y : Matrix β γ ℤ) :
    (X * Y).map ((↑) : ℤ → R) = X.map ((↑) : ℤ → R) * Y.map ((↑) : ℤ → R) :=
  Matrix.map_mul (f := Int.castRingHom R)

theorem real_matrix_map_commutes_with_mul (X : Matrix α β ℝ) (Y : Matrix β γ ℝ) :
    (X * Y).map ((↑) : ℝ → ℂ) = X.map ((↑) : ℝ → ℂ) * Y.map ((↑) : ℝ → ℂ) :=
  Matrix.map_mul (f := Complex.ofRealHom)

omit [Fintype β] in
theorem integer_to_complex_via_real_embedding (X : Matrix α β ℤ) : (X.map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) = X.map (↑) := by
  ext; simp

theorem integer_matrix_vec_mul_commutes_with_embedding (X : Matrix α β ℤ) (x : β → ℝ) :
    X.map ((↑) : ℤ → ℂ) *ᵥ (fun i => (x i : ℂ)) = fun i => ((X.map ((↑) : ℤ → ℝ) *ᵥ x) i : ℂ) := by
  ext; simp [mulVec, dotProduct]

theorem integer_matrix_vec_mul_commutes_with_ring_map (R : Type) [Ring R] (X : Matrix α β ℤ) (x : β → ℤ) :
    X.map ((↑) : ℤ → R) *ᵥ ((↑) ∘ x) = (↑) ∘ (X *ᵥ x) := by
  ext; simp [mulVec, dotProduct]

end section_name_68

theorem star_analytic_gauge_data.lattice_membership_via_factorization {P : Matrix (Fin g) κ ℂ} {Λ : AddSubgroup (Fin g → ℂ)} (p : star_analytic_gauge_data P j)
    (alt : Eᵀ = -E) (pos : (jᵀ * E.map ((↑) : ℤ → ℝ)).PosDef) (lattice_span : ∀ z, z ∈ Λ ↔ ∃ m : κ → ℤ, P *ᵥ ((↑) ∘ m) = z)
    (ker : ∀ (x : κ → ℝ) (y : κ → ℤ), E.map (↑) *ᵥ x = (↑) ∘ y → ∃ z : κ → ℤ, k • x = (↑) ∘ z) :
    lattice_approximation_property_matrix_quadratic_forms Λ k := by
  obtain ⟨Ω, M, C, sym_implies, hM, hP, hE⟩ := full_factorization_with_polarization p alt pos
  have inj : Function.Injective M.mulVec := mulVec_injective_iff_isUnit.2
    ((isUnit_iff_isUnit_det M).2 (isUnit_iff_ne_zero.2 hM))
  refine ⟨Ω, M, sym_implies, hM, fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨m, hm⟩ := (lattice_span _).1 hz
    rw [← hP, ← mulVec_mulVec, ← mulVec_mulVec, integer_matrix_vec_mul_commutes_with_ring_map] at hm
    exact ⟨C *ᵥ m, inj hm⟩
  · obtain ⟨m, rfl⟩ := membership_in_orbit_characterization.1 hz
    obtain ⟨x, hx⟩ := p.2.2 (M *ᵥ extend_omega Ω *ᵥ fun i => (m i : ℂ))
    obtain ⟨j', p', -⟩ := polarized_implies_complex_structure_exists sym_implies
    have hx' : P *ᵥ (fun i => (x i : ℂ)) = M *ᵥ extend_omega Ω *ᵥ fun i => (m i : ℂ) := hx
    have hC : C.map ((↑) : ℤ → ℝ) *ᵥ x = (↑) ∘ m := by
      rw [← hP, ← mulVec_mulVec, ← mulVec_mulVec, integer_matrix_vec_mul_commutes_with_embedding] at hx'
      refine p'.2.1 ?_
      simpa using inj hx'
    obtain ⟨w, hw⟩ := ker x ((Cᵀ * -J (Fin g) ℤ) *ᵥ m) (by
      rw [← hE, int_matrix_map_mul_matrix_quadratic_forms_2, ← mulVec_mulVec x, hC, integer_matrix_vec_mul_commutes_with_ring_map])
    refine (lattice_span _).2 ⟨w, ?_⟩
    rw [← hx', ← mulVec_smul]
    congr 1
    funext i
    have := congrFun hw i
    simp only [Pi.smul_apply, nsmul_eq_mul, Function.comp_apply] at this ⊢
    exact_mod_cast this.symm

theorem star_analytic_gauge_data.eigenvector_int_matrix_relation {Ω T : Matrix (Fin g) (Fin g) ℂ} {j} (p : star_analytic_gauge_data (extend_omega Ω) j)
    (hT : ∀ z ∈ lattice_from_period_matrix_abelian_variety_classification Ω, T *ᵥ z ∈ lattice_from_period_matrix_abelian_variety_classification Ω) :
    ∃ e ∈ integer_centralizer_subring j, extend_omega Ω * e.map ((↑) : ℤ → ℂ) = T * extend_omega Ω := by
  choose m hm using fun a => membership_in_orbit_characterization.1 (hT _ (membership_in_orbit_characterization.2 ⟨Pi.single a 1, rfl⟩))
  have he : extend_omega Ω * (Matrix.of fun a b => m b a).map ((↑) : ℤ → ℂ) = T * extend_omega Ω := by
    ext a b
    have := congrFun (hm b) a
    rw [mulVec_mulVec] at this
    simpa [mulVec, dotProduct, Pi.single_apply, Matrix.mul_apply] using this
  generalize (Matrix.of fun a b => m b a) = e at he
  refine ⟨e, Subring.mem_comap.2 (Subring.mem_centralizer_iff.2 fun x hx => ?_), he⟩
  obtain rfl : j = x := hx.symm
  change j * e.map ((↑) : ℤ → ℝ) = e.map ((↑) : ℤ → ℝ) * j
  refine p.map_gl_mul_inv ?_
  rw [real_matrix_map_commutes_with_mul, real_matrix_map_commutes_with_mul, integer_to_complex_via_real_embedding, ← Matrix.mul_assoc, ← Matrix.mul_assoc, he, p.1,
    Matrix.smul_mul, he, Matrix.mul_assoc, p.1, Matrix.mul_smul]

theorem pos_def_from_semidef_and_kernel (sq : j * j = -1) (k₀ : k ≠ 0) (posSemidef_2 : (jᵀ * E.map ((↑) : ℤ → ℝ)).PosSemidef)
    (ker : ∀ (x : κ → ℝ) (y : κ → ℤ), E.map (↑) *ᵥ x = (↑) ∘ y → ∃ z : κ → ℤ, k • x = (↑) ∘ z) :
    (jᵀ * E.map ((↑) : ℤ → ℝ)).PosDef := by
  refine posSemidef_2.posDef_iff_isUnit.2 (IsUnit.mul ?_ (mulVec_injective_iff_isUnit.1 ?_))
  · rw [isUnit_transpose]
    exact isUnit_of_mul_isUnit_left (sq ▸ isUnit_one.neg)
  · refine (injective_iff_map_eq_zero (E.map ((↑) : ℤ → ℝ)).mulVecLin).2 fun x hx => ?_
    funext i
    by_contra hi
    have hi' : x i ≠ 0 := hi
    have k' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
    obtain ⟨z, hz⟩ := ker ((2 * k * x i)⁻¹ • x) 0 (by
      rw [mulVec_smul, ← mulVecLin_apply, hx]; ext; simp)
    have h := congrFun hz i
    simp only [Pi.smul_apply, nsmul_eq_mul, smul_eq_mul, Function.comp_apply] at h
    have : (1 : ℝ) = 2 * z i := by rw [← h]; field_simp
    have : (1 : ℤ) = 2 * z i := by exact_mod_cast this
    omega

theorem lattice_membership_via_idempotent {h : ℕ} {Λ : AddSubgroup (Fin g → ℂ)} {Ω : Matrix (Fin h) (Fin h) ℂ}
    {M : Matrix (Fin h) (Fin g) ℂ} {Q : Matrix (Fin g) (Fin h) ℂ} (n_count : Q * M = 1)
    (hQ : ∀ z ∈ lattice_from_period_matrix_abelian_variety_classification Ω, Q *ᵥ z ∈ Λ) (hM : ∀ z, z ∈ Λ ↔ M *ᵥ z ∈ lattice_from_period_matrix_abelian_variety_classification Ω) {j}
    (p : star_analytic_gauge_data (extend_omega Ω) j) (k₀ : k ≠ 0)
    (all : ∀ e ∈ integer_centralizer_subring j, e * e = e → divisibility_condition_matrix_quadratic_forms j e k) : lattice_approximation_property_matrix_quadratic_forms Λ k := by
  obtain ⟨e, e_anticommutation, he⟩ := p.eigenvector_int_matrix_relation (T := M * Q) fun z hz => by
    rw [← mulVec_mulVec]; exact (hM _).1 (hQ z hz)
  set P := extend_omega Ω with hP
  have h_minimal_poly : Q * P * e.map ((↑) : ℤ → ℂ) = Q * P := by
    rw [Matrix.mul_assoc, he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, n_count, Matrix.one_mul]
  have idem : e * e = e := by
    refine Matrix.map_injective (Int.cast_injective (α := ℝ)) (p.map_gl_mul_inv ?_)
    change _ * Matrix.map (Matrix.map _ _) _ = _ * Matrix.map (Matrix.map _ _) _
    rw [integer_to_complex_via_real_embedding, integer_to_complex_via_real_embedding, int_matrix_map_mul_matrix_quadratic_forms_2, ← Matrix.mul_assoc, he, Matrix.mul_assoc M,
      Matrix.mul_assoc M, h_minimal_poly]
  obtain ⟨G, alt, valuation_bound_by_exp, posSemidef_2, ker⟩ := all e e_anticommutation idem
  obtain ⟨r, A, B, integral_element_in_integral_closure_valuation_integral_closure, AB⟩ := idempotent_matrix_is_invertible idem
  have eB : e * B = B := by rw [← integral_element_in_integral_closure_valuation_integral_closure, Matrix.mul_assoc, AB, Matrix.mul_one]
  have gb_result : eᵀ * G = G := by
    have := congrArg transpose valuation_bound_by_exp
    rwa [transpose_mul, alt, Matrix.mul_neg, neg_inj] at this
  have matrix_product_eq_id : ∀ x : Fin r → ℝ, A.map ((↑) : ℤ → ℝ) *ᵥ B.map ((↑) : ℤ → ℝ) *ᵥ x = x := fun x => by
    rw [mulVec_mulVec, ← int_matrix_map_mul_matrix_quadratic_forms_2, AB, Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]
  have e_map_mul_eq : ∀ x : Fin r → ℝ, e.map ((↑) : ℤ → ℝ) *ᵥ B.map ((↑) : ℤ → ℝ) *ᵥ x = B.map ((↑) : ℤ → ℝ) *ᵥ x :=
    fun x => by rw [mulVec_mulVec, ← int_matrix_map_mul_matrix_quadratic_forms_2, eB]
  have h_map_eq_4 : ∀ (x : Fin r → ℝ) (y : _ → ℤ), G.map (↑) *ᵥ B.map (↑) *ᵥ x = ((↑) : ℤ → ℝ) ∘ y →
      ∃ z : Fin r → ℤ, k • x = (↑) ∘ z := fun x y hy => by
    obtain ⟨z, hz⟩ := ker _ y hy
    refine ⟨A *ᵥ z, ?_⟩
    rw [← integer_matrix_vec_mul_commutes_with_ring_map, ← hz, e_map_mul_eq, mulVec_smul, matrix_product_eq_id]
  have affine_transform : star_analytic_gauge_data (Q * P * B.map ((↑) : ℤ → ℂ)) (A.map ((↑) : ℤ → ℝ) * j * B.map ((↑) : ℤ → ℝ)) := by
    refine ⟨?_, fun x y hxy => ?_, fun z => ?_⟩
    · rw [real_matrix_map_commutes_with_mul, real_matrix_map_commutes_with_mul, integer_to_complex_via_real_embedding, integer_to_complex_via_real_embedding, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, Matrix.mul_assoc (Q * P), ← int_matrix_map_mul_matrix_quadratic_forms_2, integral_element_in_integral_closure_valuation_integral_closure, h_minimal_poly, Matrix.mul_assoc Q, p.1,
        Matrix.mul_smul, Matrix.smul_mul]
    · have key : ∀ x : Fin r → ℝ, M *ᵥ (Q * P * B.map ((↑) : ℤ → ℂ)) *ᵥ (fun i => (x i : ℂ)) =
          P *ᵥ fun i => ((B.map ((↑) : ℤ → ℝ) *ᵥ x) i : ℂ) := fun x => by
        rw [mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← he, Matrix.mul_assoc, ← int_matrix_map_mul_matrix_quadratic_forms_2, eB,
          ← mulVec_mulVec, integer_matrix_vec_mul_commutes_with_embedding]
      have := congrArg (M *ᵥ ·) hxy
      simp only [key] at this
      rw [← matrix_product_eq_id x, ← matrix_product_eq_id y, p.2.1 this]
    · obtain ⟨y, hy⟩ := p.2.2 (M *ᵥ z)
      refine ⟨A.map ((↑) : ℤ → ℝ) *ᵥ y, ?_⟩
      have hy' : P *ᵥ (fun i => (y i : ℂ)) = M *ᵥ z := hy
      change _ *ᵥ (fun i => ((A.map ((↑) : ℤ → ℝ) *ᵥ y) i : ℂ)) = z
      rw [← integer_matrix_vec_mul_commutes_with_embedding, mulVec_mulVec, Matrix.mul_assoc (Q * P), ← int_matrix_map_mul_matrix_quadratic_forms_2, integral_element_in_integral_closure_valuation_integral_closure, h_minimal_poly,
        ← mulVec_mulVec, hy', mulVec_mulVec, n_count, one_mulVec]
  have AE : Aᵀ * (Bᵀ * G * B) = G * B := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, integral_element_in_integral_closure_valuation_integral_closure, gb_result]
  have h_matrix_vector_eq : ∀ (x : Fin r → ℝ) (y : Fin r → ℤ), (Bᵀ * G * B).map (↑) *ᵥ x = ((↑) : ℤ → ℝ) ∘ y →
      ∃ z : Fin r → ℤ, k • x = (↑) ∘ z := fun x y hy => h_map_eq_4 x (Aᵀ *ᵥ y) (by
    rw [mulVec_mulVec, ← int_matrix_map_mul_matrix_quadratic_forms_2, ← AE, int_matrix_map_mul_matrix_quadratic_forms_2, ← mulVec_mulVec x, hy, integer_matrix_vec_mul_commutes_with_ring_map])
  refine affine_transform.lattice_membership_via_factorization (E := Bᵀ * G * B) ?_ (pos_def_from_semidef_and_kernel affine_transform.special_index_squares_to_negative_one k₀ ?_ h_matrix_vector_eq) (fun z => ?_) h_matrix_vector_eq
  · rw [transpose_mul, transpose_mul, transpose_transpose, alt, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  · have := posSemidef_2.conjTranspose_mul_mul_same (B.map ((↑) : ℤ → ℝ))
    rw [conjTranspose_eq_transpose_of_trivial] at this
    rwa [transpose_mul, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← transpose_map (M := A), ← int_matrix_map_mul_matrix_quadratic_forms_2, AE,
      int_matrix_map_mul_matrix_quadratic_forms_2, ← Matrix.mul_assoc jᵀ, ← Matrix.mul_assoc]
  · constructor
    · intro hz
      obtain ⟨m, hm⟩ := membership_in_orbit_characterization.1 ((hM z).1 hz)
      refine ⟨A *ᵥ m, ?_⟩
      rw [← integer_matrix_vec_mul_commutes_with_ring_map, mulVec_mulVec, Matrix.mul_assoc (Q * P), ← int_matrix_map_mul_matrix_quadratic_forms_2, integral_element_in_integral_closure_valuation_integral_closure, h_minimal_poly,
        ← mulVec_mulVec]
      exact (congrArg (Q *ᵥ ·) hm).trans (by simp only [mulVec_mulVec, n_count, one_mulVec])
    · rintro ⟨m, rfl⟩
      rw [← mulVec_mulVec, ← mulVec_mulVec, integer_matrix_vec_mul_commutes_with_ring_map]
      exact hQ _ (membership_in_orbit_characterization.2 ⟨_, rfl⟩)

theorem is_polarizable_by.lattice_membership_via_factorization {h : ℕ} {Λ : AddSubgroup (Fin g → ℂ)} {Ω : Matrix (Fin h) (Fin h) ℂ}
    (f : is_polarizable_by Λ Ω) {j} (p : star_analytic_gauge_data (extend_omega Ω) j) (k₀ : k ≠ 0)
    (all : ∀ e ∈ integer_centralizer_subring j, e * e = e → divisibility_condition_matrix_quadratic_forms j e k) : lattice_approximation_property_matrix_quadratic_forms Λ k := by
  obtain ⟨-, M, Q, n_count, hQ, hM⟩ := f
  exact lattice_membership_via_idempotent n_count hQ hM p k₀ all

end matrix_quadratic_forms_2
