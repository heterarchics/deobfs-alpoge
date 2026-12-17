import Proofs.computable_lattice_degree_bound
import Proofs.integer_matrix_lattice_identity
import Proofs.composite_function_computable

namespace lattice_embedding_norm_bounds

open RealInnerProductSpace Module Matrix

private theorem sq_le_mul_imp_le_lattice_embedding_norm_bounds {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b * a) : a ≤ b := by
  by_contra! c
  nlinarith

namespace ring_module_structure

variable {R V : Type} [Ring R] [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : ring_module_structure R V} {t : ℕ}
  [FiniteDimensional ℝ V]

theorem existence_property_with_lattice_matrix.exists_idempotent_factorization (h : F.existence_property_with_lattice_matrix t) (ht : finrank ℝ V ≤ t) {e : R} (he : e * e = e) :
    ∃ (r : ℕ) (x : Fin r → R) (w : R), r ≤ t ∧ (∀ k, x k * e = x k) ∧
      w * ∑ k, F.adjoint (x k) * x k = (composite_auxiliary_function t).factorial • e := by
  let M : Submodule R R := LinearMap.eqLocus (LinearMap.toSpanSingleton R R e) LinearMap.id
  let u : M := ⟨e, he⟩
  have hu : ∀ m : M, (m : R) • u = m := fun m => Subtype.ext m.2
  obtain ⟨r, n, x, c, hr, n₀, hc, c1, c2⟩ := h.alg_indep_extend_to_maximal ht M
  choose χ hχ using fun l => h.exists_map_global ht
    (((Pi.evalAddMonoidHom _ l).comp c).comp (LinearMap.toSpanSingleton R M u).toAddMonoidHom)
  replace hχ : ∀ l (m : M), ⟪F.embed m, F.embed (χ l)⟫ = factorial_t_times_t2_pow_t t * c m l := fun l m =>
    (hχ l m).trans (congrArg (fun y => (factorial_t_times_t2_pow_t t : ℝ) * c y l) (hu m))
  set s : M := ∑ k, F.adjoint (x k) • x k with hs
  have expand : ∀ a : R, a • s = ∑ k, (a * F.adjoint (x k)) • x k := fun a => by
    simp only [hs, Finset.smul_sum, mul_smul]
  have linear : ∀ z : Fin r → ℤ, c ((∑ l, z l • χ l) • s) = z ᵥ* of fun l => c (χ l • s) := fun z => by
    simp only [Finset.sum_smul, smul_assoc, map_sum, map_zsmul, vecMul_eq_sum]
    rfl
  have short : ∀ l k, ‖F.embed (χ l * F.adjoint (x k))‖ ≤ factorial_t_times_t2_pow_t t * (two_m_times_m_factorial t * (t + 2) ^ t) :=
    fun l k => by
      refine sq_le_mul_imp_le_lattice_embedding_norm_bounds (by positivity) ?_
      rw [← real_inner_self_eq_norm_sq, ← F.adjoint_property, mul_assoc (factorial_t_times_t2_pow_t t : ℝ)]
      exact (hχ l (_ • x k)).trans_le (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (c2 _ k l)) (Nat.cast_nonneg _))
  obtain ⟨G, hG⟩ := integer_matrix_scalar_inverse (G := of fun l => c (χ l • s))
    (X := two_m_times_m_factorial t * (t * (factorial_t_times_t2_pow_t t * (two_m_times_m_factorial t * (t + 2) ^ t) * (t + 2) ^ t))) (t := t)
    (fun e => by
      obtain ⟨z, z₀, hz⟩ := exists_vecMul_eq_zero_iff.2 e
      have pair : ∀ m : M, ⟪F.embed m, F.embed (∑ l, z l • χ l)⟫ = factorial_t_times_t2_pow_t t * (z ⬝ᵥ c m : ℤ) := fun m => by
        rw [map_sum, inner_sum, dotProduct, Int.cast_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by
          rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, hχ, Int.cast_mul, mul_left_comm]
      have p := pair ((∑ l, z l • χ l) • s)
      rw [linear, hz, dotProduct_zero, Int.cast_zero, mul_zero, expand, Submodule.coe_sum, map_sum, sum_inner] at p
      simp only [Submodule.coe_smul, smul_eq_mul, F.adjoint_property (_ * _)] at p
      refine z₀ (funext fun k => ?_)
      have q := pair (x k)
      rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => real_inner_self_nonneg] at p
      rw [← one_mul (x k : R), F.adjoint_property, inner_self_eq_zero.1 (p k (Finset.mem_univ k)), inner_zero_right, c1,
        dotProduct_single] at q
      simpa [factorial_t_times_t2_pow_t, Nat.factorial_ne_zero, n₀] using q)
    (fun l k => by
      rw [← Int.cast_le (R := ℝ), of_apply, expand, map_sum, Finset.sum_apply]
      push_cast
      refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun i _ =>
        (c2 _ i k).trans (mul_le_mul_of_nonneg_left (short l i) (by positivity)))).trans ?_
      rw [Finset.card_fin, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hr) (by positivity)).trans_eq ?_
      ring)
    ((Fintype.card_fin r).trans_le hr)
  refine ⟨r, fun k => x k, ∑ l, (c u ᵥ* G) l • χ l, hr, fun k => (x k).2, ?_⟩
  have key : (∑ l, (c u ᵥ* G) l • χ l) • s = (composite_auxiliary_function t).factorial • u := hc <| by
    rw [linear, vecMul_vecMul, hG, vecMul_smul, vecMul_one, map_nsmul, composite_auxiliary_function]
  simpa only [hs, Submodule.coe_smul, Submodule.coe_sum, smul_eq_mul, AddSubmonoidClass.coe_nsmul]
    using congrArg Subtype.val key

end ring_module_structure

end lattice_embedding_norm_bounds

namespace matrix_quadratic_forms_2

open Matrix lattice_embedding_norm_bounds number_field_discriminant_height_bounds

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E e : Matrix κ κ ℤ} {t k g : ℕ}

private theorem composite_auxiliary_function_is_computable : Computable composite_auxiliary_function := by
  have hρ : Computable fun t : ℕ => (t + 2) ^ t := prime_ideal_containment_set.pow (prime_ideal_containment_set.add .id (.const 2)) .id
  have hd : Computable factorial_t_times_t2_pow_t :=
    prime_ideal_containment_set.computable_factorial_computable_function_closure_5 (prime_ideal_containment_set.mul (prime_ideal_containment_set.computable_factorial_computable_function_closure_5 .id) (prime_ideal_containment_set.pow (prime_ideal_containment_set.add (prime_ideal_containment_set.mul .id .id) (.const 1)) .id))
  have hi : Computable two_t_t2_pow_t := prime_ideal_containment_set.pow (prime_ideal_containment_set.add (prime_ideal_containment_set.mul (prime_ideal_containment_set.mul (.const 2) .id) hρ) (.const 1)) .id
  have hc : Computable two_m_times_m_factorial := prime_ideal_containment_set.mul (prime_ideal_containment_set.mul (.const 2) hi) (prime_ideal_containment_set.computable_factorial_computable_function_closure_5 hi)
  exact prime_ideal_containment_set.mul (prime_ideal_containment_set.computable_factorial_computable_function_closure_5 .id)
    (prime_ideal_containment_set.pow (prime_ideal_containment_set.add (prime_ideal_containment_set.mul hc (prime_ideal_containment_set.mul .id (prime_ideal_containment_set.mul (prime_ideal_containment_set.mul hd (prime_ideal_containment_set.mul hc hρ)) hρ))) (.const 1)) .id)

private theorem le_factorial_of (t : ℕ) : t ≤ (composite_auxiliary_function t).factorial :=
  ((Nat.self_le_factorial t).trans (Nat.le_mul_of_pos_right _ (by positivity))).trans (Nat.self_le_factorial _)

theorem valid_polarization_structure.exists_matrix_idempotent_factorization (hE : valid_polarization_structure j E) (hκ : Fintype.card κ ≤ t) (hS : bounded_integral_multiples j E t)
    (he : e ∈ integer_centralizer_subring j) (e_anticommutation : e * e = e) : ∃ r ≤ t * t, ∃ (x : Fin r → Matrix κ κ ℤ) (w : Matrix κ κ ℤ),
      (∀ i, x i ∈ integer_centralizer_subring j) ∧ (∀ i, x i * e = x i) ∧
        w * ∑ i, (x i)ᵀ * E * x i = (composite_auxiliary_function (t * t)).factorial • e := by
  obtain ⟨F, adjoint, norm⟩ := hE.adjoint_embedding_existence
  have existence_from_bound : F.existence_property_with_lattice_matrix (t * t) := fun a => by
    obtain ⟨n, n₀, hn⟩ := hS a a.2
    refine ⟨n, n₀, (AddSubgroup.mem_map_iff_mem (f := (integer_centralizer_subring j).subtype.toAddMonoidHom) Subtype.val_injective).1 ?_⟩
    rw [AddMonoidHom.map_closure]
    refine AddSubgroup.closure_mono (fun b hb => ?_) hn
    refine ⟨⟨b, hb.1⟩, (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).1 ((norm _).trans_le ?_), rfl⟩
    exact_mod_cast hb.2.trans (Nat.cast_le.2 ((Nat.le_mul_self t).trans (Nat.le_self_pow two_ne_zero _)))
  obtain ⟨r, x, w, hr, hx, hw⟩ := existence_from_bound.exists_idempotent_factorization
    (by rw [finrank_euclideanSpace, Fintype.card_prod]; gcongr) (e := ⟨e, he⟩) (Subtype.ext e_anticommutation)
  refine ⟨r, hr, fun i => x i, w * E⁻¹, fun i => (x i).2, fun i => congrArg Subtype.val (hx i), ?_⟩
  rw [mul_assoc, Finset.mul_sum]
  simpa only [Subring.coe_mul, AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_nsmul, adjoint, mul_assoc]
    using congrArg Subtype.val hw

theorem valid_polarization_structure.posSemidef_of_matrix_sum (hE : valid_polarization_structure j E) {r : ℕ} {x : Fin r → Matrix κ κ ℤ}
    (hx : ∀ i, x i ∈ integer_centralizer_subring j) : (jᵀ * (∑ i, (x i)ᵀ * E * x i).map ((↑) : ℤ → ℝ)).PosSemidef := by
  change (jᵀ * (Int.castRingHom ℝ).mapMatrix _).PosSemidef
  rw [map_sum, Finset.mul_sum]
  refine Matrix.posSemidef_sum _ fun i _ => ?_
  have c : j * _ = _ * j := hx i j rfl
  convert hE.positive.posSemidef.conjTranspose_mul_mul_same ((Int.castRingHom ℝ).mapMatrix (x i)) using 1
  rw [map_mul, map_mul, conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    ← transpose_mul, c, transpose_mul]
  rfl

theorem star_analytic_gauge_data.lattice_linear_equiv {P : Matrix (Fin g) κ ℂ} (p : star_analytic_gauge_data P j) (he : e ∈ integer_centralizer_subring j) :
    ∃ T : Matrix (Fin g) (Fin g) ℂ, T * P = P * e.map ((↑) : ℤ → ℂ) := by
  choose x hx using fun a : Fin g => p.2.2 (Pi.single a 1)
  obtain ⟨X, hX⟩ : ∃ X : Matrix κ (Fin g) ℝ, P * X.map ((↑) : ℝ → ℂ) = 1 := ⟨of fun i a => x a i, by
    ext b a
    have := congrFun (hx a) b
    simpa [mulVec, dotProduct, Matrix.mul_apply, Pi.single_apply, one_apply] using this⟩
  have split : (P.map Complex.re).map ((↑) : ℝ → ℂ) + Complex.I • (P.map Complex.im).map ((↑) : ℝ → ℂ) = P := by
    ext a b
    simp [mul_comm Complex.I]
  have key : ∀ Y : Matrix (Fin g) κ ℂ, Y * j.map ((↑) : ℝ → ℂ) = Complex.I • Y →
      Y * (X * P.map Complex.re + j * (X * P.map Complex.im)).map ((↑) : ℝ → ℂ) = Y * X.map ((↑) : ℝ → ℂ) * P := fun Y hY => by
    rw [Matrix.map_add _ Complex.ofReal_add, Matrix.mul_add, real_matrix_map_commutes_with_mul, real_matrix_map_commutes_with_mul, real_matrix_map_commutes_with_mul,
      ← Matrix.mul_assoc Y (j.map _), hY, Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.mul_smul, ← Matrix.mul_add,
      ← Matrix.mul_add, split, Matrix.mul_assoc]
  have one : X * P.map Complex.re + j * (X * P.map Complex.im) = 1 := p.map_gl_mul_inv (by
    rw [key P p.1, hX, Matrix.one_mul, Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one, Matrix.mul_one])
  have c : j * e.map ((↑) : ℤ → ℝ) = e.map ((↑) : ℤ → ℝ) * j := he j rfl
  refine ⟨P * e.map ((↑) : ℤ → ℂ) * X.map ((↑) : ℝ → ℂ), ?_⟩
  rw [← key, one, Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one, Matrix.mul_one]
  rw [← integer_to_complex_via_real_embedding, Matrix.mul_assoc, ← real_matrix_map_commutes_with_mul, ← c, real_matrix_map_commutes_with_mul, ← Matrix.mul_assoc, p.1,
    Matrix.smul_mul]

theorem star_analytic_gauge_data.exists_decomposition_with_constraints {P : Matrix (Fin g) κ ℂ} (p : star_analytic_gauge_data P j) (alt : Eᵀ = -E)
    (posSemidef_2 : (jᵀ * E.map ((↑) : ℤ → ℝ)).PosSemidef) (k₀ : k ≠ 0) {S : Matrix κ κ ℤ} (hS : S * E = k • 1) :
    ∃ (Ω N : Matrix (Fin g) (Fin g) ℂ) (C : Matrix (Fin g ⊕ Fin g) κ ℤ) (D : Matrix κ (Fin g ⊕ Fin g) ℤ),
      ring_automorphism_lifting.K.symmetric_positive_definite_imaginary Ω ∧ N.det ≠ 0 ∧ N * (extend_omega Ω * C.map ((↑) : ℤ → ℂ)) = P ∧ Cᵀ * -J (Fin g) ℤ * C = E ∧
        C * D = k • 1 := by
  have scale : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → ℝ),
      (k • (1 : Matrix ι ι ℤ)).map ((↑) : ℤ → ℝ) *ᵥ x = k • x := fun x => by
    change (Int.castRingHom ℝ).mapMatrix _ *ᵥ x = _
    rw [map_nsmul, map_one, smul_mulVec, one_mulVec]
  obtain ⟨Ω, N, C, sym_implies, hN, hP, hE⟩ := full_factorization_with_polarization p alt (pos_def_from_semidef_and_kernel p.special_index_squares_to_negative_one k₀ posSemidef_2 fun x y hy =>
    ⟨S *ᵥ y, by rw [← integer_matrix_vec_mul_commutes_with_ring_map, ← hy, mulVec_mulVec, ← int_matrix_map_mul_matrix_quadratic_forms_2, hS, scale]⟩)
  refine ⟨Ω, N, C, S * (Cᵀ * -J (Fin g) ℤ), sym_implies, hN, hP, hE, ?_⟩
  have inj : Function.Injective N.mulVec := mulVec_injective_iff_isUnit.2
    ((isUnit_iff_isUnit_det N).2 (isUnit_iff_ne_zero.2 hN))
  obtain ⟨j', p', -⟩ := polarized_implies_complex_structure_exists sym_implies
  refine Matrix.map_injective (Int.cast_injective (α := ℝ)) (Matrix.ext_iff_mulVec.2 fun m => ?_)
  obtain ⟨x, hx⟩ := p.2.2 (N *ᵥ extend_omega Ω *ᵥ fun i => (m i : ℂ))
  have hx' : P *ᵥ (fun i => (x i : ℂ)) = N *ᵥ extend_omega Ω *ᵥ fun i => (m i : ℂ) := hx
  rw [← hP, ← mulVec_mulVec, ← mulVec_mulVec, integer_matrix_vec_mul_commutes_with_embedding] at hx'
  obtain rfl : C.map ((↑) : ℤ → ℝ) *ᵥ x = m := p'.2.1 (inj hx')
  change Matrix.map _ _ *ᵥ _ = Matrix.map _ _ *ᵥ _
  rw [scale, mulVec_mulVec, ← int_matrix_map_mul_matrix_quadratic_forms_2, Matrix.mul_assoc C, Matrix.mul_assoc S, hE, hS, int_matrix_map_mul_matrix_quadratic_forms_2,
    ← mulVec_mulVec, scale, mulVec_smul]

theorem exists_lattice_basis_decomposition {h : ℕ} {Λ : AddSubgroup (Fin g → ℂ)} {Ω : Matrix (Fin h) (Fin h) ℂ}
    {M : Matrix (Fin h) (Fin g) ℂ} {Q : Matrix (Fin g) (Fin h) ℂ} (n_count : Q * M = 1)
    (hQ : ∀ z ∈ lattice_from_period_matrix_abelian_variety_classification Ω, Q *ᵥ z ∈ Λ) (hM : ∀ z, z ∈ Λ ↔ M *ᵥ z ∈ lattice_from_period_matrix_abelian_variety_classification Ω) {j}
    (p : star_analytic_gauge_data (extend_omega Ω) j) : ∃ (r : ℕ) (A : Matrix (Fin r) (Fin h ⊕ Fin h) ℤ)
      (B : Matrix (Fin h ⊕ Fin h) (Fin r) ℤ) (P : Matrix (Fin g) (Fin r) ℂ), B * A ∈ integer_centralizer_subring j ∧ A * B = 1 ∧
        star_analytic_gauge_data P (A.map ((↑) : ℤ → ℝ) * j * B.map ((↑) : ℤ → ℝ)) ∧
          M * P = extend_omega Ω * B.map ((↑) : ℤ → ℂ) ∧ ∀ z, z ∈ Λ ↔ ∃ m : Fin r → ℤ, P *ᵥ ((↑) ∘ m) = z := by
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
  obtain ⟨r, A, B, integral_element_in_integral_closure_valuation_integral_closure, AB⟩ := idempotent_matrix_is_invertible idem
  have eB : e * B = B := by rw [← integral_element_in_integral_closure_valuation_integral_closure, Matrix.mul_assoc, AB, Matrix.mul_one]
  have matrix_product_eq_id : ∀ x : Fin r → ℝ, A.map ((↑) : ℤ → ℝ) *ᵥ B.map ((↑) : ℤ → ℝ) *ᵥ x = x := fun x => by
    rw [mulVec_mulVec, ← int_matrix_map_mul_matrix_quadratic_forms_2, AB, Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]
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
  refine ⟨r, A, B, _, integral_element_in_integral_closure_valuation_integral_closure ▸ e_anticommutation, AB, affine_transform, ?_, fun z => ?_⟩
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← he, Matrix.mul_assoc, ← int_matrix_map_mul_matrix_quadratic_forms_2, eB]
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

theorem computable_lattice_containment_bound_holds : computable_lattice_containment_bound := by
  refine ⟨fun t => composite_auxiliary_function (t * t), composite_auxiliary_function_is_computable.comp (prime_ideal_containment_set.mul .id .id),
    fun g h t Λ W j ht ⟨hW, M, Q, n_count, hQ, hM⟩ p hS => ?_⟩
  obtain ⟨j', p', hE⟩ := polarized_implies_complex_structure_exists hW
  obtain rfl : j = j' := p.map_gl_mul_inv (p.1.trans p'.1.symm)
  obtain ⟨n, A, B, P, e_anticommutation, AB, affine_transform, h_lattice_decomp, lattice_span⟩ := exists_lattice_basis_decomposition n_count hQ hM p
  obtain ⟨r, hr, x, w, hx, quadratic_form_value_digit_decomposition_quadratic_forms, hw⟩ := hE.exists_matrix_idempotent_factorization (by simpa [two_mul] using ht) hS e_anticommutation
    (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, AB, Matrix.one_mul])
  replace hr := hr.trans (le_factorial_of _)
  have posSemidef_2 := hE.posSemidef_of_matrix_sum hx
  have k₀ := (composite_auxiliary_function (t * t)).factorial_ne_zero
  generalize (composite_auxiliary_function (t * t)).factorial = k at hr hw k₀ ⊢
  obtain ⟨G, hG⟩ : ∃ G, ∑ i, (x i)ᵀ * -J (Fin h) ℤ * x i = G := ⟨_, rfl⟩
  have alt : Gᵀ = -G := by simp [← hG, transpose_sum, mul_assoc]
  have AE : Aᵀ * (Bᵀ * G * B) = G * B := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, ← hG, Finset.mul_sum]
    simp only [← mul_assoc, ← transpose_mul, quadratic_form_value_digit_decomposition_quadratic_forms]
  rw [hG] at hw posSemidef_2
  obtain ⟨Ω, N, C, D, sym_implies, hN, hP, hC, complex_valued_graded⟩ := affine_transform.exists_decomposition_with_constraints (E := Bᵀ * G * B) (S := A * w * Aᵀ)
    (by rw [transpose_mul, transpose_mul, transpose_transpose, alt, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc])
    (by
      have := posSemidef_2.conjTranspose_mul_mul_same (B.map ((↑) : ℤ → ℝ))
      rw [conjTranspose_eq_transpose_of_trivial] at this
      rwa [transpose_mul, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← transpose_map (M := A),
        ← int_matrix_map_mul_matrix_quadratic_forms_2, AE, int_matrix_map_mul_matrix_quadratic_forms_2, ← Matrix.mul_assoc jᵀ, ← Matrix.mul_assoc]) k₀
    (by rw [Matrix.mul_assoc, AE, Matrix.mul_assoc, ← Matrix.mul_assoc w, hw, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc, AB, Matrix.mul_one, AB])
  have inj : Function.Injective N.mulVec := mulVec_injective_iff_isUnit.2
    ((isUnit_iff_isUnit_det N).2 (isUnit_iff_ne_zero.2 hN))
  have PD : P * D.map ((↑) : ℤ → ℂ) = k • (N * extend_omega Ω) := by
    rw [← hP, Matrix.mul_assoc, Matrix.mul_assoc, ← int_matrix_map_mul_matrix_quadratic_forms_2, complex_valued_graded]
    change N * (_ * (Int.castRingHom ℂ).mapMatrix _) = _
    rw [map_nsmul, map_one, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul]
  choose T hT using fun i => p.lattice_linear_equiv (hx i)
  refine ⟨Ω, N, sym_implies, hN, fun z hz => ?_, fun z hz => ?_, r, hr, fun i => k • (T i * M * N), fun i => x i * B * D,
    fun i => ?_, ?_⟩
  · obtain ⟨m, hm⟩ := (lattice_span _).1 hz
    rw [← hP, ← mulVec_mulVec, ← mulVec_mulVec, integer_matrix_vec_mul_commutes_with_ring_map] at hm
    exact ⟨C *ᵥ m, inj hm⟩
  · obtain ⟨m, rfl⟩ := membership_in_orbit_characterization.1 hz
    refine (lattice_span _).2 ⟨D *ᵥ m, ?_⟩
    rw [← integer_matrix_vec_mul_commutes_with_ring_map, mulVec_mulVec, PD, mulVec_mulVec, smul_mulVec]
    rfl
  · rw [int_matrix_map_mul_matrix_quadratic_forms_2, int_matrix_map_mul_matrix_quadratic_forms_2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hT, Matrix.mul_assoc (T i) _ (B.map _),
      ← h_lattice_decomp, Matrix.mul_assoc (T i) _ (D.map _), Matrix.mul_assoc M, PD]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  · have sum : ∑ i, (x i * B * D)ᵀ * -J (Fin h) ℤ * (x i * B * D) = Dᵀ * (Bᵀ * G * B) * D := by
      simp only [← hG, Matrix.mul_sum, Matrix.sum_mul, transpose_mul, Matrix.mul_assoc]
    rw [← hC, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, Matrix.mul_assoc, complex_valued_graded, transpose_smul,
      transpose_one, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, smul_smul, ← pow_two] at sum
    refine neg_injective ?_
    simpa only [Matrix.mul_neg, Matrix.neg_mul, Finset.sum_neg_distrib, smul_neg] using sum

end matrix_quadratic_forms_2
