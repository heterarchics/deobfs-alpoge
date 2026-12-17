import Mathlib
import Proofs.galois_descent_valuation_6

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.expressible_by_small_shifted_circuit
open Matrix Polynomial

section section_start_36
variable {n : ℕ} (L : structure_alt_jac n)

theorem ad_matrix_entry_formula_galois_descent_and_valuation_bounds (R : Type) [CommRing R] (x : Fin n → R) (j k : Fin n) :
    ad L R x j k = ∑ i, x i * ((L.c i j k : ℤ) : R) := by
  simp [ad, Matrix.sum_apply]

def ad_linear_map_galois_descent_and_valuation_bounds (R : Type) [CommRing R] : (Fin n → R) →ₗ[R] Matrix (Fin n) (Fin n) R where
  toFun x := ad L R x
  map_add' x y := by ext j k; simp [ad_matrix_entry_formula_galois_descent_and_valuation_bounds, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by ext j k; simp [ad_matrix_entry_formula_galois_descent_and_valuation_bounds, mul_assoc, Finset.mul_sum]

theorem ad_linear_map_coeq (R : Type) [CommRing R] (x : Fin n → R) : ad_linear_map_galois_descent_and_valuation_bounds L R x = ad L R x := rfl

theorem ad_map_ring_hom_galois_descent_and_valuation_bounds {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : Fin n → R) :
    (ad L R x).map f = ad L S (fun i => f (x i)) := by
  ext j k; simp [ad_matrix_entry_formula_galois_descent_and_valuation_bounds, map_sum]

def ad_derivation_complement {R : Type} [CommRing R] (Q : Matrix (Fin n) (Fin n) R) :
    (Fin n → R) →ₗ[R] Matrix (Fin n) (Fin n) R :=
  (LinearMap.mulLeft R Q).comp (ad_linear_map_galois_descent_and_valuation_bounds L R) - (LinearMap.mulRight R Q).comp ((ad_linear_map_galois_descent_and_valuation_bounds L R).comp Q.mulVecLin)

theorem ad_derivation_complement_formula {R : Type} [CommRing R] (Q : Matrix (Fin n) (Fin n) R) (z : Fin n → R) :
    ad_derivation_complement L Q z = Q * ad L R z - ad L R (Q *ᵥ z) * Q := by
  simp [ad_derivation_complement, ad_linear_map_coeq]

theorem ad_equiv_preserved_under_matrix_map {R : Type} [CommRing R] (f : ℚ →+* R) (δ : Matrix (Fin n) (Fin n) ℚ)
    (h : ∀ a, δ * ad L ℚ a = ad L ℚ (δ *ᵥ a) * δ) (z : Fin n → R) :
    δ.map f * ad L R z = ad L R (δ.map f *ᵥ z) * δ.map f := by
  have e : ad_derivation_complement L (δ.map f) = 0 := by
    refine (Pi.basisFun R (Fin n)).ext fun i => ?_
    have hs : (Pi.basisFun R (Fin n) i) = fun j => f ((Pi.single i (1 : ℚ) : Fin n → ℚ) j) := by
      ext j; by_cases hj : j = i <;> simp [hj]
    rw [hs, ad_derivation_complement_formula, LinearMap.zero_apply, sub_eq_zero]
    have := congrArg (fun M => Matrix.map M f) (h (Pi.single i 1))
    simp only [Matrix.map_mul, ad_map_ring_hom_galois_descent_and_valuation_bounds] at this
    convert this using 3
    ext k; exact (RingHom.map_mulVec f δ (Pi.single i 1) k).symm
  have := congrArg (fun F => F z) e
  simpa [ad_derivation_complement_formula, sub_eq_zero] using this

theorem dot_product_ad_trace_identity_galois_descent_and_valuation_bounds (R : Type) [CommRing R] (a b : Fin n → R) :
    a ⬝ᵥ (transpose_relation L R *ᵥ b) = (ad L R a * ad L R b).trace := by
  have hC : ∀ x : Fin n → R, ad L R x = ∑ i, x i • (L.c i).map (Int.cast : ℤ → R) := fun x => rfl
  have ht : ∀ i j, ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R)).trace =
      (((L.c i * L.c j).trace : ℤ) : R) := by
    intro i j; simp [Matrix.trace, Matrix.mul_apply]
  rw [hC a, hC b, Finset.sum_mul, Matrix.trace_sum]
  simp_rw [Finset.mul_sum, Matrix.trace_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, ht]
  simp only [dotProduct, mulVec, transpose_relation, Matrix.of_apply, Finset.mul_sum, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem matrix_eq_of_quadratic_form_eq {R : Type} [CommRing R] {A B : Matrix (Fin n) (Fin n) R}
    (h : ∀ a b, a ⬝ᵥ (A *ᵥ b) = a ⬝ᵥ (B *ᵥ b)) : A = B := by
  ext i j
  simpa using h (Pi.single i 1) (Pi.single j 1)

end section_start_36

section section_start_9
variable {n : ℕ} (L : structure_alt_jac n)

theorem transpose_conjugation_invariance_of_G {R : sq_matrix n ℝ} (hR : ∀ z, R * ad L ℝ z = ad L ℝ (R *ᵥ z) * R) (hu : IsUnit R.det) :
    Rᵀ * transpose_relation L ℝ * R = transpose_relation L ℝ := by
  have hc : ∀ z, ad L ℝ (R *ᵥ z) = R * ad L ℝ z * R⁻¹ := fun z => by
    rw [hR z, mul_assoc, Matrix.mul_nonsing_inv _ hu, mul_one]
  refine matrix_eq_of_quadratic_form_eq fun a b => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    dot_product_ad_trace_identity_galois_descent_and_valuation_bounds, dot_product_ad_trace_identity_galois_descent_and_valuation_bounds, hc, hc]
  rw [show R * ad L ℝ a * R⁻¹ * (R * ad L ℝ b * R⁻¹) = R * (ad L ℝ a * ad L ℝ b) * R⁻¹ by
    simp only [mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hu]]
  rw [Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul _ hu, one_mul]

theorem R_preserves_invariant_set {R : sq_matrix n ℝ} (hR : ∀ z, R * ad L ℝ z = ad L ℝ (R *ᵥ z) * R) (hu : IsUnit R.det)
    {J : Fin n → ℝ} (left_kernel_of_one_minus_eps : J ∈ special_mu_set L) : R *ᵥ J ∈ special_mu_set L := by
  obtain ⟨h3, hp⟩ := left_kernel_of_one_minus_eps
  have hK := transpose_conjugation_invariance_of_G L hR hu
  have hs : ∀ k : ℕ, R * ad L ℝ J ^ k = ad L ℝ (R *ᵥ J) ^ k * R := fun k => (SemiconjBy.pow_right (hR J) k)
  have h_ev_eq_2 : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
  have hc : ∀ k : ℕ, ad L ℝ (R *ᵥ J) ^ k = R * ad L ℝ J ^ k * R⁻¹ := fun k => by
    rw [hs k, mul_assoc, h_ev_eq_2, mul_one]
  refine ⟨?_, ?_⟩
  · have h1 := hc 1
    rw [pow_one, pow_one] at h1
    rw [hc 3, h3, h1]; simp [Matrix.mul_neg, Matrix.neg_mul]
  · have hT : (R⁻¹)ᴴ * transpose_relation L ℝ = transpose_relation L ℝ * R := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      conv_lhs => rw [← hK]
      rw [← mul_assoc, ← mul_assoc, ← Matrix.transpose_mul, h_ev_eq_2, Matrix.transpose_one, one_mul]
    have e : -(transpose_relation L ℝ * (1 + (2:ℝ) • ad L ℝ (R *ᵥ J) ^ 2)) =
        (R⁻¹)ᴴ * (-(transpose_relation L ℝ * (1 + (2:ℝ) • ad L ℝ J ^ 2))) * R⁻¹ := by
      rw [hc]
      calc _ = -(transpose_relation L ℝ * R * (1 + (2:ℝ) • ad L ℝ J ^ 2) * R⁻¹) := by
              simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
                Matrix.one_mul, mul_assoc, h_ev_eq_2]
        _ = _ := by rw [← hT]; simp only [Matrix.mul_neg, Matrix.neg_mul, mul_assoc]
    rw [e]
    refine hp.conjTranspose_mul_mul_same fun v w h => ?_
    simpa [Matrix.mulVec_mulVec, h_ev_eq_2] using congrArg (R *ᵥ ·) h

theorem rational_intertwining_fixed_point_condition (D : data_bundle_almost_complex_lattice_automorphic) {x : vec_2 D.n ℝ} (hx : x ∈ D.X) {Q : sq_matrix D.n ℚ}
    (hQ : ∀ a, Q * ad D.L ℚ a = ad D.L ℚ (Q *ᵥ a) * Q) (hd : Q.det ≠ 0)
    (hfx : Q.map (Rat.cast : ℚ → ℝ) *ᵥ x = x) : D.matroid_isomorphism D Q := by
  have hR : ∀ z, Q.map (Rat.cast : ℚ → ℝ) * ad D.L ℝ z =
      ad D.L ℝ (Q.map (Rat.cast : ℚ → ℝ) *ᵥ z) * Q.map (Rat.cast : ℚ → ℝ) :=
    ad_equiv_preserved_under_matrix_map D.L (Rat.castHom ℝ) Q hQ
  have hu : IsUnit (Q.map (Rat.cast : ℚ → ℝ)).det := by
    rw [show (Q.map (Rat.cast : ℚ → ℝ)).det = ((Q.det : ℚ) : ℝ) from ((Rat.castHom ℝ).map_det Q).symm]
    exact (Rat.cast_ne_zero.2 hd).isUnit
  refine ⟨?_, rfl, hQ, fun y hy => ?_⟩
  · rw [Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 hd.isUnit), Fintype.card_fin]
  · set R := Q.map (Rat.cast : ℚ → ℝ)
    have cont : Continuous (fun v : vec_2 D.n ℝ => R *ᵥ v) := (Matrix.mulVecLin R).continuous_of_finiteDimensional
    have hx' : x ∈ connectedComponentIn (special_mu_set D.L) D.y₀ := hx
    have hc : IsPreconnected ((fun v => R *ᵥ v) '' connectedComponentIn (special_mu_set D.L) D.y₀) :=
      isPreconnected_connectedComponentIn.image _ cont.continuousOn
    have hp : (fun v => R *ᵥ v) '' connectedComponentIn (special_mu_set D.L) D.y₀ ⊆ special_mu_set D.L := by
      rintro _ ⟨z, hz, rfl⟩; exact R_preserves_invariant_set D.L hR hu (connectedComponentIn_subset _ _ hz)
    have h2 := hc.subset_connectedComponentIn ⟨x, hx', hfx⟩ hp
    rw [← connectedComponentIn_eq hx'] at h2
    exact h2 ⟨y, hy, rfl⟩

end section_start_9

section section_name_85
variable {n : ℕ}

theorem rat_cast_eq_algebra_map (δ : sq_matrix n ℚ) : δ.map (Rat.cast : ℚ → ℝ) = δ.map (algebraMap ℚ ℝ) := by
  ext i j; simp

theorem aeval_commutes_with_matrix_map {R : Type} [CommRing R] [Algebra ℚ R] (δ : sq_matrix n ℚ) (P : ℚ[X]) :
    (aeval δ P).map (algebraMap ℚ R) = aeval (δ.map (algebraMap ℚ R)) P :=
  (aeval_algHom_apply ((Algebra.ofId ℚ R).mapMatrix) δ P).symm

theorem aeval_preserves_eigenvector_galois_descent_and_valuation_bounds {K : Type} [CommRing K] [Algebra ℚ K] {M : sq_matrix n K} {w : Fin n → K} {μ : K}
    (h : M *ᵥ w = μ • w) (P : ℚ[X]) : aeval M P *ᵥ w = aeval μ P • w := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [Matrix.add_mulVec, hp, hq, add_smul]
  | monomial k c =>
    have hk : M ^ k *ᵥ w = μ ^ k • w := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, pow_succ', mul_smul]
    rw [aeval_monomial, aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      Matrix.smul_mulVec, hk, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_assoc]

theorem dot_product_matrix_reassociation_galois_descent_and_valuation_bounds {R : Type} [CommRing R] (X Y : sq_matrix n R) (u u' : Fin n → R) :
    (X *ᵥ u) ⬝ᵥ (Y *ᵥ u') = u ⬝ᵥ ((Xᵀ * Y) *ᵥ u') := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec u Xᵀ, Matrix.vecMul_transpose]

theorem intertwining_extends_to_polynomial_eval {B C M : sq_matrix n ℝ} (h : Bᵀ * M = M * C) (f : ℚ[X]) : (aeval B f)ᵀ * M = M * aeval C f := by
  have hs : ∀ i : ℕ, (Bᵀ) ^ i * M = M * C ^ i := fun i =>
    ((SemiconjBy.pow_right (show SemiconjBy M C Bᵀ from h.symm) i)).eq.symm
  rw [aeval_eq_sum_range, aeval_eq_sum_range, Matrix.transpose_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.transpose_smul, Matrix.transpose_pow, smul_mul_assoc, hs, mul_smul_comm]

theorem nilpotent_aeval_zero_under_posdef {M Q : sq_matrix n ℝ} (hM : M.PosDef) (hQ : Qᵀ * M * Q = M) (hu : IsUnit Q.det) (f : ℚ[X])
    (h : aeval Q f * aeval Q f = 0) : aeval Q f = 0 := by
  have h1 : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
  have h2 : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul _ hu
  have s1 : Qᵀ * M = M * Q⁻¹ := by
    calc Qᵀ * M = Qᵀ * M * Q * Q⁻¹ := by rw [mul_assoc (Qᵀ * M), h1, mul_one]
      _ = M * Q⁻¹ := by rw [hQ]
  have s2 : (Q⁻¹)ᵀ * M = M * Q := by
    calc (Q⁻¹)ᵀ * M = (Q⁻¹)ᵀ * (Qᵀ * M * Q) := by rw [hQ]
      _ = M * Q := by rw [← mul_assoc, ← mul_assoc, ← Matrix.transpose_mul, h1, Matrix.transpose_one, one_mul]
  have t1 := intertwining_extends_to_polynomial_eval s1 f
  have t2 := intertwining_extends_to_polynomial_eval s2 f
  have hc : Commute Q Q⁻¹ := h1.trans h2.symm
  have preservation : Commute (aeval Q f) (aeval Q⁻¹ f) := by
    rw [aeval_eq_sum_range, aeval_eq_sum_range]
    refine Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => ?_
    exact ((hc.pow_pow i j).smul_left _).smul_right _
  set A := aeval Q f
  set A' := aeval Q⁻¹ f
  have boolean_component_weight : ∀ v, A *ᵥ v = 0 := by
    intro v
    have h_submodule_le : A *ᵥ (A *ᵥ v) = 0 := by rw [Matrix.mulVec_mulVec, h, Matrix.zero_mulVec]
    have av_zero : A' *ᵥ (A *ᵥ v) = 0 := by
      by_contra kernel_nonzero
      have hpos := hM.dotProduct_mulVec_pos kernel_nonzero
      rw [star_trivial] at hpos
      have : (A' *ᵥ (A *ᵥ v)) ⬝ᵥ (M *ᵥ (A' *ᵥ (A *ᵥ v))) = 0 := by
        rw [Matrix.mulVec_mulVec (A *ᵥ v) M A', dot_product_matrix_reassociation_galois_descent_and_valuation_bounds, ← mul_assoc, t2, mul_assoc, preservation.eq, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec, h_submodule_le, Matrix.mulVec_zero, Matrix.mulVec_zero, dotProduct_zero]
      exact (lt_irrefl _ (this ▸ hpos))
    by_contra kernel_nonzero
    have hpos := hM.dotProduct_mulVec_pos kernel_nonzero
    rw [star_trivial] at hpos
    have : (A *ᵥ v) ⬝ᵥ (M *ᵥ (A *ᵥ v)) = 0 := by
      rw [dot_product_matrix_reassociation_galois_descent_and_valuation_bounds, t1, ← Matrix.mulVec_mulVec, av_zero, Matrix.mulVec_zero, dotProduct_zero]
    exact (lt_irrefl _ (this ▸ hpos))
  ext i j
  simpa using congrFun (boolean_component_weight (Pi.single j 1)) i

theorem rational_matrix_is_integral (δ : sq_matrix n ℚ) : IsIntegral ℚ δ := IsIntegral.of_finite ℚ δ

theorem minpoly_separable_under_posdef_conjugation {δ : sq_matrix n ℚ} {M : sq_matrix n ℝ} (hM : M.PosDef)
    (hQ : (δ.map (algebraMap ℚ ℝ))ᵀ * M * δ.map (algebraMap ℚ ℝ) = M) (hd : δ.det ≠ 0) :
    (minpoly ℚ δ).Separable := by
  have hu : IsUnit (δ.map (algebraMap ℚ ℝ)).det := by
    rw [show (δ.map (algebraMap ℚ ℝ)).det = algebraMap ℚ ℝ δ.det from ((algebraMap ℚ ℝ).map_det δ).symm]
    exact ((algebraMap ℚ ℝ).injective.ne_iff.2 hd |>.trans_eq (map_zero _)).isUnit
  have m0 := minpoly.ne_zero (rational_matrix_is_integral δ)
  refine (PerfectField.separable_iff_squarefree).2 fun p hp => ?_
  obtain ⟨q, hq⟩ := hp
  have hf : aeval δ (p * q) = 0 := by
    have h0 := nilpotent_aeval_zero_under_posdef hM hQ hu (p * q) (by
      rw [← map_mul, ← aeval_commutes_with_matrix_map, show p * q * (p * q) = p * p * q * q by ring, ← hq, map_mul, minpoly.aeval,
        zero_mul, Matrix.map_zero _ (map_zero _)])
    rw [← aeval_commutes_with_matrix_map] at h0
    exact Matrix.map_injective (algebraMap ℚ ℝ).injective (h0.trans (Matrix.map_zero _ (map_zero _)).symm)
  have h_forall_k_j := minpoly.dvd ℚ δ hf
  rw [hq, show p * p * q = p * (p * q) by ring] at h_forall_k_j
  have section_map_base : p * q ≠ 0 := by rintro h0; exact m0 (by rw [hq, mul_assoc, h0, mul_zero])
  exact isUnit_of_dvd_one ((mul_dvd_mul_iff_right section_map_base).1 (by rwa [one_mul]))

end section_name_85

section section_name_76
variable {n : ℕ}

theorem posdef_complex_quadratic_form_positive {M : sq_matrix n ℝ} (hM : M.PosDef) {v : Fin n → ℂ} (boolean_component_weight : v ≠ 0) :
    0 < (star v ⬝ᵥ (M.map (algebraMap ℝ ℂ) *ᵥ v)).re := by
  set a : Fin n → ℝ := fun i => (v i).re with ha
  set c : Fin n → ℝ := fun i => (v i).im with hc
  have e : (star v ⬝ᵥ (M.map (algebraMap ℝ ℂ) *ᵥ v)).re = a ⬝ᵥ (M *ᵥ a) + c ⬝ᵥ (M *ᵥ c) := by
    simp only [dotProduct, mulVec, ← Finset.sum_add_distrib, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Complex.mul_re, Complex.mul_im, Complex.re_sum, Complex.im_sum, Finset.mul_sum, ha, hc,
      ← Finset.sum_add_distrib]
  rw [e]
  have le_add_dup := hM.posSemidef.dotProduct_mulVec_nonneg a
  have implies_E := hM.posSemidef.dotProduct_mulVec_nonneg c
  rw [star_trivial] at le_add_dup implies_E
  by_cases h0 : a = 0
  · have c0 : c ≠ 0 := by
      rintro h1; apply boolean_component_weight; funext i
      exact Complex.ext (congrFun h0 i) (congrFun h1 i)
    have := hM.dotProduct_mulVec_pos c0
    rw [star_trivial] at this
    linarith
  · have := hM.dotProduct_mulVec_pos h0
    rw [star_trivial] at this
    linarith

theorem eigenvalues_unit_modulus_under_posdef {δ : sq_matrix n ℚ} {M : sq_matrix n ℝ} (hM : M.PosDef)
    (hQ : (δ.map (algebraMap ℚ ℝ))ᵀ * M * δ.map (algebraMap ℚ ℝ) = M) : ∀ b ∈ scaling_factor_existence δ, ‖b‖ = 1 := by
  intro b hb
  set h_chosen_element := δ.map (algebraMap ℚ ℂ) with h_mapped_delta
  have hb' := (mem_rootSet.1 hb).2
  have hch : eval b (h_chosen_element.charpoly) = 0 := by
    rw [h_mapped_delta, Matrix.charpoly_map, eval_map_algebraMap]
    obtain ⟨g, hg⟩ := Matrix.minpoly_dvd_charpoly δ
    rw [hg, map_mul, hb', zero_mul]
  rw [Matrix.eval_charpoly] at hch
  obtain ⟨v, cons_le_sum_pairs, boolean_component_weight⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hch
  have homogeneous_form_eval_diophantine_approximation_main_2 : h_chosen_element *ᵥ v = b • v := by
    rw [Matrix.sub_mulVec, sub_eq_zero] at boolean_component_weight
    rw [← boolean_component_weight]; ext i; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
  set bounded_by_rho := M.map (algebraMap ℝ ℂ) with combined_geometry_hyp
  have one_minus_eps_commutes_with_ad : h_chosen_elementᴴ * bounded_by_rho * h_chosen_element = bounded_by_rho := by
    have e1 : h_chosen_elementᴴ = ((δ.map (algebraMap ℚ ℝ))ᵀ).map (algebraMap ℝ ℂ) := by
      ext i j; simp [h_mapped_delta, Matrix.conjTranspose_apply]
    have e2 : h_chosen_element = (δ.map (algebraMap ℚ ℝ)).map (algebraMap ℝ ℂ) := by ext i j; simp [h_mapped_delta]
    rw [e1, e2, combined_geometry_hyp, ← Matrix.map_mul, ← Matrix.map_mul, hQ]
  have hs := posdef_complex_quadratic_form_positive hM cons_le_sum_pairs
  have key : star (h_chosen_element *ᵥ v) ⬝ᵥ (bounded_by_rho *ᵥ (h_chosen_element *ᵥ v)) = star v ⬝ᵥ (bounded_by_rho *ᵥ v) := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, one_minus_eps_commutes_with_ad]
  rw [homogeneous_form_eval_diophantine_approximation_main_2, star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul] at key
  have s0 : star v ⬝ᵥ (bounded_by_rho *ᵥ v) ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hs; exact lt_irrefl _ hs
  have h1 : star b * b = 1 := mul_right_cancel₀ s0 (key.trans (one_mul _).symm)
  have h2 : (Complex.normSq b : ℂ) = 1 := by rw [Complex.normSq_eq_conj_mul_self]; exact h1
  have h3 : Complex.normSq b = 1 := by exact_mod_cast h2
  rw [Complex.normSq_eq_norm_sq] at h3
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg b) two_ne_zero).1 h3

theorem aeval_det_ne_zero_of_eval_ne_zero {δ : sq_matrix n ℚ} {P : ℚ[X]} (h : ∀ b ∈ scaling_factor_existence δ, aeval b P ≠ 0) : (aeval δ P).det ≠ 0 := by
  have m0 := minpoly.ne_zero (rational_matrix_is_integral δ)
  have hc : IsCoprime P (minpoly ℚ δ) := (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ P _).2 fun a => by
    by_cases ha : aeval a (minpoly ℚ δ) = 0
    · exact Or.inl (h a (mem_rootSet.2 ⟨m0, ha⟩))
    · exact Or.inr ha
  obtain ⟨u, w, e⟩ := hc
  have e2 := congrArg (aeval δ) e
  rw [map_add, map_mul, map_mul, minpoly.aeval, mul_zero, add_zero, map_one] at e2
  intro h0
  have g_inverse_lipschitz := congrArg Matrix.det e2
  rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at g_inverse_lipschitz
  exact zero_ne_one g_inverse_lipschitz

theorem aeval_eigenvector_preservation {δ : sq_matrix n ℚ} {P : ℚ[X]} (hP : multiplicative_nonvanishing_on_set (scaling_factor_existence δ) P) {R : Type} [Field R] [Algebra ℚ R]
    {w : Fin n → R} (hw : δ.map (algebraMap ℚ R) *ᵥ w = w) : aeval (δ.map (algebraMap ℚ R)) P *ᵥ w = w := by
  by_cases w_is_grade_zero : w = 0
  · simp [w_is_grade_zero]
  have hw1 : δ.map (algebraMap ℚ R) *ᵥ w = (1 : R) • w := by rw [hw, one_smul]
  have m0 := minpoly.ne_zero (rational_matrix_is_integral δ)
  have e1 := aeval_preserves_eigenvector_galois_descent_and_valuation_bounds hw1 (minpoly ℚ δ)
  rw [← aeval_commutes_with_matrix_map, minpoly.aeval, Matrix.map_zero _ (map_zero _), Matrix.zero_mulVec] at e1
  have h1 : aeval (1 : R) (minpoly ℚ δ) = 0 := by
    by_contra kernel_nonzero; exact w_is_grade_zero ((smul_eq_zero.1 e1.symm).resolve_left kernel_nonzero)
  have norm_one_minus_er : aeval (1 : ℚ) (minpoly ℚ δ) = 0 := by
    have := aeval_algebraMap_apply (B := R) (1 : ℚ) (minpoly ℚ δ)
    rw [map_one, h1] at this
    exact (algebraMap ℚ R).injective (by rw [← this, map_zero])
  have hr : (1 : ℂ) ∈ scaling_factor_existence δ :=
    mem_rootSet.2 ⟨m0, by rw [← map_one (algebraMap ℚ ℂ), aeval_algebraMap_apply, norm_one_minus_er, map_zero]⟩
  have hP1 := hP 1 hr
  have hd_one_one : aeval (1 : ℂ) P = 1 := by
    have := hP1.2 1 hr (by rwa [one_mul])
    rw [one_mul] at this
    exact (mul_eq_left₀ hP1.1).1 this.symm
  have hq : aeval (1 : ℚ) P = 1 := by
    apply (algebraMap ℚ ℂ).injective
    rw [← aeval_algebraMap_apply, map_one, hd_one_one]
  rw [aeval_preserves_eigenvector_galois_descent_and_valuation_bounds hw1 P, ← map_one (algebraMap ℚ R), aeval_algebraMap_apply, hq, map_one, one_smul]

end section_name_76

section section_scope_18
variable {n : ℕ} (L : structure_alt_jac n)

theorem commutation_aeval_with_intertwining {δ : sq_matrix n ℚ} (hδ : ∀ a, δ * ad L ℚ a = ad L ℚ (δ *ᵥ a) * δ)
    (hs : (minpoly ℚ δ).Separable) {P : ℚ[X]} (hP : multiplicative_nonvanishing_on_set (scaling_factor_existence δ) P) :
    ∀ a, aeval δ P * ad L ℚ a = ad L ℚ (aeval δ P *ᵥ a) * aeval δ P := by
  set h_chosen_element := δ.map (algebraMap ℚ ℂ) with h_mapped_delta
  set Q_symmetric := aeval h_chosen_element P with under_ne_bot_2
  have m0 := minpoly.ne_zero (rational_matrix_is_integral δ)
  have h_local_choice : ∀ z, h_chosen_element * ad L ℂ z = ad L ℂ (h_chosen_element *ᵥ z) * h_chosen_element := ad_equiv_preserved_under_matrix_map L (algebraMap ℚ ℂ) δ hδ
  have analytic_continuation_on_ad : ∀ (c : ℂ) (u : Fin n → ℂ), ad L ℂ (c • u) = c • ad L ℂ u := fun c u => (ad_linear_map_galois_descent_and_valuation_bounds L ℂ).map_smul c u
  have D_action_on_c_via_phi : ad L ℂ 0 = 0 := (ad_linear_map_galois_descent_and_valuation_bounds L ℂ).map_zero
  have bounded_integral_power_and_root : ∀ (μ : ℂ) (w : Fin n → ℂ), w ≠ 0 → h_chosen_element *ᵥ w = μ • w → μ ∈ scaling_factor_existence δ := by
    intro μ w w_is_grade_zero hw
    have e1 := aeval_preserves_eigenvector_galois_descent_and_valuation_bounds hw (minpoly ℚ δ)
    rw [h_mapped_delta, ← aeval_commutes_with_matrix_map, minpoly.aeval, Matrix.map_zero _ (map_zero _), Matrix.zero_mulVec] at e1
    exact mem_rootSet.2 ⟨m0, by by_contra kernel_nonzero; exact w_is_grade_zero ((smul_eq_zero.1 e1.symm).resolve_left kernel_nonzero)⟩
  have commutator_in_r : ∀ (μ ν : ℂ) (u v : Fin n → ℂ), h_chosen_element *ᵥ u = μ • u → h_chosen_element *ᵥ v = ν • v →
      h_chosen_element *ᵥ (ad L ℂ u *ᵥ v) = (μ * ν) • (ad L ℂ u *ᵥ v) := by
    intro μ ν u v hu boolean_component_weight
    rw [Matrix.mulVec_mulVec, h_local_choice, ← Matrix.mulVec_mulVec, boolean_component_weight, hu, analytic_continuation_on_ad, Matrix.mulVec_smul, Matrix.smul_mulVec,
      smul_smul, mul_comm]
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ (μ ν : ℂ) (u v : Fin n → ℂ), h_chosen_element *ᵥ u = μ • u → h_chosen_element *ᵥ v = ν • v →
      Q_symmetric *ᵥ (ad L ℂ u *ᵥ v) = ad L ℂ (Q_symmetric *ᵥ u) *ᵥ (Q_symmetric *ᵥ v) := by
    intro μ ν u v hu boolean_component_weight
    rw [under_ne_bot_2, aeval_preserves_eigenvector_galois_descent_and_valuation_bounds hu, aeval_preserves_eigenvector_galois_descent_and_valuation_bounds boolean_component_weight, analytic_continuation_on_ad, Matrix.mulVec_smul, Matrix.smul_mulVec, smul_smul]
    by_cases h0 : ad L ℂ u *ᵥ v = 0
    · rw [h0, Matrix.mulVec_zero, smul_zero]
    have u0 : u ≠ 0 := by rintro rfl; rw [D_action_on_c_via_phi, Matrix.zero_mulVec] at h0; exact h0 rfl
    have v0 : v ≠ 0 := by rintro rfl; rw [Matrix.mulVec_zero] at h0; exact h0 rfl
    have hb := commutator_in_r μ ν u v hu boolean_component_weight
    rw [aeval_preserves_eigenvector_galois_descent_and_valuation_bounds hb, (hP μ (bounded_integral_power_and_root μ u u0 hu)).2 ν (bounded_integral_power_and_root ν v v0 boolean_component_weight) (bounded_integral_power_and_root _ _ h0 hb), mul_comm]
  have hsq : Squarefree ((minpoly ℚ δ).map (algebraMap ℚ ℂ)) :=
    ((separable_map (algebraMap ℚ ℂ)).2 hs).squarefree
  have hz : aeval (Matrix.toLinAlgEquiv' h_chosen_element) ((minpoly ℚ δ).map (algebraMap ℚ ℂ)) = 0 := by
    have e : aeval (Matrix.toLinAlgEquiv' h_chosen_element) ((minpoly ℚ δ).map (algebraMap ℚ ℂ)) =
        Matrix.toLinAlgEquiv' (aeval h_chosen_element ((minpoly ℚ δ).map (algebraMap ℚ ℂ))) :=
      aeval_algHom_apply (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin n)).toAlgHom h_chosen_element
        ((minpoly ℚ δ).map (algebraMap ℚ ℂ))
    rw [e, aeval_map_algebraMap, h_mapped_delta, ← aeval_commutes_with_matrix_map, minpoly.aeval, Matrix.map_zero _ (map_zero _), map_zero]
  have htop := (Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsq hz).iSup_eigenspace_eq_top
  have generalized_eigenspace_mem_iff : ∀ (μ : ℂ) (u : Fin n → ℂ), u ∈ Module.End.eigenspace (Matrix.toLinAlgEquiv' h_chosen_element) μ → h_chosen_element *ᵥ u = μ • u := by
    intro μ u hu; rw [Module.End.mem_eigenspace_iff] at hu; simpa using hu
  have h1 : ∀ (μ : ℂ) (u : Fin n → ℂ), h_chosen_element *ᵥ u = μ • u → ad_derivation_complement L Q_symmetric u = 0 := by
    intro μ u hu
    have hk : LinearMap.ker (Matrix.toLin' (ad_derivation_complement L Q_symmetric u)) = ⊤ := by
      rw [eq_top_iff, ← htop, iSup_le_iff]
      intro ν v boolean_component_weight
      rw [LinearMap.mem_ker, Matrix.toLin'_apply, ad_derivation_complement_formula, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, homogeneous_form_eval_diophantine_approximation_main_2 μ ν u v hu (generalized_eigenspace_mem_iff ν v boolean_component_weight), sub_self]
    exact Matrix.toLin'.injective (by rw [LinearMap.ker_eq_top.1 hk, map_zero])
  have hF : ad_derivation_complement L Q_symmetric = 0 := by
    refine LinearMap.ker_eq_top.1 (eq_top_iff.2 ?_)
    rw [← htop, iSup_le_iff]
    intro μ u hu
    exact LinearMap.mem_ker.2 (h1 μ u (generalized_eigenspace_mem_iff μ u hu))
  intro a
  have e := congrArg (fun F => F (fun i => algebraMap ℚ ℂ (a i))) hF
  simp only [ad_derivation_complement_formula, LinearMap.zero_apply, sub_eq_zero] at e
  have hQ : Q_symmetric = (aeval δ P).map (algebraMap ℚ ℂ) := (aeval_commutes_with_matrix_map δ P).symm
  rw [hQ, ← ad_map_ring_hom_galois_descent_and_valuation_bounds,
    show ((aeval δ P).map (algebraMap ℚ ℂ)) *ᵥ (fun i => algebraMap ℚ ℂ (a i)) =
      fun i => algebraMap ℚ ℂ ((aeval δ P *ᵥ a) i) from
      funext fun k => (RingHom.map_mulVec (algebraMap ℚ ℂ) (aeval δ P) a k).symm,
    ← ad_map_ring_hom_galois_descent_and_valuation_bounds, ← Matrix.map_mul, ← Matrix.map_mul] at e
  exact Matrix.map_injective (algebraMap ℚ ℂ).injective e

end section_scope_18

theorem unit_eigenvalue_condition_holds : unit_eigenvalue_condition := by
  intro D x hx δ hδ hd hfx
  have hfx' : δ.map (algebraMap ℚ ℝ) *ᵥ x = x := by rw [← rat_cast_eq_algebra_map]; exact hfx
  have hu : IsUnit (δ.map (algebraMap ℚ ℝ)).det := by
    rw [show (δ.map (algebraMap ℚ ℝ)).det = algebraMap ℚ ℝ δ.det from ((algebraMap ℚ ℝ).map_det δ).symm]
    exact ((algebraMap ℚ ℝ).injective.ne_iff.2 hd |>.trans_eq (map_zero _)).isUnit
  have hR := ad_equiv_preserved_under_matrix_map D.L (algebraMap ℚ ℝ) δ hδ
  have hxp : x ∈ special_mu_set D.L := connectedComponentIn_subset _ _ hx
  have hM := hxp.2
  have hK := transpose_conjugation_invariance_of_G D.L hR hu
  have hcx : δ.map (algebraMap ℚ ℝ) * ad D.L ℝ x = ad D.L ℝ x * δ.map (algebraMap ℚ ℝ) := by rw [hR x, hfx']
  have h2 : δ.map (algebraMap ℚ ℝ) * (1 + (2:ℝ) • ad D.L ℝ x ^ 2) =
      (1 + (2:ℝ) • ad D.L ℝ x ^ 2) * δ.map (algebraMap ℚ ℝ) := by
    have := (SemiconjBy.pow_right (show SemiconjBy (δ.map (algebraMap ℚ ℝ)) (ad D.L ℝ x) (ad D.L ℝ x) from hcx) 2).eq
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, this]
  have h_integral : (δ.map (algebraMap ℚ ℝ))ᵀ * (-(transpose_relation D.L ℝ * (1 + (2:ℝ) • ad D.L ℝ x ^ 2))) * δ.map (algebraMap ℚ ℝ) =
      -(transpose_relation D.L ℝ * (1 + (2:ℝ) • ad D.L ℝ x ^ 2)) := by
    calc _ = -((δ.map (algebraMap ℚ ℝ))ᵀ * transpose_relation D.L ℝ * (δ.map (algebraMap ℚ ℝ) * (1 + (2:ℝ) • ad D.L ℝ x ^ 2))) := by
          rw [h2]; simp only [Matrix.mul_neg, Matrix.neg_mul, mul_assoc]
      _ = _ := by rw [← mul_assoc, hK]
  have hsep := minpoly_separable_under_posdef_conjugation hM h_integral hd
  refine ⟨rational_intertwining_fixed_point_condition D hx hδ hd hfx, hsep, eigenvalues_unit_modulus_under_posdef hM h_integral, fun P hP =>
    ⟨rational_intertwining_fixed_point_condition D hx (commutation_aeval_with_intertwining D.L hδ hsep hP) (aeval_det_ne_zero_of_eval_ne_zero fun b hb => (hP b hb).1) ?_, fun a ha => ?_⟩⟩
  · rw [rat_cast_eq_algebra_map, aeval_commutes_with_matrix_map]; exact aeval_eigenvector_preservation hP hfx'
  · have := aeval_eigenvector_preservation hP (R := ℚ) (w := a) (by simpa using ha)
    simpa using this

end almost_complex_lattice_automorphic.expressible_by_small_shifted_circuit
