module
public import Proofs.schinzel_height_property
public import Proofs.logarithmic_derivative_identity
public import Proofs.homogeneous_poly_lift

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive
open MvPolynomial diophantine_approximation_height_bounds bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.algebraic_independence_bounding.polynomial_l1_norm_height
open Fintype (card)
open scoped Matrix

namespace wronskian_degree_bounds

theorem det_product_expansion_wronskian_degree_bounds {ι κ R : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [CommRing R]
    (P : Matrix ι κ R) (Q : Matrix κ ι R) :
    (P * Q).det = ∑ J : ι → κ, (∏ i, P i (J i)) * (Q.submatrix J id).det := by
  simp only [Matrix.det_apply', Matrix.mul_apply, Matrix.submatrix_apply, id, Finset.prod_univ_sum,
    Fintype.piFinset_univ, Finset.mul_sum, Finset.prod_mul_distrib]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  refine Fintype.sum_equiv (Equiv.arrowCongr p (Equiv.refl κ)) _ _ fun J => ?_
  have h := (Equiv.prod_comp p (fun i => P i (J (p.symm i)))).symm
  simp only [Equiv.symm_apply_apply] at h
  simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id_eq, Equiv.symm_apply_apply, h]
  ring

variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r))

def pderiv_polynomial_lift (k : γ ⊕ Fin s) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ) :=
  f.sum fun n b => Polynomial.monomial n (pderiv k b)

omit [Fintype γ] in
theorem pderiv_coeff_commutes (k : γ ⊕ Fin s) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (n : ℕ) :
    (pderiv_polynomial_lift k f).coeff n = pderiv k (f.coeff n) := by
  simp only [pderiv_polynomial_lift, Polynomial.sum_def, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hn
  · rfl
  · rw [Polynomial.notMem_support_iff.1 hn, map_zero]

theorem property_monotone_in_degree_mv_poly_degree_monotonicity {τ : Type} {g g' : ℕ} {f : Polynomial (MvPolynomial τ ℤ)} (hg : g ≤ g')
    (hf : bounded_univariate_poly_of_mv g f) : bounded_univariate_poly_of_mv g' f :=
  ⟨hf.1.trans hg, fun k => integrality_degree_monotone_polynomial_homogenization_lift hg (hf.2 k)⟩

omit [Fintype γ] in
theorem pderiv_doubles_degree_bound_wronskian_degree_bounds {g : ℕ} {f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hf : bounded_univariate_poly_of_mv g f)
    (k : γ ⊕ Fin s) : bounded_univariate_poly_of_mv (2 * g) (pderiv_polynomial_lift k f) := by
  refine ⟨?_, fun n => by rw [pderiv_coeff_commutes]; exact degree_pderiv (hf.2 n) k⟩
  refine (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun n hn => ?_).trans (hf.1.trans (by omega))
  rw [pderiv_coeff_commutes, Polynomial.coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hn), map_zero]

theorem difference_increases_degree_bound {τ : Type} {g : ℕ} {P Q : MvPolynomial τ ℤ} (hP : main_estimates_and_descent g P) (hQ : main_estimates_and_descent g Q) :
    main_estimates_and_descent (g + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact degree_add_height_degree_bounds_2 hP (degree_neg_height_degree_bounds_2 hQ)

def index_zero_index_type_constructors_3 (k : γ ⊕ Fin s) (l : σ ⊕ Fin r) : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ) :=
  Polynomial.derivative 𝒮.W * (pderiv_polynomial_lift k (𝒮.A l) * 𝒮.B - pderiv_polynomial_lift k 𝒮.B * 𝒮.A l) -
    pderiv_polynomial_lift k 𝒮.W * (Polynomial.derivative (𝒮.A l) * 𝒮.B - Polynomial.derivative 𝒮.B * 𝒮.A l)

def index_one_index_type_constructors_3 {S : Type} [Field S] (c : γ → S) (t : Fin s → S) (ϑ : S) (l : σ ⊕ Fin r) : S :=
  poly_eval_via_split_hom c t ϑ (𝒮.A l) * poly_eval_via_split_hom c t ϑ 𝒮.B * poly_eval_via_split_hom c t ϑ (Polynomial.derivative 𝒮.W)

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem wronskian_denominator_nonzero {S : Type} [Field S] {c : γ → S} {t : Fin s → S} {ϑ : S} (hreg : 𝒮.place_good_condition c t ϑ)
    (l : σ ⊕ Fin r) : index_one_index_type_constructors_3 𝒮 c t ϑ l ≠ 0 := by
  obtain ⟨-, hW, co_intertwining⟩ := hreg
  have h := div_ne_zero_iff.1 (co_intertwining l)
  exact mul_ne_zero (mul_ne_zero h.1 h.2) hW

omit [Fintype σ] [DecidableEq σ] in
theorem solution_formula {S : Type} [Field S] {c : γ → S} {t : Fin s → S} {ϑ : S} (hreg : 𝒮.place_good_condition c t ϑ)
    (w : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.partial_derivative_log_ratio c t ϑ w l = (∑ k, w k * poly_eval_via_split_hom c t ϑ (index_zero_index_type_constructors_3 𝒮 k l)) / index_one_index_type_constructors_3 𝒮 c t ϑ l := by
  obtain ⟨-, hW, co_intertwining⟩ := hreg
  obtain ⟨hA, hB⟩ := div_ne_zero_iff.1 (co_intertwining l)
  rw [derivation_log_ratio.S_linear_in_z, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [derivation_log_ratio.logarithmic_derivative_expression, index_zero_index_type_constructors_3, index_one_index_type_constructors_3, poly_eval_via_split_hom, Polynomial.eval₂_mul, Polynomial.eval₂_sub,
    pderiv_polynomial_lift] at hA hB hW ⊢
  field_simp
  ring

def eval_polynomial_in_mv {S : Type} [Field S] {n : ℕ} (c : γ → S) (t : Fin s → S) (ϑ : S) (z : Fin n → γ → S) :
    Matrix σ (Fin n ⊕ Fin s) S :=
  Matrix.of fun i => Sum.elim (fun b => ∑ k, z b k * poly_eval_via_split_hom c t ϑ (index_zero_index_type_constructors_3 𝒮 (.inl k) (.inl i)))
    fun j => poly_eval_via_split_hom c t ϑ (index_zero_index_type_constructors_3 𝒮 (.inr j) (.inl i))

omit [Fintype σ] [DecidableEq σ] in
theorem solution_via_matrix_vector {S : Type} [Field S] {n : ℕ} {c : γ → S} {t : Fin s → S} {ϑ : S}
    (hreg : 𝒮.place_good_condition c t ϑ) (z : Fin n → γ → S) (y' : Fin n → S) (y : Fin s → S) (i : σ) :
    𝒮.partial_derivative_log_ratio c t ϑ (Sum.elim (∑ b, y' b • z b) y) (.inl i) =
      (eval_polynomial_in_mv 𝒮 c t ϑ z *ᵥ Sum.elim y' y) i / index_one_index_type_constructors_3 𝒮 c t ϑ (.inl i) := by
  rw [solution_formula 𝒮 hreg]
  congr 1
  simp only [Matrix.mulVec, dotProduct, eval_polynomial_in_mv, Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => by ring
  · exact Finset.sum_congr rfl fun j _ => by ring

theorem surjectivity_iff_matrix {S : Type} [Field S] {n : ℕ} {c : γ → S} {t : Fin s → S} {ϑ : S} (hreg : 𝒮.place_good_condition c t ϑ)
    (z : Fin n → γ → S) :
    𝒮.bounded_basis_structure c t ϑ z ↔ ∃ J : σ → Fin n ⊕ Fin s, ((eval_polynomial_in_mv 𝒮 c t ϑ z).submatrix id J).det ≠ 0 := by
  have hD := wronskian_denominator_nonzero 𝒮 hreg
  constructor
  · intro h_deformation
    choose y y' hy using fun i' => h_deformation (Pi.single i' 1)
    let R : Matrix (Fin n ⊕ Fin s) σ S := Matrix.of fun col i' => Sum.elim (y' i') (y i') col
    have h_integral : eval_polynomial_in_mv 𝒮 c t ϑ z * R = Matrix.diagonal fun i => index_one_index_type_constructors_3 𝒮 c t ϑ (.inl i) := by
      ext i i'
      have h1 := hy i' i
      rw [solution_via_matrix_vector 𝒮 hreg, eq_div_iff (hD _)] at h1
      rw [Matrix.mul_apply, Matrix.diagonal_apply]
      change (eval_polynomial_in_mv 𝒮 c t ϑ z *ᵥ Sum.elim (y' i') (y i')) i = _
      rw [← h1, Pi.single_apply]
      split_ifs <;> simp
    have det_bound_divisibility : (eval_polynomial_in_mv 𝒮 c t ϑ z * R).det ≠ 0 := by
      rw [h_integral, Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun i _ => hD _
    by_contra cubic_diophantine_bound_for_helper_fn
    push Not at cubic_diophantine_bound_for_helper_fn
    apply det_bound_divisibility
    rw [← Matrix.det_transpose, Matrix.transpose_mul, det_product_expansion_wronskian_degree_bounds]
    refine Finset.sum_eq_zero fun J _ => ?_
    rw [← Matrix.transpose_submatrix, Matrix.det_transpose, cubic_diophantine_bound_for_helper_fn J, mul_zero]
  · rintro ⟨J, left_kernel_of_one_minus_eps⟩ v
    set P := (eval_polynomial_in_mv 𝒮 c t ϑ z).submatrix id J
    set u := P⁻¹ *ᵥ fun i => v i * index_one_index_type_constructors_3 𝒮 c t ϑ (.inl i)
    let x : Fin n ⊕ Fin s → S := fun col => ∑ i, if J i = col then u i else 0
    have hx : eval_polynomial_in_mv 𝒮 c t ϑ z *ᵥ x = P *ᵥ u := by
      ext i
      simp only [Matrix.mulVec, dotProduct, x, P, Matrix.submatrix_apply, id, Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i' _ => by rw [Finset.sum_ite_eq]; simp
    have hu : P *ᵥ u = fun i => v i * index_one_index_type_constructors_3 𝒮 c t ϑ (.inl i) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 left_kernel_of_one_minus_eps), Matrix.one_mulVec]
    refine ⟨x ∘ Sum.inr, x ∘ Sum.inl, fun i => ?_⟩
    rw [solution_via_matrix_vector 𝒮 hreg, Sum.elim_comp_inl_inr, hx, hu, mul_div_cancel_right₀ _ (hD _)]

def indicator_map (n : ℕ) (i : σ) : Fin n ⊕ Fin s → MvPolynomial (Option ((γ ⊕ (Fin n × γ)) ⊕ Fin s)) ℤ :=
  Sum.elim (fun b => ∑ k : γ, X (some (.inl (.inr (b, k)))) *
      rename (Option.map (Sum.map Sum.inl id)) ((optionEquivLeft ℤ _).symm (index_zero_index_type_constructors_3 𝒮 (.inl k) (.inl i))))
    fun j => rename (Option.map (Sum.map Sum.inl id)) ((optionEquivLeft ℤ _).symm (index_zero_index_type_constructors_3 𝒮 (.inr j) (.inl i)))

def jacobian_determinant_polynomial_wronskian_degree_bounds {n : ℕ} (J : σ → Fin n ⊕ Fin s) : Polynomial (MvPolynomial ((γ ⊕ (Fin n × γ)) ⊕ Fin s) ℤ) :=
  optionEquivLeft ℤ _ (Matrix.of fun i j => indicator_map 𝒮 n i (J j)).det

theorem jacobian_det_submatrix_identity {S : Type} [Field S] {n : ℕ} (c : γ → S) (z : Fin n → γ → S) (t : Fin s → S) (ϑ : S)
    (J : σ → Fin n ⊕ Fin s) :
    poly_eval_via_split_hom (Sum.elim c fun p => z p.1 p.2) t ϑ (jacobian_determinant_polynomial_wronskian_degree_bounds 𝒮 J) = ((eval_polynomial_in_mv 𝒮 c t ϑ z).submatrix id J).det := by
  rw [jacobian_determinant_polynomial_wronskian_degree_bounds, auxiliary_vanishing_and_main_results.homogeneous_decomposition_height.option_eval_eq_aeval_homogeneous_scaling_and_degree_bounds_2, AlgHom.map_det]
  congr 1
  ext i j
  have boolean_component_weight : (fun o : Option ((γ ⊕ (Fin n × γ)) ⊕ Fin s) => o.elim ϑ (Sum.elim (Sum.elim c fun p => z p.1 p.2) t)) ∘
      Option.map (Sum.map Sum.inl id) = fun o => o.elim ϑ (Sum.elim c t) := by
    funext o
    rcases o with _ | k | k <;> rfl
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply, id]
  rcases J j with b | j' <;>
    simp [indicator_map, eval_polynomial_in_mv, aeval_rename, boolean_component_weight, auxiliary_vanishing_and_main_results.homogeneous_decomposition_height.option_equiv_symm_aeval]

theorem degree_bound_preserved_under_rename_wronskian_degree_bounds {τ τ' : Type} {g : ℕ} (e : τ → τ') {f : Polynomial (MvPolynomial τ ℤ)}
    (hf : bounded_univariate_poly_of_mv g f) : bounded_univariate_poly_of_mv g (f.map (rename e).toRingHom) :=
  ⟨Polynomial.natDegree_map_le.trans hf.1, fun k => by
    rw [Polynomial.coeff_map]
    exact degree_bound_rename_injective (hf.2 k) e⟩

omit [Fintype σ] [DecidableEq σ] in
theorem option_equiv_left_degree_bound {g : ℕ} {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} (hsize : 𝒮.size_bound_class ρ g) (k : γ ⊕ Fin s)
    (l : σ ⊕ Fin r) : main_estimates_and_descent (12 * g + 5) ((optionEquivLeft ℤ _).symm (index_zero_index_type_constructors_3 𝒮 k l)) := by
  obtain ⟨-, hW, hB, hA, -⟩ := hsize
  have h_finite_set : ∀ f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), bounded_univariate_poly_of_mv (2 * g) f →
      main_estimates_and_descent (4 * g + 1) ((optionEquivLeft ℤ _).symm f) := fun f hf =>
    integrality_degree_monotone_polynomial_homogenization_lift (by omega) (auxiliary_vanishing_and_main_results.homogeneous_decomposition_height.option_equiv_growth_bound hf)
  have total_degree_le_n := h_finite_set _ (auxiliary_vanishing_and_main_results.homogeneous_decomposition_height.derivative_degree_bound_valuation_height_estimates hW)
  have h_val_nonneg := h_finite_set _ (auxiliary_vanishing_and_main_results.homogeneous_decomposition_height.derivative_degree_bound_valuation_height_estimates (hA l))
  have d_le_b := h_finite_set _ (auxiliary_vanishing_and_main_results.homogeneous_decomposition_height.derivative_degree_bound_valuation_height_estimates hB)
  have local_witness := h_finite_set _ (pderiv_doubles_degree_bound_wronskian_degree_bounds hW k)
  have h_mul_le_mul_23 := h_finite_set _ (pderiv_doubles_degree_bound_wronskian_degree_bounds (hA l) k)
  have h_orthogonal_5 := h_finite_set _ (pderiv_doubles_degree_bound_wronskian_degree_bounds hB k)
  have hA' := h_finite_set _ (property_monotone_in_degree_mv_poly_degree_monotonicity (by omega) (hA l))
  have hB' := h_finite_set _ (property_monotone_in_degree_mv_poly_degree_monotonicity (by omega) hB)
  rw [index_zero_index_type_constructors_3]
  simp only [map_sub, map_mul]
  exact integrality_degree_monotone_polynomial_homogenization_lift (by omega) (difference_increases_degree_bound (product_degree_bound_homogenization_degree_bounds_2 total_degree_le_n (difference_increases_degree_bound (product_degree_bound_homogenization_degree_bounds_2 h_mul_le_mul_23 hB') (product_degree_bound_homogenization_degree_bounds_2 h_orthogonal_5 hA')))
    (product_degree_bound_homogenization_degree_bounds_2 local_witness (difference_increases_degree_bound (product_degree_bound_homogenization_degree_bounds_2 h_val_nonneg hB') (product_degree_bound_homogenization_degree_bounds_2 d_le_b hA'))))

theorem jacobian_poly_degree_bound {g n : ℕ} {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} (hsize : 𝒮.size_bound_class ρ g)
    (J : σ → Fin n ⊕ Fin s) : bounded_univariate_poly_of_mv (card σ * (13 * g + 6 + card σ)) (jacobian_determinant_polynomial_wronskian_degree_bounds 𝒮 J) := by
  refine gheight_optionEquivLeft (height_matrix_det_bound _ fun i j => ?_)
  simp only [Matrix.of_apply]
  rcases J j with b | j'
  · refine integrality_degree_monotone_polynomial_homogenization_lift ?_ (vgt_sum_finite Finset.univ _ fun k _ =>
      product_degree_bound_homogenization_degree_bounds_2 (mvpoly_variable_satisfies _) (degree_bound_rename_injective (option_equiv_left_degree_bound 𝒮 hsize _ _) _))
    have := hsize.1
    rw [Finset.card_univ]
    omega
  · exact integrality_degree_monotone_polynomial_homogenization_lift (by omega) (degree_bound_rename_injective (option_equiv_left_degree_bound 𝒮 hsize _ _) _)

def eval_poly_ring_hom {n : ℕ} (z : Fin n → γ → ℤ) :
    MvPolynomial ((γ ⊕ (Fin n × γ)) ⊕ Fin s) ℤ →+* MvPolynomial (γ ⊕ Fin s) ℤ :=
  eval₂Hom C (Sum.elim (Sum.elim (fun k => X (.inl k)) fun p => C (z p.1 p.2)) fun j => X (.inr j))

omit [Fintype γ] in
theorem substitution_comp_identity {S : Type} [CommRing S] {n : ℕ} (z : Fin n → γ → ℤ) (c : γ → S) (t : Fin s → S) :
    (ring_hom_from_pq c t).comp (eval_poly_ring_hom z) = ring_hom_from_pq (Sum.elim c fun p : Fin n × γ => (z p.1 p.2 : S)) t := by
  refine MvPolynomial.ringHom_ext (fun m => by simp [eval_poly_ring_hom, ring_hom_from_pq]) fun i => ?_
  rcases i with (k | p) | j <;> simp [eval_poly_ring_hom, ring_hom_from_pq]
  exact map_intCast (eval₂Hom (Int.castRingHom S) (Sum.elim c t)) _

omit [Fintype γ] in
theorem evaluation_invariant_under_inl_rename {S : Type} [CommRing S] {n : ℕ} (c : γ → S) (u : Fin n × γ → S) (t : Fin s → S) (Θ : S)
    (W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    poly_eval_via_split_hom (Sum.elim c u) t Θ (W.map (rename (Sum.map Sum.inl id)).toRingHom) = poly_eval_via_split_hom c t Θ W := by
  unfold poly_eval_via_split_hom
  rw [Polynomial.eval₂_map]
  congr 1
  refine MvPolynomial.ringHom_ext (fun m => by simp [ring_hom_from_pq]) fun i => ?_
  rcases i with k | j <;> simp [ring_hom_from_pq]

omit [Fintype γ] in
theorem monic_preserved_under_inl_rename {S : Type} [CommRing S] {n : ℕ} (z : Fin n → γ → ℤ) {c : γ → S} {t : Fin s → S} {Θ : S}
    {W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hW : W.Monic) (exists_orthogonal_nilpotent_element : integral_over_ideal.separable_polynomial_condition c t Θ W) :
    integral_over_ideal.separable_polynomial_condition (Sum.elim c fun p : Fin n × γ => (z p.1 p.2 : S)) t Θ (W.map (rename (Sum.map Sum.inl id)).toRingHom) := by
  intro f hf bounded_integral_power_and_root k
  have hcomp := substitution_comp_identity z c t
  have h1 := exists_orthogonal_nilpotent_element (f.map (eval_poly_ring_hom z)) (Polynomial.degree_map_le.trans_lt (hf.trans_eq (hW.degree_map _)))
    (by rw [poly_eval_via_split_hom, Polynomial.eval₂_map, hcomp]; exact bounded_integral_power_and_root) k
  rwa [Polynomial.coeff_map, ← RingHom.comp_apply, hcomp] at h1

theorem nonvanishing_transfer_across_fields_wronskian_degree_bounds {τ K E : Type} [Field K] [CharZero K] [Field E] [CharZero E] (c : τ → ℚ)
    {W : Polynomial (MvPolynomial (τ ⊕ Fin s) ℤ)} (f : Polynomial (MvPolynomial (τ ⊕ Fin s) ℤ)) (hW : W.Monic)
    {T : Fin s → K} {Θ : K} (hT : AlgebraicIndependent ℚ T) (bounded_integral_power_and_root : poly_eval_via_split_hom (algebraMap ℚ K ∘ c) T Θ W = 0)
    (exists_orthogonal_nilpotent_element : integral_over_ideal.separable_polynomial_condition (algebraMap ℚ K ∘ c) T Θ W) {t₀ : Fin s → E} {h_total_degree_bound_4 : E}
    (h_min_model : poly_eval_via_split_hom (algebraMap ℚ E ∘ c) t₀ h_total_degree_bound_4 W = 0) (hf₀ : poly_eval_via_split_hom (algebraMap ℚ E ∘ c) t₀ h_total_degree_bound_4 f ≠ 0) :
    poly_eval_via_split_hom (algebraMap ℚ K ∘ c) T Θ f ≠ 0 := by
  intro hf
  have log_height_division_bound := Polynomial.modByMonic_add_div f W
  have hR : poly_eval_via_split_hom (algebraMap ℚ K ∘ c) T Θ (f %ₘ W) = 0 := by
    have h1 := congrArg (poly_eval_via_split_hom (algebraMap ℚ K ∘ c) T Θ) log_height_division_bound
    simp only [poly_eval_via_split_hom, Polynomial.eval₂_add, Polynomial.eval₂_mul] at h1 bounded_integral_power_and_root hf ⊢
    rw [bounded_integral_power_and_root, hf, zero_mul, add_zero] at h1
    exact h1
  have h_t_mem_invariant : ideal_vanishes_at_point_diophantine_approximation_framework_2_2 (integral_over_ideal.bounded_coeff_set c) (algebraMap ℚ E ∘ c) := fun q hq => by
    have h0 : aeval c q = 0 := RingHom.mem_ker.1 hq
    have h1 := congrArg (algebraMap ℚ E) h0
    rw [map_zero] at h1
    rw [← h1, ← AlgHom.coe_toRingHom, ← AlgHom.coe_toRingHom, ← RingHom.comp_apply]
    congr 1
    exact MvPolynomial.ringHom_ext (fun m => by simp) fun i => by simp
  have h_deg : ∀ k, ring_hom_from_pq (algebraMap ℚ E ∘ c) t₀ ((f %ₘ W).coeff k) = 0 := fun k =>
    auxiliary_vanishing_and_main_results.homogeneous_decomposition_height.algebraic_indep_specialization c T hT _ t₀ h_t_mem_invariant
      (exists_orthogonal_nilpotent_element _ (Polynomial.degree_modByMonic_lt f hW) hR k)
  have hRE : poly_eval_via_split_hom (algebraMap ℚ E ∘ c) t₀ h_total_degree_bound_4 (f %ₘ W) = 0 := by
    unfold poly_eval_via_split_hom
    rw [Polynomial.eval₂_eq_sum_range]
    exact Finset.sum_eq_zero fun k _ => by rw [h_deg k, zero_mul]
  apply hf₀
  have h2 := congrArg (poly_eval_via_split_hom (algebraMap ℚ E ∘ c) t₀ h_total_degree_bound_4) log_height_division_bound
  simp only [poly_eval_via_split_hom, Polynomial.eval₂_add, Polynomial.eval₂_mul] at h2 h_min_model hRE ⊢
  rw [← h2, hRE, h_min_model, zero_mul, add_zero]

theorem le_round_up {a g n : ℕ} (hn : n ≤ a) : n * (13 * g + 6 + n) + (g + n * g) ≤ tower_growth_function_number_field_approximation_and_witt_vectors a g := by
  have hy : 2 ≤ a + g + 2 := by omega
  have h_sub_ne_zero : (a + g + 2) ^ 9 ≤ tower_growth_function_number_field_approximation_and_witt_vectors a g := Nat.pow_le_pow_right (by omega) (by nlinarith)
  have h7 : 2 ^ 7 ≤ (a + g + 2) ^ 7 := Nat.pow_le_pow_left hy 7
  have hsplit : (a + g + 2) ^ 9 = (a + g + 2) ^ 7 * (a + g + 2) ^ 2 := by ring
  have hsq : n * (13 * g + 6 + n) + (g + n * g) ≤ 2 ^ 7 * (a + g + 2) ^ 2 := by
    have := Nat.mul_le_mul_right g hn
    have := Nat.mul_le_mul_right (13 * g + 6 + n) hn
    nlinarith
  calc n * (13 * g + 6 + n) + (g + n * g) ≤ 2 ^ 7 * (a + g + 2) ^ 2 := hsq
    _ ≤ (a + g + 2) ^ 7 * (a + g + 2) ^ 2 := Nat.mul_le_mul_right _ h7
    _ ≤ tower_growth_function_number_field_approximation_and_witt_vectors a g := hsplit ▸ h_sub_ne_zero

theorem iterate_monotone_in_exponent_height_bounds_transfer {a : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) (g : ℕ) : G^[3] (G g) ≤ G^[6] g := by
  have homogeneous_component_id : ∀ b, b ≤ G b := fun b => by
    have := auxiliary_vanishing_and_main_results.homogeneous_decomposition_height.growth_lower_bound_schanuel_height_main hG b
    nlinarith
  calc G^[3] (G g) = G^[4] g := (Function.iterate_succ_apply G 3 g).symm
    _ ≤ G^[4] (G^[2] g) := (hG.1.iterate 4) ((homogeneous_component_id g).trans (homogeneous_component_id (G g)))
    _ = G^[6] g := (Function.iterate_add_apply G 4 2 g).symm

end wronskian_degree_bounds

open wronskian_degree_bounds in
theorem main_result_5 : sextuple_iterate_extended_schinzel := by
  intro a G hG hnorm γ σ _ _ _ s r g 𝒮 ρ c t ϑ H K _ _ T Θ hcard hsize hH hc hreg hT bounded_integral_power_and_root exists_orthogonal_nilpotent_element E _ _ z t₀ h_total_degree_bound_4 h hz
    h_extra_2 h_extra_bound_5
  set box_theta_transform : γ ⊕ (Fin (card σ) × γ) → ℚ := Sum.elim c fun p => (z p.1 p.2 : ℚ) with mat_vec_eq_delta
  have is_unit_preserved_under_ring_map : ∀ (F : Type) [Field F] [CharZero F], algebraMap ℚ F ∘ box_theta_transform =
      Sum.elim (algebraMap ℚ F ∘ c) fun p : Fin (card σ) × γ => (z p.1 p.2 : F) := by
    intro F _ _
    rw [mat_vec_eq_delta, Sum.comp_elim]
    congr 1
    funext p
    simp
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := (surjectivity_iff_matrix 𝒮 h_extra_2 _).1 h_extra_bound_5
  have hE : poly_eval_via_split_hom (algebraMap ℚ E ∘ box_theta_transform) t₀ h_total_degree_bound_4 (jacobian_determinant_polynomial_wronskian_degree_bounds 𝒮 J) ≠ 0 := by
    rw [is_unit_preserved_under_ring_map E]
    exact (jacobian_det_submatrix_identity 𝒮 _ (fun b k => (z b k : E)) t₀ h_total_degree_bound_4 J).trans_ne left_kernel_of_one_minus_eps
  set W' := 𝒮.W.map (rename (Sum.map Sum.inl id : γ ⊕ Fin s → (γ ⊕ (Fin (card σ) × γ)) ⊕ Fin s)).toRingHom
  have zero_locus_subset : poly_eval_via_split_hom (algebraMap ℚ K ∘ box_theta_transform) T Θ W' = 0 := by
    rw [is_unit_preserved_under_ring_map K, evaluation_invariant_under_inl_rename]
    exact bounded_integral_power_and_root
  have h_separable_cond : integral_over_ideal.separable_polynomial_condition (algebraMap ℚ K ∘ box_theta_transform) T Θ W' := by
    rw [is_unit_preserved_under_ring_map K]
    exact monic_preserved_under_inl_rename z 𝒮.monic exists_orthogonal_nilpotent_element
  have h_w_le_lift : poly_eval_via_split_hom (algebraMap ℚ E ∘ box_theta_transform) t₀ h_total_degree_bound_4 W' = 0 := by
    rw [is_unit_preserved_under_ring_map E, evaluation_invariant_under_inl_rename]
    exact h_extra_2.1
  have hK := nonvanishing_transfer_across_fields_wronskian_degree_bounds box_theta_transform (jacobian_determinant_polynomial_wronskian_degree_bounds 𝒮 J) (𝒮.monic.map _) hT zero_locus_subset h_separable_cond h_w_le_lift hE
  have h_growth_axioms := le_round_up (g := g) (show card σ ≤ a by omega)
  have h_thousand_le := hG.2 g
  have hγ := hsize.1
  have card_sigma_bound : card (γ ⊕ (Fin (card σ) × γ)) ≤ G g := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have := Nat.mul_le_mul_left (card σ) hγ
    omega
  have h_bound_58 : bounded_univariate_poly_of_mv (G g) W' := property_monotone_in_degree_mv_poly_degree_monotonicity (by nlinarith) (degree_bound_preserved_under_rename_wronskian_degree_bounds _ hsize.2.1)
  have hfb : bounded_univariate_poly_of_mv (G g) (jacobian_determinant_polynomial_wronskian_degree_bounds 𝒮 J) := property_monotone_in_degree_mv_poly_degree_monotonicity (by omega) (jacobian_poly_degree_bound 𝒮 hsize J)
  have h_apply_9 : 1 ≤ H + |h| := by linarith [abs_nonneg h]
  have hc' : ∀ k, ht (box_theta_transform k) ≤ H + |h| := by
    rintro (k | p)
    · exact (hc k).trans (by linarith [abs_nonneg h])
    · exact (hz p.1 p.2).trans (by linarith [le_abs_self h])
  have subgroup_le : poly_eval_via_split_hom box_theta_transform t ϑ W' = 0 := by
    rw [mat_vec_eq_delta, evaluation_invariant_under_inl_rename]
    exact hreg.1
  rcases hnorm _ s (G g) W' (jacobian_determinant_polynomial_wronskian_degree_bounds 𝒮 J) box_theta_transform (H + |h|) K T Θ t ϑ card_sigma_bound (𝒮.monic.map _) h_bound_58 hfb h_apply_9 hc' hT zero_locus_subset
    h_separable_cond hK subgroup_le with hrel | kernel_nonzero
  · left
    obtain ⟨P, hP, total_coeff_degree, h_deg, homogeneous_form_eval_diophantine_approximation_main_2⟩ := hrel
    have is_match_at := iterate_monotone_in_exponent_height_bounds_transfer hG g
    refine ⟨P, hP, total_coeff_degree.trans is_match_at, fun α => (h_deg α).trans ?_, homogeneous_form_eval_diophantine_approximation_main_2⟩
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast is_match_at) (by linarith)
  · right
    exact (surjectivity_iff_matrix 𝒮 hreg _).2 ⟨J, (jacobian_det_submatrix_identity 𝒮 c (fun b k => (z b k : ℚ)) t ϑ J).symm.trans_ne kernel_nonzero⟩

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive
