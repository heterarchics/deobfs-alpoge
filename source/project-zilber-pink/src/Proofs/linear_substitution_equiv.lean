import Proofs.root_height_complexity_bound
import Proofs.adjoin_root_matrix_norm
import Proofs.homogeneous_poly_decomposition_2
import Proofs.graded_polynomial_condition

noncomputable section
namespace bounded_height_framework.D.matrix_proportionality
open NumberField Polynomial

section Substitution
variable {K : Type} [Field K]

def linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials (m j : K) : symplectic_change_of_basis K →ₐ[K] symplectic_change_of_basis K :=
  MvPolynomial.aeval ![MvPolynomial.C m * (MvPolynomial.X 0 - MvPolynomial.C j * MvPolynomial.X 1),
    MvPolynomial.C m * MvPolynomial.X 1]

@[simp] theorem linear_substitution_maps_x0 (m j : K) :
    linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials m j (MvPolynomial.X 0) =
      MvPolynomial.C m * (MvPolynomial.X 0 - MvPolynomial.C j * MvPolynomial.X 1) := by
  simp [linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials]

@[simp] theorem linear_substitution_maps_x1 (m j : K) :
    linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials m j (MvPolynomial.X 1) = MvPolynomial.C m * MvPolynomial.X 1 := by
  simp [linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials]

@[simp] theorem linear_substitution_maps_const (m j c : K) : linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials m j (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials]

def inverse_linear_substitution_alg_hom (m j : K) : symplectic_change_of_basis K →ₐ[K] symplectic_change_of_basis K :=
  MvPolynomial.aeval ![MvPolynomial.C m⁻¹ * (MvPolynomial.X 0 + MvPolynomial.C j * MvPolynomial.X 1),
    MvPolynomial.C m⁻¹ * MvPolynomial.X 1]

def linear_substitution_alg_equiv {m : K} (hm : m ≠ 0) (j : K) : symplectic_change_of_basis K ≃ₐ[K] symplectic_change_of_basis K :=
  AlgEquiv.ofAlgHom (linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials m j) (inverse_linear_substitution_alg_hom m j)
    (by
      have h : MvPolynomial.C m * MvPolynomial.C m⁻¹ = (1 : symplectic_change_of_basis K) := by
        rw [← map_mul, mul_inv_cancel₀ hm, map_one]
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp only [inverse_linear_substitution_alg_hom, AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X,
          AlgHom.coe_id, id_eq]
        simp only [Fin.zero_eta, Matrix.cons_val_zero, map_mul, map_add, linear_substitution_maps_const, linear_substitution_maps_x0,
          linear_substitution_maps_x1]
        linear_combination (MvPolynomial.X 0 : symplectic_change_of_basis K) * h
      · simp only [inverse_linear_substitution_alg_hom, AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X,
          AlgHom.coe_id, id_eq]
        simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, map_mul, linear_substitution_maps_const,
          linear_substitution_maps_x1]
        linear_combination (MvPolynomial.X 1 : symplectic_change_of_basis K) * h)
    (by
      have h : MvPolynomial.C m⁻¹ * MvPolynomial.C m = (1 : symplectic_change_of_basis K) := by
        rw [← map_mul, inv_mul_cancel₀ hm, map_one]
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp only [AlgHom.coe_comp, Function.comp_apply, Fin.zero_eta, linear_substitution_maps_x0, AlgHom.coe_id, id_eq]
        simp only [inverse_linear_substitution_alg_hom, map_mul, map_sub, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          MvPolynomial.algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination (MvPolynomial.X 0 : symplectic_change_of_basis K) * h
      · simp only [AlgHom.coe_comp, Function.comp_apply, Fin.mk_one, linear_substitution_maps_x1, AlgHom.coe_id, id_eq]
        simp only [inverse_linear_substitution_alg_hom, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          MvPolynomial.algebraMap_eq, Matrix.cons_val_one, Matrix.cons_val_zero]
        linear_combination (MvPolynomial.X 1 : symplectic_change_of_basis K) * h)

theorem alg_equiv_coe_to_alg_hom {m : K} (hm : m ≠ 0) (j : K) (p : symplectic_change_of_basis K) :
    linear_substitution_alg_equiv hm j p = linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials m j p := rfl

theorem preserves_homogeneous_degree (m j : K) {p : symplectic_change_of_basis K} {n : ℕ} (hp : p.IsHomogeneous n) :
    (linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials m j p).IsHomogeneous n := by
  have h := hp.aeval (![MvPolynomial.C m * (MvPolynomial.X 0 - MvPolynomial.C j * MvPolynomial.X 1),
    MvPolynomial.C m * MvPolynomial.X 1] : Fin 2 → symplectic_change_of_basis K) (n := 1) (by
      intro i
      fin_cases i
      · have e : MvPolynomial.C m * (MvPolynomial.X 0 - MvPolynomial.C j * MvPolynomial.X 1) =
            MvPolynomial.C m * MvPolynomial.X 0 + MvPolynomial.C (-(m * j)) * MvPolynomial.X (1 : Fin 2) := by
          simp only [map_neg, map_mul]; ring
        simp only [Fin.zero_eta, Matrix.cons_val_zero, e]
        exact (const_mul_is_homogeneous (MvPolynomial.isHomogeneous_X K 0) m).add
          (const_mul_is_homogeneous (MvPolynomial.isHomogeneous_X K 1) _)
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        exact const_mul_is_homogeneous (MvPolynomial.isHomogeneous_X K 1) m)
  rw [one_mul] at h
  exact h

theorem eval_of_linear_substitution (m j : K) (x z : K) (p : symplectic_change_of_basis K) :
    MvPolynomial.eval ![x, z] (linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials m j p) = MvPolynomial.eval ![m * (x - j * z), m * z] p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i ih =>
    simp only [map_mul, ih]
    fin_cases i <;> simp

theorem partial_derivatives_of_substitution (m j : K) (p : symplectic_change_of_basis K) :
    MvPolynomial.pderiv 0 (linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials m j p) = MvPolynomial.C m * linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials m j (MvPolynomial.pderiv 0 p) ∧
    MvPolynomial.pderiv 1 (linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials m j p) = MvPolynomial.C m * linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials m j (MvPolynomial.pderiv 1 p) -
      MvPolynomial.C (m * j) * linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials m j (MvPolynomial.pderiv 0 p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, hp.1, hp.2, hq.1, hq.2]
    constructor <;> ring
  | mul_X p i ih =>
    obtain ⟨h_ih_result, ih1⟩ := ih
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, h_ih_result, ih1]
    fin_cases i
    · simp only [Fin.zero_eta, linear_substitution_maps_x0, MvPolynomial.pderiv_X, map_sub, map_mul,
        Derivation.leibniz, smul_eq_mul, MvPolynomial.pderiv_C, linear_substitution_maps_const]
      simp [Pi.single_apply]
      constructor <;> ring
    · simp only [Fin.mk_one, linear_substitution_maps_x1, MvPolynomial.pderiv_X, map_mul, Derivation.leibniz,
        smul_eq_mul, MvPolynomial.pderiv_C, linear_substitution_maps_const]
      simp [Pi.single_apply]
      constructor <;> ring

end Substitution

section Transform
variable {K : Type} [Field K]

omit [Field K] in
theorem eval_homogeneous_scaling_coeff_subfield_rescaling {R : Type} [CommRing R] {p : MvPolynomial (Fin 2) R} {n : ℕ}
    (hp : p.IsHomogeneous n) (μ x z : R) :
    MvPolynomial.eval ![μ * x, μ * z] p = μ ^ n * MvPolynomial.eval ![x, z] p := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have h := hp (MvPolynomial.mem_support_iff.1 he)
  rw [finsupp_weight_fin_two] at h
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, mul_pow]
  rw [← h, pow_add]
  ring

theorem eval2_scaled_homogeneous {a N : ℕ} {G : (symplectic_change_of_basis K)[X]} (hG : complex_structure_matrix a N G) (μ x z y : K) :
    G.eval₂ (MvPolynomial.eval ![μ * x, μ * z]) (μ ^ a * y) =
      μ ^ (a * N) * G.eval₂ (MvPolynomial.eval ![x, z]) y := by
  rw [eval₂_eq_sum_range, eval₂_eq_sum_range, hG.deg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have epsilon_bound_v2 : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [eval_homogeneous_scaling_coeff_subfield_rescaling (hG.hom i epsilon_bound_v2), mul_pow, ← pow_mul]
  have e : a * N = a * (N - i) + a * i := by rw [← mul_add, Nat.sub_add_cancel epsilon_bound_v2]
  rw [e, pow_add]
  ring

theorem coeff_pderiv_univariate (i : Fin 2) (G : (symplectic_change_of_basis K)[X]) (n : ℕ) :
    (dvd_map i G).coeff n = MvPolynomial.pderiv i (G.coeff n) := by
  rw [dvd_map, finset_sum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq' G.support n]
  split_ifs with h
  · rfl
  · rw [mem_support_iff, not_not] at h
    rw [h, map_zero]

theorem map_commutes_with_transform (G : (symplectic_change_of_basis K)[X]) (α β m j : K) (lam : symplectic_change_of_basis K) :
    weighted_derivative_combination (G.map (linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials m j : symplectic_change_of_basis K →+* symplectic_change_of_basis K)) (m * (α + j * β)) (m * β)
                                     (MvPolynomial.C (m ^ 2) * linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials m j lam) =
      C (MvPolynomial.C (m ^ 2)) * (weighted_derivative_combination G α β lam).map (linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials m j : symplectic_change_of_basis K →+* symplectic_change_of_basis K) := by
  ext1 n
  simp only [weighted_derivative_combination, coeff_add, coeff_C_mul, coeff_pderiv_univariate, coeff_map, coeff_derivative, RingHom.coe_coe]
  rw [(partial_derivatives_of_substitution m j (G.coeff n)).1, (partial_derivatives_of_substitution m j (G.coeff n)).2]
  simp only [map_mul, map_add, map_pow, linear_substitution_maps_const, map_natCast, map_one]
  ring

omit [Field K] in
theorem norm_unit_scalar_divisibility {R : Type} [CommRing R] {G H : R[X]} {u : R} (hu : IsUnit u) (h : R) :
    h ∣ Algebra.norm R (AdjoinRoot.mk G (C u * H)) ↔ h ∣ Algebra.norm R (AdjoinRoot.mk G H) := by
  rw [map_mul, AdjoinRoot.mk_C, map_mul]
  exact ((hu.map (AdjoinRoot.of G)).map (Algebra.norm R)).dvd_mul_left

theorem linear_form_is_homogeneous_linear_substitution_homogeneous_polynomials (m j : K) (i : Fin 2) :
    (linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials m j (MvPolynomial.X i)).IsHomogeneous 1 := by
  have h := preserves_homogeneous_degree m j (MvPolynomial.isHomogeneous_X K i)
  exact h

theorem total_degree_map_leq (m j : K) (p : symplectic_change_of_basis K) :
    (linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials m j p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine (MvPolynomial.totalDegree_finset_sum _ _).trans (Finset.sup_le fun e he => ?_)
  have hX : ∀ i : Fin 2, (linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials m j (MvPolynomial.X i)).totalDegree ≤ 1 := fun i =>
    (linear_form_is_homogeneous_linear_substitution_homogeneous_polynomials m j i).totalDegree_le
  have hmono : linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials m j (MvPolynomial.monomial e (p.coeff e)) =
      MvPolynomial.C (p.coeff e) * (linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials m j (MvPolynomial.X 0) ^ e 0 *
        linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials m j (MvPolynomial.X 1) ^ e 1) := by
    rw [MvPolynomial.monomial_eq, map_mul, linear_substitution_maps_const, Finsupp.prod_fintype _ _ (by simp),
      Fin.prod_univ_two, map_mul, map_pow, map_pow]
  rw [hmono]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  refine (add_le_add (MvPolynomial.totalDegree_pow _ _) (MvPolynomial.totalDegree_pow _ _)).trans ?_
  have hle := MvPolynomial.le_totalDegree he
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hle
  calc e 0 * (linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials m j (MvPolynomial.X 0)).totalDegree + e 1 * (linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials m j (MvPolynomial.X 1)).totalDegree
      ≤ e 0 * 1 + e 1 * 1 := add_le_add (Nat.mul_le_mul_left _ (hX 0)) (Nat.mul_le_mul_left _ (hX 1))
    _ ≤ p.totalDegree := by omega

theorem map_comp_commute {L : Type} [Field L] (φ : K →+* L) (m j : K) :
    (MvPolynomial.map φ).comp (linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials m j : symplectic_change_of_basis K →+* symplectic_change_of_basis K) =
      (linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials (φ m) (φ j) : symplectic_change_of_basis L →+* symplectic_change_of_basis L).comp (MvPolynomial.map φ) := by
  refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
  · simp
  · fin_cases i <;> simp

end Transform

section Model
variable {K : Type} [Field K]

theorem discriminant_map_commute {G : (symplectic_change_of_basis K)[X]} (hG : G.Monic) (m j : K) :
    lift_zmod_equidistribution_approximation (G.map (linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials m j : symplectic_change_of_basis K →+* symplectic_change_of_basis K)) (derivative (G.map (linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials m j : symplectic_change_of_basis K →+* symplectic_change_of_basis K))) =
      linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials m j (lift_zmod_equidistribution_approximation G (derivative G)) := by
  rw [derivative_map, lift_zmod_equidistribution_approximation, lift_zmod_equidistribution_approximation]
  exact (norm_commutes_with_ring_hom_root_height_bounds_3 (linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials m j : symplectic_change_of_basis K →+* symplectic_change_of_basis K) hG (derivative G)).symm

theorem preserved_under_map_linear_substitution_homogeneous_polynomials {a N : ℕ} {G : (symplectic_change_of_basis K)[X]} {α β : K} {lam : symplectic_change_of_basis K} (hD : matrix_step_function_data_structure a N G α β lam)
    {m : K} (hm : m ≠ 0) (j : K) :
    matrix_step_function_data_structure a N (G.map (linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials m j : symplectic_change_of_basis K →+* symplectic_change_of_basis K)) (m * (α + j * β)) (m * β)
      (MvPolynomial.C (m ^ 2) * linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials m j lam) where
  a1 := hD.a1
  N2 := hD.N2
  form := ⟨hD.form.monic.map _, by rw [hD.form.monic.natDegree_map, hD.form.deg], fun i hi => by
    rw [coeff_map]
    exact preserves_homogeneous_degree m j (hD.form.hom i hi)⟩
  is_homogeneous_2 := const_mul_is_homogeneous (preserves_homogeneous_degree m j hD.is_homogeneous_2) _
  divisor_x_is_variable := by
    have hm' : algebraMap K (AlgebraicClosure K) m ≠ 0 := (_root_.map_ne_zero _).2 hm
    rw [Polynomial.map_map, map_comp_commute, ← Polynomial.map_map]
    exact (MulEquiv.irreducible_iff
      (Polynomial.mapEquiv (linear_substitution_alg_equiv hm' (algebraMap K (AlgebraicClosure K) j)).toRingEquiv).toMulEquiv).2
      hD.divisor_x_is_variable
  R := by
    intro h h1 h2
    have hu : IsUnit (MvPolynomial.C (m ^ 2) : symplectic_change_of_basis K) :=
      (isUnit_iff_ne_zero.mpr (pow_ne_zero 2 hm)).map MvPolynomial.C
    rw [discriminant_map_commute hD.form.monic] at h1
    rw [map_commutes_with_transform, lift_zmod_equidistribution_approximation, norm_unit_scalar_divisibility hu,
      ← norm_commutes_with_ring_hom_root_height_bounds_3 (linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials m j : symplectic_change_of_basis K →+* symplectic_change_of_basis K) hD.form.monic] at h2
    have matrix_right_inverse : (linear_substitution_alg_equiv hm j).symm h ∣ lift_zmod_equidistribution_approximation G (derivative G) := by
      have := map_dvd (linear_substitution_alg_equiv hm j).symm h1
      rwa [← alg_equiv_coe_to_alg_hom hm j, AlgEquiv.symm_apply_apply] at this
    have matrix_left_inverse : (linear_substitution_alg_equiv hm j).symm h ∣ lift_zmod_equidistribution_approximation G (weighted_derivative_combination G α β lam) := by
      have := map_dvd (linear_substitution_alg_equiv hm j).symm h2
      rwa [RingHom.coe_coe, ← alg_equiv_coe_to_alg_hom hm j, AlgEquiv.symm_apply_apply] at this
    have hlt := hD.R _ matrix_right_inverse matrix_left_inverse
    have total_coeff_degree : h.totalDegree ≤ ((linear_substitution_alg_equiv hm j).symm h).totalDegree := by
      have := total_degree_map_leq m j ((linear_substitution_alg_equiv hm j).symm h)
      rwa [← alg_equiv_coe_to_alg_hom hm j, AlgEquiv.apply_symm_apply] at this
    omega

theorem eval_transformed_polynomial_linear_substitution_homogeneous_polynomials {a N : ℕ} {G : (symplectic_change_of_basis K)[X]} (hG : complex_structure_matrix a N G) (m j s t : K) (j_plus_one_le_t : 1 + j * t ≠ 0) :
    (G.map (linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials m j : symplectic_change_of_basis K →+* symplectic_change_of_basis K)).eval₂ (MvPolynomial.eval ![1, t / (1 + j * t)])
        ((m / (1 + j * t)) ^ a * s) =
      (m / (1 + j * t)) ^ (a * N) * G.eval₂ (MvPolynomial.eval ![1, t]) s := by
  have boolean_component_weight : ![m * (1 - j * (t / (1 + j * t))), m * (t / (1 + j * t))] =
      ![m / (1 + j * t) * 1, m / (1 + j * t) * t] := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      field_simp
      ring
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp
  have hf : (MvPolynomial.eval ![1, t / (1 + j * t)]).comp (linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials m j : symplectic_change_of_basis K →+* symplectic_change_of_basis K) =
      MvPolynomial.eval ![m / (1 + j * t) * 1, m / (1 + j * t) * t] := by
    refine RingHom.ext fun c => ?_
    rw [RingHom.comp_apply, RingHom.coe_coe, eval_of_linear_substitution, boolean_component_weight]
  rw [eval₂_map, hf, eval2_scaled_homogeneous hG]

end Model

section subalgebra_extension_existence
variable {R : Type} [CommRing R]

theorem aeval_one_X_coeff (p : MvPolynomial (Fin 2) R) (k : ℕ) :
    (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p).coeff k =
      ∑ e ∈ p.support.filter (fun e => e 1 = k), p.coeff e := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', finset_sum_coeff, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, one_pow, one_mul,
    Polynomial.algebraMap_eq, coeff_C_mul_X_pow]
  by_cases h : e 1 = k
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (Ne.symm h), if_neg h]

theorem aeval_X_one_coeff (p : MvPolynomial (Fin 2) R) (k : ℕ) :
    (MvPolynomial.aeval (![X, 1] : Fin 2 → R[X]) p).coeff k =
      ∑ e ∈ p.support.filter (fun e => e 0 = k), p.coeff e := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', finset_sum_coeff, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, one_pow, mul_one,
    Polynomial.algebraMap_eq, coeff_C_mul_X_pow]
  by_cases h : e 0 = k
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (Ne.symm h), if_neg h]

theorem homogeneous_support_unique_degree {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n)
    {e e' : Fin 2 →₀ ℕ} (he : e ∈ p.support) (coroot_commutes_with_other_e : e' ∈ p.support) (i : Fin 2) (h : e i = e' i) : e = e' := by
  have h1 := hp (MvPolynomial.mem_support_iff.1 he)
  have h2 := hp (MvPolynomial.mem_support_iff.1 coroot_commutes_with_other_e)
  rw [finsupp_weight_fin_two] at h1 h2
  ext l
  fin_cases i <;> fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one] at h ⊢ <;> omega

theorem homogeneous_support_filter_coeff {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n) {e : Fin 2 →₀ ℕ}
    (he : e ∈ p.support) (i : Fin 2) :
    ∑ e' ∈ p.support.filter (fun e' => e' i = e i), p.coeff e' = p.coeff e := by
  refine Finset.sum_eq_single_of_mem e (Finset.mem_filter.2 ⟨he, rfl⟩) fun b hb hbe => ?_
  rw [Finset.mem_filter] at hb
  exact absurd (homogeneous_support_unique_degree hp hb.1 he i hb.2) hbe

theorem aeval_one_X_coeff_homogeneous {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n) (k : ℕ) :
    (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p).coeff k = 0 ∨
      ∃ e, (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p).coeff k = p.coeff e := by
  rw [aeval_one_X_coeff]
  rcases (p.support.filter (fun e => e 1 = k)).eq_empty_or_nonempty with h | ⟨e, he⟩
  · left
    rw [h, Finset.sum_empty]
  · right
    rw [Finset.mem_filter] at he
    refine ⟨e, ?_⟩
    rw [← he.2]
    exact homogeneous_support_filter_coeff hp he.1 1

theorem aeval_one_X_coeff_degree_n {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n) :
    (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p).coeff n = p.coeff (Finsupp.single 1 n) := by
  rw [aeval_one_X_coeff, Finset.sum_eq_single (Finsupp.single 1 n)]
  · intro b hb number_field_height_bound_main
    rw [Finset.mem_filter] at hb
    have hw := hp (MvPolynomial.mem_support_iff.1 hb.1)
    rw [finsupp_weight_fin_two] at hw
    exact absurd (finsupp_single_characterization (by omega) hw) number_field_height_bound_main
  · intro h
    by_contra h'
    exact h (Finset.mem_filter.2 ⟨MvPolynomial.mem_support_iff.2 h', by simp⟩)

theorem aeval_X_one_nonzero_homogeneous {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n) (h0 : p ≠ 0) :
    MvPolynomial.aeval (![X, 1] : Fin 2 → R[X]) p ≠ 0 := by
  obtain ⟨e, he⟩ := MvPolynomial.ne_zero_iff.1 h0
  intro hq
  have h := congrArg (fun q => q.coeff (e 0)) hq
  simp only [coeff_zero] at h
  rw [aeval_X_one_coeff, homogeneous_support_filter_coeff hp (MvPolynomial.mem_support_iff.2 he) 0] at h
  exact he h

theorem aeval_homogeneous_natDegree_bound_linear_substitution_homogeneous_polynomials {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n) :
    (MvPolynomial.aeval (![X, 1] : Fin 2 → R[X]) p).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [aeval_X_one_coeff]
  refine Finset.sum_eq_zero fun e he => ?_
  rw [Finset.mem_filter] at he
  have hw := hp (MvPolynomial.mem_support_iff.1 he.1)
  rw [finsupp_weight_fin_two] at hw
  omega

end subalgebra_extension_existence

section Discriminant
variable {K : Type} [Field K]

omit [Field K] in
theorem pderiv_homogeneous_degree_decreases {R : Type} [CommRing R] {p : MvPolynomial (Fin 2) R} {n : ℕ}
    (hp : p.IsHomogeneous n) (i : Fin 2) : (MvPolynomial.pderiv i p).IsHomogeneous (n - 1) := by
  intro e he
  rw [MvPolynomial.coeff_pderiv] at he
  have h2 := hp (left_ne_zero_of_mul he)
  rw [finsupp_weight_fin_two] at h2 ⊢
  fin_cases i <;> simp at h2 <;> omega

omit [Field K] in
theorem derivative_coeff_formula_root_height_bounds_3 {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X]) (i : ℕ) :
    (derivative G).coeff i = MvPolynomial.C ((i : R) + 1) * G.coeff (i + 1) := by
  rw [coeff_derivative, mul_comm]
  congr 1
  simp

omit [Field K] in
theorem derivative_coeff_is_homogeneous_linear_substitution_homogeneous_polynomials {R : Type} [CommRing R] {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : monic_homogeneous_degree_structure a N G) (i : ℕ) : ((derivative G).coeff i).IsHomogeneous (a * (N - 1) - a * i) := by
  rw [derivative_coeff_formula_root_height_bounds_3]
  by_cases hi : i + 1 ≤ N
  · have he : a * (N - 1) - a * i = 0 + a * (N - (i + 1)) := by
      rw [← mul_tsub, zero_add]
      congr 1
      omega
    rw [he]
    exact (MvPolynomial.isHomogeneous_C _ _).mul (hG.hom (i + 1) hi)
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), mul_zero]
    exact MvPolynomial.isHomogeneous_zero _ _ _

omit [Field K] in
theorem derivative_coeff_vanishes_high {R : Type} [CommRing R] {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : monic_homogeneous_degree_structure a N G) (i : ℕ) (hi : N ≤ i) : (derivative G).coeff i = 0 := by
  rw [derivative_coeff_formula_root_height_bounds_3, coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), mul_zero]

theorem complex_structure_matrix.implies_linear_substitution_homogeneous_polynomials {a N : ℕ} {G : (symplectic_change_of_basis K)[X]} (hG : complex_structure_matrix a N G) : monic_homogeneous_degree_structure a N G := ⟨hG.monic, hG.deg, hG.hom⟩

theorem linear_operator_coeff_formula_root_height_bounds_3 (G : (symplectic_change_of_basis K)[X]) (α β : K) (lam : symplectic_change_of_basis K) (i : ℕ) :
    (weighted_derivative_combination G α β lam).coeff i = MvPolynomial.C α * MvPolynomial.pderiv 0 (G.coeff i) +
      MvPolynomial.C β * MvPolynomial.pderiv 1 (G.coeff i) + lam * (derivative G).coeff i := by
  simp only [weighted_derivative_combination, coeff_add, coeff_C_mul, coeff_pderiv_univariate]

theorem linear_op_coeff_vanishes_above_bound {a N : ℕ} {G : (symplectic_change_of_basis K)[X]} (hG : complex_structure_matrix a N G) (α β : K) (lam : symplectic_change_of_basis K) (i : ℕ)
    (hi : N ≤ i) : (weighted_derivative_combination G α β lam).coeff i = 0 := by
  obtain ⟨c, hc⟩ : ∃ c : K, G.coeff i = MvPolynomial.C c := by
    rcases hi.lt_or_eq with h | h
    · exact ⟨0, by rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; exact h), map_zero]⟩
    · exact ⟨1, by rw [← h, ← hG.deg, coeff_natDegree, hG.monic.leadingCoeff, map_one]⟩
  rw [linear_operator_coeff_formula_root_height_bounds_3, hc, derivative_coeff_vanishes_high (complex_structure_matrix.implies_linear_substitution_homogeneous_polynomials hG) i hi]
  simp

theorem coeff_is_homogeneous {a N : ℕ} {G : (symplectic_change_of_basis K)[X]} {α β : K} {lam : symplectic_change_of_basis K} (hD : matrix_step_function_data_structure a N G α β lam)
    (i : ℕ) : ((weighted_derivative_combination G α β lam).coeff i).IsHomogeneous (a * N - 1 - a * i) := by
  by_cases hi : i < N
  · have ha := hD.a1
    have hc := hD.form.hom i hi.le
    have e1 : a * (N - i) = a * N - a * i := mul_tsub a N i
    have e2 : a * (N - 1) = a * N - a := Nat.mul_sub_one a N
    have h3 : a * i + a ≤ a * N := by rw [← mul_add_one]; exact Nat.mul_le_mul_left a hi
    have h1 := pderiv_homogeneous_degree_decreases hc 0
    have h2 := pderiv_homogeneous_degree_decreases hc 1
    have total_coeff_degree : a * (N - i) - 1 = a * N - 1 - a * i := by omega
    rw [total_coeff_degree] at h1 h2
    have h4 := hD.is_homogeneous_2.mul (derivative_coeff_is_homogeneous_linear_substitution_homogeneous_polynomials (complex_structure_matrix.implies_linear_substitution_homogeneous_polynomials hD.form) i)
    have h_deriv_degree_le : a - 1 + (a * (N - 1) - a * i) = a * N - 1 - a * i := by omega
    rw [h_deriv_degree_le] at h4
    rw [linear_operator_coeff_formula_root_height_bounds_3]
    exact ((const_mul_is_homogeneous h1 α).add (const_mul_is_homogeneous h2 β)).add h4
  · rw [linear_op_coeff_vanishes_above_bound hD.form α β lam i (not_lt.1 hi)]
    exact MvPolynomial.isHomogeneous_zero _ _ _

theorem derivative_is_homogeneous {a N : ℕ} {G : (symplectic_change_of_basis K)[X]} (hG : complex_structure_matrix a N G) :
    (lift_zmod_equidistribution_approximation G (derivative G)).IsHomogeneous (N * (a * (N - 1))) :=
  resultant_is_homogeneous_root_height_bounds_3 hG (derivative_coeff_is_homogeneous_linear_substitution_homogeneous_polynomials (complex_structure_matrix.implies_linear_substitution_homogeneous_polynomials hG)) (fun i hi => derivative_coeff_vanishes_high (complex_structure_matrix.implies_linear_substitution_homogeneous_polynomials hG) i
    (by
      by_contra h'
      push_neg at h'
      have : a * i ≤ a * (N - 1) := Nat.mul_le_mul_left a (by omega)
      omega))

theorem resultant_nonzero_linear_substitution_homogeneous_polynomials {a N : ℕ} {G : (symplectic_change_of_basis K)[X]} {α β : K} {lam : symplectic_change_of_basis K} (hD : matrix_step_function_data_structure a N G α β lam) :
    lift_zmod_equidistribution_approximation G (derivative G) ≠ 0 := by
  intro h0
  have ha := hD.a1
  have hN := hD.N2
  have hP : 0 < a * N := Nat.mul_pos (by omega) (by omega)
  have e1 : a * N * (N - 1) = a * N * N - a * N := Nat.mul_sub_one _ _
  have e2 : N * (a * N - 1) = N * (a * N) - N := Nat.mul_sub_one _ _
  have g_inverse_lipschitz : N * (a * N) = a * N * N := mul_comm _ _
  have eventually_property_c_at_top : N ≤ N * (a * N) := Nat.le_mul_of_pos_right N hP
  by_cases phi_zero : lift_zmod_equidistribution_approximation G (weighted_derivative_combination G α β lam) = 0
  · have h := hD.R (MvPolynomial.X 0 ^ (a * N * N)) (by rw [h0]; exact dvd_zero _)
      (by rw [phi_zero]; exact dvd_zero _)
    rw [MvPolynomial.totalDegree_X_pow] at h
    omega
  · have hΦ := resultant_is_homogeneous_root_height_bounds_3 hD.form (w := a * N - 1) (coeff_is_homogeneous hD)
      (fun i hi => linear_op_coeff_vanishes_above_bound hD.form α β lam i (by
        by_contra h'
        push_neg at h'
        have : a * i + a ≤ a * N := by rw [← mul_add_one]; exact Nat.mul_le_mul_left a h'
        omega))
    have h := hD.R _ (by rw [h0]; exact dvd_zero _) (dvd_refl _)
    rw [hΦ.totalDegree phi_zero] at h
    omega

end Discriminant

section Transfer

theorem homogeneous_under_injective_map {R S : Type} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : Function.Injective f) {p : MvPolynomial (Fin 2) R} {n : ℕ}
    (h : (MvPolynomial.map f p).IsHomogeneous n) : p.IsHomogeneous n := by
  intro e he
  apply h
  rw [MvPolynomial.coeff_map]
  exact (map_ne_zero_iff f hf).2 he

theorem preserved_under_injective_map_linear_substitution_homogeneous_polynomials {R S : Type} [CommRing R] [CommRing S] [Nontrivial S] {f : R →+* S}
    (hf : Function.Injective f) {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (h : monic_homogeneous_degree_structure a N (G.map (MvPolynomial.map f))) : monic_homogeneous_degree_structure a N G where
  monic := by
    have hinj := MvPolynomial.map_injective (σ := Fin 2) f hf
    have h1 : (G.map (MvPolynomial.map f)).leadingCoeff = 1 := h.monic
    rw [leadingCoeff_map_of_injective hinj] at h1
    exact hinj (h1.trans (map_one _).symm)
  deg := by rw [← natDegree_map_eq_of_injective (MvPolynomial.map_injective (σ := Fin 2) f hf), h.deg]
  hom i hi := homogeneous_under_injective_map hf (by rw [← coeff_map]; exact h.hom i hi)

theorem aeval_eval_commutes_linear_substitution_homogeneous_polynomials {K : Type} [Field K] (p : MvPolynomial (Fin 2) K) (x : K) :
    (MvPolynomial.aeval (![X, 1] : Fin 2 → K[X]) p).eval x = MvPolynomial.eval ![x, 1] p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i ih =>
    simp only [map_mul, eval_mul, ih, MvPolynomial.aeval_X, MvPolynomial.eval_X]
    fin_cases i <;> simp

theorem aeval_eval_algebra_map {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (p : MvPolynomial (Fin 2) R)
    (x : S) : Polynomial.aeval x (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p) =
      MvPolynomial.eval ![1, x] (MvPolynomial.map (algebraMap R S) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i ih =>
    simp only [map_mul, ih, MvPolynomial.aeval_X, MvPolynomial.map_X, MvPolynomial.eval_X]
    fin_cases i <;> simp

end Transfer

end bounded_height_framework.D.matrix_proportionality
