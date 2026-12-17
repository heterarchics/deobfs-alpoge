import Proofs.galois_descent_twist_analytic
import Proofs.projector_transform_id
import Proofs.analytic_matrix_valued_functions
import Proofs.entrywise_matrix_regularity
import Proofs.exp_conjugation_automorphism

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.galois_descent_framework.matrix_flow_and_coordinate_transform
open Matrix Complex Filter Topology NormedSpace
open almost_complex_lattice_automorphic.N (is_good_transform is_fixed_point_condition structural_axioms arc_relation_property)
open almost_complex_lattice_automorphic.N.matrix_regularity_and_sqrt (matrix_entrywise_polynomial_growth_bound is_polynomial_function_analytic_geometry_and_lie_algebra analytic_at_subalgebra_matrix_regularity_and_sqrt analytic_at_iff_subalgebra_membership unit_product stability_inverse)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P (zero_mem_V p_adic_lift_bound E cocycle_multiplicativity)
open almost_complex_lattice_automorphic.group_action_analytic_solution.analytic_matrix_valued_functions (matrix_entry_analytic_analytic_matrix_valued_functions)
variable {D : data_bundle_almost_complex_lattice_automorphic} {x y : vec_2 D.n ℝ} {ξ η Z Z' : vec_2 D.n ℂ} {f f' g : function_fin_to_complex D} {φ ψ : vec_2 D.n ℂ → ℂ} {k l : ℕ}

section
variable {R S : Type} [CommRing R] [CommRing S] (τ : R →+* S)
theorem ext_galois_basis (v : vec_2 D.n R) : v = ∑ i, v i • Pi.single i (1 : R) := by ext j; simp [Pi.single_apply]
theorem map_ad_map (v : vec_2 D.n R) : ad D.L S (τ ∘ v) = (ad D.L R v).map τ := by
  ext i j; simp [ad, Matrix.sum_apply]
theorem phi_mul_vec_compat (G : sq_matrix D.n R) (v : vec_2 D.n R) : G.map τ *ᵥ (τ ∘ v) = τ ∘ (G *ᵥ v) :=
  funext fun j => (RingHom.map_mulVec τ G v j).symm
theorem invertibility_preserved_under_map {G : sq_matrix D.n R} (h : is_good_transform D G) : is_good_transform D (G.map τ) := ⟨by
    have := h.1.map τ
    rwa [RingHom.map_det] at this, fun v => by
  have k : ∀ i, G.map τ * ad D.L S (Pi.single i 1) = ad D.L S (G.map τ *ᵥ Pi.single i 1) * G.map τ := fun i => by
    rw [show (Pi.single i 1 : vec_2 D.n S) = τ ∘ Pi.single i 1 from funext fun j => by simp [Pi.single_apply, apply_ite τ],
      phi_mul_vec_compat, map_ad_map, map_ad_map, ← Matrix.map_mul, ← Matrix.map_mul, h.2]
  rw [ext_galois_basis v]
  simp only [mulVec_sum, mulVec_smul, L.ad_finset_sum, L.ad_smul_linear_bilinear_symplectic_bounds, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
    smul_mul_assoc, k]⟩
end
theorem invertibility_preserved_under_ofReal {G : sq_matrix D.n ℝ} (h : is_good_transform D G) : is_good_transform D (G.map ofReal) := invertibility_preserved_under_map ofRealHom h
theorem mapped_matrix_preserves_domain {G : sq_matrix D.n ℝ} (h : G *ᵥ x ∈ D.X) : is_fixed_point_condition D (G.map ofReal) x (G *ᵥ x) :=
  ⟨h, by rw [← L.mat_vec_mul_commutes_real_embedding, sub_self, mulVec_zero]⟩

theorem e2_fixes_invariant_vector (h : D.pm D.y₀ *ᵥ ξ = ξ) (k : D.pm D.y₀ *ᵥ η = η) : D.e2 ξ *ᵥ η = η := by
  have : ad D.L ℂ ξ *ᵥ η = 0 := by
    rw [← k, mulVec_mulVec]
    exact (congrArg (· *ᵥ η) (N.matrix_regularity_and_sqrt.ad_L_a_times_conj_ad_L_b_zero (N.matrix_regularity_and_sqrt.uniform_ball zero_mem_V) h)).trans (zero_mulVec _)
  simp only [data_bundle_almost_complex_lattice_automorphic.e2, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, this, mulVec_zero, smul_zero, add_zero]
theorem e2_action_on_y0 (h : D.pm D.y₀ *ᵥ ξ = ξ) : D.e2 ξ *ᵥ unit_conjugate D.y₀ = unit_conjugate D.y₀ + I • ξ := by
  have : ad D.L ℂ ξ *ᵥ unit_conjugate D.y₀ = I • ξ := by rw [L.ad_antisymmetric_simultaneous_diagonalization_lie, N.matrix_regularity_and_sqrt.conjugate_eigenvector_eigenvalue_neg_I (N.matrix_regularity_and_sqrt.uniform_ball zero_mem_V) h, neg_smul, neg_neg]
  simp only [data_bundle_almost_complex_lattice_automorphic.e2, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, this, mulVec_smul, N.matrix_regularity_and_sqrt.ad_self_zero,
    smul_zero, add_zero]
theorem annihilates_invariant (k : D.pm D.y₀ *ᵥ η = η) : D.filter_add_step D.y₀ * ad D.L ℂ η = 0 := by
  have a := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.mul_e2_eq_self zero_mem_V k
  have b := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.mul_e2_eq_self zero_mem_V (w := -η) (by rw [mulVec_neg, k])
  rw [data_bundle_almost_complex_lattice_automorphic.e2, L.ad_negation_simultaneous_diagonalization_lie, neg_sq, mul_add, mul_add, mul_neg] at b
  rw [data_bundle_almost_complex_lattice_automorphic.e2, mul_add, mul_add] at a
  linear_combination (norm := module) (2 : ℂ)⁻¹ • a - (2 : ℂ)⁻¹ • b
theorem mul_totalDegree_le_add (A B : sq_matrix D.n ℂ) {G : ℝ → sq_matrix D.n ℂ} {G' : sq_matrix D.n ℂ} (h : ∀ i j, HasDerivAt (fun t => G t i j) (G' i j) 0)
    (C : sq_matrix D.n ℂ) : HasDerivAt (F := N.bracket_structure D.n) (fun t => (A * G t * B + C : sq_matrix D.n ℂ)) (A * G' * B : sq_matrix D.n ℂ) 0 :=
  hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => by
    simp only [Matrix.add_apply, Matrix.mul_apply]
    exact (HasDerivAt.fun_sum fun p _ => (HasDerivAt.fun_sum fun q _ => (h q p).const_mul _).mul_const _).add_const _
section
open scoped Matrix.Norms.Operator
theorem derivative_of_matrix_exponential {n : ℕ} (A : sq_matrix n ℝ) (i j : Fin n) : HasDerivAt (fun t : ℝ => exp (t • A) i j) (A i j) 0 := by
  have := (LinearMap.toContinuousLinearMap (entryLinearMap ℝ ℝ i j)).hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_exp_smul_const A (0 : ℝ))
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at this
  exact this
end
variable (D) in
abbrev shifted_value (v : vec_2 D.n ℝ) (t : ℝ) : sq_matrix D.n ℝ := exp (ad D.L ℝ (t • v))
theorem matrix_exp_at_zero_is_identity (v : vec_2 D.n ℝ) : shifted_value D v 0 = 1 := by rw [shifted_value, zero_smul, L.ad_zero_simultaneous_diagonalization_lie, NormedSpace.exp_zero]
theorem has_deriv_at_flow_map (v : vec_2 D.n ℝ) (i j) : HasDerivAt (fun t => (shifted_value D v t).map ofReal i j) (ad D.L ℂ (unit_conjugate v) i j) 0 := by
  simp only [shifted_value, L.ad_smul_linear_bilinear_symplectic_bounds, L.ad_complex_lifts_real]
  exact (derivative_of_matrix_exponential _ i j).ofReal_comp
theorem flow_in_group (v : vec_2 D.n ℝ) (t : ℝ) : matrix_entrywise_analytic_complex_structure_analytic_matrices.uniformly_expressible_family D (shifted_value D v t) := L.exp_ad_preserves_data_structure D _
theorem flow_tendsto_identity (v : vec_2 D.n ℝ) (hx : x ∈ D.X) : Tendsto (fun t => shifted_value D v t *ᵥ x) (𝓝 0) (𝓝[D.X] x) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun t => (flow_in_group v t).2 x hx⟩
  refine Continuous.tendsto' ?_ _ _ (by rw [matrix_exp_at_zero_is_identity, one_mulVec])
  simp only [shifted_value, L.ad_smul_linear_bilinear_symplectic_bounds]
  exact (L.continuous_exp_smul_delta_alt _).matrix_mulVec continuous_const
theorem det_derivative_at_zero {n : ℕ} : ∃ T : (Fin n → Fin n → ℂ) →L[ℂ] ℂ, HasFDerivAt (fun M : Fin n → Fin n → ℂ => det M) T (1 : sq_matrix n ℂ) ∧
    ∀ V : sq_matrix n ℂ, T V = V.trace := by
  have a : DifferentiableAt ℂ (fun M : Fin n → Fin n → ℂ => det M) (1 : sq_matrix n ℂ) :=
    (matrix_entry_analytic_analytic_matrix_valued_functions.det (𝕜 := ℂ) (F := fun M : Fin n → Fin n → ℂ => M) fun i j =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => Fin n → ℂ) i)).analyticAt _).differentiableAt
  refine ⟨_, a.hasFDerivAt, fun V => ?_⟩
  obtain ⟨p, hp⟩ : ∃ p : Polynomial ℂ, ∀ t : ℂ, det (1 + t • V) = 1 + trace V * t + p.eval t * t ^ 2 :=
    ⟨_, fun t => det_one_add_smul t V⟩
  refine (N.matrix_regularity_and_sqrt.finite_dimensional_join (ψ := fun t => trace V + p.eval t * t) (c := 1) a
    ((p.differentiableAt.mul differentiableAt_id).const_add _) fun t => (hp t).trans ?_).trans (by simp)
  rw [smul_eq_mul]
  ring

variable (D) in
def V (Z ξ : vec_2 D.n ℂ) : vec_2 D.n ℂ := D.pm D.y₀ *ᵥ D.e2 (-ξ) *ᵥ Z
variable (D) in
def la (Z ξ : vec_2 D.n ℂ) : ℂ := (D.filter_add_step D.y₀ * ad D.L ℂ Z * (D.e2 ξ * D.filter_add_step D.y₀)).trace
variable (D) in
def T (k : ℕ) (Z : vec_2 D.n ℂ) (φ : vec_2 D.n ℂ → ℂ) (ξ : vec_2 D.n ℂ) : ℂ := fderiv ℂ φ ξ (V D Z ξ) - k * la D Z ξ * φ ξ
variable (D) in
def avg_det (k : ℕ) (Z : vec_2 D.n ℂ) (f : function_fin_to_complex D) : function_fin_to_complex D := fun y => lifted_derivation_apply D k (re ∘ Z) f y + I * lifted_derivation_apply D k (im ∘ Z) f y
def structure_lt_m (φ : vec_2 D.n ℂ → ℂ) (f : function_fin_to_complex D) (y : vec_2 D.n ℝ) : Prop :=
  AnalyticAt ℂ φ (D.co D.y₀ y) ∧ ∀ᶠ x in 𝓝[D.X] y, f x = φ (D.co D.y₀ x)
theorem cons_matrix_flow_and_coordinate_transform (w : List (vec_2 D.n ℂ)) : cons_vector D k (Z :: w) f = avg_det D k Z (cons_vector D k w f) := rfl
theorem snoc_2 (w : List (vec_2 D.n ℂ)) : cons_vector D k (w ++ [Z]) f = cons_vector D k w (avg_det D k Z f) := List.foldr_append
theorem bound_by_million_times_m_plus_one (a : ℂ) : T D k (a • Z + Z') φ ξ = a * T D k Z φ ξ + T D k Z' φ ξ := by
  simp only [T, V, la, mulVec_add, mulVec_smul, L.ad_additive_adjoint_structure_constants, L.ad_smul_linear_bilinear_symplectic_bounds, mul_add, add_mul, map_add, map_smul, trace_add,
    mul_smul_comm, smul_mul_assoc, trace_smul, smul_eq_mul]
  ring
theorem T_reduces_to_fderiv (h : D.pm D.y₀ *ᵥ ξ = ξ) (e : D.pm D.y₀ *ᵥ η = η) : T D k η φ ξ = fderiv ℂ φ ξ η := by
  rw [T, V, la, annihilates_invariant e, e2_fixes_invariant_vector (by rw [mulVec_neg, h]) e, e, zero_mul, trace_zero, mul_zero, zero_mul, sub_zero]
theorem analytic_fderiv_analytic {v : vec_2 D.n ℂ → vec_2 D.n ℂ} (h : AnalyticAt ℂ φ ξ) (a : AnalyticAt ℂ v ξ) :
    AnalyticAt ℂ (fun ξ => fderiv ℂ φ ξ (v ξ)) ξ :=
  ((ContinuousLinearMap.id ℂ (vec_2 D.n ℂ →L[ℂ] ℂ)).analyticAt_bilinear _).comp₂ h.fderiv a
theorem T_analytic (h : AnalyticAt ℂ φ ξ) : AnalyticAt ℂ (T D k Z φ) ξ :=
  have i : is_polynomial_function_analytic_geometry_and_lie_algebra (analytic_at_subalgebra_matrix_regularity_and_sqrt ξ) fun v : vec_2 D.n ℂ => v := analytic_at_iff_subalgebra_membership.2 analyticAt_id
  (analytic_fderiv_analytic h (analytic_at_iff_subalgebra_membership.1 ((matrix_entrywise_polynomial_growth_bound.const _).map_submodule_by_linear ((is_polynomial_function_analytic_geometry_and_lie_algebra.e2 i.neg_2).map_submodule_by_linear (is_polynomial_function_analytic_geometry_and_lie_algebra.const Z))))).sub ((analyticAt_const.mul
    (Finset.analyticAt_fun_sum _ fun j _ => ((matrix_entrywise_polynomial_growth_bound.const _).mul ((is_polynomial_function_analytic_geometry_and_lie_algebra.e2 i).mul (matrix_entrywise_polynomial_growth_bound.const _))) j j)).mul h)
theorem structure_lt_m.self (h : structure_lt_m φ f y) (hy : y ∈ D.X) : f y = φ (D.co D.y₀ y) := h.2.self_of_nhdsWithin hy
theorem structure_lt_m.congr (h : structure_lt_m φ f y) (e : f =ᶠ[𝓝[D.X] y] g) : structure_lt_m φ g y :=
  ⟨h.1, (h.2.and e).mono fun _ a => a.2.symm.trans a.1⟩

variable (ch : arc_relation_property)
include ch
theorem distance_bound_for_approximants_probabilistic_independence_bounds (hx : x ∈ D.X) : D.pm D.y₀ *ᵥ D.co D.y₀ x = D.co D.y₀ x := (((ch D).1 _ zero_mem_V).2 x hx).1
theorem coordinate_eq_eta {G : sq_matrix D.n ℂ} (t : is_fixed_point_condition D G D.y₀ y) (e : G *ᵥ unit_conjugate D.y₀ = unit_conjugate D.y₀ + I • η) (k : D.pm D.y₀ *ᵥ η = η) :
    D.co D.y₀ y = η := by
  have d := (((ch D).1 _ zero_mem_V).2 y t.1).2.2.1
  have z : D.pm y * D.filter_add_step y = 0 := (N.matrix_regularity_and_sqrt.neg_sqrt_mul_eigen_neg_one (N.matrix_regularity_and_sqrt.rat_matrix_det_mul (N.matrix_regularity_and_sqrt.uniform_ball t.1))).2
  have h : D.pm y *ᵥ D.filter_add_step y *ᵥ _ = D.pm y *ᵥ _ := congrArg (D.pm y *ᵥ ·) t.2
  rw [mulVec_mulVec, z, zero_mulVec, e, mulVec_sub, show D.pm y *ᵥ unit_conjugate y = 0 from N.matrix_regularity_and_sqrt.neg_sqrt_vec_ker (N.matrix_regularity_and_sqrt.ad_self_zero _),
    mulVec_add, mulVec_smul, zero_sub] at h
  have a : (D.pm y * D.pm D.y₀ + (1 - D.pm y) * (1 - D.pm D.y₀)) *ᵥ η = I • D.pm y *ᵥ unit_conjugate D.y₀ := by
    rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, k, sub_mulVec 1 (D.pm D.y₀), one_mulVec, k, sub_self, mulVec_zero,
      add_zero, eq_neg_of_add_eq_zero_left (neg_eq_zero.1 h.symm), smul_neg, smul_smul, I_mul_I, neg_smul, neg_neg, one_smul]
  rw [data_bundle_almost_complex_lattice_automorphic.co, ← mulVec_smul, ← a, mulVec_mulVec, nonsing_inv_mul _ d.isUnit, one_mulVec]
theorem coordinate_map_continuous_matrix_flow_and_coordinate_transform (hy : y ∈ D.X) : Tendsto (D.co D.y₀) (𝓝[D.X] y) (𝓝 (D.co D.y₀ y)) := ((ch D).1 _ zero_mem_V).1 y hy
theorem structure_lt_m.Z_satisfies_relation (h : structure_lt_m φ f y) (hy : y ∈ D.X) : ∀ᶠ x in 𝓝[D.X] y, x ∈ D.X ∧ structure_lt_m φ f x :=
  (eventually_mem_nhdsWithin).and
    (((coordinate_map_continuous_matrix_flow_and_coordinate_transform ch hy).eventually h.1.eventually_analyticAt).and (eventually_eventually_nhdsWithin.2 h.2))
theorem exponential_inverse_identity (hx : x ∈ D.X) : D.e2 (-D.co D.y₀ x) * E D x = 1 :=
  group_action_analytic_solution.polynomial_data_structure.e2_product_one D.mem (N.matrix_regularity_and_sqrt.conjugate_eigenvector_eigenvalue_neg_I (N.matrix_regularity_and_sqrt.uniform_ball zero_mem_V) (distance_bound_for_approximants_probabilistic_independence_bounds ch hx))

variable (property_N : structural_axioms)
include property_N
theorem unit_element_one (hx : x ∈ D.X) : D.twisted_determinant 1 x = 1 := by
  rw [matrix_entrywise_analytic_complex_structure_analytic_matrices.P.shift_identity_analytic_inverse_branch, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.projector_transform_identity (by rw [one_mul, (p_adic_lift_bound ch property_N hx).2.2, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.p_composition_eq_inter zero_mem_V]), det_one]
theorem nonvanishing_on_orbit {G : sq_matrix D.n ℂ} (hx : x ∈ D.X) (a : is_good_transform D G) (t : is_fixed_point_condition D G x y) : D.twisted_determinant G x ≠ 0 :=
  right_ne_zero_of_mul_eq_one ((cocycle_multiplicativity ch property_N hx a t G⁻¹).symm.trans (by rw [nonsing_inv_mul _ a.1, unit_element_one ch property_N hx]))
theorem has_deriv_at_zero_composed (v : vec_2 D.n ℝ) (hx : x ∈ D.X) :
    HasDerivAt (fun t => D.twisted_determinant ((shifted_value D v t).map ofReal) x) (la D (unit_conjugate v) (D.co D.y₀ x)) 0 := by
  obtain ⟨A, a, b⟩ := det_derivative_at_zero (n := D.n)
  have := (a.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 (mul_totalDegree_le_add (D.filter_add_step D.y₀) (E D x * D.filter_add_step D.y₀) (has_deriv_at_flow_map v) (1 - D.filter_add_step D.y₀)) (by
    rw [matrix_exp_at_zero_is_identity, Matrix.map_one _ ofReal_zero ofReal_one, mul_one, ← mul_assoc, (p_adic_lift_bound ch property_N hx).2.2, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.p_composition_eq_inter zero_mem_V,
      add_sub_cancel])
  simp only [data_bundle_almost_complex_lattice_automorphic.twisted_determinant, mul_assoc _ (D.e2 _)]
  exact this.congr_deriv (b _)

variable (galois_span : N.spectral_data_statement)
include galois_span
theorem has_deriv_at_coordinate_flow (v : vec_2 D.n ℝ) (hx : x ∈ D.X) :
    HasDerivAt (fun t => D.co D.y₀ (shifted_value D v t *ᵥ x)) (V D (unit_conjugate v) (D.co D.y₀ x)) 0 := by
  obtain ⟨Φ, a, b, h⟩ := galois_span D _ zero_mem_V _ zero_mem_V
  have i := exponential_inverse_identity ch hx
  have i' := mul_eq_one_comm.1 i
  obtain ⟨c1, c2, -⟩ := p_adic_lift_bound ch property_N hx
  have abs_le_one_cases := stability_inverse c1 i'
  have d := mul_totalDegree_le_add (D.e2 (-D.co D.y₀ x)) (E D x) (has_deriv_at_flow_map v) 0
  have e : (1 : sq_matrix D.n ℂ) = D.e2 (-D.co D.y₀ x) * (shifted_value D v 0).map ofReal * E D x + 0 := by
    rw [matrix_exp_at_zero_is_identity, Matrix.map_one _ ofReal_zero ofReal_one, mul_one, i, add_zero]
  have t : Tendsto (fun t => D.e2 (-D.co D.y₀ x) * (shifted_value D v t).map ofReal * E D x + 0) (𝓝 0) (𝓝 (1 : sq_matrix D.n ℂ)) :=
    e ▸ d.continuousAt.tendsto
  have m := fun x hx G y a t => (((property_N D).2.2 x hx).2.2.2 G y a t).2.1
  refine ((((a.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 d e).const_add
    (D.co D.y₀ x)).congr_deriv ?_).congr_of_eventuallyEq ((t.eventually (h _ univ_mem)).mono fun s hs => ?_)
  · rw [abs_le_one_cases.2, mul_assoc, i, mul_one]
    exact b _ rfl
  · have r := flow_in_group v s
    have a1 : is_good_transform D (D.e2 (-D.co D.y₀ x) * (shifted_value D v s).map ofReal * E D x + 0) := by
      rw [add_zero]; exact unit_product (unit_product abs_le_one_cases (invertibility_preserved_under_ofReal r.1)) c1
    obtain ⟨y, -, one_le_y_x, y2⟩ := hs a1
    obtain ⟨bound_iterated, k_leq_R_bound, -⟩ := p_adic_lift_bound ch property_N one_le_y_x.1
    refine (coordinate_eq_eta ch ((m _ zero_mem_V _ _ bound_iterated k_leq_R_bound _ _ c1).1 ((m _ zero_mem_V _ _ a1 one_le_y_x _ _ c1).2 ?_)) ?_ ?_).trans (congrArg (_ + ·) y2)
    · rw [add_zero, ← mul_assoc, ← mul_assoc, i', one_mul]
      exact (m _ zero_mem_V _ _ c1 c2 _ _ (invertibility_preserved_under_ofReal r.1)).1 (mapped_matrix_preserves_domain (r.2 x hx))
    · rw [← mulVec_mulVec, e2_action_on_y0 (distance_bound_for_approximants_probabilistic_independence_bounds ch one_le_y_x.1), mulVec_add, mulVec_smul, e2_action_on_y0 (distance_bound_for_approximants_probabilistic_independence_bounds ch hx), e2_fixes_invariant_vector (distance_bound_for_approximants_probabilistic_independence_bounds ch hx) (distance_bound_for_approximants_probabilistic_independence_bounds ch one_le_y_x.1),
        smul_add, add_assoc]
    · rw [mulVec_add, distance_bound_for_approximants_probabilistic_independence_bounds ch hx, distance_bound_for_approximants_probabilistic_independence_bounds ch one_le_y_x.1]
theorem transform_k_v_eq_T (v : vec_2 D.n ℝ) (hx : x ∈ D.X) (h : structure_lt_m φ f x) : lifted_derivation_apply D k v f x = T D k (unit_conjugate v) φ (D.co D.y₀ x) := by
  have e : D.co D.y₀ x = D.co D.y₀ (shifted_value D v 0 *ᵥ x) := by rw [matrix_exp_at_zero_is_identity, one_mulVec]
  have j : D.twisted_determinant ((shifted_value D v 0).map ofReal) x = 1 := by rw [matrix_exp_at_zero_is_identity, Matrix.map_one _ ofReal_zero ofReal_one, unit_element_one ch property_N hx]
  refine (((((h.1.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 (has_deriv_at_coordinate_flow ch property_N galois_span v hx) e).fun_div
    ((has_deriv_at_zero_composed ch property_N v hx).fun_pow k) (by rw [j, one_pow]; exact one_ne_zero)).congr_deriv ?_).congr_of_eventuallyEq
      (((flow_tendsto_identity v hx).eventually h.2).mono fun t ht => congrArg (· / _) ht)).deriv
  simp only [j, one_pow, Function.comp, ← e, T, div_one, mul_one, ContinuousLinearMap.coe_restrictScalars']
  ring
theorem transform_Z_eq_T (hx : x ∈ D.X) (h : structure_lt_m φ f x) : avg_det D k Z f x = T D k Z φ (D.co D.y₀ x) := by
  rw [avg_det, transform_k_v_eq_T ch property_N galois_span _ hx h, transform_k_v_eq_T ch property_N galois_span _ hx h, add_comm, ← bound_by_million_times_m_plus_one]
  exact congrArg (T D k · φ _) ((add_comm _ _).trans (group_action_analytic_solution.polynomial_data_structure.complex_decomposition_real_imag Z).symm)
theorem structure_lt_m.indicator_vec (h : structure_lt_m φ f y) (hy : y ∈ D.X) : structure_lt_m (T D k Z φ) (avg_det D k Z f) y :=
  ⟨T_analytic h.1, (h.Z_satisfies_relation ch hy).mono fun _ a => transform_Z_eq_T ch property_N galois_span a.1 a.2⟩
theorem local_analytic_representation {G : sq_matrix D.n ℝ} (r : matrix_entrywise_analytic_complex_structure_analytic_matrices.uniformly_expressible_family D G) (hy : y ∈ D.X) : ∃ Ψ : vec_2 D.n ℂ → vec_2 D.n ℂ, AnalyticAt ℂ Ψ (D.co D.y₀ y) ∧
    ∀ᶠ x in 𝓝[D.X] y, D.co D.y₀ (G *ᵥ x) = Ψ (D.co D.y₀ x) := by
  obtain ⟨Φ, a, -, h⟩ := galois_span D _ zero_mem_V _ (r.2 y hy)
  have m := fun G y a t => ((property_N D).2.2 _ zero_mem_V).2.2.2 G y a t
  have c := fun x (hx : x ∈ D.X) => unit_product (invertibility_preserved_under_ofReal r.1) (p_adic_lift_bound ch property_N hx).1
  have t := fun x (hx : x ∈ D.X) =>
    ((m _ _ (p_adic_lift_bound ch property_N hx).1 (p_adic_lift_bound ch property_N hx).2.1).2.1 _ _ (invertibility_preserved_under_ofReal r.1)).1 (mapped_matrix_preserves_domain (r.2 x hx))
  have u := mul_nonsing_inv _ (c y hy).1
  have a1 : AnalyticAt ℂ (F := N.bracket_structure D.n) (fun q => (G.map ofReal * D.e2 q * (G.map ofReal * E D y)⁻¹ : sq_matrix D.n ℂ))
    (D.co D.y₀ y) := (((matrix_entrywise_polynomial_growth_bound.const _).mul (is_polynomial_function_analytic_geometry_and_lie_algebra.e2 (analytic_at_iff_subalgebra_membership.2 analyticAt_id))).mul (matrix_entrywise_polynomial_growth_bound.const _)).analytic
  have t1 : Tendsto (fun q => G.map ofReal * D.e2 q * (G.map ofReal * E D y)⁻¹) (𝓝 (D.co D.y₀ y)) (𝓝 1) :=
    u ▸ a1.continuousAt.tendsto
  refine ⟨_, a.comp_of_eq a1 u, ?_⟩
  filter_upwards [(t1.comp (coordinate_map_continuous_matrix_flow_and_coordinate_transform ch hy)).eventually (h _ univ_mem), self_mem_nhdsWithin] with x q hx
  have a2 := unit_product (c x hx) (stability_inverse (c y hy) u)
  obtain ⟨y', -, k_leq_R_bound, card_le_two_pow_T⟩ := q a2
  have block_matrix_assembly := ((m _ _ (c y hy) (t y hy)).2.1 _ _ a2).1 k_leq_R_bound
  rw [nonsing_inv_mul_cancel_right _ _ (c y hy).1] at block_matrix_assembly
  exact (m _ _ (c x hx) (t x hx)).1 _ block_matrix_assembly ▸ card_le_two_pow_T

end almost_complex_lattice_automorphic.galois_descent_framework.matrix_flow_and_coordinate_transform
