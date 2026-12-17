import Proofs.entrywise_matrix_regularity

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.N.conjugate_transpose_eigenvalue
open Matrix Complex Filter Topology almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic automorphic_forms_lie_algebra.B almost_complex_lattice_automorphic.N.matrix_regularity_and_sqrt
variable {D : data_bundle_almost_complex_lattice_automorphic}

theorem projection_and_eigenvalue_identities {y : vec_2 D.n ℝ} (h : y ∈ D.X) {ξ : vec_2 D.n ℂ} (e : D.pm y *ᵥ ξ = ξ) :
    D.e2 ξ * D.pm y = D.pm y ∧ D.e2 ξ *ᵥ unit_conjugate y = unit_conjugate y + I • ξ := by
  have a : ad D.L ℂ ξ * D.pm y = 0 := ad_L_a_times_conj_ad_L_b_zero (uniform_ball h) e
  have b : ad D.L ℂ ξ *ᵥ unit_conjugate y = I • ξ := by rw [ad_antisymmetric_simultaneous_diagonalization_lie, conjugate_eigenvector_eigenvalue_neg_I (uniform_ball h) e, neg_smul, neg_neg]
  constructor
  · rw [e2, add_mul, add_mul, one_mul, smul_mul_assoc, pow_two, mul_assoc, a, mul_zero, smul_zero, add_zero, add_zero]
  · rw [e2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, b, mulVec_smul, ad_self_zero, smul_zero,
      smul_zero, add_zero]

variable (y₀ y₁ : vec_2 D.n ℝ)
def h_lift_zmod (g : sq_matrix D.n ℂ) : sq_matrix D.n ℂ := (transpose_relation D.L ℂ)⁻¹ * gᵀ * transpose_relation D.L ℂ
def M (g : sq_matrix D.n ℂ) : sq_matrix D.n ℂ := D.pm y₁ * h_lift_zmod g * D.pm y₀ + (1 - D.pm y₁) * (1 - D.pm y₀)
def Φ (g : sq_matrix D.n ℂ) : vec_2 D.n ℂ := I • ((M y₀ y₁ g)⁻¹ *ᵥ ((D.pm y₁ * h_lift_zmod g) *ᵥ unit_conjugate y₀))
theorem inverse_mul_self_eq_one_conjugate_transpose_eigenvalue : (transpose_relation D.L ℂ)⁻¹ * transpose_relation D.L ℂ = 1 := nonsing_inv_mul _ (M_nonsingular (R := ℂ) D.mem).isUnit
theorem one_plus_re_sq_inv : h_lift_zmod (1 : sq_matrix D.n ℂ) = 1 := by rw [h_lift_zmod, transpose_one, mul_one, inverse_mul_self_eq_one_conjugate_transpose_eigenvalue]
theorem hi_expand {g : sq_matrix D.n ℂ} (a : is_good_transform D g) : g * h_lift_zmod g = 1 := mul_eq_one_comm.1 (by
  rw [h_lift_zmod, mul_assoc, mul_assoc, ← mul_assoc gᵀ, unit_conjugates_form a, inverse_mul_self_eq_one_conjugate_transpose_eigenvalue])
theorem ht (t : ℂ) (Z : vec_2 D.n ℂ) : h_lift_zmod (1 + t • ad D.L ℂ Z) = 1 - t • ad D.L ℂ Z := by
  rw [h_lift_zmod, transpose_add, transpose_one, transpose_smul, mul_assoc, add_mul, one_mul, smul_mul_assoc,
    eq_neg_of_add_eq_zero_left (ad_antisymmetry_simultaneous_diagonalization_lie Z), mul_add, mul_smul_comm, mul_neg, ← mul_assoc, inverse_mul_self_eq_one_conjugate_transpose_eigenvalue, one_mul, smul_neg,
    sub_eq_add_neg]
theorem recursive_sequence_def (x : bracket_structure D.n) : matrix_entrywise_polynomial_growth_bound (analytic_at_subalgebra_matrix_regularity_and_sqrt x) fun g : bracket_structure D.n => D.pm y₁ * h_lift_zmod g :=
  (matrix_entrywise_polynomial_growth_bound.const _).mul (((matrix_entrywise_polynomial_growth_bound.const _).mul (matrix_entrywise_polynomial_growth_bound.transpose_2 (A := fun g : bracket_structure D.n => g) fun i j =>
    automorphic_forms_lie_algebra.analyticity_from_differentiability.matrix_eq_entrywise (Φ := fun g : bracket_structure D.n => g) analyticAt_id i j)).mul (matrix_entrywise_polynomial_growth_bound.const _))
theorem matrix_M_is_positive (x : bracket_structure D.n) : matrix_entrywise_polynomial_growth_bound (analytic_at_subalgebra_matrix_regularity_and_sqrt x) fun g : bracket_structure D.n => M y₀ y₁ g := ((recursive_sequence_def y₁ x).mul (matrix_entrywise_polynomial_growth_bound.const _)).add (matrix_entrywise_polynomial_growth_bound.const _)
variable {y₀ y₁}
theorem inverse_matrix_is_positive {x : bracket_structure D.n} (d : (M y₀ y₁ x).det ≠ 0) : matrix_entrywise_polynomial_growth_bound (analytic_at_subalgebra_matrix_regularity_and_sqrt x) fun g : bracket_structure D.n => (M y₀ y₁ g)⁻¹ :=
  fun i j => automorphic_forms_lie_algebra.analyticity_from_differentiability.analytic_inverse_matrix (F := fun g : bracket_structure D.n => M y₀ y₁ g) (matrix_M_is_positive y₀ y₁ x) d i j
theorem phi_is_analytic {x : bracket_structure D.n} (d : (M y₀ y₁ x).det ≠ 0) : AnalyticAt ℂ (E := bracket_structure D.n) (Φ y₀ y₁) x :=
  analytic_at_iff_subalgebra_membership.1 (((inverse_matrix_is_positive d).map_submodule_by_linear ((recursive_sequence_def y₁ x).map_submodule_by_linear (is_polynomial_function_analytic_geometry_and_lie_algebra.const _))).smul I)

variable (h₀ : y₀ ∈ D.X)
include h₀
theorem good_point_struct : M y₀ y₀ 1 = 1 := by
  have s₀ : D.pm y₀ * D.pm y₀ = D.pm y₀ := conjugate_matrix_is_idempotent (uniform_ball h₀)
  rw [M, one_plus_re_sq_inv]
  linear_combination (norm := noncomm_ring) s₀ + s₀
theorem phi_expansion_at_identity (t : ℂ) (Z : vec_2 D.n ℂ) :
    Φ y₀ y₀ (1 + t • ad D.L ℂ Z) = 0 + t • (M y₀ y₀ (1 + t • ad D.L ℂ Z))⁻¹ *ᵥ D.pm y₀ *ᵥ Z := by
  have p : D.pm y₀ * ad D.L ℂ (unit_conjugate y₀) = -I • D.pm y₀ := rat_matrix_det_mul (uniform_ball h₀)
  have p' : D.pm y₀ *ᵥ unit_conjugate y₀ = 0 := neg_sqrt_vec_ker (ad_self_zero _)
  have := I_mul_I
  rw [Φ, ht, ← mulVec_mulVec, sub_mulVec, one_mulVec, smul_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie Z, mulVec_sub, p', mulVec_smul, mulVec_neg,
    mulVec_mulVec Z, p, smul_mulVec, zero_sub, smul_neg, neg_neg, mulVec_smul, mulVec_smul]
  match_scalars
  grind
theorem fderiv_phi_at_identity (Z : vec_2 D.n ℂ) : fderiv ℂ (E := bracket_structure D.n) (Φ y₀ y₀) (1 : sq_matrix D.n ℂ) (ad D.L ℂ Z) = D.pm y₀ *ᵥ Z := by
  have d : (M y₀ y₀ 1).det ≠ 0 := by rw [good_point_struct h₀, det_one]; exact one_ne_zero
  have l : ∀ A B : bracket_structure D.n, (M y₀ y₀ A).det ≠ 0 →
      DifferentiableAt ℂ (fun t : ℂ => (M y₀ y₀ (A + t • B))⁻¹ *ᵥ D.pm y₀ *ᵥ Z) 0 := fun A B d =>
    DifferentiableAt.comp 0 (g := fun g : bracket_structure D.n => (M y₀ y₀ g)⁻¹ *ᵥ D.pm y₀ *ᵥ Z) (f := fun t : ℂ => A + t • B) (by
      rw [zero_smul, add_zero]
      exact (analytic_at_iff_subalgebra_membership.1 ((inverse_matrix_is_positive d).map_submodule_by_linear (is_polynomial_function_analytic_geometry_and_lie_algebra.const _))).differentiableAt) (by fun_prop)
  refine (finite_dimensional_join (phi_is_analytic d).differentiableAt (l (1 : sq_matrix D.n ℂ) (ad D.L ℂ Z) d) fun t => phi_expansion_at_identity h₀ t Z).trans ?_
  change (M y₀ y₀ (1 + (0 : ℂ) • ad D.L ℂ Z))⁻¹ *ᵥ D.pm y₀ *ᵥ Z = _
  rw [zero_smul, add_zero, good_point_struct h₀, inv_one, one_mulVec]
theorem mem_open_map_mul (h₁ : y₁ ∈ D.X) {g : sq_matrix D.n ℂ} (d : (M y₀ y₁ g).det ≠ 0) :
    D.pm y₀ *ᵥ Φ y₀ y₁ g = Φ y₀ y₁ g ∧ D.pm y₁ *ᵥ h_lift_zmod g *ᵥ (unit_conjugate y₀ + I • Φ y₀ y₁ g) = 0 := by
  have s₀ : D.pm y₀ * D.pm y₀ = D.pm y₀ := conjugate_matrix_is_idempotent (uniform_ball h₀)
  have s₁ : D.pm y₁ * D.pm y₁ = D.pm y₁ := conjugate_matrix_is_idempotent (uniform_ball h₁)
  have e : M y₀ y₁ g *ᵥ Φ y₀ y₁ g = I • D.pm y₁ *ᵥ h_lift_zmod g *ᵥ unit_conjugate y₀ := by
    rw [Φ, mulVec_smul, mulVec_mulVec, mul_nonsing_inv _ d.isUnit, one_mulVec, mulVec_mulVec]
  have c : M y₀ y₁ g * D.pm y₀ = D.pm y₁ * M y₀ y₁ g := by
    rw [M]
    linear_combination (norm := noncomm_ring) (D.pm y₁ * h_lift_zmod g - (1 - D.pm y₁)) * s₀ - s₁ * (h_lift_zmod g * D.pm y₀ - (1 - D.pm y₀))
  have a : D.pm y₀ *ᵥ Φ y₀ y₁ g = Φ y₀ y₁ g := sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero d (by
    rw [mulVec_sub, mulVec_mulVec, c, ← mulVec_mulVec, e, mulVec_smul, mulVec_mulVec, s₁, sub_self]))
  refine ⟨a, ?_⟩
  rw [M, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec 1 (D.pm y₀), a, one_mulVec, sub_self,
    mulVec_zero, add_zero] at e
  rw [mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, e, smul_smul, I_mul_I, neg_one_smul, add_neg_cancel]
theorem map_submodule_by_linear (property_N : structural_axioms) (h₁ : y₁ ∈ D.X) {g : sq_matrix D.n ℂ} (d : (M y₀ y₁ g).det ≠ 0) (a : is_good_transform D g) {y : vec_2 D.n ℝ}
    (t : D.structure_morphism_data (Φ y₀ y₁ g) y₀ y) : is_fixed_point_condition D g y₁ y := by
  obtain ⟨matrix_right_inverse, matrix_left_inverse⟩ := mem_open_map_mul h₀ h₁ d
  obtain ⟨m1, double_poly_map⟩ := projection_and_eigenvalue_identities h₀ matrix_right_inverse
  obtain ⟨-, n, -, c⟩ := (property_N D).2.2 y₀ h₀
  have b := unit_product (stability_inverse a (hi_expand a)) ((property_N D).1 _ (n _ matrix_right_inverse))
  refine ((c _ _ b (lift_frame_iff h₀ h₁ b (by rw [mul_assoc, mul_assoc, m1, ← mul_assoc]; exact d)
    (by rwa [← mulVec_mulVec, double_poly_map]))).2.1 g y a).2 ?_
  rw [← mul_assoc, hi_expand a, one_mul]
  exact t

omit h₀
theorem jet_universe_contains_special_set : hypothesis_implies_d := fun ch property_N D y₀ h₀ y₁ h₁ => by
  obtain ⟨-, -, d1, op⟩ := ((ch D).1 y₀ h₀).2 y₁ h₁
  have d : (M y₀ y₁ 1).det ≠ 0 := by rwa [M, one_plus_re_sq_inv, mul_one]
  refine ⟨Φ y₀ y₁, phi_is_analytic d, fun Z e => e ▸ fderiv_phi_at_identity h₀ Z, fun O hO => ?_⟩
  have ev : ∀ᶠ g in 𝓝 (1 : sq_matrix D.n ℂ), (M y₀ y₁ g).det ≠ 0 :=
    (automorphic_forms_lie_algebra.analyticity_from_differentiability.det_analytic_on_univ (F := fun g : bracket_structure D.n => M y₀ y₁ g) (matrix_M_is_positive y₀ y₁ (1 : sq_matrix D.n ℂ))).continuousAt.eventually_ne d
  have e1 : Φ y₀ y₁ 1 = D.co y₀ y₁ := by rw [Φ, M, one_plus_re_sq_inv, mul_one, co]
  have T : Tendsto (Φ y₀ y₁) (𝓝 1) (𝓝[{ξ | D.pm y₀ *ᵥ ξ = ξ}] D.co y₀ y₁) :=
    tendsto_nhdsWithin_iff.2 ⟨by rw [← e1]; exact (phi_is_analytic d).continuousAt, ev.mono fun g d => (mem_open_map_mul h₀ h₁ d).1⟩
  filter_upwards [ev, T (op _ (inter_mem hO self_mem_nhdsWithin))] with g d m a
  obtain ⟨y, ⟨o, hy⟩, e⟩ := m
  exact ⟨y, o, map_submodule_by_linear h₀ property_N h₁ d a (e ▸ (((ch D).1 y₀ h₀).2 y hy).2.1), e⟩

end almost_complex_lattice_automorphic.N.conjugate_transpose_eigenvalue
