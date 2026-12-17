import Proofs.dual_valuation_props
import Proofs.lattice_basis_function
import Proofs.theta_function_lattice_2
import Proofs.lattice_analytic_topology

namespace bounded_height_framework_2.gaussian_theta_transformations.Dual.theta_analytic_properties

open matrix_quadratic_forms_2 ring_automorphism_lifting.K ring_automorphism_lifting.K.approximation_hypotheses_valuation_definitions Matrix Complex bounded_height_framework_2.gaussian_theta_transformations

variable {g M : ℕ} {ι : Type} [Fintype ι] {f : (Fin g → ℂ) → ι → ℂ} {Λ : AddSubgroup (Fin g → ℂ)}

private theorem dual_pairing_gaussian {Ω : Matrix (Fin g) (Fin g) ℂ} (h : symmetric_positive_definite_imaginary Ω) (a : V (Fin g))
    (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M) :
    theta_series_with_shift_gaussian_theta_transformations_3 M Ω (ring_automorphism_lifting.K.affine_transform Ω a) b = ex (-(cast_to_complex a.1 ⬝ᵥ ring_automorphism_lifting.K.affine_transform Ω a)) * bilinear_form_evaluation_matrix_quadratic_forms b * sqrt_eight_lambda_eta 1 (scaled_y0 b) (relation_data_fast_growing_bounds_algebraic Ω) a := by
  have e := congrFun (theta_inr_evaluation (P := (Ω, ring_automorphism_lifting.K.affine_transform Ω a)) h b) (.inl (.inl true))
  simp only [derivative_coefficient_map, evaluation_map_matrix_quadratic_forms, Sum.isRight_inr, ite_true, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, theta_series_term_matrix_quadratic_forms,
    basis_expansion_function, one_mul] at e
  rw [e, symmetric_form_expansion h.1, mul_mul_mul_comm, ← complex_exp_add_complex_exponential_fundamentals, neg_add_cancel, complex_exp_at_zero_equals_one, one_mul]

theorem dual_pairing_scalar {Ω : Matrix (Fin g) (Fin g) ℂ} (h : symmetric_positive_definite_imaginary Ω) (w : Fin g → ℂ) (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M) :
    theta_series_with_shift_gaussian_theta_transformations_3 M Ω ((M : ℂ) • w) b = bilinear_form_evaluation_matrix_quadratic_forms b * discrete_gaussian_lattice M Ω w b := by
  obtain ⟨P, hP⟩ := h.lift_equiv_from_images
  obtain ⟨a, rfl⟩ := P.surjective w
  rw [hP]
  have e₁ : (M : ℂ) • ring_automorphism_lifting.K.affine_transform Ω a = ring_automorphism_lifting.K.affine_transform Ω ((M : ℝ) • a) := by
    rw [omega_form_smul, Complex.ofReal_natCast]
  have e₂ : sqrt_eight_lambda_eta 1 (scaled_y0 b) (relation_data_fast_growing_bounds_algebraic Ω) ((M : ℝ) • a) = to_int_finsupp M Ω a b := rfl
  rw [e₁, dual_pairing_gaussian h, e₂, symmetric_positive_definite_imaginary.gaussian_power_formula h, Pi.smul_apply, smul_eq_mul, Prod.smul_fst, real_to_complex_smul,
    omega_form_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, Complex.ofReal_natCast]
  have e₃ : ex (-((M : ℂ) * ((M : ℂ) * (cast_to_complex a.1 ⬝ᵥ ring_automorphism_lifting.K.affine_transform Ω a)))) * ex ((M : ℂ) ^ 2 * (cast_to_complex a.1 ⬝ᵥ ring_automorphism_lifting.K.affine_transform Ω a)) = 1 := by
    rw [← complex_exp_add_complex_exponential_fundamentals, show -((M : ℂ) * ((M : ℂ) * (cast_to_complex a.1 ⬝ᵥ ring_automorphism_lifting.K.affine_transform Ω a))) + (M : ℂ) ^ 2 * (cast_to_complex a.1 ⬝ᵥ ring_automorphism_lifting.K.affine_transform Ω a) = 0 by ring,
      complex_exp_at_zero_equals_one]
  linear_combination (bilinear_form_evaluation_matrix_quadratic_forms b * discrete_gaussian_lattice M Ω (ring_automorphism_lifting.K.affine_transform Ω a) b) * e₃

private theorem lattice_continuous_equiv (h : theta_structure_matrix_quadratic_forms f Λ) (L : (ι → ℂ) ≃L[ℂ] (ι → ℂ)) : theta_structure_matrix_quadratic_forms (L ∘ f) Λ := by
  refine ⟨L.differentiable.comp h.differentiable, fun z => L.map_ne_zero_iff.2 (h.ne_zero z),
    fun z t c k => h.fderiv_condition z t c (L.injective ?_), fun z w => ?_, h.compact⟩
  · rw [L.comp_fderiv] at k
    exact k.trans (map_smul L c _).symm
  · rw [← h.fibre]
    exact exists_congr fun c => by rw [Function.comp, Function.comp, ← map_smul, L.injective.eq_iff]

private theorem lattice_map_scaling {c : ℂ} (hc : c ≠ 0) (z : Fin g → ℂ) :
    z ∈ Λ.map (DistribSMul.toAddMonoidHom (Fin g → ℂ) c) ↔ c⁻¹ • z ∈ Λ := by
  simp only [AddSubgroup.mem_map, DistribSMul.toAddMonoidHom_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [inv_smul_smul₀ hc]
  · exact fun hz => ⟨_, hz, smul_inv_smul₀ hc z⟩

private theorem dual_scaling_invariance (h : theta_structure_matrix_quadratic_forms f Λ) {c : ℂ} (hc : c ≠ 0) :
    theta_structure_matrix_quadratic_forms (fun z => f (c⁻¹ • z)) (Λ.map (DistribSMul.toAddMonoidHom (Fin g → ℂ) c)) := by
  refine ⟨h.differentiable.comp (by fun_prop), fun z => h.ne_zero _, fun z t a k => ?_,
    fun z w => ?_, ?_⟩
  · have d : fderiv ℂ (fun z => f (c⁻¹ • z)) z t = fderiv ℂ f (c⁻¹ • z) (c⁻¹ • t) := by
      have hd : HasFDerivAt (fun z => f (c⁻¹ • z))
          ((fderiv ℂ f (c⁻¹ • z)).comp (c⁻¹ • ContinuousLinearMap.id ℂ (Fin g → ℂ))) z :=
        (h.differentiable _).hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul c⁻¹)
      rw [hd.fderiv]
      rfl
    have := h.fderiv_condition _ _ a (d.symm.trans k)
    exact (smul_eq_zero.1 this).resolve_left (inv_ne_zero hc)
  · rw [h.fibre, lattice_map_scaling hc, smul_sub]
  · obtain ⟨K, hK, hK'⟩ := h.compact
    refine ⟨(c • ·) '' K, hK.image (continuous_const_smul c), fun z => ?_⟩
    obtain ⟨w, hw, hzw⟩ := hK' (c⁻¹ • z)
    exact ⟨c • w, ⟨w, hw, rfl⟩, (lattice_map_scaling hc _).2 (by rwa [smul_sub, inv_smul_smul₀ hc])⟩

def scaled_lattice_image (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) : AddSubgroup (Fin g → ℂ) :=
  (lattice_from_period_matrix_abelian_variety_classification τ).map (DistribSMul.toAddMonoidHom (Fin g → ℂ) (M : ℂ))

theorem scaled_lattice_membership_dual_split_lattice {τ : Matrix (Fin g) (Fin g) ℂ} (z : Fin g → ℂ) :
    z ∈ scaled_lattice_image τ M ↔ star_analytic_gauge_data τ M z := by
  simp only [scaled_lattice_image, AddSubgroup.mem_map, DistribSMul.toAddMonoidHom_apply, lattice_from_period_matrix_abelian_variety_classification,
    AddMonoidHom.mem_range, AddMonoidHom.coe_comp, Function.comp_apply, star_analytic_gauge_data, Dual.affine_transform]
  constructor
  · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
    refine ⟨n, ?_⟩
    show (M : ℂ) • (fromCols τ 1 *ᵥ fun j => ((n j : ℤ) : ℂ)) = _
    rw [← mulVec_smul]
    congr 1
    funext j
    simp
  · rintro ⟨n, rfl⟩
    refine ⟨_, ⟨n, rfl⟩, ?_⟩
    show (M : ℂ) • (fromCols τ 1 *ᵥ fun j => ((n j : ℤ) : ℂ)) = _
    rw [← mulVec_smul]
    congr 1
    funext j
    simp

variable [Algebra dual_algebraic_closure_Q ℂ]

theorem tor {τ : Matrix (Fin g) (Fin g) ℂ} (hM : 0 < M) (hE : Even M) (hτ : is_admissible_theta τ) :
    vanishing_ideal_cone_geometry.complex_analytic_structure (algebraMap dual_algebraic_closure_Q ℂ) (scaled_lattice_image τ M) (theta_series_with_shift_gaussian_theta_transformations_3 M τ) := by
  have s : symmetric_positive_definite_imaginary τ := hτ.1
  have M₀ : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  let L : (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M → ℂ) ≃L[ℂ] (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M → ℂ) :=
    .piCongrRight fun b => .unitsEquivAut ℂ (Units.mk0 (bilinear_form_evaluation_matrix_quadratic_forms b) (complex_exp_ne_zero_complex_exponential_fundamentals _))
  have hf : (fun z => (L ∘ discrete_gaussian_lattice M τ) ((M : ℂ)⁻¹ • z)) = theta_series_with_shift_gaussian_theta_transformations_3 M τ := by
    funext z b
    conv_rhs => rw [← smul_inv_smul₀ M₀ z]
    rw [dual_pairing_scalar s]
    exact mul_comm _ _
  have E : theta_structure_matrix_quadratic_forms (theta_series_with_shift_gaussian_theta_transformations_3 M τ) (scaled_lattice_image τ M) := by
    rw [← hf]
    exact dual_scaling_invariance (lattice_continuous_equiv (module_property_of_basis_function s hE hM.ne') L) M₀
  refine ⟨E.differentiable, E.ne_zero, E.fibre, E.fderiv_condition, E.compact, fun z n n₀ hz => ?_⟩
  obtain ⟨m, hm⟩ := (scaled_lattice_membership_dual_split_lattice _).1 hz
  obtain ⟨y, κ, hκ⟩ := hτ.2 M (fun j => (M * m j : ℚ) / n) hM
  refine ⟨κ, y, ?_⟩
  have hz' : z = Dual.affine_transform τ (fun j => (M * m j : ℚ) / n) := by
    have n₀' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n₀
    rw [← inv_smul_smul₀ n₀' z, Nat.cast_smul_eq_nsmul ℂ, hm]
    simp only [Dual.affine_transform, ← mulVec_smul]
    congr 1
    funext j
    simp only [Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [hz']
  exact hκ

end bounded_height_framework_2.gaussian_theta_transformations.Dual.theta_analytic_properties
