import Proofs.empty_module_16
import Proofs.theta_function_lattice_2
import Proofs.theta_series_deformation
import Proofs.gaussian_sum_height_bound
import Proofs.periodic_invariant_nonvanishing

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K Matrix Complex bounded_height_framework.gaussian_theta_transformations NumberField Module MvPolynomial

variable {g M k : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

variable {L : Type} [Field L]

private theorem ideal_membership_iff_eval_zero {i : L →+* ℂ} {P : MvPolynomial (derivation_rank_kernel_structure g M) L} :
    P ∈ extended_vanishing_ideal L i Ω M ↔ ∀ z, eval (theta_series_with_shift_gaussian_theta_transformations_3 M Ω z) (map i P) = 0 := by
  rw [extended_vanishing_ideal, RingHom.mem_ker, funext_iff]
  refine forall_congr' fun z => Eq.congr_left ?_
  rw [eval_map]
  exact eval₂_comp_left (Pi.evalRingHom (fun _ => ℂ) z) _ _ P

theorem ideal_is_prime_matrix_quadratic_forms (i : L →+* ℂ) (h : symmetric_positive_definite_imag Ω) : (extended_vanishing_ideal L i Ω M).IsPrime := by
  refine ⟨(Ideal.ne_top_iff_one _).2 fun e => by simpa using ideal_membership_iff_eval_zero.1 e 0, fun {P Q} e => ?_⟩
  have d (P : MvPolynomial (derivation_rank_kernel_structure g M) ℂ) : Differentiable ℂ fun z => eval (theta_series_with_shift_gaussian_theta_transformations_3 M Ω z) P :=
    fun z => (AnalyticOnNhd.eval_mvPolynomial P _ trivial).differentiableAt.comp z
      (differentiable_pi.2 (differentiability_of_complex_matrix_function h) z)
  simp only [ideal_membership_iff_eval_zero, map_mul, mul_eq_zero] at e ⊢
  by_contra o
  rw [not_or] at o
  have n := MeasureTheory.measure_union_null (zero_set_measure_zero_matrix_quadratic_forms (d (map i P)) fun k => o.1 (congrFun k))
    (zero_set_measure_zero_matrix_quadratic_forms (d (map i Q)) fun k => o.2 (congrFun k))
  exact isOpen_univ.measure_ne_zero _ Set.univ_nonempty (MeasureTheory.measure_mono_null (fun z _ => e z) n)

theorem variable_not_in_ideal_matrix_quadratic_forms (i : L →+* ℂ) (h : symmetric_positive_definite_imag Ω) (c : derivation_rank_kernel_structure g M) : X c ∉ extended_vanishing_ideal L i Ω M := by
  exact fun e => theta_function_nonvanishing_matrix_quadratic_forms h c (funext fun z => by simpa using ideal_membership_iff_eval_zero.1 e z)

private theorem exists_coefficient_evaluation (z : theta_data_structure g (M * k) L) (hM : M ≠ 0) (hk : k ≠ 0) (b : connected_decomposition_group_action (Fin g) M) :
    ∃ φ, z.i φ = bilinear_form_evaluation_matrix_quadratic_forms b := by
  obtain ⟨ζ, e⟩ := z.root
  refine ⟨ζ ^ (k ^ 2 * ∑ j, (b.1 j : ℕ) * (b.2 j : ℕ)), ?_⟩
  have M₀ : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  have k₀ : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk
  rw [map_pow, e, ← zpow_natCast, ← ex_mul_pow, bilinear_form_evaluation_matrix_quadratic_forms]
  congr 1
  simp only [dotProduct, embed_real_to_complex_complex_exponential_fundamentals, scaled_base_point]
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp

private theorem homogeneous_polynomial_eval_property (h : symmetric_positive_definite_imaginary Ω) (h₂ : Even M) {Q : MvPolynomial (connected_decomposition_group_action (Fin g) M) ℂ}
    (hQ : Q.IsHomogeneous k) : periodic_eigenform_structure M Ω k fun a => eval (fun b => bilinear_form_evaluation_matrix_quadratic_forms b * lift_to_away_den M Ω a b) Q :=
  periodic_eigenform_structure.eval (w := 1) (fun b => (periodic_eigenform_structure.const (bilinear_form_evaluation_matrix_quadratic_forms b)).mul (theta_weighted_homogeneous h h₂ b)) hQ

private theorem lift_nonvanishing_coefficient_over_L (i : L →+* ℂ) {α β : Type} [Fintype α] {v : α → β → L} {w : α → ℂ} {a : α}
    (w₀ : w a ≠ 0) (hw : ∀ l, ∑ a, w a * i (v a l) = 0) : ∃ c : α → L, c a ≠ 0 ∧ ∀ l, ∑ a, c a * v a l = 0 := by
  let := i.toAlgebra
  obtain ⟨f, hf⟩ := not_forall.1 (mt (forall_dual_apply_eq_zero_iff L (w a)).1 w₀)
  refine ⟨fun a => f (w a), hf, fun l => ?_⟩
  rw [← map_zero f, ← hw l, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_comm, mul_comm (w a), ← smul_eq_mul, ← map_smul]
  rfl

theorem homogeneous_mv_poly_dependency [NumberField L] (z : theta_data_structure g (M * k) L) (hM : M ≠ 0) (h₂ : Even M) (hk : k ≠ 0)
    {α : Type} [Fintype α] {G : α → MvPolynomial (derivation_rank_kernel_structure g M) L} (hG : ∀ a, (G a).IsHomogeneous k)
    (hc : (k * M ^ 2) ^ g < Fintype.card α) : ∃ c : α → L, c ≠ 0 ∧ ∑ a, c a • G a ∈ extended_vanishing_ideal L z.i z.Ω M := by
  choose φ hφ using exists_coefficient_evaluation z hM hk
  choose x hx _ using height_bounded_proportional_point_exists g M (M * k) L z (mul_ne_zero hM hk) (dvd_mul_right M k)
  choose κ infinite_place_coefficient_data hx using hx
  have value (l) {P : MvPolynomial (derivation_rank_kernel_structure g M) L} (hP : P.IsHomogeneous k) :
      eval (fun b => bilinear_form_evaluation_matrix_quadratic_forms b * lift_to_away_den M z.Ω (scaled_lattice_vector_matrix_quadratic_forms_2 (M * k) l) b) (map z.i P) =
        κ l ^ k * z.i (eval (φ * x l) P) := by
    rw [map_eval, ← eval_homogeneous_scalar_mul_gaussian_theta_transformations (hP.map z.i), hx l]
    congr 2
    funext b
    simp only [Pi.smul_apply, Function.comp_apply, Pi.mul_apply, map_mul, hφ, smul_eq_mul]
    ring
  obtain ⟨w, hw, a, w₀⟩ := Fintype.not_linearIndependent_iff.1 fun li => hc.not_ge (by
    simpa using periodic_eigenform_structure.plus_two_bounded_by_l z.symm_implies h₂ hM hk (fun a => homogeneous_polynomial_eval_property z.symm_implies h₂ ((hG a).map z.i)) li)
  obtain ⟨c, c₀, e⟩ := lift_nonvanishing_coefficient_over_L z.i (v := fun a l => eval (φ * x l) (G a)) w₀ fun l =>
    mul_left_cancel₀ (pow_ne_zero k (infinite_place_coefficient_data l)) (by
      simpa only [value l (hG _), Finset.mul_sum, mul_left_comm, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply, mul_zero] using congrFun hw (scaled_lattice_vector_matrix_quadratic_forms_2 (M * k) l))
  have hP : (∑ a, c a • G a).IsHomogeneous k := (homogeneousSubmodule _ L k).sum_mem fun a _ =>
    (homogeneousSubmodule _ L k).smul_mem _ (hG a)
  refine ⟨c, fun o => c₀ (congrFun o a), ideal_membership_iff_eval_zero.2 fun w => ?_⟩
  have zero : (fun a => eval (fun b => bilinear_form_evaluation_matrix_quadratic_forms b * lift_to_away_den M z.Ω a b) (map z.i (∑ a, c a • G a))) = 0 := by
    by_contra o
    obtain ⟨l, hl⟩ := (homogeneous_polynomial_eval_property z.symm_implies h₂ (hP.map z.i)).nonvanishing_at_lattice_point z.symm_implies h₂
      (mul_ne_zero hM hk) dvd_rfl o
    refine hl ?_
    rw [value l hP, show eval (φ * x l) (∑ a, c a • G a) = 0 by simpa [smul_eval] using e l, map_zero,
      mul_zero]
  obtain ⟨P, hper⟩ := z.symm_implies.lift_equiv_from_images
  obtain ⟨t, rfl⟩ := P.surjective w
  obtain ⟨d, -, hd⟩ := theta_function_proportional_to_lattice_sum (M := M) z.symm_implies t
  rw [hper, show theta_series_with_shift_gaussian_theta_transformations_3 M z.Ω (affine_transform z.Ω t) = d • fun b => bilinear_form_evaluation_matrix_quadratic_forms b * lift_to_away_den M z.Ω t b from
    funext fun b => (hd b).trans (mul_assoc ..), eval_homogeneous_scalar_mul_gaussian_theta_transformations (hP.map z.i), congrFun zero t,
    Pi.zero_apply, mul_zero]

end matrix_quadratic_forms
