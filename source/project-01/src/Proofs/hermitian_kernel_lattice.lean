import Proofs.voronoi_lattice_morphism
import Proofs.height_proportionality_relation
import Proofs.kernel_lattice_decomposition
import Proofs.hermitian_kernel_lattice_decomp
import Proofs.hermitian_lattice_decomp
import Proofs.c_function_cocycle_identities
import Proofs.spec_point_lattice_period

namespace matrix_quadratic_forms_2.height_approximation_main

open ring_automorphism_lifting.K galois_stabilizer_spec Matrix CategoryTheory
open scoped ComplexOrder

namespace hermitian_kernel_lattice_decomposition

variable {g m : ℕ} {Ω N H : Matrix (Fin g) (Fin g) ℂ} {ϑ : (Fin g → ℂ) → Fin m → ℂ}

noncomputable def eval_2 (Ω N H : Matrix (Fin g) (Fin g) ℂ) (ϑ : (Fin g → ℂ) → Fin m → ℂ) (i : Fin m)
    (a : V (Fin g)) : ℂ :=
  Complex.exp (-(Real.pi / 2) * group_action_lifting.T.subfield_bounded_by_D_w H (N *ᵥ affine_transform Ω a) (N *ᵥ affine_transform Ω a)) * ϑ (N *ᵥ affine_transform Ω a) i

theorem scaled_hermitian_form_identity (z y : Fin g → ℂ) :
    group_action_lifting.T.subfield_bounded_by_D_w ((16 : ℂ) • (Nᴴ * H * N)) z y = 16 * group_action_lifting.T.subfield_bounded_by_D_w H (N *ᵥ z) (N *ᵥ y) := by
  simp only [group_action_lifting.T.subfield_bounded_by_D_w, smul_mulVec, ← mulVec_mulVec, dotProduct_smul, dotProduct_mulVec, star_mulVec, smul_eq_mul]

theorem c_prime_is_valid (sym_implies : symmetric_positive_definite_imaginary Ω) (star_self_adjoint_expression : H.IsHermitian) (diff : Differentiable ℂ ϑ)
    (hs : ∀ a b, (group_action_lifting.T.subfield_bounded_by_D_w H (N *ᵥ affine_transform Ω a) (N *ᵥ affine_transform Ω b)).im = sym a b) (i : Fin m) : structure_differentiable_at_zero Ω 1 (eval_2 Ω N H ϑ i) := by
  have h_is_hermitian_3 : ((16 : ℂ) • (Nᴴ * H * N)).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, (isHermitian_conjTranspose_mul_mul N star_self_adjoint_expression).eq, star_ofNat]
  obtain ⟨f, f1, f2⟩ := group_action_lifting.T.c_function_identities.c_prime_is_valid sym_implies h_is_hermitian_3 fun a b => by
    rw [scaled_hermitian_form_identity, Complex.mul_im, hs]
    norm_num
  refine ⟨fun z => Complex.exp (-(Real.pi / 32) * f z) * ϑ (N *ᵥ z) i,
    ((f1.const_mul _).cexp).mul ((differentiable_pi.1 diff i).comp
      (LinearMap.toContinuousLinearMap (mulVecLin N)).differentiable), fun a => ?_⟩
  simp only [eval_2, f2, scaled_hermitian_form_identity, ex, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring_nf

theorem admissible_fn_periodic {Λ : AddSubgroup (Fin g → ℂ)} (fin_measurable : group_action_lifting.T.theta_function_transformation_theta_function_analytic_lattice Λ H ϑ)
    (hs : ∀ a b, (group_action_lifting.T.subfield_bounded_by_D_w H (N *ᵥ affine_transform Ω a) (N *ᵥ affine_transform Ω b)).im = sym a b) {l : V (Fin g)}
    (hl : N *ᵥ affine_transform Ω l ∈ Λ) : ∃ χ : ℂ, ∀ i, sqrt_eight_lambda_eta 1 l (eval_2 Ω N H ϑ i) = χ • eval_2 Ω N H ϑ i := by
  obtain ⟨χ, -, h⟩ := fin_measurable.affine_transform _ hl
  refine ⟨χ, fun i => funext fun a => ?_⟩
  set x := N *ᵥ affine_transform Ω a
  set y := N *ᵥ affine_transform Ω l
  have hs' : (group_action_lifting.T.subfield_bounded_by_D_w H x y).im = sym a l := hs a l
  have e : N *ᵥ affine_transform Ω (a + l) = x + y := by rw [omega_form_additive, mulVec_add]
  have key : ex (1 * sym l a) * Complex.exp (-(Real.pi / 2) * group_action_lifting.T.subfield_bounded_by_D_w H (x + y) (x + y)) *
      Complex.exp (Real.pi * (group_action_lifting.T.subfield_bounded_by_D_w H x y + group_action_lifting.T.subfield_bounded_by_D_w H y y / 2)) =
        Complex.exp (-(Real.pi / 2) * group_action_lifting.T.subfield_bounded_by_D_w H x x) := by
    rw [ex, ← Complex.exp_add, ← Complex.exp_add, group_action_lifting.T.c_function_identities.bilinear_c_function_identities, group_action_lifting.T.c_function_identities.hermitian_symmetry_c_function_identities fin_measurable.star_self_adjoint_expression x y]
    congr 1
    have c := Complex.sub_conj (group_action_lifting.T.subfield_bounded_by_D_w H x y)
    have s : sym l a = -sym a l := by simp only [sym, dotProduct_comm l.1, dotProduct_comm l.2]; ring
    rw [s, ← hs']
    push_cast at c ⊢
    linear_combination (Real.pi / 2 : ℂ) * c
  simp only [sqrt_eight_lambda_eta, eval_2, e, h, Pi.smul_apply, smul_eq_mul]
  linear_combination (χ * ϑ x i) * key

end hermitian_kernel_lattice_decomposition

theorem namespace_composition_height_approximation_main : hermitian_kernel_lattice_decomposition := by
  intro K _ A e m c U t u hu
  have hΛ := hermitian_kernel_lattice_decomposition.kernel_is_lattice hu
  obtain ⟨H, ϑ, fin_measurable, co⟩ := hermitian_kernel_lattice_decomposition.nonvanishing_auxiliary_polynomial c hu hΛ
  have ne : ϑ ≠ 0 := fun z => by
    obtain ⟨j, -, hj, -⟩ := co 0
    exact hj.ne_zero (by rw [z]; rfl)
  obtain ⟨Ω, N, k, sym_implies, hN, k₀, ker, exp, hs⟩ :=
    hermitian_kernel_lattice_decomposition.existence_positive_definite_lattice_decomposition hΛ (hermitian_kernel_lattice_decomposition.positive_definite_from_kernel c hΛ fin_measurable co) (group_action_lifting.T.theta_function_transformation_theta_function_analytic_lattice.to_nat_primrec fin_measurable hΛ ne).2.1
  let cover : V (Fin (dim A)) →+ valuation_ring_structure A (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)) :=
    .mk' (fun a => u (N *ᵥ affine_transform Ω a)) fun a b => by rw [omega_form_additive, mulVec_add, map_add]
  exact ⟨k, ⟨{
    Ω := Ω
    linear := N
    cover := cover
    form := hermitian_kernel_lattice_decomposition.eval_2 Ω N H ϑ
    symm_implies := sym_implies
    det_ne_zero := hN
    ne_zero := k₀
    opens_range_cover := fun _ => rfl
    kernel := fun a h => ker a h
    exponent := fun l => exp l
    variable_inclusion_map_substitution_polynomial_construction := fun a => (affine_cover_data_matrix_quadratic_forms.lifts_to.spec_point_scalar_equiv (co (N *ᵥ affine_transform Ω a))).2
      ⟨Units.mk0 _ (Complex.exp_ne_zero (-(Real.pi / 2) * group_action_lifting.T.subfield_bounded_by_D_w H (N *ᵥ affine_transform Ω a) (N *ᵥ affine_transform Ω a))),
        funext fun _ => rfl⟩
    complex_analytic_subalgebra_discriminant_fiber_algebra := hermitian_kernel_lattice_decomposition.c_prime_is_valid sym_implies fin_measurable.star_self_adjoint_expression fin_measurable.diff hs
    periodic := fun l h => hermitian_kernel_lattice_decomposition.admissible_fn_periodic fin_measurable hs h }⟩⟩

end matrix_quadratic_forms_2.height_approximation_main
