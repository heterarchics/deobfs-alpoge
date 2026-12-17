import Mathlib
import Proofs.normalized_log_height_2
import Proofs.weierstrass_curve_points
import Proofs.adic_height_inequality

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.F

open NumberField IsDedekindDomain Polynomial WeierstrassCurve.Affine

noncomputable section

section Frames

variable {K : Type} [Field K] [CharZero K] {W : WeierstrassCurve K}

structure Frame (W : WeierstrassCurve K) where
  e : Fin 3 → AlgebraicClosure K
  s : AlgebraicClosure K
  root : ∀ i, aeval (e i) W.twoTorsionPolynomial.toPoly = 0
  inj : Function.Injective e
  sq : s ^ 2 = e 1 - e 0

namespace Frame

variable (fr : Frame W)

def frame_delta : AlgebraicClosure K := fr.e 1 - fr.e 0

def lam : AlgebraicClosure K := (fr.e 2 - fr.e 0) / (fr.e 1 - fr.e 0)

def X (x : AlgebraicClosure K) : AlgebraicClosure K := (x - fr.e 0) / fr.frame_delta

def Y (x y : AlgebraicClosure K) : AlgebraicClosure K :=
  (y + (algebraMap K (AlgebraicClosure K) W.a₁ * x + algebraMap K (AlgebraicClosure K) W.a₃) / 2) /
    (fr.frame_delta * fr.s)

open Classical in
def frame_point_map : valuation_ring_structure W → (augmented_label fr.lam).toAffine.Point
  | .zero => 0
  | .some x y _ =>
    if h : (augmented_label fr.lam).toAffine.Nonsingular (fr.X x) (fr.Y x y) then .some _ _ h else 0

def reorder (σ : Equiv.Perm (Fin 3)) : Frame W where
  e := fr.e ∘ σ
  s := Classical.choose (IsAlgClosed.exists_pow_nat_eq (fr.e (σ 1) - fr.e (σ 0)) two_pos)
  root i := fr.root (σ i)
  inj := fr.inj.comp σ.injective
  sq := Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (fr.e (σ 1) - fr.e (σ 0)) two_pos)

def frame_swap_01 : Frame W := fr.reorder (Equiv.swap 0 1)
def frame_swap_12 : Frame W := fr.reorder (Equiv.swap 1 2)

def homogeneous_dynamical_system (N : ℕ) (T : valuation_ring_structure W) (n : ℕ) : AddSubgroup (augmented_label fr.lam).toAffine.Point :=
  AddSubgroup.zmultiples (fr.frame_point_map ((N / n) • T))

def H : ℝ := abs_log_height fr.lam + 1

end Frame

def point_y_coordinate {product_finite_type : Type*} [Field product_finite_type] {V : WeierstrassCurve.Affine product_finite_type} : V.Point → product_finite_type
  | .zero => 0
  | .some _ y _ => y

def two_torsion_field (W : WeierstrassCurve K) : IntermediateField K (AlgebraicClosure K) :=
  IntermediateField.adjoin K (W.twoTorsionPolynomial.toPoly.rootSet (AlgebraicClosure K))

instance two_torsion_field.two_torsion_field_is_number_field {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve K) :
    NumberField (two_torsion_field W) := by
  have : FiniteDimensional K (two_torsion_field W) :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
  exact { to_charZero := charZero_of_injective_algebraMap (algebraMap K (two_torsion_field W)).injective
          to_finiteDimensional := Module.Finite.trans K (two_torsion_field W) }

theorem Frame.cylinder_set_in_sigma_algebra (fr : Frame W) (i : Fin 3) : fr.e i ∈ two_torsion_field W :=
  IntermediateField.subset_adjoin _ _ ((mem_rootSet).2
    ⟨Cubic.ne_zero_of_a_ne_zero (by simp [WeierstrassCurve.twoTorsionPolynomial]), fr.root i⟩)

def Frame.frame_lambda_in_torsion_field (fr : Frame W) : two_torsion_field W :=
  ⟨fr.lam, div_mem (sub_mem (fr.cylinder_set_in_sigma_algebra 2) (fr.cylinder_set_in_sigma_algebra 0)) (sub_mem (fr.cylinder_set_in_sigma_algebra 1) (fr.cylinder_set_in_sigma_algebra 0))⟩

def adjoin_singleton_over_rat {E : Type*} [Field E] [CharZero E] (x : E) : IntermediateField ℚ E := IntermediateField.adjoin ℚ {x}

def frame_normal_closure_field (fr : Frame W) (T : valuation_ring_structure W) : IntermediateField ℚ (AlgebraicClosure K) :=
  IntermediateField.normalClosure ℚ (IntermediateField.adjoin ℚ (Set.range (algebraMap K (AlgebraicClosure K)) ∪ Set.range fr.e ∪
    {fr.s, fr.frame_swap_01.s, fr.frame_swap_12.s, X_sub_C_ne_zero_2 (fr.frame_point_map T), point_y_coordinate (fr.frame_point_map T), X_sub_C_ne_zero_2 (fr.frame_swap_01.frame_point_map T), point_y_coordinate (fr.frame_swap_01.frame_point_map T),
      X_sub_C_ne_zero_2 (fr.frame_swap_12.frame_point_map T), point_y_coordinate (fr.frame_swap_12.frame_point_map T)})) (AlgebraicClosure K)

end Frames

section valuation_transfer_main

def approx_mod_integer {E : Type*} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) (x y : E) : Prop :=
  Core.adic_abv_on_spectrum w 2 = 1 ∧ Core.adic_abv_on_spectrum w x = 1 ∧ Core.adic_abv_on_spectrum w (1 - x) = 1 ∧ Core.adic_abv_on_spectrum w (y - x) < 1

variable {F L : Type*} [Field F] [Field L] [CharZero F] [CharZero L]

def join_of_ring_hom_ranges (ι τ : F →+* L) : IntermediateField ℚ L := ι.toRatAlgHom.fieldRange ⊔ τ.toRatAlgHom.fieldRange

def join_of_ring_hom_ranges.left (ι τ : F →+* L) : F →+* join_of_ring_hom_ranges ι τ :=
  ι.codRestrict (join_of_ring_hom_ranges ι τ) (fun a => (le_sup_left : ι.toRatAlgHom.fieldRange ≤ join_of_ring_hom_ranges ι τ) ((AlgHom.mem_fieldRange).2 ⟨a, rfl⟩))

def join_of_ring_hom_ranges.right (ι τ : F →+* L) : F →+* join_of_ring_hom_ranges ι τ :=
  τ.codRestrict (join_of_ring_hom_ranges ι τ) (fun a => (le_sup_right : τ.toRatAlgHom.fieldRange ≤ join_of_ring_hom_ranges ι τ) ((AlgHom.mem_fieldRange).2 ⟨a, rfl⟩))

end valuation_transfer_main

section commuting_basis_and_diophantine_invariance

def torsion_valuation_setup {K : Type} [Field K] (W : WeierstrassCurve K) (N : ℕ) (T : valuation_ring_structure W) : Prop :=
  0 < N ∧ addOrderOf T = N ∧
    ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, gal_action_on_points W σ T ∈ AddSubgroup.zmultiples T

def frames_exist_for_all_elliptic_curves : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic], Nonempty (Frame W)

def frame_coefficients_in_module : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : valuation_ring_structure W),
    torsion_valuation_setup W N T → ∀ (fr : Frame W) (n : ℕ), n ∣ N → ∀ i : ℕ,
      (product_linear_factors_elliptic_torsion_conjecture fr.lam (fr.homogeneous_dynamical_system N T n)).coeff i ∈ two_torsion_field W

def height_bound_for_frame_elliptic_curve_torsion_height_bounds_2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : valuation_ring_structure W),
    torsion_valuation_setup W N T → ∀ fr : Frame W,
      normalized_log_height_elliptic_torsion_conjecture (two_torsion_field W) fr.frame_lambda_in_torsion_field ≤
        Real.log (2 * N) + 24 * (N : ℝ) ^ (-(1 / 6 : ℝ)) * (2 * fr.H + 20 * Real.log (2 * N))

def weighted_summable_submodule : Prop := frame_coefficients_in_module ∧ height_bound_for_frame_elliptic_curve_torsion_height_bounds_2

def zmod_two : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (lam : F) (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (ι : F →+* L),
    (∀ p : ℕ, p.Prime → p ≠ 2 → (p : ℤ) ∣ discr (adjoin_singleton_over_rat lam) →
      (∃ v : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∈ v.asIdeal ∧
          (v.valuation F lam ≠ 1 ∨ v.valuation F (1 - lam) ≠ 1) ∧
          Real.log p ≤ Real.log (Ideal.absNorm v.asIdeal)) ∨
      (∃ τ : F →+* L, τ lam ≠ ι lam ∧ ∃ w : HeightOneSpectrum (𝓞 (join_of_ring_hom_ranges ι τ)),
          (p : 𝓞 (join_of_ring_hom_ranges ι τ)) ∈ w.asIdeal ∧ approx_mod_integer w (join_of_ring_hom_ranges.left ι τ lam) (join_of_ring_hom_ranges.right ι τ lam) ∧
          ∀ a : F, Core.adic_abv_on_spectrum w (join_of_ring_hom_ranges.left ι τ a) ≤ 1 →
            Core.adic_abv_on_spectrum w (join_of_ring_hom_ranges.right ι τ a - join_of_ring_hom_ranges.left ι τ a) < 1)) ∧
    Real.log |(discr (adjoin_singleton_over_rat lam) : ℝ)| ≤
      (Module.finrank ℚ (adjoin_singleton_over_rat lam) : ℝ) ^ 2 *
        ∑ p ∈ (discr (adjoin_singleton_over_rat lam)).natAbs.primeFactors, Real.log p

def main_trichotomy_bound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : valuation_ring_structure W),
    torsion_valuation_setup W N T → ∀ (fr : Frame W) (kappa_abs_sum : ℕ), 1024 ≤ kappa_abs_sum →
      abs_log_height fr.lam ≤ (Core.height_bound_exponent_core_height_inequality kappa_abs_sum : ℝ) ∨ (N : ℝ) ≤ 16 * (Core.height_bound_exponent_core_height_inequality kappa_abs_sum : ℝ) ^ 9 ∨
        normalized_log_discriminant_elliptic_torsion_conjecture (adjoin_singleton_over_rat fr.frame_lambda_in_torsion_field) ≤ (Module.finrank ℚ (two_torsion_field W) : ℝ) *
          (2 * (Core.height_bound_exponent_core_height_inequality kappa_abs_sum : ℝ) + Real.log (6 * N) +
            (Module.finrank ℚ (two_torsion_field W) : ℝ) * normalized_log_height_elliptic_torsion_conjecture (two_torsion_field W) fr.frame_lambda_in_torsion_field +
            (Module.finrank ℚ (two_torsion_field W) : ℝ) ^ 3 *
              ((10 * fr.H + 50 * Real.log (6 * N)) / kappa_abs_sum + (Core.height_bound_exponent_core_height_inequality kappa_abs_sum : ℝ)))

def parameter_bundle_sections : Prop := frames_exist_for_all_elliptic_curves → height_bound_for_frame_elliptic_curve_torsion_height_bounds_2 → main_trichotomy_bound → torsion_bound_dichotomy_elliptic_torsion_conjecture

def coordinate_projection_convergence : Prop := torsion_bound_dichotomy_elliptic_torsion_conjecture → refined_torsion_bound_elliptic_torsion_conjecture

end commuting_basis_and_diophantine_invariance

end

end elliptic_torsion_conjecture.F

