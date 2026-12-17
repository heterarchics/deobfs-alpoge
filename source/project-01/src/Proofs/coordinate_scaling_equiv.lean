module
public import Proofs.cyclotomic_gaussian_subalgebra
public import Proofs.theta_function_identities
import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

open bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3 bounded_height_framework_2.graded_localization_algebra

open scoped ContDiff

private def scale_one_component (i : sigma_g_type g) (r : ℂ) (x : sigma_g_type g → ℂ) : sigma_g_type g → ℂ :=
  fun k => (if k = i then r else 1) * x k

private theorem scale_one_component_smooth (i : sigma_g_type g) (r : ℂ) : ContDiff ℂ ∞ (scale_one_component i r) := by
  refine contDiff_pi.2 fun k => ?_
  unfold scale_one_component
  fun_prop

private theorem scale_one_component_maps_to_domain {i : sigma_g_type g} (hi : ∀ p, i ≠ .inl (some p)) (r : ℂ) :
    Set.MapsTo (scale_one_component i r) (opens_sigma_g g) (opens_sigma_g g) := by
  intro x hx
  have h : matrix_from_extended_function (fun s => scale_one_component i r x (.inl s)) = matrix_from_extended_function fun s => x (.inl s) := by
    simp only [matrix_from_extended_function, scale_one_component]
    congr 1
    funext p
    rw [ite_eq_right_of_eq_false _ _ (eq_false (hi p).symm), one_mul]
  show symmetric_positive_definite_complex_matrix (matrix_from_extended_function _)
  rw [h]
  exact hx

private def scale_one_component_algebra_equiv (i : sigma_g_type g) (hi : ∀ p, i ≠ .inl (some p)) (r : ℂ) :
    extended_algebra_abbreviation g →ₐ[ℂ] extended_algebra_abbreviation g :=
  smooth_function_subalgebra_ring_localization_derivation.comap_alg_hom (scale_one_component i r) (scale_one_component_smooth i r).contDiffOn (scale_one_component_maps_to_domain hi r)

private theorem scale_one_component_inverse (i : sigma_g_type g) {r : ℂ} (hr : r ≠ 0) (x : sigma_g_type g → ℂ) :
    scale_one_component i r (scale_one_component i r⁻¹ x) = x := by
  funext k
  simp only [scale_one_component]
  split_ifs
  · exact mul_inv_cancel_left₀ hr (x k)
  · rw [one_mul, one_mul]

private theorem injective_on_non_pole_component {i : sigma_g_type g} (hi : ∀ p, i ≠ .inl (some p)) {r : ℂ} (hr : r ≠ 0) :
    Function.Injective (scale_one_component_algebra_equiv i hi r) := by
  intro f f' h
  refine Subtype.ext (funext fun x => ?_)
  have h1 : f.1 ⟨scale_one_component i r (scale_one_component i r⁻¹ x), scale_one_component_maps_to_domain hi r (scale_one_component_maps_to_domain hi r⁻¹ x.2)⟩ =
      f'.1 ⟨scale_one_component i r (scale_one_component i r⁻¹ x), scale_one_component_maps_to_domain hi r (scale_one_component_maps_to_domain hi r⁻¹ x.2)⟩ :=
    congrArg (fun f : extended_algebra_abbreviation g => f.1 ⟨scale_one_component i r⁻¹ x, scale_one_component_maps_to_domain hi r⁻¹ x.2⟩) h
  have hx : (⟨scale_one_component i r (scale_one_component i r⁻¹ x), scale_one_component_maps_to_domain hi r (scale_one_component_maps_to_domain hi r⁻¹ x.2)⟩ :
      opens_sigma_g g) = x := Subtype.ext (scale_one_component_inverse i hr x)
  rwa [hx] at h1

private def stalk_map_function_field (φ : extended_algebra_abbreviation g →+* extended_algebra_abbreviation g) (hφ : Function.Injective φ) :
    complex_extension_type g →+* complex_extension_type g :=
  IsFractionRing.lift (g := (algebraMap (extended_algebra_abbreviation g) (complex_extension_type g)).comp φ)
    ((IsFractionRing.injective _ _).comp hφ)

private theorem lift_ring_hom_commutes_with_algebra_map (φ : extended_algebra_abbreviation g →+* extended_algebra_abbreviation g) (hφ : Function.Injective φ)
    (f : extended_algebra_abbreviation g) : stalk_map_function_field φ hφ (algebraMap _ _ f) = algebraMap _ _ (φ f) :=
  IsFractionRing.lift_algebraMap _ _

private theorem localized_ring_hom_equals_algebra_map_of_include (F : localized_ring_gaussian_theta_transformations g) :
    alg_hom_to_extension g F = algebraMap (extended_algebra_abbreviation g) (complex_extension_type g) (include_algebra_map g F) := rfl

private theorem of_algebra_map_eq (F : localized_ring_gaussian_theta_transformations g) :
    fraction_ring_lift_to_target g (algebraMap _ _ F) = alg_hom_to_extension g F :=
  IsFractionRing.lift_algebraMap _ _

private theorem lift_fixes_when_fixes (φ : extended_algebra_abbreviation g →+* extended_algebra_abbreviation g) (hφ : Function.Injective φ)
    (h : ∀ F, φ (include_algebra_map g F) = include_algebra_map g F) (x : FractionRing (localized_ring_gaussian_theta_transformations g)) :
    stalk_map_function_field φ hφ (fraction_ring_lift_to_target g x) = fraction_ring_lift_to_target g x := by
  have : (stalk_map_function_field φ hφ).comp (fraction_ring_lift_to_target g) = fraction_ring_lift_to_target g :=
    IsFractionRing.ringHom_ext (A := localized_ring_gaussian_theta_transformations g) fun F => by
      rw [RingHom.comp_apply, of_algebra_map_eq, localized_ring_hom_equals_algebra_map_of_include, lift_ring_hom_commutes_with_algebra_map, h]
  exact congrArg (fun ψ : FractionRing (localized_ring_gaussian_theta_transformations g) →+* complex_extension_type g => ψ x) this

private theorem derivation_commutes_with_ring_hom_on_quotient {K : Type} [Field K] [Algebra ℂ K] (D : Derivation ℂ K K) (σ : K →+* K)
    {A B : K} (hB : B ≠ 0) (hA : σ (D A) = D (σ A)) (hB' : σ (D B) = D (σ B)) :
    σ (D (A / B)) = D (σ (A / B)) := by
  have key : ∀ {A B : K}, B ≠ 0 → D (A / B) * B = D A - A / B * D B := by
    intro A B hB
    have h1 : D (A / B * B) = A / B * D B + B * D (A / B) := D.leibniz (A / B) B
    rw [div_mul_cancel₀ _ hB] at h1
    rw [h1]
    ring
  have sigma_b_ne_zero : σ B ≠ 0 := (map_ne_zero σ).2 hB
  apply mul_right_cancel₀ sigma_b_ne_zero
  rw [map_div₀ σ A B, key sigma_b_ne_zero, ← map_mul σ, key hB, map_sub, map_mul, map_div₀ σ A B, hA, hB']

private theorem lift_commutes_with_gaussian_theta_transformations (φ : extended_algebra_abbreviation g →+* extended_algebra_abbreviation g) (hφ : Function.Injective φ)
    (j : Fin g) (h : ∀ f, φ (derivation_j j f) = derivation_j j (φ f)) (x : complex_extension_type g) :
    stalk_map_function_field φ hφ (derivation_for_index j x) = derivation_for_index j (stalk_map_function_field φ hφ x) := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := extended_algebra_abbreviation g) x
  have hD : ∀ f, derivation_for_index j (algebraMap (extended_algebra_abbreviation g) (complex_extension_type g) f) =
      algebraMap _ _ (derivation_j j f) := derivation_vanishes_on_algebra_image j
  have hc : ∀ f, stalk_map_function_field φ hφ (derivation_for_index j (algebraMap (extended_algebra_abbreviation g) (complex_extension_type g) f)) =
      derivation_for_index j (stalk_map_function_field φ hφ (algebraMap _ _ f)) := by
    intro f
    rw [hD, lift_ring_hom_commutes_with_algebra_map, lift_ring_hom_commutes_with_algebra_map, h, hD]
  exact derivation_commutes_with_ring_hom_on_quotient _ _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb) (hc a) (hc b)

private theorem none_inr_fixes (hi : ∀ p, (.inr none : sigma_g_type g) ≠ .inl (some p)) (r : ℂ)
    (F : localized_ring_gaussian_theta_transformations g) : scale_one_component_algebra_equiv (.inr none) hi r (include_algebra_map g F) = include_algebra_map g F := by
  refine Subtype.ext (funext fun x => ?_)
  show F.1 ⟨_, _⟩ = F.1 ⟨_, _⟩
  refine congrArg F.1 (Subtype.ext (funext fun s => ?_))
  show scale_one_component (.inr none) r x.1 (.inl s) = x.1 (.inl s)
  simp [scale_one_component]

private theorem none_inr_scales (hi : ∀ p, (.inr none : sigma_g_type g) ≠ .inl (some p))
    (r : ℂ) (M : ℕ) (c : derivation_rank_kernel_structure g M) :
    scale_one_component_algebra_equiv (.inr none) hi r (normalized_polynomial M c) = algebraMap ℂ _ r * normalized_polynomial M c := by
  refine Subtype.ext (funext fun x => ?_)
  show scale_one_component (.inr none) r x.1 (.inr none) *
      rational_point_lattice_term 0 M (matrix_from_extended_function fun s => scale_one_component (.inr none) r x.1 (.inl s))
        ((1 : ℂ) • fun j => scale_one_component (.inr none) r x.1 (.inr (some j))) c =
    r * (x.1 (.inr none) * rational_point_lattice_term 0 M (matrix_from_extended_function fun s => x.1 (.inl s))
        ((1 : ℂ) • fun j => x.1 (.inr (some j))) c)
  simp only [scale_one_component]
  simp
  ring

private theorem none_inl_fixes (hi : ∀ p, (.inl none : sigma_g_type g) ≠ .inl (some p))
    (r : ℂ) (M : ℕ) (c : derivation_rank_kernel_structure g M) :
    scale_one_component_algebra_equiv (.inl none) hi r (normalized_polynomial M c) = normalized_polynomial M c := by
  refine Subtype.ext (funext fun x => ?_)
  show scale_one_component (.inl none) r x.1 (.inr none) *
      rational_point_lattice_term 0 M (matrix_from_extended_function fun s => scale_one_component (.inl none) r x.1 (.inl s))
        ((1 : ℂ) • fun j => scale_one_component (.inl none) r x.1 (.inr (some j))) c =
    x.1 (.inr none) * rational_point_lattice_term 0 M (matrix_from_extended_function fun s => x.1 (.inl s))
        ((1 : ℂ) • fun j => x.1 (.inr (some j))) c
  simp [scale_one_component, matrix_from_extended_function]

private theorem none_inl_scales_degree_d (hi : ∀ p, (.inl none : sigma_g_type g) ≠ .inl (some p)) (r : ℂ)
    {d : ℕ} {F : localized_ring_gaussian_theta_transformations g} (hF : is_polynomial_of_degree d F) :
    scale_one_component_algebra_equiv (.inl none) hi r (include_algebra_map g F) = algebraMap ℂ _ (r ^ d) * include_algebra_map g F := by
  obtain ⟨f, hf⟩ := hF
  refine Subtype.ext (funext fun x => ?_)
  show F.1 ⟨fun s => scale_one_component (.inl none) r x.1 (.inl s), _⟩ = r ^ d * F.1 ⟨fun s => x.1 (.inl s), x.2⟩
  rw [hf, hf]
  simp [scale_one_component, matrix_from_extended_function, mul_pow]
  ring

private theorem none_inl_commutes_with (hi : ∀ p, (.inl none : sigma_g_type g) ≠ .inl (some p))
    (r : ℂ) (j : Fin g) (f : extended_algebra_abbreviation g) :
    scale_one_component_algebra_equiv (.inl none) hi r (derivation_j j f) = derivation_j j (scale_one_component_algebra_equiv (.inl none) hi r f) := by
  refine Subtype.ext (funext fun x => ?_)
  set v : sigma_g_type g → ℂ := Pi.single (.inr (some j)) 1 with ratio_le_sum_cross
  have h_linear_map : ∀ u : ℂ, scale_one_component (.inl none) r (x.1 + u • v) = scale_one_component (.inl none) r x.1 + u • v := by
    intro u
    funext k
    simp only [scale_one_component, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ratio_le_sum_cross]
    split_ifs with hk
    · subst hk
      simp
    · ring
  have hm := scale_one_component_maps_to_domain hi r x.2
  have hd : (smooth_function_subalgebra_ring_localization_derivation.derivation (opens_sigma_g g) v (scale_one_component_algebra_equiv (.inl none) hi r f)).1 x =
      (smooth_function_subalgebra_ring_localization_derivation.derivation (opens_sigma_g g) v f).1 ⟨scale_one_component (.inl none) r x.1, hm⟩ := by
    refine smooth_function_subalgebra_ring_localization_derivation.directional_derivative_via_has_deriv_at _ _
      (F := fun y => smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension f (scale_one_component (.inl none) r y))
      (fun y => (smooth_function_subalgebra_ring_localization_derivation.extend_coe_x f _).symm) x ?_
    rw [smooth_function_subalgebra_ring_localization_derivation.derivation_apply_eq_underlying_map]
    simp only [h_linear_map]
    have hl : HasDerivAt (fun u : ℂ => scale_one_component (.inl none) r x.1 + u • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add (scale_one_component (.inl none) r x.1)
    have hF : HasFDerivAt (smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension f) (fderiv ℂ (smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension f) (scale_one_component (.inl none) r x.1))
        (scale_one_component (.inl none) r x.1 + (0 : ℂ) • v) := by
      simpa using (smooth_function_subalgebra_ring_localization_derivation.extend_differentiable f hm).hasFDerivAt
    exact hF.comp_hasDerivAt (0 : ℂ) hl
  show (2 * Real.pi * I : ℂ)⁻¹ * (smooth_function_subalgebra_ring_localization_derivation.derivation (opens_sigma_g g) v f).1 ⟨_, hm⟩ =
    (2 * Real.pi * I : ℂ)⁻¹ * (smooth_function_subalgebra_ring_localization_derivation.derivation (opens_sigma_g g) v (scale_one_component_algebra_equiv (.inl none) hi r f)).1 x
  rw [hd]


private theorem aeval_homogeneous_scaling_weighted_dehomogenization_cone {ι R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    {H : MvPolynomial ι R} {m : ℕ} (hH : H.IsHomogeneous m) (c : S) (y : ι → S) :
    MvPolynomial.aeval (fun a => c * y a) H = c ^ m * MvPolynomial.aeval y H := by
  conv_lhs => rw [H.as_sum]
  conv_rhs => rw [H.as_sum]
  simp only [map_sum, Finset.mul_sum, MvPolynomial.aeval_monomial]
  refine Finset.sum_congr rfl fun d hd => ?_
  have total_coeff_degree : (∑ i ∈ d.support, d i) = m := by
    have h := hH (MvPolynomial.mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using h
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, total_coeff_degree]
  ring

theorem lifting_data_structure_gaussian_theta_transformations.implies_gaussian_theta_transformations_4 {M c : ℕ} {B : Type} [CommRing B] [Algebra B (complex_extension_type g)] (T : lifting_data_structure_gaussian_theta_transformations g M c B) :
    algebraically_independent_graded_localization_algebra B (algebra_map_coefficient (g := g) M) := by
  classical
  intro G hG m
  have hi : ∀ p, (.inr none : sigma_g_type g) ≠ .inl (some p) := fun p h => by cases h
  set y := algebra_map_coefficient (g := g) M with hy
  set N := G.totalDegree
  have homogeneous_scaling_identity : ∀ t : ℂ, t ≠ 0 → ∑ n ∈ Finset.range (N + 1),
      MvPolynomial.aeval y (MvPolynomial.homogeneousComponent n G) * algebraMap ℂ (complex_extension_type g) t ^ n = 0 := by
    intro t ht
    set σ := stalk_map_function_field (scale_one_component_algebra_equiv (.inr none) hi t).toRingHom (injective_on_non_pole_component hi ht)
    have sigma_b_ne_zero : ∀ b : B, σ (algebraMap B (complex_extension_type g) b) = algebraMap B (complex_extension_type g) b := by
      intro b
      obtain ⟨x, hx⟩ := T.mem_range b
      rw [← hx]
      exact lift_fixes_when_fixes _ _ (none_inr_fixes hi t) x
    let alg_equiv_2 : complex_extension_type g →ₐ[B] complex_extension_type g := { σ with commutes' := sigma_b_ne_zero }
    have h_y_exists_3 : ∀ a, alg_equiv_2 (y a) = algebraMap ℂ (complex_extension_type g) t * y a := by
      intro a
      show σ (algebraMap _ _ (normalized_polynomial M a)) = _
      rw [lift_ring_hom_commutes_with_algebra_map]
      show algebraMap _ _ (scale_one_component_algebra_equiv (.inr none) hi t (normalized_polynomial M a)) = _
      rw [none_inr_scales, map_mul, ← IsScalarTower.algebraMap_apply]
      rfl
    have h1 : alg_equiv_2 (MvPolynomial.aeval y G) = MvPolynomial.aeval (fun a => algebraMap ℂ (complex_extension_type g) t * y a) G := by
      rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
      simp only [h_y_exists_3]
    rw [hG, map_zero] at h1
    have h2 : MvPolynomial.aeval (fun a => algebraMap ℂ (complex_extension_type g) t * y a) G = ∑ n ∈ Finset.range (N + 1),
        MvPolynomial.aeval y (MvPolynomial.homogeneousComponent n G) * algebraMap ℂ (complex_extension_type g) t ^ n := by
      conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent G]
      rw [map_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [aeval_homogeneous_scaling_weighted_dehomogenization_cone (MvPolynomial.homogeneousComponent_isHomogeneous n G), mul_comm]
    exact h2.symm.trans h1.symm
  set P : Polynomial (complex_extension_type g) := ∑ n ∈ Finset.range (N + 1),
    Polynomial.monomial n (MvPolynomial.aeval y (MvPolynomial.homogeneousComponent n G)) with hP
  have bounded_integral_power_and_root : (algebraMap ℂ (complex_extension_type g)) '' {t | t ≠ 0} ⊆ {x | P.IsRoot x} := by
    rintro _ ⟨t, ht, rfl⟩
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, hP, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
    exact homogeneous_scaling_identity t ht
  have hinf : ((algebraMap ℂ (complex_extension_type g)) '' {t : ℂ | t ≠ 0}).Infinite :=
    Set.Infinite.image (fun _ _ _ _ h => (algebraMap ℂ (complex_extension_type g)).injective h)
      (Set.finite_singleton (0 : ℂ)).infinite_compl
  have hP0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P (hinf.mono bounded_integral_power_and_root)
  by_cases hm : m ≤ N
  · have h := congrArg (fun p : Polynomial (complex_extension_type g) => p.coeff m) hP0
    simpa [hP, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Nat.lt_succ_of_le hm] using h
  · rw [MvPolynomial.homogeneousComponent_eq_zero (φ := G) (n := m) (by omega), map_zero]

private def combined_index_map (α : Fin g → ℝ) (β : Fin g → ℂ) (x : extended_domain_as_option g → ℂ) : sigma_g_type g → ℂ :=
  Sum.elim x fun o => o.elim (x none * theta_function_kernel (matrix_from_extended_function x) β α)
    fun j => (matrix_from_extended_function x *ᵥ fun k => (α k : ℂ)) j + β j

private theorem theta_function_contdiff (α : Fin g → ℝ) (β : Fin g → ℂ) : ContDiff ℂ ∞ (combined_index_map α β) := by
  refine contDiff_pi.2 fun k => ?_
  rcases k with s | _ | j
  · exact contDiff_apply ℂ ℂ s
  · have h : (fun x : extended_domain_as_option g → ℂ => combined_index_map α β x (.inr none)) = fun x => x none *
        exp (Real.pi * I * ∑ p, x (some p) * (2 * ((α p.1.1 : ℂ) * α p.1.2)) +
          2 * Real.pi * I * ((fun j => (α j : ℂ)) ⬝ᵥ β)) := by
      funext x
      simp only [combined_index_map, Sum.elim_inr, Option.elim, theta_function_kernel, matrix_from_extended_function, quadratic_form_symmetric_matrix]
    rw [h]
    fun_prop
  · have h : (fun x : extended_domain_as_option g → ℂ => combined_index_map α β x (.inr (some j))) = fun x =>
        ∑ k, (∑ p, x (some p) * symmetric_single_entry_matrix p j k) * (α k : ℂ) + β j := by
      funext x
      simp [combined_index_map, matrix_from_extended_function, matrix_from_symmetric_function, Matrix.mulVec, dotProduct, Matrix.sum_apply]
    rw [h]
    fun_prop

private theorem theta_function_maps_to (α : Fin g → ℝ) (β : Fin g → ℂ) :
    Set.MapsTo (combined_index_map α β) (invertible_matrix_opens g) (opens_sigma_g g) := fun _ hx => hx

private def theta_algebra_hom (α : Fin g → ℝ) (β : Fin g → ℂ) : extended_algebra_abbreviation g →ₐ[ℂ] localized_ring_gaussian_theta_transformations g :=
  smooth_function_subalgebra_ring_localization_derivation.comap_alg_hom (combined_index_map α β) (theta_function_contdiff α β).contDiffOn (theta_function_maps_to α β)

private theorem theta_algebra_hom_left_inverse (α : Fin g → ℝ) (β : Fin g → ℂ) (F : localized_ring_gaussian_theta_transformations g) :
    theta_algebra_hom α β (include_algebra_map g F) = F := rfl

private theorem theta_transformation_law_gaussian_theta_transformations_5 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) (A α : Fin g → ℝ)
    (β w : Fin g → ℂ) :
    theta_function_kernel τ β α * shifted_lattice_sum 0 τ A (fun j => (τ *ᵥ fun k => (α k : ℂ)) j + β j + w j) =
      exp (-(2 * Real.pi * I * ((fun j => (α j : ℂ)) ⬝ᵥ w))) * shifted_lattice_sum 0 τ (A + α) (fun j => β j + w j) := by
  have h1 := theta_function_shift_identity_gaussian_theta_transformations hτ A α (fun j => β j + w j)
  have h2 := gauss_sum_shift_linear τ β w 1 α
  rw [one_smul, mul_one] at h2
  have pair_fst_arg : (fun j => β j + w j) + τ *ᵥ (fun j => (α j : ℂ)) =
      fun j => (τ *ᵥ fun k => (α k : ℂ)) j + β j + w j := by
    funext j
    simp only [Pi.add_apply]
    ring
  have hw : (fun j => β j + w j) = β + w := rfl
  rw [h1, pair_fst_arg, hw, h2, mul_comm (theta_function_kernel τ β α) (cexp _), ← mul_assoc, ← mul_assoc, ← Complex.exp_add,
    neg_add_cancel, Complex.exp_zero, one_mul]

private theorem root_of_unity_power_existence_gaussian_theta_transformations {M : ℕ} (hM : 0 < M) (q : ℤ) :
    ∃ n : ℕ, exp (2 * Real.pi * I * q / (8 * M ^ 2)) = root_of_unity_exponential M ^ n := by
  have hm : (0 : ℤ) < 8 * M ^ 2 := by positivity
  refine ⟨(q % (8 * M ^ 2)).toNat, ?_⟩
  have hq : (q : ℂ) = (((q % (8 * M ^ 2)).toNat : ℕ) : ℂ) + 8 * M ^ 2 * ((q / (8 * M ^ 2) : ℤ) : ℂ) := by
    have h0 : (((q % (8 * M ^ 2)).toNat : ℕ) : ℂ) = ((q % (8 * M ^ 2) : ℤ) : ℂ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg q hm.ne')]
    rw [h0]
    have h := Int.emod_add_mul_ediv q (8 * M ^ 2)
    exact_mod_cast h.symm
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [root_of_unity_exponential, ← Complex.exp_nat_mul, hq]
  have he : 2 * Real.pi * I * ((((q % (8 * M ^ 2)).toNat : ℕ) : ℂ) + 8 * M ^ 2 * ((q / (8 * M ^ 2) : ℤ) : ℂ)) /
      (8 * M ^ 2) = (((q % (8 * M ^ 2)).toNat : ℕ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) +
        ((q / (8 * M ^ 2) : ℤ) : ℂ) * (2 * Real.pi * I) := by
    field_simp
  rw [he, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem theta_torsion_action_formula {M : ℕ} (hM : 0 < M) (a' b' : Fin g → ℤ)
    (a : derivation_rank_kernel_structure g M) : ∃ (c : derivation_rank_kernel_structure g M) (n : ℕ),
      (∀ j, ((c.1 j : ℕ) : ℤ) ≡ ((a.1 j : ℕ) : ℤ) + a' j [ZMOD M] ∧
        ((c.2 j : ℕ) : ℤ) ≡ ((a.2 j : ℕ) : ℤ) + b' j [ZMOD M]) ∧
      theta_algebra_hom (fun j => (a' j : ℝ) / M) (fun j => (b' j : ℂ) / M) (normalized_polynomial M a) =
        algebraMap ℂ (localized_ring_gaussian_theta_transformations g) (root_of_unity_exponential M ^ n) * theta_series_with_characteristic M c := by
  obtain ⟨c, k, hc, hθ⟩ := modular_decomposition_gaussian_theta_transformations hM (fun j => ((a.1 j : ℕ) : ℤ) + a' j)
    (fun j => ((a.2 j : ℕ) : ℤ) + b' j)
  set S : ℤ := ∑ j, a' j * ((a.2 j : ℕ) : ℤ) with hS
  obtain ⟨n, hn⟩ := root_of_unity_power_existence_gaussian_theta_transformations hM (8 * M * k - 8 * S)
  refine ⟨c, n, hc, Subtype.ext (funext fun x => ?_)⟩
  set α : Fin g → ℝ := fun j => (a' j : ℝ) / M with hα
  set β : Fin g → ℂ := fun j => (b' j : ℂ) / M with hβ
  set τ := matrix_from_extended_function x.1 with tau_def_proof
  have hτ : τ.IsSymm := x.2.1
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  show x.1 none * theta_function_kernel τ β α *
      rational_point_lattice_term 0 M τ ((1 : ℂ) • fun j => (τ *ᵥ fun k => (α k : ℂ)) j + β j) a =
    root_of_unity_exponential M ^ n * (x.1 none * rational_point_lattice_term 0 M τ 0 c)
  rw [one_smul]
  show x.1 none * theta_function_kernel τ β α * shifted_lattice_sum 0 τ (fun j => ((a.1 j : ℕ) : ℝ) / M)
      (fun j => (τ *ᵥ fun k => (α k : ℂ)) j + β j + ((a.2 j : ℕ) : ℂ) / M) = _
  rw [mul_assoc, theta_transformation_law_gaussian_theta_transformations_5 hτ]
  have hA : (fun j => ((a.1 j : ℕ) : ℝ) / M) + α = fun j => ((((a.1 j : ℕ) : ℤ) + a' j : ℤ) : ℝ) / M := by
    funext j
    simp only [Pi.add_apply, hα]
    push_cast
    ring
  have hB : (fun j => β j + ((a.2 j : ℕ) : ℂ) / M) =
      fun j => (0 : Fin g → ℂ) j + ((((a.2 j : ℕ) : ℤ) + b' j : ℤ) : ℂ) / M := by
    funext j
    simp only [hβ, Pi.zero_apply]
    push_cast
    ring
  have h_theta_5 := hθ 0 τ 0
  beta_reduce at h_theta_5
  rw [hA, hB, h_theta_5, rational_point_lattice_term]
  have hX : (fun j => (α j : ℂ)) ⬝ᵥ (fun j => ((a.2 j : ℕ) : ℂ) / M) = (S : ℂ) / M ^ 2 := by
    simp only [dotProduct, hα, hS]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have hζ : exp (-(2 * Real.pi * I * ((fun j => (α j : ℂ)) ⬝ᵥ (fun j => ((a.2 j : ℕ) : ℂ) / M)))) *
      exp (2 * Real.pi * I / M) ^ k = exp (2 * Real.pi * I * ((8 * M * k - 8 * S : ℤ) : ℂ) / (8 * M ^ 2)) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add, hX]
    congr 1
    push_cast
    field_simp
    ring
  rw [← hn, ← hζ]
  ring

private theorem clear_rational_denominators {ι B : Type} [CommRing B] [Algebra B (complex_extension_type g)]
    (hB : ∀ b : B, algebraMap B (complex_extension_type g) b ∈ (fraction_ring_lift_to_target g).range) (G : MvPolynomial ι B) :
    ∃ q : localized_ring_gaussian_theta_transformations g, q ≠ 0 ∧ ∃ H : MvPolynomial ι (localized_ring_gaussian_theta_transformations g), ∀ w : ι → extended_algebra_abbreviation g,
      alg_hom_to_extension g q * MvPolynomial.aeval (fun a => algebraMap (extended_algebra_abbreviation g) (complex_extension_type g) (w a)) G =
        algebraMap (extended_algebra_abbreviation g) (complex_extension_type g) (MvPolynomial.eval₂ (include_algebra_map g).toRingHom w H) := by
  classical
  choose x hx using hB
  obtain ⟨q, hq⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (localized_ring_gaussian_theta_transformations g)) G.support
    (fun d => x (G.coeff d))
  have hq' : ∀ d ∈ G.support, ∃ r : localized_ring_gaussian_theta_transformations g,
      algebraMap (localized_ring_gaussian_theta_transformations g) (FractionRing (localized_ring_gaussian_theta_transformations g)) r =
        algebraMap (localized_ring_gaussian_theta_transformations g) (FractionRing (localized_ring_gaussian_theta_transformations g)) q * x (G.coeff d) := by
    intro d hd
    obtain ⟨r, hr⟩ := RingHom.mem_rangeS.1 (hq d hd)
    exact ⟨r, hr.trans (Algebra.smul_def _ _)⟩
  choose p hp using hq'
  refine ⟨q, nonZeroDivisors.ne_zero q.2,
    ∑ d ∈ G.support.attach, MvPolynomial.monomial d.1 (p d.1 d.2), fun w => ?_⟩
  have hcoeff : ∀ d (hd : d ∈ G.support), alg_hom_to_extension g q * algebraMap B (complex_extension_type g) (G.coeff d) =
      algebraMap (extended_algebra_abbreviation g) (complex_extension_type g) (include_algebra_map g (p d hd)) := by
    intro d hd
    rw [← hx, ← localized_ring_hom_equals_algebra_map_of_include, ← of_algebra_map_eq, ← of_algebra_map_eq, ← map_mul,
      hp d hd]
  conv_lhs => rw [G.as_sum]
  rw [map_sum, Finset.mul_sum, MvPolynomial.eval₂_sum, map_sum, ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.eval₂_monomial, ← mul_assoc, hcoeff d.1 d.2, map_mul,
    map_finsuppProd]
  simp only [map_pow]
  rfl

private theorem nested_aeval_vanishing {ι B : Type} [CommRing B] [Algebra B (complex_extension_type g)]
    (hinj : Function.Injective (algebraMap B (complex_extension_type g)))
    (hB : ∀ b : B, algebraMap B (complex_extension_type g) b ∈ (fraction_ring_lift_to_target g).range)
    (ψ : extended_algebra_abbreviation g →+* localized_ring_gaussian_theta_transformations g) (hψ : ∀ F, ψ (include_algebra_map g F) = F) (v : ι → extended_algebra_abbreviation g) (y : ι → B)
    (hy : ∀ a, algebraMap B (complex_extension_type g) (y a) = alg_hom_to_extension g (ψ (v a))) (G : MvPolynomial ι B)
    (hG : MvPolynomial.aeval (fun a => algebraMap (extended_algebra_abbreviation g) (complex_extension_type g) (v a)) G = 0) :
    MvPolynomial.aeval y G = 0 := by
  obtain ⟨q, hq, H, hH⟩ := clear_rational_denominators hB G
  have h1 : MvPolynomial.eval₂ (include_algebra_map g).toRingHom v H = 0 := by
    apply IsFractionRing.injective (extended_algebra_abbreviation g) (complex_extension_type g)
    rw [← hH, hG, mul_zero, map_zero]
  have hc : ψ.comp (include_algebra_map g).toRingHom = RingHom.id _ := RingHom.ext hψ
  have h2 : MvPolynomial.eval₂ (RingHom.id _) (fun a => ψ (v a)) H = 0 := by
    have h := MvPolynomial.eval₂_comp_left ψ (include_algebra_map g).toRingHom v H
    rw [h1, map_zero, hc] at h
    exact h.symm
  have h3 := hH fun a => include_algebra_map g (ψ (v a))
  have h4 : MvPolynomial.eval₂ (include_algebra_map g).toRingHom (fun a => include_algebra_map g (ψ (v a))) H = 0 := by
    have h := MvPolynomial.eval₂_comp_left (include_algebra_map g).toRingHom (RingHom.id _) (fun a => ψ (v a)) H
    rw [h2, map_zero, RingHom.comp_id] at h
    exact h.symm
  rw [h4, map_zero] at h3
  apply hinj
  show Algebra.ofId B (complex_extension_type g) (MvPolynomial.aeval y G) = algebraMap B (complex_extension_type g) 0
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval, map_zero]
  have hy' : (fun a => Algebra.ofId B (complex_extension_type g) (y a)) =
      fun a => algebraMap (extended_algebra_abbreviation g) (complex_extension_type g) (include_algebra_map g (ψ (v a))) := funext hy
  rw [hy']
  exact (mul_eq_zero.1 h3).resolve_left ((map_ne_zero_iff _ (alg_hom_to_extension_injective (g := g))).2 hq)

private theorem torsion_point_uniqueness {M : ℕ} {c t : derivation_rank_kernel_structure g M}
    (h : ∀ j, ((c.1 j : ℕ) : ℤ) ≡ ((t.1 j : ℕ) : ℤ) [ZMOD M] ∧ ((c.2 j : ℕ) : ℤ) ≡ ((t.2 j : ℕ) : ℤ) [ZMOD M]) :
    c = t := by
  have key : ∀ u v : Fin M, ((u : ℕ) : ℤ) ≡ ((v : ℕ) : ℤ) [ZMOD M] → u = v := fun u v huv =>
    Fin.ext (Nat.ModEq.eq_of_lt_of_lt (Int.natCast_modEq_iff.1 huv) u.2 v.2)
  exact Prod.ext (funext fun j => key _ _ (h j).1) (funext fun j => key _ _ (h j).2)

private theorem root_of_unity_power_weighted_homogeneous_main_theorem (M : ℕ) (hM : 0 < M) : root_of_unity_exponential M ^ (8 * M ^ 2) = 1 := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [root_of_unity_exponential, ← Complex.exp_nat_mul]
  push_cast
  rw [show (8 * (M : ℂ) ^ 2) * (2 * Real.pi * I / (8 * M ^ 2)) = 2 * Real.pi * I by field_simp]
  exact Complex.exp_two_pi_mul_I

theorem lifting_data_structure_gaussian_theta_transformations.null_stellate_factorization {M c : ℕ} {B : Type} [CommRing B] [Algebra B (complex_extension_type g)] (hM : 0 < M) (T : lifting_data_structure_gaussian_theta_transformations g M c B)
    (a₀ t : derivation_rank_kernel_structure g M) :
    ∃ (s : Algebra.adjoin B (Set.range (algebra_map_coefficient (g := g) M)) →ₐ[B] B) (u : Bˣ),
      s ⟨algebra_map_coefficient M a₀, Algebra.subset_adjoin ⟨a₀, rfl⟩⟩ = u * T.null t := by
  classical
  set a' : Fin g → ℤ := fun j => ((t.1 j : ℕ) : ℤ) - ((a₀.1 j : ℕ) : ℤ) with ha'
  set b' : Fin g → ℤ := fun j => ((t.2 j : ℕ) : ℤ) - ((a₀.2 j : ℕ) : ℤ) with hb'
  choose e n he hψ using fun a => theta_torsion_action_formula (g := g) hM a' b' a
  set ψ := theta_algebra_hom (g := g) (fun j => (a' j : ℝ) / M) (fun j => (b' j : ℂ) / M) with h_cod_restrict
  set y' : derivation_rank_kernel_structure g M → B := fun a => T.root ^ n a * T.null (e a) with hy'
  have complex_sign_to_zmod2 : ∀ a, algebraMap B (complex_extension_type g) (y' a) = alg_hom_to_extension g (ψ.toRingHom (normalized_polynomial M a)) := by
    intro a
    simp only [hy', map_mul, map_pow, T.root_map_eq, T.lift_compat_3]
    show _ = alg_hom_to_extension g (ψ (normalized_polynomial M a))
    rw [hψ a, map_mul, AlgHom.commutes, map_pow]
  set f := MvPolynomial.aeval (R := B) (algebra_map_coefficient (g := g) M) with hf
  have existence_of_differentiable_determinant_function : ∀ G ∈ RingHom.ker f, MvPolynomial.aeval y' G = 0 := fun G hG =>
    nested_aeval_vanishing T.injective T.mem_range ψ.toRingHom (fun F => rfl) (normalized_polynomial M) y' complex_sign_to_zmod2 G
      (RingHom.mem_ker.1 hG)
  have bounded_integral_power_and_root : IsUnit T.root := by
    refine IsUnit.of_pow_eq_one (n := 8 * M ^ 2) (T.injective ?_) (by positivity)
    rw [map_pow, T.root_map_eq, ← map_pow, root_of_unity_power_weighted_homogeneous_main_theorem M hM, map_one, map_one]
  refine ⟨(Ideal.Quotient.liftₐ (RingHom.ker f) (MvPolynomial.aeval y') existence_of_differentiable_determinant_function).comp
    ((Ideal.quotientKerEquivRange f).symm.toAlgHom.comp
      (Subalgebra.equivOfEq _ _ (Algebra.adjoin_range_eq_range_aeval B _)).toAlgHom),
    (bounded_integral_power_and_root.pow (n a₀)).unit, ?_⟩
  have ht : e a₀ = t := by
    refine torsion_point_uniqueness fun j => ⟨?_, ?_⟩
    · have h := (he a₀ j).1
      rwa [ha', add_sub_cancel] at h
    · have h := (he a₀ j).2
      rwa [hb', add_sub_cancel] at h
  have hsymm : (Ideal.quotientKerEquivRange f).symm ⟨algebra_map_coefficient M a₀, ⟨MvPolynomial.X a₀, by simp [hf]⟩⟩ =
      Ideal.Quotient.mk _ (MvPolynomial.X a₀) := by
    rw [AlgEquiv.symm_apply_eq]
    refine Subtype.ext ?_
    simp [Ideal.quotientKerEquivRange, hf]
  simp only [AlgHom.comp_apply]
  have hr : (Subalgebra.equivOfEq _ _ (Algebra.adjoin_range_eq_range_aeval B (algebra_map_coefficient (g := g) M))).toAlgHom
      ⟨algebra_map_coefficient M a₀, Algebra.subset_adjoin ⟨a₀, rfl⟩⟩ =
        ⟨algebra_map_coefficient M a₀, ⟨MvPolynomial.X a₀, by simp⟩⟩ := rfl
  rw [hr]
  erw [hsymm]
  show MvPolynomial.aeval y' (MvPolynomial.X a₀) = _
  rw [MvPolynomial.aeval_X]
  simp [hy', ht]

theorem unique_threshold_index (g : ℕ) : ∃ σ : complex_extension_type g →+* complex_extension_type g,
    (∀ (M : ℕ) (a : derivation_rank_kernel_structure g M), σ (algebra_map_coefficient M a) = algebra_map_coefficient M a) ∧
    (∀ (j : Fin g) (f : complex_extension_type g), σ (derivation_for_index j f) = derivation_for_index j (σ f)) ∧
    ∀ (d : ℕ) (F : localized_ring_gaussian_theta_transformations g), is_polynomial_of_degree d F → σ (alg_hom_to_extension g F) = 2 ^ d * alg_hom_to_extension g F := by
  have hi : ∀ p, (.inl none : sigma_g_type g) ≠ .inl (some p) := fun p h => by cases h
  have hinj := injective_on_non_pole_component hi (two_ne_zero (α := ℂ))
  refine ⟨stalk_map_function_field (scale_one_component_algebra_equiv (.inl none) hi 2).toRingHom hinj, fun M a => ?_, fun j f => ?_,
    fun d F hF => ?_⟩
  · show stalk_map_function_field _ _ (algebraMap (extended_algebra_abbreviation g) (complex_extension_type g) (normalized_polynomial M a)) =
      algebraMap (extended_algebra_abbreviation g) (complex_extension_type g) (normalized_polynomial M a)
    rw [lift_ring_hom_commutes_with_algebra_map]
    exact congrArg _ (none_inl_fixes hi 2 M a)
  · exact lift_commutes_with_gaussian_theta_transformations _ _ j (none_inl_commutes_with hi 2 j) f
  · rw [localized_ring_hom_equals_algebra_map_of_include, lift_ring_hom_commutes_with_algebra_map]
    show algebraMap (extended_algebra_abbreviation g) (complex_extension_type g) (scale_one_component_algebra_equiv (.inl none) hi 2 (include_algebra_map g F)) = _
    rw [none_inl_scales_degree_d hi 2 hF, map_mul, ← IsScalarTower.algebraMap_apply, map_pow, map_ofNat]

end bounded_height_framework_2.gaussian_theta_transformations
