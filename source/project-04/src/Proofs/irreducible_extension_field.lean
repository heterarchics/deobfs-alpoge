module
public import Proofs.valuation_subring_cover

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties

open Polynomial

private noncomputable def quadratic_polynomial_X2_minus_X5_plus_1 : (RatFunc ℚ)[X] := X ^ 2 - C (RatFunc.X ^ 5 + 1)

private lemma quadratic_polynomial_nat_degree : quadratic_polynomial_X2_minus_X5_plus_1.natDegree = 2 := by
  unfold quadratic_polynomial_X2_minus_X5_plus_1; compute_degree!

private lemma quadratic_polynomial_monic : quadratic_polynomial_X2_minus_X5_plus_1.Monic := by
  unfold quadratic_polynomial_X2_minus_X5_plus_1; monicity!

private lemma X5_plus_1_not_a_square (r : RatFunc ℚ) : r ^ 2 ≠ RatFunc.X ^ 5 + 1 := by
  intro h
  have h5 : (RatFunc.X ^ 5 + 1 : RatFunc ℚ) = algebraMap ℚ[X] (RatFunc ℚ) (X ^ 5 + 1) := by
    simp [RatFunc.algebraMap_X]
  have hd : (RatFunc.X ^ 5 + 1 : RatFunc ℚ).intDegree = 5 := by
    rw [h5, RatFunc.intDegree_polynomial]
    norm_num [natDegree_X_pow_add_C]
  have kernel_nonzero : (RatFunc.X ^ 5 + 1 : RatFunc ℚ) ≠ 0 := by
    intro h0; rw [h0] at hd; simp at hd
  have hr : r ≠ 0 := by rintro rfl; exact kernel_nonzero (by simpa using h.symm)
  rw [← h, pow_two, RatFunc.intDegree_mul hr hr] at hd
  omega

private lemma poly_is_irreducible : Irreducible quadratic_polynomial_X2_minus_X5_plus_1 := by
  rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [quadratic_polynomial_nat_degree])
    (by rw [quadratic_polynomial_nat_degree]; norm_num)]
  refine Multiset.eq_zero_of_forall_notMem fun r hr => ?_
  rw [mem_roots quadratic_polynomial_monic.ne_zero, IsRoot, quadratic_polynomial_X2_minus_X5_plus_1] at hr
  simp only [eval_sub, eval_pow, eval_X, eval_C] at hr
  exact X5_plus_1_not_a_square r (sub_eq_zero.mp hr)

private theorem fact_irreducible : Fact (Irreducible quadratic_polynomial_X2_minus_X5_plus_1) :=
  ⟨poly_is_irreducible⟩

attribute [local instance] fact_irreducible

private abbrev extension_field : Type := AdjoinRoot quadratic_polynomial_X2_minus_X5_plus_1

private theorem extension_char_zero : CharZero extension_field :=
  charZero_of_injective_algebraMap (algebraMap ℚ extension_field).injective

attribute [local instance] extension_char_zero

private noncomputable def img_of_X : extension_field := algebraMap (RatFunc ℚ) extension_field RatFunc.X

private noncomputable def adjoined_root : extension_field := AdjoinRoot.root quadratic_polynomial_X2_minus_X5_plus_1

private lemma root_squared_eq : adjoined_root ^ 2 = img_of_X ^ 5 + 1 := by
  have h : AdjoinRoot.mk quadratic_polynomial_X2_minus_X5_plus_1 (X ^ 2 - C (RatFunc.X ^ 5 + 1)) = 0 := AdjoinRoot.mk_self
  simp only [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, map_add, map_one] at h
  rw [adjoined_root, img_of_X, AdjoinRoot.algebraMap_eq]
  linear_combination h

private theorem ratfunc_algebraic_over_poly : Algebra.IsAlgebraic ℚ[X] (RatFunc ℚ) :=
  IsLocalization.isAlgebraic (RatFunc ℚ) (nonZeroDivisors ℚ[X])

attribute [local instance] ratfunc_algebraic_over_poly

private theorem extension_finite_module : Module.Finite (RatFunc ℚ) extension_field :=
  (AdjoinRoot.powerBasis poly_is_irreducible.ne_zero).finite

attribute [local instance] extension_finite_module

private theorem extension_algebraic_over_poly : Algebra.IsAlgebraic ℚ[X] extension_field :=
  Algebra.IsAlgebraic.trans ℚ[X] (RatFunc ℚ) extension_field

attribute [local instance] extension_algebraic_over_poly

private theorem faithful_smul_poly : FaithfulSMul ℚ[X] extension_field := by
  rw [faithfulSMul_iff_algebraMap_injective,
    IsScalarTower.algebraMap_eq ℚ[X] (RatFunc ℚ) extension_field]
  exact (algebraMap (RatFunc ℚ) extension_field).injective.comp
    (IsFractionRing.injective ℚ[X] (RatFunc ℚ))

attribute [local instance] faithful_smul_poly

private lemma img_X_eq_algebra_map : img_of_X = algebraMap ℚ[X] extension_field X := by
  rw [img_of_X, IsScalarTower.algebraMap_apply ℚ[X] (RatFunc ℚ) extension_field, RatFunc.algebraMap_X]

private lemma transcendence_basis_single : IsTranscendenceBasis ℚ fun _ : Fin 1 => img_of_X := by
  have h := (IsTranscendenceBasis.polynomial (Fin 1) ℚ).algebraMap_comp (A := extension_field)
  convert h using 1
  funext i
  simp [img_X_eq_algebra_map]

private lemma img_X_transcendental : Transcendental ℚ img_of_X :=
  (algebraicIndependent_unique_type_iff.mp transcendence_basis_single.1 :)

private theorem extension_formally_etale : Algebra.FormallyEtale ℚ[X] extension_field :=
  have : Algebra.FormallyEtale ℚ[X] (RatFunc ℚ) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors ℚ[X])
  have : Algebra.FormallyEtale (RatFunc ℚ) extension_field :=
    Algebra.FormallyEtale.of_isSeparable _ _
  Algebra.FormallyEtale.comp ℚ[X] (RatFunc ℚ) extension_field

attribute [local instance] extension_formally_etale

private noncomputable def standard_derivative : Ω[extension_field⁄ℚ] →ₗ[extension_field] extension_field :=
  LinearMap.liftBaseChange extension_field
      ((Algebra.linearMap ℚ[X] extension_field) ∘ₗ
        (Polynomial.derivative' (R := ℚ)).liftKaehlerDifferential) ∘ₗ
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℚ ℚ[X] extension_field).symm.toLinearMap

private lemma kaehler_d_of_alpha_eq_one : standard_derivative (KaehlerDifferential.D ℚ extension_field img_of_X) = 1 := by
  rw [standard_derivative, LinearMap.comp_apply, LinearEquiv.coe_coe, img_X_eq_algebra_map,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearMap.liftBaseChange_tmul, one_smul]
  simp


private noncomputable abbrev kaehler_d (z : extension_field) : Ω[extension_field⁄ℚ] :=
  KaehlerDifferential.D ℚ extension_field z

private noncomputable def tprod_single_element (z : extension_field) : tensor_exterior_power ℚ extension_field 1 1 :=
  PiTensorProduct.tprod extension_field fun _ => kaehler_differential_wedge ℚ 1 fun _ => z

private lemma multilinear_map_single_arg_smul {M N : Type} [AddCommGroup M] [Module extension_field M]
    [AddCommGroup N] [Module extension_field N] (f : MultilinearMap extension_field (fun _ : Fin 1 => M) N)
    (a : extension_field) (v : M) : f (fun _ => a • v) = a • f fun _ => v := by
  simpa using f.map_smul_univ (fun _ => a) fun _ => v

private lemma kaehler_d_tprod_proportional {a b z₁ z₂ : extension_field} (h : a • kaehler_d z₁ = b • kaehler_d z₂) :
    a • tprod_single_element z₁ = b • tprod_single_element z₂ := by
  have key : ∀ (c : extension_field) (z : extension_field), c • tprod_single_element z =
      PiTensorProduct.tprod extension_field fun _ : Fin 1 =>
        exteriorPower.ιMulti extension_field 1 fun _ : Fin 1 => c • kaehler_d z := by
    intro c z
    have e1 := multilinear_map_single_arg_smul
      (exteriorPower.ιMulti extension_field 1 (M := Ω[extension_field⁄ℚ])).toMultilinearMap c (kaehler_d z)
    rw [AlternatingMap.coe_multilinearMap] at e1
    rw [e1, multilinear_map_single_arg_smul (PiTensorProduct.tprod extension_field)]
    rfl
  rw [key, key, h]

private noncomputable def kaehler_d_linear_map : tensor_exterior_power ℚ extension_field 1 1 →ₗ[extension_field] extension_field :=
  standard_derivative ∘ₗ exteriorPower.alternatingMapLinearEquiv
      (AlternatingMap.ofSubsingleton extension_field Ω[extension_field⁄ℚ] Ω[extension_field⁄ℚ] (0 : Fin 1)
        LinearMap.id) ∘ₗ
    (PiTensorProduct.subsingletonEquiv (0 : Fin 1)).toLinearMap

private lemma kaehler_d_linear_map_apply_tprod (z : extension_field) : kaehler_d_linear_map (tprod_single_element z) = standard_derivative (kaehler_d z) := by
  simp [kaehler_d_linear_map, tprod_single_element, kaehler_differential_wedge, PiTensorProduct.subsingletonEquiv_apply_tprod,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]

private lemma aeval_alpha_nonzero {p : ℚ[X]} (hp : p ≠ 0) : aeval img_of_X p ≠ 0 :=
  fun h => img_X_transcendental ⟨p, hp, h⟩

private lemma alpha_ne_zero : img_of_X ≠ 0 := by
  simpa using aeval_alpha_nonzero (X_ne_zero (R := ℚ))

private lemma beta_ne_zero : adjoined_root ≠ 0 := by
  intro h
  have h' := root_squared_eq
  rw [h] at h'
  exact aeval_alpha_nonzero (X_pow_add_C_ne_zero (by norm_num : 0 < 5) (1 : ℚ))
    (by simp; linear_combination -h')

private lemma beta_squared_minus_five_nonzero : adjoined_root ^ 2 - 5 ≠ 0 := by
  intro h
  exact aeval_alpha_nonzero (X_pow_sub_C_ne_zero (by norm_num : 0 < 5) (4 : ℚ))
    (by simp; linear_combination h - root_squared_eq)

private lemma kaehler_d_beta_proportional_to_alpha : (2 * adjoined_root) • kaehler_d adjoined_root = (5 * img_of_X ^ 4) • kaehler_d img_of_X := by
  have h := congrArg (KaehlerDifferential.D ℚ extension_field) root_squared_eq
  simp only [Derivation.leibniz_pow, map_add, Derivation.map_one_eq_zero, add_zero] at h
  simpa [mul_smul, ← Nat.cast_smul_eq_nsmul extension_field] using h

private lemma kaehler_d_beta_eq_scalar_D_alpha : kaehler_d adjoined_root = (5 * img_of_X ^ 4 / (2 * adjoined_root)) • kaehler_d img_of_X := by
  have h2 : (2 * adjoined_root) ≠ 0 := mul_ne_zero two_ne_zero beta_ne_zero
  calc kaehler_d adjoined_root = (2 * adjoined_root)⁻¹ • ((2 * adjoined_root) • kaehler_d adjoined_root) := by rw [smul_smul, inv_mul_cancel₀ h2, one_smul]
    _ = _ := by rw [kaehler_d_beta_proportional_to_alpha, smul_smul, div_eq_mul_inv,                             mul_comm]

private noncomputable def gamma_def : extension_field := img_of_X ^ 2 * adjoined_root⁻¹

private lemma kaehler_d_gamma_eq_scalar_D_alpha : kaehler_d gamma_def = (img_of_X * (4 - img_of_X ^ 5) / (2 * adjoined_root ^ 3)) • kaehler_d img_of_X := by
  have h_bound_76 : gamma_def * adjoined_root = img_of_X ^ 2 := by rw [gamma_def, mul_assoc, inv_mul_cancel₀ beta_ne_zero, mul_one]
  have h := congrArg (KaehlerDifferential.D ℚ extension_field) h_bound_76
  rw [Derivation.leibniz, Derivation.leibniz_pow] at h
  calc kaehler_d gamma_def = adjoined_root⁻¹ • (adjoined_root • kaehler_d gamma_def) := by rw [smul_smul, inv_mul_cancel₀ beta_ne_zero, one_smul]
    _ = adjoined_root⁻¹ • ((2 * img_of_X) • kaehler_d img_of_X - gamma_def • kaehler_d adjoined_root) := by
        congr 1
        rw [eq_sub_iff_add_eq, add_comm, h]
        norm_num [mul_smul, ← Nat.cast_smul_eq_nsmul                    extension_field]
    _ = _ := by
        rw [kaehler_d_beta_eq_scalar_D_alpha, smul_smul, ← sub_smul, smul_smul]
        congr 1
        rw [gamma_def]
        field_simp [beta_ne_zero]
        linear_combination (4 * img_of_X) * root_squared_eq

private noncomputable def tensor_pair : Fin 2 → tensor_exterior_power ℚ extension_field 1 1 :=
  ![adjoined_root⁻¹ • tprod_single_element img_of_X, (img_of_X * adjoined_root⁻¹) • tprod_single_element img_of_X]

private lemma scalar_mul_preserves_property_kahler_differential_scheme_theory {S : Set extension_field} {ω : tensor_exterior_power ℚ extension_field 1 1}
    (c z : extension_field) (hc : c ∈ S) (hz : z ∈ S) (h : ω = c • tprod_single_element z) :
    is_expressible_over_set ℚ 1 1 S ω :=
  ⟨1, fun _ => c, fun _ _ _ => z, fun _ => hc, fun _ _ _ => hz, by rw [h, Fin.sum_univ_one]; rfl⟩

private lemma generator_inverses_satisfy_property (S : Subalgebra ℚ extension_field) (hx : img_of_X ∈ S) (fatou_component : adjoined_root⁻¹ ∈ S)
    (i : Fin 2) : is_expressible_over_set ℚ 1 1 (S : Set extension_field) (tensor_pair i) := by
  fin_cases i
  · exact scalar_mul_preserves_property_kahler_differential_scheme_theory _ _ fatou_component hx rfl
  · exact scalar_mul_preserves_property_kahler_differential_scheme_theory _ _ (S.mul_mem hx fatou_component) hx rfl

private lemma generator_and_inverse_satisfy_property (S : Subalgebra ℚ extension_field) (hy : adjoined_root ∈ S) (hu : img_of_X⁻¹ ∈ S)
    (i : Fin 2) : is_expressible_over_set ℚ 1 1 (S : Set extension_field) (tensor_pair i) := by
  fin_cases i
  · refine scalar_mul_preserves_property_kahler_differential_scheme_theory ((2 / 5 : ℚ) • img_of_X⁻¹ ^ 4) adjoined_root (S.smul_mem (pow_mem hu 4) _) hy ?_
    apply kaehler_d_tprod_proportional
    rw [kaehler_d_beta_eq_scalar_D_alpha, smul_smul]
    congr 1
    rw [Algebra.smul_def]
    simp only [map_div₀, map_ofNat]
    field_simp [alpha_ne_zero, beta_ne_zero]
  · refine scalar_mul_preserves_property_kahler_differential_scheme_theory ((2 / 5 : ℚ) • img_of_X⁻¹ ^ 3) adjoined_root (S.smul_mem (pow_mem hu 3) _) hy ?_
    apply kaehler_d_tprod_proportional
    rw [kaehler_d_beta_eq_scalar_D_alpha, smul_smul]
    congr 1
    rw [Algebra.smul_def]
    simp only [map_div₀, map_ofNat]
    field_simp [alpha_ne_zero, beta_ne_zero]

private lemma one_minus_inv_sq_identity : (1 + -adjoined_root⁻¹ * adjoined_root⁻¹ : extension_field) = (adjoined_root ^ 2 - 1) / adjoined_root ^ 2 := by
  field_simp [beta_ne_zero]
  ring

private lemma one_minus_five_inv_sq_identity :
    (1 + ((-5 : ℚ) • adjoined_root⁻¹) * adjoined_root⁻¹ : extension_field) = (adjoined_root ^ 2 - 5) / adjoined_root ^ 2 := by
  rw [Algebra.smul_def]
  simp only [map_neg, map_ofNat]
  field_simp [beta_ne_zero]
  ring

private lemma y_squared_minus_one_nonzero : adjoined_root ^ 2 - 1 ≠ 0 := by
  rw [root_squared_eq, add_sub_cancel_right]
  exact pow_ne_zero _ alpha_ne_zero

private lemma specific_inverses_satisfy_property (S : Subalgebra ℚ extension_field) (ht : gamma_def ∈ S)
    (ha : (1 + -adjoined_root⁻¹ * adjoined_root⁻¹)⁻¹ ∈ S) (hb : (1 + ((-5 : ℚ) • adjoined_root⁻¹) * adjoined_root⁻¹)⁻¹ ∈ S)
    (i : Fin 2) : is_expressible_over_set ℚ 1 1 (S : Set extension_field) (tensor_pair i) := by
  fin_cases i
  · refine scalar_mul_preserves_property_kahler_differential_scheme_theory
      ((-2 : ℚ) • (gamma_def ^ 2 * (1 + -adjoined_root⁻¹ * adjoined_root⁻¹)⁻¹ * (1 + ((-5 : ℚ) • adjoined_root⁻¹) * adjoined_root⁻¹)⁻¹)) gamma_def
      (S.smul_mem (S.mul_mem (S.mul_mem (pow_mem ht 2) ha) hb) _) ht ?_
    apply kaehler_d_tprod_proportional
    rw [kaehler_d_gamma_eq_scalar_D_alpha, smul_smul]
    congr 1
    rw [one_minus_inv_sq_identity, one_minus_five_inv_sq_identity, inv_div, inv_div, Algebra.smul_def, gamma_def]
    simp only [map_neg, map_ofNat]
    field_simp [alpha_ne_zero, beta_ne_zero, y_squared_minus_one_nonzero, beta_squared_minus_five_nonzero]
    linear_combination (adjoined_root ^ 2 + img_of_X ^ 5 - 5) * root_squared_eq
  · refine scalar_mul_preserves_property_kahler_differential_scheme_theory ((-2 : ℚ) • (1 + ((-5 : ℚ) • adjoined_root⁻¹) * adjoined_root⁻¹)⁻¹) gamma_def
      (S.smul_mem hb _) ht ?_
    apply kaehler_d_tprod_proportional
    rw [kaehler_d_gamma_eq_scalar_D_alpha, smul_smul]
    congr 1
    rw [one_minus_five_inv_sq_identity, inv_div, Algebra.smul_def]
    simp only [map_neg, map_ofNat]
    field_simp [alpha_ne_zero, beta_ne_zero, beta_squared_minus_five_nonzero]
    linear_combination root_squared_eq

private lemma local_inversion_satisfy_property (S : Subalgebra ℚ extension_field)
    (hloc : ∀ a ∈ S, a⁻¹ ∈ S ∨ ∀ c ∈ S, (1 + c * a)⁻¹ ∈ S) (hx : img_of_X ∈ S) (hy : adjoined_root ∈ S)
    (i : Fin 2) : is_expressible_over_set ℚ 1 1 (S : Set extension_field) (tensor_pair i) := by
  rcases hloc adjoined_root hy with h | h
  · exact generator_inverses_satisfy_property S hx h i
  · refine generator_and_inverse_satisfy_property S hy ?_ i
    have e : img_of_X⁻¹ = -img_of_X ^ 4 * (1 + -adjoined_root * adjoined_root)⁻¹ := by
      rw [show (1 + -adjoined_root * adjoined_root) = -img_of_X ^ 5 by linear_combination -root_squared_eq]
      field_simp [alpha_ne_zero]
    rw [e]
    exact S.mul_mem (S.neg_mem (pow_mem hx 4)) (h _ (S.neg_mem hy))

section LocalRing

variable {K : Type} [Field K] [Algebra ℚ K] (Y : presentation_data_descent_data_frobenius_lifting ℚ K)

private def localization_at_prime_cone_fundamental_theory (b : Fin (Y.M + 1)) (q : PrimeSpectrum (Y.invert_coordinate b)) :
    Subalgebra ℚ K where
  carrier := Y.germ_image_set b q
  mul_mem' := by
    rintro a₁ a₂ ⟨s₁, hs₁, h₁⟩ ⟨s₂, hs₂, h₂⟩
    refine ⟨s₁ * s₂, fun h => (q.isPrime.mem_or_mem h).elim hs₁ hs₂, ?_⟩
    have := (Y.invert_coordinate b).mul_mem h₁ h₂
    convert this using 1
    push_cast
    ring
  add_mem' := by
    rintro a₁ a₂ ⟨s₁, hs₁, h₁⟩ ⟨s₂, hs₂, h₂⟩
    refine ⟨s₁ * s₂, fun h => (q.isPrime.mem_or_mem h).elim hs₁ hs₂, ?_⟩
    have := (Y.invert_coordinate b).add_mem ((Y.invert_coordinate b).mul_mem s₂.2 h₁) ((Y.invert_coordinate b).mul_mem s₁.2 h₂)
    convert this using 1
    push_cast
    ring
  algebraMap_mem' := by
    intro r
    refine ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h), ?_⟩
    simpa using (Y.invert_coordinate b).algebraMap_mem r

private lemma mem_localization_subalgebra {b : Fin (Y.M + 1)}
    {q : PrimeSpectrum (Y.invert_coordinate b)} {z : K} (hz : z ∈ Y.invert_coordinate b) : z ∈ localization_at_prime_cone_fundamental_theory Y b q :=
  ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h), by simpa using hz⟩

private lemma ratio_in_localization_subalgebra (b : Fin (Y.M + 1)) (q : PrimeSpectrum (Y.invert_coordinate b))
    (i : Fin (Y.M + 1)) :
    Y.x i / Y.x b ∈ localization_at_prime_cone_fundamental_theory Y b q :=
  mem_localization_subalgebra Y (Algebra.subset_adjoin ⟨i, rfl⟩)

private lemma localization_inversion_dichotomy {b : Fin (Y.M + 1)} {q : PrimeSpectrum (Y.invert_coordinate b)} {a : K}
    (ha : a ∈ localization_at_prime_cone_fundamental_theory Y b q) : a⁻¹ ∈ localization_at_prime_cone_fundamental_theory Y b q ∨
      ∀ c ∈ localization_at_prime_cone_fundamental_theory Y b q, (1 + c * a)⁻¹ ∈ localization_at_prime_cone_fundamental_theory Y b q := by
  obtain ⟨s, hs, hsa⟩ := ha
  by_cases hα : (⟨_, hsa⟩ : Y.invert_coordinate b) ∈ q.asIdeal
  · right
    rintro c ⟨s', hs', eval2_homogeneous_scaling_compatible_embedding_lifting⟩
    by_cases h0 : 1 + c * a = 0
    · rw [h0, inv_zero]
      exact zero_mem _
    refine ⟨s * s' + ⟨_, eval2_homogeneous_scaling_compatible_embedding_lifting⟩ * ⟨_, hsa⟩, fun h => ?_, ?_⟩
    · have := q.asIdeal.sub_mem h (q.asIdeal.mul_mem_left ⟨_, eval2_homogeneous_scaling_compatible_embedding_lifting⟩ hα)
      rw [add_sub_cancel_right] at this
      exact (q.isPrime.mem_or_mem this).elim hs hs'
    · show ((s : K) * s' + (s' * c) * (s * a)) * (1 + c * a)⁻¹ ∈ Y.invert_coordinate b
      rw [show ((s : K) * s' + (s' * c) * (s * a)) = s * s' * (1 + c * a) by ring, mul_assoc,
        mul_inv_cancel₀ h0, mul_one]
      exact (Y.invert_coordinate b).mul_mem s.2 s'.2
  · left
    by_cases h0 : a = 0
    · rw [h0, inv_zero]
      exact zero_mem _
    refine ⟨⟨_, hsa⟩, hα, ?_⟩
    show (s : K) * a * a⁻¹ ∈ Y.invert_coordinate b
    rw [mul_assoc, mul_inv_cancel₀ h0, mul_one]
    exact s.2

end LocalRing

private lemma rational_function_in_intermediate_field (E : IntermediateField ℚ extension_field) (hx : img_of_X ∈ E)
    (r : RatFunc ℚ) : algebraMap (RatFunc ℚ) extension_field r ∈ E := by
  have coefficients_realizable_as_mvpolynomials : ∀ p : ℚ[X],
      algebraMap (RatFunc ℚ) extension_field (algebraMap ℚ[X] (RatFunc ℚ) p) ∈ E := by
    intro p
    rw [← IsScalarTower.algebraMap_apply]
    induction p using Polynomial.induction_on with
    | C a =>
      rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply ℚ ℚ[X] extension_field]
      exact E.algebraMap_mem a
    | add p₁ p₂ h₁ h₂ => rw [map_add]; exact E.add_mem h₁ h₂
    | monomial n a _ =>
      rw [map_mul, map_pow, ← img_X_eq_algebra_map, ← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply ℚ ℚ[X] extension_field]
      exact E.mul_mem (E.algebraMap_mem a) (pow_mem hx _)
  rw [← RatFunc.num_div_denom r, map_div₀]
  exact E.div_mem (coefficients_realizable_as_mvpolynomials _) (coefficients_realizable_as_mvpolynomials _)

private lemma adjoin_range_is_top_field_structure_derivations :
    IntermediateField.adjoin ℚ (Set.range ![(1 : extension_field), img_of_X, img_of_X ^ 2, adjoined_root]) = ⊤ := by
  set E := IntermediateField.adjoin ℚ (Set.range ![(1 : extension_field), img_of_X, img_of_X ^ 2, adjoined_root])
  have hx : img_of_X ∈ E := IntermediateField.subset_adjoin _ _ ⟨1, rfl⟩
  have hy : adjoined_root ∈ E := IntermediateField.subset_adjoin _ _ ⟨3, rfl⟩
  suffices h : ∀ z, z ∈ E from eq_top_iff.mpr fun z _ => h z
  intro z
  induction z using AdjoinRoot.induction_on with
  | ih p =>
    induction p using Polynomial.induction_on with
    | C a =>
      rw [AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq]
      exact rational_function_in_intermediate_field E hx a
    | add p₁ p₂ h₁ h₂ => rw [map_add]; exact E.add_mem h₁ h₂
    | monomial n a h =>
      rw [pow_succ, ← mul_assoc, map_mul, AdjoinRoot.mk_X]
      exact E.mul_mem h hy

private noncomputable def specific_data_instance : presentation_data_descent_data_frobenius_lifting ℚ extension_field where
  M := 3
  x := ![1, img_of_X, img_of_X ^ 2, adjoined_root]
  x_zero := rfl
  x_ne := by
    intro b
    fin_cases b <;> simp [alpha_ne_zero, beta_ne_zero]
  adjoin_eq_top_3 := adjoin_range_is_top_field_structure_derivations

private lemma final_property_from_instance (i : Fin 2) (b : Fin (specific_data_instance.M + 1))
    (q : PrimeSpectrum (specific_data_instance.invert_coordinate b)) :
    is_expressible_over_set ℚ 1 1 (specific_data_instance.germ_image_set b q) (tensor_pair i) := by
  have hloc : ∀ a ∈ localization_at_prime_cone_fundamental_theory specific_data_instance b q, a⁻¹ ∈ localization_at_prime_cone_fundamental_theory specific_data_instance b q ∨
      ∀ c ∈ localization_at_prime_cone_fundamental_theory specific_data_instance b q, (1 + c * a)⁻¹ ∈ localization_at_prime_cone_fundamental_theory specific_data_instance b q :=
    fun a ha => localization_inversion_dichotomy specific_data_instance ha
  have hg := ratio_in_localization_subalgebra specific_data_instance b q
  show is_expressible_over_set ℚ 1 1 (localization_at_prime_cone_fundamental_theory specific_data_instance b q : Set extension_field) _
  set S := localization_at_prime_cone_fundamental_theory specific_data_instance b q
  fin_cases b
  · have h1 : img_of_X / 1 ∈ S := hg 1
    have h3 : adjoined_root / 1 ∈ S := hg 3
    rw [div_one] at h1 h3
    exact local_inversion_satisfy_property S hloc h1 h3 i
  · have h2 : img_of_X ^ 2 / img_of_X ∈ S := hg 2
    have h3 : adjoined_root / img_of_X ∈ S := hg 3
    have hx : img_of_X ∈ S := by rwa [pow_two, mul_div_cancel_right₀ _ alpha_ne_zero] at h2
    have hy : adjoined_root ∈ S := by
      have := S.mul_mem h3 hx
      rwa [div_mul_cancel₀ _ alpha_ne_zero] at this
    exact local_inversion_satisfy_property S hloc hx hy i
  · have h0 : 1 / img_of_X ^ 2 ∈ S := hg 0
    have h3 : adjoined_root / img_of_X ^ 2 ∈ S := hg 3
    have hx : img_of_X ∈ S := by
      have := S.sub_mem (pow_mem h3 2) (pow_mem h0 2)
      convert this using 1
      field_simp [alpha_ne_zero]
      linear_combination -root_squared_eq
    have hy : adjoined_root ∈ S := by
      have := S.mul_mem h3 (pow_mem hx 2)
      rwa [div_mul_cancel₀ _ (pow_ne_zero 2 alpha_ne_zero)] at this
    exact local_inversion_satisfy_property S hloc hx hy i
  · have h0 : 1 / adjoined_root ∈ S := hg 0
    have h1 : img_of_X / adjoined_root ∈ S := hg 1
    have h2 : img_of_X ^ 2 / adjoined_root ∈ S := hg 2
    rw [one_div] at h0
    rcases hloc _ h0 with h | h
    · rw [inv_inv] at h
      have hx : img_of_X ∈ S := by
        have := S.mul_mem h1 h
        rwa [div_mul_cancel₀ _ beta_ne_zero] at this
      exact local_inversion_satisfy_property S hloc hx h i
    · refine specific_inverses_satisfy_property S (by rwa [gamma_def, ← div_eq_mul_inv]) (h _ (S.neg_mem h0))
        (h _ (S.smul_mem h0 _)) i

public theorem exists_number_field_with_property_one : exists_with_property_one := by
  refine ⟨extension_field, inferInstance, inferInstance, specific_data_instance,
    ⟨fun _ => img_of_X, transcendence_basis_single⟩, 1, tensor_pair, ⟨?_, fun _ => img_of_X,
      transcendence_basis_single.1, ?_⟩, fun i b q => final_property_from_instance i b q⟩
  · intro h
    have h' := congrArg kaehler_d_linear_map h
    rw [map_zero] at h'
    change kaehler_d_linear_map (adjoined_root⁻¹ • tprod_single_element img_of_X) = 0 at h'
    rw [LinearMap.map_smul, kaehler_d_linear_map_apply_tprod, kaehler_d_of_alpha_eq_one, smul_eq_mul, mul_one] at h'
    exact inv_ne_zero beta_ne_zero h'
  · intro i
    fin_cases i
    show (img_of_X * adjoined_root⁻¹) • tprod_single_element img_of_X = img_of_X • adjoined_root⁻¹ • tprod_single_element img_of_X
    rw [smul_smul]

end bounded_height_framework.V.extended_scheme_height_properties
