module
public import Proofs.algebra_map_adjoin
import Proofs.derivation_alg_independence

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.simultaneous_vanishing_lift
open MvPolynomial bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.bounded_integral_presentation bounded_height_framework_2.graded_localization_algebra Fintype
open scoped Nat

variable {g M : ℕ}

private theorem single_inr_none_pairing_zero (o : Option (Fin g)) (G : localized_ring_gaussian_theta_transformations g) :
    base_hypotheses_spectral_sl2_analytic_3.smooth_function_subalgebra_ring_localization_derivation.derivation (opens_sigma_g g) (Pi.single (.inr o) 1) (include_algebra_map g G) = 0 := by
  refine Subtype.ext (funext fun x => ?_)
  refine base_hypotheses_spectral_sl2_analytic_3.smooth_function_subalgebra_ring_localization_derivation.directional_derivative_via_has_deriv_at _ _
    (F := fun y => base_hypotheses_spectral_sl2_analytic_3.smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension G fun s => y (.inl s))
    (fun y => (base_hypotheses_spectral_sl2_analytic_3.smooth_function_subalgebra_ring_localization_derivation.extend_coe_x G ⟨fun s => y.1 (.inl s), y.2⟩).symm) x ?_
  have h : (fun t : ℂ => base_hypotheses_spectral_sl2_analytic_3.smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension G fun s =>
      (x.1 + t • (Pi.single (.inr o) 1 : sigma_g_type g → ℂ)) (.inl s)) =
      fun _ => base_hypotheses_spectral_sl2_analytic_3.smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension G fun s => x.1 (.inl s) := by
    funext t
    congr 1
    funext s
    simp
  rw [h]
  exact hasDerivAt_const _ _

private theorem single_inr_none_pairing_cocycle (c : derivation_rank_kernel_structure g M) :
    base_hypotheses_spectral_sl2_analytic_3.smooth_function_subalgebra_ring_localization_derivation.derivation (opens_sigma_g g) (Pi.single (.inr none) 1) (normalized_polynomial M c) =
      extended_polynomial 0 M 1 c := by
  refine Subtype.ext (funext fun x => ?_)
  refine base_hypotheses_spectral_sl2_analytic_3.smooth_function_subalgebra_ring_localization_derivation.directional_derivative_via_has_deriv_at _ _
    (F := fun y => y (.inr none) *
      rational_point_lattice_term 0 M (matrix_from_extended_function fun t => y (.inl t)) ((1 : ℂ) • fun i => y (.inr (some i))) c)
    (fun _ => rfl) x ?_
  have h : (fun t : ℂ => (x.1 + t • (Pi.single (.inr none) 1 : sigma_g_type g → ℂ)) (.inr none) *
      rational_point_lattice_term 0 M (matrix_from_extended_function fun s => (x.1 + t • (Pi.single (.inr none) 1 : sigma_g_type g → ℂ)) (.inl s))
        ((1 : ℂ) • fun i => (x.1 + t • (Pi.single (.inr none) 1 : sigma_g_type g → ℂ)) (.inr (some i))) c) =
      fun t => (x.1 (.inr none) + t) * (extended_polynomial 0 M 1 c).1 x := by
    funext t
    simp
    exact Or.inl (by show _ = rational_point_lattice_term 0 M _ ((1 : ℂ) • _) c; rw [one_smul])
  rw [h]
  simpa using ((hasDerivAt_id (0 : ℂ)).const_add (x.1 (.inr none))).mul_const ((extended_polynomial 0 M 1 c).1 x)

private theorem single_inr_some_pairing_cocycle (j : Fin g) (c : derivation_rank_kernel_structure g M) :
    base_hypotheses_spectral_sl2_analytic_3.smooth_function_subalgebra_ring_localization_derivation.derivation (opens_sigma_g g) (Pi.single (.inr (some j)) 1) (normalized_polynomial M c) =
      (2 * Real.pi * Complex.I : ℂ) • (constant_one_element g * extended_polynomial {j} M 1 c) := by
  have h : derivation_j j (normalized_polynomial M c) = constant_one_element g * extended_polynomial {j} M 1 c := by
    rw [normalized_polynomial, Derivation.leibniz, coefficient_cons_multiset, coefficient_at_index_zero, smul_zero,
      add_zero, smul_eq_mul, Multiset.cons_zero]
  rw [← h, derivation_j, Derivation.smul_apply, smul_smul, mul_inv_cancel₀ Complex.two_pi_I_ne_zero, one_smul]

private theorem of_eq_simultaneous_vanishing_lift_2 : algHom_embedding g (constant_one_element g) = scalar_at_none g :=
  Subtype.ext (funext fun _ => rfl)

private theorem of_eq_simultaneous_vanishing_lift_3 (s : Multiset (Fin g)) (c : derivation_rank_kernel_structure g M) :
    algHom_embedding g (extended_polynomial s M 1 c) = matrix_function_in_ring s M c := by
  refine Subtype.ext (funext fun x => ?_)
  show rational_point_lattice_term s M (matrix_from_extended_function fun t => x.1 t) ((1 : ℂ) • fun _ => (0 : ℂ)) c = rational_point_lattice_term s M (matrix_from_extended_function x.1) 0 c
  rw [one_smul]
  rfl

private def zero_cocycle (hM : 0 < M) : derivation_rank_kernel_structure g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)

private theorem zero_cocycle_component (hM : 0 < M) (s : Multiset (Fin g)) (x : invertible_matrix_opens g) :
    (matrix_function_in_ring s M (zero_cocycle (g := g) hM)).1 x = shifted_lattice_sum s (matrix_from_extended_function x.1) 0 0 := by
  show shifted_lattice_sum s _ (fun j => (((⟨0, hM⟩ : Fin M) : ℕ) : ℝ) / M)
    (fun j => (0 : Fin g → ℂ) j + (((⟨0, hM⟩ : Fin M) : ℕ) : ℂ) / M) = _
  congr 1 <;> funext j <;> simp

private theorem zero_cocycle_singleton_vanishes (hM : 0 < M) (j : Fin g) :
    matrix_function_in_ring {j} M (zero_cocycle (g := g) hM) = 0 := by
  refine Subtype.ext (funext fun x => ?_)
  rw [zero_cocycle_component]
  have h := negation_symmetry_gaussian_theta_transformations_3 {j} (matrix_from_extended_function x.1) 0 0
  rw [neg_zero, neg_zero, Multiset.card_singleton, pow_one, neg_one_mul] at h
  show _ = (0 : ℂ)
  linear_combination h / 2

private theorem imaginary_unit_matrix_property_gaussian_theta_transformations_2 : symmetric_positive_definite_complex_matrix (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨Matrix.isSymm_one.smul Complex.I, ?_⟩
  have h : (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [h]
  exact Matrix.PosDef.one

private theorem gaussian_integral_of_imaginary_identity (u : Fin g → ℝ) :
    theta_function_kernel (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) 0 u =
      ((Real.exp (-Real.pi * ∑ j, u j ^ 2) : ℝ) : ℂ) := by
  rw [theta_function_kernel, Complex.ofReal_exp]
  congr 1
  have ratio_le_sum_cross : Matrix.mulVec (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) (fun j => (u j : ℂ)) = fun j => Complex.I * u j := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  rw [ratio_le_sum_cross]
  simp only [dotProduct, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  linear_combination (Real.pi * (u j : ℂ) ^ 2) * Complex.I_sq

private theorem imaginary_identity_nonzero :
    shifted_lattice_sum 0 (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) 0 0 ≠ 0 := by
  set r : (Fin g → ℤ) → ℝ := fun n => Real.exp (-Real.pi * ∑ j, ((n j : ℝ) + (0 : Fin g → ℝ) j) ^ 2) with hr
  have log_height_bound_2 : ∀ n : Fin g → ℤ, multiset_product_of_reals 0 (fun j => (n j : ℝ) + (0 : Fin g → ℝ) j) *
      theta_function_kernel (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) 0 (fun j => (n j : ℝ) + (0 : Fin g → ℝ) j) =
      ((r n : ℝ) : ℂ) := fun n => by
    rw [gaussian_integral_of_imaginary_identity]
    simp [multiset_product_of_reals, hr]
  have hs : Summable r := (summable_product_norm_unit_shift 0 imaginary_unit_matrix_property_gaussian_theta_transformations_2 0 0).congr fun n => by
    rw [log_height_bound_2, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hpos : 0 < ∑' n, r n := hs.tsum_pos (fun n => (Real.exp_pos _).le) 0 (Real.exp_pos _)
  rw [shifted_lattice_sum]
  simp_rw [log_height_bound_2]
  rw [← Complex.ofReal_tsum]
  exact_mod_cast hpos.ne'

private theorem zero_cocycle_empty_multiset_nonzero (hM : 0 < M) :
    matrix_function_in_ring 0 M (zero_cocycle (g := g) hM) ≠ 0 := by
  obtain ⟨x, hx, -⟩ := extend_invertible_matrix (imaginary_unit_matrix_property_gaussian_theta_transformations_2 (g := g)) 1
  intro h0
  have h := congrArg (fun F : localized_ring_gaussian_theta_transformations g => F.1 x) h0
  rw [zero_cocycle_component, hx] at h
  exact imaginary_identity_nonzero h

private theorem det_option_matrix_laplace {n R : Type} [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix (Option n) (Option n) R) (h : ∀ j, A none (some j) = 0) :
    A.det = A none none * (A.submatrix some some).det := by
  rw [← Matrix.det_reindex_self (Equiv.optionEquivSumPUnit.{0, 0} n) A]
  have hA : Matrix.reindex (Equiv.optionEquivSumPUnit.{0, 0} n) (Equiv.optionEquivSumPUnit.{0, 0} n) A =
      Matrix.fromBlocks (A.submatrix some some) (Matrix.of fun i (_ : PUnit.{1}) => A (some i) none) 0
        (Matrix.of fun (_ _ : PUnit.{1}) => A none none) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Equiv.optionEquivSumPUnit_symm_inl, Equiv.optionEquivSumPUnit_symm_inr, h]
  rw [hA, Matrix.det_fromBlocks_zero₂₁, Matrix.det_unique (Matrix.of fun (_ _ : PUnit.{1}) => A none none)]
  simp only [Matrix.of_apply]
  ring

private def elim_option_to_frame_vector (hM : 0 < M) (E : Fin g → derivation_rank_kernel_structure g M) (o : Option (Fin g)) :
    derivation_rank_kernel_structure g M :=
  o.elim (zero_cocycle hM) E

private def sum_elim_frame_construction (hM : 0 < M) (f : Frame g M) (E : Fin g → derivation_rank_kernel_structure g M) :
    sigma_g_type g → extended_algebra_abbreviation g :=
  Sum.elim (fun s => include_algebra_map g (theta_series_with_characteristic M (f s))) fun o => normalized_polynomial M (elim_option_to_frame_vector hM E o)

private theorem sum_elim_construction_nonzero (hM : 0 < M) {f : Frame g M} (hf : frame_polynomial_gaussian_theta_transformations M f ≠ 0)
    {E : Fin g → derivation_rank_kernel_structure g M} (hE : frame_determinant_element M E ≠ 0) :
    base_hypotheses_spectral_sl2_analytic_3.smooth_function_subalgebra_ring_localization_derivation.det_ratio_def (sum_elim_frame_construction hM f E) ≠ 0 := by
  classical
  set J := Matrix.of fun s t : sigma_g_type g =>
    base_hypotheses_spectral_sl2_analytic_3.smooth_function_subalgebra_ring_localization_derivation.derivation (opens_sigma_g g) (Pi.single t 1) (sum_elim_frame_construction hM f E s) with left_kernel_of_one_minus_eps
  have h12 : J.toBlocks₁₂ = 0 := by
    ext s o
    simp [J, Matrix.toBlocks₁₂, sum_elim_frame_construction, single_inr_none_pairing_zero]
  have hd_one_one : J.toBlocks₁₁ = (include_algebra_map g).mapMatrix (Matrix.of fun s t : extended_domain_as_option g =>
      base_hypotheses_spectral_sl2_analytic_3.smooth_function_subalgebra_ring_localization_derivation.derivation (invertible_matrix_opens g) (Pi.single t 1) (theta_series_with_characteristic M (f s))) := by
    exact Matrix.ext fun s t => eval_single_eq_eval_pi_single t _
  have det_bound_divisibility : base_hypotheses_spectral_sl2_analytic_3.smooth_function_subalgebra_ring_localization_derivation.det_ratio_def (sum_elim_frame_construction hM f E) =
      include_algebra_map g (base_hypotheses_spectral_sl2_analytic_3.smooth_function_subalgebra_ring_localization_derivation.det_ratio_def fun s => theta_series_with_characteristic M (f s)) * J.toBlocks₂₂.det := by
    show J.det = _
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks J]
    rw [h12, Matrix.det_fromBlocks_zero₁₂, hd_one_one, ← AlgHom.map_det]
    rfl
  have hbase : base_hypotheses_spectral_sl2_analytic_3.smooth_function_subalgebra_ring_localization_derivation.det_ratio_def (fun s => theta_series_with_characteristic M (f s)) ≠ 0 := fun h1 => hf (by
    simp [frame_polynomial_gaussian_theta_transformations, residue_integral_transform, h1])
  obtain ⟨hκ, hG⟩ : scalar_at_none g ^ (g + 2) ≠ 0 ∧
      (Matrix.of fun i j => matrix_function_in_ring {j} M (E i)).det ≠ 0 := by
    rw [frame_determinant_element] at hE
    exact ⟨left_ne_zero_of_mul hE, right_ne_zero_of_mul hE⟩
  have hN : (algHom_embedding g).mapMatrix J.toBlocks₂₂ = Matrix.of fun o o' : Option (Fin g) =>
      o'.elim (matrix_function_in_ring 0 M (elim_option_to_frame_vector hM E o)) fun j =>
        (2 * Real.pi * Complex.I : ℂ) • (scalar_at_none g * matrix_function_in_ring {j} M (elim_option_to_frame_vector hM E o)) := by
    ext o o'
    rcases o' with _ | j
    · simp [J, Matrix.toBlocks₂₂, sum_elim_frame_construction, single_inr_none_pairing_cocycle, of_eq_simultaneous_vanishing_lift_3]
    · simp [J, Matrix.toBlocks₂₂, sum_elim_frame_construction, single_inr_some_pairing_cocycle, of_eq_simultaneous_vanishing_lift_3,
        of_eq_simultaneous_vanishing_lift_2]
  have det_ne_zero_6 : algHom_embedding g J.toBlocks₂₂.det ≠ 0 := by
    rw [AlgHom.map_det, hN, det_option_matrix_laplace _ fun j => by
      simp [elim_option_to_frame_vector, zero_cocycle_singleton_vanishes]]
    have hsub : (Matrix.of fun o o' : Option (Fin g) =>
        o'.elim (matrix_function_in_ring 0 M (elim_option_to_frame_vector hM E o)) fun j =>
          (2 * Real.pi * Complex.I : ℂ) • (scalar_at_none g * matrix_function_in_ring {j} M (elim_option_to_frame_vector hM E o))).submatrix
          some some = (algebraMap ℂ (localized_ring_gaussian_theta_transformations g) (2 * Real.pi * Complex.I) * scalar_at_none g) •
        Matrix.of fun i j => matrix_function_in_ring {j} M (E i) := by
      ext i j
      simp [elim_option_to_frame_vector, Algebra.smul_def, mul_assoc]
    rw [hsub, Matrix.det_smul]
    refine mul_ne_zero (zero_cocycle_empty_multiset_nonzero hM) (mul_ne_zero (pow_ne_zero _ ?_) hG)
    refine mul_ne_zero ?_ (fun h => hκ (by rw [h, zero_pow (by omega)]))
    exact (map_ne_zero_iff _ (algebraMap ℂ (localized_ring_gaussian_theta_transformations g)).injective).2 Complex.two_pi_I_ne_zero
  rw [det_bound_divisibility]
  refine mul_ne_zero ((map_ne_zero_iff _ include_map_injective).2 hbase) fun h => det_ne_zero_6 ?_
  rw [h, map_zero]

private theorem is_preconnected_of_opaque_set : IsPreconnected (opens_sigma_g g : Set (sigma_g_type g → ℂ)) :=
  (show Convex ℝ (opens_sigma_g g : Set (sigma_g_type g → ℂ)) from
    fun _ hx _ hy _ _ ha hb hab => positive_definite_set_is_convex hx hy ha hb hab).isPreconnected

theorem exists_algebraic_independent_extension_simultaneous_vanishing_lift (hM : 0 < M) {f : Frame g M} (hf : frame_polynomial_gaussian_theta_transformations M f ≠ 0)
    {E : Fin g → derivation_rank_kernel_structure g M} (hE : frame_determinant_element M E ≠ 0) : ∃ c : Fin (g + 1) → derivation_rank_kernel_structure g M,
    AlgebraicIndependent ℚ
      (Sum.elim (fun i => fraction_ring_lift_to_target g (embed_into_ring_of_integers M (f i))) fun j => algebra_map_coefficient M (c j)) := by
  classical
  refine ⟨fun k => elim_option_to_frame_vector hM E (finSuccEquiv g k), ?_⟩
  have hC : AlgebraicIndependent ℂ (sum_elim_frame_construction hM f E) :=
    base_hypotheses_spectral_sl2_analytic_3.smooth_function_subalgebra_ring_localization_derivation.algebraic_independence_on_preconnected is_preconnected_of_opaque_set
      (sum_elim_construction_nonzero hM hf hE)
  have hF := (hC.map' (f := IsScalarTower.toAlgHom ℂ (extended_algebra_abbreviation g) (complex_extension_type g))
    (IsFractionRing.injective _ _)).restrictScalars (R := ℚ) (algebraMap ℚ ℂ).injective
  have hc := hF.comp (Sum.map id (finSuccEquiv g))
    (Sum.map_injective.2 ⟨Function.injective_id, (finSuccEquiv g).injective⟩)
  convert hc using 1
  funext i
  rcases i with i | k
  · exact IsFractionRing.lift_algebraMap (g := (alg_hom_to_extension g).toRingHom) alg_hom_to_extension_injective _
  · rfl

end bounded_height_framework_2.gaussian_theta_transformations.simultaneous_vanishing_lift
