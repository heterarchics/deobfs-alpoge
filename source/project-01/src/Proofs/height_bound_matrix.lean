import Proofs.rational_solution_lift_forms
import Proofs.theta_identity_expansion

namespace matrix_quadratic_forms_2

open galois_stabilizer_spec ring_automorphism_lifting.K Matrix MvPolynomial Height Module

attribute [local instance] MvPolynomial.gradedAlgebra in
private theorem log_height_bound_via_matrix {L ι β : Type} [Field L] [NumberField L] [Fintype ι] [Fintype β] (i : L →+* ℂ)
    (M : Matrix β ι L) (S : Set (ι → L)) (h : ∀ y : ι → ℂ, (∀ P : MvPolynomial ι ℂ,
      (∀ z ∈ S, ∀ t : ℂ, eval (t • (i ∘ z)) P = 0) → eval y P = 0) → M.map i *ᵥ y = 0 → y = 0) :
    ∃ C, ∀ z ∈ S, logHeight z ≤ logHeight (M *ᵥ z) + C := by
  let _ := i.toAlgebra
  let T : Set (MvPolynomial ι L) := {P | (∃ n, P.IsHomogeneous n) ∧ ∀ z ∈ S, eval z P = 0}
  let p : β → MvPolynomial ι L := fun b => ∑ l, C (M b l) * X l
  have hp (b) : (p b).IsHomogeneous 1 := IsHomogeneous.sum _ _ _ fun l _ => (isHomogeneous_X L l).C_mul _
  have value (z : ι → L) : (fun b => eval z (p b)) = M *ᵥ z := funext fun b => by simp [p, mulVec, dotProduct]
  have radical (l) : X l ∈ (Ideal.span T ⊔ Ideal.span (Set.range p)).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    intro y hy
    rw [h y (fun P hP => ?_) (funext fun b => ?_), aeval_X, Pi.zero_apply]
    · obtain ⟨B, π₀, π, -, l₂, l₃, l₄⟩ := vanishing_ideal_cone_geometry.polynomial_evaluation_scaling.field_extension_transfer_eval (σ := ι) i
      rw [← sum_homogeneousComponent P, map_sum]
      refine Finset.sum_eq_zero fun d _ => l₄ _ _ fun b => hy _ (Ideal.mem_sup_left (Ideal.subset_span ⟨⟨d, ?_⟩, ?_⟩))
      · exact fun m hm => homogeneousComponent_isHomogeneous d P fun c => hm (by rw [l₂, c, map_zero])
      · exact fun z hz => (l₃ ..).trans ((congrArg _ (vanishing_ideal_cone_geometry.homogeneous_component_vanishes_on_scaled_eval_vanishing_ideal_cone_geometry (hP z hz) d)).trans (map_zero _))
    · simpa [p, mulVec, dotProduct, RingHom.algebraMap_toAlgebra] using
        hy _ (Ideal.mem_sup_right (Ideal.subset_span ⟨b, rfl⟩))
  choose n hn using radical
  have power (l) : X l ^ (∑ l, n l + 1) ∈ Ideal.span T ⊔ Ideal.span (Set.range p) :=
    Ideal.pow_mem_of_pow_mem _ (hn l) ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans
      (Nat.le_succ _))
  generalize ∑ l, n l = r at power
  choose u hu v ratio_le_sum_cross sum using fun l => Submodule.mem_sup.1 (power l)
  choose q hq using fun l => Ideal.mem_span_range_iff_exists_fun.1 (ratio_le_sum_cross l)
  obtain ⟨c, hc⟩ := logHeight_eval_ge' (N := 1) (q := fun a : ι × β => homogeneousComponent r (q a.1 a.2))
    fun a => homogeneousComponent_isHomogeneous r _
  refine ⟨-c, fun z hz => ?_⟩
  have key := hc p (x := z) fun l => by
    have zero : eval z (homogeneousComponent (r + 1) (u l)) = 0 :=
      (Ideal.span_le (I := RingHom.ker (eval z))).2 (fun P hP => hP.2 z hz) (homogeneousComponent_mem_of_mem
        (Ideal.homogeneous_span _ _ fun P hP => hP.1) (hu l) _)
    have part (b) : homogeneousComponent (r + 1) (q l b * p b) = homogeneousComponent r (q l b) * p b := by
      rw [← decomposition.decompose'_apply, ← decomposition.decompose'_apply]
      exact DirectSum.coe_decompose_mul_add_of_right_mem (homogeneousSubmodule ι L) (hp b)
    have e := congrArg (fun P => eval z (homogeneousComponent (r + 1) P)) (sum l)
    simp only [← hq, map_add, map_sum, part, zero, zero_add, map_mul,
      homogeneousComponent_eq_self (isHomogeneous_X_pow l (r + 1)), map_pow, eval_X] at e
    exact e
  rw [value] at key
  push_cast at key
  linarith

variable {K L β : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {g k N m : ℕ}

private theorem compact_span_of_eigenfunctions {Ω : Matrix (Fin g) (Fin g) ℂ} {M q : ℕ} {ι : Type} {ψ : ι → V (Fin g) → ℂ}
    {f : (Fin g → ℂ) → β → ℂ} (sym_implies : symmetric_positive_definite_imaginary Ω) (E : theta_structure_matrix_quadratic_forms f (lattice_from_period_matrix_abelian_variety_classification Ω)) (M₀ : M ≠ 0) (h : ∀ l, periodic_eigenform_structure M Ω q (ψ l)) :
    ∃ C, IsCompact C ∧ ∀ x, ∃ a ∈ C, ∃ c : ℂ, (ψ · x) = c • (ψ · a) := by
  obtain ⟨R, hR⟩ := sym_implies.lift_equiv_from_images
  obtain ⟨C, hC, cover⟩ := E.compact
  have M₁ : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M₀
  refine ⟨_, (hC.image R.symm.continuous).smul (M : ℝ), fun x => ?_⟩
  obtain ⟨w, hw, l, hl⟩ := cover (R ((M : ℝ)⁻¹ • x))
  have el : R (lattice_span (l ∘ Sum.inl, l ∘ Sum.inr)) = R ((M : ℝ)⁻¹ • x) - w :=
    (congrFun hR _).trans ((lattice_reindexing_linear_maps.finite_cover_structure.matrix_column_identity_galois_lattice_torsion Ω l).trans hl)
  generalize (l ∘ Sum.inl, l ∘ Sum.inr) = v at el
  have ex' : x = (M : ℝ) • R.symm w + (M : ℝ) • lattice_span v := by
    rw [← smul_add, ← smul_inv_smul₀ M₁ x]
    refine congrArg _ (R.injective ?_)
    rw [map_add, el, R.apply_symm_apply, add_sub_cancel]
  refine ⟨_, Set.smul_mem_smul_set ⟨w, hw, rfl⟩, (ex (q * sym ((M : ℝ) • lattice_span v) ((M : ℝ) • R.symm w)))⁻¹,
    (eq_inv_smul_iff₀ (approximation_hypotheses_valuation_definitions.exp_complex_nonzero _)).2 (funext fun j => ?_)⟩
  have := congrFun ((h j).period v) ((M : ℝ) • R.symm w)
  rwa [sqrt_eight_lambda_eta, ← ex', Complex.ofReal_natCast] at this

omit [NumberField K] [NumberField L] in
private theorem section_data_structure.maps_to_zero (Y : section_data_structure K L g k N m) (N₀ : N ≠ 0) (hN : Even N) {y : Fin m → ℂ}
    (hy : ∀ P : MvPolynomial (Fin m) ℂ, (∀ x (t : ℂ), eval (t • (Y.form · x)) P = 0) → eval y P = 0)
    (zero : Y.matrix.map Y.i *ᵥ y = 0) : y = 0 := by
  by_contra y₀
  obtain ⟨R, hR⟩ := Y.symm_implies.lift_equiv_from_images
  have E := module_property_of_basis_function Y.symm_implies hN N₀
  choose f hf e using fun l => (Y.isSection l).c_prime_is_valid
  obtain ⟨F, hF⟩ : ∃ F : (Fin g → ℂ) → Fin m → ℂ, ∀ z l, F z l = f l z := ⟨_, fun _ _ => rfl⟩
  have vec_val_fin_to_nat_valued : Differentiable ℂ F := differentiable_pi.2 (by simpa only [hF] using hf)
  obtain ⟨W, hW⟩ : ∃ W : (Fin m → ℂ) →L[ℂ] (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N → ℂ), ∀ v, W v = Y.factor • Y.matrix.map Y.i *ᵥ v :=
    ⟨(Y.factor • (Y.matrix.map Y.i).mulVecLin).toContinuousLinearMap, fun _ => rfl⟩
  have value (a) : (Y.form · a) = ex (N ^ 2 * (cast_to_complex a.1 ⬝ᵥ affine_transform Y.Ω a)) • F (R a) := funext fun l => by
    simp [e, hF, hR]
  have comp : discrete_gaussian_lattice N Y.Ω = W ∘ F := funext fun z => by
    obtain ⟨a, rfl⟩ := R.surjective z
    refine smul_right_injective _ (approximation_hypotheses_valuation_definitions.exp_complex_nonzero (N ^ 2 * (cast_to_complex a.1 ⬝ᵥ affine_transform Y.Ω a))) ?_
    simp only [Function.comp_apply]
    rw [← map_smul, ← value, hR, ← Y.symm_implies.gaussian_power_formula, hW]
    funext b
    rw [ring_automorphism_lifting.K.to_int_finsupp, ← theta_shift_identity_matrix_quadratic_forms_2 Y.symm_implies, Y.multivariate_polynomial_negative_sum_product]
    rfl
  have ne (z) : W (F z) ≠ 0 := (congrFun comp z).symm.trans_ne (E.ne_zero z)
  have compact : ∃ C, IsCompact C ∧ C ⊆ Set.univ ∧ ∀ z ∈ Set.univ, ∃ w ∈ C, ∃ c : ℂ, F z = c • F w := by
    obtain ⟨C, hC, cover⟩ := compact_span_of_eigenfunctions Y.symm_implies E (mul_ne_zero two_ne_zero Y.ne_zero) Y.isSection
    refine ⟨_, hC.image R.continuous, Set.subset_univ _, fun z _ => ?_⟩
    obtain ⟨x, rfl⟩ := R.surjective z
    obtain ⟨a, ha, c, hc⟩ := cover x
    rw [value, value, ← eq_inv_smul_iff₀ (approximation_hypotheses_valuation_definitions.exp_complex_nonzero _), smul_smul, smul_smul] at hc
    exact ⟨_, ⟨a, ha, rfl⟩, _, hc⟩
  have cone : Cone Set.univ F := ⟨isOpen_univ, isPreconnected_univ,
    analytic_on_nhd_of_differentiable isOpen_univ vec_val_fin_to_nat_valued.differentiableOn, fun z _ o => ne z (by rw [o, map_zero]), compact,
    fun z _ t c ht => E.fderiv_condition z t c (by
      rw [comp, (W.hasFDerivAt.comp z (vec_val_fin_to_nat_valued z).hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply, ht, map_smul,
        Function.comp_apply])⟩
  obtain ⟨z, -, c, rfl⟩ := cone.cone_zero_set_characterization y₀ fun P hP => hy P fun x t => by
    rw [value, smul_smul]
    exact hP (R x) trivial _
  refine ne z ((smul_eq_zero.1 ?_).resolve_left (left_ne_zero_of_smul y₀))
  rw [← map_smul, hW, zero, smul_zero]

theorem existence_of_bounded_height_sequence_holds : existence_of_bounded_height_sequence_matrix_quadratic_forms := by
  intro K _ A σ g k N m X P N₀ pow_k_eq_16 dense
  have hN : Even N := even_iff_two_dvd.2 (.trans (by decide) pow_k_eq_16)
  choose z hz using fun j : ℕ => show ∃ z, X.lift_coefficient_tuple.lifts_to (j • P).additive_spec_hom_left_component z from
    vanishing_ideal_cone_geometry.affine_cover_data_vanishing_ideal_cone_geometry.local_ring_point_factorization_exists ⟨X.lift_coefficient_tuple.1, X.lift_coefficient_tuple.2, X.lift_coefficient_tuple.3, X.lift_coefficient_tuple.4, X.lift_coefficient_tuple.5, X.lift_coefficient_tuple.6, X.lift_coefficient_tuple.7,
      X.lift_coefficient_tuple.8⟩ (j • P).additive_spec_hom_left_component
  obtain ⟨L, _, _, _, _, Y, -, -, -, rfl⟩ := X.galois_extension_construction N₀ (.trans (by decide) pow_k_eq_16) le_rfl dense hz
  obtain ⟨o, -, -, -, hy, -⟩ := Y.main_construction_with_trace N₀ hN
  obtain ⟨η, hη⟩ := o.number_field_element_exists N₀ (.trans (by decide) pow_k_eq_16)
  obtain ⟨C, hC⟩ := log_height_bound_via_matrix Y.i Y.matrix (Set.range fun j => algebraMap K L ∘ Y.z j)
    fun y h zero => Y.maps_to_zero N₀ hN (fun Q hQ => h Q fun _ ⟨j, e⟩ t => by
      obtain ⟨κ, infinite_place_coefficient_data, hκ⟩ := Y.polarization_condition_dual_rational_subgroup j
      have := hQ (j • Y.a) (t * κ⁻¹)
      rwa [hκ, mul_smul, inv_smul_smul₀ infinite_place_coefficient_data, RingHom.coe_comp, Function.comp_assoc, show _ ∘ Y.z j = _ from e] at this)
      zero
  refine ⟨Y.z, hz, η + |C|, fun ε hε => ((hη ε hε).and (Filter.eventually_ge_atTop 1)).mono fun j ⟨bound, hj⟩ => ?_⟩
  have d : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.2 finrank_pos
  have d' : (1 : ℝ) ≤ finrank K L := Nat.one_le_cast.2 finrank_pos
  have is_scalar_tower_map : logHeight (algebraMap K L ∘ Y.z j) = finrank K L * logHeight (Y.z j) := by
    have := number_field_discriminant_height_bounds.height_axiom_structure.log_height_ratio_invariant (algebraMap K L) (Y.z j)
    rw [← finrank_mul_finrank ℚ K L, Nat.cast_mul, div_eq_div_iff (by positivity) d.ne'] at this
    exact mul_right_cancel₀ d.ne' (this.trans (by ring))
  have key := hC _ ⟨j, rfl⟩
  rw [← hy, is_scalar_tower_map] at key
  have j₁ : (1 : ℝ) ≤ j ^ 2 := one_le_pow₀ (Nat.one_le_cast.2 hj)
  nlinarith [le_abs_self C, mul_le_mul_of_nonneg_left j₁ (abs_nonneg C),
    mul_le_mul_of_nonneg_right d' (logHeight_nonneg (Y.z j))]

end matrix_quadratic_forms_2
