import Proofs.scheme_valuation_cover

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Scheme

open Module reduced_basis_valuation IntermediateField NumberField special_subvariety_dynamical_conjectures smooth_proper_integral_curve KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace differential_form_properties

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem kaehler_differential_smul_height_kahler_differential_bounds (m : ℕ) (a : K) (ω : Ω[K⁄F]) :
    smooth_proper_integral_curve.omega_tprod F m (a • ω) = a ^ m • smooth_proper_integral_curve.omega_tprod F m ω := by
  unfold smooth_proper_integral_curve.omega_tprod
  have h := MultilinearMap.map_smul_univ (PiTensorProduct.tprod K (s := fun _ : Fin m => Ω[K⁄F]))
    (fun _ => a) (fun _ => ω)
  simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h

theorem differential_form_integral_preservation (A : Set K) (ω : Ω[K⁄F]) (h : ω ∈ smooth_proper_integral_curve.kaehler_submodule_span_bounded_height_framework F A) :
    smooth_proper_integral_curve.omega_tprod F 1 ω ∈ smooth_proper_integral_curve.submodule_span_differential F 1 A := by
  let L := (PiTensorProduct.subsingletonEquiv (R := K) (s := fun _ : Fin 1 => Ω[K⁄F]) 0).symm
  have hL : ∀ x, L x = smooth_proper_integral_curve.omega_tprod F 1 x := fun x =>
    PiTensorProduct.subsingletonEquiv_symm_apply' (i₀ := (0 : Fin 1)) x
  rw [← hL]
  refine Submodule.span_induction (p := fun x _ => L x ∈ smooth_proper_integral_curve.submodule_span_differential F 1 A)
    ?_ ?_ ?_ ?_ h
  · rintro x ⟨c, hc, u, hu, rfl⟩
    rw [map_smul, hL]
    exact Submodule.subset_span ⟨c, hc, fun _ => u, fun _ => hu, rfl⟩
  · simp
  · intro x y _ _ hx hy
    rw [map_add]
    exact add_mem hx hy
  · intro r x _ hx
    rw [← algebraMap_smul K r x, map_smul, algebraMap_smul]
    exact Submodule.smul_mem _ r hx

end differential_form_properties

theorem differential_form_properties : scheme_prop_i := by
  intro extended_scheme_structure_instance F _ _ C t ht
  obtain ⟨house_one_le_one_house_function_and_theta_polynomials, e, he⟩ := extended_scheme_structure_instance.dedekind_valuation_local_props F C
  have hsep := extended_scheme_structure_instance.separating_polynomial_def F C.field house_one_le_one_house_function_and_theta_polynomials
  have : FiniteDimensional F⟮t⟯ C.field := hsep.1 t ht
  have : CharZero F⟮t⟯ := charZero_of_injective_algebraMap (algebraMap F F⟮t⟯).injective
  have : Algebra.IsAlgebraic F⟮t⟯ C.field := Algebra.IsAlgebraic.of_finite _ _
  have hst : transcendental_separable_field_extension_valuation F t := ⟨ht, inferInstance⟩
  have hb := hsep.2.2 t hst
  let E : C.field ≃ₗ[C.field] Ω[C.field⁄F] :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton C.field _ (D F _ t)) hb
  let d : Derivation F C.field C.field :=
    (E.symm : Ω[C.field⁄F] →ₗ[C.field] C.field).compDer (D F _)
  have hd : ∀ u, d u • D F _ t = D F _ u := fun u => E.apply_symm_apply (D F _ u)
  have h_cone_admissibility : ∀ P : Set C.field → Prop,
      (∀ x : C.X, P (stalk_image_subring x)) ↔
        ∀ W : ValuationSubring C.field, smooth_proper_integral_curve.Over F W → P W := by
    intro P
    constructor
    · intro h W hW
      have h1 := he (e.symm ⟨W, hW⟩)
      rw [e.apply_symm_apply] at h1
      replace h1 := h1.1
      have h2 := h (e.symm ⟨W, hW⟩)
      rw [← h1] at h2
      exact h2
    · intro h x
      have h1 := h (e x).1 (e x).2
      rw [← (he x).1]
      exact h1
  have hloc : ∀ W : ValuationSubring C.field, smooth_proper_integral_curve.Over F W →
      ∃ z ∈ W, d z ≠ 0 ∧ ∀ (m : ℕ) (s : C.field),
      s • omega_tprod F m (D F _ z) ∈ submodule_span_differential F m (W : Set C.field) ↔ s ∈ W := by
    intro W hW
    obtain ⟨⟨hA, hB, hcov⟩, -⟩ := extended_scheme_structure_instance.standard F C.field house_one_le_one_house_function_and_theta_polynomials t ht
    have key : ∀ A : Subalgebra F C.field, dedekind_fraction_ring_structure A → (A : Set C.field) ⊆ W →
        ∃ z ∈ W, d z ≠ 0 ∧ ∀ (m : ℕ) (s : C.field),
          s • omega_tprod F m (D F _ z) ∈ submodule_span_differential F m (W : Set C.field) ↔ s ∈ W := by
      intro A hA' h_w_bound_2
      obtain ⟨z, h_z_in_analytic, hzs, hz⟩ := extended_scheme_structure_instance.subring_membership_2 F C.field house_one_le_one_house_function_and_theta_polynomials A W hA' h_w_bound_2
      refine ⟨z, h_w_bound_2 h_z_in_analytic, ?_, hz⟩
      intro h0
      have norm_nonneg_z : D F _ z = 0 := by rw [← hd z, h0, zero_smul]
      have hbz := (hsep.2.2 z hzs).1
      have : (1 : C.field) = 0 := hbz (by simp [norm_nonneg_z])
      exact one_ne_zero this
    rcases hcov W hW with h | h
    · exact key _ hA h
    · exact key _ hB h
  have intertwining_structured_decomposition_partition_3 : ∀ W : ValuationSubring C.field, smooth_proper_integral_curve.Over F W → ∀ (m : ℕ) (φ : C.field),
      φ • omega_tprod F m (D F _ t) ∈ submodule_span_differential F m (W : Set C.field) ↔
        ∃ z ∈ W, ∃ c ∈ W, φ = c * d z ^ m := by
    intro W hW m φ
    constructor
    · intro h
      obtain ⟨z, h_witness_141, det_nonzero_2, hiff⟩ := hloc W hW
      have hm : d z ^ m ≠ 0 := pow_ne_zero _ det_nonzero_2
      have heq : φ • omega_tprod F m (D F _ t) = (φ / d z ^ m) • omega_tprod F m (D F _ z) := by
        rw [← hd z, differential_form_properties.kaehler_differential_smul_height_kahler_differential_bounds, smul_smul, div_mul_cancel₀ _ hm]
      rw [heq] at h
      exact ⟨z, h_witness_141, φ / d z ^ m, (hiff m _).1 h, (div_mul_cancel₀ _ hm).symm⟩
    · rintro ⟨z, hz, c, hc, rfl⟩
      rw [mul_smul, ← differential_form_properties.kaehler_differential_smul_height_kahler_differential_bounds, hd z]
      exact Submodule.subset_span ⟨c, hc, fun _ => z, fun _ => hz, rfl⟩
  have hinj : ∀ m : ℕ, Function.Injective fun s : C.field => s • omega_tprod F m (D F _ t) :=
    fun m => (extended_scheme_structure_instance.powers F C.field house_one_le_one_house_function_and_theta_polynomials t m hst).1.1
  refine ⟨d, ?_, fun u => (hd u).symm, ?_, ?_, ?_⟩
  · apply hb.1
    show d t • D F _ t = (1 : C.field) • D F _ t
    rw [hd t, one_smul]
  · intro m φ
    simp only [smooth_proper_integral_curve.submodule_infimum_outside_set, Submodule.mem_iInf, Set.mem_empty_iff_false,
      not_false_eq_true, forall_const]
    rw [h_cone_admissibility (fun A => φ • omega_tprod F m (D F _ t) ∈ submodule_span_differential F m A)]
    exact forall₂_congr fun W hW => intertwining_structured_decomposition_partition_3 W hW m φ
  · intro φ
    simp only [smooth_proper_integral_curve.triple_from_pair, Submodule.mem_iInf]
    rw [h_cone_admissibility (fun A => φ • D F _ t ∈ kaehler_submodule_span_bounded_height_framework F A)]
    refine forall₂_congr fun W hW => ⟨fun h => ?_, ?_⟩
    · have h1 := differential_form_properties.differential_form_integral_preservation _ _ h
      rw [differential_form_properties.kaehler_differential_smul_height_kahler_differential_bounds, pow_one] at h1
      exact (intertwining_structured_decomposition_partition_3 W hW 1 φ).1 h1
    · rintro ⟨z, hz, c, hc, rfl⟩
      rw [pow_one, mul_smul, hd z]
      exact Submodule.subset_span ⟨c, hc, z, hz, rfl⟩
  · intro m φ v nonvanishing_log_representation W hW
    obtain ⟨c, hc, u, hu⟩ := nonvanishing_log_representation W hW
    refine ⟨c, hc, u, ?_⟩
    rw [← hd u, smul_smul, differential_form_properties.kaehler_differential_smul_height_kahler_differential_bounds, smul_smul] at hu
    rw [hinj m hu, div_eq_mul_inv, mul_comm (d u)]

end bounded_height_framework.scheme_height_bounds.Scheme
