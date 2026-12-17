import Proofs.message_encoding_function
import Proofs.lattice_basis_function
import Proofs.cone_nonvanishing_poly
import Proofs.lattice_norm_geometry

namespace matrix_quadratic_forms_2.height_approximation_main.surjectivity_of_witness_map

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry galois_stabilizer_spec

variable {K : field_structure_def} {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {m g k : ℕ} {c : affine_cover_data_matrix_quadratic_forms A.X (Fin m)}
  {u : (Fin g → ℂ) →+ valuation_ring_structure A (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))}

theorem periodic_multivariate_polynomial_vanishing (Z : abelian_cover_data c u k)
    (period : ∀ l, Z.cover l = 0 → ∀ a, encoding_function Z (a + l) = ex (256 * sym a l) • encoding_function Z a)
    (c_prime_is_valid : ∀ i, structure_differentiable_at_zero Z.Ω 256 fun a => encoding_function Z a i) (ne : ∀ a, (fun p => encoding_function Z a (.inl p)) ≠ 0)
    {v : message_space_type g m → ℂ} (ratio_le_sum_cross : v ≠ 0)
    (h : ∀ P : MvPolynomial (message_space_type g m) ℂ, (∀ a (c : ℂ), MvPolynomial.eval (c • encoding_function Z a) P = 0) →
      MvPolynomial.eval v P = 0) :
    ∃ (a : V (Fin g)) (c : ℂ), v = c • encoding_function Z a := by
  classical
  obtain ⟨R, hR⟩ := Z.symm_implies.lift_equiv_from_images
  choose f hf e using c_prime_is_valid
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (Fin g → ℂ) → message_space_type g m → ℂ, ∀ z i, ψ z i = f i z := ⟨_, fun _ _ => rfl⟩
  have h_pderiv_analytic : Differentiable ℂ ψ := differentiable_pi.2 fun i => by
    simpa only [hψ] using hf i
  have value (a : V (Fin g)) :
      encoding_function Z a = ex (((256 : ℝ) : ℂ) * (cast_to_complex a.1 ⬝ᵥ affine_transform Z.Ω a)) • ψ (R a) := funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, hψ, hR]
    exact e i a
  have theta (z : Fin g → ℂ) (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 4) : ψ z (.inr b) = discrete_gaussian_lattice 4 Z.Ω ((4 : ℂ) • z) b := by
    obtain ⟨a, rfl⟩ := R.surjective z
    have h2 : to_int_finsupp 4 Z.Ω (4 • a) =
        ex (((256 : ℝ) : ℂ) * (cast_to_complex a.1 ⬝ᵥ affine_transform Z.Ω a)) • discrete_gaussian_lattice 4 Z.Ω ((4 : ℂ) • affine_transform Z.Ω a) := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, Z.symm_implies.gaussian_power_formula, Prod.smul_fst, real_to_complex_smul, omega_form_smul]
      congr 2
      · simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
        push_cast
        ring
    have h1 := congrFun (value a) (.inr b)
    rw [Pi.smul_apply, smul_eq_mul, encoding_function, Sum.elim_inr, h2, Pi.smul_apply, smul_eq_mul] at h1
    rw [← hR] at h1
    exact (mul_left_cancel₀ (complex_exp_ne_zero_complex_exponential_fundamentals _) h1).symm
  have ne' (z : Fin g → ℂ) : ψ z ≠ 0 := by
    obtain ⟨a, rfl⟩ := R.surjective z
    intro h0
    refine ne a (funext fun p => ?_)
    have h1 := congrFun (value a) (.inl p)
    rw [h0, smul_zero] at h1
    exact h1
  obtain ⟨B, hB, cover⟩ := vanishing_ideal_cone_geometry.compact_fundamental_domain_vanishing_ideal_cone_geometry (n := Fin g)
  have k₀ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Z.ne_zero
  have compact : ∃ C, IsCompact C ∧ C ⊆ Set.univ ∧ ∀ z ∈ Set.univ, ∃ w ∈ C, ∃ c : ℂ, ψ z = c • ψ w := by
    refine ⟨(fun x => R ((k : ℝ) • x)) '' B, hB.image (R.continuous.comp (continuous_const_smul _)),
      Set.subset_univ _, fun z _ => ?_⟩
    obtain ⟨a, rfl⟩ := R.surjective z
    obtain ⟨x, hx, l, hl⟩ := cover ((k : ℝ)⁻¹ • a)
    have ha : (k : ℝ) • x + k • lattice_span l = a := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, ← smul_add, ← hl, smul_inv_smul₀ k₀]
    have p := period (k • lattice_span l) (Z.exponent l) ((k : ℝ) • x)
    rw [ha, value, value, smul_smul, ← eq_inv_smul_iff₀ (complex_exp_ne_zero_complex_exponential_fundamentals _), smul_smul] at p
    exact ⟨_, ⟨x, hx, rfl⟩, _, p⟩
  have E := module_property_of_basis_function Z.symm_implies (by decide : Even 4) four_ne_zero
  let π : (message_space_type g m → ℂ) →L[ℂ] (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 4 → ℂ) :=
    ContinuousLinearMap.pi fun b => ContinuousLinearMap.proj (.inr b)
  have comp : (fun z => π (ψ z)) = fun z => discrete_gaussian_lattice 4 Z.Ω ((4 : ℂ) • z) :=
    funext fun z => funext fun b => theta z b
  have injective_linear_preserves_rank (z : Fin g → ℂ) (_ : z ∈ Set.univ) (t : Fin g → ℂ) (c : ℂ) (ht : fderiv ℂ ψ z t = c • ψ z) : t = 0 := by
    have d1 : HasFDerivAt (fun z => discrete_gaussian_lattice 4 Z.Ω ((4 : ℂ) • z))
        ((fderiv ℂ (discrete_gaussian_lattice 4 Z.Ω) ((4 : ℂ) • z)).comp ((4 : ℂ) • ContinuousLinearMap.id ℂ (Fin g → ℂ))) z :=
      (E.differentiable _).hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul (4 : ℂ))
    have d2 : HasFDerivAt (fun z => π (ψ z)) (π.comp (fderiv ℂ ψ z)) z :=
      π.hasFDerivAt.comp z (h_pderiv_analytic z).hasFDerivAt
    rw [comp] at d2
    have d3 := DFunLike.congr_fun (d1.unique d2) t
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, ht, map_smul] at d3
    have h4 := E.fderiv_condition ((4 : ℂ) • z) ((4 : ℂ) • t) c (by
      rw [map_smul, d3]
      exact congrArg (c • ·) (congrFun comp z))
    exact (smul_eq_zero.1 h4).resolve_left (by norm_num)
  have cone : Cone Set.univ ψ := ⟨isOpen_univ, isPreconnected_univ,
    analytic_on_nhd_of_differentiable isOpen_univ h_pderiv_analytic.differentiableOn, fun z _ => ne' z, compact, injective_linear_preserves_rank⟩
  obtain ⟨z, -, c, hc⟩ := cone.cone_zero_set_characterization ratio_le_sum_cross fun P hP => h P fun a c => by
    rw [value, smul_smul]
    exact hP _ trivial _
  obtain ⟨a, rfl⟩ := R.surjective z
  refine ⟨a, c * (ex (((256 : ℝ) : ℂ) * (cast_to_complex a.1 ⬝ᵥ affine_transform Z.Ω a)))⁻¹, ?_⟩
  rw [hc, value, smul_smul, mul_assoc, inv_mul_cancel₀ (complex_exp_ne_zero_complex_exponential_fundamentals _), mul_one]

end matrix_quadratic_forms_2.height_approximation_main.surjectivity_of_witness_map
