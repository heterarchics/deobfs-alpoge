module
public import Proofs.valuation_extension_complex

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main.algebraic_closure_adjoin_properties
open bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds bounded_height_framework_2.gaussian_theta_transformations.Dual bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems NumberField Polynomial IntermediateField
open scoped NNReal ENNReal
variable [Algebra dual_algebraic_closure_Q ℂ] {K L : intermediate_field_Q_abelian_variety_classification} {A : proper_integral_group_scheme K} {W ι : Type} [AddCommGroup W] [Fintype ι] {G δ n : ℕ}

theorem algebraic_independent_element_in_field (𝒞 : abelian_variety_data A L W ι G δ n) {b : W} (hb : 𝒞.p b (𝒞.f none) ≠ 0)
    (hu : AlgebraicIndependent dual_algebraic_closure_Q (image_of_e_as_finset 𝒞.p 𝒞.f b)) (i : ι) : algebraic_over_adjoined (image_of_e_as_finset 𝒞.p 𝒞.f b) (boltzmann_factor 𝒞.p 𝒞.f b i) := by
  obtain ⟨u₀, l, Φ, hE⟩ := 𝒞.equations
  obtain ⟨q_exists, bounded_integral_power_and_root⟩ := hE i
  set u := image_of_e_as_finset 𝒞.p 𝒞.f b
  set F : IntermediateField dual_algebraic_closure_Q ℂ := adjoin dual_algebraic_closure_Q (Set.range u)
  let v : Fin G → F := fun j => ⟨u j, subset_adjoin dual_algebraic_closure_Q _ ⟨j, rfl⟩⟩
  have complex_sign_to_zmod2 : ∀ P : MvPolynomial (Fin G) dual_algebraic_closure_Q,
      MvPolynomial.aeval u P = algebraMap F ℂ (MvPolynomial.aeval v P) := fun P =>
    MvPolynomial.aeval_algebraMap_apply ℂ v P
  have hl : l i ≠ 0 := by
    intro h
    obtain ⟨c, -, hc⟩ := q_exists.leading
    rw [h, map_zero, zero_mul] at hc
    exact 𝒞.ne (Nat.cast_eq_zero.mp hc.symm)
  have hc : MvPolynomial.aeval u (l i) ≠ 0 := fun h =>
    hl (algebraicIndependent_iff_injective_aeval.mp hu (h.trans (map_zero _).symm))
  have hcomp : (algebraMap F ℂ).comp (MvPolynomial.aeval v).toRingHom = (MvPolynomial.aeval u).toRingHom :=
    RingHom.ext fun P => (complex_sign_to_zmod2 P).symm
  have hz : IsIntegral F (MvPolynomial.aeval u (l i) * boltzmann_factor 𝒞.p 𝒞.f b i) := by
    refine ⟨(Φ i).map (MvPolynomial.aeval v).toRingHom, q_exists.monic.map _, ?_⟩
    rw [Polynomial.eval₂_map, hcomp]
    exact bounded_integral_power_and_root b hb
  have hA : MvPolynomial.aeval u (l i) ∈ algebraicClosure F ℂ := by
    rw [complex_sign_to_zmod2]
    exact (algebraicClosure F ℂ).algebraMap_mem _
  have hr : boltzmann_factor 𝒞.p 𝒞.f b i = MvPolynomial.aeval u (l i) * boltzmann_factor 𝒞.p 𝒞.f b i / MvPolynomial.aeval u (l i) :=
    (mul_div_cancel_left₀ _ hc).symm
  change IsAlgebraic F _
  rw [← mem_algebraicClosure_iff, hr]
  exact div_mem (mem_algebraicClosure_iff'.mpr hz) hA

theorem adjoin_ratios_in_field (𝒞 : abelian_variety_data A L W ι G δ n) {b : W} (hb : 𝒞.p b (𝒞.f none) ≠ 0)
    (hu : AlgebraicIndependent dual_algebraic_closure_Q (image_of_e_as_finset 𝒞.p 𝒞.f b)) :
    ∀ y ∈ adjoin dual_algebraic_closure_Q (Set.range fun a : ι × ι => 𝒞.p b a.1 / 𝒞.p b a.2), algebraic_over_adjoined (image_of_e_as_finset 𝒞.p 𝒞.f b) y := by
  set F : IntermediateField dual_algebraic_closure_Q ℂ := adjoin dual_algebraic_closure_Q (Set.range (image_of_e_as_finset 𝒞.p 𝒞.f b))
  have hle : adjoin dual_algebraic_closure_Q (Set.range fun a : ι × ι => 𝒞.p b a.1 / 𝒞.p b a.2) ≤
      (algebraicClosure F ℂ).restrictScalars dual_algebraic_closure_Q := by
    rw [adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    simp only [SetLike.mem_coe, IntermediateField.mem_restrictScalars]
    rw [← div_div_div_cancel_right₀ hb (𝒞.p b a.1) (𝒞.p b a.2)]
    exact div_mem (mem_algebraicClosure_iff.mpr (algebraic_independent_element_in_field 𝒞 hb hu a.1))
      (mem_algebraicClosure_iff.mpr (algebraic_independent_element_in_field 𝒞 hb hu a.2))
  intro y hy
  have h := hle hy
  rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff] at h
  exact h

end bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main.algebraic_closure_adjoin_properties
