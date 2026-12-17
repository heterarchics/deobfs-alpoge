module
public import Proofs.admissible_structure_existence

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data
open descent_data_frobenius_lifting Matrix

namespace polynomial_approximation_vanishing

variable {k E : Type} [Field k] {𝒮 : graded_ring_data k}

theorem exists_polynomial_approximation_polynomial_approximation_vanishing (p : ℕ) [Fact p.Prime] [CharP k p] {T : Type} [CommRing T] [Nontrivial T]
    [Algebra k T] (M : auxiliary_polynomial_system_height_bound_transcendence 𝒮 T) (η : E → Fin 𝒮.dim → M.poly_system_type) : ∃ P₀ P, polynomial_system_existence_admissible_structure_main_existence M p η P₀ P := by
  obtain ⟨_, δ, chosen_elem, ϖ, hδ, hϖ, -⟩ := main_statement lifting_property_formally_smooth_instance frobenius_splitting_identities_instance global_derivations_exist_instance p k 𝒮 T M
  exact ⟨fun l f e => weighted_determinant_sum M p l (η e) (chosen_elem f), fun l f e i => weighted_determinant_sum M p l (η e) (ϖ f i), δ, chosen_elem, ϖ, hδ, hϖ,
    fun _ _ _ => ⟨rfl, fun _ => rfl⟩⟩

theorem linear_independence_from_vanishing (p : ℕ) [Fact p.Prime] [CharP k p] {T : Type} [CommRing T] [Nontrivial T]
    [Algebra k T] (M : auxiliary_polynomial_system_height_bound_transcendence 𝒮 T) (f : 𝒮.Frame) (left_kernel_of_one_minus_eps : IsUnit (M.coord (𝒮.red (𝒮.jacobian f)))) (c₀ : T)
    (c : 𝒮.Coord → T) (h : ∀ δ ϖ, p_derivative_structure p M.polynomial_dual_number_geometry.base 1 δ → M.polynomial_dual_number_geometry.frobenius_splitting_condition p 1 δ ϖ →
      c₀ + ∑ i, c i * δ (algebraMap _ _ (𝒮.frame f i)) = 0) : c₀ = 0 ∧ ∀ i, c i = 0 := by
  have : CharP T p := charP_of_injective_algebraMap' k p
  have : CharP M.Total p := charP_of_injective_algebraMap M.polynomial_dual_number_geometry.injective p
  obtain ⟨_, δ, -, -, hδ, -, -⟩ := main_statement lifting_property_formally_smooth_instance frobenius_splitting_identities_instance global_derivations_exist_instance p k 𝒮 T M
  obtain ⟨hb, valuation_bound_estimate_discriminant_solution_decomposition, hbf, hpf, -⟩ := frobenius_splitting_identities_instance p M.poly_system_type T 𝒮.Coord
    (fun i => algebraMap 𝒮.Base M.poly_system_type (𝒮.frame f i)) _ (M.comm_ring_polynomial_derivative_structure f) M.polynomial_dual_number_geometry.base δ hδ
  obtain ⟨J, hJ'⟩ := left_kernel_of_one_minus_eps
  set ι : T := (↑J⁻¹ : T) ^ p
  have hι : ι * M.polynomial_dual_number_geometry.base (algebraMap 𝒮.Base M.poly_system_type (𝒮.jacobian f)) ^ p = 1 := by
    rw [M.base_eq_coord, ← hJ', ← mul_pow, Units.inv_mul, one_pow]
  have h_decay_condition := hb.fourier_series_smul ι
  rw [hι] at h_decay_condition
  obtain ⟨chosen_elem, h_lattice_polarization⟩ := global_derivations_exist_instance p _ _ _ _ _ _ _ _ M.polynomial_dual_number_geometry 1 _ h_decay_condition
  have h₀ := h _ chosen_elem h_decay_condition h_lattice_polarization
  simp only [hbf, mul_zero, Finset.sum_const_zero, add_zero] at h₀
  refine ⟨h₀, fun j => ?_⟩
  have h_sum_eq_9 := (hb.add (valuation_bound_estimate_discriminant_solution_decomposition j)).fourier_series_smul ι
  rw [add_zero, hι] at h_sum_eq_9
  obtain ⟨ϖ, hϖ⟩ := global_derivations_exist_instance p _ _ _ _ _ _ _ _ M.polynomial_dual_number_geometry 1 _ h_sum_eq_9
  have hj := h _ ϖ h_sum_eq_9 hϖ
  simpa [hbf, hpf, h₀, mul_ite, hι] using hj

end polynomial_approximation_vanishing

open polynomial_approximation_vanishing in
public theorem main_theorem_wrapper_admissible_structure_main_existence : polynomial_approximation_vanishing := by
  intro boolean_component_weight p _ k E Θ _ _ _ _ _ _ 𝒮 𝒜 Λ η _
  show ∃ P₀ P, algebra_has_derivations η p P₀ P
  have : CharP 𝒜.Gen p := charP_of_injective_algebraMap' k p
  obtain ⟨h_poly_approximation, polynomially_bounded_polynomial_bounded_homomorphism, hg⟩ := exists_polynomial_approximation_polynomial_approximation_vanishing p 𝒜.gen η.gen.η
  have hloc : ∀ a, ∃ term_fvllrf valuation_derivation_degree, polynomial_system_existence_admissible_structure_main_existence (𝒜.loc a) p (η.loc a).η term_fvllrf valuation_derivation_degree := fun a =>
    have : Nontrivial (𝒜.Loc a) := (𝒜.res a).map_coeff_addHom.domain_nontrivial
    exists_polynomial_approximation_polynomial_approximation_vanishing p (𝒜.loc a) (η.loc a).η
  choose term_fvllrf valuation_derivation_degree ha using hloc
  have hcmp : ∀ a l f e, (𝒜.res a).map_coeff_addHom (term_fvllrf a l f e) = h_poly_approximation l f e ∧
      ∀ i, (𝒜.res a).map_coeff_addHom (valuation_derivation_degree a l f e i) = polynomially_bounded_polynomial_bounded_homomorphism l f e i := by
    intro a l f e
    have hbase : 𝒜.gen.polynomial_dual_number_geometry.base.comp (𝒜.res a).onBase = (𝒜.res a).map_coeff_addHom.comp (𝒜.loc a).polynomial_dual_number_geometry.base :=
      RingHom.ext (𝒜.res a).tostrong_morphism_of_descent_data.base_map_compat
    have hc := linear_independence_from_vanishing p 𝒜.gen f (𝒜.jacobian_coord_is_unit f)
      ((𝒜.res a).map_coeff_addHom (term_fvllrf a l f e) - h_poly_approximation l f e) (fun i => (𝒜.res a).map_coeff_addHom (valuation_derivation_degree a l f e i) - polynomially_bounded_polynomial_bounded_homomorphism l f e i)
      fun δ h_param_14 hδ h_aux => by
        have h₁ := boolean_component_weight p k E (𝒜.Loc a) 𝒜.Gen 𝒮 (𝒜.loc a) 𝒜.gen (𝒜.res a).tomorphism_of_descent_data (η.loc a).η η.gen.η 1 1 1
          (term_fvllrf a) (valuation_derivation_degree a) (fun b => δ ((𝒜.res a).onBase b)) h_param_14 (ha a) (𝒜.res a).compatible
          (fun e => by simpa only [one_mul] using η.res a e) (hbase ▸ hδ.comp (𝒜.res a).onBase)
          (h_aux.reindex_T (𝒜.res a).tostrong_morphism_of_descent_data) l f e
        have h₂ := boolean_component_weight p k E 𝒜.Gen 𝒜.Gen 𝒮 𝒜.gen 𝒜.gen (geometric_setup_linear_recurrence_and_polynomial_bounds.morphism_of_descent_data.Le_refl _) η.gen.η η.gen.η 1 1 1 h_poly_approximation polynomially_bounded_polynomial_bounded_homomorphism δ h_param_14 hg
          ⟨fun j => by simp [geometric_setup_linear_recurrence_and_polynomial_bounds.morphism_of_descent_data.Le_refl], fun l ω => by rw [geometric_setup_linear_recurrence_and_polynomial_bounds.morphism_of_descent_data.push_identity_descent_data_morphisms_pole_submodules]; simp [geometric_setup_linear_recurrence_and_polynomial_bounds.morphism_of_descent_data.Le_refl]⟩
          (fun e => by simp [geometric_setup_linear_recurrence_and_polynomial_bounds.morphism_of_descent_data.Le_refl]) hδ h_aux.Le_refl l f e
        simp only [(𝒜.res a).base_map_compat_2, (𝒜.res a).coord_map, one_pow, one_mul] at h₁
        simp only [geometric_setup_linear_recurrence_and_polynomial_bounds.morphism_of_descent_data.Le_refl, RingHom.id_apply, one_pow, one_mul] at h₂
        simp only [sub_mul, Finset.sum_sub_distrib]
        linear_combination h₁ - h₂
    exact ⟨sub_eq_zero.1 hc.1, fun i => sub_eq_zero.1 (hc.2 i)⟩
  choose Q₀ prod_monic using fun l f e => 𝒜.nonzero_fibonacci_coefficient (h_poly_approximation l f e) fun a => ⟨_, (hcmp a l f e).1⟩
  choose Q hQ using fun l f e i => 𝒜.nonzero_fibonacci_coefficient (polynomially_bounded_polynomial_bounded_homomorphism l f e i) fun a => ⟨_, (hcmp a l f e).2 i⟩
  refine ⟨Q₀, Q, ?_, fun a => ?_⟩
  · simp only [prod_monic, hQ]
    exact hg
  · have h₀ : ∀ l f e, (𝒜.loc a).coord (Q₀ l f e) = term_fvllrf a l f e := fun l f e =>
      (𝒜.res a).coeff_map_injective (by rw [(𝒜.res a).coord_map, prod_monic, (hcmp a l f e).1])
    have h₁ : ∀ l f e i, (𝒜.loc a).coord (Q l f e i) = valuation_derivation_degree a l f e i := fun l f e i =>
      (𝒜.res a).coeff_map_injective (by rw [(𝒜.res a).coord_map, hQ, (hcmp a l f e).2 i])
    simp only [h₀, h₁]
    exact ha a

end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data
