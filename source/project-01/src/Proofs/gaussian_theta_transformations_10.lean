module
public import Proofs.localized_ring_degree_bounds
public import Proofs.residue_integral_transform

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

open bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3

def automorphism_data_structure.compose_gaussian_theta_transformations {M : ℕ} (Γ Γ' : automorphism_data_structure g M) : automorphism_data_structure g M :=
  have hact : ∀ τ, symmetric_positive_definite_complex_matrix τ → symmetric_positive_definite_complex_matrix (Γ'.act τ) := fun τ hτ => by
    obtain ⟨y, hy, -⟩ := extend_invertible_matrix hτ 1
    rw [← hy, ← Γ'.matrix_commutes y]
    exact Γ'.mapsTo y.2
  { map := Γ.map ∘ Γ'.map
    contDiffOn := Γ.contDiffOn.comp Γ'.contDiffOn Γ'.mapsTo
    mapsTo := Γ.mapsTo.comp Γ'.mapsTo
    surjOn := Γ.surjOn.comp Γ'.surjOn
    act := Γ.act ∘ Γ'.act
    factor τ := Γ'.factor τ * Γ.factor (Γ'.act τ)
    matrix_commutes := fun x => by
      rw [Function.comp_apply, Γ.matrix_commutes ⟨Γ'.map x.1, Γ'.mapsTo x.2⟩, Γ'.matrix_commutes x,
        Function.comp_apply]
    map_none := fun x => by
      have h := Γ.map_none ⟨Γ'.map x.1, Γ'.mapsTo x.2⟩
      dsimp only at h
      rw [Function.comp_apply, h, Γ'.map_none x, Γ'.matrix_commutes x, mul_assoc]
    scalar_nonzero_from_nonzero_component := fun τ hτ => mul_ne_zero (Γ'.scalar_nonzero_from_nonzero_component τ hτ) (Γ.scalar_nonzero_from_nonzero_component _ (hact τ hτ))
    perm := Γ'.perm.trans Γ.perm
    rank_kernel_perm := Γ'.rank_kernel_perm.trans Γ.rank_kernel_perm
    exponent a := Γ'.exponent a + Γ.exponent (Γ'.perm a)
    n_degree := Γ'.n_degree + Γ.n_degree
    degree_3 := Γ'.degree_3 + Γ.degree_3
    perm_preserves_quadrant := fun a s h => Γ.perm_preserves_quadrant _ _ (Γ'.perm_preserves_quadrant a s h)
    perm_preserves_parity := fun a b h => Γ.perm_preserves_parity _ _ (Γ'.perm_preserves_parity a b h)
    gaussian_sum_scaling := fun τ hτ a => by
      rw [Γ'.gaussian_sum_scaling τ hτ a, Γ.gaussian_sum_scaling _ (hact τ hτ), Equiv.trans_apply,
        Function.comp_apply, pow_add]
      ring
    determinant_factorization_via_embedding := fun τ hτ E => by
      rw [Γ'.determinant_factorization_via_embedding τ hτ E, Γ.determinant_factorization_via_embedding _ (hact τ hτ), Function.comp_apply,
        Finset.sum_add_distrib]
      have hp : Γ.perm ∘ Γ'.perm ∘ E = (Γ'.perm.trans Γ.perm) ∘ E := rfl
      have hs : ∑ i, Γ.exponent ((Γ'.perm ∘ E) i) = ∑ i, Γ.exponent (Γ'.perm (E i)) := rfl
      rw [hp, hs, pow_add, pow_add, pow_add, mul_pow]
      ring
    det_fderiv_eq := fun x => by
      have h := fderiv_comp x.1
        ((Γ.contDiffOn.contDiffAt ((invertible_matrix_opens g).isOpen.mem_nhds (Γ'.mapsTo x.2))).differentiableAt (by simp))
        ((Γ'.contDiffOn.contDiffAt ((invertible_matrix_opens g).isOpen.mem_nhds x.2)).differentiableAt (by simp))
      rw [h, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, Γ'.det_fderiv_eq x,
        Γ.det_fderiv_eq ⟨Γ'.map x.1, Γ'.mapsTo x.2⟩, Γ'.matrix_commutes x, pow_add, mul_pow]
      ring }

theorem automorphism_data_structure.action_composition_law_gaussian_theta_transformations_3 {M : ℕ} (Γ Γ' : automorphism_data_structure g M) (F : localized_ring_gaussian_theta_transformations g) :
    (Γ.compose_gaussian_theta_transformations Γ').comap_alg_hom F = Γ'.comap_alg_hom (Γ.comap_alg_hom F) :=
  rfl

private theorem weight_nonzero_gaussian_theta_transformations_3 (M : ℕ) : root_of_unity_exponential M ≠ 0 := exp_ne_zero _

theorem automorphism_data_structure.action_injective {M : ℕ} (Γ : automorphism_data_structure g M) : Function.Injective Γ.comap_alg_hom := by
  refine (injective_iff_map_eq_zero Γ.comap_alg_hom).2 fun G hG => ?_
  obtain ⟨t, ht⟩ := positive_definite_set_nonempty (g := g)
  let x : invertible_matrix_opens g := ⟨fun o => o.elim 0 t, ht⟩
  have hd : (fderiv ℂ Γ.map x.1).det ≠ 0 := by
    change LinearMap.det (fderiv ℂ Γ.map x.1 : (extended_domain_as_option g → ℂ) →ₗ[ℂ] extended_domain_as_option g → ℂ) ≠ 0
    rw [Γ.det_fderiv_eq x]
    exact mul_ne_zero (pow_ne_zero _ (weight_nonzero_gaussian_theta_transformations_3 M)) (pow_ne_zero _ (Γ.scalar_nonzero_from_nonzero_component _ x.2))
  have hs : HasStrictFDerivAt Γ.map
      ((fderiv ℂ Γ.map x.1).toContinuousLinearEquivOfDetNeZero hd : _ →L[ℂ] _) x.1 := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact (Γ.contDiffOn.contDiffAt ((invertible_matrix_opens g).isOpen.mem_nhds x.2)).hasStrictFDerivAt (by simp)
  have hn := hs.map_nhds_eq_of_equiv
  have hz : ∀ᶠ y in nhds x.1, smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension G (Γ.map y) = 0 := by
    filter_upwards [(invertible_matrix_opens g).isOpen.mem_nhds x.2] with y hy
    rw [smooth_function_subalgebra_ring_localization_derivation.extend_coe_x G ⟨Γ.map y, Γ.mapsTo hy⟩]
    exact congrArg (fun H : localized_ring_gaussian_theta_transformations g => H.1 ⟨y, hy⟩) hG
  have hz' : ∀ᶠ z in nhds (Γ.map x.1), smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension G z = 0 := by
    rw [← hn]
    exact hz
  refine smooth_function_subalgebra_ring_localization_derivation.vanishing_on_convex_set
    (fun y hy z hz a b ha hb hab => positive_definite_set_is_convex hy hz ha hb hab) G ⟨Γ.map x.1, Γ.mapsTo x.2⟩ ?_
  rw [nhds_subtype_eq_comap, Filter.eventually_comap]
  filter_upwards [hz'] with z hz y hy
  rw [← smooth_function_subalgebra_ring_localization_derivation.extend_coe_x G y, hy]
  exact hz

theorem automorphism_data_structure.preserves_degree_bound {M d : ℕ} (Γ : automorphism_data_structure g M) {F : localized_ring_gaussian_theta_transformations g}
    (hF : is_polynomial_of_degree d F) : is_polynomial_of_degree d (Γ.comap_alg_hom F) := by
  obtain ⟨f, hf⟩ := hF
  refine ⟨fun τ => Γ.factor τ ^ d * f (Γ.act τ), fun x => ?_⟩
  change F.1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩ = _
  have h := hf ⟨Γ.map x.1, Γ.mapsTo x.2⟩
  dsimp only at h
  rw [h, Γ.map_none x, Γ.matrix_commutes x, mul_pow, mul_assoc]

theorem automorphism_data_structure.norm_invariance_under_map {M : ℕ} (Γ : automorphism_data_structure g M) (x : invertible_matrix_opens g) :
    ‖fun a => (theta_series_with_characteristic M a).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩‖ = ‖fun a => (theta_series_with_characteristic M a).1 x‖ := by
  have hr : ‖root_of_unity_exponential M‖ = 1 := by
    have h : 2 * Real.pi * I / (8 * (M : ℂ) ^ 2) = ((2 * Real.pi / (8 * (M : ℝ) ^ 2) : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [root_of_unity_exponential, h, norm_exp_ofReal_mul_I]
  have he : ∀ a, ‖(theta_series_with_characteristic M a).1 x‖ =
      ‖(theta_series_with_characteristic M (Γ.perm a)).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩‖ := fun a => by
    have h := congrArg (fun H : localized_ring_gaussian_theta_transformations g => H.1 x) (Γ.eisenstein_series_perm_formula a)
    change (theta_series_with_characteristic M a).1 x =
      root_of_unity_exponential M ^ Γ.exponent a * (theta_series_with_characteristic M (Γ.perm a)).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩ at h
    rw [h, norm_mul, norm_pow, hr, one_pow, one_mul]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun b => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a => ?_)
  · have hb := he (Γ.perm.symm b)
    rw [Equiv.apply_symm_apply] at hb
    rw [← hb]
    exact norm_le_pi_norm (fun a => (theta_series_with_characteristic M a).1 x) _
  · rw [he a]
    exact norm_le_pi_norm (fun a => (theta_series_with_characteristic M a).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩) _

end bounded_height_framework_2.gaussian_theta_transformations
