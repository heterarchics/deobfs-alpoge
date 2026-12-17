import Mathlib
import Proofs.quadratic_form_bounds_7
import Proofs.symplectic_mobius_action
import Proofs.lie_cone_orbit_closure
import Proofs.lie_ideal_conjugation
import Proofs.symplectic_quadratic_bounds
import Proofs.matrix_coercion_multiplicative

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private theorem action_preserves_set_membership (hL2 : symplectic_action_axiom) (γ : multiplicative_submultiplicative g) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) :
    multiplicative_action_instance γ.1 τ ∈ symm_implies g := by
  obtain ⟨h₁, h₂, -, h₄⟩ := hL2 g
  rw [h₁]
  exact ((h₄ _ (h₂ γ).1).2 τ hτ).1

private theorem group_action_mul_compat_matrix_quadratic_form_bounds (hL2 : symplectic_action_axiom) (δ γ : multiplicative_submultiplicative g) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) :
    multiplicative_action_instance (δ * γ).1 τ = multiplicative_action_instance δ.1 (multiplicative_action_instance γ.1 τ) := by
  obtain ⟨h₁, h₂, -, h₄⟩ := hL2 g
  have hmul : omega_is_good (δ * γ).1 = omega_is_good δ.1 * omega_is_good γ.1 := Matrix.map_mul (f := Int.castRingHom ℚ)
  rw [h₁, h₁, h₁, hmul]
  exact ((h₄ _ (h₂ γ).1).2 τ hτ).2.2 _ (h₂ δ).1

private theorem action_inverse_cancels_orbit_closure_filter (hL2 : symplectic_action_axiom) (δ : multiplicative_submultiplicative g) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) :
    multiplicative_action_instance δ⁻¹.1 (multiplicative_action_instance δ.1 τ) = τ := by
  obtain ⟨h₁, -, h₃, -⟩ := hL2 g
  rw [← group_action_mul_compat_matrix_quadratic_form_bounds hL2 _ _ hτ, inv_mul_cancel, h₁]
  have house_one_le_one_house_function_and_theta_polynomials : omega_is_good (1 : multiplicative_submultiplicative g).1 = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [house_one_le_one_house_function_and_theta_polynomials]
  exact (h₃ τ).1

private theorem Lie_algebra_image_under_action (hL2 : symplectic_action_axiom) (axiom_equivariance_3 : axiom_equivariance) {𝔩 : Lie g} {τ₀ : triplet_structure g} (hN : compatible_tau_lie 𝔩 τ₀)
    (γ : multiplicative_submultiplicative g) : ∃ coset_elem : Lie g, compatible_tau_lie coset_elem (multiplicative_action_instance γ.1 τ₀) ∧ multiplicative_action_instance γ.1 '' shifted_set 𝔩 τ₀ = shifted_set coset_elem (multiplicative_action_instance γ.1 τ₀) := by
  obtain ⟨h₁, h₂, -, -⟩ := hL2 g
  have hα := (h₂ γ).1
  obtain ⟨coset_elem, hC⟩ := (axiom_equivariance_3 g _ hα).1 𝔩
  have h := ((axiom_equivariance_3 g _ hα).2.2 𝔩 coset_elem hC).2.2 τ₀ hN.1
  have hact : multiplicative_action_instance γ.1 = mobius_transform_matrix_quadratic_form_bounds (omega_is_good γ.1) := funext (h₁ γ.1)
  exact ⟨coset_elem, hact ▸ h.1 hN, hact ▸ h.2.2.2.1⟩

private theorem orbit_finiteness_matrix_quadratic_form_bounds (hL2 : symplectic_action_axiom) (h_pair_data : integral_closure_valuation_2) (hW : axiom_finite_level_set) {𝔩 : Lie g} {τ₀ : triplet_structure g}
    (hN : compatible_tau_lie 𝔩 τ₀) (K : Set (triplet_structure g)) (hK : K ⊆ symm_implies g) (hKc : IsCompact K) :
    (orbit_intersect_set (shifted_set 𝔩 τ₀) K).Finite := by
  obtain ⟨c, G, hc, hG⟩ := (h_pair_data g).2.2.2.1 K hK hKc
  have hF := hW g c 𝔩 τ₀ hc hN
  refine (G.finite_toSet.biUnion fun δ _ => hF.image fun Z => multiplicative_action_instance δ⁻¹.1 '' Z).subset ?_
  rintro Z ⟨⟨γ, rfl⟩, κ, h_mem_8, h_kappa_3⟩
  obtain ⟨δ, delta_eq_pderiv, hδ⟩ := hG κ h_kappa_3
  have hcomp : multiplicative_action_instance δ.1 '' (multiplicative_action_instance γ.1 '' shifted_set 𝔩 τ₀) = multiplicative_action_instance (δ * γ).1 '' shifted_set 𝔩 τ₀ := by
    rw [Set.image_image]
    exact Set.image_congr fun τ hτ => (group_action_mul_compat_matrix_quadratic_form_bounds hL2 δ γ hτ.1).symm
  have h_main_bound_2 : multiplicative_action_instance δ.1 '' (multiplicative_action_instance γ.1 '' shifted_set 𝔩 τ₀) ∈ orbit_intersect_set (shifted_set 𝔩 τ₀) {τ | hermite_reduction_conditions c τ} :=
    ⟨⟨δ * γ, hcomp⟩, multiplicative_action_instance δ.1 κ, Set.mem_image_of_mem _ h_mem_8, hδ⟩
  have h_rk_apply : multiplicative_action_instance δ⁻¹.1 '' (multiplicative_action_instance δ.1 '' (multiplicative_action_instance γ.1 '' shifted_set 𝔩 τ₀)) = multiplicative_action_instance γ.1 '' shifted_set 𝔩 τ₀ := by
    rw [Set.image_image]
    conv_rhs => rw [← Set.image_id (multiplicative_action_instance γ.1 '' shifted_set 𝔩 τ₀)]
    refine Set.image_congr ?_
    rintro σ ⟨τ, hτ, rfl⟩
    exact action_inverse_cancels_orbit_closure_filter hL2 δ (action_preserves_set_membership hL2 γ hτ.1)
  exact Set.mem_biUnion (Finset.mem_coe.2 delta_eq_pderiv) ⟨_, h_main_bound_2, h_rk_apply⟩

theorem center_loci_compact_finiteness_and_factorization : axiom_compact_finiteness := by
  have hL2 := helper_lemma
  have galois_gl_finite_fiber_4 := slice_set_lattice_properties_result
  have axiom_equivariance_3 := symplectic_group_preserves_slices
  have h_pair_data := main_finiteness_implies_coordinate_dependence_bound
  have hW := main_result_finite_level_set
  intro g 𝔩 τ₀ hN
  refine ⟨orbit_finiteness_matrix_quadratic_form_bounds hL2 h_pair_data hW hN, fun Γ => ?_⟩
  have weighted_monomial_function : ∀ (O K : Set (triplet_structure g)), IsCompact K → K ⊆ symm_implies g → O ∩ symm_implies g ⊆ K →
      ∃ 𝒳 : Set (Set (triplet_structure g)), 𝒳.Finite ∧ (∀ Z ∈ 𝒳, ∃ γ ∈ Γ, Z = multiplicative_action_instance γ.1 '' shifted_set 𝔩 τ₀) ∧
        O ∩ jet_universe_contains_special_set Γ (shifted_set 𝔩 τ₀) ⊆ ⋃₀ 𝒳 := by
    intro O K hKc hKs h_open_cover
    refine ⟨{Z ∈ orbit_intersect_set (shifted_set 𝔩 τ₀) K | ∃ γ ∈ Γ, Z = multiplicative_action_instance γ.1 '' shifted_set 𝔩 τ₀},
      (orbit_finiteness_matrix_quadratic_form_bounds hL2 h_pair_data hW hN K hKs hKc).subset fun Z one_point_weighted_sum_probabilistic_independence_bounds => one_point_weighted_sum_probabilistic_independence_bounds.1, fun Z one_point_weighted_sum_probabilistic_independence_bounds => one_point_weighted_sum_probabilistic_independence_bounds.2, ?_⟩
    rintro σ ⟨h_sigma_2, γ, hγ, τ, hτ, rfl⟩
    have hs : multiplicative_action_instance γ.1 τ ∈ symm_implies g := action_preserves_set_membership hL2 γ hτ.1
    exact ⟨multiplicative_action_instance γ.1 '' shifted_set 𝔩 τ₀, ⟨⟨⟨γ, rfl⟩, multiplicative_action_instance γ.1 τ, Set.mem_image_of_mem _ hτ, h_open_cover ⟨h_sigma_2, hs⟩⟩,
      γ, hγ, rfl⟩, Set.mem_image_of_mem _ hτ⟩
  refine ⟨fun τ hτ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation => ?_, fun coset_elem τ' hN' hsub => ?_⟩
  · obtain ⟨O, K, hO, h_k_bound_5, hKc, hKs, h_open_cover⟩ := (h_pair_data g).2.2.2.2 τ hτ
    obtain ⟨𝒳, h_coset_not_subset, one_point_weighted_sum_probabilistic_independence_bounds, hcov⟩ := weighted_monomial_function O K hKc hKs h_open_cover
    have h_psi_prop_3 : τ ∈ closure (⋃₀ 𝒳) := closure_mono hcov (hO.inter_closure ⟨h_k_bound_5, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation⟩)
    rw [h_coset_not_subset.closure_sUnion, Set.mem_iUnion₂] at h_psi_prop_3
    obtain ⟨Z, h_cover_exists_3, obtained_fourth⟩ := h_psi_prop_3
    obtain ⟨γ, hγ, rfl⟩ := one_point_weighted_sum_probabilistic_independence_bounds Z h_cover_exists_3
    obtain ⟨h_lie_image, big_ineq_result, heq⟩ := Lie_algebra_image_under_action hL2 axiom_equivariance_3 hN γ
    rw [heq] at obtained_fourth
    have hmem := (galois_gl_finite_fiber_4 g h_lie_image _ big_ineq_result).2.2.1 τ hτ obtained_fourth
    rw [← heq] at hmem
    obtain ⟨τ'', h_in_image, rfl⟩ := hmem
    exact ⟨γ, hγ, τ'', h_in_image, rfl⟩
  · obtain ⟨O, K, hO, h_k_bound_5, hKc, hKs, h_open_cover⟩ := (h_pair_data g).2.2.2.2 τ' hN'.1
    obtain ⟨𝒳, h_coset_not_subset, one_point_weighted_sum_probabilistic_independence_bounds, hcov⟩ := weighted_monomial_function O K hKc hKs h_open_cover
    have hws : ∀ Z ∈ 𝒳, ∃ h_lie_image τ'', compatible_tau_lie h_lie_image τ'' ∧ Z = shifted_set h_lie_image τ'' := by
      intro Z h_cover_exists_3
      obtain ⟨γ, -, rfl⟩ := one_point_weighted_sum_probabilistic_independence_bounds Z h_cover_exists_3
      obtain ⟨h_lie_image, big_ineq_result, heq⟩ := Lie_algebra_image_under_action hL2 axiom_equivariance_3 hN γ
      exact ⟨h_lie_image, _, big_ineq_result, heq⟩
    obtain ⟨Z, h_cover_exists_3, h_third_component_9⟩ := (galois_gl_finite_fiber_4 g coset_elem τ' hN').2.2.2.2 O 𝒳 hO h_k_bound_5 h_coset_not_subset hws
      fun σ hσ => hcov ⟨hσ.1, hsub hσ.2⟩
    obtain ⟨γ, hγ, rfl⟩ := one_point_weighted_sum_probabilistic_independence_bounds Z h_cover_exists_3
    exact ⟨γ, hγ, h_third_component_9⟩

end matrix_quadratic_form_bounds
