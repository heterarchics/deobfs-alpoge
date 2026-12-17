import Proofs.factorial_unit_injectivity
import Proofs.bounded_field_degree_2
import Proofs.tower_positive_condition_4
import Proofs.galois_descent_valuation_3
import Proofs.height_jacobson_lift
import Proofs.sieve_level_bounds
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.automorphic_torus_weight
open Matrix filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition filtration_structure_module_map_teichmuller_2.K filtration_structure_module_map_teichmuller_2.X congruence_adic_lifting IsLocalRing
open Lie (is_good_transform)
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound Over)
open algebraic_group_decomposition (G T)
open algebraic_group_decomposition.special_vectors_and_weights (group_map_ring_hom_preserves_membership)
variable {D : data_bundle_almost_complex_lattice_automorphic} {𝒞 : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] {e : p_adic_data_structure D 𝒞 p} {A : Type} [CommRing A] {L L' L'' M : ℕ} {a : partition_data e L} {b : partition_data e L'}
  {c : partition_data e L''} {α β θ : sq_matrix D.n ℚ} {y : vec_2 D.n ℝ} {E E' : symplectic_change_of_basis e} {ξ : a.R →+* e.w.V}
theorem step_4_to_5 (k : sieve_level_predicate (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 4)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) hensel_lift_structure) (aut : algebraic_group_decomposition.integral_lattice_basis_property) : sieve_level_predicate (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 5)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) enhanced_hypothesis_with_factorial_unit := almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.X.sieve_level_predicate.up ( (k.tower_le_prod (sieve_bound_30k (n_dim_2 := fast_growing_bounds_algebraic.Y.tower_10_pow_100 3) (s_t_type := .top) (Q := fun H c _ => minimal_idempotent_structure H c) fun _ _ _ σ =>
  (height_bound_composition aut σ).compose_bounded_search_witness fun _ h => ⟨h.1, fun _ => h.2⟩)).mono fun _ ⟨κ, c, l, u⟩ => ⟨κ, c, factorial_unit_in_local_ring hasDerivAt_product_scaled l (congruence_adic_lifting.twisted_discriminant κ.w_is), u⟩)
namespace enhanced_hypothesis_with_factorial_unit
variable (κ : enhanced_hypothesis_with_factorial_unit e)
include κ
end enhanced_hypothesis_with_factorial_unit
theorem step_4_to_5_with_extra (k : sieve_level_predicate (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 4)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) hensel_lift_structure) (aut : algebraic_group_decomposition.integral_lattice_basis_property) (lb : algebraic_group_decomposition.torus_conjugation_property) (reg : algebraic_group_decomposition.adic_completeness_property) (perturbation_weight : expressible_by_small_shifted_circuit.extension_property_galois_descent_and_valuation_bounds) : step6_diagonalization_property := almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.tower_positive_condition.up ( ((step_4_to_5 k aut).tower_le_prod ((sieve_bound_30k lb).tower_le_prod
    ((sieve_bound_30k reg).tower_le_prod perturbation_weight))).mono fun {D _ p _} e ⟨κ, ⟨_, l₁, lb⟩, ⟨_, l₂, reg⟩, perturbation_weight⟩ M countable_mv_polynomial a ha θ y E l ξ g hg o ⟨pp, fx, fr, dg, sp, one_le_I_one, pm⟩ => by
  obtain ⟨M', -, c, hc, η, g₁, η', g₂, ζ, E', o₁, o₂, rfl, e₂, gamma_bound_to_self_bound⟩ := κ.matrix_image countable_mv_polynomial ha o pp fx
  obtain ⟨_, u₀, infinite_place_coefficient_data⟩ := κ.conditional_select
  have v1 : ∀ i, e.H.wt i ≠ 0 → IsUnit (l i - 1) := fun i h => let ⟨j, z⟩ := exists_zero_weight_index e.hH.1 h; one_le_I_one j z ▸ sp i j (z ▸ h)
  have v2 : ∀ i, e.H.wt i ≠ 0 → IsUnit (e.ι (l i) - 1) := fun i h => by simpa using (v1 i h).map e.ι
  have property_N := bounded_mul_F (over_implies_top_bound o₂) (inv_eq_right_inv g₁.mul_inv ▸ action_inverse_id (over_implies_top_bound o₁))
  obtain ⟨t, ht, k, hk, e₃, e₄⟩ := eigenspace_fixed_point_trivial infinite_place_coefficient_data (factorial_isUnit_map u₀ e.ι) (fun η h u g a k b f => by
    simpa using lb ℂ e.w.V (factorial_invertible_in_subring_bounded κ.leaf_2 l₁ (b_jacobi_identity e) fun w => (e.ι w).2) 1 (one_mem _) η h (fun i z _ => u i z) g a k b f) hg (map_weight_support_and_adic_conditions_3 property_N ζ).1 v2
    (lift_factorization_existence o (by rw [Matrix.mul_assoc, Matrix.mul_assoc, ← κ.of_entries m_divisible_by_three m_divisible_by_three o₁ o₂ gamma_bound_to_self_bound fx e₂ o, ← Matrix.mul_assoc g, dg, ← diagonal_map (map_zero _)]; rfl))
  have fg : ∀ t ∈ T e.H (⊤ : Subring ℂ), strict_weight_vanishing e.H e.μ (t * g) := fun t h => let ⟨_, z⟩ := algebraic_group_decomposition.torus_element_is_diagonal h; relation_mul_limit_integral_valuation (z ▸ diagonal_satisfies_relation _) ((is_unit_iff_eval_eq e.toapprox_condition_A).1
    (frame_scalar_transfer e.toapprox_condition_A (a.fr _ _ _ o).2.1 ((hom_identity_action y).symm ▸ fr) hom_one_x (c := 1) (by rw [one_smul, one_integral_extension_automorphism, Matrix.mul_one])))
  obtain ⟨z, rfl⟩ := perturbation_weight _ c hc ζ (fun j => η' (a.t j) - η (a.t j)) (by
    have h₁ := congrArg ζ.mapMatrix (κ.over_matrix_identity o₁)
    have h₂ := congrArg ζ.mapMatrix (κ.over_matrix_identity o₂)
    simp only [map_mul, RingHom.mapMatrix_apply, Matrix.map_map, ← RingHom.coe_comp, e₂] at h₁ h₂
    have h := congrArg det (congrArg₂ (· - ·) h₂ h₁)
    simp only [← sub_mul, ← mul_sub, det_mul, transpose_map, ← transpose_sub, det_transpose] at h
    have u₁ := c.global_lift_condition.map ζ
    rw [RingHom.map_det] at u₁
    have u := (u₁.mul (submatrix_determinant_unit enhanced_hypothesis_with_factorial_unit.low_map_injective (fun c => (abs_le.1 (wt_mu_dot_product_bound e.toapprox_condition_A c)).1) enhanced_hypothesis_with_factorial_unit.lw_from_8
      (g' := g₂.1.map ζ) (fun i j h => Subtype.ext ((congrFun₂ e₃ i j).trans (fg t ht i j h))) (quotient_ker_map_first (over_implies_mu_bound o₁) ζ)
      (((κ.H_satisfies_conditions e.ι).1.G_is_in_domain hk).1.mul (g₁.isUnit.map ζ.mapMatrix)) v2 (by
        rw [← mul_assoc, e₄, mul_assoc, ← Matrix.map_mul, Units.inv_mul_cancel_right])))
    rw [RingHom.map_det]
    convert isUnit_of_mul_isUnit_left (h.symm ▸ u :) using 2
    ext; simp) fun j => ⟨0, by rw [map_zero, map_sub, ← RingHom.comp_apply, e₂, RingHom.comp_apply, sub_self]⟩
  obtain ⟨ρ, r⟩ := κ.t_pow_r_eq
  have := κ.w_is.2
  obtain ⟨formal_derivative_coeffwise, ε, hε, s, hs, e₅⟩ := diagonal_conjugation_factorization_automorphic_torus_weight_3 infinite_place_coefficient_data u₀ κ.max_bound_bounded_arithmetic_instances_3_2 (local_inclusion_map_is_injective_graded_algebra_evaluation_complex e.toLoc) r (fun t h u => (reg _ _ (factorial_invertible_in_subring_bounded κ.leaf_2 l₂ (.id _) fun _ => trivial)).1 t h
    fun i z _ => u i z) (map_weight_support_and_adic_conditions_3 property_N z).1 v1 sp hk ((congrArg (· * k) (diagonal_map (map_zero _))).trans e₄)
  have subspace_family_trivial : s.map e.w.V.subtype * t ∈ T e.H ⊤ := mul_mem (tor (κ.H_satisfies_conditions (b_jacobi_identity e)).2 (invertibility_preserved_under_map ((κ.H_satisfies_conditions e.ι).1.G_is_in_domain (Λ := ⊤) (algebraic_group_decomposition.torus_in_group_G hs)) _) (by
    obtain ⟨_, rfl⟩ := algebraic_group_decomposition.torus_element_is_diagonal hs
    rw [diagonal_map (map_zero _)]; exact diagonal_nonzero_weight_equal)) ht
  have e₆ : matrix_to_complex e ε = s.map e.w.V.subtype * t * g := by rw [mul_assoc, ← e₃, ← Matrix.map_mul, ← e₅]; rfl
  have h_box_projection : strict_weight_vanishing e.H e.μ ε := fun i j h => ring_hom_to_complex_injective (((congrFun₂ e₆ i j).trans (fg _ subspace_family_trivial i j h)).trans (map_zero _).symm)
  refine ⟨z.comp η, ε, _, subspace_family_trivial, rfl, κ.group_element_satisfies_property hε, h_box_projection, e₆, fun P hP => ?_⟩
  obtain ⟨d, cd, hθ⟩ := pp
  obtain ⟨Q, hQ⟩ := κ.exists_for_ring_hom hc κ.w_is κ.lift_p_exists z
  have cm := isometry_composition (isometry_inverse (unit_mul_inv_right z) (κ.via_composition hc κ.w_is κ.lift_p_exists ha cd (norm_one_is_unit hθ.1) o₁ hQ hP))
    (κ.via_composition hc κ.w_is κ.lift_p_exists ha cd hθ o₂ hQ ((ring_hom_extensionality e₂ : z.comp η' = z.comp η) ▸ hP))
  have e₇ : ε * (g₂.1.map z * g₁⁻¹.1.map z) = diagonal l * ε := Matrix.map_injective (local_inclusion_map_is_injective_graded_algebra_evaluation_complex e.toLoc) (by
    obtain ⟨_, rfl⟩ := algebraic_group_decomposition.torus_element_is_diagonal hs
    simp only [← Matrix.map_mul (f := z), Matrix.map_mul (f := e.ι), e₅, diagonal_map (map_zero e.ι)]
    rw [← mul_assoc, commute_diagonal, mul_assoc, mul_assoc, e₄]; rfl)
  obtain ⟨g₀, a₀, rfl⟩ := κ.implies_group_congruence_and_maximal_ideal_3 ha κ.w_is κ.lift_p_exists hP
  have weight_condition_lattice := group_G_member_satisfies_weight_condition_and_lattice_diff κ.eqv_scaling hε
  have γ := κ.h_mu_property κ.w_is
  have sq := γ.commute_with_element (p := p) (quotient_ker_map_first h_box_projection e.sigma_on_W)
  have c₁ : commutes_with_all_tovs e.sigma_on_W (weight_condition_commute_frobenius p e.H e.μ _ * g₀) (weight_condition_commute_frobenius p e.H e.μ _ * (coprimality_of_Z_up p e.H e.μ (ε.map e.sigma_on_W) * g₀ * ε⁻¹)) ε := by
    rw [commutes_with_all_tovs, mul_assoc, nonsing_inv_mul_cancel_right _ _ (bounded_det_F weight_condition_lattice), ← mul_assoc, ← sq, mul_assoc]
  have epsilon_closure_mem := bounded_mul_F (bounded_mul_F (γ.regular_p_transfer_right_factor κ.w_is.1 (map_weight_support_and_adic_conditions_3 weight_condition_lattice _) sq) a₀) (action_inverse_id weight_condition_lattice)
  generalize coprimality_of_Z_up p e.H e.μ _ * g₀ * ε⁻¹ = u at c₁ epsilon_closure_mem
  have e₈ : diagonal (e.sigma_on_W ∘ l) * u = u * diagonal l := regular_element_cancellation_weight_support_and_adic_conditions (H := e.H) (μ := e.μ) κ.w_is.1 (weight_condition_lattice.1.1.mul_right_cancel (by
    have := isometry_composition cm c₁
    rw [e₇, commutes_with_all_tovs, Matrix.map_mul, mul_assoc _ _ (_ * g₀), ← c₁, diagonal_map (map_zero _)] at this
    rw [← mul_assoc, weight_condition_commute_frobenius, commute_diagonal, ← weight_condition_commute_frobenius, ← mul_assoc, mul_assoc _ _ ε, mul_assoc _ _ ε, this]
    simp only [mul_assoc]; rfl))
  refine ⟨u, ⟨epsilon_closure_mem.1, fun i j h => membership_characterization_root_group_frobenius.2 ?_⟩, c₁, e₈⟩
  obtain ⟨j', s₁, s₂⟩ := pm i
  have : e.H.wt j' = e.H.wt j := by_contra fun f => (sp _ _ f).ne_zero (sub_eq_zero.2 (mul_left_cancel₀ h (by
    simpa [s₁, mul_comm] using congrFun₂ e₈ i j)))
  have h₁ := e.hH.2.2 i
  rw [s₂, ← e.hH.2.2, this] at h₁
  rw [sub_dotProduct]; omega)
end almost_complex_lattice_automorphic.pade_approximation_main.automorphic_torus_weight
