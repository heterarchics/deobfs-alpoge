import Proofs.hensel_lift_positivity
import Proofs.bounded_field_degree_2
import Proofs.sato_tate_lift
import Proofs.eigenvalue_torsion_height
import Proofs.hensel_lift_transcendence
import Proofs.p_adic_condition_levels
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.data_structure_height_bounds_and_theta_series_approximation
open Matrix almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.modulus_exponent_shifted almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.K Filter
open almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.A hiding power_bounds
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound)
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {n p d : ℕ} {α : sq_matrix D.n ℚ}
section
variable [Fact p.Prime] {e : p_adic_data_structure D C p} {P : triplet_structure e} {b : sq_matrix e.s.N e.K} {γ : sq_matrix D.n (contraction_like_map p)}
end
variable (ty : hensel_lift_step2) (nat : hensel_lift_step1) (gl_int_to_matrix_R : matrix_factorization_step2) (fb : teichmuller_lift_step2) (property_N : algebraic_group_decomposition.integral_lattice_basis_property) (leaf_2 : loc_global_hypotheses) (red : filtration_structure_module_map_teichmuller_2.equivalence_relation_and_approximation)
include ty nat gl_int_to_matrix_R fb property_N leaf_2 red in
theorem diophantine_approximation_eigenvalue_kernel (scaling_property_j : prime_coprime_eigenvalue_property) (property_downward : condition_level_10_p_adic_valuation_galois_2) (rat : galois_module_property) (pos : solution_uniqueness_and_transfer) : eigenvalue_kernel_equivalence := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := hensel_lift_consequence_under_seven_hypotheses ty nat gl_int_to_matrix_R fb property_N leaf_2 red D C g s
  obtain ⟨c, cp, h2⟩ := property_downward D C g s
  obtain ⟨abs_le_one_cases, -, h3⟩ := rat D C g s
  obtain ⟨main_result_step_three, -, h4⟩ := pos D C g s
  refine ⟨c1 + c + abs_le_one_cases + main_result_step_three, by omega, fun p _ e q l P b γ η j t bs pp hd fx a => ?_⟩
  have E := h1 p e q (by omega)
  obtain ⟨-, r1, r2⟩ := h3 p e q (by omega) P b γ bs
  have f := ((h4 p e q (by omega)).2.2 P 1 (unit_energy_and_degree_three E bs).1).1 _ _ _ _ (unit_energy_and_degree_three E bs).2
  rw [inv_one, Matrix.one_mul, frame_at_zero_iff] at f
  obtain ⟨θ, N, cN, hk, adj, ker⟩ := scaling_property_j D p hasDerivAt_product_scaled P.y f.1 t hd
  have gi := map_pow_eq_pow_p_adic_valuation_galois_2_3 (p := p) θ c ▸ ((h2 p e q (by omega)).2 _ (alpha_construction_in_target_set hk)).2
  replace hk := power_preserves_relation hk c
  replace adj := pow_mem adj c
  obtain ⟨X, hX⟩ := bounded_factorial_instance (A := θ ^ c - 1) fun a h => by rw [sub_mulVec, (ker c cp a).2 h, one_mulVec, sub_self]
  obtain ⟨Y, hY⟩ := bounded_factorial_instance (B := θ ^ c - 1) fun a h => (ker c cp a).1 (by rwa [sub_mulVec, one_mulVec, sub_eq_zero] at h)
  generalize θ ^ c = θ at *
  have ty : transpose_2 θ P.y = P.y := by
    have := congrArg ((Rat.castHom ℝ).mapMatrix · *ᵥ P.y) hX
    rwa [map_mul, map_sub, map_one, sub_mulVec, one_mulVec, ← mulVec_mulVec, show (Rat.castHom ℝ).mapMatrix (ad D.L ℚ (cast_vec_int_to_rat t)) = _ from
      (L.ad_real_commutes_with_coe _).symm, L.ad_antisymmetric_simultaneous_diagonalization_lie, show ad D.L ℝ P.y *ᵥ _ = 0 from hd, neg_zero, mulVec_zero, sub_eq_zero] at this
  have ac : (Rat.castHom ℂ).mapMatrix (ad D.L ℚ (cast_vec_int_to_rat t)) = ad D.L ℂ fun i => (t i : ℂ) :=
    (B.map_ad_map _ _).trans (congrArg _ (funext fun _ => Rat.cast_intCast _))
  obtain ⟨S, s1, s2, -⟩ := B.finite_selection_bound (L.M_nonsingular D.mem) e.hH.1.transpose_relation f.2.1 (e.hH.2.1 ▸ f.2.2.1)
  have cancellation_mod_three : S * P.E * le_pow_base_bound θ = le_pow_base_bound θ * (S * P.E) := commute_adjoin_element (Rat.castHom ℂ) adj (by
    rw [ac, Commute, SemiconjBy, ← Matrix.mul_assoc, s2, Matrix.mul_assoc, Matrix.mul_assoc, f.2.2.1, e.hH.2.1])
  replace hX := congrArg (Rat.castHom ℂ).mapMatrix hX
  replace hY := congrArg (Rat.castHom ℂ).mapMatrix hY
  rw [map_mul, map_sub, map_one, ac] at hX hY
  change _ = _ * (le_pow_base_bound θ - 1) at hY
  have key : ∀ a, ad e.H.L ℂ (P.E *ᵥ fun i => (t i : ℂ)) *ᵥ a = 0 ↔ (P.E * le_pow_base_bound θ * S) *ᵥ a = a := fun a => ⟨fun h => by
    rw [show le_pow_base_bound θ = _ from eq_add_of_sub_eq hX, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, s1, Matrix.mul_assoc, Matrix.mul_assoc, s2]
    simp only [add_mulVec, ← mulVec_mulVec, h, mulVec_zero, zero_add, one_mulVec], fun h => by
    have : le_pow_base_bound θ *ᵥ S *ᵥ a = S *ᵥ a := by
      conv_rhs => rw [← h, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, cancellation_mod_three, Matrix.mul_assoc, Matrix.mul_assoc, s1,
        Matrix.mul_one, ← mulVec_mulVec]
    rw [← Matrix.one_mul (ad _ _ _), ← s1, Matrix.mul_assoc, ← s2, hY]
    simp only [← mulVec_mulVec, sub_mulVec, one_mulVec]
    rw [this, sub_self, mulVec_zero, mulVec_zero]⟩
  obtain ⟨h, -, hu, -, -, c₀, x, u, -⟩ := bs.2.1
  have q : filtration_structure_module_map_teichmuller_2.Eq (⟨P.y, P.a, P.E * le_pow_base_bound θ * S * P.E⟩ : triplet_structure e) (P.mul_preservation (semiconj_map p θ)) := ⟨_, cN.pow_left c, θ, hk, ty.symm, by
    change P.a * _ = _ * P.a
    rw [bs.1, mul_one, one_mul], by
    change P.E * _ = P.E * le_pow_base_bound θ * S * P.E
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← cancellation_mod_three, ← Matrix.mul_assoc, ← Matrix.mul_assoc, s1, Matrix.one_mul]⟩
  obtain ⟨j', st⟩ := r2 _ gi (let ⟨_, _, _, w, k, o⟩ := relation_backward_direction u
    rel_implies (equiv_transfer (Q := ⟨P.y, P.a, P.E * le_pow_base_bound θ * S * P.E⟩) (eq_component_extraction w) (eq_component_extraction w :) k (pair_relation_def.identity_2 (convergence_from o))) q)
  have z := E.main_result_Q st.2.2 (unique_representation_of_bounded_integer_structure (scaling_preserves_height_bound u _) q) (modulus_exponent_shifted.equivariant_scaling u j') (.identity_2 E.v (E.K ⊤) (integral_at_top u.1) _)
  rw [map_one, mul_one] at z
  have cm : matrix_map_K_to_C e j * matrix_map_K_to_C e j' = matrix_map_K_to_C e j' * matrix_map_K_to_C e j := by
    rw [← map_mul, ← map_mul, ((r1 _ _ ((r1 η j pp.1).1 _ _ st).1).1 _ _ ((r1 _ _ st).1 _ _ pp.1).1).2.1 (commute_adjoin_element (to_rat_alg_hom p) adj (by
      have := ((h2 p e ‹_› (by omega)).2 _ (approximation_subgroup_in_zmod_pow_poly pp.1.1)).1.2 (combined_param p (cast_vec_int_to_rat t))
      rwa [fx, show ad D.L (contraction_like_map p) (combined_param p (cast_vec_int_to_rat t)) = _ from (B.map_ad_map (to_rat_alg_hom p) _).symm] at this))]
  rw [key, key, (hu.map (matrix_map_K_to_C e)).mul_right_cancel z, mulVec_mulVec, show _ * e.C j = _ from cm.symm, ← mulVec_mulVec]
  exact (mulVec_injective_iff_isUnit.2 ((E.gamma_in_level3_implies_L_property e.W.subtype pp.1.2.1).1.1.1.map (matrix_map_K_to_C e))).eq_iff.symm
end almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.data_structure_height_bounds_and_theta_series_approximation
