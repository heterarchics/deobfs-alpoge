import Proofs.eigenvalue_torus_factorization
import Proofs.bounded_field_degree_2
import Proofs.standard_h_property
import Proofs.eigenvalue_torsion_height
import Proofs.finite_generation_std
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.algebraic_group_decomposition
open Matrix almost_complex_lattice_automorphic.L
open frobenius_lift_framework (graded_structure)
variable {n l : ℕ} {H : graded_structure n l} {R : Type} [CommRing R]
open differential_order (spanning_communicator_condition integer_vector_equiv graded_hopf_algebra_structure PerfectoidData)
open IsLocalRing Polynomial
variable {Λ : lie_algebra_basis_structure l} {p : ℕ}
variable {k : Type} [Field k] (γ : unit_separated_ring H k) (δ : graded_hopf_algebra_structure H k) (μ : isomorphism_data_affine_map_intertwining H k) {g g' t t' u : sq_matrix n k}
include γ δ μ
omit γ δ μ
theorem lattice_extension_from_global_hypotheses (leaf_2 : filtration_structure_module_map_teichmuller_2.loc_global_hypotheses) (reg : adic_completeness_property) : transfer_data_structure_lie_adjugation_intertwining.lattice_element_extension := fun s => by
  obtain ⟨c, c0, hc⟩ := s.hH.1.std_factorial_conditions
  obtain ⟨c', -, hr⟩ := opaque_std_H_property reg s.hH.1
  refine ⟨c + s.s.N + 1, by omega, ?_⟩
  rintro p e rfl hp Λ _ j ϱ m m0 ⟨k, matrix_right_inverse, rfl⟩ ⟨t1, -, sum_bounded_by_next_growth⟩ ⟨-, k_leq_R_bound⟩ ⟨delta_x_expansion_sum, delta_eq_difference⟩ h_main_implication commutator_prop_imp h_exponential_bound
  have w := local_lift_construction leaf_2 e
  obtain ⟨std_basis_exists, h_std_basis_prop, -⟩ := hc e.W (w.lift_mul_invariance (w.hp.coprime_factorial_of_lt (by omega)))
  obtain ⟨γ, δ, μ, -⟩ := hc ℂ (Nat.cast_ne_zero.2 c.factorial_ne_zero).isUnit
  obtain ⟨bound_3, r1, r2, minimum_exponential_sum_implies_zero_derivative⟩ := γ.G_has_inverses t1
  obtain rfl := inv_eq_right_inv r2
  have matrix_conjugate : ∀ g, ϱ * (ϱ⁻¹ * g * ϱ) = g * ϱ := fun g => by rw [← mul_assoc, ← mul_assoc, r2, one_mul]
  have h_e_in_group : e.C j ∈ G e.H ⊤ ⊤ := by
    rw [← mul_one (e.C j), ← r2, ← mul_assoc, ← matrix_conjugate]; exact mul_mem (mul_mem t1 (torus_in_group_G delta_eq_difference)) r1
  have nu : ∀ {a : ℂ}, e.v.ν a < 1 → a ∈ e.w.V.nonunits := fun {a} h => e.w.V.mem_nonunits_iff_or.2 ((eq_or_ne a 0).imp_right fun z f =>
    ((e.valuation_power_set_bound _).1 f).not_gt (by rw [map_inv₀]; exact (one_lt_inv₀ (e.v.ν.pos z)).2 h))
  obtain ⟨J', galois_sum_bound, s_unit_equation_bound, strip_domain_existence⟩ := γ.G_has_inverses (pow_mem h_e_in_group m)
  have p1 : J' ∈ peirce_condition e.H ℂ Λ := fun y a i f => by_contra fun z => f (h_exponential_bound _ (by
    rw [mulVec_mulVec, s_unit_equation_bound, one_mulVec]; exact fun i z => by_contra fun f => z (a i f)) i z)
  have p2 : e.C j ^ m ∈ peirce_condition e.H ℂ Λ := fun y a => by
    obtain ⟨⟨v, v1⟩, v2⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective (J'.mulVecLin.restrict p1) from fun a b f =>
      Subtype.ext (mulVec_injective_of_isUnit (γ.G_is_in_domain galois_sum_bound).1 (congrArg Subtype.val f))) ⟨y, a⟩
    rwa [← show J' *ᵥ v = y from congrArg Subtype.val v2, mulVec_mulVec, s_unit_equation_bound, one_mulVec]
  obtain ⟨r, height_zero_real, hG⟩ := γ.power_in_group_from_split_membership δ μ (γ.group_G_le_weight_submonoid (pow_mem h_e_in_group m)).1 s_unit_equation_bound p1 (γ.ad_injective_via_dot_product (γ.group_G_le_weight_submonoid galois_sum_bound).1 strip_domain_existence (by simp) p2)
  rw [← pow_mul] at hG
  let Ω := algebraicClosure ↥(e.K ⊓ RingHom.eqLocusField e.v.σ.toRingHom (RingHom.id ℂ)) ℂ
  have : IsAlgClosed Ω := (algebraicClosure.isAlgClosure _ ℂ).isAlgClosed
  obtain ⟨h_obtain_result_5, unit_factor_bound, t_is_divisible_by_p⟩ := hr c' le_rfl Ω (Nat.cast_ne_zero.2 c'.factorial_ne_zero).isUnit
  obtain ⟨f, f1⟩ : ∃ f : sq_matrix _ Ω, (algebraMap Ω ℂ).mapMatrix f = e.C j := ⟨of fun a b => ⟨_, Ω.algebraMap_mem ⟨(j a b).1, (j a b).2,
    (e.hK.1 _).symm.trans (congrArg Subtype.val (congrFun₂ delta_x_expansion_sum a b))⟩⟩, rfl⟩
  obtain ⟨h, h1, t, h2, u, h3, h4, h5⟩ := h_obtain_result_5.decomposition_with_commuting_factors unit_factor_bound (t_is_divisible_by_p Λ) (special_vectors_and_weights.main_height_and_denominator_result ⟨h_obtain_result_5, unit_factor_bound⟩ (algebraMap Ω ℂ) (g := f ^ (m * r))
    (show (algebraMap Ω ℂ).mapMatrix _ ∈ _ by rwa [map_pow, f1]))
  obtain ⟨h', reduction_coordinate_height_dichotomy, h7, -⟩ := h_obtain_result_5.G_has_inverses h1
  have a1 := map_matrix_preserves_group (algebraMap Ω ℂ) h_obtain_result_5.two h1
  have a2 := map_matrix_preserves_group (algebraMap Ω ℂ) h_obtain_result_5.two reduction_coordinate_height_dichotomy
  have a3 := congrArg (algebraMap Ω ℂ).mapMatrix h7
  have a_le_t_minus_invR_times_J_with_Q : ∀ a b, IsAlgebraic _ ((algebraMap Ω ℂ).mapMatrix h' a b) := fun a b => mem_algebraicClosure_iff.1 (h' a b).2
  have x1 := mul_mem (G_monotone_in_Lambda le_top a1) t1
  obtain ⟨ω, c0_prime_bound⟩ := γ.torus_element_factorization δ μ (pow_mem delta_eq_difference (m * r)) (fun i hi z => h_main_implication i hi (by
      obtain ⟨d, hd⟩ := torus_element_is_diagonal delta_eq_difference
      obtain ⟨a, ha⟩ := differential_order.invertible_matrix_nonzero_column r2 i
      have v0 : ϱ *ᵥ Pi.single i 1 ≠ 0 := fun o => ha (by simpa using congrFun o a)
      have boolean_component_weight : e.K.subtype.mapMatrix j *ᵥ ϱ *ᵥ Pi.single i 1 = d i • ϱ *ᵥ Pi.single i 1 := by
        rw [mulVec_mulVec, ← mulVec_smul, ← differential_order.diagonal_mul_single_eq_smul, mulVec_mulVec, ← hd, matrix_conjugate]; rfl
      rw [hd, diagonal_pow, diagonal_apply_eq] at z
      obtain ⟨q, hq⟩ := eigenvalue_order_is_p_power e.w.V w.hp (nu (e.v.hp.2.trans_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast w.hp.one_lt)))) (fun a b => by
        rw [← map_one e.K.subtype.mapMatrix, ← map_sub, ← map_pow]; exact nu (commutator_prop_imp a b)) v0 boolean_component_weight (Nat.mul_pos m0 height_zero_real).ne' z
      rw [hd, diagonal_apply_eq, eigenvalue_trivial_under_prime_order w e.K.subtype (by omega) v0 boolean_component_weight q hq])) (map_matrix_preserves_torus (algebraMap Ω ℂ) h2) (differential_order.induction_on_U (P := (· ∈ p_adic_field_data e.H ⊤ ⊤ 1)) (one_mem _) (fun _ _ a _ _ => differential_order.x_mem_G_prime trivial a.2 trivial)
      (fun _ _ => mul_mem) (ring_hom_preserves_U_membership (algebraMap Ω ℂ) h_obtain_result_5.two h3))
    (by rw [← map_mul, h5, map_mul]) x1 (by
      rw [mul_assoc, (SemiconjBy.pow_right (matrix_conjugate _) _).eq, ← f1, ← map_pow, ← mul_assoc, ← map_mul, h4, map_mul, map_mul, mul_assoc])
  rw [map_mul, map_one] at a3
  generalize (algebraMap Ω ℂ).mapMatrix h = h, (algebraMap Ω ℂ).mapMatrix h' = h' at a1 a2 a3 a_le_t_minus_invR_times_J_with_Q x1 c0_prime_bound
  have n0_times_c0_cubed_bound := differential_order.product_of_inverses a3 r2
  have it : ∀ g, ϱ⁻¹ * g * ϱ ∈ T e.H ⊤ → h * g * h' ∈ T e.H ⊤ := fun g a => by
    have := conjugation_preserves_weighted_group (Λ := ⊥) (Λ' := ⊥) δ (γ.group_G_le_weight_submonoid x1).1 n0_times_c0_cubed_bound c0_prime_bound (weight_surjectivity_from_inverse c0_prime_bound n0_times_c0_cubed_bound) (by simp) (torus_in_group_G a)
    rw [mul_assoc h, matrix_conjugate, mul_assoc h, mul_assoc g, ← mul_assoc ϱ, r2, one_mul, ← mul_assoc] at this
    exact sup_le le_rfl (upper_monotone_in_level fun i p q => (p q).elim) this
  refine ⟨⟨k, differential_order.graded_hopf_algebra_structure.int (O := e.W) h_std_basis_prop ?_ (G_entries_in_A (A := e.W.toSubring) h_std_basis_prop.two matrix_right_inverse), rfl⟩, h', ⟨a2, a_le_t_minus_invR_times_J_with_Q, fun τ o => ?_⟩,
    fun g a => ⟨a.1, (inv_eq_left_inv a3).symm ▸ it _ a.2⟩⟩
  · rw [← mul_one k, ← differential_order.mul_inverse_eq_one (H := e.H) e.μ e.ϖ, ← mul_assoc]
    refine mul_mem (special_vectors_and_weights.main_height_and_denominator_result ⟨std_basis_exists.map e.W.subtype, h_std_basis_prop.map e.W.subtype⟩ e.K.subtype ?_) (torus_in_group_G (differential_order.mem_T _ _))
    have := mul_mem (mul_mem a2 (torus_in_group_G (it _ k_leq_R_bound))) a1
    rwa [mul_assoc, mul_assoc, mul_eq_one_comm.1 a3, mul_one, ← mul_assoc, mul_eq_one_comm.1 a3, one_mul] at this
  obtain ⟨-, v, v1, -⟩ := δ.normal_subgroup_in_torus (sum_bounded_by_next_growth τ o)
  have one_le_y_x := mul_mem a1 (map_matrix_preserves_group τ.toRingHom γ.two a2)
  have y2 := (c0_prime_bound.mul v1).mul (map_preserves_algebraic_group_decomposition_5 τ.toRingHom (c0_prime_bound.action_preserves_membership n0_times_c0_cubed_bound))
  rw [mul_assoc h, ← mul_assoc ϱ, r2, one_mul, mul_assoc, show ϱ.map τ = τ.toRingHom.mapMatrix ϱ from rfl, ← map_mul, ← mul_assoc ϱ, r2, one_mul] at y2
  rw [inv_eq_left_inv a3]
  exact ⟨one_le_y_x, fun a b => let ⟨i, q, _⟩ := y2.ex γ.tohypothesis_structure_nonzero_weights one_le_y_x a; ⟨i, y2.vec_single_of_vanishing b q⟩⟩
end almost_complex_lattice_automorphic.algebraic_group_decomposition
