import Proofs.abelian_variety_heights_2
import Proofs.quotient_action_growth
import Proofs.abelian_variety_torsion
import Proofs.torsion_subgroup_card
import Proofs.rational_lift_complex
import Proofs.nsmul_kernel_finiteness
import Proofs.matrix_block_identity
import Proofs.integral_lattice_valuation
set_option autoImplicit false

noncomputable section
namespace theta_abelian_variety_heights.P.matrix_congruence_and_divisibility
open galois_stabilizer_arithmetic axiom_bundle ring_automorphism_lifting.K vanishing_ideal_cone_geometry generic_point_structure lattice_reindexing_linear_maps lattice_reindexing_linear_maps.finite_cover_structure Module
variable {K M : field_structure_def} {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {ε : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic} {g l h : ℕ}

theorem subfield_gen [NumberField K] (hε : ∀ t, e (ε t) = ex t) (d : axiom_bundle.dim A = g) : ∃ (k : field_structure_def) (_ : NumberField k) (le : K ≤ k),
    finrank ℚ k ≤ (8 ^ (2 * g)).factorial * (finrank ℚ K * 16) ∧ ∀ γ : stabilizer_of_intermediate_field k, lattice_reindexing_linear_maps.finite_cover_structure.lie_algebra_slice_axioms_bundle A ε (galois_stabilizer_arithmetic.project_x le γ) := by
  have one : ε (1 / 8) ^ 16 = 1 := e.injective (by
    rw [map_pow, hε, map_one, ex, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    ring)
  obtain ⟨K₁, _, le₁, hζ, neg_log_V1_weight, -⟩ := discriminant_bound_number_field.root_of_unity_extension (K := K) (by norm_num) one
  have z_sub_x_ne_zero : 8 ≠ 0 := by norm_num
  have fin := lie_adjugation_intertwining.nsmul_hom_kernel_is_finite vanishing_ideal_cone_geometry.summand_weight A z_sub_x_ne_zero
  obtain ⟨K₂, i, le₂, neg_log_V2_weight, h_spec_map_comp⟩ := discriminant_bound_number_field.torsion_extension_criterion
    ((DistribMulAction.toAddMonoidEnd (stabilizer_of_intermediate_field K) (axiom_bundle.main_structure_unitary_approximation_setup A)).comp (galois_stabilizer_arithmetic.project_x le₁)) fin (d ▸ (vanishing_ideal_cone_geometry.summand_weight _ A _ z_sub_x_ne_zero).2.le)
    ((lie_adjugation_intertwining.finite_set_fixed_point_via_finset fin).imp fun S k γ => k (galois_stabilizer_arithmetic.project_x le₁ γ))
  exact ⟨K₂, i, le₁.trans le₂, neg_log_V2_weight.trans (Nat.mul_le_mul_left _ neg_log_V1_weight), fun γ =>
    ⟨(h_spec_map_comp (galois_stabilizer_arithmetic.project_x le₂ γ)).1 γ.2, γ.2 _ (le₂ hζ)⟩⟩

theorem tag_of {X : Ab M e ε (Fin g)} {π : pair_of_rational_vectors (Fin g) →+ axiom_bundle.main_structure_unitary_approximation_setup A} {W : Matrix (Fin h) (Fin h) ℂ}
    {φ : Fin 8 → pair_of_rational_vectors (Fin h) →ₗ[ℚ] pair_of_rational_vectors (Fin g)} (z : good_data_structure_galois_lattice_torsion X π W φ l) {k : field_structure_def} [NumberField k] (le : K ≤ k)
    (H : ∀ (γ : stabilizer_of_intermediate_field k) a, ∃ a', (∀ i, galois_stabilizer_arithmetic.project_x le γ • π (φ i a) = π (φ i a')) ∧ (a ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 _ → a' ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 _)) :
    ∃ (k' : field_structure_def) (_ : NumberField k') (le' : k ≤ k'), finrank ℚ k' ≤ (32 ^ (2 * h)).factorial * finrank ℚ k ∧
      ∀ (γ : stabilizer_of_intermediate_field k') a a', 32 • a ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 _ → (∀ i, galois_stabilizer_arithmetic.project_x (le.trans le') γ • π (φ i a) = π (φ i a')) → a' - a ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 _ := by
  obtain ⟨w, hw⟩ := quotient_action_growth.H_det_one ((DistribMulAction.toAddMonoidEnd (stabilizer_of_intermediate_field K) (Fin 8 → axiom_bundle.main_structure_unitary_approximation_setup A)).comp (galois_stabilizer_arithmetic.project_x le))
    (AddMonoidHom.mk' (fun a i => π (φ i a)) fun a b => funext fun i => by rw [map_add, map_add]; rfl) (vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 _)
    (fun a o => z.low a fun i => congrFun o i) fun γ a => (H γ a).imp fun a' q => ⟨funext q.1, q.2⟩
  have h32 : 32 ≠ 0 := by norm_num
  have fin := lie_adjugation_intertwining.nsmul_hom_kernel_is_finite vanishing_ideal_cone_geometry.summand_weight A (mul_ne_zero z.iso.ne h32)
  obtain ⟨S, hS⟩ := lie_adjugation_intertwining.finite_set_fixed_point_via_finset (X := A) (s := {P | (l * 32) • P = 0}) fin
  obtain ⟨k', i, le', deg, fx⟩ := discriminant_bound_number_field.torsion_extension_criterion w (torsion_subgroup_finiteness_and_card_bound h32).1 (torsion_subgroup_finiteness_and_card_bound h32).2 ⟨S, fun γ f y o => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    have m : 32 • a ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 _ := (QuotientAddGroup.eq_zero_iff _).1 o
    refine hw γ a a (funext fun i => hS (galois_stabilizer_arithmetic.project_x le γ) f (π (φ i a)) ?_)
    have := z.up _ m i
    rw [map_nsmul, map_nsmul, map_nsmul, ← mul_smul] at this
    exact this⟩
  refine ⟨k', i, le', deg, fun γ a a' m q => QuotientAddGroup.eq_iff_sub_mem.1 ?_⟩
  exact (hw (galois_stabilizer_arithmetic.project_x le' γ) a a' (funext q)).symm.trans
    ((fx (galois_stabilizer_arithmetic.project_x le' γ)).1 γ.2 a ((QuotientAddGroup.eq_zero_iff (32 • a)).2 m))
end theta_abelian_variety_heights.P.matrix_congruence_and_divisibility

open galois_stabilizer_arithmetic Module in
theorem theta_abelian_variety_heights.P.main_theorem_duality (t : theta_abelian_variety_heights.growack_function_properties) (preliminaries_imply_period_matrix_exists : theta_abelian_variety_heights.period_matrix_exists) (sc_iterate_predicate : theta_abelian_variety_heights.abelian_variety_realization) (sh : bounded_height_framework_2.gaussian_theta_transformations.Dual.dual_main_existence) : theta_abelian_variety_heights.extended_data_nonempty := by
  intro K _ A m c
  have e : theta_abelian_variety_heights.Q →+* ℂ := (IsAlgClosed.lift : theta_abelian_variety_heights.Q →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨ε, hε⟩ := lattice_reindexing_linear_maps.K.exists_rational_lift_of_complex_ex e
  obtain ⟨y, Ω, j, Λ, u, em⟩ := preliminaries_imply_period_matrix_exists K A m c e
  obtain ⟨M, i, X, π, rfl, b, and_of_pred⟩ := sc_iterate_predicate K (theta_abelian_variety_heights.to_algebra_object A) e ε _ Ω j hε em.tr
  obtain ⟨W, φ, l, z, torus_section, s⟩ := sh K M _ e ε _ X π b
  obtain ⟨κ, θ, ex_mem_degree_sum, lw⟩ := z.ad_equiv_t_scalar_action
  obtain ⟨k, _, le, deg, fx⟩ := matrix_congruence_and_divisibility.subfield_gen hε em.tr.dim
  obtain ⟨k', _, le', truncation_totalDegree_bound, fx'⟩ := matrix_congruence_and_divisibility.tag_of z le fun γ a => by
    obtain ⟨N, theta_nonvanishing_bound, hN⟩ := vanishing_ideal_cone_geometry.integral_lattice_valuation.norm_le_one_clears_denominator a
    obtain ⟨U, ac, hU⟩ := lw _ (torus_section _ (fx γ)) N theta_nonvanishing_bound
    exact ⟨U a, hU a hN, ac.1 a⟩
  refine ⟨{ e := e, ε := ε, M := M, k := k', X := X, y := y, j := j, Λ := Λ, u := u, π := π, W := W, φ := φ, l := l, κ := κ,
            θ := θ, reduction_map_nonvanishing_coefficient := i, emb := em, and_of_pred := and_of_pred, un := z, shear_map := s, ex_mem_degree_sum := ex_mem_degree_sum, le := le.trans le',
            fd := ⟨inferInstance, ?_⟩, fix := fun σ P o => (fx (theta_abelian_variety_heights.implies_4 le' σ)).1 P o, law := fun σ N theta_nonvanishing_bound => ?_ }⟩
  · have q := (quotient_action_growth.size A.dim _ (t.2.1 0 A.dim)).trans (t.2.2.1 0 A.dim _ le_rfl)
    refine truncation_totalDegree_bound.trans ((Nat.mul_le_mul_left _ deg).trans (le_trans (le_of_eq ?_) (Nat.mul_le_mul_right _ q)))
    rw [mul_comm _ 16, ← mul_assoc _ 16, ← mul_assoc]
  · obtain ⟨U, ac, hU⟩ := lw _ (torus_section _ (fx (theta_abelian_variety_heights.implies_4 le' σ))) (32 * N) (mul_ne_zero (by norm_num) theta_nonvanishing_bound)
    refine ⟨U, ac, fun a o => fx' (theta_abelian_variety_heights.implies_4 le_rfl σ) a _ o (hU a ?_), fun a o => hU a ?_⟩
    · rw [mul_comm 32 N, mul_smul]
      exact nsmul_mem o N
    · rw [mul_smul]
      exact nsmul_mem o 32
