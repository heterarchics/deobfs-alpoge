import Proofs.galois_fiber_p_adic_conditions
import Proofs.bounded_field_degree_2
import Proofs.tower_positive_condition_4
import Proofs.lifting_approximation_properties
import Proofs.frobenius_lift_compatibility
import Proofs.tower_positive_condition
import Proofs.hensel_teichmuller_lifting
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.divisibility_relation_filtration
open Matrix filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.K filtration_structure_module_map_teichmuller_2.A filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition data_bundle_almost_complex_lattice_automorphic IsLocalRing
open Ideal (mem_span_singleton)
open frobenius_lift_framework (graded_structure)
open Lie (is_good_transform)
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound)
theorem tale_property_transfer : prime_bounded_dot_product_condition (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 1)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun p _ _ H _ _ _ => ∀ (A : Type) [CommRing A], p_adic_complete_regular p A → algebraic_group_decomposition.hypothesis_structure_nonzero_weights H A := fun _ _ H s =>
  ⟨(transpose_relation H.L ℤ).det.natAbs + 3, by omega, fun _ p _ hp c _ A _ P => s.h_mu_property le_rfl (by
    obtain ⟨u, v, e⟩ : IsCoprime (p : A) _ := Nat.Coprime.cast (hp.coprime_iff_not_dvd.2 fun d => (hp.dvd_factorial.1 d).not_gt c)
    exact isUnit_of_mul_isUnit_right (isUnit_of_isUnit_mod_p_pow P.2 isUnit_one (b := v * _) ⟨-u, by linear_combination e⟩))⟩
section
variable {n l : ℕ} {H : graded_structure n l} {μ : Fin l → ℤ} {A W : Type} [CommRing A] [CommRing W] {σ : W →+* W} {g g' : sq_matrix n W}
variable (γ : algebraic_group_decomposition.hypothesis_structure_nonzero_weights H W) (h : g ∈ galois_fixed_set H μ σ)
include γ h
end
variable {D : data_bundle_almost_complex_lattice_automorphic} {𝒞 : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] (e : p_adic_data_structure D 𝒞 p)
def tale_satisfiability {n_dim_2 : ℕ} {s_t_type : fast_growing_bounds_algebraic.Y.bound_predicate} {Q : ∀ {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime], p_adic_data_structure D C p → ℕ → Prop} (_ : tower_positive_condition (term_lkhxgh := n_dim_2) (Sₜ := s_t_type) Q) : Prop := ∃ c, Q e c
structure tale_hypotheses_bundle_structure : Prop where
  leaf_2 : loc_global_hypotheses
  twisted_eval_hom : p_henselian_ring_conditions
  shift_odd_indexed_linear_map : p_henselian_extension_completeness
  el : formal_etale_algebraic_uniqueness
  eps : etale_standard_property
  typeclass_composition : lift_consistency_property
  existence_lift_and_compatibility_witt_vector_factorization : existence_and_uniqueness_of_lifts
  nb : proposition_param_7
  span : proposition_param_6
structure tale_conclusions_bundle (𝔥 : tale_hypotheses_bundle_structure) : Prop where
  h3 : 3 < p
  h_mu_property : algebraic_group_decomposition.hypothesis_structure_nonzero_weights e.H e.W
  fb : tale_satisfiability e (strengthen_to_pade_approximation_main_2 (strengthen_to_pade_approximation_main_3 almost_complex_lattice_automorphic.weight_decomposition_data.teichmuller_lifting_step_two))
  typeclass_composition : tale_satisfiability e 𝔥.typeclass_composition
  existence_lift_and_compatibility_witt_vector_factorization : tale_satisfiability e (strengthen_to_pade_approximation_main_2 (strengthen_to_pade_approximation_main_3 𝔥.existence_lift_and_compatibility_witt_vector_factorization))
  nb : tale_satisfiability e 𝔥.nb
  span : tale_satisfiability e 𝔥.span
theorem tale_main_theorem (𝔥 : tale_hypotheses_bundle_structure) : tower_positive_condition (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 8)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun e _ => tale_conclusions_bundle e 𝔥 := almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.tower_positive_condition.up (
  inductive_step_combine_two (strengthen_to_pade_approximation_main_2 (strengthen_to_pade_approximation_main_3 tale_property_transfer)) <| inductive_step_combine_two (strengthen_to_pade_approximation_main_2 (strengthen_to_pade_approximation_main_3 almost_complex_lattice_automorphic.weight_decomposition_data.teichmuller_lifting_step_two)) <| inductive_step_combine_two 𝔥.typeclass_composition <| inductive_step_combine_two (strengthen_to_pade_approximation_main_2 (strengthen_to_pade_approximation_main_3 𝔥.existence_lift_and_compatibility_witt_vector_factorization)) <| inductive_step_combine_two 𝔥.nb <| inductive_step_combine_two 𝔥.span <|
    base_case_30_times_one fun _ _ p _ e _ h3 _ a _ b _ c _ d _ f _ g => ⟨h3, g _ (𝔥.leaf_2.2 p e.toLoc).2.1, ⟨0, f⟩, ⟨0, d⟩, ⟨0, c⟩, ⟨0, b⟩, ⟨0, a⟩⟩)
variable {e} {k : ℕ} {J J' : level_k_data e k} {z : J.U.S →+* e.W} {z' : J'.U.S →+* e.W} {α β : sq_matrix D.n ℚ} {y : vec_2 D.n ℝ} {E E' E₀ : symplectic_change_of_basis e}
  {g g' c h s : arithmetic_galois_representation_data e} {𝔥 : tale_hypotheses_bundle_structure}
namespace tale_conclusions_bundle
open almost_complex_lattice_automorphic.pade_approximation_main.divisibility_relation_filtration.hensel_lift_structure
variable (κ : tale_conclusions_bundle e 𝔥) {A : Type} [CommRing A] {φ : A →+* A}
include κ
theorem p_in_weight_set : growth_condition_siegel_parabolic_covering p e.W := option_degree_weight 𝔥.leaf_2 e.toLoc
theorem p_lifts_to_ring : Lift p e.sigma_on_W := (𝔥.leaf_2.2 p e.toLoc).2.2.2.1
theorem p_ne_two_jet_integral_uniqueness : p ≠ 2 := by have := κ.h3; omega
theorem integral_at_top (J : level_k_data e k) : (e.prod_pow_units J.a J.φ).base_change_data p e.H e.μ ⊤ := let ⟨_, h⟩ := κ.typeclass_composition; ((h _ _ J.ha).2 _ J.p_lifts_to_ring).1
variable (P : p_adic_complete_regular p A) (l : Lift p φ)
include P l
theorem ex {R : Type} [CommRing R] {a : matrix_inverse_data e.s.N e.s.m R} (o : a.base_change_data p e.H e.μ ⊤) (x : R →+* A) :
    (∃ G, is_eisenstein_conjugate p e.H a φ x G) ∧ ∀ G, is_eisenstein_conjugate p e.H a φ x G → index_type_third_coproduct p e.H e.μ ⊤ G :=
  let ⟨_, h⟩ := κ.fb
  (h _ _ a o A φ x P l).imp (·.exists) fun h G b => (h G b).1
variable {v : J.U.S →+* A} {G G' ε : sq_matrix e.s.N A} (b : is_eisenstein_conjugate p e.H (e.prod_pow_units J.a J.φ) φ (v.comp J.I.x) G) (u : IsUnit ε) (f : strict_weight_vanishing e.H e.μ ε)
  (t : weight_data_structure_analytic_structural_axioms p e.H e.μ k G') (o : commutes_with_all_tovs φ G G' ε)
include b u f t o
theorem mapped_G_satisfies_condition : commutes_with_all_tovs φ G (J.I.c.G.map v) (J.I.e.map v) :=
  let ⟨_, h⟩ := κ.existence_lift_and_compatibility_witt_vector_factorization
  compatibility_of_ring_hom_under_morphism κ.p_in_weight_set.1 P κ.p_ne_two_jet_integral_uniqueness (κ.integral_at_top J) J.I b ((((h _ _ _ (κ.integral_at_top J) _ rfl _ J.U κ.p_in_weight_set κ.p_lifts_to_ring).2 k J.I).2 A φ v G P l b).1 (relation_transfer_via_unit u f (level_k_implies_integrality t) o))
theorem t_is_divisible_by_p (q : (project_onto_lie_g p A).IsPrime) : ∃ x : sq_matrix _ (ZMod (p ^ k)), has_relatively_compact_range p k (J.I.e.map v) (matrix_int_cast A x * ε) :=
  (lift_commute_and_matrix_identity κ.p_in_weight_set.1 P l (dot_product_bounded_by_one e.toapprox_condition_A) q t (level_k_map_ring_hom v J.I.ok.2.2) (relation_mul_limit_integral_valuation (quotient_ker_map_first J.I.fr.2.1 v) (product_inverse_in_S f (is_unit_det_of_is_unit u)))
    (isometry_composition (isometry_inverse u o) (κ.mapped_G_satisfies_condition P l b u f t o))).imp fun _ h =>
      equiv_trans_divisibility_relation_filtration (equiv_refl_divisibility_relation_filtration (nonsing_inv_mul_cancel_right _ _ (is_unit_det_of_is_unit u)).symm) (equiv_mul_right_x ε h)
omit P l b u f t o
theorem trans (s : z ∈ J.U.poly_degree_bound_structure) (s' : z' ∈ J'.U.poly_degree_bound_structure) (hβ : matroid_structure_entropy_decomposition_determinant_4 D p β) (on : J.is_pull_family z y E) (h_valid_index : J'.is_pull_family z' (transpose_2 β y) E')
    (hc : E' * le_pow_base_bound β = matrix_to_complex e c * E) (hh : has_relatively_compact_range p k (J'.I.e.map z' * c) (h * J.I.e.map z)) (hg : has_relatively_compact_range p k (h * g) g')
    (L : bounded_valuation_data J.U (specialization_set_with_period J.I E₀ g) z) : bounded_valuation_data J'.U (specialization_set_with_period J'.I E₀ g') z' := by
  obtain ⟨_, sp⟩ := κ.span
  obtain ⟨_, n⟩ := κ.nb
  obtain ⟨_, matrix_map_K_to_C⟩ := κ.typeclass_composition
  obtain ⟨_, cn⟩ := κ.existence_lift_and_compatibility_witt_vector_factorization
  obtain ⟨M, countable_mv_polynomial, -, b, hb, η, g₁, η', g₂, E₁, T, π, ρ, x, w, ws, o, o', hπ, good_dim, trunc_eq_rho, t1, t2, h_rank_condition, h_half_rank, rfl, rfl, order_bound⟩ :=
    (sp _ J.countable_mv_polynomial _ J.ha _ J'.countable_mv_polynomial _ J'.ha).2 β _ _ _ _ y E E' z s z' s' hβ J.nb J'.nb on h_valid_index 1 (Nat.coprime_one_left p)
  have nb : ∀ v : T.S →+* e.w.V, v.comp T.j = e.ι → ∃ y E, b.is_pull_family (v.comp x) y E := fun v j => b.ex _ _ _ _ order_bound fun r d => by
    obtain ⟨t, u⟩ := ((n M countable_mv_polynomial b hb).1 r d).2 T.S T.j x T.pad good_dim
    exact (congrArg v u).symm.trans ((DFunLike.congr_fun j t).trans (congrArg e.ι ((DFunLike.congr_fun ws t).symm.trans (congrArg w u))))
  obtain ⟨-, ⟨u1, -⟩, f1, -, c1, -⟩ := (sp M countable_mv_polynomial b hb _ J.countable_mv_polynomial _ J.ha).1 η g₁ 1 ⟨T.S, T.j, x ∘ b.t, T.pad, t2⟩ x (implies_divisibility_relation_filtration_2 positive_d) o ⟨fun _ => rfl, nb⟩
  obtain ⟨-, ⟨double_submodule_via_product, -⟩, f2, -, c2, -⟩ := (sp M countable_mv_polynomial b hb _ J'.countable_mv_polynomial _ J'.ha).1 η' g₂ β ⟨T.S, T.j, x ∘ b.t, T.pad, t2⟩ x hβ o' ⟨fun _ => rfl, nb⟩
  obtain ⟨I, -, i_two_ge_one, inv_gamma_mul_eq_one, -⟩ := ((cn _ _ _ (κ.integral_at_top J) _ rfl _ J.U κ.p_in_weight_set κ.p_lifts_to_ring).2 k J.I).1 T π hπ
  obtain ⟨G, fb, c0⟩ := I.fr.2.2.2
  have p_lifts_to_ring := I.ok.1.pad.2
  obtain ⟨⟨ψ, h_indep_pair_22⟩, ok⟩ := matrix_map_K_to_C _ b hb
  obtain ⟨G₁, left_component⟩ := (κ.ex T.pad p_lifts_to_ring (ok ψ h_indep_pair_22).1 x).1
  obtain ⟨G₂, h_exists_25⟩ := (κ.ex T.pad p_lifts_to_ring (κ.integral_at_top J') (ρ.comp J'.I.x)).1
  replace c1 : commutes_with_all_tovs I.c.φ G₁ G (g₁.1.map x) := c1 _ _ (.id _) _ _ T.pad p_lifts_to_ring ⟨ψ, h_indep_pair_22, left_component⟩ ⟨_, J.p_lifts_to_ring, by
    rw [i_two_ge_one, ← h_rank_condition] at fb; exact fb⟩
  replace c2 : commutes_with_all_tovs I.c.φ G₁ G₂ (g₂.1.map x) := c2 _ _ (.id _) _ _ T.pad p_lifts_to_ring ⟨ψ, h_indep_pair_22, left_component⟩ ⟨_, J'.p_lifts_to_ring, by
    rw [← h_half_rank] at h_exists_25; exact h_exists_25⟩
  replace double_submodule_via_product : IsUnit (g₂.1.map x) := double_submodule_via_product
  obtain ⟨m, hm⟩ := κ.t_is_divisible_by_p T.pad p_lifts_to_ring h_exists_25 ((I.fr.1.1.1.mul u1).mul (isUnit_nonsing_inv_iff.2 double_submodule_via_product))
    (relation_mul_limit_integral_valuation (relation_mul_limit_integral_valuation I.fr.2.1 f1) (product_inverse_in_S f2 (is_unit_det_of_is_unit double_submodule_via_product))) I.ok.2.2 (isometry_composition (isometry_inverse double_submodule_via_product c2) (isometry_composition c1 c0)) good_dim
  have pm_identity := nonsing_inv_mul_cancel_right _ (g₁.1.map x) (is_unit_det_of_is_unit double_submodule_via_product)
  rw [mul_assoc I.e, inv_gamma_mul_eq_one] at hm
  generalize g₁.1.map x * (g₂.1.map x)⁻¹ = q at hm pm_identity
  have ev : ∀ v : T.S →+* e.W, has_relatively_compact_range p k (J'.I.e.map (v.comp ρ)) (matrix_int_cast _ m * (J.I.e.map (v.comp π) * q.map v)) := fun v => by
    have := prod_X_sub_C_map v hm
    rwa [Matrix.map_mul, Matrix.map_mul, matrix_rank_map_invariant] at this
  have pt : ∀ (v : T.S →+* e.W) y E, b.is_pull_family ((e.ι.comp v).comp x) y E → ∃ F F', J.is_pull_family (v.comp π) y F ∧ J'.is_pull_family (v.comp ρ) (transpose_2 β y) F' ∧
      matrix_to_complex e (q.map v) * (F' * le_pow_base_bound β) = F := fun v y E a => by
    obtain ⟨F, a1, a2⟩ := extension_with_composed_map κ.h3 (Dvd.intro M rfl) o a
    obtain ⟨F', a3, a_le_t_minus_invR_times_J_with_Q⟩ := extension_with_composed_map κ.h3 (Dvd.intro M rfl) o' a
    rw [RingHom.comp_assoc, h_rank_condition, hom_identity_action] at a1
    rw [RingHom.comp_assoc, h_half_rank] at a3
    rw [one_integral_extension_automorphism, Matrix.mul_one] at a2
    refine ⟨F, F', a1, a3, ?_⟩
    rw [a2, a_le_t_minus_invR_times_J_with_Q, ← Matrix.mul_assoc]
    exact congrArg (· * E) ((transform_mul_action _ ((g₂.1.map x).map v)).symm.trans (by rw [← Matrix.map_mul, pm_identity]; rfl))
  obtain ⟨F, F', a1, a2, a3⟩ := pt w _ _ order_bound
  rw [unique_idempotent_eigenvalue_bounds κ.h3 (Dvd.intro _ rfl) a1 on, unique_idempotent_eigenvalue_bounds κ.h3 (Dvd.intro _ rfl) a2 h_valid_index, hc, ← Matrix.mul_assoc, ← transform_mul_action] at a3
  have m1 : has_relatively_compact_range p k (matrix_int_cast _ m) h := by
    have := equiv_mul_right_x (J.I.e.map (w.comp π))⁻¹ (equiv_trans_divisibility_relation_filtration (equiv_symm_divisibility_relation_filtration (equiv_mul_right_x c (ev w))) hh)
    rwa [mul_assoc _ _ c, mul_assoc _ _ c, matrix_map_injective (matrix_congruence_left_cancellation on (a3.trans (by rw [det_one_automorphic_torus_weight, Matrix.one_mul]))), mul_one,
      mul_nonsing_inv_cancel_right _ _ (J.pair_well_formed _), mul_nonsing_inv_cancel_right _ _ (J.pair_well_formed _)] at this
  refine push κ.p_in_weight_set 𝔥.twisted_eval_hom 𝔥.shift_odd_indexed_linear_map (V := ⟨T.S, T.j, ρ ∘ J'.U.t, T.pad, t1⟩) ⟨trunc_eq_rho, fun _ => rfl⟩ good_dim ?_ (pull κ.p_in_weight_set 𝔥.twisted_eval_hom 𝔥.shift_odd_indexed_linear_map hπ L)
  rintro (v : T.S →+* e.W) (s : v.comp T.j = _) ⟨-, β₀, E₂, ε, b₀, h_support_bound_4, e₂, c₂⟩
  obtain ⟨y₂, E₃, stabilizer_implies_pull⟩ := nb (e.ι.comp v) (by rw [RingHom.comp_assoc, s, RingHom.comp_id])
  obtain ⟨F, F', a1, a2, a3⟩ := pt v _ _ stabilizer_implies_pull
  obtain ⟨γ, hγ, rfl, e₄⟩ := ((J.a.fr _ _ _ h_support_bound_4).2.2 _ _).1 a1
  refine ⟨(congrArg v.comp trunc_eq_rho).trans s, β * (int_vec_to_rat γ * β₀), F', ε * q.map v, product_preserves_p_adic_condition hβ (product_preserves_p_adic_condition (implies_divisibility_relation_filtration_2 (unit_for hγ)) b₀), by
    rwa [hom_composition_action, hom_composition_action, hom_group_action_equiv], ?_, equiv_trans_divisibility_relation_filtration (ev v) (equiv_trans_divisibility_relation_filtration (equiv_mul_right_x _ m1) (equiv_trans_divisibility_relation_filtration (equiv_mul_left_x h (equiv_mul_right_x _ c₂)) ?_))⟩
  · rw [← e₂, ← e₄, ← a3, ← eq_int_cast_map, transform_mul_action, mul_integral_extension_automorphism_4, mul_integral_extension_automorphism_4]
    simp only [Matrix.mul_assoc]
  rw [mul_assoc g, ← mul_assoc h]
  exact equiv_mul_right_x _ hg
end tale_conclusions_bundle
end almost_complex_lattice_automorphic.pade_approximation_main.divisibility_relation_filtration
