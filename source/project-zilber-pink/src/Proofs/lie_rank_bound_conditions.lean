import Proofs.quadratic_form_bounded_approx
import Proofs.irreducible_rank_bounds
import Proofs.group_action_lie_algebra_2
import Proofs.gram_matrix_invariance
import Proofs.bounded_lattice_approximation_2

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.B.rational_polynomial_bounds
open Set MvPolynomial automorphic_forms.Top
open automorphic_forms.prop_canonical_bound (separation_property_iff)
open approximation_growth_bounds (complex_structure_matrix bounded_degree_cut)
open approximation_growth_bounds.U (Sub good_pair_relation OpSubgroupStructure)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section
open matrix_quadratic_form_bounds
variable {g M b b' : ℕ} {Y : Set (triplet_structure g)}
theorem condition_monotone_in_bound_irreducible_set_rank_bounds {κ : Type} {P : MvPolynomial κ ℂ} (l : b ≤ b') (h : complex_structure_matrix univ b P) : complex_structure_matrix univ b' P :=
  ⟨h.1.imp fun _ k => ⟨k.1.trans l, k.2⟩, h.2⟩
theorem monotonicity_of_fiber_count_bounds (l : b ≤ b') (h : bounded_degree_cut univ M b Y) : bounded_degree_cut univ M b' Y := h.imp fun _ k => ⟨fun P m => condition_monotone_in_bound_irreducible_set_rank_bounds l (k.1 P m), k.2⟩
theorem subset_of_vanishing_eval (h : bounded_degree_cut univ M b Y) {Θ} (t : complex_structure_matrix univ b Θ) : bounded_degree_cut univ M b {σ ∈ Y | eval (rational_theta_series M σ) Θ = 0} := by
  obtain ⟨𝒢, a, rfl⟩ := h
  exact ⟨insert Θ 𝒢, forall_mem_insert.2 ⟨t, a⟩, Set.ext fun σ => ⟨fun m => ⟨m.1.1, forall_mem_insert.2 ⟨m.2, m.1.2⟩⟩,
    fun m => ⟨⟨m.1, fun P u => m.2 P (.inr u)⟩, m.2 Θ (.inl rfl)⟩⟩⟩
theorem restrict_field_and_universe (h : bounded_degree_cut univ M b Y) : ring_like_structure_on_relation (unrestricted_homogeneous_eval_set M) Y := by
  obtain ⟨𝒢, a, rfl⟩ := h
  exact ⟨(fun P τ => eval (rational_theta_series M τ) P) '' 𝒢, image_subset_iff.2 fun P m => let ⟨⟨k, _, u⟩, v⟩ := a P m; ⟨k, P, u, v, rfl⟩,
    Set.ext fun σ => and_congr_right fun _ => by rw [forall_mem_image]⟩
theorem implies_irreducible_set_rank_bounds (no : F.filter_structure_irreducible_component_dimension_3 (symm_implies g) (unrestricted_homogeneous_eval_set M)) (h : ring_like_structure_on_relation (unrestricted_homogeneous_eval_set M) Y) : ∃ b, bounded_degree_cut univ M b Y := by
  obtain ⟨s, k⟩ := separation_property_iff.1 h
  obtain ⟨Z, ⟨⟨b, c⟩, l⟩, m⟩ := no.wf {Z | (∃ b, bounded_degree_cut univ M b Z) ∧ Y ⊆ Z} ⟨symm_implies g, ⟨0, ∅, by simp, by simp⟩, s⟩
    fun Z z => z.1.elim fun _ => restrict_field_and_universe
  refine ⟨b, (l.antisymm fun σ u => by_contra fun n => ?_) ▸ c⟩
  obtain ⟨_, ⟨e, P, p, q, rfl⟩, v, w⟩ := k σ ((separation_property_iff.1 (restrict_field_and_universe c)).1 u) n
  exact v (m ⟨⟨_, subset_of_vanishing_eval (monotonicity_of_fiber_count_bounds (le_max_left b e) c) ⟨⟨e, le_max_right b e, p⟩, q⟩⟩, fun x y => ⟨l y, w x y⟩⟩ (sep_subset _ _) u).2
theorem group_span_via_action (choice_q_H_pi_bound : symplectic_action_axiom) (E : Set (triplet_structure g)) : E ⊆ jet_universe_contains_special_set (lift_matrix_invariance g M) E := fun x u => ⟨1, one_mem _, x, u, (group_action_identity_group_action_lie_algebra_3 choice_q_H_pi_bound x).symm⟩

theorem main_convergence_proved (f : approximation_growth_bounds.symplectic_structure) (alg : primality_on_support) : iterate_covering_property := fun g M a C S V L _ le few_optimal_unfold s c l o => by
  obtain ⟨-, shift_two, degree_triple, square_cubic_bound, triple_product_cubic_bound⟩ := f.height_bound_implies_2 _ _ _ (f.dimension_equals_height _ _ _ _ _ (f.exists_reduction g M _ L.1)).1
  have d : dim (unrestricted_homogeneous_eval_set M) S < g ^ 2 + 2 := by
    obtain ⟨τ, t⟩ := s.2.1
    have u := (separation_property_iff.1 s.1).1
    obtain ⟨-, -, 𝔰, a, b, e⟩ := (f.lie_decomp_2 g τ).2.2.2 (u t)
    obtain ⟨n, w, -⟩ := (f.lie_decomp_2 g τ).2.1 𝔰 a
    refine ((square_cubic_bound _ _ (u.trans ((b.symm.trans w).le.trans (group_span_via_action f.gram_det_bounds _)))).trans_eq (((alg g M _ L.1).1 𝔰 τ n).2.trans e)).trans_lt
      (Nat.div_lt_of_lt_mul ?_)
    nlinarith [Nat.le_mul_self g]
  obtain ⟨t1, t2, sum_bounded_by_next_growth⟩ := sum_encoding_exists (O := fun Z => {W | good_pair_relation M Z W}) (T := fun Y => {W | good_pair_relation M V W ∧ W ⊆ Y}) (P := fun Y => Sub M Y ∧ Y ⊆ S)
    (partition_data := bounded_degree_cut univ M) (r := dim (unrestricted_homogeneous_eval_set M)) (a := a) le monotonicity_of_fiber_count_bounds few_optimal_unfold (fun b Y u p y => (em (Y ⊆ V)).imp (fun v W w => ⟨w.1.1, w.2, fun W' i j k => w.1.2.2 W' i j (k.trans v)⟩)
      fun v => by
        obtain ⟨Θ, t, ⟨σ, m, n⟩, z⟩ := o.2 Y p.1 p.2 v
        have k := subset_of_vanishing_eval y (condition_monotone_in_bound_irreducible_set_rank_bounds u t)
        refine ⟨_, k, fun W w => have i := w.2.1.trans (sep_subset _ _)
          ⟨⟨w.1, i.trans p.2⟩, (triple_product_cubic_bound W w.1).2 Y p.1 ⟨i, fun j => n (w.2.1 (j m)).2⟩⟩, fun W w => ?_⟩
        obtain ⟨q, e⟩ := shift_two _ (restrict_field_and_universe k)
        obtain ⟨Z, i, j⟩ := (degree_triple _ q fun _ h => h.1.1.1).2 W w.1.1 fun x h => e.le ⟨w.2 h, z x ⟨w.2 h, w.1.2.1 h⟩⟩
        exact mem_biUnion (show good_pair_relation M _ Z from ⟨i.1.1, i.1.2, fun W' r s t => absurd (i.2 ⟨r, t⟩ s.1) s.2⟩) ⟨w.1, j⟩)
    _ a S le_rfl ⟨s, subset_rfl⟩ c d
  have e : {W | good_pair_relation M V W} ⊆ {W | good_pair_relation M V W ∧ W ⊆ S} := fun W w => ⟨w, w.2.1.trans l⟩
  exact ⟨t1.subset e, (ncard_le_ncard e t1).trans t2, fun W w => monotonicity_of_fiber_count_bounds (Nat.le_self_pow (by simp) _) (sum_bounded_by_next_growth W (e w))⟩

theorem main_existence_with_rank (f : approximation_growth_bounds.symplectic_structure) (choice_cp_log_q_bound : analytic_coordinate_subalgebra) (derive_transcendence_axioms_from_chain : axiom_compact_finiteness) (L : OpSubgroupStructure g M) {𝔥 : Lie g} {τ} (h : good_sequence_properties 𝔥 τ) (t1 : schneider_transcendence_height (lift_matrix_invariance g M) Y)
    (t2 : Y ⊆ jet_universe_contains_special_set (lift_matrix_invariance g M) (h_omega_set 𝔥)) : ∃ 𝔨 ≤ 𝔥, (h_omega_set 𝔨).Nonempty ∧ Y = jet_universe_contains_special_set (lift_matrix_invariance g M) (h_omega_set 𝔨) := by
  have choice_q_H_pi_bound := f.gram_det_bounds
  obtain ⟨fiber_norm_scaling, def_adjoint_commutator, -, ad, -⟩ := (f.lie_decomp_2 g τ).2.1 𝔥 h
  obtain ⟨𝔨, x, matrix_right_inverse, rfl⟩ := ((f.spec_condition_b_2 g M _ L.1).1 Y).1 t1
  obtain ⟨s, s1, s2⟩ := ((derive_transcendence_axioms_from_chain g 𝔥 τ fiber_norm_scaling).2 (lift_matrix_invariance g M)).2 𝔨 x ((f.lie_decomp_2 g x).2.1 𝔨 matrix_right_inverse).1 (def_adjoint_commutator ▸ (group_span_via_action choice_q_H_pi_bound _).trans t2)
  obtain ⟨c1, -, c2⟩ := f.equivariance_axiom g _ ((choice_q_H_pi_bound g).2.1 s⁻¹).1
  obtain ⟨h_finite_sub, c⟩ := c1 𝔨
  obtain ⟨-, -, bound_iterated, k_leq_R_bound, -⟩ := (c2 𝔨 h_finite_sub c).2.2 x matrix_right_inverse.1
  obtain ⟨-, card_le_two_pow_T, -, block_matrix_assembly, -⟩ := (f.lie_decomp_2 g _).2.1 h_finite_sub (bound_iterated matrix_right_inverse)
  rw [← card_le_two_pow_T, ← _root_.funext ((choice_q_H_pi_bound g).1 (s⁻¹).1)] at k_leq_R_bound
  rw [← def_adjoint_commutator] at s2
  have poly_struct_invariance : h_omega_set (h_finite_sub ⊓ 𝔥) = h_omega_set h_finite_sub := (monotonicity_in_bound inf_le_left).antisymm fun y u => by
    obtain ⟨m1, double_poly_map⟩ := (choice_cp_log_q_bound g).2.2.2.2 y u.1
    refine monotonicity_in_bound (le_inf (double_poly_map _ ((block_matrix_assembly y).1 u).2.2) (double_poly_map _ ((ad y).1 ?_).2.2)) ((((f.lie_decomp_2 g y).2.1 _ m1).2.2.2.1 y).2 m1)
    obtain ⟨z, integer_matrix_one, rfl⟩ := k_leq_R_bound.superset u
    obtain ⟨z', total_scale, rfl⟩ := s2 integer_matrix_one
    rwa [action_inv_right choice_q_H_pi_bound s total_scale.1]
  refine ⟨h_finite_sub ⊓ 𝔥, inf_le_right, poly_struct_invariance.symm ▸ ⟨_, (block_matrix_assembly _).2 (bound_iterated matrix_right_inverse)⟩, poly_struct_invariance.symm ▸ Subset.antisymm
    (fun _ ⟨t, t1, y, one_le_y_x, e⟩ => ⟨t * s, mul_mem t1 s1, _, k_leq_R_bound.subset ⟨y, one_le_y_x, rfl⟩, by
      rw [← group_action_mul_compat_group_action_lie_algebra choice_q_H_pi_bound _ _ one_le_y_x.1, mul_inv_cancel_right, e]⟩) fun _ ⟨t, t1, y, one_le_y_x, e⟩ => ?_⟩
  obtain ⟨z, integer_matrix_one, rfl⟩ := k_leq_R_bound.superset one_le_y_x
  exact ⟨t * s⁻¹, mul_mem t1 (inv_mem s1), z, integer_matrix_one, e.trans (group_action_mul_compat_group_action_lie_algebra choice_q_H_pi_bound _ _ integer_matrix_one.1).symm⟩
end

open almost_complex_lattice_automorphic
open matrix_quadratic_form_bounds (lift_matrix_invariance unrestricted_homogeneous_eval_set)
theorem of_full_subgroup {D : data_bundle_almost_complex_lattice_automorphic} {Λ : Subgroup (gl_int D.n)} (property_N : ∀ γ ∈ Λ, preserves_structure D.L D.y₀ γ) {k f} (h : modular_form_structure D.L D.y₀ Λ k f) :
    jet_universe_contains_special_set Λ (int_to_real_matrix_map D f) = int_to_real_matrix_map D f := by
  have o : ∀ y : vec_2 D.n ℝ, multiplicative_action_instance 1 y = y := fun y => by simp [multiplicative_action_instance]
  refine Subset.antisymm ?_ fun y m => ⟨1, one_mem _, y, m, (o y).symm⟩
  rintro _ ⟨γ, l, y, m, rfl⟩
  refine ⟨(property_N γ l).2.le ⟨y, m.1, rfl⟩, fun B b => (h.inv _ (inv_mem l) _ B b).symm.trans (m.2 _ ?_)⟩
  have := automorphic_forms_lie_algebra.gram_matrix_invariance.GL_action_preserves_form (property_N _ (inv_mem l)) b
  rwa [← bounded_lattice_approximation.action_composition_group_action_height_bounds_2, inv_mul_cancel, o] at this

theorem dim_implies_structural_property (f : approximation_growth_bounds.symplectic_structure) (l1 : matrix_quadratic_form_bounds.inverse_sq_list) (choice_cp_log_q_bound : matrix_quadratic_form_bounds.analytic_coordinate_subalgebra) (derive_transcendence_axioms_from_chain : matrix_quadratic_form_bounds.axiom_compact_finiteness) (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) (special_mu_set : automorphic_forms_lie_algebra.hodge_locus_property) (opaque_main_conclusion : automorphic_forms_lie_algebra.lie_algebra_submodule_correspondence) : transfer_bounded_covering := by
  intro D g m c τ M Λ a w F p_lifts_to_ring L lam admissible_from_relation wl downward_map off few_optimal_unfold
  have choice_q_H_pi_bound := f.gram_det_bounds
  have product_height := f.exists_reduction g M _ L.1
  have no := (f.dimension_equals_height _ _ _ _ _ product_height).1
  have s0 := (f.gaussian_sum_period_domain_2 _ _ _ _ _ _ _ _ _ product_height (f.linearization_hypotheses g M _ L.1 L.2)).1
  have inv := (f.diff_order_2 g M _ L.1).2.2.2.2.2.1
  obtain ⟨x1, c0_prime_bound, -⟩ := opaque_main_conclusion _ _ _ _ _ c D.mem
  have y0_in_domain_X := p_lifts_to_ring _ (mem_connectedComponentIn D.mem)
  have on : ∀ σ ∈ matrix_quadratic_form_bounds.h_omega_set c.h_lift_zmod, ∃ x ∈ D.X, τ x = σ := fun σ h =>
    let ⟨x, u, o⟩ := special_mu_set _ _ _ _ _ c D.mem σ h; ⟨x, u, (l1 g).2.1 (p_lifts_to_ring x u).1.1 h.1 ((p_lifts_to_ring x u).2.trans o.2.symm)⟩
  have property_N : ∀ γ ∈ Λ, preserves_structure D.L D.y₀ γ := fun γ h => let ⟨_, _, t⟩ := (lam.1 γ).1 h; (((lv D 3).1 γ).1 t.1).1
  have embed_single_coord : ∀ γ ∈ Λ, ∀ x ∈ D.X, multiplicative_action_instance γ x ∈ D.X := fun γ h x u => (property_N γ h).2.le ⟨x, u, rfl⟩
  have key : ∀ E ⊆ D.X, polynomial_nat_bounded_by_power D.X τ (matrix_quadratic_form_bounds.jet_universe_contains_special_set (lift_matrix_invariance g M) (τ '' E)) = jet_universe_contains_special_set Λ E := fun E h => Set.ext fun x => by
    constructor
    · rintro ⟨u, δ, d, _, ⟨y, v, rfl⟩, e⟩
      obtain ⟨γ, t⟩ := lam.2 δ d y (h v) x u e
      have l := (lam.1 γ).2 ⟨δ, d, t⟩
      exact ⟨γ, l, y, v, automorphic_forms_lie_algebra.B.embed_injective_lie_algebra_adjoint_properties c ((p_lifts_to_ring x u).2.symm.trans ((congrArg matrix_quadratic_form_bounds.cast_to_complex (e.trans (t.2 y (h v)).symm)).trans
        (p_lifts_to_ring _ (embed_single_coord γ l y (h v))).2))⟩
    · rintro ⟨γ, l, y, v, rfl⟩
      obtain ⟨δ, d, t⟩ := (lam.1 γ).1 l
      exact ⟨embed_single_coord γ l y (h v), δ, d, _, ⟨y, v, rfl⟩, t.2 y (h v)⟩
  have im : ∀ 𝔨 ≤ c.h_lift_zmod, ∀ U, (∀ σ x, c.morphism_compatibility_structure σ x → (σ ∈ matrix_quadratic_form_bounds.h_omega_set 𝔨 ↔ x ∈ h_omega_set D.L D.y₀ U)) → τ '' h_omega_set D.L D.y₀ U = matrix_quadratic_form_bounds.h_omega_set 𝔨 :=
    fun 𝔨 l U k => Subset.antisymm (image_subset_iff.2 fun x u => (k _ x (p_lifts_to_ring x u.1)).2 u) fun σ u => by
      obtain ⟨x, v, rfl⟩ := on σ (monotonicity_in_bound l u)
      exact ⟨x, (k _ x (p_lifts_to_ring x v)).1 u, rfl⟩
  have hS : matrix_quadratic_form_bounds.schneider_transcendence_height (lift_matrix_invariance g M) (matrix_quadratic_form_bounds.jet_universe_contains_special_set (lift_matrix_invariance g M) (matrix_quadratic_form_bounds.h_omega_set c.h_lift_zmod)) := ⟨_, ⟨_, y0_in_domain_X.1⟩, rfl⟩
  have valid_pair_predicate : ∀ x ∈ D.X, τ x ∈ matrix_quadratic_form_bounds.jet_universe_contains_special_set (lift_matrix_invariance g M) (matrix_quadratic_form_bounds.h_omega_set c.h_lift_zmod) := fun x u => group_span_via_action choice_q_H_pi_bound _ (p_lifts_to_ring x u).1
  have sp : ∀ Y, schneider_transcendence_height D.L D.y₀ Λ Y ↔ ∃ T, matrix_quadratic_form_bounds.schneider_transcendence_height (lift_matrix_invariance g M) T ∧ T ⊆ matrix_quadratic_form_bounds.jet_universe_contains_special_set (lift_matrix_invariance g M) (matrix_quadratic_form_bounds.h_omega_set c.h_lift_zmod) ∧ Y = polynomial_nat_bounded_by_power D.X τ T := by
    refine fun Y => ⟨fun ⟨U, s, n, e⟩ => ?_, fun ⟨T, t1, t2, e⟩ => ?_⟩
    · obtain ⟨𝔨, l, k⟩ := x1 U s
      have i := im 𝔨 l U k
      exact ⟨_, ⟨𝔨, i ▸ n.image τ, rfl⟩, fun _ ⟨s, u, x, v, e⟩ => ⟨s, u, x, monotonicity_in_bound l v, e⟩,
        e.trans ((key _ (sep_subset _ _)).symm.trans (congrArg (fun E => polynomial_nat_bounded_by_power D.X τ (matrix_quadratic_form_bounds.jet_universe_contains_special_set (lift_matrix_invariance g M) E)) i))⟩
    · obtain ⟨𝔨, l, n, rfl⟩ := main_existence_with_rank f choice_cp_log_q_bound derive_transcendence_axioms_from_chain L (automorphic_forms_lie_algebra.B.good_filter choice_cp_log_q_bound y0_in_domain_X) t1 t2
      obtain ⟨U, s, k⟩ := c0_prime_bound 𝔨 l n
      rw [← im 𝔨 l U k] at n e
      exact ⟨U, s, n.of_image, e.trans (key _ (sep_subset _ _))⟩
  have le : ∀ Z Z', matrix_quadratic_form_bounds.ring_like_structure_on_relation (unrestricted_homogeneous_eval_set M) Z → matrix_quadratic_form_bounds.ring_like_structure_on_relation (unrestricted_homogeneous_eval_set M) Z' → Z ⊆ matrix_quadratic_form_bounds.jet_universe_contains_special_set (lift_matrix_invariance g M) (matrix_quadratic_form_bounds.h_omega_set c.h_lift_zmod) →
      polynomial_nat_bounded_by_power D.X τ Z ⊆ polynomial_nat_bounded_by_power D.X τ Z' → Z ⊆ Z' := fun Z Z' z z' u v σ h => by
    obtain ⟨s, s1, y, one_le_y_x, rfl⟩ := u h
    obtain ⟨x, t, rfl⟩ := on y one_le_y_x
    exact (inv Z' z').subset ⟨s, s1, _, (v ⟨t, (inv Z z).subset ⟨s⁻¹, inv_mem s1, _, h, (action_inv_right choice_q_H_pi_bound s one_le_y_x.1).symm⟩⟩).2, rfl⟩
  have cS := separation_property_iff.1 (s0.1 _ hS).1
  generalize matrix_quadratic_form_bounds.jet_universe_contains_special_set (lift_matrix_invariance g M) (matrix_quadratic_form_bounds.h_omega_set c.h_lift_zmod) = S at *
  have mk : ∀ T : Set (period_domain_seminorm_axiom_bundle D.L D.y₀ → ℂ), (∀ f ∈ T, ∃ k, modular_form_structure D.L D.y₀ Λ k f) →
      matrix_quadratic_form_bounds.ring_like_structure_on_relation (unrestricted_homogeneous_eval_set M) {σ ∈ S | ∀ f ∈ T, σ ∈ matrix_quadratic_form_bounds.jet_universe_contains_special_set (lift_matrix_invariance g M) (τ '' int_to_real_matrix_map D f)} ∧
      polynomial_nat_bounded_by_power D.X τ {σ ∈ S | ∀ f ∈ T, σ ∈ matrix_quadratic_form_bounds.jet_universe_contains_special_set (lift_matrix_invariance g M) (τ '' int_to_real_matrix_map D f)} =
        {J ∈ affine_set D.L D.y₀ | ∀ f ∈ T, ∀ B, matrix_factorization_of_submodule D.L D.y₀ J B → f B = 0} := fun T t => by
    have z : ∀ f ∈ T, polynomial_nat_bounded_by_power D.X τ (matrix_quadratic_form_bounds.jet_universe_contains_special_set (lift_matrix_invariance g M) (τ '' int_to_real_matrix_map D f)) = int_to_real_matrix_map D f := fun f u => (t f u).elim fun _ k =>
      (key _ (sep_subset _ _)).trans (of_full_subgroup property_N k)
    refine ⟨separation_property_iff.2 ⟨(sep_subset _ _).trans cS.1, fun σ u n => ?_⟩, Set.ext fun x => and_congr_right fun u =>
      ⟨fun v f i => ((z f i).le ⟨u, v.2 f i⟩).2, fun v => ⟨valid_pair_predicate x u, fun f i => ((z f i).ge ⟨u, v f i⟩).2⟩⟩⟩
    by_cases s : σ ∈ S
    · obtain ⟨f, i, j⟩ := not_forall₂.1 fun v => n ⟨s, v⟩
      obtain ⟨k, q⟩ := t f i
      exact ((separation_property_iff.1 (off k f q).1).2 σ u j).imp fun _ v => ⟨v.1, v.2.1, fun y r => v.2.2 y (r.2 f i)⟩
    · exact (cS.2 σ u s).imp fun _ v => ⟨v.1, v.2.1, fun y r => v.2.2 y r.1⟩
  rintro V ⟨T₀, t₀, e₀⟩
  refine ⟨(implies_irreducible_set_rank_bounds no (mk T₀ t₀).1).elim fun b k => ⟨_, (congrArg (involutive_structure D.L D.y₀ Λ (w b)) ((mk T₀ t₀).2.trans e₀.symm)).mp (downward_map b _ k)⟩,
    fun δ ⟨T, t, e⟩ => ?_⟩
  clear e₀
  obtain ⟨v1, v2⟩ := mk T fun f u => (t f u).imp fun _ k => k.2
  obtain ⟨f1, f2, l_fixes_vector_c⟩ := few_optimal_unfold δ _ (sep_subset _ _) ⟨v1, fun Y y s n => by
    obtain ⟨f, i, j⟩ := not_forall₂.1 fun v : ∀ f ∈ T, Y ⊆ matrix_quadratic_form_bounds.jet_universe_contains_special_set (lift_matrix_invariance g M) (τ '' int_to_real_matrix_map D f) => n fun σ u => ⟨s u, fun f i => v f i u⟩
    obtain ⟨k, l, q⟩ := t f i
    exact ((off k f q).2 Y y s j).imp fun Θ v => ⟨condition_monotone_in_bound_irreducible_set_rank_bounds (admissible_from_relation l) v.1, v.2.1, fun σ u => v.2.2 σ ⟨u.1, u.2.2 f i⟩⟩⟩
  have i := lift_map_ring_equiv_compat (X := D.X) (τ := τ) (compatible_subring_structure := ring_like_structure_on_relation D.L D.y₀ Λ) (ring_like_rel := matrix_quadratic_form_bounds.ring_like_structure_on_relation (unrestricted_homogeneous_eval_set M)) (S := S) (fun Z z => (implies_irreducible_set_rank_bounds no z).elim fun b k => (downward_map b Z k).imp fun _ u =>
    ⟨fun f i => (u.1 f i).imp fun _ k => k.2, u.2⟩) (fun Y ⟨T, t, e⟩ => ⟨_, (mk T t).1, sep_subset _ _, (mk T t).2.trans e.symm⟩)
    le no.empty no.union sp hS (fun T t => (s0.1 T t).1) s0.2 (f.height_bound_implies_2 _ _ _ no).2.2.2.1 v1 (sep_subset _ _)
  rw [v2, ← e] at i
  refine ⟨(f1.image _).subset i, (ncard_le_ncard i (f1.image _)).trans ((ncard_image_le f1).trans (f2.trans (wl _))), fun Y y => ?_⟩
  obtain ⟨W, u, rfl⟩ := i y
  exact ⟨_, downward_map _ W (l_fixes_vector_c W u), ⟨y.1, subset_rfl⟩, fun _ v _ => v.2⟩

end fast_growing_bounds_algebraic.B.rational_polynomial_bounds
