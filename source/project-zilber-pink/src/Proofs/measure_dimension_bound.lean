import Proofs.subgroup_witness_condition
import Proofs.covering_bound_nonvanishing
import Proofs.group_action_lie_algebra
import Proofs.orbit_closure_finite_action

set_option autoImplicit false
noncomputable section
namespace approximation_growth_bounds.X
open matrix_quadratic_form_bounds MvPolynomial group_action_lie_algebra
variable {g M : ℕ}

theorem rounding_additive_disjoint {ι : Type} {δ : ℕ} (Z : ι → Set (triplet_structure g)) (h : ∀ i, bounded_degree_cut Set.univ M δ (Z i)) (s : Finset ι) :
    bounded_degree_cut Set.univ M (s.card * δ) (⋃ i ∈ s, Z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨{1}, by rintro _ rfl; exact ⟨⟨0, zero_le, isHomogeneous_one _ _⟩, fun _ => trivial⟩, by simp⟩
  | insert a s ha ih =>
    obtain ⟨𝒢, a1, a2⟩ := ih
    obtain ⟨𝒢', bound_iterated, k_leq_R_bound⟩ := h a
    rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem ha, a2, k_leq_R_bound]
    refine ⟨{R | ∃ P ∈ 𝒢, ∃ Q ∈ 𝒢', R = P * Q}, ?_, Set.ext fun τ => ⟨?_, fun c => ?_⟩⟩
    · rintro _ ⟨P, hP, Q, hQ, rfl⟩
      obtain ⟨m, m1, double_poly_map⟩ := (a1 P hP).1
      obtain ⟨n, n1, shift_two⟩ := (bound_iterated Q hQ).1
      exact ⟨⟨m + n, by rw [add_mul, one_mul]; exact add_le_add m1 n1, double_poly_map.mul shift_two⟩, fun _ => trivial⟩
    · rintro (c | c) <;> refine ⟨c.1, ?_⟩ <;> rintro _ ⟨P, hP, Q, hQ, rfl⟩ <;> rw [map_mul]
      exacts [mul_eq_zero_of_right _ (c.2 Q hQ), mul_eq_zero_of_left (c.2 P hP) _]
    · refine or_iff_not_imp_left.2 fun d => ⟨c.1, fun P hP => by_contra fun e => d ⟨c.1, fun Q hQ => ?_⟩⟩
      exact (mul_eq_zero.1 ((map_mul _ P Q).symm.trans (c.2 _ ⟨P, hP, Q, hQ, rfl⟩))).resolve_left e

theorem dimension_bound_for_group_action (f : symplectic_structure) {𝒯} (hl : filtration_pair g M 𝒯) {Γ : Subgroup (multiplicative_submultiplicative g)} (hΓ : ∀ γ : multiplicative_submultiplicative g, approx_mod_integer M γ.1 1 → γ ∈ Γ) {ω R : ℕ}
    (hR : growth_param_conditions R) (hM : M ^ (2 * g) ≤ R) (hM' : M ≤ R) (hω : ω ≤ R) {W : Set (triplet_structure g)} (hW : is_irreducible_component_irreducible_component_dimension_3 (eval_family_on_support Γ) W)
    (hd : sparse_generator_exists Set.univ M (dim (eval_family_on_support Γ) W) ω W) : bounded_degree_cut Set.univ M (iterated_power_tower_bounded_height_finiteness 12 R) W := by
  classical
  have hno := (f.dimension_equals_height _ _ _ _ _ (f.exists_reduction g M 𝒯 hl)).1
  obtain ⟨-, -, hidx, -, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation, hinv, -, -⟩ := f.diff_order_2 g M 𝒯 hl
  have ia : orbit_closure_filter.group_action_on_set_orbit_closure_filter (fun (γ : multiplicative_submultiplicative g) τ => multiplicative_action_instance γ.1 τ) Γ (symm_implies g) := fun τ hτ =>
    ⟨group_action_identity_group_action_lie_algebra_3 f.gram_det_bounds τ, fun γ _ => ⟨group_action_preserves_subset f.gram_det_bounds γ hτ, fun δ _ => group_action_mul_compat_group_action_lie_algebra f.gram_det_bounds δ γ hτ⟩⟩
  have box_projection_property : orbit_closure_filter.finiteness_under_action (fun (γ : multiplicative_submultiplicative g) τ => multiplicative_action_instance γ.1 τ) Γ (symm_implies g) (F.theta_specialization (rational_theta_series M)) := fun W hW =>
    ⟨finite_index_orbit_finiteness f.gram_det_bounds hidx hinv Γ hW, fun γ _ => nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation γ W hW⟩
  obtain ⟨Y, hY, rfl⟩ := orbit_closure_filter.exists_preimage_under_gamma (f.analytic_class_char_2 g M 𝒯 hl Γ hΓ) f.height_bound_implies_2 hno ia box_projection_property hW
  have hs := orbit_closure_filter.filter_set_subset_of_base hY.1
  have e : dim (eval_family_on_support Γ) _ = U.good_dim M Y := orbit_closure_filter.dim_gamma_image_equals_dim (f.analytic_class_char_2 g M 𝒯 hl Γ hΓ) f.height_bound_implies_2 hno ia box_projection_property hY
  rw [e] at hd
  have c := U.dependence_transfer_lemma.covering_bound_with_parameters f.smoothness_lifted_2 f.clifford_identities f.dimension_equals_height f.exists_reduction hl hR hM hω hY fun c => by
    obtain ⟨n, P, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow⟩ := hd c
    exact ⟨n, P, p1, p2, two_pow_le_ack_three, fun τ h => pow_four_le_two_pow τ (orbit_closure_filter.subset_of_union_orbits ia hs h)⟩
  have := Fintype.ofFinite (multiplicative_submultiplicative g ⧸ lift_matrix_invariance g M)
  have st : ∀ s ∈ lift_matrix_invariance g M, ∀ τ ∈ Y, multiplicative_action_instance s.1 τ ∈ Y := fun s h τ h' => (hinv Y hY.1).le ⟨s, h, τ, h', rfl⟩
  obtain ⟨𝒢, a1, a2⟩ := rounding_additive_disjoint (fun q : multiplicative_submultiplicative g ⧸ lift_matrix_invariance g M => multiplicative_action_instance q.out.1 '' Y) (fun q => density_preserved_under_action f.diff_order_2 f.gram_det_bounds hl _ c)
    (Finset.univ.filter fun q => ∃ γ ∈ Γ, q = γ)
  refine ⟨𝒢, fun P h => ?_, Eq.trans (Set.ext fun τ => ?_) a2⟩
  · obtain ⟨⟨n, a, b⟩, d⟩ := a1 P h
    refine ⟨⟨n, a.trans (Le.mul (j := 11) (Le.Le_antitone ((Finset.card_le_univ _).trans
      (Nat.card_eq_fintype_card.symm.trans_le (nR_le_nb f.diff_order_2 f.gram_det_bounds hl))) ?_) (fun _ => le_rfl) hR), b⟩, d⟩
    exact Le.pow (j := 9) (Le.mul (j := 8) (.le_of_le_R hM) (Le.mul (j := 7) .rational_num_bound (Le.pow (j := 5) (.le_of_le_R hM') .rational_num_bound)))
      (.le_of_le_R hM)
  · simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨γ, h, τ', h', rfl⟩
      obtain ⟨s, k⟩ := QuotientGroup.mk_out_eq_mul (lift_matrix_invariance g M) γ
      refine ⟨γ, ⟨γ, h, rfl⟩, _, st _ (inv_mem s.2) τ' h', ?_⟩
      rw [← group_action_mul_compat_group_action_lie_algebra f.gram_det_bounds _ _ (hs h'), k, mul_inv_cancel_right]
    · rintro ⟨_, ⟨γ, h, rfl⟩, τ', h', rfl⟩
      obtain ⟨s, k⟩ := QuotientGroup.mk_out_eq_mul (lift_matrix_invariance g M) γ
      exact ⟨γ, h, _, st _ s.2 τ' h', by rw [k, group_action_mul_compat_group_action_lie_algebra f.gram_det_bounds _ _ (hs h')]⟩

theorem subgroup_witness_condition_from_hypotheses (f : symplectic_structure) (hg : base_data_existence_prop) (h : reduction_axioms) : subgroup_witness_condition :=
  fun g M h0 h1 Γ hΓ V hV δ D K hK hc W hW =>
  dimension_bound_for_group_action f (hg g M h0 h1).compatible_structure_canonical_family hΓ (ω := saturation_set g M δ 1 * D) (Nat.le_add_left _ _)
    (((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _))
    ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
    (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)) hW.1
    fun c => by
      obtain ⟨n, P, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow⟩ := (((h g M h0 h1 Γ hΓ V hV).2 δ D 1 K one_pos hK hc).2.2 W hW).1 c
      exact ⟨n, P, by rwa [Nat.cast_one, div_one, Real.rpow_one, ← Nat.cast_mul] at p1, p2, ⟨two_pow_le_ack_three.1, fun _ => trivial⟩, pow_four_le_two_pow⟩

end approximation_growth_bounds.X
