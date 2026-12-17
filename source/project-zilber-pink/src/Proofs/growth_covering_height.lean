import Proofs.smooth_gluing_deriv_bounds
import Proofs.galois_eigenvalue_adjoint

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace almost_complex_lattice_automorphic.galois_descent_framework.jet_smoothness_height_bounds
open Matrix Complex Filter Topology Set Pointwise
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (zero_mem_V lam_ge_1)
variable {D : data_bundle_almost_complex_lattice_automorphic} {r j : ℕ} {θ : vec_2 D.n ℝ → Fin r → ℂ} {f : function_fin_to_complex D} {p : vec_2 D.n ℝ}

theorem growth_bound_membership_jet_smoothness_height_bounds (h : D.smooth_decay_condition f) (m : ∀ i, (θ · i) ∈ D.tempered_analytic_functions) {C : ℝ} (c0 : 0 ≤ C) (b : ∀ x ∈ D.X, ‖f x‖ ≤ C * (1 + ‖θ x‖) ^ j) :
    f ∈ D.tempered_analytic_functions := by
  choose B n e using fun i => (m i).2
  refine ⟨h, C * (1 + ∑ i, |B i|) ^ j, (∑ i, n i) * j, fun x hx => (b x hx).trans ?_⟩
  rw [mul_assoc, pow_mul, ← mul_pow, add_mul, one_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add (one_le_pow₀ (lam_ge_1 x))
    ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (e i x hx).trans (mul_le_mul ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |B i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))) (pow_le_pow_right₀ (lam_ge_1 x)
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))) (by positivity) (by positivity)))) j) c0
theorem feasible_set_def {r₀ l : ℝ} {𝒜 : Set (sq_matrix D.n ℚ)} (height_zero_real : 0 < r₀) (l1 : 1 < l)
    (matrix_map_subtype : ∀ r ≥ r₀, reindex_family_via_equiv_structure_transfer_via_reindexing D p (l * r) ⊆ ⋃ a ∈ 𝒜, (map_to_real_x a).mulVec '' reindex_family_via_equiv_structure_transfer_via_reindexing D p r) :
    ∀ y ∈ D.X, ∀ᶠ m : ℕ in atTop, ∃ w ∈ 𝒜 ^ m, ∃ x ∈ reindex_family_via_equiv_structure_transfer_via_reindexing D p r₀, map_to_real_x w *ᵥ x = y := by
  have k : ∀ m : ℕ, ∀ y ∈ reindex_family_via_equiv_structure_transfer_via_reindexing D p (l ^ m * r₀), ∃ w ∈ 𝒜 ^ m, ∃ x ∈ reindex_family_via_equiv_structure_transfer_via_reindexing D p r₀, map_to_real_x w *ᵥ x = y := fun m => by
    induction m with
    | zero => exact fun y h => ⟨1, by simp, y, by simpa using h, by rw [L.coe_matrix_one, one_mulVec]⟩
    | succ m ih =>
      intro y h
      rw [pow_succ', mul_assoc] at h
      obtain ⟨a, q, x, h', rfl⟩ := mem_iUnion₂.1 (matrix_map_subtype _ (le_mul_of_one_le_left height_zero_real.le (one_le_pow₀ l1.le)) h)
      obtain ⟨w, s, x, t, rfl⟩ := ih x h'
      exact ⟨a * w, pow_succ' 𝒜 m ▸ Set.mul_mem_mul q s, x, t, by rw [L.rat_det_mul, mulVec_mulVec]⟩
  exact fun y hy => (((tendsto_pow_atTop_atTop_of_one_lt l1).atTop_mul_const height_zero_real).eventually_gt_atTop _).mono
    fun m h => k m y ⟨hy, h⟩
theorem property_closed_under_tuples {S : Set (sq_matrix D.n ℚ)} (o : degree_bound_transfer D 1) (h : ∀ a ∈ S, degree_bound_transfer D a) (m : ℕ) : ∀ w ∈ S ^ m, degree_bound_transfer D w := by
  induction m with
  | zero => exact fun w q => (Set.mem_one.1 (pow_zero S ▸ q)).symm ▸ o
  | succ m ih =>
    rw [pow_succ]
    rintro _ ⟨a, s, b, t, rfl⟩
    exact galois_eigenvalue_adjoint_action.character_mul_homomorphism (ih a s) (h b t)

theorem nat_mul_exp_sub_one_le (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (over_matrix_identity : jet_bundle_axioms) (cast_to_complex : trivial_spectrum) (minimal_primes_degree_bound : analytic_function_axioms) (rk : jet_polynomial_factorization) (p_lifts_to_ring : local_jet_extension_axioms) (mul_e2_eq_self : contractible_trace_balls_covering) (k_leq_R_bound : ball_system_axioms) (field_special_element_in_closure : F.special_element_in_closure)
    (el : group_action_closure_axioms) (t_is_divisible_by_p : local_jacobian_extension) (e1 : global_jacobian_gluing) : global_jacobian_with_equivalence := by
  intro D K k r θ B ι _ j f 𝒢 Q hf g1 g2 q_bracket_bound pm_identity
  obtain ⟨p, -, hp⟩ := closure_nonempty_iff.1 ⟨_, (field_special_element_in_closure D).2.2 ⊤ _ ⟨zero_mem_V, fun _ _ _ _ => trivial, L.mem_real_span_top⟩⟩
  obtain ⟨U, u, R⟩ := t_is_divisible_by_p D K k r θ B p hp
  obtain ⟨r₀, l, n, l1, sub, 𝒜, a1, a2, a3, matrix_map_subtype⟩ := (mul_e2_eq_self D p hp.1).2.2.2 U u
  have submonoid_element_is_nonsingular := fun g (h : degree_bound_transfer D g) => galois_descent_framework.K.rational_matrix_to_real_group h.1
  have inv_apply_2 : ∀ g, degree_bound_transfer D g → ∀ x, map_to_real_x g⁻¹ *ᵥ map_to_real_x g *ᵥ x = x := fun g h x => by
    rw [mulVec_mulVec, mul_eq_one_comm.1 (galois_descent_framework.K.rational_matrix_inverse_product h.1), one_mulVec]
  have wd := feasible_set_def ((Nat.cast_nonneg _).trans_lt n) l1 matrix_map_subtype
  obtain ⟨m, h1, h2⟩ := (((eventually_all_finite g1).2 fun g q => wd _ ((submonoid_element_is_nonsingular g (g2 g q)).2 p hp.1)).and
    ((eventually_all_finite q_bracket_bound).2 fun q h => wd q (pm_identity q h).1)).exists
  choose! w w_of_EE_identity x x1 c0_prime_bound using h1
  choose! v v1 z integer_matrix_one total_scale using h2
  have bound_q_P := property_closed_under_tuples (a3 1 a2).1 (fun a h => (a3 a h).1) m
  obtain ⟨S, s0, s1, s, s2⟩ : ∃ S : Set (sq_matrix D.n ℚ), S.Finite ∧ 𝒜 ⊆ S ∧ (∀ a ∈ S, degree_bound_transfer D a ∧ map_to_real_x a *ᵥ p ∈ reindex_family_via_equiv_structure_transfer_via_reindexing D p r₀) ∧
      𝒢 ⊆ S ^ (m + 1) := by
    refine ⟨_, a1.union (g1.image fun g => (w g)⁻¹ * g), subset_union_left, ?_, fun g h => ?_⟩
    · rintro _ (h | ⟨g, h, rfl⟩)
      · exact a3 _ h
      · exact ⟨galois_eigenvalue_adjoint_action.character_mul_homomorphism (galois_eigenvalue_adjoint_action.is_unit_inverse (bound_q_P _ (w_of_EE_identity g h))) (g2 g h), by
          rw [L.rat_det_mul, ← mulVec_mulVec, ← c0_prime_bound g h, inv_apply_2 _ (bound_q_P _ (w_of_EE_identity g h))]; exact x1 g h⟩
    · rw [pow_succ]
      exact ⟨_, pow_subset_pow_left subset_union_left (w_of_EE_identity g h), _, .inr ⟨g, h, rfl⟩, (mul_assoc _ _ _).symm.trans (by
        rw [galois_eigenvalue_adjoint_action.unit_mul_inv_eq_one_galois_eigenvalue_adjoint_action (bound_q_P _ (w_of_EE_identity g h)), one_mul])⟩
  have shift_preserves_span_pair := property_closed_under_tuples (a3 1 a2).1 fun a h => (s a h).1
  have up : ∀ i ≤ m + 1, S ^ i ⊆ S ^ (m + 1) := fun i => pow_subset_pow_right (s1 a2)
  have : ∀ i : ℕ, (S ^ i).Finite := fun i => by
    induction i with
    | zero => exact pow_zero S ▸ finite_one
    | succ i ih => exact pow_succ S i ▸ ih.mul s0
  have := (this (m + 1)).fintype
  obtain ⟨J, F, delta_x_expansion_sum, delta_eq_difference, f1, f2⟩ : ∃ (J : Fin r ⊕ ι → ℕ) (F : Fin r ⊕ ι → function_fin_to_complex D), (∀ i, k * J (.inl i) = k) ∧ (∀ i, J (.inr i) = j i) ∧
    (∀ i, F (.inl i) = (θ · i)) ∧ ∀ i, F (.inr i) = f i := ⟨Sum.elim (fun _ => 1) j, Sum.elim (fun i => (θ · i)) f,
      fun _ => mul_one k, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have r1 : ∀ a, finite_generation_bound D (k * J a) (F a) := by
    rintro (i | i)
    · rw [delta_x_expansion_sum, f1]; exact module_finite_bound cn B i
    · rw [delta_eq_difference, f2]; exact hf i
  have r2 := fun a : ↥(S ^ (m + 1)) × (Fin r ⊕ ι) => path_bound_pair rk K B (dvd_mul_right _ _) (r1 a.2) (shift_preserves_span_pair _ _ a.1.2)
  obtain ⟨op, one_le_two_pow_nat, -⟩ := k_leq_R_bound D p hp.1 r₀
  have p0 := (one_le_two_pow_nat n).1
  refine (R _ _ _ S r2 s0 (fun a h => ⟨(s a h).1, sub (s a h).2⟩) (z '' Q) (image_subset_iff.2 fun q h => sub (integer_matrix_one q h))
    (q_bracket_bound.image _) (forall_mem_image.2 fun q h => ?_)).mono fun σ ⟨θ', F', h⟩ => ?_
  · obtain ⟨α, a, -⟩ := ((el D).1 q (pm_identity q h)).2.1 0 (zero_mem _) _ univ_mem
    have := (galois_eigenvalue_adjoint_action.conjugation_preserves_relation_galois_eigenvalue_adjoint_action (galois_eigenvalue_adjoint_action.is_unit_inverse (bound_q_P _ (v1 q h))) a).2.1
    rwa [show map_to_real_x (v q)⁻¹ *ᵥ q = z q from (congrArg _ (total_scale q h)).symm.trans (inv_apply_2 _ (bound_q_P _ (v1 q h)) _)] at this
  obtain ⟨c, ⟨rfl, rfl, abs_le_one_cases⟩, -, main_result_step_three, linear_bound_coefficient⟩ := h p (sub p0)
  obtain ⟨θ₁, t1, t2, sum_bounded_by_next_growth⟩ := e1 D K k r θ B c θ' r₀ l 𝒜 n l1 a1 a2 abs_le_one_cases (fun a q => ⟨(a3 a q).1, (a3 a q).2,
    (linear_bound_coefficient rfl a (s1 q)).1⟩) matrix_map_subtype fun x q => (h x (sub q)).imp fun d a => a.1
  obtain ⟨Φ, eval_alg_hom, alg_hom_def⟩ := p_lifts_to_ring D K k r θ B c θ₁ D.X _ _ _ D_DX (mul_e2_eq_self D _ hp.1).2.1 sum_bounded_by_next_growth hp.1 (shift_le_x.congr_pred over_matrix_identity ⟨rfl, rfl, abs_le_one_cases⟩ op p0 t1).2.2 r2
  have hΦ : ∀ a, ∀ x ∈ D.X, analytic_at_point_galois_descent_framework D (Φ a) x := fun a x q => (alg_hom_def x q).elim fun d e => e.1.2.1 ▸ jet_implies over_matrix_identity (e.2 a)
  have e0 : ∀ a, EqOn (F' a) (Φ a) (reindex_family_via_equiv_structure_transfer_via_reindexing D c.y' r₀) := fun a => (minimal_primes_degree_bound D _).2.2 _ _ op
    (inter_self (reindex_family_via_equiv_structure_transfer_via_reindexing D c.y' r₀) ▸ (mul_e2_eq_self D _ hp.1).2.2.1 _ hp.1 r₀) (fun y q => ⟨(h y (sub q)).elim fun d e =>
      e.1.2.1 ▸ jet_implies over_matrix_identity (e.2.2.1 a), hΦ a y q.1⟩) _ p0 ((relation_B_unique over_matrix_identity (main_result_step_three a)).1 (eval_alg_hom a))
  have o : 1 ∈ S ^ (m + 1) := one_mem_pow (s1 a2)
  have s1' : ∀ w φ, EqOn (fiber_set_bounded_dependence_structure D (map_to_real_x 1) w φ) φ D.X := fun w φ y q => L.coe_matrix_one.symm ▸ galois_descent_framework.K.identity_group_action_invariance_and_polynomial_algebra cn q
  have E : ∀ a, ∀ i ≤ m + 1, ∀ u ∈ S ^ i, ∀ hu, EqOn (Φ (⟨u, hu⟩, a)) (fiber_set_bounded_dependence_structure D (map_to_real_x u) (k * J a) (Φ (⟨1, o⟩, a))) D.X := fun a i => by
    induction i with
    | zero =>
      intro _ u q hu
      obtain rfl := Set.mem_one.1 (pow_zero S ▸ q)
      exact (s1' _ _).symm
    | succ i ih =>
      rw [pow_succ S i]
      rintro le _ ⟨u, q, b, t, rfl⟩ hu y hy
      have hu' := up i (Nat.le_of_succ_le le) q
      have bool_flag_fin4 := submonoid_element_is_nonsingular b (s b t).1
      have e : ∀ φ, EqOn (fiber_set_bounded_dependence_structure D (map_to_real_x b) (k * J a) (fiber_set_bounded_dependence_structure D (map_to_real_x u) (k * J a) φ)) (fiber_set_bounded_dependence_structure D (map_to_real_x (u * b)) (k * J a) φ) D.X :=
        fun φ y q => (L.rat_det_mul u b).symm ▸ galois_descent_framework.K.composition_law_group_action_invariance_and_polynomial_algebra cn _ bool_flag_fin4 q
      exact ((minimal_primes_degree_bound D _).2.2 _ _ D_DX isPreconnected_connectedComponentIn (fun y q => ⟨hΦ _ y q, (alg_hom_def _ (bool_flag_fin4.2 y q)).elim fun d e =>
        group_action_jet_smoothness cn over_matrix_identity cast_to_complex bool_flag_fin4 q e.1.2.1 (e.2 (⟨u, hu'⟩, a))⟩) _ hp.1 (((relation_B_unique over_matrix_identity (eval_alg_hom (⟨_, hu⟩, a))).1 (j_invariant_like over_matrix_identity ((linear_bound_coefficient rfl b t).2 (⟨u, hu'⟩, a))
          (e _))).trans (iterated_deriv_congr bool_flag_fin4 ((e0 _).eventuallyEq_of_mem (op _ (s b t).2).2))) hy).trans
        ((congrArg (· / _) (ih (Nat.le_of_succ_le le) u q hu' (bool_flag_fin4.2 y hy))).trans (e _ hy))
  have M : ∀ a, Φ (⟨1, o⟩, a) ∈ D.tempered_analytic_functions := fun a => (int over_matrix_identity rk B (r2 (⟨1, o⟩, a)) c.σ).elim fun C b =>
    growth_bound_membership_jet_smoothness_height_bounds ((minimal_primes_degree_bound D _).1.2 (hΦ _)) t2 b.1 fun x q => (alg_hom_def x q).elim fun d e => b.2 x d _ _ e.1 (e.2 _)
  have A : ∀ d : compatible_data D, (∀ a, K.J d (k * J a) (F a) (Φ (⟨1, o⟩, a))) → K.flat_up_to_order d k θ (fun x i => Φ (⟨1, o⟩, .inl i) x) ∧
      ∀ i, K.J d (k * j i) (f i) (Φ (⟨1, o⟩, .inr i)) := fun d e =>
    ⟨fun i => by simpa only [delta_x_expansion_sum, f1] using e (.inl i), fun i => by simpa only [delta_eq_difference, f2] using e (.inr i)⟩
  refine ⟨fun x i => Φ (⟨1, o⟩, .inl i) x, fun i => Φ (⟨1, o⟩, .inr i), fun i => M _, fun i => M _, fun y hy => ?_⟩
  obtain ⟨d, d1, d2⟩ := alg_hom_def y hy
  have d3 := A d fun a => j_invariant_like over_matrix_identity (d2 (⟨1, o⟩, a)) (s1' _ _)
  refine ⟨?_, d, ⟨d1.1, d1.2.1, d3.1⟩, d3.2, fun g q => ?_⟩
  · by_cases q : y ∈ Q
    · obtain ⟨d, ⟨bound_iterated, k_leq_R_bound, -⟩, card_le_two_pow_T, block_matrix_assembly, -⟩ := h _ (sub (integer_matrix_one y q))
      have boolean_component_weight := up m m.le_succ (pow_subset_pow_left s1 (v1 y q))
      have int_to_real_add_hom := submonoid_element_is_nonsingular _ (shift_preserves_span_pair _ _ boolean_component_weight)
      obtain ⟨e, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, u4⟩ := group_action_jet_inverse_transfer (K := K) cn over_matrix_identity cast_to_complex int_to_real_add_hom d
      have := A e fun a => real_part_of_2i_mu over_matrix_identity (u4 _ _ _ (real_part_of_2i_mu over_matrix_identity (block_matrix_assembly (⟨_, boolean_component_weight⟩, a)) op (k_leq_R_bound.symm ▸ integer_matrix_one y q) fun x t =>
        (e0 _ t).trans (E a _ le_rfl _ boolean_component_weight boolean_component_weight t.1))) D_DX e.ok.2.1 (lift_factorization_existence cn int_to_real_add_hom)
      exact ⟨e, ⟨u1.trans bound_iterated, by rw [triple_product_of_t_minus_one_is_zero, k_leq_R_bound, total_scale y q], this.1⟩, fun _ => by rw [double_submodule_via_product, card_le_two_pow_T ⟨y, q, rfl⟩, total_scale y q], this.2⟩
    · exact ⟨d, ⟨d1.1, d1.2.1, d3.1⟩, fun t => (q t).elim, d3.2⟩
  · have := fun a => real_part_of_2i_mu over_matrix_identity (d2 (⟨g, s2 q⟩, a)) D_DX d.ok.2.1 (E a _ le_rfl g (s2 q) _)
    exact ⟨fun i => by have := this (.inl i); rwa [delta_x_expansion_sum, f1] at this, fun i => by simpa only [delta_eq_difference, f2] using this (.inr i)⟩

end almost_complex_lattice_automorphic.galois_descent_framework.jet_smoothness_height_bounds
