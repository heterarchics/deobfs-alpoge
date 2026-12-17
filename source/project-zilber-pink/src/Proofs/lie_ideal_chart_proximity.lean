import Proofs.valuation_projection_bounds
import Proofs.valuation_property_template

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open fast_growing_bounds_algebraic.X
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity
open Matrix
section
variable {n : ℕ} (L : structure_alt_jac n) {K : Type} [Field K] [CharZero K] (v : Val K)
end
theorem opaque_main_theorem_weight_decomposition_proximity [fast_growing_bounds_algebraic.T.Sc] (hG : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.axiom_set_for_main_theorem) (hE : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.unipotent_surjection_statement) (hU : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.filtered_lifting_statement) : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.lie_ideal_chart_cover_axioms_bundle := by
  intro c
  obtain ⟨shifted_distance_log_sum_bound, h_obtained_16⟩ := hG c
  obtain ⟨extend_graph_with_multiplicities, hCE⟩ := hE c
  obtain ⟨closure_weighted_set, h_approx_9⟩ := hU c
  refine ⟨2 * closure_weighted_set + 2 * shifted_distance_log_sum_bound + 2, ?_⟩
  intro n L K _ _ v b h_theta_param V h r Q I hz hh hV h_not_in_ideal_2 h0 P_holds_for_algebra_map h_scaling hQ
  have hb := bound_at_least_one_weight_decomposition_proximity L v h_theta_param
  have hp : ∀ k : ℕ, 1 ≤ b ^ k := fun k => one_le_pow₀ hb
  have hp0 : ∀ k : ℕ, 0 ≤ b ^ k := fun k => by linarith [hp k]
  have hle : ∀ k ≤ 2 * closure_weighted_set + 2 * shifted_distance_log_sum_bound + 2, b ^ k * r < 1 := fun k hk =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb hk) h0) P_holds_for_algebra_map
  have holo_deriv_eq := h_obtained_16 n L K v b h_theta_param h hz hh
  obtain ⟨h_unipotent_radical_subgroup, -, -⟩ := hCE n L K v b h_theta_param
  have neg_mem_2 : ∀ x ∈ V, ad L K h *ᵥ x ∈ V := fun x hx => hV h h_not_in_ideal_2 x hx
  obtain ⟨pi_ne_zero_3, h_mem_10, h_obtain_third_2, iic_result⟩ := holo_deriv_eq (Set.Iic 0)
  obtain ⟨hq_witness, -, h_third_component_10, h_gen_diff_sep⟩ := hQ 0 h_scaling
  let f : Q 0 →ₗ[K] (V ⊓ lo L h 0 : Submodule K (vec_2 n K)) :=
    { toFun := fun x => ⟨pi_ne_zero_3 *ᵥ x.1, adjoin_preserves_submodule neg_mem_2 h_mem_10 (hq_witness x.2), projection_maps_into_low_weight L iic_result hz _⟩
      map_add' := fun x y => by ext1; simp [mulVec_add]
      map_smul' := fun a x => by ext1; simp [mulVec_smul] }
  have finj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hx' : pi_ne_zero_3 *ᵥ x.1 = 0 := congrArg Subtype.val hx
    have : x.1 = 0 := approximation_implies_zero L v iic_result h_obtain_third_2 (hp shifted_distance_log_sum_bound) hx' h0 (hle shifted_distance_log_sum_bound (by omega))
      (fun s s0 hs => by obtain ⟨y, hy, -, hy2⟩ := h_third_component_10 x.1 x.2 s s0 hs; exact ⟨y, hy, hy2⟩)
    exact Subtype.ext this
  have h_inj_iff_surj : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (le_antisymm (LinearMap.finrank_le_finrank_of_injective finj) h_gen_diff_sep)).1 finj
  have height_bound_with_discriminant_height_and_lattice_definitions : h ∈ V ⊓ lo L h 0 := ⟨h_not_in_ideal_2, wt_le_lo L h 0 ((weight_space_eigenvalue_characterization L).2 (by rw [almost_complex_lattice_automorphic.L.ad_self_zero]; simp))⟩
  obtain ⟨q0, zero_character_bounded_denominator⟩ := h_inj_iff_surj ⟨h, height_bound_with_discriminant_height_and_lattice_definitions⟩
  have h_res_eq_zero : pi_ne_zero_3 *ᵥ q0.1 = h := congrArg Subtype.val zero_character_bounded_denominator
  set m := q0.1 - h with hm
  have h_support_subset_4 : m ∈ V := V.sub_mem (hq_witness q0.2) h_not_in_ideal_2
  have floor_log_pos : m ∈ lo L (-h) (-1) := by
    have := residual_in_complementary_weight L iic_result hz q0.1; rw [h_res_eq_zero] at this; simpa using this
  have hmb : OpSubgroupStructure v (b ^ (shifted_distance_log_sum_bound + 1) * r) m := by
    obtain ⟨s, s0, hs, exists_orthogonal_nilpotent_element⟩ := exists_minimal_valuation v q0.1
    obtain ⟨y, hy, -, hy2⟩ := h_third_component_10 q0.1 q0.2 s s0 hs
    have monomial_degree_lt : m = (1 - pi_ne_zero_3) *ᵥ (q0.1 - y) := by
      rw [sub_mulVec, one_mulVec, mulVec_sub, h_res_eq_zero, projection_fixes_low_weight L iic_result hy, hm]; abel
    have hm1 : OpSubgroupStructure v (b ^ shifted_distance_log_sum_bound * (r * s)) m := by
      rw [monomial_degree_lt]; exact (complement_projection_bound v h_obtain_third_2 (hp shifted_distance_log_sum_bound)).fin_enum_to_poly_ring hy2 (hp0 _) (mul_nonneg h0 s0)
    have quadratic_form_bound_by_rank : s ≤ b := by
      have hq : OpSubgroupStructure v (max b (b ^ shifted_distance_log_sum_bound * (r * s))) q0.1 := by
        have : q0.1 = h + m := by rw [hm]; abel
        rw [this]
        exact OpSubgroupStructure.add (vec_val_monotone_radius v hh (le_max_left _ _)) (vec_val_monotone_radius v hm1 (le_max_right _ _))
      have := exists_orthogonal_nilpotent_element _ (le_trans (by linarith) (le_max_left _ _)) hq
      rcases le_total b (b ^ shifted_distance_log_sum_bound * (r * s)) with hc | hc
      · rw [max_eq_right hc] at this
        have hlt := hle shifted_distance_log_sum_bound (by omega)
        nlinarith
      · rw [max_eq_left hc] at this; exact this
    refine vec_val_monotone_radius v hm1 ?_
    calc b ^ shifted_distance_log_sum_bound * (r * s) ≤ b ^ shifted_distance_log_sum_bound * (r * b) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left quadratic_form_bound_by_rank h0) (hp0 shifted_distance_log_sum_bound)
      _ = b ^ (shifted_distance_log_sum_bound + 1) * r := by ring
  set multiplicative_theta_operator_algebra := b ^ (shifted_distance_log_sum_bound + 1) * r with hrm
  have h_pow_nonneg_2 : 0 ≤ multiplicative_theta_operator_algebra := mul_nonneg (hp0 _) h0
  have h_mult_invariant_le : ∀ k ≤ 2 * closure_weighted_set + shifted_distance_log_sum_bound + 1, b ^ k * multiplicative_theta_operator_algebra ≤ b := by
    intro k hk
    have : b ^ k * multiplicative_theta_operator_algebra = b ^ (k + shifted_distance_log_sum_bound + 1) * r := by rw [hrm]; ring
    rw [this]; linarith [hle (k + shifted_distance_log_sum_bound + 1) (by omega)]
  obtain ⟨hA, -⟩ := h_approx_9 n L K v b h_theta_param V h multiplicative_theta_operator_algebra hz hh hV h_not_in_ideal_2 h_pow_nonneg_2 (by simpa using h_mult_invariant_le 0 (by omega))
  obtain ⟨u, hu1, hu2⟩ := hA m ⟨h_support_subset_4, floor_log_pos⟩ hmb
  have hB := (h_approx_9 n L K v b h_theta_param V h (b ^ closure_weighted_set * multiplicative_theta_operator_algebra) hz hh hV h_not_in_ideal_2 (mul_nonneg (hp0 _) h_pow_nonneg_2) (h_mult_invariant_le closure_weighted_set (by omega))).2
  obtain ⟨huG, select_local_pick_structure, u_inv_in_o, -, -, -⟩ := hB u hu1
  obtain ⟨-, h_eventually_ne, -, h_bound_67, -, -⟩ := hB u⁻¹ u_inv_in_o
  set δ := b ^ closure_weighted_set * (b ^ closure_weighted_set * multiplicative_theta_operator_algebra) with hδ
  have h_exp_eq_2 : δ = b ^ (2 * closure_weighted_set + shifted_distance_log_sum_bound + 1) * r := by rw [hδ, hrm]; ring
  have h_delta_nonneg_3 : 0 ≤ δ := by rw [h_exp_eq_2]; exact mul_nonneg (hp0 _) h0
  have hδ1 : δ ≤ 1 := by rw [h_exp_eq_2]; linarith [hle (2 * closure_weighted_set + shifted_distance_log_sum_bound + 1) (by omega)]
  have h_mul_nonneg_2 : r ≤ δ := by rw [h_exp_eq_2]; nlinarith [hp (2 * closure_weighted_set + shifted_distance_log_sum_bound + 1)]
  have delta_eq_pderiv : b ^ shifted_distance_log_sum_bound * δ < 1 := by
    rw [h_exp_eq_2, ← mul_assoc, ← pow_add]; exact hle _ (by omega)
  have lifting_integrality : lifting_condition_integrality_embedding_bounded v 1 u.1 := unit_bound_trivial v select_local_pick_structure hδ1
  have h_lifting_condition : lifting_condition_integrality_embedding_bounded v 1 (u⁻¹).1 := unit_bound_trivial v h_eventually_ne hδ1
  have h_mu_bound_2 : almost_complex_lattice_automorphic.L.parabolic_automorphism_structure L (u⁻¹).1 := ((Submonoid.mem_units_iff _ _).1 (h_unipotent_radical_subgroup ((unipotent_radical_subgroup L K).inv_mem huG)).1).1
  refine ⟨u, bound_monotone_in_radius_weight_decomposition_proximity L v hu1 ?_, fun i hi => ?_⟩
  · have : b ^ closure_weighted_set * multiplicative_theta_operator_algebra = b ^ (closure_weighted_set + shifted_distance_log_sum_bound + 1) * r := by rw [hrm]; ring
    rw [this]; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀        hb (by omega)) h0
  obtain ⟨term_ccpivc, h_q_bound_6, h_intro_52, hq_exists⟩ := hQ i hi
  obtain ⟨πi, h_pi_3, term_cqotkm, h_pi_7⟩ := holo_deriv_eq (Set.Iic i)
  set W := (Q i).map (u⁻¹).1.mulVecLin with hW
  have prod_pow_in_set : ∀ x, x ∈ W ↔ u.1 *ᵥ x ∈ Q i := by
    intro x; constructor
    · rintro ⟨q, hq, rfl⟩; simpa [mulVec_mulVec] using hq
    · intro hx; exact ⟨u.1 *ᵥ x, hx, by simp [mulVec_mulVec]⟩
  have hWV : W ≤ V := by
    intro x hx
    rw [prod_pow_in_set] at hx
    have : x = (u⁻¹).1 *ᵥ (u.1 *ᵥ x) := by simp [mulVec_mulVec]
    rw [this, ← h_bound_67]
    exact Submodule.mem_map_of_mem (term_ccpivc hx)
  have u_degree_bound : (u⁻¹).1 *ᵥ q0.1 = h := by
    have : q0.1 = u.1 *ᵥ h := by rw [hu2, hm]; abel
    rw [this, mulVec_mulVec]; simp
  have h_ad_invariant : ∀ x ∈ W, ad L K h *ᵥ x ∈ W := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := hx
    refine ⟨ad L K q0.1 *ᵥ q, h_q_bound_6 q0.1 q0.2 q hq, ?_⟩
    simp only [Matrix.mulVecLin_apply]
    rw [← u_degree_bound, mulVec_mulVec, h_mu_bound_2 q0.1, ← mulVec_mulVec]
  have id_decomposition : W ≤ lo L h i := by
    intro x hx
    have hpx : πi *ᵥ x ∈ W := adjoin_preserves_submodule h_ad_invariant h_pi_3 hx
    have h_witness_93 : x - πi *ᵥ x ∈ W := W.sub_mem hx hpx
    have norm_nonneg_z : πi *ᵥ (x - πi *ᵥ x) = 0 := by rw [mulVec_sub, projection_idempotent_weight_decomposition_proximity L h_pi_7 hz, sub_self]
    have z_decomposition : x - πi *ᵥ x = 0 := by
      refine approximation_implies_zero L v h_pi_7 term_cqotkm (hp shifted_distance_log_sum_bound) norm_nonneg_z h_delta_nonneg_3 delta_eq_pderiv (fun s s0 hs => ?_)
      have hq := (prod_pow_in_set _).1 h_witness_93
      have hsq : OpSubgroupStructure v s (u.1 *ᵥ (x - πi *ᵥ x)) := by simpa using lifting_integrality.fin_enum_to_poly_ring hs zero_le_one s0
      obtain ⟨y, hy, unique_derivation_implies_homogeneous_irreducibility, hy2⟩ := h_intro_52 _ hq s s0 hsq
      refine ⟨y, hy, ?_⟩
      have e : x - πi *ᵥ x - y = (u⁻¹).1 *ᵥ (u.1 *ᵥ (x - πi *ᵥ x) - y) + ((u⁻¹).1 - 1) *ᵥ y := by
        rw [mulVec_sub, mulVec_mulVec, sub_mulVec, one_mulVec]
        simp only [Units.inv_mul, one_mulVec]; abel
      rw [e]
      refine OpSubgroupStructure.add (vec_val_monotone_radius v (h_lifting_condition.fin_enum_to_poly_ring hy2 zero_le_one (mul_nonneg h0 s0)) ?_) (h_eventually_ne.fin_enum_to_poly_ring unique_derivation_implies_homogeneous_irreducibility h_delta_nonneg_3 s0)
      nlinarith
    have : x = πi *ᵥ x := by rw [← sub_eq_zero]; exact z_decomposition
    rw [this]; exact projection_maps_into_low_weight L h_pi_7 hz _
  have hinj : Function.Injective (u⁻¹).1.mulVecLin := fun a b hab => by
    have := congrArg (u.1 *ᵥ ·) hab
    simpa [mulVec_mulVec] using this
  have hfin : Module.finrank K W = Module.finrank K (Q i) :=
    (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj (Q i))).symm
  have h_t_prop : W = V ⊓ lo L h i := Submodule.eq_of_le_of_finrank_le (le_inf hWV id_decomposition) (hq_exists.trans hfin.ge)
  rw [← h_t_prop, hW, ← Submodule.map_comp]
  have : u.1.mulVecLin ∘ₗ (u⁻¹).1.mulVecLin = LinearMap.id := LinearMap.ext fun x => by simp [mulVec_mulVec]
  rw [this, Submodule.map_id]
end almost_complex_lattice_automorphic.weight_decomposition_proximity
