import Proofs.modular_property_commutant

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.group_action_analytic_chart_data.valuation_ring_existence
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.H almost_complex_lattice_automorphic.group_action_analytic_chart_data.Ab
open almost_complex_lattice_automorphic.bounded_lattice_approximation (embedding_mul_vec integral_form_monotone)
open almost_complex_lattice_automorphic.transfer_structure_congruence (commutator_set)
open almost_complex_lattice_automorphic.transfer_structure_congruence.integral_lift_result (mem_annihilator_iff_mul_vec adjoint_commutes_with_coe)
open matrix_quadratic_form_bounds.number_theoretic_transfer (shift_le_out sub_module_closure_inductive)
open matrix_quadratic_form_bounds.number_theoretic_transfer.G (bound_mono_real norm_bound_identity)
open automorphic_transfer_framework (lie_bracket_decomposition)

theorem bounded_order_element_existence (lv : F.theta_abelian_variety_heights) (scaled_sum_in_span : subvariety_rank_equivalence) (cg : automorphic_transfer_framework.bounded_prime_divisibility) (D : data_bundle_almost_complex_lattice_automorphic) : ∃ c : ℕ, ∀ (G H : Type) [Group G] [Group H] (ρ : Bool → G →* D.tag_of 3) 𝒯,
    compatible_family_truncated_gauge_approximation ρ 𝒯 → ∀ s ∈ 𝒯, ∀ (σ σ' : H →* D.tag_of 3) (A : Set H) y (B : ℝ) U N v x, 2 ≤ B → shift_le_out B y → approx_condition_A σ A B → approx_condition_A σ' A B → D.compatible_tau_lie U (s false) →
    D.projection_structure_step_filtration_projection U N v → Stab (diophantine_approx_class (s false) (s false)) (double_coset_image σ σ' A y) → structure_involution_properties (ρ false) (ρ false) (double_coset_image σ σ' A y) → transfer_data_structure_weight_decomposition_proximity (double_coset_image σ σ' A y) x →
    ad D.L ℝ (s false) *ᵥ x ≠ 0 → main_hypothesis_bundle_derivations_valuations_frobenius 𝒯 v (s false) ∨ ∃ (w : _) (m : ℕ), lie_bracket_decomposition D (s false) v w ∧ 0 < m ∧ (m : ℝ) ≤ B ^ c ∧
      ∀ l : ℕ, l.Prime → (∀ z ∈ double_coset_image σ σ' A y, Commute (gamma_existence_2 l z) (gamma_existence_2 l w)) → l ∣ m := by
  obtain ⟨c₁, scaled_sum_in_span⟩ := scaled_sum_in_span D
  obtain ⟨c₂, cg⟩ := cg D
  refine ⟨(c₁ * (c₁ + 1) + 1) * c₂, fun G H _ _ ρ 𝒯 F s hs σ σ' A y B U N v x hB hy sh upper_bound_x hn hp st inv_apply_2 quarter_min ne => ?_⟩
  obtain ⟨b, n, w, -, hw, -, sp⟩ := scaled_sum_in_span H σ σ' A y B hB hy sh upper_bound_x
  obtain ⟨sub, e⟩ := ext_galois_basis hw sp
  obtain ⟨V, t, k, o⟩ := cg U _ N v n ((fun γ => (σ γ).1.1 * y * (σ' γ)⁻¹.1.1) ∘ w) (B ^ (c₁ * (c₁ + 1) + 1)) hn hp
    (hB.trans (power_ge_self hB _)) (fun i => bound_mono_real (b c₁ _ (hw i)).1 (by
      rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by omega))) (by unfold Stab; rwa [e])
  rw [← pow_mul] at o
  exact o.imp (construct_H_from_e lv F hs inv_apply_2 st t (fun a p => (k a p).trans (forall_congr' fun z => imp_congr_left
    ⟨fun h u m => mt_implies (Set.forall_mem_range.2 h) u (e.ge m), fun h i => h _ (cast_mem_image (sub ⟨i, rfl⟩))⟩)) quarter_min ne)
    fun ⟨w, m, h0, h1, h2, h3⟩ => ⟨w, m, h0, h1, h2, fun l q hl => h3 l q fun i => hl _ (sub ⟨i, rfl⟩)⟩

def bounded_order_property : Prop := uniform_bound_scheme_group_action_analytic_chart_data fun D c _ _ ρ 𝒯 A B => ∀ s ∈ 𝒯, ∀ U N v, D.compatible_tau_lie U (s false) → D.projection_structure_step_filtration_projection U N v → approx_condition_A (ρ false) A B → ¬ main_hypothesis_bundle_derivations_valuations_frobenius 𝒯 v (s false) →
  (approx_condition_A (ρ true) A B → (∃ b, (fun _ => b) ∈ 𝒯) → s true ≠ s false → ∃ (w : _) (m : ℕ), lie_bracket_decomposition D (s false) v w ∧ 0 < m ∧ (m : ℝ) ≤ B ^ c ∧
    ∀ l : ℕ, l.Prime → (∀ γ, Commute (gamma_existence_2 l (ρ true γ * (ρ false γ)⁻¹).1.1) (gamma_existence_2 l w)) → l ∣ m) ∧
  ∀ T, shift_le_out B (ρ false T).1.1 → ρ false T ≠ 1 → ∃ (w : _) (m : ℕ), lie_bracket_decomposition D (s false) v w ∧ 0 < m ∧ (m : ℝ) ≤ B ^ c ∧
    ∀ l : ℕ, l.Prime → (∀ γ, Commute (gamma_existence_2 l (ρ false (γ * T * γ⁻¹)).1.1) (gamma_existence_2 l w)) → l ∣ m
theorem bounded_order_property_holds (lv : F.theta_abelian_variety_heights) (eq : group_action_bounds) (un : nilpotent_matrix_statement) (scaled_sum_in_span : subvariety_rank_equivalence) (cg : automorphic_transfer_framework.bounded_prime_divisibility) : bounded_order_property := fun D => by
  obtain ⟨c, rr⟩ := bounded_order_element_existence lv scaled_sum_in_span cg D
  obtain ⟨e, eq⟩ := eq D
  refine ⟨c, fun G _ ρ 𝒯 A B F gen hB s hs U N v hn hp sh implies_E => ⟨fun upper_bound_x ⟨b, hb⟩ ne => ?_, fun T hT h1 => ?_⟩⟩
  · have st := commute_fst_snd_on_stability (ρ := ρ) gen
    have block_extract_lower_right : Stab (diophantine_approx_class b b) (stabilizer_of_pair_set ρ A) := cast_image_submodule_extension _ _ (pair_stabilizer_induction
      (by rw [cast_one_2, bracket_expand, mul_one, one_mul, sub_self]; exact zero_mem _) fun j a y hy ih => group_property_b_holds lv F (st j) hb hy ih a)
    obtain ⟨w, m, m0, m1, double_poly_map, ad_J_is_idempotent_cubed⟩ := (rr G _ ρ 𝒯 F s hs _ _ (pair_representation_set ρ A) 1 B U N v (s true - s false) hB (bound_mono_real norm_bound_identity (by linarith))
      (by rintro _ ⟨_ | _, a, h, rfl⟩; exacts [sh a h, upper_bound_x a h]) (by rintro _ ⟨j, a, h, rfl⟩; exact sh a h) hn hp
      (fun y hy => bracket_sub_bilinear _ _ b b y ▸ add_mem (F.key false false _ (st false) s hs _ hb y hy) (block_extract_lower_right y hy)) (st false)
      (fun z h => sub_eq_zero.2 (h _ (by
        have := F.key false true _ (st true) s hs _ hb _ (cast_mem_image y_in_stabilizer_set)
        rwa [cast_one_2, bracket_expand, mul_one, one_mul, ← ad_subtractive_simultaneous_diagonalization_lie, sub_sub_sub_cancel_right] at this)))
      fun k => ne (((eq _ hn.1).2 _ ((F.mem s hs).1 _)).1 (by rwa [mulVec_sub, ad_self_zero, sub_zero] at k)).symm).resolve_left implies_E
    exact ⟨w, m, m0, m1, double_poly_map, fun l q hl => ad_J_is_idempotent_cubed l q (commute_mod_lift hl)⟩
  · have top : ∀ γ, γ ∈ Submonoid.closure A := fun γ => gen ▸ Submonoid.mem_top γ
    have st : structure_involution_properties (ρ false) (ρ false) (double_coset_image (ρ false) (ρ false) A (ρ false T).1.1) := fun γ => stab_closed_under_conjugation_by_group (top γ)
    have matrix_conjugate : ∀ γ, (ρ false γ).1.1 * (ρ false T).1.1 * (ρ false γ)⁻¹.1.1 = (ρ false (γ * T * γ⁻¹)).1.1 := fun γ => by
      rw [map_mul, map_mul, map_inv]; rfl
    have at_5 : Stab (diophantine_approx_class (s false) (s false)) (double_coset_image (ρ false) (ρ false) A (ρ false T).1.1) := cast_image_submodule_extension _ _ fun z hz => by
      obtain ⟨Z, integer_matrix_one, total_scale⟩ := F.split
      rw [← bracket_sub_bilinear _ _ Z Z]
      refine add_mem (total_scale _ st s hs _ (cast_mem_image hz)) ?_
      obtain ⟨γ, -, rfl⟩ := hz
      have := adjoint_conjugation_formula lv (ρ false (γ * T * γ⁻¹)) Z
      rw [integer_matrix_one] at this
      simp only [matrix_conjugate]
      rw [bracket_expand, congrArg (· * int_to_real_matrix _) this, mul_assoc, proj_first_component, mul_one, sub_self]
      exact zero_mem _
    refine ((rr G G ρ 𝒯 F s hs _ _ A _ B U N v (s false - multiplicative_action_instance (ρ false T).1 (s false)) hB hT sh sh hn hp at_5 st
      (fun z h => sub_eq_zero.2 ?_) fun k => h1 ?_).resolve_left implies_E).imp fun w ⟨m, m0, m1, double_poly_map, ad_J_is_idempotent_cubed⟩ =>
        ⟨m, m0, m1, double_poly_map, fun l q hl => ad_J_is_idempotent_cubed l q ?_⟩
    · have m' : Commute (int_to_real_matrix (ρ false T)⁻¹.1.1) z := inv_mem (show ρ false T ∈ exists_skew_eigenspace z from h _ (cast_mem_image y_in_stabilizer_set))
      have := (h _ (at_5 _ (cast_mem_image y_in_stabilizer_set))).mul_left m'
      rw [bracket_expand, sub_mul, mul_assoc (ad D.L ℝ _), inverse_right_mul_eq_one, mul_one, ← adjoint_conjugation_formula lv, ← ad_subtractive_simultaneous_diagonalization_lie] at this
      exact this
    · rw [mulVec_sub, ad_self_zero, zero_sub, neg_eq_zero] at k
      have e1 := ((eq _ hn.1).2 _ (bounded_lattice_approximation.action_preserves_parabolic (gamma_in_level3_implies_L_property lv _) hn.1)).1 k
      have nat_poly_bound_growth_bound_predicates : ∀ k : ℕ, s false = multiplicative_action_instance ((ρ false T).1 ^ k) (s false) := fun k => by
        induction k with
        | zero => exact (bounded_lattice_approximation.gl_rep_one _).symm
        | succ k ih => rw [pow_succ, bounded_lattice_approximation.action_composition_group_action_height_bounds_2, ← e1, ← ih]
      refine Subtype.ext (Units.ext ((un _ _ (max 2 ‖s false‖ ^ e) 0 (F.four false T) fun k => ?_).2 rfl))
      rw [pow_zero, mul_one, ← Units.val_pow_eq_pow_val]
      exact (((((eq _ hn.1).2 _ hn.1).2 1 fun _ => ⟨(one_mul _).ge, (one_mul _).ge⟩).2 _ (le_max_left _ _)
        (one_le_two.trans (le_max_left _ _)) (le_max_right _ _)).2 _ (pow_mem (ρ false T).2 k) (nat_poly_bound_growth_bound_predicates k)).1
    · rintro _ ⟨γ, -, rfl⟩
      simpa only [matrix_conjugate] using hl γ

theorem uniform_bound_from_subgroups (galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber) (field_descent_valuation_3 : F.field_descent_valuation) (witt_ideal : lie_ideal_nerette_bound) (D : data_bundle_almost_complex_lattice_automorphic) : ∃ c : ℕ, ∀ (𝒯 : Set (Bool → vec_2 D.n ℝ)) (B : ℝ), 2 ≤ B → ∀ s ∈ 𝒯, ∀ τ ∈ 𝒯,
    ∀ U N v U' (N' : ℕ), unimodular_closure_property D U (s false) → D.projection_structure_step_filtration_projection U N v → main_hypothesis_bundle_derivations_valuations_frobenius 𝒯 v (s false) → unimodular_closure_property D U' (τ false) → D.valuation_divisibility_property_bounded_integer_matrix_constructions U' N' → (N' : ℝ) ≤ B →
      D.compatible_tau_lie U' (s false) → choice_admissibility D (s false) (B ^ c) := by
  obtain ⟨c, witt_ideal⟩ := witt_ideal D
  refine ⟨2 * c, fun 𝒯 B hB s hs τ hτ U N v U' N' ha p ⟨V, W, matrix_left_inverse, ne, matrix_right_inverse, pair_four_eq_neg_2, top_divides_y0, z⟩ ha' hd hN hn => ?_⟩
  have analytic : ∀ {U y}, D.compatible_tau_lie U y → D.good_sequence_properties (commutator_set D U U) y := fun o => ⟨o.1, span_is_subalgebra, mem_span_iff_ad_stable.2 o.2.2⟩
  have pf := ((field_descent_valuation_3 D V _).2 matrix_left_inverse).2.1
  have m1 : V ≤ D.minimal_sub_object (s false) := matrix_left_inverse.2 _ (projection_satisfies_relation hn.1).2.1 ((inf_le_inf_right _ fun a m =>
    mem_span_iff_ad_stable.2 ((bilinear_form_vanishes_iff_adjoint_stability p (strong_implies_weak_condition ha.1) _).1 (z a m))).trans (ad_surjective ha.1 ha.2))
  have o' := strong_implies_weak_condition ha'.1
  have m0 := (((galois_gl_finite_fiber_3 D U' _ o').2.1 _ (strong_implies_weak_condition (analytic o')) fun _ m => ⟨m.1, integral_form_monotone (fun a q => mem_annihilator_iff_mul_vec.2 fun b r => o'.2.1 b r a q) m.2⟩).2
    (Nat.div_le_div_right (Submodule.finrank_mono (le_inf (ad_surjective ha'.1 o'.2.1) inf_le_right)))).ge
      ⟨hn.1, sub_mem (analytic hn).2.2 (analytic o').2.2⟩
  have double_poly_map : V ≤ U' := m1.trans (sInf_le ⟨o'.2.1, sub_add_cancel (s false) (τ false) ▸ add_mem m0.2 ha'.1.2.2⟩)
  have ad_J_is_idempotent_cubed : D.minimal_sub_object (τ false) ≤ commutator_set D W W := sInf_le (analytic (top_divides_y0 τ hτ)).2
  obtain ⟨M, n1, shift_two⟩ := witt_ideal U' V _ N' hn matrix_left_inverse.1 double_poly_map (fun z q => ad_image_in_subspace pf le_rfl fun a h => subspace_reverse_containment matrix_left_inverse (top_divides_y0 s hs) matrix_right_inverse pair_four_eq_neg_2
    (ad_image_in_subspace pf matrix_right_inverse (fun a h => ad_J_is_idempotent_cubed (ha'.2 z q a (double_poly_map h))) a h)) pf hd
  refine ⟨V, M, ne, matrix_left_inverse, m1, shift_two, (Nat.cast_le.2 n1).trans ?_⟩
  push_cast
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) c

end almost_complex_lattice_automorphic.group_action_analytic_chart_data.valuation_ring_existence
