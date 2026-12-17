import Proofs.growth_bound_predicates
import Proofs.gl_n_integer_embedding

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.group_action_analytic_chart_data.Ab
open fast_growing_bounds_algebraic.H fast_growing_bounds_algebraic.H.G
open fast_growing_bounds_algebraic.K (Sc sc_reaches_class count_in_set)
variable {s : Sc} {D : data_bundle_almost_complex_lattice_automorphic} {c c₁ c₂ i j : ℕ}
open Matrix almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.H
open almost_complex_lattice_automorphic.L hiding gl_rep_one action_composition_group_action_height_bounds_2
open almost_complex_lattice_automorphic.bounded_lattice_approximation (embedding_mul_vec action_composition_group_action_height_bounds_2 gl_rep_one integral_form_monotone)
open almost_complex_lattice_automorphic.transfer_structure_congruence (commutator_set)
open almost_complex_lattice_automorphic.transfer_structure_congruence.integral_lift_result (mem_annihilator_iff_mul_vec adjoint_commutes_with_coe)
open matrix_quadratic_form_bounds.number_theoretic_transfer (shift_le_out sub_module_closure_inductive)
open matrix_quadratic_form_bounds.number_theoretic_transfer.G (bound_mono_real norm_bound_identity)
theorem commutator_bound_or_divisibility (scaled_sum_in_span : h_apply_property_3 D c₁) (cg : predicate_via_on_resultant_eval_hom_growth_bounds_and_matrix_sequences_3 D c₂) : ∀ (G : Type) [Group G] (σ σ' : G →* D.tag_of 3) (A : Set G) y (B : ℝ) U τ N v,
    2 ≤ B → shift_le_out B y → approx_condition_A σ A B → approx_condition_A σ' A B → D.compatible_tau_lie U τ → D.projection_structure_step_filtration_projection U N v → (N : ℝ) ≤ B → Stab (diophantine_approx_class τ τ) (double_coset_image σ σ' A y) →
      (∀ z ∈ span_of_integer_set (double_coset_image σ σ' A y), Commute z (int_to_real_matrix v)) ∨
        ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ ((c₁ * (c₁ + 1) + 1) * c₂) ∧ ∀ l, (∀ z ∈ double_coset_image σ σ' A y, Commute (gamma_existence_2 l z) (gamma_existence_2 l v)) → l ∣ m := by
  intro G _ σ σ' A y B U τ N v hB hy s s' hn hp hN st
  obtain ⟨b, n, w, -, hw, li, sp⟩ := scaled_sum_in_span G σ σ' A y B hB hy s s'
  obtain ⟨sub, e⟩ := ext_galois_basis hw sp
  have := cg U τ N v n ((fun γ => (σ γ).1.1 * y * (σ' γ)⁻¹.1.1) ∘ w) (B ^ (c₁ * (c₁ + 1) + 1)) hn hp (hB.trans (power_ge_self hB _))
    (hN.trans (power_ge_self hB _)) (fun i => bound_mono_real (b c₁ _ (hw i)).1 (by
      rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by omega))) li (by unfold Stab; rwa [e])
  rw [e, ← pow_mul] at this
  exact this.imp_right fun ⟨m, h1, h2, h3⟩ => ⟨m, h1, h2, fun l hl => h3 l fun i => hl _ (sub ⟨i, rfl⟩)⟩
theorem bounded_commutator_property (lv : F.theta_abelian_variety_heights) (eq : group_action_bounds) (un : nilpotent_matrix_statement) (scaled_sum_in_span : h_apply_property_3 D c₁) (cg : predicate_via_on_resultant_eval_hom_growth_bounds_and_matrix_sequences_3 D c₂) : h_apply_property_5 D ((c₁ * (c₁ + 1) + 1) * c₂) := by
  have rr := commutator_bound_or_divisibility scaled_sum_in_span cg
  generalize (c₁ * (c₁ + 1) + 1) * c₂ = c at rr ⊢
  obtain ⟨e, eq⟩ := eq D
  refine fun G _ ρ 𝒯 A B F gen hB s hs U N v hn hp hN sh => ⟨fun upper_bound_x ⟨b, hb⟩ ne => ?_, fun T hT h1 => ?_⟩
  · have st := commute_fst_snd_on_stability (ρ := ρ) gen
    have block_extract_lower_right : Stab (diophantine_approx_class b b) (stabilizer_of_pair_set ρ A) := cast_image_submodule_extension _ _ (pair_stabilizer_induction
      (by rw [cast_one_2, bracket_expand, mul_one, one_mul, sub_self]; exact zero_mem _) fun j a y hy ih => group_property_b_holds lv F (st j) hb hy ih a)
    refine (rr _ _ _ (pair_representation_set ρ A) 1 B U _ N v hB (bound_mono_real norm_bound_identity (by linarith)) (by rintro _ ⟨_ | _, a, h, rfl⟩; exacts [sh a h, upper_bound_x a h])
      (by rintro _ ⟨j, a, h, rfl⟩; exact sh a h) hn hp hN fun y hy => bracket_sub_bilinear _ _ b b y ▸
        add_mem (F.key false false _ (st false) s hs _ hb y hy) (block_extract_lower_right y hy)).imp
      (fun h => ⟨s true - s false, fun γ => sub_eq_zero.2 (h _ ?_), fun k => ne (((eq _ hn.1).2 _ ((F.mem s hs).1 _)).1 (by
        rwa [mulVec_sub, ad_self_zero, sub_zero] at k)).symm⟩) fun ⟨m, m1, double_poly_map, ad_J_is_idempotent_cubed⟩ => ⟨m, m1, double_poly_map, fun l v' hl => ad_J_is_idempotent_cubed l (commute_mod_lift hl)⟩
    rw [adjoint_conjugation_formula lv]
    refine conjugation_preserves_span (st false γ) _ ?_
    have := F.key false true _ (st true) s hs _ hb _ (cast_mem_image y_in_stabilizer_set)
    rwa [cast_one_2, bracket_expand, mul_one, one_mul, ← ad_subtractive_simultaneous_diagonalization_lie, sub_sub_sub_cancel_right] at this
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
    refine (rr G _ _ A _ B U _ N v hB hT sh sh hn hp hN at_5).imp (fun h => ⟨s false - multiplicative_action_instance (ρ false T).1 (s false),
      fun γ => sub_eq_zero.2 ?_, fun k => h1 ?_⟩) fun ⟨m, m1, double_poly_map, ad_J_is_idempotent_cubed⟩ => ⟨m, m1, double_poly_map, fun l hl => ad_J_is_idempotent_cubed l ?_⟩
    · have m : ρ false γ * ρ false T * (ρ false γ)⁻¹ ∈ exists_skew_eigenspace (int_to_real_matrix v) := h _ (cast_mem_image ⟨γ, top γ, rfl⟩)
      have m' : Commute (int_to_real_matrix ((ρ false γ).1.1 * (ρ false T)⁻¹.1.1 * (ρ false γ)⁻¹.1.1)) (int_to_real_matrix v) := by
        have := inv_mem m
        rw [conj_inv] at this
        exact this
      have := (h _ (conjugation_preserves_span (st γ) _ (at_5 _ (cast_mem_image y_in_stabilizer_set)))).mul_left m'
      rw [cast_mul_2, cast_mul_2, bracket_expand, ← mul_assoc, ← mul_assoc, mul_assoc _ _ (int_to_real_matrix (ρ false γ).1.1), proj_first_component, mul_one,
        mul_assoc (int_to_real_matrix (ρ false γ).1.1), sub_mul, mul_assoc (ad D.L ℝ _), inverse_right_mul_eq_one, mul_one, ← adjoint_conjugation_formula lv, ← ad_subtractive_simultaneous_diagonalization_lie, ← adjoint_conjugation_formula lv] at this
      exact this
    · rw [mulVec_sub, ad_self_zero, zero_sub, neg_eq_zero] at k
      have e1 := ((eq _ hn.1).2 _ (bounded_lattice_approximation.action_preserves_parabolic (gamma_in_level3_implies_L_property lv _) hn.1)).1 k
      have nat_poly_bound_growth_bound_predicates : ∀ k : ℕ, s false = multiplicative_action_instance ((ρ false T).1 ^ k) (s false) := fun k => by
        induction k with
        | zero => exact (gl_rep_one _).symm
        | succ k ih => rw [pow_succ, action_composition_group_action_height_bounds_2, ← e1, ← ih]
      refine Subtype.ext (Units.ext ((un _ _ (max 2 ‖s false‖ ^ e) 0 (F.four false T) fun k => ?_).2 rfl))
      rw [pow_zero, mul_one, ← Units.val_pow_eq_pow_val]
      exact (((((eq _ hn.1).2 _ hn.1).2 1 fun _ => ⟨(one_mul _).ge, (one_mul _).ge⟩).2 _ (le_max_left _ _)
        (one_le_two.trans (le_max_left _ _)) (le_max_right _ _)).2 _ (pow_mem (ρ false T).2 k) (nat_poly_bound_growth_bound_predicates k)).1
    · rintro _ ⟨γ, -, rfl⟩
      simpa only [matrix_conjugate] using hl γ
theorem bounded_commutator_property_doubled (lv : F.theta_abelian_variety_heights) (galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber) (field_descent_valuation_3 : F.field_descent_valuation) (witt_ideal : predicate_via_H_on_resultant_eval_hom D c) : h_apply_property_6 D (2 * c) := by
  refine fun G _ ρ 𝒯 _ B F _ hB s hs τ hτ U N v U' N' ha p ⟨x, c0_prime_bound, n0_times_c0_cubed_bound⟩ ha' hd hN hn => ?_
  have analytic : ∀ {U y}, D.compatible_tau_lie U y → D.good_sequence_properties (commutator_set D U U) y := fun o => ⟨o.1, span_is_subalgebra, mem_span_iff_ad_stable.2 o.2.2⟩
  obtain ⟨W, le, mem, top_divides_y0⟩ := index_type_constructor lv F hs (analytic (strong_implies_weak_condition ha.1))
  obtain ⟨V, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := (field_descent_valuation_3 D W _).1 (top_divides_y0 s hs)
  have pf := ((field_descent_valuation_3 D V _).2 matrix_left_inverse).2.1
  have pair_four_eq_neg_2 : real_span_lie W ⊓ D.pp (s false) ≤ real_span_lie V := (Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (integral_form_monotone matrix_right_inverse)) (by
    rw [finrank_meet_eq_double_dim (top_divides_y0 s hs), finrank_meet_eq_double_dim matrix_left_inverse.1]
    exact Nat.mul_le_mul_left 2 ((galois_gl_finite_fiber_3 D W _ (top_divides_y0 s hs)).2.1 V matrix_left_inverse.1 unit_shift_lemma.ge).1)).ge.trans inf_le_left
  have m1 : V ≤ D.minimal_sub_object (s false) := matrix_left_inverse.2 _ (projection_satisfies_relation hn.1).2.1 ((inf_le_inf_right _ (integral_form_monotone (matrix_right_inverse.trans le))).trans (ad_surjective ha.1 ha.2))
  have o' := strong_implies_weak_condition ha'.1
  have m0 := (((galois_gl_finite_fiber_3 D U' _ o').2.1 _ (strong_implies_weak_condition (analytic o')) fun _ m => ⟨m.1, integral_form_monotone (fun a q => mem_annihilator_iff_mul_vec.2 fun b r => o'.2.1 b r a q) m.2⟩).2
    (Nat.div_le_div_right (Submodule.finrank_mono (le_inf (ad_surjective ha'.1 o'.2.1) inf_le_right)))).ge
      ⟨hn.1, sub_mem (analytic hn).2.2 (analytic o').2.2⟩
  have double_poly_map : V ≤ U' := m1.trans (sInf_le ⟨o'.2.1, sub_add_cancel (s false) (τ false) ▸ add_mem m0.2 ha'.1.2.2⟩)
  have ad_J_is_idempotent_cubed : D.minimal_sub_object (τ false) ≤ commutator_set D W W := sInf_le (analytic (top_divides_y0 τ hτ)).2
  obtain ⟨M, n1, shift_two⟩ := witt_ideal U' V _ N' hn matrix_left_inverse.1 double_poly_map (fun z q => ad_image_in_subspace pf le_rfl fun a h => subspace_reverse_containment matrix_left_inverse (top_divides_y0 s hs) matrix_right_inverse pair_four_eq_neg_2
    (ad_image_in_subspace pf matrix_right_inverse (fun a h => ad_J_is_idempotent_cubed (ha'.2 z q a (double_poly_map h))) a h)) pf hd
  refine ⟨V, M, fun h0 => n0_times_c0_cubed_bound ?_, matrix_left_inverse, m1, shift_two, (Nat.cast_le.2 n1).trans ?_⟩
  · refine (real_span_le_iff (U := V) (W := ⊥)).2 (fun w k => ?_) (pair_four_eq_neg_2 ⟨bounded_lattice_approximation.ad_mulVec_mem_extension (top_divides_y0 s hs) (mem x fun γ =>
      mem_span_iff_ad_stable.2 ((bilinear_form_vanishes_iff_adjoint_stability p (strong_implies_weak_condition ha.1) _).1 (c0_prime_bound γ))), _, rfl⟩)
    rw [h0, Submodule.mem_bot] at k
    exact k ▸ funext fun _ => Rat.cast_zero
  · push_cast
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) c
end almost_complex_lattice_automorphic.group_action_analytic_chart_data.Ab
