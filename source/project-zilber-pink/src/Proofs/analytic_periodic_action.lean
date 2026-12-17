import Proofs.symmetry_nilpotent_identities
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (topologically_generates upper_triangle_function sym restrict_upper transcendence_flatness_framework extend_action upper_to_real_block coord_is_special conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds full_point fiber_action_on_point good_set_conditions bounded_coefficient_condition_bounded_growth_radical entropy_bound_function sub_equiv_mapped_inductive)
open MvPolynomial (eval)
variable {g : ℕ}

theorem analytic_on_nhd_periodic {d : Type} [Fintype d] (r : ℝ) (y : d → ℂ) (D : Set ℂ) : AnalyticOnNhd ℂ (zero_t r y) D := by
  refine analyticOnNhd_pi_iff.2 ?_
  rintro (_ | i)
  · exact analyticOnNhd_const.mul (analyticOnNhd_const.mul analyticOnNhd_id).cexp
  · exact analyticOnNhd_const

theorem periodic_integer_shift {d : Type} (r : ℝ) (y : d → ℂ) (u : ℂ) (m : ℕ) : zero_t r y (u + m) = zero_t r y u := by
  funext i
  rcases i with _ | i
  · change (r : ℂ) * ex (u + m) = r * ex u
    unfold ex
    rw [mul_add, Complex.exp_add, mul_comm _ (m : ℂ), Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  · rfl

theorem teichmuller_map_mul (delta_eq_difference : good_uniformization_hypotheses.s_unit_equation_bound) {e : Type} (γ δ : multiplicative_submultiplicative g) (q : approximation_structure_probabilistic_independence_bounds g e) (hq : q.1 ∈ transcendence_flatness_framework g) :
    fiber_action_on_point (γ * δ) q = fiber_action_on_point γ (fiber_action_on_point δ q) := Prod.ext (((delta_eq_difference g).2.2.2 δ _ hq).2.2.2 γ) rfl

theorem group_action_inverse_number_theoretic_transfer (delta_eq_difference : good_uniformization_hypotheses.s_unit_equation_bound) {e : Type} (γ : multiplicative_submultiplicative g) (q : approximation_structure_probabilistic_independence_bounds g e) (hq : q.1 ∈ transcendence_flatness_framework g) : fiber_action_on_point γ⁻¹ (fiber_action_on_point γ q) = q := by
  rw [← teichmuller_map_mul delta_eq_difference _ _ _ hq, inv_mul_cancel]
  exact Prod.ext ((delta_eq_difference g).2.2.1 _ hq) rfl

theorem upper_half_plane_nat_add (u : ℂ) (hu : u ∈ bounded_coefficient_condition_bounded_growth_radical) (m : ℕ) : u + m ∈ bounded_coefficient_condition_bounded_growth_radical := by simpa [bounded_coefficient_condition_bounded_growth_radical] using hu
theorem imaginary_unit_in_upper_half_plane : I ∈ bounded_coefficient_condition_bounded_growth_radical := by simp [bounded_coefficient_condition_bounded_growth_radical]

theorem analytic_fst_projection {e : Type} [Fintype e] {β : ℂ → approximation_structure_probabilistic_independence_bounds g e} {D : Set ℂ} (h : AnalyticOnNhd ℂ β D) :
    AnalyticOnNhd ℂ (fun u => (β u).1) D := fun u hu => analyticAt_fst.comp (h u hu)

theorem commutator_x : covering_space_implication := by
  classical
  intro delta_eq_difference h_main_implication analytic_section_extension_lemma uniq g d e _ _ h S Γ X r y hS hH hO kernel_nonzero
  have hact : ∀ β, analytic_section_into_set S r y β → ∀ γ ∈ Γ, analytic_section_into_set S r y fun u => fiber_action_on_point γ (β u) := fun β hβ γ hγ =>
    ⟨(((h_main_implication g).2.2 γ).1.comp (analytic_fst_projection hβ.1) fun u hu => hH _ (hβ.2 u hu)).prod
      fun u hu => analyticAt_snd.comp (hβ.1 u hu), fun u hu => hS.u_range_countable γ hγ _ (hβ.2 u hu)⟩
  have heq : ∀ β β', analytic_section_into_set S r y β → analytic_section_into_set S r y β' → ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, β u = β' u → Set.EqOn β β' bounded_coefficient_condition_bounded_growth_radical :=
    fun β β' h1 h2 => uniq g _ e h S Γ hS ℂ bounded_coefficient_condition_bounded_growth_radical (zero_t r y) β β' (convex_halfSpace_im_gt 0).isPreconnected
      (analytic_on_nhd_periodic r y bounded_coefficient_condition_bounded_growth_radical).continuousOn h1.1.continuousOn h2.1.continuousOn fun u hu => ⟨h1.2 u hu, h2.2 u hu⟩
  refine ⟨fun u hu q hq => ?_, fun β hβ => ⟨fun β' hβ' γ hγ e0 => heq _ _ hβ' (hact β hβ γ hγ) I imaginary_unit_in_upper_half_plane e0, ?_⟩⟩
  · obtain ⟨β, h1, h2, h3⟩ := analytic_section_extension_lemma g _ e h S Γ hS _ (analytic_on_nhd_periodic r y bounded_coefficient_condition_bounded_growth_radical) kernel_nonzero u hu q hq
    exact ⟨β, ⟨h1, h3⟩, h2⟩
  obtain ⟨T, hT, -, cubic_diophantine_bound_for_helper_fn⟩ := hO (zero_t r y I)
  have h1 : ∀ j : ℕ, ∃ γ ∈ Γ, fiber_action_on_point γ (β (I + j)) ∈ T := fun j =>
    cubic_diophantine_bound_for_helper_fn _ (by rw [← periodic_integer_shift r y I j]; exact hβ.2 _ (upper_half_plane_nat_add _ imaginary_unit_in_upper_half_plane j))
  choose γ hγ hm using h1
  have key : ∀ j m : ℕ, fiber_action_on_point (γ j) (β (I + j)) = fiber_action_on_point (γ (j + m)) (β (I + (j + m : ℕ))) →
      ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, β (u + m) = fiber_action_on_point ((γ (j + m))⁻¹ * γ j) (β u) := by
    intro j m e0
    refine heq (fun u => β (u + m)) _ ⟨hβ.1.comp (analyticOnNhd_id.add analyticOnNhd_const) fun u hu => upper_half_plane_nat_add u hu m,
      fun u hu => by rw [← periodic_integer_shift r y u m]; exact hβ.2 _ (upper_half_plane_nat_add u hu m)⟩
      (hact β hβ _ (Γ.mul_mem (Γ.inv_mem (hγ _)) (hγ _))) (I + j) (upper_half_plane_nat_add _ imaginary_unit_in_upper_half_plane j) ?_
    rw [teichmuller_map_mul delta_eq_difference _ _ _ (hH _ (hβ.2 _ (upper_half_plane_nat_add _ imaginary_unit_in_upper_half_plane j))), e0, group_action_inverse_number_theoretic_transfer delta_eq_difference _ _ (hH _ (hβ.2 _ (upper_half_plane_nat_add _ imaginary_unit_in_upper_half_plane _))),
      Nat.cast_add, add_assoc]
  have fin : ∀ j k : ℕ, j < k → k < T.card + 1 → fiber_action_on_point (γ j) (β (I + j)) = fiber_action_on_point (γ k) (β (I + k)) →
      ∃ m : ℕ, ∃ T ∈ Γ, 0 < m ∧ (m : ℝ) ≤ X ∧ ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, β (u + m) = fiber_action_on_point T (β u) := by
    intro j k hjk hk e0
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk.le
    exact ⟨m, _, Γ.mul_mem (Γ.inv_mem (hγ _)) (hγ _), by omega,
      le_trans (Nat.cast_le.2 (by omega)) hT, key j m e0⟩
  obtain ⟨j, hj, k, hk, hjk, e0⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (T.card + 1)) (t := T) (by simp) (f := fun j : ℕ => fiber_action_on_point (γ j) (β (I + j))) fun j _ => hm j
  rcases lt_or_gt_of_ne hjk with h1 | h1
  · exact fin j k h1 (Finset.mem_range.1 hk) e0
  · exact fin k j h1 (Finset.mem_range.1 hj) e0.symm

theorem Z_satisfies_relation : local_equivalence_implication := by
  intro _ h_main_implication main_implication_one_holds_number_theoretic_transfer _ g d e _ _ h S Γ b hS hH hb
  obtain ⟨r, hr, 𝓑, -, h1, h2⟩ := hS.loc b hb
  refine ⟨r / 2, by positivity, fun w hw q hq => ?_⟩
  obtain ⟨γ, hγ, σ, hσ, e0⟩ := h2 _ hq (ball_subset_ball (by linarith) hw)
  obtain ⟨han, opaque_X_property_from_group_data⟩ := h1 σ hσ
  have hl : ∀ t ∈ ball (0 : ℂ) 2, b + t • (w - b) ∈ ball b r := by
    intro t ht
    have a1 : ‖t‖ < 2 := by simpa using ht
    have a2 : ‖w - b‖ < r / 2 := by simpa [dist_eq_norm] using hw
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    nlinarith [norm_nonneg t, norm_nonneg (w - b)]
  have hf : AnalyticOnNhd ℂ (fun t : ℂ => σ (b + t • (w - b))) (ball 0 2) :=
    han.comp (analyticOnNhd_const.add (analyticOnNhd_id.smul analyticOnNhd_const)) hl
  have h_theta_param : bounded_by_iterated.integral_at_top ⟨0, 2, fun t => extend_action γ (σ (b + t • (w - b))).1⟩ :=
    ⟨two_pos, ((h_main_implication g).2.2 γ).1.comp (analytic_fst_projection hf) fun t ht => hH _ (opaque_X_property_from_group_data _ (hl t ht)),
      fun t ht => hH _ (hS.u_range_countable γ hγ _ (opaque_X_property_from_group_data _ (hl t ht)))⟩
  have := main_implication_one_holds_number_theoretic_transfer g _ h_theta_param 1 (by simp)
  simp only [sub_zero, norm_one, zero_smul, add_zero, one_smul, add_sub_cancel] at this
  refine ⟨fiber_action_on_point γ (σ b), hS.u_range_countable γ hγ _ (opaque_X_property_from_group_data b (mem_ball_self hr)), ?_⟩
  have e1 : q = fiber_action_on_point γ (σ w) := e0
  rw [e1]
  norm_num at this
  exact this

end matrix_quadratic_form_bounds.number_theoretic_transfer
