import Proofs.effective_height_bound
import Proofs.good_growth_hypotheses

namespace bounded_height_framework.recursive_bound_theorems.ackermann_iterate_bounds
open bounded_height_framework.gaussian_theta_transformations bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data bounded_height_framework.gaussian_theta_transformations.simultaneous_vanishing_lift bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 matrix_quadratic_forms Finset NumberField Height Module

def sections_bound_base : ℕ → ℕ → ℕ → ℕ :=
  aux_bound_full E.e_base_sequence bounded_integral_presentation.iterated_exp_growth (iterated_99_composition (iterated_99_composition bounded_integral_presentation.iterated_exp_growth)) bounded_integral_presentation.iterated_exp_growth

structure good_bound_structure_ackermann_iterate_bounds_3 (B : ℕ → ℕ) : Prop where
  good : good_function_structure_probabilistic_independence_bounds B
  gauss_norm : lift_chain_structure B shift_difference_property
  iterated_exp_le_b : ∀ b, bounded_integral_presentation.iterated_exp_growth b ≤ B b
  sections : ∀ i j k, sections_bound_base i j k ≤ B (i + j + k)
  frames : ∀ g n M, iterated_bound_composition g M (n + 1) ≤ B (g + n + M)
  relations : ∀ i j k, additive_pair_structure.double_sum_bound_frame_existence_vanishing_bounds explicit_height_constant_gaussian_theta_transformations i ≤ B (i + j + k)

theorem lift_preserves_property_ackermann_iterate_bounds_3 {G : ℕ → ℕ} (h : good_function_structure_probabilistic_independence_bounds G) : Lift G (iterated_99_composition G) :=
  ⟨h, fun b => by simpa using h.pow_99_iterate_bounded_by_f_omega (i := 1) (by norm_num) b⟩

theorem triple_iterate_bound_ackermann_iterate_bounds_3 {B : ℕ → ℕ} (hB : good_bound_structure_ackermann_iterate_bounds_3 B) {M₃ : ℕ → ℕ → ℕ} (hA : base_lift_conditions M₃) : lift_chain_structure (iterated_99_composition^[3] B)
    (good_growth_structure_admissible_structure_main_existence counting_function_def (fun g n => 4 * complexity_bound_b g (n + 1)) M₃) := by
  intro G hG
  have h₀ := hB.good
  have up : ∀ i ≤ 3, ∀ b, iterated_99_composition^[i] B b ≤ G b := fun i hi b => by
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hi
    exact (h₀.iterate_f_omega_monotone i j b).trans (hj ▸ hG b)
  have drop_prefix_x : lift_chain_structure B group_hypotheses_conjunction := fun G' h =>
    growth_bound_transfer.iterated_exp_properties_hold.2.2.2.2 G' fun b => (hB.iterated_exp_le_b b).trans (h b)
  have J : level_relation 1 B G := ⟨h₀, up 1 (by norm_num)⟩
  have L : Lift B G := ((growth_hierarchy_axioms_holds _ h₀).2.2.2.2.2.2.2.2.2.2 0 _ J).1
  have t₀ := drop_prefix_x _ fun _ => le_rfl
  have identity_germ := drop_prefix_x G (up 0 (by norm_num))
  have l := (growth_bound_transfer.iterated_exp_properties_hold.2.2.2.2 _ fun _ => le_rfl).2.1
  refine ⟨⟨identity_germ.1, identity_germ.2.1, identity_germ.2.2, bounded_integral_presentation.trivial_main_statement _ _ J t₀.1.1.1 t₀.1.1.2.2.2.1,
    bounded_integral_presentation.lift_preserves_adjoin_property_public _ _ L t₀.1.1.2.1 t₀.1.1.2.2.2.1, bounded_integral_presentation.lift_preserves_polynomial_height_bound _ _ L⟩, is_simultaneous_vanishing_lift _ _ J t₀, ?_,
    hB.gauss_norm G (up 0 (by norm_num)), ?_, ?_, hA.1, (hA.2 _ _ J).1, (hA.2 _ _ J).2⟩
  · intro 𝒞 g e b N p₀ hs hg h_g_le_n he hb cone_witt_cond d n hp K K' _ _ _ _ _ hd t y hI hΔ ht
    refine (full_bound_satisfies_property finite_type_bound_property_for_base_sequence l.2.2.2.2.1 l.2.2.1
      (growth_bound_transfer.dual_prop_1 growth_bound_transfer.iterated_exp_properties_hold.2.1 _ fun _ => le_rfl)
        𝒞 g e b N p₀ hs hg h_g_le_n he hb cone_witt_cond d n hp K K' hd t y hI hΔ ht).trans ?_
    beta_reduce
    gcongr
    exact (hB.sections N d n).trans (up 0 (by norm_num) _)
  · intro g hg
    have hL := g_2 g hg
    have hR := additive_pair_structure.level_slope_monotonicity four_times_dual_property_satisfies_explicit_height_constant g
    refine ⟨Nat.mul_pos hL.1 hR.1, fun M hM hd => ?_⟩
    have h_pos_zero_two := hL.2 M hM ((Dvd.intro _ rfl).trans hd)
    refine ⟨h_pos_zero_two, fun s₀ => ?_⟩
    have h₁ := h₀.iterated_99_composition
    have h₂ := h₁.iterated_99_composition
    have L₀ := lift_preserves_property_ackermann_iterate_bounds_3 h₀
    have L₁ := lift_preserves_property_ackermann_iterate_bounds_3 h₁
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at hG
    have t₁ := drop_prefix_x _ h₀.G_le_f_omega
    have le : ∀ b, B b ≤ iterated_99_composition (iterated_99_composition B) b := fun b => (h₀.G_le_f_omega b).trans (h₁.G_le_f_omega b)
    generalize iterated_99_composition (iterated_99_composition B) = H at h₂ L₁ le hG
    have lt := h₂.lower_tail_sup (g + M + s₀)
    have hrel : multi_level_vanishing g M (H (g + M + s₀)) := monotone_in_s_simultaneous_vanishing_lift ((hB.relations (g + M) s₀ 0).trans (le _))
      (hR.2 M hM ((Dvd.intro_left _ rfl).trans hd))
    have lt₁ := h₂.lower_tail_sup (H (g + M + s₀))
    have lt₂ := h₂.lower_tail_sup (H (H (g + M + s₀)))
    have lower_tail_sup_2 := h₂.lower_tail_sup (H (H (H (g + M + s₀))))
    obtain ⟨P, hP⟩ := main_result_instance_simultaneous_vanishing_lift subfield_membership_holds _ _ L₁ t₁ g M _ h_pos_zero_two (by omega)
      (lift_implies_sizedness_holds _ _ L₁ g M _ h_pos_zero_two (by omega) hrel)
    refine ⟨_, by omega, ?_, main_result_conditional_approximation_cone_lift _ _ L₁ t₁ (main_theorem_14 _ _ L₀ t₀) g M _ P h_pos_zero_two hP⟩
    refine le_trans (h₂.lift_iterate_monotone (i := 4) (j := 99 ^ 1) (by norm_num) le_rfl)
      ((h₂.pow_99_iterate_bounded_by_f_omega (by norm_num) _).trans (hG _))
  · intro g hg n
    refine ⟨(computable_bound_rewrite g hg n).1, fun M hM hd τ hτ K K' _ _ _ _ _ i y w hy hw => ?_⟩
    refine ((computable_bound_rewrite g hg n).2 M hM hd τ hτ K K' i y w hy hw).trans ?_
    beta_reduce
    gcongr
    exact (hB.frames g n M).trans (up 0 (by norm_num) _)

def composed_bound_function_ackermann_iterate_bounds_3 (M₃ : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ := to_fin_n counting_function_def (fun g n => 4 * complexity_bound_b g (n + 1)) M₃

theorem sixth_iterate_bound_main {B : ℕ → ℕ} (hB : good_bound_structure_ackermann_iterate_bounds_3 B) (S : main_theorem_structure_entropy_axioms_and_sumset_bounds) {M₃ : ℕ → ℕ → ℕ} (hA : base_lift_conditions M₃) :
    height_bound_property_admissible_structure_main_existence_3 (composed_bound_function_ackermann_iterate_bounds_3 M₃) fun g n M d => iterated_99_composition^[6] (iterated_99_composition^[3] B) (g + n + M + d) :=
  iterated_degree_bound_under_good_growth S (hB.good.iterate_f_omega_is_fast_growing 3) (triple_iterate_bound_ackermann_iterate_bounds_3 hB hA)

end bounded_height_framework.recursive_bound_theorems.ackermann_iterate_bounds
