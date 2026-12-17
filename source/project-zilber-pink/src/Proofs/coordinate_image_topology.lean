import Mathlib
import Proofs.sl2_mobius_differentiability
import Proofs.discriminant_cusp_form

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.I.sl2z_action_upper_half_plane_topology

open Metric Topology Filter
open scoped MatrixGroups

def coordinate_image_set {n : ℕ} (X : mirror_pair_structure n) (i : Fin n) : Set ℂ :=
  ⋃ (α : ℂ → Fin n → ℂ) (_ : is_gamma_transform_of X.C α ∧ good_function_structure_probabilistic_independence_bounds X.α0 α), (fun u => α u i) '' bounded_coefficient_condition_bounded_growth_radical

theorem nonempty_open_not_countable {O : Set ℂ} (hO : IsOpen O) (kernel_nonzero : O.Nonempty) : ¬ O.Countable := by
  intro hc
  obtain ⟨x, hx1, hx2⟩ := (hc.dense_compl ℂ).inter_open_nonempty O hO kernel_nonzero
  exact hx2 hx1

theorem continuous_on_upper_half_plane {n : ℕ} (γ : Fin n → SL(2, ℤ)) (P : analytic_data_structure n) (i : Fin n) :
    ContinuousOn (fun u => apply_gamma_to_path γ P u i) bounded_coefficient_condition_bounded_growth_radical :=
  fun u hu => ((differentiableAt_pi.1 (twisted_eisenstein_differentiable γ P hu) i).continuousAt).continuousWithinAt

theorem one_id_sl2z_action_upper_half_plane_topology (w : ℂ) : gamma_order_equiv 1 w = w := by simp [gamma_order_equiv]

theorem closure_contains_ball (h_sym_2 : abc_analytic_foundation.P.local_parametrization_near_finite_point) {n : ℕ} (X : mirror_pair_structure n) {i : Fin n} (hi : i ∈ X.C.S)
    {z0 : ℂ} (norm_nonneg_z : z0 ∈ bounded_coefficient_condition_bounded_growth_radical) (hK : z0 ∈ closure (coordinate_image_set X i)) :
    ∃ ρ > 0, ball z0 ρ ⊆ closure (coordinate_image_set X i) := by
  obtain ⟨ρ, hρ, 𝓑, hfin, over_field, hcov, hsurj⟩ := h_sym_2 n X.C i hi z0 norm_nonneg_z
  obtain ⟨b, h_exists_2, hb⟩ := Metric.mem_closure_iff.1 hK ρ hρ
  have h_mem_union : b ∈ ⋃ (α : ℂ → Fin n → ℂ) (_ : is_gamma_transform_of X.C α ∧ good_function_structure_probabilistic_independence_bounds X.α0 α),
      (fun u => α u i) '' bounded_coefficient_condition_bounded_growth_radical := h_exists_2
  obtain ⟨α, ⟨hα, cone_satisfaction⟩, h_mem_iunion⟩ := Set.mem_iUnion₂.1 h_mem_union
  obtain ⟨u1, hu1, rfl⟩ := h_mem_iunion
  obtain ⟨γ, P, hP, rfl⟩ := hα
  set N : Set ℂ := bounded_coefficient_condition_bounded_growth_radical ∩ (fun u => apply_gamma_to_path γ P u i) ⁻¹' ball z0 ρ with hN
  have is_open_n : IsOpen N :=
    (continuous_on_upper_half_plane γ P i).isOpen_inter_preimage abc_analytic_foundation.A.abc_covering_taylor.upper_half_plane_is_open_abc_covering_taylor isOpen_ball
  have u1_in_n : u1 ∈ N := ⟨hu1, by rw [Set.mem_preimage, mem_ball, dist_comm]; exact hb⟩
  have h_fiber_count := fiber_countability γ P hP hi z0
  set O : Set ℂ := N \ {u | u ∈ bounded_coefficient_condition_bounded_growth_radical ∧ apply_gamma_to_path γ P u i = z0} with hO
  have not_countable_2 : ¬ O.Countable := by
    intro hc
    apply nonempty_open_not_countable is_open_n ⟨u1, u1_in_n⟩
    refine (hc.union h_fiber_count).mono ?_
    intro u hu
    by_cases h : u ∈ {u | u ∈ bounded_coefficient_condition_bounded_growth_radical ∧ apply_gamma_to_path γ P u i = z0}
    · exact Or.inr h
    · exact Or.inl ⟨hu, h⟩
  have existence_special_eigenvector : ∀ u ∈ O, ∃ β ∈ 𝓑, ∃ u' ∈ R, ∃ γ' : Fin n → SL(2, ℤ), γ' i = 1 ∧
      apply_gamma_to_path γ P u = multiplicative_action_instance γ' (β.β u') := by
    intro u hu
    have huH : u ∈ bounded_coefficient_condition_bounded_growth_radical := hu.1.1
    have kernel_nonzero : apply_gamma_to_path γ P u i ≠ z0 := fun h => hu.2 ⟨huH, h⟩
    have hball : dist (apply_gamma_to_path γ P u i) z0 < ρ := hu.1.2
    apply hcov
    · exact Set.mem_univ_pi.1 (implies_range_in_ball γ P huH)
    · show componentwise_lift (multiplicative_action_instance γ (P.β u)) ∈ X.C.V
      rw [abc_analytic_foundation.P.exponential_theta_surjectivity_bounds.product_j_invariant abc_analytic_foundation.J.bad_event_condition_holds γ
        (fun k => abc_analytic_foundation.P.exponential_theta_surjectivity_bounds.beta_maps_upper_half_plane P huH k)]
      exact hP.1 u huH
    · exact norm_pos_iff.2 (sub_ne_zero.2 kernel_nonzero)
    · rw [← dist_eq_norm]; exact hball
  have : Countable 𝓑 := hfin.countable.to_subtype
  have : Countable (Matrix (Fin 2) (Fin 2) ℤ) := inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
  have : Countable SL(2, ℤ) := Subtype.countable
  let A : (𝓑 × (Fin n → SL(2, ℤ))) → ℂ → Fin n → ℂ := fun m => apply_gamma_to_path m.2 m.1.1
  have hA : ∀ m, is_gamma_transform_of X.C (A m) := fun m => ⟨m.2, m.1.1, over_field _ m.1.2, rfl⟩
  have hloc : ∀ u ∈ O, ∃ m : 𝓑 × (Fin n → SL(2, ℤ)), m.2 i = 1 ∧
      ∃ v ∈ bounded_coefficient_condition_bounded_growth_radical, A m v = apply_gamma_to_path γ P u := by
    intro u hu
    obtain ⟨β, hβ, u', hu', γ', hγ', heq⟩ := existence_special_eigenvector u hu
    exact ⟨(⟨β, hβ⟩, γ'), hγ', u', R_subset hu', heq.symm⟩
  obtain ⟨u0, hu0⟩ : O.Nonempty :=
    Set.nonempty_iff_ne_empty.2 fun h => not_countable_2 (h ▸ Set.countable_empty)
  obtain ⟨m0, -⟩ := hloc u0 hu0
  have hex : ∀ u, ∃ m : 𝓑 × (Fin n → SL(2, ℤ)), u ∈ O →
      (m.2 i = 1 ∧ ∃ v ∈ bounded_coefficient_condition_bounded_growth_radical, A m v = apply_gamma_to_path γ P u) := by
    intro u
    by_cases h : u ∈ O
    · obtain ⟨m, hm⟩ := hloc u h
      exact ⟨m, fun _ => hm⟩
    · exact ⟨m0, fun h' => absurd h' h⟩
  choose pick approx_z_exists using hex
  have hc := abc_analytic_foundation.I.countable_exception_set_theta_vanishing_modular_invariance_3 n X.C X.α0 (apply_gamma_to_path γ P) ⟨i, hi⟩ ⟨γ, P, hP, rfl⟩ cone_satisfaction
    (𝓑 × (Fin n → SL(2, ℤ))) A hA ∅ O pick Set.countable_empty (fun u hu => hu.1.1)
    (fun u hu _ => (approx_z_exists u hu).2)
  obtain ⟨u, h_u_good, hgu⟩ : ∃ u ∈ O, good_function_structure_probabilistic_independence_bounds X.α0 (A (pick u)) := by
    by_contra h
    push Not at h
    have hsub : O ⊆ {u | u ∈ O ∧ (apply_gamma_to_path γ P u ∈ (∅ : Set (Fin n → ℂ)) ∨
        ¬ good_function_structure_probabilistic_independence_bounds X.α0 (A (pick u)))} := fun u hu => ⟨hu, Or.inr (h u hu)⟩
    exact not_countable_2 (hc.mono hsub)
  refine ⟨ρ, hρ, fun w hw => ?_⟩
  by_cases hw0 : w = z0
  · rw [hw0]; exact hK
  · obtain ⟨v, boolean_component_weight, hvw⟩ := hsurj (pick u).1.1 (pick u).1.2 w (norm_pos_iff.2 (sub_ne_zero.2 hw0))
      (by rw [← dist_eq_norm]; exact hw)
    apply subset_closure
    show w ∈ ⋃ (α : ℂ → Fin n → ℂ) (_ : is_gamma_transform_of X.C α ∧ good_function_structure_probabilistic_independence_bounds X.α0 α), (fun u => α u i) '' bounded_coefficient_condition_bounded_growth_radical
    refine Set.mem_iUnion₂.2 ⟨A (pick u), ⟨hA _, hgu⟩, v, boolean_component_weight, ?_⟩
    show gamma_order_equiv ((pick u).2 i) ((pick u).1.1.β v i) = w
    rw [(approx_z_exists u h_u_good).1, hvw]
    exact one_id_sl2z_action_upper_half_plane_topology w

theorem in_interior_of_closure (h_sym_2 : abc_analytic_foundation.P.local_parametrization_near_finite_point) {n : ℕ} (X : mirror_pair_structure n) {i : Fin n} (hi : i ∈ X.C.S)
    {z : ℂ} (hz : z ∈ bounded_coefficient_condition_bounded_growth_radical) (hK : z ∈ closure (coordinate_image_set X i)) : z ∈ interior (closure (coordinate_image_set X i)) := by
  obtain ⟨ρ, hρ, hball⟩ := closure_contains_ball h_sym_2 X hi hz hK
  exact mem_interior.2 ⟨ball z ρ, hball, isOpen_ball, mem_ball_self hρ⟩

end abc_analytic_foundation.I.sl2z_action_upper_half_plane_topology

namespace abc_analytic_foundation.I

open abc_analytic_foundation.I.sl2z_action_upper_half_plane_topology

theorem local_parametrization_implies_doubled_fin (h_sym_2 : abc_analytic_foundation.P.local_parametrization_near_finite_point) : doubled_fin := by
  intro n X i hi
  show bounded_coefficient_condition_bounded_growth_radical ⊆ closure (coordinate_image_set X i)
  have hsub : closure (interior (closure (coordinate_image_set X i))) ∩ bounded_coefficient_condition_bounded_growth_radical ⊆ interior (closure (coordinate_image_set X i)) := by
    rintro z ⟨hz, h_mem_17⟩
    exact in_interior_of_closure h_sym_2 X hi h_mem_17
      (closure_minimal interior_subset isClosed_closure hz)
  have hI : Complex.I ∈ bounded_coefficient_condition_bounded_growth_radical := by
    show 0 < Complex.I.im
    simp
  have h_mem_17 : X.α0.β Complex.I i ∈ bounded_coefficient_condition_bounded_growth_radical := abc_analytic_foundation.P.exponential_theta_surjectivity_bounds.beta_maps_upper_half_plane _ hI i
  have h_mem_u : X.α0.β Complex.I i ∈ coordinate_image_set X i := by
    show _ ∈ ⋃ (α : ℂ → Fin n → ℂ) (_ : is_gamma_transform_of X.C α ∧ good_function_structure_probabilistic_independence_bounds X.α0 α), (fun u => α u i) '' bounded_coefficient_condition_bounded_growth_radical
    exact Set.mem_iUnion₂.2
      ⟨X.α0.β, ⟨over_implies_beta_in_set X.C X.α0 X.over_field, beta_satisfies X.α0⟩, Complex.I, hI, rfl⟩
  have kernel_nonzero : (bounded_coefficient_condition_bounded_growth_radical ∩ interior (closure (coordinate_image_set X i))).Nonempty :=
    ⟨_, h_mem_17, in_interior_of_closure h_sym_2 X hi h_mem_17 (subset_closure h_mem_u)⟩
  exact (abc_analytic_foundation.A.abc_covering_taylor.upper_half_plane_is_preconnected_abc_covering_taylor.subset_of_closure_inter_subset isOpen_interior kernel_nonzero
    hsub).trans interior_subset

end abc_analytic_foundation.I

