import Mathlib
import Proofs.gamma_transform_vanishing
import Proofs.mobius_upper_half_plane_2
import Proofs.taylor_remainder_bound

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.I.sl2z_action_upper_half_plane_topology

open Metric Topology Filter
open scoped MatrixGroups

theorem positive_det_nonzero_entry (g : SL(2, ℤ)) {z : ℂ} (hz : z ∈ bounded_coefficient_condition_bounded_growth_radical) :
    (g 1 0 : ℂ) * z + (g 1 1 : ℂ) ≠ 0 := by
  intro h
  have hz' : 0 < z.im := hz
  have hasFDeriv_im_of_hasDerivAt := congrArg Complex.im h
  have hasFDeriv_re_of_hasDerivAt := congrArg Complex.re h
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.zero_im, Complex.add_re, Complex.mul_re, Complex.zero_re, sub_zero] at hasFDeriv_im_of_hasDerivAt hasFDeriv_re_of_hasDerivAt
  have hc : (g 1 0 : ℝ) = 0 := by
    rcases mul_eq_zero.1 hasFDeriv_im_of_hasDerivAt with h1 | h1
    · exact h1
    · linarith
  have hc' : g 1 0 = 0 := by exact_mod_cast hc
  rw [hc, zero_mul, zero_add] at hasFDeriv_re_of_hasDerivAt
  have hd : g 1 1 = 0 := by exact_mod_cast hasFDeriv_re_of_hasDerivAt
  have differentiability_of_matrix_determinant := Matrix.SpecialLinearGroup.det_coe g
  rw [Matrix.det_fin_two, hc', hd] at differentiability_of_matrix_determinant
  simp at differentiability_of_matrix_determinant

theorem sl2_action_preserves_upper_half_plane (g : SL(2, ℤ)) {z : ℂ} (hz : z ∈ bounded_coefficient_condition_bounded_growth_radical) : gamma_order_equiv g z ∈ bounded_coefficient_condition_bounded_growth_radical := by
  have h : gamma_order_equiv g z = ((g • (⟨z, hz⟩ : UpperHalfPlane) : UpperHalfPlane) : ℂ) :=
    abc_analytic_foundation.I.sl2z_action_compat_coe g ⟨z, hz⟩
  show 0 < (gamma_order_equiv g z).im
  rw [h]
  exact UpperHalfPlane.im_pos _

theorem sl2_action_injective_sl2z_action_upper_half_plane_topology (g : SL(2, ℤ)) {z w : ℂ} (hz : z ∈ bounded_coefficient_condition_bounded_growth_radical) (hw : w ∈ bounded_coefficient_condition_bounded_growth_radical) (h : gamma_order_equiv g z = gamma_order_equiv g w) :
    z = w := by
  have h1 : gamma_order_equiv g z = ((g • (⟨z, hz⟩ : UpperHalfPlane) : UpperHalfPlane) : ℂ) :=
    abc_analytic_foundation.I.sl2z_action_compat_coe g ⟨z, hz⟩
  have h2 : gamma_order_equiv g w = ((g • (⟨w, hw⟩ : UpperHalfPlane) : UpperHalfPlane) : ℂ) :=
    abc_analytic_foundation.I.sl2z_action_compat_coe g ⟨w, hw⟩
  rw [h1, h2] at h
  have h3 := (smul_left_cancel_iff g).1 (UpperHalfPlane.ext h)
  exact congrArg UpperHalfPlane.coe h3

theorem sl2_action_differentiable_at (g : SL(2, ℤ)) {z : ℂ} (hz : z ∈ bounded_coefficient_condition_bounded_growth_radical) : DifferentiableAt ℂ (gamma_order_equiv g) z := by
  show DifferentiableAt ℂ
    (fun w : ℂ => ((g 0 0 : ℂ) * w + (g 0 1 : ℂ)) / ((g 1 0 : ℂ) * w + (g 1 1 : ℂ))) z
  exact DifferentiableAt.div (by fun_prop) (by fun_prop) (positive_det_nonzero_entry g hz)

theorem group_action_preserves_subset {n : ℕ} (γ : Fin n → SL(2, ℤ)) {z : Fin n → ℂ} (hz : z ∈ product_set_definition n) :
    multiplicative_action_instance γ z ∈ product_set_definition n :=
  Set.mem_univ_pi.2 fun k => sl2_action_preserves_upper_half_plane (γ k) (Set.mem_univ_pi.1 hz k)

theorem product_action_differentiable_on {n : ℕ} (γ : Fin n → SL(2, ℤ)) : DifferentiableOn ℂ (multiplicative_action_instance γ) (product_set_definition n) := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  rw [differentiableAt_pi]
  intro k
  exact (sl2_action_differentiable_at (γ k) (Set.mem_univ_pi.1 hz k)).comp z (differentiableAt_apply k z)

theorem jacobian_differentiable : Differentiable ℂ exp_decay_factor := fun u => by unfold exp_decay_factor; fun_prop

theorem eisenstein_series_component_differentiable {n : ℕ} (P : analytic_data_structure n) {u : ℂ} (hu : u ∈ bounded_coefficient_condition_bounded_growth_radical) (k : Fin n) :
    DifferentiableAt ℂ (fun u => P.β u k) u := by
  have h1 : DifferentiableAt ℂ (P.φ k) (exp_decay_factor u) :=
    (P.diff k).differentiableAt (isOpen_ball.mem_nhds (abc_analytic_foundation.P.exponential_theta_surjectivity_bounds.mobius_in_unit_ball hu))
  show DifferentiableAt ℂ (fun u => (P.e k : ℂ) * u + P.φ k (exp_decay_factor u)) u
  exact (differentiableAt_id.const_mul _).add (h1.comp u (jacobian_differentiable u))

theorem twisted_eisenstein_differentiable {n : ℕ} (γ : Fin n → SL(2, ℤ)) (P : analytic_data_structure n) {u : ℂ} (hu : u ∈ bounded_coefficient_condition_bounded_growth_radical) :
    DifferentiableAt ℂ (apply_gamma_to_path γ P) u := by
  rw [differentiableAt_pi]
  intro k
  exact (sl2_action_differentiable_at (γ k) (abc_analytic_foundation.P.exponential_theta_surjectivity_bounds.beta_maps_upper_half_plane P hu k)).comp u (eisenstein_series_component_differentiable P hu k)

theorem implies_range_in_ball {n : ℕ} (γ : Fin n → SL(2, ℤ)) (P : analytic_data_structure n) {u : ℂ} (hu : u ∈ bounded_coefficient_condition_bounded_growth_radical) :
    apply_gamma_to_path γ P u ∈ product_set_definition n :=
  Set.mem_univ_pi.2 fun k => sl2_action_preserves_upper_half_plane (γ k) (abc_analytic_foundation.P.exponential_theta_surjectivity_bounds.beta_maps_upper_half_plane P hu k)

theorem monotone_in_Y_valuation_and_factorization_assembly {n : ℕ} {C : step_function_structure_matrix_step_filtration_foundations n} {α : ℂ → Fin n → ℂ} (hα : is_gamma_transform_of C α)
    {F : (Fin n → ℂ) → ℂ} (hF : DifferentiableOn ℂ F (product_set_definition n)) :
    DifferentiableOn ℂ (fun u => F (α u)) bounded_coefficient_condition_bounded_growth_radical := by
  obtain ⟨γ, P, _, rfl⟩ := hα
  exact hF.comp (fun u hu => (twisted_eisenstein_differentiable γ P hu).differentiableWithinAt)
    (fun u hu => implies_range_in_ball γ P hu)

theorem identity_theorem_uncountable_zero_set {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f bounded_coefficient_condition_bounded_growth_radical) {T : Set ℂ}
    (hT : T ⊆ bounded_coefficient_condition_bounded_growth_radical) (h_continuous_4 : ¬ T.Countable) (h0 : ∀ u ∈ T, f u = 0) : ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, f u = 0 := by
  by_contra h
  push Not at h
  obtain ⟨p, hp, hfp⟩ := h
  have hsub : T ⊆ {u | u ∈ bounded_coefficient_condition_bounded_growth_radical ∧ f u = 0} := fun u hu => ⟨hT hu, h0 u hu⟩
  exact h_continuous_4 ((abc_analytic_foundation.A.abc_covering_taylor.zero_set_countable_abc_covering_taylor f hf p hp hfp).mono hsub)

theorem analytic_continuation_along_overlap {n : ℕ} {C : step_function_structure_matrix_step_filtration_foundations n} {α α' : ℂ → Fin n → ℂ} (hα' : is_gamma_transform_of C α')
    (hI : ¬ (α '' bounded_coefficient_condition_bounded_growth_radical ∩ α' '' bounded_coefficient_condition_bounded_growth_radical).Countable) (F : (Fin n → ℂ) → ℂ)
    (hF : DifferentiableOn ℂ F (product_set_definition n)) (h : ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, F (α u) = 0) :
    ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, F (α' u) = 0 := by
  refine identity_theorem_uncountable_zero_set (monotone_in_Y_valuation_and_factorization_assembly hα' hF) (T := {u | u ∈ bounded_coefficient_condition_bounded_growth_radical ∧ α' u ∈ α '' bounded_coefficient_condition_bounded_growth_radical})
    (fun u hu => hu.1) ?_ ?_
  · intro hc
    apply hI
    refine (hc.image α').mono ?_
    rintro z ⟨⟨v, boolean_component_weight, h_val_bound_5⟩, ⟨u, hu, rfl⟩⟩
    exact ⟨u, ⟨hu, v, boolean_component_weight, h_val_bound_5⟩, rfl⟩
  · rintro u ⟨_, v, boolean_component_weight, hvu⟩
    rw [← hvu]
    exact h v boolean_component_weight

theorem fiber_countability {n : ℕ} {C : step_function_structure_matrix_step_filtration_foundations n} (γ : Fin n → SL(2, ℤ)) (P : analytic_data_structure n) (hP : Over P C)
    {i : Fin n} (hi : i ∈ C.S) (z : ℂ) : {u | u ∈ bounded_coefficient_condition_bounded_growth_radical ∧ apply_gamma_to_path γ P u i = z}.Countable := by
  by_cases kernel_nonzero : {u | u ∈ bounded_coefficient_condition_bounded_growth_radical ∧ apply_gamma_to_path γ P u i = z}.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.1 kernel_nonzero]
    exact Set.countable_empty
  obtain ⟨u0, hu0, hz⟩ := kernel_nonzero
  have hex : ∃ p ∈ bounded_coefficient_condition_bounded_growth_radical, P.β p i - P.β u0 i ≠ 0 := by
    by_contra h
    push Not at h
    exact hP.2.2 i hi ⟨P.β u0 i, fun u hu => sub_eq_zero.1 (h u hu)⟩
  obtain ⟨p, hp, hpne⟩ := hex
  refine (abc_analytic_foundation.A.abc_covering_taylor.zero_set_countable_abc_covering_taylor (fun u => P.β u i - P.β u0 i) ?_ p hp hpne).mono ?_
  · intro u hu
    exact ((eisenstein_series_component_differentiable P hu i).sub_const _).differentiableWithinAt
  · rintro u ⟨hu, u_ne_zero_3⟩
    refine ⟨hu, ?_⟩
    show P.β u i - P.β u0 i = 0
    rw [sub_eq_zero]
    exact sl2_action_injective_sl2z_action_upper_half_plane_topology (γ i) (abc_analytic_foundation.P.exponential_theta_surjectivity_bounds.beta_maps_upper_half_plane P hu i)
      (abc_analytic_foundation.P.exponential_theta_surjectivity_bounds.beta_maps_upper_half_plane P hu0 i) (u_ne_zero_3.trans hz.symm)

theorem joint_fiber_countability {n : ℕ} {C : step_function_structure_matrix_step_filtration_foundations n} {α : ℂ → Fin n → ℂ} (hα : is_gamma_transform_of C α)
    (hS : C.S.Nonempty) (z : Fin n → ℂ) : {u | u ∈ bounded_coefficient_condition_bounded_growth_radical ∧ α u = z}.Countable := by
  obtain ⟨γ, P, hP, rfl⟩ := hα
  obtain ⟨i, hi⟩ := hS
  have hsub : {u | u ∈ bounded_coefficient_condition_bounded_growth_radical ∧ apply_gamma_to_path γ P u = z} ⊆ {u | u ∈ bounded_coefficient_condition_bounded_growth_radical ∧ apply_gamma_to_path γ P u i = z i} :=
    fun u hu => ⟨hu.1, congrFun hu.2 i⟩
  exact (fiber_countability γ P hP hi (z i)).mono hsub

theorem action_T_shift (g : SL(2, ℤ)) (m : ℤ) (z : ℂ) :
    gamma_order_equiv (g * ModularGroup.T ^ m) z = gamma_order_equiv g (z + m) := by
  simp only [gamma_order_equiv, Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  push_cast
  congr 1 <;> ring

theorem action_shift_by_one {n : ℕ} (γ : Fin n → SL(2, ℤ)) (P : analytic_data_structure n) (u : ℂ) :
    apply_gamma_to_path (fun k => γ k * ModularGroup.T ^ (P.e k : ℤ)) P u = apply_gamma_to_path γ P (u + 1) := by
  funext k
  show gamma_order_equiv (γ k * ModularGroup.T ^ (P.e k : ℤ)) (P.β u k) = gamma_order_equiv (γ k) (P.β (u + 1) k)
  rw [action_T_shift, analytic_data_structure.beta_shift_by_one]
  push_cast
  rfl

end abc_analytic_foundation.I.sl2z_action_upper_half_plane_topology

namespace abc_analytic_foundation.I

open abc_analytic_foundation.I.sl2z_action_upper_half_plane_topology

theorem vanishing_independent_of_transform_theta_vanishing_modular_invariance_3 : vanishing_independent_of_transform_theta_vanishing_modular_invariance_2 := by
  intro n C α0 α α' hα hα' hI
  have hI' : ¬ (α' '' bounded_coefficient_condition_bounded_growth_radical ∩ α '' bounded_coefficient_condition_bounded_growth_radical).Countable := by rwa [Set.inter_comm]
  have key : ∀ F : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ F (product_set_definition n) →
      ((∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, F (α u) = 0) ↔ ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, F (α' u) = 0) :=
    fun F hF => ⟨analytic_continuation_along_overlap hα' hI F hF, analytic_continuation_along_overlap hα hI' F hF⟩
  exact ⟨fun h F hF => (key F hF).symm.trans (h F hF), fun h F hF => (key F hF).trans (h F hF)⟩

theorem fibers_countable_theta_vanishing_modular_invariance_3 : fibers_countable_theta_vanishing_modular_invariance_2 := fun _ _ _ hα hS z => joint_fiber_countability hα hS z

theorem countable_exception_set_theta_vanishing_modular_invariance_3 : countable_exception_set_theta_vanishing_modular_invariance_2 := by
  intro n C α0 α hS hα hg ι _ A hA W O pick hW hO approx_z_exists
  have hT : ∀ m ∈ {m : ι | ¬ good_function_structure_probabilistic_independence_bounds α0 (A m)}, {u | u ∈ bounded_coefficient_condition_bounded_growth_radical ∧ α u ∈ A m '' bounded_coefficient_condition_bounded_growth_radical}.Countable := by
    intro m hm
    by_contra hc
    apply hm
    refine (vanishing_independent_of_transform_theta_vanishing_modular_invariance_3 n C α0 α (A m) hα (hA m) ?_).1 hg
    intro hI
    apply hc
    refine (hI.biUnion fun z _ => joint_fiber_countability hα hS z).mono ?_
    intro u hu
    exact Set.mem_biUnion (x := α u) ⟨⟨u, hu.1, rfl⟩, hu.2⟩ ⟨hu.1, rfl⟩
  have w_continuous_on : (⋃ z ∈ W, {u | u ∈ bounded_coefficient_condition_bounded_growth_radical ∧ α u = z}).Countable :=
    hW.biUnion fun z _ => joint_fiber_countability hα hS z
  have hBc : (⋃ m ∈ {m : ι | ¬ good_function_structure_probabilistic_independence_bounds α0 (A m)}, {u | u ∈ bounded_coefficient_condition_bounded_growth_radical ∧ α u ∈ A m '' bounded_coefficient_condition_bounded_growth_radical}).Countable :=
    (Set.to_countable _).biUnion hT
  refine (w_continuous_on.union hBc).mono ?_
  rintro u ⟨h_u_good, hu⟩
  by_cases hiff_2 : α u ∈ W
  · exact Or.inl (Set.mem_biUnion hiff_2 ⟨hO h_u_good, rfl⟩)
  · have ht_result : ¬ good_function_structure_probabilistic_independence_bounds α0 (A (pick u)) := hu.resolve_left hiff_2
    obtain ⟨v, boolean_component_weight, hvu⟩ := approx_z_exists u h_u_good hiff_2
    exact Or.inr (Set.mem_biUnion (x := pick u) ht_result ⟨hO h_u_good, v, boolean_component_weight, hvu⟩)

theorem vanishing_implies_gamma_invariance_theta_vanishing_modular_invariance_3 : vanishing_implies_gamma_invariance_theta_vanishing_modular_invariance_2 := by
  intro n α0 γ α hα h_intro_93 α' hα' F hF
  have hF' : DifferentiableOn ℂ (fun z => F (multiplicative_action_instance γ z)) (product_set_definition n) :=
    hF.comp (product_action_differentiable_on γ) (fun z hz => group_action_preserves_subset γ hz)
  exact ((hα' _ hF').trans (hα _ hF').symm).trans (h_intro_93 F hF)

theorem twist_by_modular_T_preserves_vanishing_theta_vanishing_modular_invariance_3 : twist_by_modular_T_preserves_vanishing_theta_vanishing_modular_invariance_2 := by
  intro n α0 γ P h F hF
  refine Iff.trans ?_ (h F hF)
  constructor
  · intro h1 u hu
    have hu' : u - 1 ∈ bounded_coefficient_condition_bounded_growth_radical := by
      show 0 < (u - 1).im
      simp only [Complex.sub_im, Complex.one_im, sub_zero]
      exact hu
    have := h1 (u - 1) hu'
    rwa [action_shift_by_one, sub_add_cancel] at this
  · intro h1 u hu
    rw [action_shift_by_one]
    have hu' : u + 1 ∈ bounded_coefficient_condition_bounded_growth_radical := by
      show 0 < (u + 1).im
      simp only [Complex.add_im, Complex.one_im, add_zero]
      exact hu
    exact h1 (u + 1) hu'

end abc_analytic_foundation.I
