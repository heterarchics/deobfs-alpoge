import Proofs.cone_decomposition_fundamental
import Proofs.cone_system_products

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.Cone
open adelic_structure

section Weights
variable {X : Type} [TopologicalSpace X] {n : ℕ}

private theorem cone_bound_implies_weak_bound {U : structure_with_polynomial_data X n} {B : X → ℝ} (h : U.admissible_data_condition_linear_recurrence_and_polynomial_bounds B) : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation B :=
  Submodule.subset_span h

private theorem cone_shift_bound {U : structure_with_polynomial_data X n} {φ : X → ℝ} (c : ℝ) (hα : U.admissible_data_condition_linear_recurrence_and_polynomial_bounds U.α)
    (h : U.admissible_data_condition_linear_recurrence_and_polynomial_bounds (φ + c • U.α)) : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation φ := by
  have hφ : φ = (φ + c • U.α) - c • U.α := by simp
  rw [hφ]
  exact Submodule.sub_mem _ (cone_bound_implies_weak_bound h) (Submodule.smul_mem _ c (cone_bound_implies_weak_bound hα))

private theorem cone_add_scaled (hP : cone_le_relation_axioms) (U : structure_with_polynomial_data X n) {T : local_data_structure_discriminant_height_main X n} {φ φ' : X → ℝ}
    (e : ℤ) (h : T.has_log_norm_bound φ) (h' : T.has_log_norm_bound φ') : T.has_log_norm_bound (φ + (e : ℝ) • φ') :=
  ((hP n X U φ φ').2.1 T e).2 h h'

private theorem cone_contains_zero (hP : cone_le_relation_axioms) (U : structure_with_polynomial_data X n) (T : local_data_structure_discriminant_height_main X n) : T.has_log_norm_bound 0 :=
  ((hP n X U 0 0).2.1 T 0).1

end Weights

variable {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {n : ℕ}

private theorem target_expansion_formula (A : cone_type k K n) (P : cone_data_cone_fundamental_theory K) (a : Fin A.N → Fin n → ℕ) {R : Subalgebra k K}
    (U : structure_with_polynomial_data (complex_points_of_subalgebra R) n) (c M j e r : ℕ) : target A P a U c M j e r =
      0 + ((M : ℤ) : ℝ) • nonempty_gluing_data A U c (cone_weight_ratio A a) + ((-(j : ℤ) : ℤ) : ℝ) • P.image_of_e_as_finset 0 + ((j : ℤ) : ℝ) • P.image_of_e_as_finset 1 +
        ((-(e : ℤ) : ℤ) : ℝ) • P.image_of_e_as_finset 4 + ((r : ℤ) : ℝ) • P.sigma_tendsto_at_top := by
  funext x
  simp only [target, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  push_cast
  ring

private theorem cone_target_increment_step (A : cone_type k K n) (P : cone_data_cone_fundamental_theory K) (a : Fin A.N → Fin n → ℕ) {R : Subalgebra k K}
    (U : structure_with_polynomial_data (complex_points_of_subalgebra R) n) (c M j e r : ℕ) :
    nonempty_gluing_data A U c (cone_weight_ratio A a) + target A P a U c M j e r = target A P a U c (M + 1) j e r := by
  funext x
  simp only [target, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

theorem cone_combined_condition_two : cone_combined_condition_2 := by
  intro h principal exact finite base weighted_tree_extension k K _ _ _ _ n c P A a l R U h_good_regime h_triangle_ineq hvol hlead h_witt hunit finrank_eq_3
    hm B hn h_rotation_invariant det_bound_divisibility gen_val_le_one
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨h_generic, h_det_norm_lower_bound, N, b, T, infinite_place_coefficient_data, ψ, σ, a₀, h_trans_basis, witness_second_sep, hle, hle', hθ, h_theta_4, h_obtained_component_3, hT⟩ :=
    weighted_tree_extension k K (n + 1) c P A a l R U h_good_regime h_triangle_ineq hvol hlead h_witt hunit finrank_eq_3 hm
  set κ := nonempty_gluing_data A U c (cone_weight_ratio A a)
  have h_homogeneous_4 : U.connected_branch_chart := finrank_eq_3.prime_homogeneous_ideal_from_evaluation
  have valid_branch_chart_2 : U.valid_branch_chart := h_homogeneous_4.1
  obtain ⟨-, -, -, -, -, -, hα, -, h_cong_lift⟩ := h.f_is_additive.weakly_differentiable_of_norm_bounded (n + 1) (complex_points_of_subalgebra R) U valid_branch_chart_2
  have hcovers : ratio_set_condition U T := witness_second_sep.covers
  have has_good_limit_6 : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation κ := cone_shift_bound _ hα h_obtained_component_3
  have has_good_limit_10 : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation ((P.m : ℝ) • ψ) := cone_shift_bound _ hα h_theta_4
  have has_good_limit_7 : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation ψ := by
    have hψ : ψ = (P.m : ℝ)⁻¹ • ((P.m : ℝ) • ψ) := by
      rw [smul_smul, inv_mul_cancel₀ (by exact_mod_cast hm.ne'), one_smul]
    rw [hψ]
    exact Submodule.smul_mem _ _ has_good_limit_10
  have h_good_limit_2 : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation P.θ :=
    Submodule.sub_mem _ (cone_bound_implies_weak_bound (h_generic 2)) (cone_bound_implies_weak_bound (h_generic 3))
  have good_limit : ∀ v, U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation (U.matrix_patch ((P.m : ℝ) • ψ) κ v) := fun v =>
    Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (cone_bound_implies_weak_bound hα))
      (Submodule.smul_mem _ _ has_good_limit_10)) (Submodule.smul_mem _ _ has_good_limit_6)
  have has_good_limit_4 : ∀ M j e r, U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation (target A P a U c M j e r) := fun M j e r =>
    Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ has_good_limit_6)
      (Submodule.smul_mem _ _ (Submodule.sub_mem _ (cone_bound_implies_weak_bound (h_generic 0)) (cone_bound_implies_weak_bound (h_generic 1)))))
      (Submodule.smul_mem _ _ (cone_bound_implies_weak_bound (h_generic 4)))) (Submodule.smul_mem _ _ (cone_bound_implies_weak_bound h_det_norm_lower_bound))
  have is_trivial_patch : ∀ v γ, (T γ).has_log_norm_bound (U.matrix_patch ((P.m : ℝ) • ψ) κ v) := by
    intro v γ
    have bilinear_sum_eq : U.matrix_patch ((P.m : ℝ) • ψ) κ v =
        0 + ((v.1 : ℤ) : ℝ) • U.α + ((v.2.1 : ℤ) : ℝ) • ((P.m : ℝ) • ψ) + ((v.2.2 : ℤ) : ℝ) • κ := by
      simp [structure_with_polynomial_data.matrix_patch]
    rw [bilinear_sum_eq]
    exact cone_add_scaled principal U _ (cone_add_scaled principal U _
      (cone_add_scaled principal U _ (cone_contains_zero principal U _) (hT γ).2.2.1) (hT γ).2.2.2.1)
      (hT γ).2.2.2.2.1
  have t_gamma_is_trivial : ∀ M j e r γ, (T γ).has_log_norm_bound (target A P a U c M j e r) := by
    intro M j e r γ
    have hγ := hT γ
    rw [target_expansion_formula]
    refine cone_add_scaled principal U _ (cone_add_scaled principal U _ (cone_add_scaled principal U _
      (cone_add_scaled principal U _ (cone_add_scaled principal U _ (cone_contains_zero principal U _)
      hγ.2.2.2.2.1) (hγ.2.2.2.2.2.2 0)) (hγ.2.2.2.2.2.2 1)) (hγ.2.2.2.2.2.2 4)) hγ.2.2.2.2.2.1
  have h_second_component_4 : ∀ Λ, ContinuousOn Λ U.Ω → (∀ γ, (T γ).has_log_norm_bound Λ) → B.sublevel_set_inclusion U κ Λ := fun Λ hΛ h_trivial_implies_inclusion =>
    h.norm_bound_term (n + 1) N (complex_points_of_subalgebra R) U B T P.θ κ Λ (fun γ => a (b γ)) h_homogeneous_4 hcovers (h_cong_lift κ has_good_limit_6).1 hΛ
      (fun γ => ⟨(hT γ).1, h_trivial_implies_inclusion γ, (hT γ).2.1⟩) det_bound_divisibility
  have h_condition_5 : B.one_dim_setup U ψ κ P.θ P.m :=
    { prime_homogeneous_ideal_from_evaluation := h_homogeneous_4
      pos := hm
      bound := h.bound (n + 1) (complex_points_of_subalgebra R) U B ψ valid_branch_chart_2 has_good_limit_7
        (((principal (n + 1) (complex_points_of_subalgebra R) U P.ψ ψ).2.2.2 hle').2.2 hle B h_rotation_invariant)
      order_triviality := h.order_triviality (n + 1) (complex_points_of_subalgebra R) U B P.θ valid_branch_chart_2 h_good_limit_2 det_bound_divisibility gen_val_le_one
      over_set_definition := h.over_set_definition (n + 1) N (complex_points_of_subalgebra R) U B T P.θ (fun γ => a (b γ)) h_homogeneous_4 hcovers (fun γ => (hT γ).1) det_bound_divisibility
      free := ⟨c, h_obtained_component_3, h_theta_4⟩
      boundary := ⟨⟨P.image_of_e_as_finset 2, P.image_of_e_as_finset 3, h_generic 2, h_generic 3, rfl⟩, hθ⟩
      finite := finite (n + 1) N (complex_points_of_subalgebra R) U T P.θ κ (fun γ => a (b γ)) h_homogeneous_4 hcovers (h_cong_lift _ h_good_limit_2).1
        (h_cong_lift κ has_good_limit_6).1 (fun γ => ⟨(hT γ).1, (hT γ).2.1⟩)
      norm_bound_term := fun v => h_second_component_4 _ (h_cong_lift _ (good_limit v)).1 (is_trivial_patch v)
      exact := ⟨_, fun v => exact (n + 1) _ N c (complex_points_of_subalgebra R) U _ infinite_place_coefficient_data T σ a₀ h_homogeneous_4 h_trans_basis witness_second_sep _ (good_limit v)
        (is_trivial_patch v)⟩ }
  refine ⟨fun ε hε => ?_, fun M j e r => ⟨(h_cong_lift _ (has_good_limit_4 M j e r)).1, ?_⟩⟩
  · have hpos := h.positive n P.m (complex_points_of_subalgebra R) B U ψ κ P.θ h_condition_5 ε hε
    obtain ⟨C, hC⟩ := hle'
    have h_erase_last_prop : U.Le (κ - ψ + ε • U.α) (κ - P.ψ + ε • U.α) :=
      ⟨C, fun x hx => by simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; linarith [hC x hx]⟩
    exact ((principal (n + 1) (complex_points_of_subalgebra R) U _ _).2.2.2 h_erase_last_prop).2.1 hpos
  · rw [← cone_target_increment_step]
    exact base (n + 1) (complex_points_of_subalgebra R) U B κ _ valid_branch_chart_2
      (h_second_component_4 _ (h_cong_lift _ (has_good_limit_4 M j e r)).1 (t_gamma_is_trivial M j e r))

end bounded_height_framework.height_bound_conjectures_2.Cone
