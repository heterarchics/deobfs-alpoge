module
public import Proofs.rational_approx_witt_vector

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.shift_invariance_bounds

private theorem submodule_valuation_mul {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι : Type}
    (M : Submodule K (witt_mv_polynomial K n ι)) {k₁ κ k₂ : ℝ} (hk : k₁ + κ ≤ k₂) {x y : witt_mv_polynomial K n ι}
    (hx : x ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 k₁) (hy : y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 κ) :
    x * y ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 k₂ := by
  have hle : M * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 k₁ * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 κ ≤
      M * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 k₂ := by
    rw [mul_assoc]
    refine Submodule.mul_le.2 fun m hm z hz => Submodule.mul_mem_mul hm ?_
    exact (Submodule.mul_le.2 fun u hu v boolean_component_weight =>
      mem_closed_sublevel_iff.2 fun b hb => (mem_closed_sublevel_iff.1 (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hu boolean_component_weight) b hb).trans hk) hz
  exact hle (Submodule.mul_mem_mul hx hy)

end bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.shift_invariance_bounds in
theorem bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring.homogeneous_polynomial_existence_result : bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring.homogeneous_polynomial_existence_witt_vector_filtration_and_weighted_graded := by
  intro s n k θ a κ h_e_three p _ h_field_prop K _ _ _ α β _ _ den num σ _ _ e M E k₁ k₂ Q γ hn hcard hθ he h_intro_var_37 h_log_height_nonneg_2 hQ hγ hk hH
  classical
  have coroot_commutes_with_other_e : Function.Injective fun x : σ => (Sum.inl (e x) : α ⊕ β) := Sum.inl_injective.comp he
  have h1 : ∀ _ : σ, 1 ≤ n := fun _ => hn
  have hsum : ∑ _l : σ, (n - 1) ≤ s * (n - 1) := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hcard
  have hγ' : ((a + θ : ℕ) : ℝ) * γ ≤ (((a + θ) * k : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left hγ (Nat.cast_nonneg _)
  obtain ⟨h₀, δ, hh₀, hhom, hδ, h_mem_ideal_2⟩ := h_e_three p h_field_prop K σ (fun _ => n) (Q ^ (a + θ)) ((a + θ : ℕ) * γ) h1 hsum
    (pow_ne_zero _ h_log_height_nonneg_2) (pow_mem_valuation_set_graded_ideal_witt_constructions_4 hQ _) hγ'
  have scaled_eval_bound : map_stab p (fun _ : σ => n) K h₀ ∈ weight_eq_submodule p (fun _ : σ => n) K 1 δ := algebra_map_homogeneous_degree_bound h1 hhom
  have hG := filtration_membership_span_decomposition (pow_mem_valuation_set_graded_ideal_witt_constructions_4 hQ _) scaled_eval_bound h_mem_ideal_2
  obtain ⟨s₀⟩ := ‹Nonempty σ›
  set B := map_stab p (fun _ : σ => n) K (X s₀ ^ (κ - δ)) with b_def
  have hB : B ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : σ => n) K 1 (κ - δ : ℕ) :=
    mem_closed_sublevel_iff.2 fun b hb => (mem_valuation_set_iff_val_eq.1 (algebra_map_homogeneous_degree_bound h1 (isHomogeneous_X_pow s₀ (κ - δ))) b hb).le
  have scaling_factor_prop : ((κ - δ : ℕ) : ℝ) + δ = κ := by rw [← Nat.cast_add, Nat.sub_add_cancel hδ]
  have h_theta_2 : (2 * ((s * (n - 1) : ℕ) : ℝ)) ≤ (θ : ℝ) - 1 := by
    have h2 : ((2 * (s * (n - 1)) + 1 : ℕ) : ℝ) ≤ θ := by
      exact_mod_cast (show 2 * (s * (n - 1)) + 1 ≤ θ by rw [← mul_assoc]; exact hθ)
    push_cast at h2 ⊢
    linarith
  let Φ : witt_mv_polynomial K n σ →ₗ[K] witt_mv_polynomial K n (α ⊕ β) :=
    (LinearMap.mulLeft K (witt_denominator_power p K n (β := β) den ^ E)).comp
      ((pull p K n fun x : σ => (Sum.inl (e x) : α ⊕ β)).toLinearMap.comp (LinearMap.mulLeft K B))
  have hΦ : Φ (map_stab p (fun _ : σ => n) K h₀) ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (k₂ : ℝ) := by
    refine (Submodule.span_le (p := (M * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (k₂ : ℝ)).comap Φ)).2 ?_ hG
    rintro x ⟨I, hI, A, hA, rfl⟩
    have h_le_2 : dual_vector_sum_formula p 1 I ≤ (θ : ℝ) - 1 := by
      push_cast at hI h_theta_2 ⊢
      linarith
    have hBA : B * A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : σ => n) K 1 κ := by
      have := mul_mem_valuation_set_graded_ideal_witt_constructions_2 hB hA
      rwa [scaling_factor_prop] at this
    have pullback_pos_def_instance := (h_intro_var_37 _ coroot_commutes_with_other_e).1 1 κ (B * A) hBA
    have hk' : (k₁ : ℝ) + κ ≤ k₂ := by exact_mod_cast hk
    have hmem := submodule_valuation_mul M hk' (hH I h_le_2) pullback_pos_def_instance
    show Φ (D p K I (Q ^ (a + θ)) * A) ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (k₂ : ℝ)
    simp only [Φ, LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply]
    convert hmem using 1
    rw [map_mul, map_mul, map_mul]
    ring
  refine ⟨X s₀ ^ (κ - δ) * h₀, mul_ne_zero (pow_ne_zero _ (X_ne_zero s₀)) hh₀, ?_, ?_⟩
  · have := (isHomogeneous_X_pow s₀ (κ - δ)).mul hhom
    rwa [Nat.sub_add_cancel hδ] at this
  · rw [← (h_intro_var_37 _ coroot_commutes_with_other_e).2.2.2.1, map_mul]
    exact hΦ
