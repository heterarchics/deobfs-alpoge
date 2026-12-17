import Proofs.irreducibility_framework

set_option autoImplicit false

open Filter Topology

theorem ideal_saturation_main_theorems.chained_four_hypothesis_implication : ideal_saturation_main_theorems.auxiliary_data_spectral_sl2_analytic → ideal_saturation_main_theorems.field_generation_and_discriminant_condition → ideal_saturation_main_theorems.nonvanishing_density_property → ideal_saturation_main_theorems.abstract_proliferation_with_weight → ideal_saturation_main_theorems.abstract_proliferation_locally_constant := by
  classical
  intro _ pointwise_eq_of_set_family de range_x_subset_elim_x_y E _ _ p m A τ δ₀ δ y hb hr hδ ν hν φ φ'
  obtain ⟨B, c, symmetry_condition, pointwise_eq_of_set_family⟩ := pointwise_eq_of_set_family ℂ E p m A τ δ₀ δ y hb hr hδ
  replace de := de ℂ E p m A τ δ₀ δ y hb hr hδ
  obtain ⟨f, g, g_at_base, h⟩ := range_x_subset_elim_x_y E p m A τ δ₀ δ y hb hr hδ (fun _ => 1) (fun ψ => if ν ψ = ν φ' then 1 else 0) 2 0 ⟨φ, one_pos⟩
    (fun ψ R _ _ => ⟨zero_le_one, by split_ifs <;> norm_num⟩) fun U Φ hU w hw => ⟨continuousAt_const,
      fun z => absurd z one_ne_zero, fun _ => ⟨(analyticAt_const (v := if ν (Φ w) = ν φ' then (1 : ℂ) else 0)).congr
        ((hν U Φ hU w hw).mono fun w' e => by simp only [e]), fun _ => ⟨fun _ => 0, 0, analyticAt_const, by simp, by simp⟩⟩⟩
  have of_target : ∀ ψ : A →ₐ[ℂ] ℂ, ∃ ψ' : A →ₐ[ℂ] ℂ, ψ' g ≠ 0 ∧ ν ψ' = ν ψ := fun ψ => by
    have s0 : 0 ≤ ∑ i, ‖ψ (y i)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    obtain ⟨Φ, h1, h2, -⟩ := pointwise_eq_of_set_family ψ (1 + ∑ i, ‖ψ (y i)‖) (le_add_of_nonneg_right s0) fun i =>
      (Finset.single_le_sum (f := fun i => ‖ψ (y i)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left zero_le_one)
    have mem := Metric.mem_ball_self (x := fun i => ψ (τ i)) (ε := (B * (1 + ∑ i, ‖ψ (y i)‖) ^ c)⁻¹) (by positivity)
    obtain ⟨w, h3, h4⟩ := (((de g g_at_base).2 _ Φ h1 _ mem).and_eventually (hν _ Φ h1 _ mem)).exists
    exact ⟨Φ w, h3, h4.trans (congrArg ν h2)⟩
  obtain ⟨ψ, a1, a2⟩ := of_target φ
  obtain ⟨ψ', box_power, box_scalar_multiple⟩ := of_target φ'
  by_contra ne
  have c1 : (0 : ℂ) = ψ f / ψ g := (if_neg fun w => ne (a2.symm.trans w)).symm.trans (h ψ a1).2
  have c2 : (1 : ℂ) = ψ' f / ψ' g := (if_pos box_scalar_multiple).symm.trans (h ψ' box_power).2
  have pair_zero_eq_eq : f ≠ 0 := fun w => by simp [w] at c2
  have f1 : f - g ≠ 0 := fun w => by
    rw [sub_eq_zero.1 w, div_self a1] at c1
    exact zero_ne_one c1
  obtain ⟨χ, hχ⟩ := (de _ (mul_ne_zero (mul_ne_zero pair_zero_eq_eq f1) g_at_base)).1
  rw [map_mul, map_mul, map_sub] at hχ
  have d := right_ne_zero_of_mul hχ
  have matrix_divisibility_implies_subspace_preservation : (if ν χ = ν φ' then (1 : ℂ) else 0) = χ f / χ g := (h χ d).2
  rw [eq_div_iff d] at matrix_divisibility_implies_subspace_preservation
  refine left_ne_zero_of_mul hχ ?_
  rw [← matrix_divisibility_implies_subspace_preservation]
  split_ifs <;> ring
