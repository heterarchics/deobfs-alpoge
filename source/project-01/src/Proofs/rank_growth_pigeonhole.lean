import Proofs.span_submodule_heights
import Proofs.product_span_rank_bounds
set_option autoImplicit false

theorem theta_abelian_variety_heights.P.rank_growth_pigeonhole_instance : theta_abelian_variety_heights.rank_growth_pigeonhole := by
  intro ι Z _ y S k₀ m N J hy hS
  have : Infinite theta_abelian_variety_heights.Q := Infinite.of_injective (Nat.cast : ℕ → theta_abelian_variety_heights.Q) Nat.cast_injective
  have : Nonempty S := hS.to_subtype
  have hy' : ∀ z : S, (fun z : S => y z) z ≠ 0 := fun z => hy z
  have hr : ∀ e, theta_abelian_variety_heights.rank_in_subset e y S = Module.finrank theta_abelian_variety_heights.Q (theta_abelian_variety_heights.P.product_span_rank_bounds_2.product_span_submodule_product_span_rank_bounds e fun z : S => y z) := fun e => rfl
  have poly_q := fun e => theta_abelian_variety_heights.P.product_span_rank_bounds_2.product_span_rank_bounds (fun z : S => y z) hy' e
  refine ⟨fun e => ?_, fun hN left_kernel_of_one_minus_eps => ?_⟩
  · simp only [hr]
    exact poly_q e
  · obtain ⟨i, hi, h⟩ := theta_abelian_variety_heights.P.product_span_rank_bounds_2.basic_bounds (fun i => theta_abelian_variety_heights.rank_in_subset (k₀ + i * m) y S) N J hN
      (by simp only [hr]; exact (poly_q _).1)
      (lt_of_le_of_lt (by simp only [hr]; exact (poly_q _).2.2) left_kernel_of_one_minus_eps)
    refine ⟨i, hi, ?_⟩
    have h' : N * theta_abelian_variety_heights.rank_in_subset (k₀ + (i + 1) * m) y S ≤ (N + 1) * theta_abelian_variety_heights.rank_in_subset (k₀ + i * m) y S := h
    have e1 : k₀ + (i + 1) * m = k₀ + i * m + m := by ring
    rw [e1] at h'
    exact h'
