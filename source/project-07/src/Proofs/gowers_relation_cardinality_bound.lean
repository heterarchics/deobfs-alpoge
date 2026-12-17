module
public import Proofs.gowers_sphere_energy_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.divisor_bound_lattice_geometry.gowers_sphere_energy_bounds

open Classical in
private theorem double_sum_bound_by_degree {β : Type*} (T : Finset β) (P : β → β → Prop) (u : β → ℝ)
    (hu : ∀ x, 0 ≤ u x) (K : ℝ) (h : ∀ x ∈ T, ((T.filter (P x)).card : ℝ) ≤ K) :
    ∑ x ∈ T, ∑ y ∈ T, (if P x y then u x else 0) ≤ K * ∑ x ∈ T, u x := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (h x hx) (hu x)

private theorem sum_squared_norms_over_product_set (d n : ℕ) (a : (Fin d → ℤ) → ℂ) :
    ∑ x ∈ sphere_integer_points d n ×ˢ sphere_integer_points d n, ‖a x.1‖ ^ 2 * ‖a x.2‖ ^ 2 = l2_mass_on_sphere d n a ^ 2 := by
  rw [Finset.sum_product, l2_mass_on_sphere, sq (∑ x ∈ sphere_integer_points d n, ‖a x‖ ^ 2), Finset.sum_mul_sum]

open Classical in
private theorem ncard_filter_eq_card_filter (d n : ℕ) (Q : (Fin d → ℤ) × (Fin d → ℤ) → Prop) :
    {int_to_zmod_reduction : (Fin d → ℤ) × (Fin d → ℤ) | int_to_zmod_reduction.1 ∈ sphere_integer_points d n ∧ int_to_zmod_reduction.2 ∈ sphere_integer_points d n ∧ Q int_to_zmod_reduction}.ncard =
      ((sphere_integer_points d n ×ˢ sphere_integer_points d n).filter Q).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext int_to_zmod_reduction
  simp [Finset.mem_product, and_assoc]

open Classical in
private theorem quadruple_sum_expansion (d n : ℕ)
    (R : (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → Prop) (a : (Fin d → ℤ) → ℂ) :
    quadruple_sum_with_relation d n R a = ∑ x ∈ sphere_integer_points d n ×ˢ sphere_integer_points d n, ∑ y ∈ sphere_integer_points d n ×ˢ sphere_integer_points d n,
      (if R x.1 x.2 y.1 y.2 then ‖a x.1‖ * ‖a x.2‖ * ‖a y.1‖ * ‖a y.2‖ else 0) := by
  simp only [quadruple_sum_with_relation, Finset.sum_product]

theorem gowers_bound_via_relation_cardinality_main : determinant_row_operations := by
  classical
  intro d n R K a h₁ h₂
  set T := sphere_integer_points d n ×ˢ sphere_integer_points d n
  set u : (Fin d → ℤ) × (Fin d → ℤ) → ℝ := fun x => ‖a x.1‖ ^ 2 * ‖a x.2‖ ^ 2
  have hu : ∀ x, 0 ≤ u x := fun x => by positivity
  have hsum : ∑ x ∈ T, u x = l2_mass_on_sphere d n a ^ 2 := sum_squared_norms_over_product_set d n a
  have first_map_eq : ∑ x ∈ T, ∑ y ∈ T, (if R x.1 x.2 y.1 y.2 then u x else 0) ≤ K * l2_mass_on_sphere d n a ^ 2 := by
    rw [← hsum]
    refine double_sum_bound_by_degree T (fun x y => R x.1 x.2 y.1 y.2) u hu K fun x hx => ?_
    rw [Finset.mem_product] at hx
    have hx' := h₁ x.1 hx.1 x.2 hx.2
    simpa only [ncard_filter_eq_card_filter] using hx'
  have h_second_in_k0 : ∑ x ∈ T, ∑ y ∈ T, (if R x.1 x.2 y.1 y.2 then u y else 0) ≤ K * l2_mass_on_sphere d n a ^ 2 := by
    rw [Finset.sum_comm, ← hsum]
    refine double_sum_bound_by_degree T (fun y x => R x.1 x.2 y.1 y.2) u hu K fun y hy => ?_
    rw [Finset.mem_product] at hy
    have hy' := h₂ y.1 hy.1 y.2 hy.2
    simpa only [ncard_filter_eq_card_filter] using hy'
  rw [quadruple_sum_expansion]
  calc ∑ x ∈ T, ∑ y ∈ T, (if R x.1 x.2 y.1 y.2 then ‖a x.1‖ * ‖a x.2‖ * ‖a y.1‖ * ‖a y.2‖ else 0)
      ≤ ∑ x ∈ T, ∑ y ∈ T, (2⁻¹ * (if R x.1 x.2 y.1 y.2 then u x else 0) +
          2⁻¹ * (if R x.1 x.2 y.1 y.2 then u y else 0)) := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        split_ifs
        · nlinarith [two_mul_le_add_sq (‖a x.1‖ * ‖a x.2‖) (‖a y.1‖ * ‖a y.2‖)]
        · simp
    _ = 2⁻¹ * (∑ x ∈ T, ∑ y ∈ T, (if R x.1 x.2 y.1 y.2 then u x else 0)) +
          2⁻¹ * (∑ x ∈ T, ∑ y ∈ T, (if R x.1 x.2 y.1 y.2 then u y else 0)) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ 2⁻¹ * (K * l2_mass_on_sphere d n a ^ 2) + 2⁻¹ * (K * l2_mass_on_sphere d n a ^ 2) := by gcongr
    _ = K * l2_mass_on_sphere d n a ^ 2 := by ring

end bounded_height_framework.divisor_bound_lattice_geometry.gowers_sphere_energy_bounds
