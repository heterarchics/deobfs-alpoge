module

public import Proofs.equiv_addition_rearrangement
public import Proofs.finsum_cone_properties

@[expose] public section

open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.normed_smul_metric_space
variable {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {n n' x y z : X} {𝒦 : Set X}

theorem sieve_parameter_conditions.add_smul_shift_additivity (h : n ⊞₂ n' = 0) (hx : sieve_parameter_conditions n n' x) (hy : sieve_parameter_conditions n n' y) (a b : ℝ≥0) :
    (x ⊞₂ a • n) ⊞₂ (y ⊞₂ b • n) = (x ⊞₂ y) ⊞₂ (a + b) • n := by
  rw [sieve_parameter_conditions.add_add_comm_cone (dist_zero_scalar_mul h a) (dist_zero_scalar_mul h b) (hx.subrelation_scalar_mult a) (hy.subrelation_scalar_mult a) (hx.subrelation_scalar_mult b)
    (hy.subrelation_scalar_mult b) (((zero_mem_congruence_set h).smul a).subrelation_scalar_mult b), midpoint_smul_add]

theorem sieve_parameter_conditions.weight_shift_linearity (h : n ⊞₂ n' = 0) (hx : sieve_parameter_conditions n n' x) (hz : sieve_parameter_conditions n n' z) (a : ℝ≥0) :
    inner_product_def z (x ⊞₂ a • n) = inner_product_def z x + a * inner_product_def z n := by
  rw [sieve_parameter_conditions.inner_add_le_right (dist_zero_scalar_mul h a) (hx.subrelation_scalar_mult a) (hz.subrelation_scalar_mult a), bregman_smul_right]

theorem convex_hull_like_set.shift (flat : convex_hull_like_set 𝒦) (h : n ⊞₂ n' = 0) (eval_with_bound : ∀ x ∈ 𝒦, sieve_parameter_conditions n n' x) :
    convex_hull_like_set {y | ∃ x ∈ 𝒦, ∃ a : ℝ≥0, y = x ⊞₂ a • n} where
  zero := ⟨0, flat.zero, 0, by simp⟩
  smul c := by
    rintro _ ⟨x, hx, a, rfl⟩
    exact ⟨c • x, flat.smul c x hx, c * a, by rw [smul_sup_2, smul_smul]⟩
  box := by
    rintro _ ⟨x, hx, a, rfl⟩ _ ⟨y, hy, b, rfl⟩
    exact ⟨x ⊞₂ y, flat.box x hx y hy, a + b, sieve_parameter_conditions.add_smul_shift_additivity h (eval_with_bound x hx) (eval_with_bound y hy) a b⟩
  add := by
    rintro _ ⟨x, hx, a, rfl⟩ _ ⟨y, hy, b, rfl⟩ _ ⟨z, hz, c, rfl⟩
    have hxy := flat.box x hx y hy
    have quadratic_form_bound_diagonal_condition : sieve_parameter_conditions n n' (z ⊞₂ c • n) := sieve_parameter_conditions.box h (eval_with_bound z hz) ((zero_mem_congruence_set h).smul c)
    have inner : ∀ u ∈ 𝒦, inner_product_def (z ⊞₂ c • n) u = inner_product_def z u + c * inner_product_def n u := fun u hu => by
      rw [dist_symm_normed_cone_structure, sieve_parameter_conditions.weight_shift_linearity h (eval_with_bound z hz) (eval_with_bound u hu), dist_symm_normed_cone_structure u, dist_symm_normed_cone_structure u]
    rw [sieve_parameter_conditions.add_smul_shift_additivity h (eval_with_bound x hx) (eval_with_bound y hy), sieve_parameter_conditions.weight_shift_linearity h (eval_with_bound _ hxy) quadratic_form_bound_diagonal_condition, sieve_parameter_conditions.weight_shift_linearity h (eval_with_bound x hx) quadratic_form_bound_diagonal_condition,
      sieve_parameter_conditions.weight_shift_linearity h (eval_with_bound y hy) quadratic_form_bound_diagonal_condition, inner _ hxy, inner x hx, inner y hy, flat.add x hx y hy z hz,
      sieve_parameter_conditions.norm_add_distrib h (eval_with_bound x hx) (eval_with_bound y hy), NNReal.coe_add]
    ring

end entropy_decomposition_determinant.normed_smul_metric_space
