module

public import Proofs.normed_cone_structure_laws

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace normed_smul_metric_space
variable {X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {n n' x y z : X}
theorem dist_zero_characterization (h : n ⊞₂ n' = 0) : norm_from_origin n' = norm_from_origin n ∧ inner_product_form n n' = -norm_from_origin n ^ 2 ∧ dist n n' = 2 * norm_from_origin n := by
  have h₁ : norm_from_origin n' = norm_from_origin n := by rw [← dist_self_add_eq_norm n n', h, norm_from_origin]
  have h₂ : inner_product_form n n' = -norm_from_origin n ^ 2 := by
    have := norm_add_sq_x n n'
    rw [h, h₁, norm_zero_normed_cone_structure_2] at this
    linarith
  refine ⟨h₁, h₂, ?_⟩
  rw [← pow_left_inj₀ dist_nonneg (mul_nonneg zero_le_two (norm_nonneg_normed_cone_structure_2 n)) two_ne_zero, dist_sq_formula_geodesic_square_embedding, h₁, h₂]
  ring
theorem dist_zero_sufficient (h : norm_from_origin n' = norm_from_origin n) (h' : inner_product_form n n' ≤ -norm_from_origin n ^ 2) : n ⊞₂ n' = 0 := by
  have h₁ : norm_from_origin (n ⊞₂ n') ^ 2 ≤ 0 := by rw [norm_add_sq_x, h]; linarith
  exact norm_eq_zero_iff_normed_cone_structure.1 ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm h₁ (sq_nonneg _)))
theorem dist_zero_scalar_mul (h : n ⊞₂ n' = 0) (a : ℝ≥0) : a • n ⊞₂ a • n' = 0 := by rw [← smul_sup_x, h, norm_smul_zero]
theorem dist_zero_pairing_nonpos (h : n ⊞₂ n' = 0) (z : X) : inner_product_form z n + inner_product_form z n' ≤ 0 := by simpa [h] using inner_add_le_right z n n'
theorem sieve_parameter_conditions.symm (h : sieve_parameter_conditions n n' z) : sieve_parameter_conditions n' n z := (add_comm _ _).trans h
theorem dist_relation_zero (n n' : X) : sieve_parameter_conditions n n' 0 := by simp [sieve_parameter_conditions]
theorem zero_mem_congruence_set (h : n ⊞₂ n' = 0) : sieve_parameter_conditions n n' n := by simp [sieve_parameter_conditions, inner_self_eq_norm_sq_normed_cone_structure_2, (dist_zero_characterization h).2.1]
theorem sieve_parameter_conditions.smul (hz : sieve_parameter_conditions n n' z) (a : ℝ≥0) : sieve_parameter_conditions n n' (a • z) := by
  rw [sieve_parameter_conditions, bregman_smul_left, bregman_smul_left, ← mul_add, hz, mul_zero]
theorem sieve_parameter_conditions.subrelation_scalar_mult (hz : sieve_parameter_conditions n n' z) (a : ℝ≥0) : sieve_parameter_conditions (a • n) (a • n') z := by
  rw [sieve_parameter_conditions, bregman_smul_right, bregman_smul_right, ← mul_add, hz, mul_zero]
theorem sieve_parameter_conditions.box (h : n ⊞₂ n' = 0) (hx : sieve_parameter_conditions n n' x) (hy : sieve_parameter_conditions n n' y) : sieve_parameter_conditions n n' (x ⊞₂ y) := by
  have h₁ := inner_add_le_right n x y
  have h₂ := inner_add_le_right n' x y
  rw [dist_symm_normed_cone_structure n, dist_symm_normed_cone_structure n, dist_symm_normed_cone_structure n] at h₁
  rw [dist_symm_normed_cone_structure n', dist_symm_normed_cone_structure n', dist_symm_normed_cone_structure n'] at h₂
  exact le_antisymm (dist_zero_pairing_nonpos h _) (by linarith [hx.ge, hy.ge])
theorem congruence_set_is_closed (n n' : X) : IsClosed {z | sieve_parameter_conditions n n' z} :=
  isClosed_eq ((inner_continuous_normed_cone_structure_2.comp (.prodMk_left n)).add (inner_continuous_normed_cone_structure_2.comp (.prodMk_left n'))) continuous_const
theorem congruence_set_compact (h : n ⊞₂ n' = 0) : katet_metric_space.closed_convex_nonempty {z | sieve_parameter_conditions n n' z} :=
  ⟨congruence_set_is_closed n n', closed_under_smul_and_midpoint_is_convex (fun a _ hx => sieve_parameter_conditions.smul hx a) fun _ hx _ hy => sieve_parameter_conditions.box h hx hy, 0, dist_relation_zero n n'⟩
theorem sieve_parameter_conditions.norm_add_distrib (h : n ⊞₂ n' = 0) (hx : sieve_parameter_conditions n n' x) (hy : sieve_parameter_conditions n n' y) :
    inner_product_form n (x ⊞₂ y) = inner_product_form n x + inner_product_form n y := by
  have h₁ := inner_add_le_right n' x y
  have h₂ := dist_zero_pairing_nonpos h (x ⊞₂ y)
  rw [dist_symm_normed_cone_structure n', dist_symm_normed_cone_structure n', dist_symm_normed_cone_structure n'] at h₁
  refine le_antisymm ?_ (inner_add_le_right n x y)
  rw [dist_symm_normed_cone_structure n, dist_symm_normed_cone_structure n, dist_symm_normed_cone_structure n]
  linarith [hx.ge, hy.ge]
theorem sieve_parameter_conditions.relation_descend (h : n ⊞₂ n' = 0) (hx : sieve_parameter_conditions n n' x) : x ⊞₂ n ⊞₂ n' = x := by
  obtain ⟨hn, hi, -⟩ := dist_zero_characterization h
  have h₁ : norm_from_origin (x ⊞₂ n ⊞₂ n') ^ 2 = norm_from_origin x ^ 2 := by
    rw [norm_add_sq_x, norm_add_sq_x, dist_symm_normed_cone_structure _ n', sieve_parameter_conditions.norm_add_distrib ((add2_comm n' n).trans h) hx.symm (zero_mem_congruence_set h).symm,
      dist_symm_normed_cone_structure n', dist_symm_normed_cone_structure n', hn, hi]
    linarith [hx.ge, hx.le]
  have h₂ := inner_add_le_right x (x ⊞₂ n) n'
  have h₃ := inner_add_le_right x x n
  have h₄ : dist x (x ⊞₂ n ⊞₂ n') ^ 2 ≤ 0 := by
    rw [inner_self_eq_norm_sq_normed_cone_structure_2] at h₃
    rw [dist_sq_formula_geodesic_square_embedding, h₁]
    linarith [hx.ge]
  exact (eq_of_dist_eq_zero ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm h₄ (sq_nonneg _)))).symm
theorem sieve_parameter_conditions.inner_add_le_right (h : n ⊞₂ n' = 0) (hx : sieve_parameter_conditions n n' x) (hz : sieve_parameter_conditions n n' z) :
    inner_product_form z (x ⊞₂ n) = inner_product_form z x + inner_product_form z n := by
  have h₁ := normed_smul_metric_space.inner_add_le_right z (x ⊞₂ n) n'
  rw [hx.relation_descend h] at h₁
  exact le_antisymm (by linarith [hz.ge]) (normed_smul_metric_space.inner_add_le_right z x n)
theorem sieve_parameter_conditions.shift_isometry (h : n ⊞₂ n' = 0) (hx : sieve_parameter_conditions n n' x) (hy : sieve_parameter_conditions n n' y) :
    dist (x ⊞₂ n) (y ⊞₂ n) = dist x y := by
  have h₁ := normed_smul_metric_space.shift_isometry x n y n
  have h₂ := normed_smul_metric_space.shift_isometry (x ⊞₂ n) n' (y ⊞₂ n) n'
  rw [hx.relation_descend h, hy.relation_descend h] at h₂
  rw [dist_self, add_zero] at h₁ h₂
  exact le_antisymm h₁ h₂
theorem sieve_parameter_conditions.shift_assoc (h : n ⊞₂ n' = 0) (hx : sieve_parameter_conditions n n' x) (hy : sieve_parameter_conditions n n' y) : x ⊞₂ y ⊞₂ n = x ⊞₂ (y ⊞₂ n) := by
  have hn : norm_from_origin (x ⊞₂ y ⊞₂ n) ^ 2 = norm_from_origin (x ⊞₂ (y ⊞₂ n)) ^ 2 := by
    rw [norm_add_sq_x, norm_add_sq_x, norm_add_sq_x, norm_add_sq_x, dist_symm_normed_cone_structure _ n, hx.norm_add_distrib h hy, hy.inner_add_le_right h hx,
      dist_symm_normed_cone_structure n, dist_symm_normed_cone_structure n]
    ring
  refine midpoint_eq_of_diam_bound (le_of_sq_le_sq hn.le (norm_nonneg_normed_cone_structure_2 _)) ?_
  have h₁ := normed_smul_metric_space.inner_add_le_right (x ⊞₂ y ⊞₂ n) y n
  have h₂ : ∀ z, inner_product_form z x + inner_product_form z y + inner_product_form z n ≤ inner_product_form (x ⊞₂ y ⊞₂ n) z := fun z => by
    rw [dist_symm_normed_cone_structure _ z]
    linarith [normed_smul_metric_space.inner_add_le_right z (x ⊞₂ y) n, normed_smul_metric_space.inner_add_le_right z x y]
  have hx' := h₂ x
  have hy' := h₂ y
  have hn' := h₂ n
  rw [inner_self_eq_norm_sq_normed_cone_structure_2] at hx' hy' hn'
  rw [dist_symm_normed_cone_structure y x] at hy'
  rw [dist_symm_normed_cone_structure n x, dist_symm_normed_cone_structure n y] at hn'
  rw [norm_add_sq_x, norm_add_sq_x, hy.inner_add_le_right h hx]
  linarith
theorem sieve_parameter_conditions.congruence_set_smul_combine (h : n ⊞₂ n' = 0) (hx : sieve_parameter_conditions n n' x) (a b : ℝ≥0) :
    x ⊞₂ a • n ⊞₂ b • n = x ⊞₂ (a + b) • n ∧ x ⊞₂ (a + b) • n ⊞₂ b • n' = x ⊞₂ a • n := by
  have ha := (zero_mem_congruence_set h).smul a
  have h₁ : x ⊞₂ a • n ⊞₂ b • n = x ⊞₂ (a + b) • n := by
    rw [(hx.subrelation_scalar_mult b).shift_assoc (dist_zero_scalar_mul h b) (ha.subrelation_scalar_mult b), midpoint_smul_add]
  exact ⟨h₁, by rw [← h₁, ((hx.box h ha).subrelation_scalar_mult b).relation_descend (dist_zero_scalar_mul h b)]⟩
theorem box_product_relation {m m' : X} (h : n ⊞₂ n' = 0) (hm : m ⊞₂ m' = 0) (h₁ : sieve_parameter_conditions n n' m) (h₂ : sieve_parameter_conditions n n' m') :
    (m ⊞₂ n) ⊞₂ (m' ⊞₂ n') = 0 ∧ ∀ z, sieve_parameter_conditions n n' z → sieve_parameter_conditions m m' z → sieve_parameter_conditions (m ⊞₂ n) (m' ⊞₂ n') z := by
  have h' : n' ⊞₂ n = 0 := (add2_comm n' n).trans h
  obtain ⟨hn, hi, -⟩ := dist_zero_characterization h
  obtain ⟨hn', hi', -⟩ := dist_zero_characterization hm
  have h₃ : inner_product_form m n + inner_product_form m' n = 0 := by
    rw [dist_symm_normed_cone_structure m, dist_symm_normed_cone_structure m', ← h₁.norm_add_distrib h h₂, hm, inner_zero_left_normed_cone_structure_2]
  have e₁ : inner_product_form m n + inner_product_form m n' = 0 := h₁
  have e₂ : inner_product_form m' n + inner_product_form m' n' = 0 := h₂
  have hsq : norm_from_origin (m' ⊞₂ n') ^ 2 = norm_from_origin (m ⊞₂ n) ^ 2 := by
    rw [norm_add_sq_x, norm_add_sq_x, hn, hn']
    linarith
  refine ⟨dist_zero_sufficient ((pow_left_inj₀ (norm_nonneg_normed_cone_structure_2 _) (norm_nonneg_normed_cone_structure_2 _) two_ne_zero).1 hsq) (le_of_eq ?_),
    fun z hz hz' => ?_⟩
  · rw [h₂.symm.inner_add_le_right h' (h₁.box h (zero_mem_congruence_set h)).symm, dist_symm_normed_cone_structure _ m', dist_symm_normed_cone_structure _ n', h₁.inner_add_le_right h h₂,
      h₁.symm.norm_add_distrib h' (zero_mem_congruence_set h).symm, norm_add_sq_x, dist_symm_normed_cone_structure m' m, dist_symm_normed_cone_structure n' m, dist_symm_normed_cone_structure n' n, hi, hi']
    linarith
  · rw [sieve_parameter_conditions, h₁.inner_add_le_right h hz, h₂.symm.inner_add_le_right h' hz.symm]
    linarith [hz.ge, hz.le, hz'.ge, hz'.le]
end normed_smul_metric_space

end entropy_decomposition_determinant
