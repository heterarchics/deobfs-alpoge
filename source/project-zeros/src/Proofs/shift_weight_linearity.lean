module

public import Proofs.cotorsion_add_identities
public import Proofs.finset_sum_cone_lemmas

@[expose] public section

open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.normed_smul_metric_space
variable {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {n n' x y z : X} {𝒦 : Set X}

theorem valid_params_probabilistic_independence_bounds.shift_add_distributes (h : n ⊞₂ n' = 0) (hx : valid_params_probabilistic_independence_bounds n n' x) (hy : valid_params_probabilistic_independence_bounds n n' y) (a b : ℝ≥0) :
    (x ⊞₂ a • n) ⊞₂ (y ⊞₂ b • n) = (x ⊞₂ y) ⊞₂ (a + b) • n := by
  rw [valid_params_probabilistic_independence_bounds.swap_additivity (antipodal_smul h a) (antipodal_smul h b) (hx.relation_smul_left a) (hy.relation_smul_left a)
    (hx.relation_smul_left b) (hy.relation_smul_left b) (((xor_zero_implies_opposite_elements h).smul a).relation_smul_left b), op_smul_add]

theorem valid_params_probabilistic_independence_bounds.weight_shift_linearity (h : n ⊞₂ n' = 0) (hx : valid_params_probabilistic_independence_bounds n n' x) (hz : valid_params_probabilistic_independence_bounds n n' z) (a : ℝ≥0) :
    inner_product_form z (x ⊞₂ a • n) = inner_product_form z x + a * inner_product_form z n := by
  rw [valid_params_probabilistic_independence_bounds.additive_pairing (antipodal_smul h a) (hx.relation_smul_left a) (hz.relation_smul_left a), inner_smul_right_normed_cone_structure]

theorem convex_hull_like_set.shift (flat : convex_hull_like_set 𝒦) (h : n ⊞₂ n' = 0) (phi_from_scaled : ∀ x ∈ 𝒦, valid_params_probabilistic_independence_bounds n n' x) :
    convex_hull_like_set {y | ∃ x ∈ 𝒦, ∃ a : ℝ≥0, y = x ⊞₂ a • n} := by
  have sum_of_coefficients := xor_zero_implies_opposite_elements h
  have key : ∀ t s, valid_params_probabilistic_independence_bounds n n' t → valid_params_probabilistic_independence_bounds n n' s → ∀ a : ℝ≥0, inner_product_form t (s ⊞₂ a • n) = inner_product_form t s + a * inner_product_form t n :=
    fun t s ht hs a => valid_params_probabilistic_independence_bounds.weight_shift_linearity h hs ht a
  refine ⟨⟨0, flat.zero, 0, by simp⟩, ?_, ?_, ?_⟩
  · rintro c _ ⟨x, hx, a, rfl⟩
    exact ⟨c • x, flat.smul c x hx, c * a, by rw [smul_dist_add, mul_smul]⟩
  · rintro _ ⟨x, hx, a, rfl⟩ _ ⟨y, hy, b, rfl⟩
    exact ⟨x ⊞₂ y, flat.box x hx y hy, a + b, valid_params_probabilistic_independence_bounds.shift_add_distributes h (phi_from_scaled x hx) (phi_from_scaled y hy) a b⟩
  · rintro _ ⟨x, hx, a, rfl⟩ _ ⟨y, hy, b, rfl⟩ _ ⟨z, hz, c, rfl⟩
    have one_point_to_k := phi_from_scaled x hx
    have one_point_to_pair_snd := phi_from_scaled y hy
    have smul_zero_is_zero := phi_from_scaled z hz
    have h_box := valid_params_probabilistic_independence_bounds.box h one_point_to_k one_point_to_pair_snd
    have power_2 : valid_params_probabilistic_independence_bounds n n' (z ⊞₂ c • n) := valid_params_probabilistic_independence_bounds.box h smul_zero_is_zero (sum_of_coefficients.smul c)
    have e1 : inner_product_form (z ⊞₂ c • n) (x ⊞₂ y) = inner_product_form z x + inner_product_form z y + c * (inner_product_form n x + inner_product_form n y) := by
      rw [inner_symm_normed_cone_structure, key _ _ h_box smul_zero_is_zero, inner_symm_normed_cone_structure (x ⊞₂ y) z, flat.add x hx y hy z hz,
        inner_symm_normed_cone_structure (x ⊞₂ y) n, valid_params_probabilistic_independence_bounds.weight_self_box_sum h one_point_to_k one_point_to_pair_snd]
    have e2 : ∀ t, valid_params_probabilistic_independence_bounds n n' t → inner_product_form (z ⊞₂ c • n) t = inner_product_form z t + c * inner_product_form n t := by
      intro t pt
      rw [inner_symm_normed_cone_structure, key _ _ pt smul_zero_is_zero, inner_symm_normed_cone_structure t z, inner_symm_normed_cone_structure t n]
    rw [valid_params_probabilistic_independence_bounds.shift_add_distributes h one_point_to_k one_point_to_pair_snd, key _ _ power_2 h_box, key _ _ power_2 one_point_to_k, key _ _ power_2 one_point_to_pair_snd, e1, e2 x one_point_to_k, e2 y one_point_to_pair_snd,
      e2 n sum_of_coefficients]
    push_cast
    ring

end entropy_decomposition_determinant.normed_smul_metric_space
