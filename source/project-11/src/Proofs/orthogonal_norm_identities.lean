module

public import Proofs.extremal_norm_evaluation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.shifted_map_pairing_identities
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

section Cone
variable {X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {x y z : X} {n : ℝ}
theorem norm_bound_inner_product (hx : norm_from_origin x ^ 2 = n) (hxy : inner_product_form x y = 0) : n ≤ inner_product_form x (x ⊞₂ y) := by
  have := inner_add_le_right x x y
  rwa [inner_self_eq_norm_sq_normed_cone_structure_2, hx, hxy, add_zero] at this
theorem orthogonal_sum_norm_squared (hx : norm_from_origin x ^ 2 = n) (hy : norm_from_origin y ^ 2 = n) (hxy : inner_product_form x y = 0) :
    norm_from_origin (x ⊞₂ y) ^ 2 = 2 * n := by rw [norm_add_sq_x, hx, hy, hxy]; ring
theorem orthogonal_sum_norm_equality (hx : norm_from_origin x ^ 2 = n) (hy : norm_from_origin y ^ 2 = n) (hz : norm_from_origin z ^ 2 = n) (hxy : inner_product_form x y = 0)
    (hxz : inner_product_form x z = 0) : norm_from_origin (x ⊞₂ y) = norm_from_origin (x ⊞₂ z) :=
  (sq_eq_sq₀ (norm_nonneg_normed_cone_structure_2 _) (norm_nonneg_normed_cone_structure_2 _)).1 (by rw [orthogonal_sum_norm_squared hx hy hxy, orthogonal_sum_norm_squared hx hz hxz])
theorem orthogonal_sum_inner_product_bound (hx : norm_from_origin x ^ 2 = n) (hy : norm_from_origin y ^ 2 = n) (hz : norm_from_origin z ^ 2 = n) (hxy : inner_product_form x y = 0)
    (hxz : inner_product_form x z = 0) : inner_product_form (x ⊞₂ y) z ≤ n := by
  have h₁ := inner_add_le_right (x ⊞₂ y) x z
  have h₂ := (le_abs_self _).trans (inner_le_norm_mul_norm_normed_cone_structure_2 (x ⊞₂ y) (x ⊞₂ z))
  rw [← orthogonal_sum_norm_equality hx hy hz hxy hxz, ← pow_two, orthogonal_sum_norm_squared hx hy hxy] at h₂
  have h₃ := norm_bound_inner_product hx hxy
  rw [dist_symm_normed_cone_structure] at h₃
  linarith
theorem orthogonal_sum_equality_from_inner_product (hx : norm_from_origin x ^ 2 = n) (hy : norm_from_origin y ^ 2 = n) (hz : norm_from_origin z ^ 2 = n) (hxy : inner_product_form x y = 0)
    (hxz : inner_product_form x z = 0) (h : n ≤ inner_product_form (x ⊞₂ y) z) : x ⊞₂ y = x ⊞₂ z := by
  refine midpoint_eq_of_diam_bound (orthogonal_sum_norm_equality hx hy hz hxy hxz).le ?_
  have h₃ := norm_bound_inner_product hx hxy
  rw [dist_symm_normed_cone_structure] at h₃
  rw [orthogonal_sum_norm_squared hx hz hxz]
  linarith
end Cone

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : finite_strict_complete_distance.{0} K}
theorem three_point_set_card : Fintype.card (OnePoint (ZMod p)) = p + 1 :=
  (Fintype.card_option (α := ZMod p)).trans (by rw [ZMod.card])

theorem valuation_of_inverse_difference (z : OnePoint (ZMod p) → M.F) : ∃ h : linear_recurrence_and_polynomial_bounds p M, h.martingale_integrable ∧ norm_from_origin h = norm_at_infty z ∧
    norm_at_infty z ^ 2 = ∑ s, transcendental_extension_transcendental_valuation_approximation_2.lipschitz_extension (onepoint_embedding_zmodp_to_k p s) (z s) h - h.sup_value := by
  classical
  have H := satisfies_admissibility p (Finset.univ.map (onepoint_embedding_zmodp_to_k (K := K) p)) fun v => z (Function.invFun (onepoint_embedding_zmodp_to_k p) v)
  refine ⟨_, H.fin, invariant_under_point p _ _ OnePoint.infty, ?_⟩
  rw [norm_at_infty, evaluate_at_infty, ← invariant_under_point, ← H.eq, transcendental_extension_transcendental_valuation_approximation_2.polynomial_dominates, Finset.sum_map]
  simp only [Function.leftInverse_invFun (onepoint_embedding_zmodp_to_k (K := K) p).injective _]

theorem sum_inequality_one_point [DecidableEq (OnePoint (ZMod p))] (z : OnePoint (ZMod p) → M.F) {a b : OnePoint (ZMod p)}
    (hab : a ≠ b) {c : ℝ≥0} (hc : (c : ℝ) = p - 1) : ∑ s ∈ (Finset.univ.erase a).erase b,
      (norm_at_infty z ^ 2 - norm_at_infty z * norm_from_origin ((z a ⊞₂ z b) ⊞₂ c • z s)) ≤ 0 := by
  obtain ⟨h, hfin, hn, total_coeff_degree⟩ := valuation_of_inverse_difference z
  set T := (Finset.univ.erase a).erase b with hT
  have hb : b ∈ Finset.univ.erase a := by simp [hab.symm]
  have hcard : (T.card : ℝ) = c := by
    have : T.card + 1 + 1 = p + 1 := by
      rw [hT, Finset.card_erase_add_one hb, Finset.card_erase_add_one (Finset.mem_univ a), Finset.card_univ,
        three_point_set_card]
    have : (T.card : ℝ) + 1 + 1 = p + 1 := by exact_mod_cast this
    linarith
  have two := triangle_inequality_bound_probabilistic_independence_bounds p ((onepoint_embedding_zmodp_to_k (K := K) p).injective.ne hab) (z a) (z b) hfin
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ hb, ← hT] at total_coeff_degree
  have node : ∀ s, inner_product_form h (transcendental_extension_transcendental_valuation_approximation_2.card_le_pow_self _ (z a ⊞₂ z b)) + c * transcendental_extension_transcendental_valuation_approximation_2.lipschitz_extension (onepoint_embedding_zmodp_to_k p s) (z s) h ≤
      norm_at_infty z * norm_from_origin ((z a ⊞₂ z b) ⊞₂ c • z s) := fun s => by
    have h₁ := transcendental_extension_transcendental_valuation_approximation_2.inner_product_monotone_under_evaluation h (transcendental_extension_transcendental_valuation_approximation_2.card_le_pow_self _ (z a ⊞₂ z b)) (onepoint_embedding_zmodp_to_k p s)
    have h₂ := mul_le_mul_of_nonneg_left (transcendental_extension_transcendental_valuation_approximation_2.evaluation_upper_bound_via_lattice_projection h (onepoint_embedding_zmodp_to_k p s) (z s)) c.coe_nonneg
    have h₃ := inner_add_le_right (h.support_pair (onepoint_embedding_zmodp_to_k p s)) (z a ⊞₂ z b) (c • z s)
    have h₄ := (le_abs_self _).trans (inner_le_norm_mul_norm_normed_cone_structure_2 (h.support_pair (onepoint_embedding_zmodp_to_k p s)) ((z a ⊞₂ z b) ⊞₂ c • z s))
    rw [transcendental_extension_transcendental_valuation_approximation_2.eval_of_lift] at h₁
    rw [bregman_smul_right, dist_symm_normed_cone_structure _ (z s)] at h₃
    rw [transcendental_extension_transcendental_valuation_approximation_2.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3, hn] at h₄
    linarith
  have sum := Finset.sum_le_sum fun s (_ : s ∈ T) => node s
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hcard] at sum
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
  have := mul_le_mul_of_nonneg_left two c.coe_nonneg
  rw [total_coeff_degree]
  linarith

theorem orthogonal_vectors_coincide (z : OnePoint (ZMod p) → M.F) {n : ℝ} (hn : ∀ s, norm_from_origin (z s) ^ 2 = n)
    (h0 : ∀ s s', s ≠ s' → inner_product_form (z s) (z s') = 0) (hS : (p ^ 2 + 1) * n ≤ norm_at_infty z ^ 2) {a b s : OnePoint (ZMod p)}
    (hab : a ≠ b) (map_4 : a ≠ s) (hbs : b ≠ s) : z a ⊞₂ z b = z a ⊞₂ z s := by
  classical
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, (c : ℝ) = p - 1 := ⟨⟨p - 1, by linarith⟩, rfl⟩
  have hS0 : 0 ≤ norm_at_infty z := norm_nonneg_normed_cone_structure_2 _
  have sq : ∀ t, norm_from_origin ((z a ⊞₂ z b) ⊞₂ c • z t) ^ 2 = (2 + (p - 1) ^ 2) * n + 2 * (p - 1) * inner_product_form (z a ⊞₂ z b) (z t) :=
    fun t => by
      rw [norm_add_sq_x, orthogonal_sum_norm_squared (hn a) (hn b) (h0 a b hab), norm_smul_normed_cone_structure, mul_pow, hn, bregman_smul_right, hc]
      ring
  have le : ∀ t ∈ (Finset.univ.erase a).erase b, 0 ≤ norm_at_infty z ^ 2 - norm_at_infty z * norm_from_origin ((z a ⊞₂ z b) ⊞₂ c • z t) := by
    intro t ht
    have hat : a ≠ t := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht)).symm
    have h₁ := orthogonal_sum_inner_product_bound (hn a) (hn b) (hn t) (h0 a b hab) (h0 a t hat)
    have h₂ : norm_from_origin ((z a ⊞₂ z b) ⊞₂ c • z t) ≤ norm_at_infty z := by
      refine (sq_le_sq₀ (norm_nonneg_normed_cone_structure_2 _) hS0).1 ?_
      rw [sq t]
      nlinarith
    nlinarith
  have hs : s ∈ (Finset.univ.erase a).erase b := by simp [map_4.symm, hbs.symm]
  have h₁ := (Finset.single_le_sum le hs).trans (sum_inequality_one_point z hab hc)
  have h₂ : norm_at_infty z ^ 2 ≤ norm_from_origin ((z a ⊞₂ z b) ⊞₂ c • z s) ^ 2 := by
    nlinarith [sq_nonneg (norm_at_infty z - norm_from_origin ((z a ⊞₂ z b) ⊞₂ c • z s))]
  refine orthogonal_sum_equality_from_inner_product (hn a) (hn b) (hn s) (h0 a b hab) (h0 a s map_4) ?_
  rw [sq s] at h₂
  nlinarith

end entropy_decomposition_determinant.probabilistic_independence_bounds.shifted_map_pairing_identities
