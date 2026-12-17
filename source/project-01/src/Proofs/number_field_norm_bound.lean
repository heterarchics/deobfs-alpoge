module
public import Proofs.weight_norm_place_bound

@[expose] public section
namespace bounded_height_framework_2.distance_completeness.weight_norm_bounds
open smooth_proper_scheme_over_field bounded_height_framework_2.V.extended_scheme_height_properties

theorem number_field_norm_bound_weight_norm_bounds (hL : product_formula_axiom) (hB : adjoin_element_norm_bound_valuation_wronskian_derivation_main_2) {k : Type} [Field k] [NumberField k]
    {V : smooth_proper_scheme_over_field k} {U : V.X.affineOpens} {s : ℕ} {t : Fin s → V.K} (ht : ideal_vanishing_condition U t) {n : ℕ}
    (g c : Fin n → V.K) (hg : ∀ a, ∀ y ∈ U.1, is_function_field_element y (g a)) (hc : ∀ a, ∀ y ∈ U.1, is_function_field_element y (c a))
    (alg_elem_in_bot_over_alg_closed : ∑ a, c a * g a = 1) (N : ℕ+) :
    ∃ M : ℕ+, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.pointed_stalk_hom F) (w : surjective_valuation_structure F), P.pt ∈ U.1 →
      (∀ j, w.norm (P.pullback_section_to_ring (t j)) ≤ w.bound N) → ∃ a, 1 ≤ w.bound M * w.norm (P.pullback_section_to_ring (g a)) := by
  classical
  have hreg : ∀ y ∈ U.1, ∀ j, is_function_field_element y (t j) := fun y hy j =>
    (ht (t j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) y hy
  choose N' hN' using fun a => hB k V (Fin s) t (c a) ((ht (c a)).1 (hc a)) N
  refine ⟨2 ^ n * ∏ a, N' a, ?_⟩
  intro F _ _ _ P w hP homogeneous_poly_eval_bound_galois_valuation_analytic_structure
  have hcg : ∀ a, is_function_field_element P.pt (c a * g a) := fun a => (germ_image_set P.pt).mul_mem (hc a _ hP) (hg a _ hP)
  have hsum : ∑ a, P.pullback_section_to_ring (c a) * P.pullback_section_to_ring (g a) = 1 := by
    have h1 : P.pullback_section_to_ring (∑ a, c a * g a) = 1 := by
      rw [alg_elem_in_bot_over_alg_closed, ← map_one (algebraMap k V.K), P.evaluation_on_constants, map_one]
    rw [place_map_preserves_finite_sums P _ hcg] at h1
    simpa only [P.theta_factorization_at_base_point (hc _ _ hP) (hg _ _ hP)] using h1
  obtain ⟨a, ha⟩ := weight_norm_sum_one_nonzero hL w _ hsum
  refine ⟨a, ?_⟩
  obtain ⟨hmul, -, -, -, -⟩ := (hL F).1 w (P.pullback_section_to_ring (c a)) (P.pullback_section_to_ring (g a))
  have hg0 : 0 ≤ w.norm (P.pullback_section_to_ring (g a)) := ((hL F).1 w (P.pullback_section_to_ring (g a)) 0).2.2.1
  have h2 : 1 ≤ w.bound (2 ^ n) := ((hL F).2.1 w (2 ^ n) 1).1
  have hc' : w.norm (P.pullback_section_to_ring (c a)) ≤ w.bound (∏ b, N' b) :=
    ((hN' a F P w (hreg _ hP) homogeneous_poly_eval_bound_galois_valuation_analytic_structure).2).trans (weight_bound_le_product hL w N' a)
  rw [((hL F).2.1 w (2 ^ n) (∏ b, N' b)).2.1, mul_assoc]
  rw [hmul] at ha
  calc 1 ≤ w.bound (2 ^ n) * (w.norm (P.pullback_section_to_ring (c a)) * w.norm (P.pullback_section_to_ring (g a))) := ha
    _ ≤ w.bound (2 ^ n) * (w.bound (∏ b, N' b) * w.norm (P.pullback_section_to_ring (g a))) := by
      gcongr

end bounded_height_framework_2.distance_completeness.weight_norm_bounds
