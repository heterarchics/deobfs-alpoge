module
public import Proofs.weight_norm_place_bound

@[expose] public section
namespace bounded_height_framework.distance_completeness.implication_single_b
open proper_integral_group_object_etale_derivations_galois_spectrum bounded_height_framework.V.extended_scheme_height_properties

theorem number_field_norm_bound_weight_norm_bounds (hL : product_formula_axiom) (hB : adjoin_element_norm_bound_valuation_wronskian_derivation_main_2) {k : Type} [Field k] [NumberField k]
    {V : proper_integral_group_object_etale_derivations_galois_spectrum k} {U : V.X.affineOpens} {s : ℕ} {t : Fin s → V.K} (ht : valuation_structure_polynomial_separation_degree U t) {n : ℕ}
    (g c : Fin n → V.K) (hg : ∀ a, ∀ y ∈ U.1, formally_rational_at_point y (g a)) (hc : ∀ a, ∀ y ∈ U.1, formally_rational_at_point y (c a))
    (alg_elem_in_bot_over_alg_closed : ∑ a, c a * g a = 1) (N : ℕ+) :
    ∃ M : ℕ+, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.pointed_stalk_hom F) (w : theory_with_continuous_lub F), P.pt ∈ U.1 →
      (∀ j, w.norm (P.gen_element_of_index_schanuel_main_existence (t j)) ≤ w.bound N) → ∃ a, 1 ≤ w.bound M * w.norm (P.gen_element_of_index_schanuel_main_existence (g a)) := by
  classical
  have hreg : ∀ y ∈ U.1, ∀ j, formally_rational_at_point y (t j) := fun y hy j =>
    (ht (t j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) y hy
  choose N' hN' using fun a => hB k V (Fin s) t (c a) ((ht (c a)).1 (hc a)) N
  refine ⟨2 ^ n * ∏ a, N' a, ?_⟩
  intro F _ _ _ P w hP homogeneous_poly_eval_bound_galois_valuation_analytic_structure
  have hcg : ∀ a, formally_rational_at_point P.pt (c a * g a) := fun a => (stalk_image_subring P.pt).mul_mem (hc a _ hP) (hg a _ hP)
  have hsum : ∑ a, P.gen_element_of_index_schanuel_main_existence (c a) * P.gen_element_of_index_schanuel_main_existence (g a) = 1 := by
    have h1 : P.gen_element_of_index_schanuel_main_existence (∑ a, c a * g a) = 1 := by
      rw [alg_elem_in_bot_over_alg_closed, ← map_one (algebraMap k V.K), P.evaluation_on_constants, map_one]
    rw [valuation_additive_on_ideal P _ hcg] at h1
    simpa only [P.evaluation_multiplicative_quadratic_form_evaluation_properties (hc _ _ hP) (hg _ _ hP)] using h1
  obtain ⟨a, ha⟩ := weight_norm_sum_one_nonzero hL w _ hsum
  refine ⟨a, ?_⟩
  obtain ⟨hmul, -, -, -, -⟩ := (hL F).1 w (P.gen_element_of_index_schanuel_main_existence (c a)) (P.gen_element_of_index_schanuel_main_existence (g a))
  have hg0 : 0 ≤ w.norm (P.gen_element_of_index_schanuel_main_existence (g a)) := ((hL F).1 w (P.gen_element_of_index_schanuel_main_existence (g a)) 0).2.2.1
  have h2 : 1 ≤ w.bound (2 ^ n) := ((hL F).2.1 w (2 ^ n) 1).1
  have hc' : w.norm (P.gen_element_of_index_schanuel_main_existence (c a)) ≤ w.bound (∏ b, N' b) :=
    ((hN' a F P w (hreg _ hP) homogeneous_poly_eval_bound_galois_valuation_analytic_structure).2).trans (weight_bound_le_product hL w N' a)
  rw [((hL F).2.1 w (2 ^ n) (∏ b, N' b)).2.1, mul_assoc]
  rw [hmul] at ha
  calc 1 ≤ w.bound (2 ^ n) * (w.norm (P.gen_element_of_index_schanuel_main_existence (c a)) * w.norm (P.gen_element_of_index_schanuel_main_existence (g a))) := ha
    _ ≤ w.bound (2 ^ n) * (w.bound (∏ b, N' b) * w.norm (P.gen_element_of_index_schanuel_main_existence (g a))) := by
      gcongr

end bounded_height_framework.distance_completeness.implication_single_b
