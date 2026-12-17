import Proofs.valuation_covering_conditions
import Proofs.wronskian_derivations
set_option autoImplicit false

noncomputable section
namespace transcendence_main_conjectures.bounded_power_increment.W
open IntermediateField GT transcendence_bounded_freeness.dual_pair_separation.J Set Module derivation_approximation_framework derivation_approximation_framework.transcendence_degree_bounds
open transcendence_main_conjectures.computable_transcendence_bounds (exists_derivations_wronskian_nonzero wronskian_criterion main_existence_bounded_degree low sigma_tendsto_at_top)
open Fintype (card)
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)
theorem scaled_tau_function {j x c n : ℕ} (hc : transcendence_main_conjectures.W.bounded_by_m 7 j x c) (hn : n ≤ x) : transcendence_main_conjectures.W.bounded_by_m 7 (j + 8) x ((n + 1) * (2 * (c + 1) * (n + 3) * (n + 1)) ^ n + 2 * (c + 1) * (n + 3) + n) := by
  have t : transcendence_main_conjectures.W.bounded_by_m 7 (j + 1 + 1 + 1) x (2 * (c + 1) * (n + 3)) := .mul (.mul .le_of_le_default (.step_succ hc)) (.step_succ (.le_of_le_R hn))
  exact transcendence_main_conjectures.W.bounded_by_m.add (.add (.mul (.step_succ (.le_of_le_R hn)) (.pow (.mul t (.step_succ (.le_of_le_R hn))) (.le_of_le_R hn))) (t.mono (by omega))) (.le_of_le_R hn)
theorem existence_of_bounded_divisible_function {C : ℕ → ℕ → ℕ} (constant_map_preserves_degree_bound : ∀ n m, C n m ≤ transcendence_main_conjectures.W.E 100 (n + m)) {B : ℕ → ℕ} (tower_height_base : ∀ s, B s ≤ transcendence_main_conjectures.W.E (100 ^ 7) s) : ∃ f : ℕ → ℕ → ℕ, (∀ n m, f n m ≤ transcendence_main_conjectures.W.E (100 ^ 8) (n + m)) ∧
    ∀ n m, 0 < f n m ∧ ∃ s, n ≤ s ∧ 2 * (C n m + 1) * (n + 3) ≤ s ∧ (n + 1) * (2 * (C n m + 1) * (n + 3) * (n + 1)) ^ n ≤ s ∧ ∀ l > 0, l ≤ 2 * C n m ∨ l ≤ B s → l ∣ f n m := by
  refine ⟨fun n m => (C n m + C n m + B ((n + 1) * (2 * (C n m + 1) * (n + 3) * (n + 1)) ^ n + 2 * (C n m + 1) * (n + 3) + n)).factorial, fun n m => transcendence_main_conjectures.W.bounded_by_m.mono (transcendence_main_conjectures.W.bounded_by_m.factorial_2 (transcendence_main_conjectures.W.bounded_by_m.add ((transcendence_main_conjectures.W.bounded_by_m.add (constant_map_preserves_degree_bound n m) (constant_map_preserves_degree_bound n m)).mono (by norm_num))
    (transcendence_main_conjectures.W.bounded_by_m.ack_le_add_iter (tower_height_base _) (scaled_tau_function (constant_map_preserves_degree_bound n m) (Nat.le_add_right n m))))) (by norm_num), fun n m => ⟨Nat.factorial_pos _, (n + 1) * (2 * (C n m + 1) * (n + 3) * (n + 1)) ^ n + 2 * (C n m + 1) * (n + 3) + n, Nat.le_add_left _ _, (Nat.le_add_left _ _).trans (Nat.le_add_right _ _),
      (Nat.le_add_right _ _).trans (Nat.le_add_right _ _), fun l le_E_j h => Nat.dvd_factorial le_E_j (h.elim (fun a => (a.trans_eq (two_mul _)).trans (Nat.le_add_right _ _)) fun a => a.trans (Nat.le_add_left _ _))⟩⟩
theorem multidegree_induction (main_result_inductive_bound_existence : transcendence_main_conjectures.W.computable_bound_property_derivation_kernel_properties) (opaque_combinatorial_main_implication : transcendence_main_conjectures.W.bounded_degree_valuation_property) (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (main_result_assembly_valuation_subring_algebra_extension_invariance : derivation_approximation_framework.limit_system_def) (spanning_set_from_cardinality_bound_main : derivation_approximation_framework.spanning_set_from_cardinality_bound) : transcendence_main_conjectures.W.additive_combinatorics_sieve := by
  obtain ⟨C, constant_map_preserves_degree_bound, hC⟩ := main_result_inductive_bound_existence
  obtain ⟨B, tower_height_base, hB⟩ := opaque_combinatorial_main_implication
  obtain ⟨F, cF, hF⟩ := existence_of_bounded_divisible_function constant_map_preserves_degree_bound tower_height_base
  refine ⟨F, cF, fun n m m0 ih => ⟨(hF n m).1, fun k K _ _ _ _ _ q g e gt => ?_⟩⟩
  obtain ⟨pos, s, poincare_series_poincare_series_automorphic_2, main_composite_result_from_isomorphism, combine_tori, monomial_weight⟩ := hF n m
  have ex : ∃ l, 0 < l ∧ growth_parameters k K l := by
    obtain ⟨fg, n, z, -, -, -, tb, -⟩ := id gt
    obtain ⟨D, f, -⟩ := (lifted_char_poly_eval k K fg _ z tb).1
    obtain ⟨i, i0, ne, ge⟩ := (main_result_assembly_valuation_subring_algebra_extension_invariance k K fg _ z D f 0).2.2.2.2.2 gt
    exact ⟨i, i0, (main_result_assembly_valuation_subring_algebra_extension_invariance k K fg _ z D f i).2.2.2.1.2 ⟨ne, ⟨fun x => isAlgebraic_algebraMap (⟨x, Eq.ge ge IntermediateField.mem_top⟩ : adjoin k _)⟩⟩⟩
  obtain ⟨l, ⟨le_E_j, lv⟩, extended_model⟩ : ∃ l, (0 < l ∧ growth_parameters k K l) ∧ ∀ l', 0 < l' ∧ growth_parameters k K l' → l ≤ l' := by
    classical exact ⟨_, Nat.find_spec ex, fun _ => Nat.find_min' ex⟩
  rcases n.eq_zero_or_pos with rfl | n0
  · obtain ⟨z, D, f, u, u0, hu⟩ := exists_derivations_wronskian_nonzero lv e
    refine ⟨_, inferInstance, inferInstance, z, D, f, u, u0, fun O o => (hu O o).imp fun w h => ⟨h.1, ?_⟩⟩
    have j : wronskian_det_derivation_valuation_bounds_6 D w = 1 := Matrix.det_isEmpty
    have := h.2
    rwa [j, map_one, one_pow] at this ⊢
  refine divisibility_preserves_property main_result_assembly_valuation_subring_algebra_extension_invariance lv (monomial_weight l le_E_j ?_) pos
  obtain ⟨x, D, c, L, f, top, c0, hc, hx, lL, Ll⟩ := main_existence_bounded_degree spanning_set_from_cardinality_bound_main q le_E_j lv e
  obtain ⟨μ, mu_is_nonzero, m1, double_poly_map⟩ := low (C := C n m) Ll
  have t0 : 0 < 2 * (C n m + 1) * (n + 3) := by positivity
  generalize 2 * (C n m + 1) * (n + 3) = t at main_composite_result_from_isomorphism combine_tori m1 t0
  by_cases v : ∀ b > 0, finrank k (cubic_rational_function_identity D (L * b)) ≤ (t * b) ^ n
  · refine .inr (lL.trans (hB s k q K g n poincare_series_poincare_series_automorphic_2 x D L c n0 f top ?_ ⟨le_E_j.trans_le lL, c0, wronskian_criterion hc hx, fun b index_three => ?_⟩ False.elim))
    · rcases encard_cover_bound x _ _ (main_result_assembly_valuation_subring_algebra_extension_invariance k K f.fg _ _ D f _).1 ((t * (n + 1)) ^ n) c c0 hc hx (filtered_set_power_bound _ _) with p | ⟨P, P0, d, p⟩
      · rw [Fintype.card_fin, mul_comm _ L] at p
        exact absurd (p.trans (v _ (by positivity))) (sigma_tendsto_at_top t n).not_ge
      · rw [Fintype.card_fin] at d
        exact ⟨P, P0, d.trans combine_tori, p⟩
    · rw [Fintype.card_fin]
      exact (v b index_three).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right b main_composite_result_from_isomorphism) n)
  · push Not at v
    obtain ⟨b, index_three, v⟩ := v
    obtain ⟨l', p0, p1, p2⟩ := hC n m m0 ih k K f.fg _ _ D f q g gt (Fintype.card_fin n) μ mu_is_nonzero _ _ (Nat.mul_pos t0 index_three) (m1 b) v
    exact .inl (double_poly_map ((extended_model l' ⟨p0, p2⟩).trans p1))
end transcendence_main_conjectures.bounded_power_increment.W
