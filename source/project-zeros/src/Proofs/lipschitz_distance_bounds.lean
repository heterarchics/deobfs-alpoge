module

public import Proofs.independent_galois_extension
public import Proofs.barycenter_distance_bound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace construction_parameters_structure
variable {E : main_structure_spectral_character_approximation L} (F : E.construction_parameters_structure)

theorem lipschitz_bound_on_embedding (u v : E.w.W.M.F) :
    dist (E.map_to_X_via_action u) (E.map_to_X_via_action v) ≤ (E.A : ℝ) * dist u v := by
  have h1 := (E.S.pair_equiv_fin_mul.g_lipschitz_and_bilinear_bound (E.A • u) (E.A • v)).1
  have h2 : dist (E.A • u).is_rat_of (E.A • v).is_rat_of ≤ dist (E.A • u) (E.A • v) :=
    step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist E.S.pair_equiv_fin_mul.sub_unit_trivial _ _
  calc dist (E.map_to_X_via_action u) (E.map_to_X_via_action v) ≤ dist (E.A • u) (E.A • v) := h1.trans h2
    _ = (E.A : ℝ) * dist u v := dist_smul_nnreal _ _ _

theorem point_image_distance_bound : dist F.x' (E.map_to_X_via_action F.p) ≤ (E.A : ℝ) * norm_from_origin F.C_normalized := by
  refine (lipschitz_bound_on_embedding _ _).trans (le_of_eq ?_)
  rw [dist_comm, dist_op_right]

theorem indexed_point_distance_bound (j : Fin F.M) : dist F.x' (F.S_k j) ≤ (E.A : ℝ) * dist (F.indexed_c j) F.C_normalized := by
  refine (lipschitz_bound_on_embedding _ _).trans (mul_le_mul_of_nonneg_left ?_ (E.A).2)
  have h := op_lipschitz F.p F.C_normalized F.p (F.indexed_c j)
  rw [dist_self, zero_add, dist_comm F.C_normalized] at h
  exact h

theorem b_function_lipschitz {n n' : E.S.X} (hn : E.S.lub_value n = 0) (hn' : E.S.lub_value n' = 0) :
    |(E.S.b F.Y n - E.S.b F.Y_sum_component n) - (E.S.b F.Y n' - E.S.b F.Y_sum_component n')| ≤ norm_from_origin F.Y_main * dist n n' := by
  have h := (E.S.pair_equiv_fin_mul.g_lipschitz_and_bilinear_bound F.Y F.Y_sum_component).2.2.2.2 n n' hn hn'
  have h2 : dist F.Y.is_rat_of F.Y_sum_component.is_rat_of ≤ norm_from_origin F.Y_main := by
    refine (step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist E.S.pair_equiv_fin_mul.sub_unit_trivial _ _).trans (le_of_eq ?_)
    rw [construction_parameters_structure.Y, op_commutativity, dist_comm, dist_op_right]
  exact h.trans (mul_le_mul_of_nonneg_right h2 dist_nonneg)

theorem image_lies_in_kernel (u : E.w.W.M.F) : E.S.lub_value (E.map_to_X_via_action u) = 0 :=
  (E.S.pair_equiv_fin_mul.g_lipschitz_and_bilinear_bound (E.A • u) (E.A • u)).2.1

theorem nonnegativity_of_construction_and_lipschitz_estimates : 0 ≤ F.count_ones_squared_times_one_minus_inverse_m := by
  have hM : (1 : ℝ) ≤ F.M := by exact_mod_cast F.one_le_m_plus_one
  have : (F.M : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM
  exact mul_nonneg (sq_nonneg _) (by linarith)

theorem dist_sq_bound_from_approximation {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 ≤ ε)
    (hc : ∀ j, dist (F.indexed_c j) F.C_normalized ≤ Real.sqrt (F.count_ones_squared_times_one_minus_inverse_m + δ))
    (h_sieve_weight_2 : ∑ j, (E.S.b (F.indexed_c j) F.stab_preserved_under - E.S.b F.C_normalized F.stab_preserved_under) ≤ (F.M : ℝ) * ε)
    (hβ : ∀ j, (E.A : ℝ) * F.count_ones_squared_times_one_minus_inverse_m - ε ≤ E.S.b (F.indexed_c j) (F.S_k j) - E.S.b F.C_normalized (F.S_k j)) :
    dist F.stab_preserved_under F.x' ^ 2 ≤ 3 * (E.A : ℝ) ^ 2 * δ + 4 * (E.A : ℝ) * ε := by
  have : Nonempty E.S.pair_equiv_fin_mul.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X := ⟨E.S.base_point 0⟩
  have hs : (Finset.univ : Finset (Fin F.M)).Nonempty := ⟨⟨0, F.one_le_m_plus_one⟩, Finset.mem_univ _⟩
  have hcard : ((Finset.univ : Finset (Fin F.M)).card : ℝ) = F.M := by simp
  refine modular_action_structure.convex_average_bounds.barycenter_bound_in_convex_set E.S.pair_equiv_fin_mul hs F.indexed_c F.C_normalized F.S_k
    (fun j _ => ⟨E.S.pair_equiv_fin_mul.g_maps_into_B _, image_lies_in_kernel _⟩) F.nonnegativity_of_construction_and_lipschitz_estimates hδ hε (E.A).2 (fun j _ => hc j)
    (by rw [hcard]; exact h_sieve_weight_2) (fun j _ => hβ j) ⟨E.S.pair_equiv_fin_mul.g_maps_into_B _, image_lies_in_kernel _⟩ (fun j _ => ?_)
  exact (F.indexed_point_distance_bound j).trans (mul_le_mul_of_nonneg_left (hc j) (E.A).2)

theorem bilinear_form_scaling_identity_construction_and_lipschitz_estimates (n : E.S.X) : E.S.b F.C_normalized n = (F.M : ℝ)⁻¹ * E.S.b F.C n := by
  have h := E.S.pair_equiv_fin_mul.b_scales_linearly ((F.M : ℝ≥0)⁻¹) 0 F.C n
  rw [step_function_structure_entropy_decomposition_determinant.step_zero_eq_self] at h
  simpa [construction_parameters_structure.C_normalized] using h


end construction_parameters_structure

end spectral_character_approximation.main_structure_spectral_character_approximation

end
