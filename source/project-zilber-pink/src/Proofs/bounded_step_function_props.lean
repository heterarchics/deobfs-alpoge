module

public import Proofs.step_function_degree_bounds
public import Proofs.riemann_sum_norm_bounds

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space

namespace matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {z : M.F} {r r' : ℕ}

theorem scaled_component_has (h : is_step_function_matrix_step_filtration_foundations z r) : z.bounded_support_step r where
  low a ha := top_unique (h.2.1.ge.trans (z.anti ha))
  high a ha := by
    have : (r : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
    rw [h.1 a]
    exact bot_unique ((z.anti (by exact_mod_cast this)).trans h.2.2.le)
theorem integer_step_implies_bounded (h : ∀ a, z.step a = z.step (⌈a⌉ : ℤ)) (hW : z.bounded_support_step r) : is_step_function_matrix_step_filtration_foundations z r :=
  ⟨h, hW.low _ le_rfl, hW.high _ (by linarith)⟩
theorem Le_antitone (h : is_step_function_matrix_step_filtration_foundations z r) (le : r ≤ r') : is_step_function_matrix_step_filtration_foundations z r' :=
  h.mono le
theorem integral_equals_finite_sum (h : is_step_function_matrix_step_filtration_foundations z r) (χ : M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) :
    ∫ a, χ (z.step a) = ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, χ (z.step i) := by
  have hW := h.scaled_component_has
  simpa using integral_of_step_function_via_riemann_sum (f := fun a => χ (z.step a)) one_pos (r := r)
    (fun a => by simp [← h.1 a]) (fun a ha => by simp [hW.low a (by simpa using ha), h₁])
    fun a ha => by simp [hW.high a (by simpa using ha), h₀]
theorem bounded_step_additive {y : M.F} (hy : is_step_function_matrix_step_filtration_foundations y r) (hz : is_step_function_matrix_step_filtration_foundations z r') : is_step_function_matrix_step_filtration_foundations (y ⊞₂ z) (r + r') :=
  hy.box hz
end matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations

namespace matroid_structure_entropy_decomposition_determinant_3.cubic_dominated_by_u_approximate_embedding_pairing
variable {A : matroid_structure_entropy_decomposition_determinant_3} {lam : ℕ → ℕ} {c c' : ℕ} {y z : ℕ → A.M.F}

theorem Le_antitone (h : A.cubic_dominated_by_u_approximate_embedding_pairing lam c y) (le : c ≤ c') : A.cubic_dominated_by_u_approximate_embedding_pairing lam c' y :=
  fun J => ⟨(h J).1, (h J).2.Le_antitone (by gcongr)⟩
theorem box (hy : A.cubic_dominated_by_u_approximate_embedding_pairing lam c y) (hz : A.cubic_dominated_by_u_approximate_embedding_pairing lam c' z) :
    A.cubic_dominated_by_u_approximate_embedding_pairing lam (c + c') fun J => y J ⊞₂ z J :=
  fun J => ⟨(hy J).1.box (hz J).1, by rw [add_mul]; exact (hy J).2.bounded_step_additive (hz J).2⟩
private theorem group_action_preserves_bounded {w : A.M.F} {r : ℕ} (h : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations w r) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) :
    matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (A.toadmissible_structure_entropy_decomposition_determinant.map_submodule_by_linear g w) r := by
  have e b := congrArg (step_function_structure_entropy_decomposition_determinant.step · b) (A.toadmissible_structure_entropy_decomposition_determinant.action_fixes_zero g)
  refine ⟨fun a => by simp only [admissible_structure_entropy_decomposition_determinant.step_commutes_with_group_action_admissible_group_action, ← h.1 a], ?_, ?_⟩
  · simpa [admissible_structure_entropy_decomposition_determinant.step_commutes_with_group_action_admissible_group_action, step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset, h.2.1] using e 0
  · simpa [admissible_structure_entropy_decomposition_determinant.step_commutes_with_group_action_admissible_group_action, step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset, h.2.2] using e 1
theorem map_submodule_by_linear (hy : A.cubic_dominated_by_u_approximate_embedding_pairing lam c y) (g : ℕ → exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) :
    A.cubic_dominated_by_u_approximate_embedding_pairing lam c fun J => A.toadmissible_structure_entropy_decomposition_determinant.map_submodule_by_linear (g J) (y J) :=
  fun J => ⟨(hy J).1.map_submodule_by_linear _, group_action_preserves_bounded (hy J).2 _⟩
theorem const (A : matroid_structure_entropy_decomposition_determinant_3) (lam : ℕ → ℕ) : A.cubic_dominated_by_u_approximate_embedding_pairing lam 1 fun J => step_function_structure_entropy_decomposition_determinant.const (lam J) := fun J =>
  ⟨by simpa [step_function_structure_entropy_decomposition_determinant.zero_shift_eq_const] using finite_step_range_condition.integrable_zero_2.translate_step (A := A) (lam J : ℝ),
    by simpa [step_function_structure_entropy_decomposition_determinant.zero_shift_eq_const] using matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations.integrable_zero_2.translate_step (lam J : ℤ)⟩
theorem scaled_component_has (h : A.cubic_dominated_by_u_approximate_embedding_pairing lam c y) (J : ℕ) : ((lam J : ℝ≥0)⁻¹ • y J).bounded_support_step c := by
  refine ((h J).2.scaled_component_has.smul _).mono ?_
  rcases eq_or_ne (lam J : ℝ) 0 with h0 | h0 <;> simp [h0, mul_comm (c : ℝ)]
end matroid_structure_entropy_decomposition_determinant_3.cubic_dominated_by_u_approximate_embedding_pairing

theorem step_function_structure_entropy_decomposition_determinant.step_scalar_mul {L : Type*} [valued_complete_lattice L] {n : ℕ} (hn : n ≠ 0) (y : step_function_structure_entropy_decomposition_determinant L) (b : ℝ) :
    ((n : ℝ≥0)⁻¹ • y).step b = y.step (b * n) := by
  simp [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply, hn]
end entropy_decomposition_determinant
