module

public import Proofs.degree_truncation_shift
public import Proofs.telescoping_integral_bounds

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space

namespace matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {z : M.F} {r r' : ℕ}

theorem exists_bounded (h : is_step_function_matrix_step_filtration_foundations z r) : z.bounded_support_step r where
  low a ha := top_le_iff.1 (h.2.1.ge.trans (z.anti ha))
  high a ha := by
    refine le_bot_iff.1 ((h.1 a).le.trans ((z.anti ?_).trans h.2.2.le))
    exact_mod_cast Int.lt_ceil.2 (show ((r : ℤ) : ℝ) < a by exact_mod_cast ha)

theorem step_constant_implies_bounded (h : ∀ a, z.step a = z.step (⌈a⌉ : ℤ)) (hW : z.bounded_support_step r) : is_step_function_matrix_step_filtration_foundations z r :=
  ⟨h, hW.low _ le_rfl, hW.high _ (lt_add_one _)⟩

theorem Le_antitone (h : is_step_function_matrix_step_filtration_foundations z r) (le : r ≤ r') : is_step_function_matrix_step_filtration_foundations z r' := step_constant_implies_bounded h.1 (h.exists_bounded.mono (Nat.cast_le.2 le))

theorem integral_discretization (h : is_step_function_matrix_step_filtration_foundations z r) (χ : M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) :
    ∫ a, χ (z.step a) = ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, χ (z.step i) := by
  simpa using (bounded_iff.2 h).integral_discretization one_pos χ h₀ h₁ (r := r) (by simp)

theorem bounded_additivity_bounded_step_function_properties {y : M.F} (hy : is_step_function_matrix_step_filtration_foundations y r) (hz : is_step_function_matrix_step_filtration_foundations z r') : is_step_function_matrix_step_filtration_foundations (y ⊞₂ z) (r + r') :=
  bounded_iff.1 (Nat.cast_add (R := ℝ) r r' ▸ (bounded_iff.2 hy).box one_pos (bounded_iff.2 hz))
end matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations

namespace adelic_structure.cubic_dominated
variable {A : adelic_structure} {lam : ℕ → ℕ} {c c' : ℕ} {y z : ℕ → A.M.F}

theorem Le_antitone (h : A.cubic_dominated lam c y) (le : c ≤ c') : A.cubic_dominated lam c' y :=
  fun J => ⟨(h J).1, (h J).2.Le_antitone (Nat.mul_le_mul_right _ le)⟩

theorem box (hy : A.cubic_dominated lam c y) (hz : A.cubic_dominated lam c' z) : A.cubic_dominated lam (c + c') fun J => y J ⊞₂ z J :=
  fun J => ⟨(hy J).1.box (hz J).1, add_mul c c' (lam J) ▸ (hy J).2.bounded_additivity_bounded_step_function_properties (hz J).2⟩

theorem sigma_fst_is_type_fn (hy : A.cubic_dominated lam c y) (g : ℕ → exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) : A.cubic_dominated lam c fun J => A.toadmissible_structure_entropy_decomposition_determinant.sigma_fst_is_type_fn (g J) (y J) :=
  fun J => ⟨(hy J).1.sigma_fst_is_type_fn _, fun a => congrArg ((A.act.hom (g J)).app Unit) ((hy J).2.1 a),
    (congrArg _ (hy J).2.2.1).trans (matroid_structure_entropy_decomposition_determinant_2.Hom.hom_map_top_hom_submodule_lattice_action_2 _), (congrArg _ (hy J).2.2.2).trans (matroid_structure_entropy_decomposition_determinant_2.Hom.hom_map_bot_hom_submodule_lattice_action_2 _)⟩

theorem const (A : adelic_structure) (lam : ℕ → ℕ) : A.cubic_dominated lam 1 fun J => step_function_structure_entropy_decomposition_determinant.const (lam J) := fun J => by
  refine ⟨by simpa only [step_function_structure_entropy_decomposition_determinant.zero_add_const_eq_const] using finite_step_range_condition.zero_2.is_unit_translation (lam J), .step_constant_implies_bounded (fun a => ?_) ⟨?_, ?_⟩⟩
  · have : a ≤ lam J ↔ ((⌈a⌉ : ℤ) : ℝ) ≤ lam J := by
      rw [← Int.cast_natCast, Int.cast_le, Int.ceil_le]
    simp only [step_function_structure_entropy_decomposition_determinant.const_step_eq_ite, this]
  · exact fun a ha => step_function_structure_entropy_decomposition_determinant.const_step_eq_top_le (ha.trans ((neg_nonpos.2 (by positivity)).trans (by positivity)))
  · exact fun a ha => step_function_structure_entropy_decomposition_determinant.const_step_eq_bot_gt (by simpa using ha)

theorem exists_bounded (h : A.cubic_dominated lam c y) (J : ℕ) : ((lam J : ℝ≥0)⁻¹ • y J).bounded_support_step c := by
  refine ((h J).2.exists_bounded.smul _).mono ?_
  push_cast
  rw [mul_comm, mul_assoc]
  exact mul_le_of_le_one_right c.cast_nonneg mul_inv_le_one
end adelic_structure.cubic_dominated

theorem step_function_structure_entropy_decomposition_determinant.step_smul_commute {L : Type*} [valued_complete_lattice L] {n : ℕ} (hn : n ≠ 0) (y : step_function_structure_entropy_decomposition_determinant L) (b : ℝ) :
    ((n : ℝ≥0)⁻¹ • y).step b = y.step (b * n) := by
  rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div (by simpa using hn)]
  simp

end entropy_decomposition_determinant
