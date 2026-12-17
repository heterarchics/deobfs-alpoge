module
public import Proofs.vojta_integral_functional

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section


noncomputable section
open scoped BigOperators NumberField
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

namespace trace_house_bound
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

theorem trace_dual_repr_formula {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℚ L) (y : L) (a : D) :
    b.repr y a = Algebra.trace ℚ L
      (y * (Algebra.traceForm ℚ L).flip.dualBasis (traceForm_nondegenerate ℚ L).flip b a) := by
  have hb := LinearMap.BilinForm.dualBasis_dualBasis_flip (traceForm_nondegenerate ℚ L) b
  have := congrArg (fun e : Module.Basis D ℚ L => e.repr y a) hb
  rw [← this, LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply]

theorem trace_house_bound_2 (y z : L) :
    |((Algebra.trace ℚ L (y * z) : ℚ) : ℝ)| ≤
      (Fintype.card (L →ₐ[ℚ] ℂ) : ℝ) * (NumberField.house z * NumberField.house y) := by
  have ht := trace_eq_sum_embeddings (K := ℚ) (L := L) (E := ℂ) (x := y * z)
  have h1 : |((Algebra.trace ℚ L (y * z) : ℚ) : ℝ)| = ‖algebraMap ℚ ℂ (Algebra.trace ℚ L (y * z))‖ := by
    rw [eq_ratCast, Complex.norm_ratCast]
  rw [h1, ht]
  calc ‖∑ σ : L →ₐ[ℚ] ℂ, σ (y * z)‖ ≤ ∑ σ : L →ₐ[ℚ] ℂ, ‖σ (y * z)‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : L →ₐ[ℚ] ℂ, NumberField.house z * NumberField.house y := by
      refine Finset.sum_le_sum fun σ _ => ?_
      rw [map_mul, norm_mul, mul_comm]
      have hz := NumberField.norm_embedding_le_house z σ.toRingHom
      have hy := NumberField.norm_embedding_le_house y σ.toRingHom
      exact mul_le_mul hz hy (norm_nonneg _) (NumberField.house_nonneg _)
    _ = _ := by simp

theorem matrix_to_vector_house_bound : ∃ supported_by_K_only : ℝ, 1 ≤ supported_by_K_only ∧ ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)) (N : ℝ),
    (∀ i j, NumberField.house ((t i j : 𝓞 L) : L) ≤ N) → matrix_bounded_by_entropy_decomposition_determinant (at_4 h.b (toF t)) (supported_by_K_only * N) := by
  classical
  haveI := h.weighted_derivative_combination
  set b := h.b
  set d := (Algebra.traceForm ℚ L).flip.dualBasis (traceForm_nondegenerate ℚ L).flip b
  set n : ℝ := (Fintype.card (L →ₐ[ℚ] ℂ) : ℝ)
  set C : ℝ := n * (∑ a, NumberField.house (d a)) * (∑ c, NumberField.house (b c))
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hSd : ∀ a, NumberField.house (d a) ≤ ∑ a', NumberField.house (d a') := fun a =>
    Finset.single_le_sum (f := fun a' => NumberField.house (d a')) (fun _ _ => NumberField.house_nonneg _)
      (Finset.mem_univ a)
  have h_exists_bound : ∀ c, NumberField.house (b c) ≤ ∑ c', NumberField.house (b c') := fun c =>
    Finset.single_le_sum (f := fun c' => NumberField.house (b c')) (fun _ _ => NumberField.house_nonneg _)
      (Finset.mem_univ c)
  refine ⟨max 1 C, le_max_left _ _, ?_⟩
  intro κ κ' _ _ t N hN p q
  have valuation_bound_submodule_2 : 0 ≤ N := (NumberField.house_nonneg _).trans (hN p.1 q.1)
  have hx := hN p.1 q.1
  set x : L := ((t p.1 q.1 : 𝓞 L) : L)
  show |((b.repr (x * b q.2) p.2 : ℚ) : ℝ)| ≤ max 1 C * N
  rw [trace_dual_repr_formula b]
  refine (trace_house_bound_2 _ _).trans ?_
  have hxb : NumberField.house (x * b q.2) ≤ N * ∑ c', NumberField.house (b c') :=
    (NumberField.house_mul_le _ _).trans
      (mul_le_mul hx (h_exists_bound q.2) (NumberField.house_nonneg _) valuation_bound_submodule_2)
  calc n * (NumberField.house (d p.2) * NumberField.house (x * b q.2))
      ≤ n * ((∑ a, NumberField.house (d a)) * (N * ∑ c', NumberField.house (b c'))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (hSd p.2) hxb (NumberField.house_nonneg _) ?_) hn
        exact Finset.sum_nonneg fun _ _ => NumberField.house_nonneg _
    _ = C * N := by simp only [C]; ring
    _ ≤ max 1 C * N := mul_le_mul_of_nonneg_right (le_max_right _ _) valuation_bound_submodule_2

end trace_house_bound

end additive_combinatorics_sieve.Field
