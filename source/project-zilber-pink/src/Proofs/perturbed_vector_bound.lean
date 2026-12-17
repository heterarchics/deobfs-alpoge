module

public import Proofs.measure_union_bound
public import Proofs.modular_measure_bounds
public import Proofs.field_encoding_injectivity

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators
namespace additive_combinatorics_sieve.Field.measure_discrepancy_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field product_modulus_lift_construction

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

theorem perturbed_vector_nonvanishing_bound (b : Module.Basis D ℤ O) {q N M : ℕ} [NeZero q] [NeZero N] [NeZero M] (π : O)
    {X X' : saturation_set → uniform_ball D q} {Y : saturation_set → uniform_ball D N} {W : saturation_set → uniform_ball D M} (hY : proper_analytic_action_data Y)
    (hX' : ∀ ω, X' ω = X ω + basis_repr_to_zmod b q (π * inv_apply_2 b (Y ω)) -
      basis_repr_to_zmod b q (π * inv_apply_2 b (fun j => Y ω j + (((W ω j).val : ℕ) : ZMod N))))
    {τ : ℝ} (hM : (M : ℝ) ≤ τ * N) :
    probability_x (fun ω => X' ω ≠ add_basis_repr_to_zmod b (X ω) (-(π * inv_apply_2 b (W ω)))) ≤ (Fintype.card D : ℝ) * τ := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have key : ∀ ω, X' ω ≠ add_basis_repr_to_zmod b (X ω) (-(π * inv_apply_2 b (W ω))) → ∃ j, N - M ≤ (Y ω j).val := by
    intro ω kernel_nonzero
    by_contra hno
    push_neg at hno
    apply kernel_nonzero
    have boolean_component_weight : ∀ j, (Y ω j + (((W ω j).val : ℕ) : ZMod N)).val = (Y ω j).val + (W ω j).val := by
      intro j
      have hW : (W ω j).val < M := ZMod.val_lt _
      have hlt := hno j
      have hsum : (Y ω j).val + (W ω j).val < N := by omega
      have h_size_component_2 : (W ω j).val < N := by omega
      rw [ZMod.val_add_of_lt] <;> rw [ZMod.val_natCast, Nat.mod_eq_of_lt h_size_component_2]
      exact hsum
    have hiv : inv_apply_2 b (fun j => Y ω j + (((W ω j).val : ℕ) : ZMod N)) = inv_apply_2 b (Y ω) + inv_apply_2 b (W ω) := by
      simp only [additive_combinatorics_sieve.Field.inv_apply_2, boolean_component_weight, Nat.cast_add, add_smul, Finset.sum_add_distrib]
    have hneg : basis_repr_to_zmod b q (-(π * inv_apply_2 b (W ω))) = -basis_repr_to_zmod b q (π * inv_apply_2 b (W ω)) := by
      rw [← encode_hom_coe_apply, map_neg, encode_hom_coe_apply]
    rw [hX' ω, hiv, mul_add, encode_additive, add_basis_repr_to_zmod, hneg]
    abel
  have hY' : ∀ j, proper_analytic_action_data fun ω => Y ω j := fun j => ((indep_pi_iff (E := fun j ω => Y ω j)).1 hY).1 j
  calc probability_x _ ≤ probability_x (fun ω => ∃ j, N - M ≤ (Y ω j).val) := modular_arithmetic_and_measure_bounds.measure_mono_modular_arithmetic_and_measure_bounds key
    _ ≤ ∑ j, probability_x (fun ω => N - M ≤ (Y ω j).val) := union_bound_probability (fun j ω => N - M ≤ (Y ω j).val)
    _ ≤ ∑ _j : D, τ := by
        apply Finset.sum_le_sum
        intro j _
        have hMN : N - (N - M) ≤ M := by omega
        calc probability_x _ ≤ ((N - (N - M) : ℕ) : ℝ) / N := modular_arithmetic_and_measure_bounds.measure_tail_bound (hY' j) _
          _ ≤ (M : ℝ) / N := by
              apply div_le_div_of_nonneg_right _ hN.le
              exact_mod_cast hMN
          _ ≤ τ := by rw [div_le_iff₀ hN]; exact hM
    _ = (Fintype.card D : ℝ) * τ := by simp [Finset.sum_const, nsmul_eq_mul]

theorem modular_combination_discrepancy_bound {h n : ℕ} [NeZero h] [NeZero n] [NeZero (n * h ^ 2)] [NeZero (h * n)]
    {V₀ : saturation_set → uniform_ball D (h ^ 2)} {H : saturation_set → uniform_ball D h} {Lt Y₀ : saturation_set → uniform_ball D n} (hH : proper_analytic_action_data H) :
    probability_x (fun ω => (fun j => (((V₀ ω j).val * n + (Y₀ ω j).val : ℕ) : ZMod (n * h ^ 2)) +
                   ((((((H ω j).val * n + (Lt ω j).val : ℕ) : ZMod (h * n)) - (((Y₀ ω j).val : ℕ) : ZMod (h * n))).val : ℕ) :
                     ZMod (n * h ^ 2))) ≠
      fun j => (((V₀ ω j + (((H ω j).val : ℕ) : ZMod (h ^ 2))).val * n + (Lt ω j).val : ℕ) : ZMod (n * h ^ 2))) ≤
      (Fintype.card D : ℝ) / h := by
  have gen : ∀ f g : saturation_set → uniform_ball D (n * h ^ 2),
      probability_x (fun ω => f ω ≠ g ω) ≤ ∑ j, probability_x (fun ω => f ω j ≠ g ω j) := fun f g =>
    (modular_arithmetic_and_measure_bounds.measure_mono_modular_arithmetic_and_measure_bounds fun ω hfg => Function.ne_iff.mp hfg).trans
      (union_bound_probability (fun j ω => f ω j ≠ g ω j))
  have h_apply_11 : ∀ j, proper_analytic_action_data fun ω => H ω j := fun j => ((indep_pi_iff (E := fun j ω => H ω j)).1 hH).1 j
  refine (gen _ _).trans ?_
  calc ∑ j, _ ≤ ∑ _j : D, (1 : ℝ) / h := by
        apply Finset.sum_le_sum
        intro j _
        exact modular_arithmetic_and_measure_bounds.crt_compatibility_error (D := n) (V₀ := fun ω => V₀ ω j) (L := fun ω => Lt ω j)
          (Y₀ := fun ω => Y₀ ω j) (h_apply_11 j)
    _ = (Fintype.card D : ℝ) / h := by simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

end additive_combinatorics_sieve.Field.measure_discrepancy_bounds
