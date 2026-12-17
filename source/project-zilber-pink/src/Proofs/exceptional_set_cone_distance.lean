module
public import Proofs.field_ext_decoding_bound
public import Proofs.weighted_counting_cone_bound

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem independent_mod_reduction (w : main_construction_data_additive_combinatorics_sieve L) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {X : (α : σ) → saturation_set → uniform_ball w.D (q α)} (hX : proper_analytic_action_data fun o α => X α o) {P : Nat.Primes} (hP : P ∈ w.multiplicative_submultiplicative)
    {n : ℕ} [NeZero ((P : ℕ) ^ n)] (hm : ∀ α, (P : ℕ) ^ n ≤ q α) :
    ∃ E : σ → saturation_set → ZMod ((P : ℕ) ^ n), proper_analytic_action_data (fun o α => E α o) ∧
      ∀ α, probability_x (fun o => E α o ≠ w.gamma_existence_2 P n (w.twisted_module_map β (X α) o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q α := by
  have one_point_weighted_sum_probabilistic_independence_bounds : Loc (fun _ : saturation_set => ()) := ⟨∅, fun _ _ _ => rfl⟩
  have hind : Indep (fun o α => X α o) (fun _ : saturation_set => ()) := by
    refine ⟨hX.1, one_point_weighted_sum_probabilistic_independence_bounds, fun c z => ?_⟩
    cases z
    simp [probability_x]
  obtain ⟨Θ, _, _, _, E, Q, dec, -, h_frobenius_defect_eq, h_adjoin_le_q, -, hpr⟩ := field_ext_pigeonhole_decoding w (β := β) hX one_point_weighted_sum_probabilistic_independence_bounds hind hP hm
  refine ⟨E, ?_, fun α => ?_⟩
  · have h_u_exists_4 : uniform_fiber_cardinality (fun (x : (α : σ) → ZMod ((P : ℕ) ^ n) × Θ α) (α : σ) => (x α).1) := by
      intro c
      have e : {x : (α : σ) → ZMod ((P : ℕ) ^ n) × Θ α // (fun α => (x α).1) = c} ≃ ((α : σ) → Θ α) :=
        { toFun := fun x α => (x.1 α).2
          invFun := fun b => ⟨fun α => (c α, b α), rfl⟩
          left_inv := fun x => by
            obtain ⟨x, hx⟩ := x
            subst hx
            rfl
          right_inv := fun b => rfl }
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_pi, Fintype.card_pi, Fintype.card_pi,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun α _ => ?_
      rw [Fintype.card_prod, mul_comm]
    exact h_adjoin_le_q.comp h_u_exists_4
  · refine le_trans ?_ (hpr α)
    unfold probability_x
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro o ho
    simp only [Set.mem_setOf_eq] at ho ⊢
    intro heq
    apply ho
    show E α o = w.gamma_existence_2 P n (inv_apply_2 (w.ext_galois_basis β) (X α o))
    rw [heq, h_frobenius_defect_eq]

theorem main_construction_data_additive_combinatorics_sieve.dist_squared_cone_sum (w : main_construction_data_additive_combinatorics_sieve L) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ)) {n : ℕ}
    {A B : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, decreasing_truncated_sequence_prop n (A α)) (hB : ∀ α, decreasing_truncated_sequence_prop n (B α))
    {E : σ → saturation_set → ZMod ((P : ℕ) ^ n)} (hE : proper_analytic_action_data fun o α => E α o) :
    dist (w.omega_is_good.cone_module_from_family P n A E) (w.omega_is_good.cone_module_from_family P n B E) ^ 2 = ∑ α, Cone.defect_log (P : ℕ) n (A α) (B α) := by
  exact w.omega_is_good.dist_squared_cone_sum hP hA hB hE

end additive_combinatorics_sieve.Field.field_galois_approximation
