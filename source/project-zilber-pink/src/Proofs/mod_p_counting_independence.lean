module
public import Proofs.galois_field_major_prop
public import Proofs.field_sieve_approximation_2
public import Proofs.measure_lattice_good_pair
public import Proofs.equidistribution_nondeg

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

namespace mod_p_independence_counting
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem coefficient_map_equality {w : main_construction_data_additive_combinatorics_sieve L} {P : Nat.Primes} (hP : P ∈ w.multiplicative_submultiplicative) (n : ℕ) (a : 𝓞 L) :
    w.gamma_existence_2 P n a = w.ring_hom_map P hP n a := by
  unfold main_construction_data_additive_combinatorics_sieve.gamma_existence_2
  rw [dif_pos hP]
  rfl

theorem monotonicity_mod_p_independence_counting {σ : Type} [Fintype σ] [DecidableEq σ] {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S : ℝ} {n : ℕ}
    {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (hab : ∀ P ∈ ω.S, a P = b P) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ}
    [∀ α, NeZero (q α)] {B B' e e' : ℝ} (hB : B ≤ B') (he : e ≤ e') (h : w.compatibility_condition_extension_data_boundedness ω S n a β q B e) :
    w.compatibility_condition_extension_data_boundedness ω S n b β q B' e' := by
  intro X hX
  obtain ⟨y, f, hy, rational_in_zmultiples_implies_zero, hfe, hf⟩ := h X hX
  refine ⟨y, f, ⟨hy.fin, hy.mean, hy.range, hy.ht.trans hB⟩, rational_in_zmultiples_implies_zero, hfe.trans he, fun P hP E hE => ?_⟩
  rw [← hab P hP]
  exact hf P hP E hE

theorem exists_pair_loc_and_nondeg (w : main_construction_data_additive_combinatorics_sieve L) (q₁ dehydrate_polynomial : ℕ) [NeZero q₁] [NeZero dehydrate_polynomial] :
    ∃ (X : saturation_set → uniform_ball w.D q₁) (Y : saturation_set → uniform_ball w.D dehydrate_polynomial), proper_analytic_action_data (pair_height_add X Y) ∧ Loc (pair_height_add X Y) := by
  exact exists_good_pair (D := w.D) q₁ dehydrate_polynomial

theorem single_update_comb_eq {w : main_construction_data_additive_combinatorics_sieve L} {β : L ≃ₐ[ℚ] L} {q₁ dehydrate_polynomial : ℕ} [NeZero q₁] [NeZero dehydrate_polynomial] {X : saturation_set → uniform_ball w.D q₁}
    {Y : saturation_set → uniform_ball w.D dehydrate_polynomial} (h : proper_analytic_action_data (pair_height_add X Y)) (k : ℤ) :
    proper_analytic_action_data (w.elementary_row_map β X fun o => (k : 𝓞 L) * w.twisted_module_map β Y o) := by
  exact scaling_preserves_good_pair (w.ext_galois_basis β) h (k : 𝓞 L)

theorem loc_of_scaled_pair {w : main_construction_data_additive_combinatorics_sieve L} {β : L ≃ₐ[ℚ] L} {q₁ dehydrate_polynomial : ℕ} {X : saturation_set → uniform_ball w.D q₁} {Y : saturation_set → uniform_ball w.D dehydrate_polynomial}
    (h : Loc (pair_height_add X Y)) (k : ℤ) : Loc (w.twisted_module_map β (w.elementary_row_map β X fun o => (k : 𝓞 L) * w.twisted_module_map β Y o)) := by
  exact scaling_preserves_loc (w.ext_galois_basis β) h (k : 𝓞 L)

theorem mod_p_counting_bound {w : main_construction_data_additive_combinatorics_sieve L} {β : L ≃ₐ[ℚ] L} {q₁ dehydrate_polynomial : ℕ} [NeZero q₁] [NeZero dehydrate_polynomial] {X : saturation_set → uniform_ball w.D q₁}
    {Y : saturation_set → uniform_ball w.D dehydrate_polynomial} (hXY : proper_analytic_action_data (pair_height_add X Y)) {P : Nat.Primes} (hP : P ∈ w.multiplicative_submultiplicative) {n : ℕ}
    [NeZero ((P : ℕ) ^ n)] {E₆ E' : saturation_set → ZMod ((P : ℕ) ^ n)} (hE : proper_analytic_action_data (pair_height_add E₆ E')) {τ : ℝ}
    (hτ : probability_x (fun ω => E₆ ω ≠ w.gamma_existence_2 P n (w.twisted_module_map β (w.elementary_row_map β X fun o => 6 * w.twisted_module_map β Y o) ω)) +
      probability_x (fun ω => E' ω ≠ w.gamma_existence_2 P n (w.twisted_module_map β Y ω)) + 12 * Fintype.card w.D * (dehydrate_polynomial : ℝ) / q₁ ≤ τ)
    (v : ℕ) (boolean_component_weight : v ≤ 6) :
    w.valid_modular_assignment P n τ (fun (_ : Unit) ω => E₆ ω - ((6 - v : ℕ) : ZMod ((P : ℕ) ^ n)) * E' ω)
      (fun _ => w.twisted_module_map β (w.elementary_row_map β X fun o => ((v : ℤ) : 𝓞 L) * w.twisted_module_map β Y o)) := by
  have hrd := coefficient_map_equality hP n
  have h := from_measure_bound (w.ext_galois_basis β) hXY (w.ring_hom_map P hP n) hE (τ := τ) (by simpa only [hrd] using hτ) v boolean_component_weight
  unfold main_construction_data_additive_combinatorics_sieve.valid_modular_assignment
  simp only [hrd]
  exact h

theorem mod_p_counting_and_independence {w : main_construction_data_additive_combinatorics_sieve L} {β : L ≃ₐ[ℚ] L} {q₁ dehydrate_polynomial : ℕ} [NeZero q₁] [NeZero dehydrate_polynomial] {X : saturation_set → uniform_ball w.D q₁}
    {Y : saturation_set → uniform_ball w.D dehydrate_polynomial} (hXY : proper_analytic_action_data (pair_height_add X Y)) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ)) (hSp : P ∈ w.multiplicative_submultiplicative)
    {E₆ E' : saturation_set → ZMod ((P : ℕ) ^ 1)} (hE : proper_analytic_action_data (pair_height_add E₆ E'))
    (hind : Indep E' (pair_height_add (w.twisted_module_map β (w.elementary_row_map β X fun o => 6 * w.twisted_module_map β Y o)) E₆)) {τ : ℝ}
    (hτ : probability_x (fun ω => E₆ ω ≠ w.gamma_existence_2 P 1 (w.twisted_module_map β (w.elementary_row_map β X fun o => 6 * w.twisted_module_map β Y o) ω)) +
      probability_x (fun ω => E' ω ≠ w.gamma_existence_2 P 1 (w.twisted_module_map β Y ω)) + 12 * Fintype.card w.D * (dehydrate_polynomial : ℝ) / q₁ ≤ τ) :
    w.valid_modular_assignment P 1 τ (Sum.elim (fun (_ : Unit) => E₆) (fun (_ : Unit) ω => E₆ ω - 4 * E' ω))
        (Sum.elim (fun (_ : Unit) => w.twisted_module_map β (w.elementary_row_map β X fun o => 6 * w.twisted_module_map β Y o))
          (fun (_ : Unit) => w.twisted_module_map β (w.elementary_row_map β X fun o => (((2 : ℕ) : ℤ) : 𝓞 L) * w.twisted_module_map β Y o))) ∧
      Indep (fun o (_ : Unit) => E₆ o - 4 * E' o)
        (pair_height_add (fun o (_ : Unit) => w.twisted_module_map β (w.elementary_row_map β X fun o => 6 * w.twisted_module_map β Y o) o)
          (fun o (_ : Unit) => E₆ o)) := by
  have hrd := coefficient_map_equality hSp 1
  have h := prime_modulus_construction (w.ext_galois_basis β) hXY hP (w.ring_hom_map P hSp 1) hE hind (τ := τ) (by simpa only [hrd] using hτ)
  refine ⟨?_, h.2⟩
  unfold main_construction_data_additive_combinatorics_sieve.valid_modular_assignment
  simp only [hrd]
  exact h.1

theorem counting_sum_elim_projection {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {w : main_construction_data_additive_combinatorics_sieve L}
    {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ : ℝ} {E : σ → saturation_set → ZMod ((P : ℕ) ^ n)}
    {E' : σ' → saturation_set → ZMod ((P : ℕ) ^ n)} {V : σ → saturation_set → 𝓞 L} {V' : σ' → saturation_set → 𝓞 L}
    (h : w.valid_modular_assignment P n τ (Sum.elim E E') (Sum.elim V V')) : w.valid_modular_assignment P n τ E V := by
  exact sum_elim_left_field_valuation_galois (f := fun a => w.gamma_existence_2 P n a) h

theorem global_from_local_counting {σ : Type} [Fintype σ] [DecidableEq σ] {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S : ℝ} {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (hst : bounded_coefficient_condition_additive_combinatorics_sieve ω S n a) {V : σ → saturation_set → 𝓞 L} (hV : ∀ α, Loc (V α))
    (hE : ∀ P ∈ ω.S, ∃ E : σ → saturation_set → ZMod ((P : ℕ) ^ n), w.valid_modular_assignment P n (delta_i S) E V) : w.chain_and_tails_property ω S n a V := by
  exact ⟨hV, hst.2.1, fun P hP => ⟨(hst.1 P hP).1, (hst.1 P hP).2, hst.2.2 P hP, hE P hP⟩⟩

end mod_p_independence_counting

end additive_combinatorics_sieve.Field.field_galois_approximation
