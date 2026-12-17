module
public import Proofs.modular_assignment_setup
public import Proofs.bounded_coefficient_cond

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

def min_remainder (t : ℝ≥0) (j : ℕ) (x : ℝ≥0) : ℝ≥0 := min t (x - j * t)

theorem min_doubling_theta_identity (θ : ℝ≥0) (j : ℕ) (x : ℝ≥0) : min (min_remainder (2 * θ) j x) θ = min_remainder θ (2 * j) x := by
  unfold min_remainder
  apply NNReal.eq
  have := θ.2
  have := x.2
  simp only [NNReal.coe_min, NNReal.coe_sub_def, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat, Nat.cast_mul,
    Nat.cast_ofNat]
  simp only [min_def, max_def]
  split_ifs <;> nlinarith

theorem subtraction_doubling_theta_identity (θ : ℝ≥0) (j : ℕ) (x : ℝ≥0) : min_remainder (2 * θ) j x - θ = min_remainder θ (2 * j + 1) x := by
  unfold min_remainder
  apply NNReal.eq
  have := θ.2
  have := x.2
  simp only [NNReal.coe_min, NNReal.coe_sub_def, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, NNReal.coe_add, NNReal.coe_one]
  simp only [min_def, max_def]
  split_ifs <;> nlinarith

theorem f_explicit_formula {Θ : ℝ} (hΘ : 0 < Θ) (h β : ℕ) (x : ℝ≥0) :
    ((2 : ℝ) ^ h / Θ).toNNReal * min_remainder (Θ.toNNReal / 2 ^ h) β x =
      min 1 (Real.toNNReal ((2 : ℝ) ^ h * x / Θ - β)) := by
  unfold min_remainder
  apply NNReal.eq
  simp only [NNReal.coe_mul, NNReal.coe_min, NNReal.coe_sub_def, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat,
    NNReal.coe_natCast, NNReal.coe_one, Real.coe_toNNReal']
  have h2 : (0 : ℝ) < 2 ^ h := by positivity
  rw [max_eq_left hΘ.le, max_eq_left (by positivity : (0 : ℝ) ≤ 2 ^ h / Θ),
    mul_min_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 2 ^ h / Θ),
    mul_max_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 2 ^ h / Θ)]
  congr 1
  · field_simp
  · congr 1
    · field_simp
    · simp

theorem f_bounded_by_threshold (t : ℝ≥0) (j : ℕ) (x : ℝ≥0) : min_remainder t j x ≤ t := min_le_left _ _

theorem f_monotone_in_x (t : ℝ≥0) (j : ℕ) : Monotone (min_remainder t j) := fun _ _ hxy =>
  min_le_min le_rfl (tsub_le_tsub_right hxy _)

theorem f_at_zero (t : ℝ≥0) (j : ℕ) : min_remainder t j 0 = 0 := by simp [min_remainder]

theorem f_measurable (t : ℝ≥0) (j : ℕ) : Measurable (min_remainder t j) := by
  unfold min_remainder
  exact (measurable_const.min ((continuous_id.sub continuous_const).measurable))

theorem decreasing_truncated_sequence_prop.comp {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) {g : ℝ≥0 → ℝ≥0} (hg : Monotone g)
    (hgm : Measurable g) (hg0 : g 0 = 0) : decreasing_truncated_sequence_prop n fun m μ => g (a m μ) := by
  obtain ⟨hm, ⟨B, hB⟩, h_frobenius_defect_eq, hz⟩ := ha
  refine ⟨fun m => hgm.comp (hm m), ⟨g B, fun m μ => hg (hB m μ)⟩, fun m μ => hg (h_frobenius_defect_eq m μ), fun m hm' => ?_⟩
  funext μ
  simp [hz m hm', hg0]

theorem decreasing_truncated_sequence_prop.admissible_family_min {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (θ : ℝ≥0) :
    decreasing_truncated_sequence_prop n fun m μ => min (a m μ) θ :=
  ha.comp (g := fun x => min x θ) (fun _ _ h => min_le_min h le_rfl) (measurable_id.min measurable_const)
    (by simp)

theorem decreasing_truncated_sequence_prop.admissible_family_subtraction {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (θ : ℝ≥0) :
    decreasing_truncated_sequence_prop n fun m μ => a m μ - θ :=
  ha.comp (g := fun x => x - θ) (fun _ _ h => tsub_le_tsub_right h _)
    ((continuous_id.sub continuous_const).measurable) (by simp)

theorem decreasing_truncated_sequence_prop.min_remainder {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (t : ℝ≥0) (j : ℕ) :
    decreasing_truncated_sequence_prop n fun m μ => min_remainder t j (a m μ) :=
  ha.comp (f_monotone_in_x t j) (f_measurable t j) (f_at_zero t j)

theorem decreasing_truncated_sequence_prop.small_scalar_mul {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (c : ℝ≥0) :
    decreasing_truncated_sequence_prop n fun m μ => c * a m μ :=
  ha.comp (g := fun x => c * x) (fun _ _ h => by dsimp only; gcongr) (measurable_const.mul measurable_id)
    (by simp)

section permutation_encoding_structure
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.replace_coefficient_function {w : main_construction_data_additive_combinatorics_sieve} {ω : prime_weight_structure} {S : ℝ} {n : ℕ} {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {q : σ → ℕ} [∀ α, NeZero (q α)] {B e : ℝ} (h : w.compatibility_condition_extension_data_boundedness ω S n a q B e) (hab : ∀ P ∈ ω.S, a P = b P) :
    w.compatibility_condition_extension_data_boundedness ω S n b q B e := by
  intro X hX
  obtain ⟨y, f, hy, rational_in_zmultiples_implies_zero, hfe, hf⟩ := h X hX
  refine ⟨y, f, hy, rational_in_zmultiples_implies_zero, hfe, fun P hP E hE => ?_⟩
  rw [← hab P hP]
  exact hf P hP E hE

theorem main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.mono {w : main_construction_data_additive_combinatorics_sieve} {ω : prime_weight_structure} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ} (h : w.compatibility_condition_extension_data_boundedness ω S n a q B e) (hB : B ≤ B') (he : e ≤ e') :
    w.compatibility_condition_extension_data_boundedness ω S n a q B' e' := by
  intro X hX
  obtain ⟨y, f, hy, rational_in_zmultiples_implies_zero, hfe, hf⟩ := h X hX
  exact ⟨y, f, ⟨hy.fin, hy.mean, hy.range, hy.ht.trans hB⟩, rational_in_zmultiples_implies_zero, hfe.trans he, hf⟩

theorem main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.replace_q {w : main_construction_data_additive_combinatorics_sieve} {ω : prime_weight_structure} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {B e : ℝ} (h : w.compatibility_condition_extension_data_boundedness ω S n a q B e) (hq : q = q') :
    w.compatibility_condition_extension_data_boundedness ω S n a q' B e := by
  subst hq
  exact h

end permutation_encoding_structure

end additive_combinatorics_sieve
