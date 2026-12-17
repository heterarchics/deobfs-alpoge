module

public import Proofs.bounded_measurable_functions
public import Proofs.cross_ratio_properties
import Proofs.distance_interpolation_path
import Proofs.measurable_pullback_integral

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {b : group_action_on_matroid (eventually_basis_fixing_subgroup p) N}
open full_equivalence_data
structure dense_monotone_approx_structure (X : full_equivalence_data a) where
  Λ : Set ℝ≥0
  dense : Dense Λ
  P : ℝ≥0 → full_equivalence_data a
  good_pair_extremality : ∀ l ∈ Λ, good_pair_structure_bounded_linear_combination_extremality (l • X) (P l)
  base : ∀ l ∈ Λ, all_four_evals_vanish X (P l)
  compat : ∀ l ∈ Λ, ∀ l' ∈ Λ, all_four_evals_vanish (P l) (P l')
  mono : ∀ l ∈ Λ, ∀ l' ∈ Λ, 0 < l → l < l' → l' < p * l →
    Le (P l) (P l') ∧ Le (P l') ((p : ℝ≥0) • P l)
private theorem dense_monotone_approx_structure.basis_reindex_existence [IsAlgClosed K] (hM : M.lift_sum_formula = 1) {X : full_equivalence_data a}
    (P : dense_monotone_approx_structure X) {l₀ : ℝ≥0} (h₀ : l₀ ∈ P.Λ) (hpos : 0 < l₀) :
    Nonempty (inner_product_convergence.approximation_data_structure_inner_product_convergence X (P.P l₀) l₀
      {t | t ≤ l₀ ∨ p * (l₀ : ℝ) ≤ t ∨ t.toNNReal ∈ P.Λ}) := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hl : (0 : ℝ) < l₀ := hpos
  have hX l (h : l ∈ P.Λ) := (P.good_pair_extremality l h).le hM
  have intertwining_structured_decomposition_partition_3 : ∀ t : ℝ, 0 ≤ t → (p * t).toNNReal = (p : ℝ≥0) * t.toNNReal := fun t ht => by
    rw [Real.toNNReal_mul (by positivity), Real.toNNReal_natCast]
  have c₀ := P.base l₀ h₀
  have u₀ : Le (P.P l₀) ((p : ℝ≥0) • P.P l₀) := by
    simpa only [full_equivalence_data.one_smul_eq_bounded_linear_combination_extremality_3] using smul_le_mono (P.P l₀) (s := 1) (by exact_mod_cast hp.le)
  let Q : ℝ → full_equivalence_data a := fun t =>
    if t ≤ l₀ then P.P l₀ else if p * (l₀ : ℝ) ≤ t then (p : ℝ≥0) • P.P l₀ else P.P t.toNNReal
  have cases : ∀ t ∈ {t : ℝ | t ≤ l₀ ∨ p * (l₀ : ℝ) ≤ t ∨ t.toNNReal ∈ P.Λ},
      (t ≤ l₀ ∧ Q t = P.P l₀) ∨ (p * (l₀ : ℝ) ≤ t ∧ Q t = (p : ℝ≥0) • P.P l₀) ∨
      (l₀ < t ∧ t < p * l₀ ∧ t.toNNReal ∈ P.Λ ∧ Q t = P.P t.toNNReal) := fun t ht => by
    by_cases h₁ : t ≤ l₀
    · exact .inl ⟨h₁, by simp [Q, h₁]⟩
    by_cases h₂ : p * (l₀ : ℝ) ≤ t
    · exact .inr (.inl ⟨h₂, by simp [Q, h₁, h₂]⟩)
    refine .inr (.inr ⟨not_le.1 h₁, not_le.1 h₂, ?_, by simp [Q, h₁, h₂]⟩)
    exact (ht.resolve_left h₁).resolve_left h₂
  have lt {s t : ℝ} (hs : 0 < s) (h : s < t) : s.toNNReal < t.toNNReal :=
    (Real.toNNReal_lt_toNNReal_iff (hs.trans h)).2 h
  have shifted_finsupp_construction : ∀ t ∈ _, (Le (P.P l₀) (Q t) ∧ Le (Q t) ((p : ℝ≥0) • P.P l₀)) ∧ (Q t).is_extremal_condition ∧
      ∃ l ∈ P.Λ, ∃ c : ℝ≥0, Q t = c • P.P l := fun t ht => by
    rcases cases t ht with ⟨-, e⟩ | ⟨-, e⟩ | ⟨h₁, h₂, hΛ, e⟩ <;> rw [e]
    · exact ⟨⟨Le.identity_2 _, u₀⟩, (P.good_pair_extremality l₀ h₀).lift_to_non_T_sigma, l₀, h₀, 1, (full_equivalence_data.one_smul_eq_bounded_linear_combination_extremality_3 _).symm⟩
    · exact ⟨⟨u₀, Le.identity_2 _⟩, (special_iff_smul hM).2 (P.good_pair_extremality l₀ h₀).lift_to_non_T_sigma, l₀, h₀, p, rfl⟩
    refine ⟨P.mono l₀ h₀ _ hΛ hpos ?_ ?_, (P.good_pair_extremality _ hΛ).lift_to_non_T_sigma, _, hΛ, 1, (full_equivalence_data.one_smul_eq_bounded_linear_combination_extremality_3 _).symm⟩
    · simpa using lt hl h₁
    · simpa [intertwining_structured_decomposition_partition_3 _ hl.le] using lt (by linarith) h₂
  refine inner_product_convergence.basis_reindex_existence hM Q (P.good_pair_extremality l₀ h₀).lift_to_non_T_sigma c₀.symm ?_ ?_
    (fun t h => (shifted_finsupp_construction t h).2.1) (fun t h => (shifted_finsupp_construction t h).1.1) (fun t h => (shifted_finsupp_construction t h).1.2) ?_
    (fun t _ h => by simp [Q, h.le]) (fun t _ h => by simp [Q, h, show ¬ t ≤ l₀ by nlinarith]) ?_ ?_
  · intro t ht
    obtain ⟨l, hl, c, e⟩ := (shifted_finsupp_construction t ht).2.2
    simpa only [e, full_equivalence_data.one_smul_eq_bounded_linear_combination_extremality_3] using ((P.base l hl).smul 1 c).symm
  · intro s hs t ht
    obtain ⟨⟨l, hl, c, e⟩, ⟨l', hl', c', e'⟩⟩ := And.intro (shifted_finsupp_construction s hs).2.2 (shifted_finsupp_construction t ht).2.2
    exact e ▸ e' ▸ (P.compat l hl l' hl').smul c c'
  · intro s hs t ht hst
    by_cases h₁ : s ≤ l₀
    · simpa [Q, h₁] using (shifted_finsupp_construction t ht).1.1
    by_cases h₂ : p * (l₀ : ℝ) ≤ t
    · simpa [Q, h₂, show ¬ t ≤ l₀ by nlinarith] using (shifted_finsupp_construction s hs).1.2
    have h₃ : ¬ p * (l₀ : ℝ) ≤ s := fun h => h₂ (h.trans hst)
    simp only [Q, h₁, h₂, h₃, show ¬ t ≤ l₀ by linarith, ↓reduceIte]
    rcases hst.eq_or_lt with rfl | hlt
    · exact Le.identity_2 _
    refine (P.mono _ ((hs.resolve_left h₁).resolve_left h₃) _
      ((ht.resolve_left (by linarith)).resolve_left h₂) (Real.toNNReal_pos.2 (by linarith))
      (lt (by linarith) hlt) ?_).1
    rw [← intertwining_structured_decomposition_partition_3 _ (by linarith)]
    exact lt (by linarith) (by nlinarith)
  · intro t ht
    rcases cases t ht with ⟨h, e⟩ | ⟨h, e⟩ | ⟨-, h, hΛ, e⟩ <;> rw [e]
    · rw [min_eq_left (by nlinarith)]
      exact (smul_le_mono X (Real.toNNReal_le_iff_le_coe.2 h)).trans (hX l₀ h₀).1
        (by simpa only [full_equivalence_data.one_smul_eq_bounded_linear_combination_extremality_3] using c₀.smul _ 1)
    · rw [min_eq_right h, intertwining_structured_decomposition_partition_3 _ hl.le, Real.toNNReal_coe, ← full_equivalence_data.smul_smul_assoc_bounded_linear_combination_extremality_3]
      exact (hX l₀ h₀).1.smul _
    · rw [min_eq_left h.le]
      exact (hX _ hΛ).1
  · intro t ht hlt
    rw [intertwining_structured_decomposition_partition_3 t (hl.le.trans hlt), ← full_equivalence_data.smul_smul_assoc_bounded_linear_combination_extremality_3]
    rcases cases t ht with ⟨h, e⟩ | ⟨h, e⟩ | ⟨-, -, hΛ, e⟩ <;> rw [e]
    · rw [le_antisymm h hlt, Real.toNNReal_coe]
      exact (hX l₀ h₀).2
    · have h' : (p : ℝ≥0) * l₀ ≤ t.toNNReal := by
        simpa only [intertwining_structured_decomposition_partition_3 _ hl.le, Real.toNNReal_coe] using Real.toNNReal_le_toNNReal h
      refine ((hX l₀ h₀).2.smul p).trans (Le.smul ?_ p) ?_
      · rw [full_equivalence_data.smul_smul_assoc_bounded_linear_combination_extremality_3]; exact smul_le_mono X h'
      · simpa only [full_equivalence_data.smul_smul_assoc_bounded_linear_combination_extremality_3] using (c₀.smul (p * t.toNNReal) p).symm
    · exact (hX _ hΛ).2
theorem dense_monotone_approx_structure.dense_module_construction [IsAlgClosed K] (hM : M.lift_sum_formula = 1) {X : full_equivalence_data a} (P : dense_monotone_approx_structure X) :
    Nonempty (hilbert_space_like_structure X) := by
  have hp : (1 : ℝ≥0) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨l₀, h₀, h₁, h₂⟩ := P.dense.exists_between hp
  obtain ⟨R⟩ := P.basis_reindex_existence hM h₀ (zero_lt_one.trans h₁)
  have h₁' : (1 : ℝ) < l₀ := by exact_mod_cast h₁
  refine (R.spec_nonempty_dense hM (Metric.dense_iff.2 fun x r hr => ?_) (P.good_pair_extremality l₀ h₀).lift_to_non_T_sigma).elim
    fun S => S.dense_module_construction h₁' (by exact_mod_cast h₂) hM
  rcases le_or_gt x l₀ with hx | hx
  · exact ⟨x, Metric.mem_ball_self hr, .inl hx⟩
  obtain ⟨z, hz, hxz, hzr⟩ := P.dense.exists_between
    ((Real.toNNReal_lt_toNNReal_iff (by linarith)).2 (lt_add_of_pos_right x hr))
  have := (Real.toNNReal_lt_iff_lt_coe (by linarith)).1 hxz
  have := Real.lt_toNNReal_iff_coe_lt.1 hzr
  exact ⟨z, by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith, by simp [hz]⟩

end entropy_decomposition_determinant.probabilistic_independence_bounds
