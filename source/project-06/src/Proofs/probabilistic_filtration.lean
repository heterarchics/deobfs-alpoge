module

public import Proofs.bounded_measurable_valuations
public import Proofs.cross_ratio_symmetry
import Proofs.scaling_interpolation_family
import Proofs.mod_p_measure_pullback

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {b : group_action_on_matroid (eventually_basis_fixing_subgroup p) N}
open full_equivalence_data
structure filtration_data_probabilistic_independence_bounds (X : full_equivalence_data a) where
  Λ : Set ℝ≥0
  dense : Dense Λ
  P : ℝ≥0 → full_equivalence_data a
  good_pair_extremality : ∀ l ∈ Λ, good_pair_structure_bounded_linear_combination_extremality (l • X) (P l)
  base : ∀ l ∈ Λ, all_four_evals_vanish X (P l)
  compat : ∀ l ∈ Λ, ∀ l' ∈ Λ, all_four_evals_vanish (P l) (P l')
  mono : ∀ l ∈ Λ, ∀ l' ∈ Λ, 0 < l → l < l' → l' < p * l → Le (P l) (P l') ∧ Le (P l') ((p : ℝ≥0) • P l)
private theorem filtration_data_probabilistic_independence_bounds.exists_map_embedding [IsAlgClosed K] (hM : M.top_val = 1) {X : full_equivalence_data a} (P : filtration_data_probabilistic_independence_bounds X) {l₀ : ℝ≥0}
    (h₀ : l₀ ∈ P.Λ) (hpos : 0 < l₀) :
    Nonempty (inner_product_convergence.approximation_data_structure_inner_product_convergence X (P.P l₀) l₀ {t | t ≤ l₀ ∨ p * (l₀ : ℝ) ≤ t ∨ t.toNNReal ∈ P.Λ}) := by
  classical
  have hp : (1 : ℝ≥0) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hlt : (l₀ : ℝ) < p * l₀ := by exact_mod_cast lt_mul_of_one_lt_left hpos hp
  let Q : ℝ → full_equivalence_data a := fun t =>
    if t ≤ l₀ then P.P l₀ else if p * (l₀ : ℝ) ≤ t then (p : ℝ≥0) • P.P l₀ else P.P t.toNNReal
  have p_j_eq_two_false : ∀ t ∈ {t : ℝ | t ≤ l₀ ∨ p * (l₀ : ℝ) ≤ t ∨ t.toNNReal ∈ P.Λ}, (t ≤ l₀ ∧ Q t = P.P l₀) ∨
      (p * (l₀ : ℝ) ≤ t ∧ Q t = (p : ℝ≥0) • P.P l₀) ∨
      ∃ l ∈ P.Λ, t = l ∧ l₀ < l ∧ l < p * l₀ ∧ Q t = P.P l := fun t ht => by
    by_cases h₁ : t ≤ l₀
    · exact .inl ⟨h₁, ite_eq_left h₁⟩
    by_cases h₂ : p * (l₀ : ℝ) ≤ t
    · exact .inr (.inl ⟨h₂, (ite_eq_right h₁).trans (ite_eq_left h₂)⟩)
    obtain ⟨l, rfl⟩ : ∃ l : ℝ≥0, t = l := ⟨⟨t, l₀.2.trans (not_le.1 h₁).le⟩, rfl⟩
    refine .inr (.inr ⟨l, by simpa [h₁, h₂] using ht, rfl, by exact_mod_cast not_le.1 h₁,
      by exact_mod_cast not_le.1 h₂, ?_⟩)
    simp only [Q, h₁, h₂, ite_false, Real.toNNReal_coe]
  have box_theta_transform : ∀ {W}, (∀ l ∈ P.Λ, all_four_evals_vanish (P.P l) W) → ∀ t ∈ _, all_four_evals_vanish (Q t) W := fun h t ht => by
    obtain ⟨-, e⟩ | ⟨-, e⟩ | ⟨l, hl, -, -, -, e⟩ := p_j_eq_two_false t ht <;> rw [e]
    exacts [h _ h₀, inner_product_convergence.le_smul_left (h _ h₀) _, h l hl]
  have hpP : Le (P.P l₀) ((p : ℝ≥0) • P.P l₀) := by simpa only [full_equivalence_data.one_smul_eq_bounded_linear_combination_extremality_2] using le_smul_mono (P.P l₀) hp.le
  have ge : ∀ t ∈ _, Le (P.P l₀) (Q t) := fun t ht => by
    obtain ⟨-, e⟩ | ⟨-, e⟩ | ⟨l, hl, -, h₁, h₂, e⟩ := p_j_eq_two_false t ht <;> rw [e]
    exacts [Le.Le_refl _, hpP, (P.mono _ h₀ l hl hpos h₁ h₂).1]
  have le : ∀ t ∈ _, Le (Q t) ((p : ℝ≥0) • P.P l₀) := fun t ht => by
    obtain ⟨-, e⟩ | ⟨-, e⟩ | ⟨l, hl, -, h₁, h₂, e⟩ := p_j_eq_two_false t ht <;> rw [e]
    exacts [hpP, Le.Le_refl _, (P.mono _ h₀ l hl hpos h₁ h₂).2]
  have hle := fun l hl => (P.good_pair_extremality l hl).le hM
  have variable_in_iterated_poly_has_degree_one := P.base _ h₀
  refine inner_product_convergence.exists_map_embedding hM Q (P.good_pair_extremality _ h₀).lift_to_non_T_sigma variable_in_iterated_poly_has_degree_one.symm (box_theta_transform fun l hl => (P.base l hl).symm)
    (fun s hs t ht => box_theta_transform (fun l hl => (box_theta_transform (fun l' hl' => P.compat l' hl' l hl) t ht).symm) s hs)
    (fun t ht => ?_) ge le (fun s hs t ht h => ?_) (fun t _ h => ite_eq_left h.le)
    (fun t _ h => (ite_eq_right (hlt.trans_le h).not_ge).trans (ite_eq_left h)) (fun t ht => ?_) fun t ht h => ?_
  · obtain ⟨-, e⟩ | ⟨-, e⟩ | ⟨l, hl, -, -, -, e⟩ := p_j_eq_two_false t ht <;> rw [e]
    exacts [(P.good_pair_extremality _ h₀).lift_to_non_T_sigma, by simpa using (P.good_pair_extremality _ h₀).lift_to_non_T_sigma.integer_power_smul_preserves hM 1, (P.good_pair_extremality l hl).lift_to_non_T_sigma]
  · obtain ⟨-, e⟩ | ⟨h₁, e⟩ | ⟨l, hl, rfl, h₁, h₂, e⟩ := p_j_eq_two_false s hs
    · exact e ▸ ge t ht
    · rw [e, show Q t = _ from (ite_eq_right (hlt.trans_le (h₁.trans h)).not_ge).trans (ite_eq_left (h₁.trans h))]
      exact Le.Le_refl _
    obtain ⟨h₃, -⟩ | ⟨-, e'⟩ | ⟨l', hl', rfl, h₃, h₄, e'⟩ := p_j_eq_two_false t ht
    · exact absurd (h.trans h₃) (by exact_mod_cast h₁.not_ge)
    · exact e' ▸ le _ hs
    rw [e, e']
    rcases (NNReal.coe_le_coe.1 h).eq_or_lt with rfl | h
    · exact Le.Le_refl _
    · exact (P.mono l hl l' hl' (hpos.trans h₁) h (h₄.trans (mul_lt_mul_of_pos_left h₁ (zero_lt_one.trans hp)))).1
  · obtain ⟨h₁, e⟩ | ⟨h₁, e⟩ | ⟨l, hl, rfl, h₁, h₂, e⟩ := p_j_eq_two_false t ht <;> rw [e]
    · exact (le_smul_mono X (Real.toNNReal_le_iff_le_coe.2 ((min_le_left _ _).trans h₁))).trans (hle _ h₀).1
        (inner_product_convergence.le_smul_left variable_in_iterated_poly_has_degree_one _)
    · have := (hle _ h₀).1.smul p
      rwa [full_equivalence_data.smul_smul_assoc_bounded_linear_combination_extremality_2, ← Real.toNNReal_coe (r := p * l₀), NNReal.coe_mul, NNReal.coe_natCast,
        ← min_eq_right h₁] at this
    · rw [min_eq_left (by exact_mod_cast h₂.le), Real.toNNReal_coe]
      exact (hle l hl).1
  · have key : ∀ l ∈ P.Λ, Le (P.P l) ((p * (l : ℝ)).toNNReal • X) := fun l hl => by
      have := (hle l hl).2
      rwa [full_equivalence_data.smul_smul_assoc_bounded_linear_combination_extremality_2, ← Real.toNNReal_coe (r := p * l), NNReal.coe_mul, NNReal.coe_natCast] at this
    obtain ⟨h₁, e⟩ | ⟨h₁, e⟩ | ⟨l, hl, rfl, h₁, h₂, e⟩ := p_j_eq_two_false t ht <;> rw [e]
    · exact le_antisymm h h₁ ▸ key _ h₀
    · have := (hle _ h₀).2.smul p
      rw [full_equivalence_data.smul_smul_assoc_bounded_linear_combination_extremality_2, full_equivalence_data.smul_smul_assoc_bounded_linear_combination_extremality_2] at this
      refine this.trans (le_smul_mono X ?_) (variable_in_iterated_poly_has_degree_one.symm.smul _ _)
      rw [Real.le_toNNReal_iff_coe_le (mul_nonneg p.cast_nonneg (l₀.2.trans h))]
      push_cast
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h₁ p.cast_nonneg
    · exact key l hl

theorem filtration_data_probabilistic_independence_bounds.filtration_yields_object [IsAlgClosed K] (hM : M.top_val = 1) {X : full_equivalence_data a} (P : filtration_data_probabilistic_independence_bounds X) :
    Nonempty (measure_supported_on_interval_with_add_smul_inner_product_axioms X) := by
  have hp : (1 : ℝ≥0) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨l₀, h₀, h₁, h₂⟩ := P.dense.exists_between hp
  obtain ⟨R⟩ := P.exists_map_embedding hM h₀ (zero_lt_one.trans h₁)
  have hD : Dense {t : ℝ | t ≤ l₀ ∨ p * (l₀ : ℝ) ≤ t ∨ t.toNNReal ∈ P.Λ} := fun t => by
    rcases le_total t l₀ with h | h
    · exact subset_closure (.inl h)
    · obtain ⟨l, rfl⟩ : ∃ l : ℝ≥0, t = l := ⟨⟨t, l₀.2.trans h⟩, rfl⟩
      exact map_mem_closure NNReal.continuous_coe (P.dense l) fun x hx => .inr (.inr (by simpa using hx))
  obtain ⟨S⟩ := R.spec_exists_dense hM hD (P.good_pair_extremality _ h₀).lift_to_non_T_sigma
  exact S.filtration_yields_object (by exact_mod_cast h₁) (by exact_mod_cast h₂) hM

end entropy_decomposition_determinant.probabilistic_independence_bounds
