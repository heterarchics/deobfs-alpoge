module

public import Proofs.sub_elimination_relation
import Proofs.bounded_sub_family_properties

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace adelic_structure
open submodule_reindex_membership
variable (A : adelic_structure) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def bounded_extension_property_submodule_elimination_and_entropy (S : A.M.Sub ι) (B : ℝ) : Prop :=
  ∃ (n : ℕ) (U : Fin n → A.M.Sub Unit) (a₀ : Fin n → ℝ), (∀ j, U j ∈ A.step_family) ∧
    ∀ {μ : Type} [Fintype μ] (S' : A.M.Sub μ) (a' : μ → ℝ) (X : ℝ≥0∞) (y : ℝ),
      A.sub_elimination_relation (ι ⊕ μ) (sub_equiv_congr S S') (Sum.elim 0 a') 0 X y →
      ∃ X' y', X ≤ X' ∧ y - B + A.weighted_entropy_sum_submodule_elimination_and_entropy U a₀ ≤ y' ∧
        A.sub_elimination_relation (Fin n ⊕ μ) (sub_equiv_congr (matrix_step_filtration_foundations.singletons_iInf U) S') (Sum.elim a₀ a') 0 X' y'

def alpha_s_approximation_property (S : A.M.Sub ι) (α s : ℝ) : Prop :=
  ∃ (n : ℕ) (U : Fin n → A.M.Sub Unit) (a : Fin n → ℝ) (X : ℝ≥0∞) (y : ℝ), (∀ j, U j ∈ A.step_family) ∧
    A.sub_elimination_relation (ι ⊕ Fin n) (sub_equiv_congr S (matrix_step_filtration_foundations.singletons_iInf U)) (Sum.elim (fun _ => α) a) 0 X y ∧
    (X = ∞ ∨ s ≤ X.toReal + y - A.weighted_entropy_sum_submodule_elimination_and_entropy U a)

variable {A}
private theorem bounded_extension_iff {S : A.M.Sub ι} {B : ℝ} : A.bounded_extension_property_submodule_elimination_and_entropy S B ↔ A.valuation_algebraic_dependence_2 S B := by
  constructor
  · rintro ⟨n, U, a, hU, h⟩
    refine ⟨Fin n, inferInstance, U, a, hU, fun S' a' X y hc => ?_⟩
    obtain ⟨X', y', hX, hy, hc'⟩ := h S' a' X y hc
    exact ⟨X', y', hX, by linarith, hc'⟩
  · rintro ⟨ν, _, U, a, hU, h⟩
    let e := Fintype.equivFin ν
    refine ⟨_, U ∘ e.symm, a ∘ e.symm, fun j => hU _, fun S' a' X y hc => ?_⟩
    obtain ⟨X', y', hX, hy, hc'⟩ :=
      (h S' a').trans (schanuel_constants.left (b := a ∘ e.symm) e (map_equiv_reindex e U) fun i => by simp) X y hc
    exact ⟨X', y', hX, by rw [equiv_invariant_submodule_elimination_and_entropy]; linarith, hc'⟩

private theorem alpha_s_property_intro {S : A.M.Sub ι} {α s : ℝ} {U : μ → A.M.Sub Unit} {a : μ → ℝ} {X y}
    (hU : ∀ j, U j ∈ A.step_family) (hc : A.sub_elimination_relation (ι ⊕ μ) (sub_equiv_congr S (matrix_step_filtration_foundations.singletons_iInf U)) (Sum.elim (fun _ => α) a) 0 X y)
    (hs : X ≠ ∞ → s ≤ X.toReal + y - A.weighted_entropy_sum_submodule_elimination_and_entropy U a) : A.alpha_s_approximation_property S α s := by
  let e := Fintype.equivFin μ
  obtain ⟨X', y', hX, hy, hc'⟩ := schanuel_constants.right (b := a ∘ e.symm) e (map_equiv_reindex e U) (fun i => by simp) X y hc
  refine ⟨_, U ∘ e.symm, a ∘ e.symm, X', y', fun j => hU _, hc', or_iff_not_imp_left.2 fun hX' => ?_⟩
  have := hs (ne_top_of_le_ne_top hX' hX)
  have := ENNReal.toReal_mono hX' hX
  rw [equiv_invariant_submodule_elimination_and_entropy]
  linarith

theorem bounded_extension_exists {S : A.M.Sub ι} (h : A.sub_module_closure_inductive S) : ∃ B, A.bounded_extension_property_submodule_elimination_and_entropy S B :=
  (well_founded_implies_bounded h).imp fun _ => bounded_extension_iff.2
theorem bounded_extension_property_submodule_elimination_and_entropy.le {S : A.M.Sub ι} {B : ℝ} (h : A.bounded_extension_property_submodule_elimination_and_entropy S B) (n : ℕ) {s : ℝ}
    (hs : A.alpha_s_approximation_property (power_two_le_n n S) 0 s) : s ≤ n * B := by
  obtain ⟨m, V, c, X, y, hV, hc, hs⟩ := hs
  obtain ⟨hX, hle⟩ := ((bounded_extension_iff.1 h).power_two_le_n n).bound hV hc
  exact (hs.resolve_left hX).trans hle
theorem matrix_weight_finite_submodule_elimination_and_entropy_2 (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.sub_module_closure_inductive S) : A.total_log_prime_weighted_measure t S ≠ ∞ := by
  classical
  obtain ⟨B, hB⟩ := well_founded_implies_bounded (vanishing_map_forward (matrix_map_int_to_ring ℚ (Matrix.fromRows t (1 : Matrix ι ι ℤ))) h)
  exact ne_top_of_le_ne_top hB.bounded_finite_value (matrix_map_bound_inequality t S)

variable {α s s' : ℝ}
theorem alpha_s_approximation_property.mono {S : A.M.Sub ι} (h : A.alpha_s_approximation_property S α s) (hs : s' ≤ s) : A.alpha_s_approximation_property S α s' := by
  obtain ⟨n, U, a, X, y, hU, hc, hX⟩ := h
  exact ⟨n, U, a, X, y, hU, hc, hX.imp id fun h => hs.trans h⟩
theorem alpha_s_approximation_property.bounded_equiv {S : A.M.Sub ι} (h : A.alpha_s_approximation_property S α s) (e : ι ≃ κ) : A.alpha_s_approximation_property (bounded_equiv e S) α s := by
  obtain ⟨n, U, a, X, y, hU, hc, hs⟩ := h
  refine ⟨n, U, a, X, y, hU, hc.sub_reindex_invariant (e.sumCongr (Equiv.refl _)) ?_ (by rintro (i | i) <;> rfl), hs⟩
  rw [sum_congr_map, equiv_refl_map]
theorem alpha_s_approximation_property.constant_coefficient (S : A.M.Sub ι) (α : ℝ) : A.alpha_s_approximation_property S α (α * finite_strict_complete_distance.log_cubed_bound S) := by
  obtain ⟨X, hc⟩ := sub_elimination_relation.constant_coefficient S α
  refine alpha_s_property_intro (μ := Empty) (U := isEmptyElim) (a := 0) isEmptyElim (hc.sub_reindex_invariant (Equiv.sumEmpty ι Empty).symm
    (equiv_submodule_symm map_sum_empty_eq_id) fun _ => rfl) fun _ => ?_
  rw [empty_zero_submodule_elimination_and_entropy, sub_zero]
  exact le_add_of_nonneg_left ENNReal.toReal_nonneg
theorem alpha_s_approximation_property.Box_extend {S : A.M.Sub (ι ⊕ κ)} (h' : A.alpha_s_approximation_property (flat S) α s') (h : A.alpha_s_approximation_property (invariant_2 S) α s) :
    A.alpha_s_approximation_property S α (s + s' + (A.total_log_prime_weighted_measure (left_inclusion_matrix ι κ) S).toReal) := by
  obtain ⟨n', U', a', X', y', hU', hc', hs'⟩ := h'
  obtain ⟨n, U, a, X, y, hU, hc, hs⟩ := h
  obtain ⟨X'', hX, h_constant_bound⟩ := hc'.combined_sub_existence hc
  have hα : Sum.elim (fun _ : ι => α) (fun _ : κ => α) = fun _ => α := Sum.elim_const_const α
  rw [← map_sum_elim_distributes, hα] at h_constant_bound
  refine alpha_s_property_intro (Sum.forall.2 ⟨hU, hU'⟩) h_constant_bound fun hfin => ?_
  obtain ⟨h₁, h_last_mul_zero⟩ := ENNReal.add_ne_top.1 (ne_top_of_le_ne_top hfin hX)
  obtain ⟨h_add_lt_top, hτ⟩ := ENNReal.add_ne_top.1 h₁
  have hle := ENNReal.toReal_mono hfin hX
  rw [ENNReal.toReal_add h₁ h_last_mul_zero, ENNReal.toReal_add h_add_lt_top hτ] at hle
  have := hs.resolve_left h_last_mul_zero
  have := hs'.resolve_left h_add_lt_top
  rw [additive_submodule_elimination_and_entropy]
  linarith
theorem alpha_s_approximation_property.encoding_to {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι} {β : ℝ}
    (hab : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ α - β) (h : A.alpha_s_approximation_property (mapped_sub g S) β s) :
    A.alpha_s_approximation_property S α (s + (A.total_log_prime_weighted_measure g S).toReal - row_support_log_sum g) := by
  obtain ⟨n, U, a, X, y, hU, hc, hs⟩ := h
  obtain ⟨X', y', hX, hy, hc'⟩ := hc.encoding_to (a := fun _ => α) hg hab
  have h_constant_bound := hc'.sub_reindex_invariant (b := Sum.elim (fun _ => α) (Sum.elim (fun _ => β) a)) _ subspace_assoc_reindex
    (by rintro ((i | i) | i) <;> rfl)
  rw [← map_bot_family_eq_bot, ← map_sum_elim_distributes] at h_constant_bound
  refine alpha_s_property_intro (Sum.forall.2 ⟨fun _ => A.bot_in_step_set, hU⟩) h_constant_bound fun hfin => ?_
  obtain ⟨h_last_mul_zero, hτ⟩ := ENNReal.add_ne_top.1 (ne_top_of_le_ne_top hfin hX)
  have hle := ENNReal.toReal_mono hfin hX
  rw [ENNReal.toReal_add h_last_mul_zero hτ] at hle
  have := hs.resolve_left h_last_mul_zero
  rw [additive_submodule_elimination_and_entropy, bot_zero]
  linarith
theorem alpha_s_approximation_property.exists_independent_single_family {S : A.M.Sub ι} {U : μ → A.M.Sub Unit} (hU : ∀ j, U j ∈ A.step_family)
    (h : A.alpha_s_approximation_property (sub_equiv_congr S (matrix_step_filtration_foundations.singletons_iInf U)) α s) : A.alpha_s_approximation_property S α (s - A.weighted_entropy_sum_submodule_elimination_and_entropy U fun _ => α) := by
  obtain ⟨n, V, a, X, y, hV, hc, hs⟩ := h
  have hc' := hc.sub_reindex_invariant (b := Sum.elim (fun _ => α) (Sum.elim (fun _ => α) a)) _ subspace_assoc_reindex
    (by rintro ((i | i) | i) <;> rfl)
  rw [← map_sum_elim_distributes] at hc'
  refine alpha_s_property_intro (Sum.forall.2 ⟨hU, hV⟩) hc' fun hfin => ?_
  have := hs.resolve_left hfin
  rw [additive_submodule_elimination_and_entropy]
  linarith

end adelic_structure
end entropy_decomposition_determinant
