module

public import Proofs.approximation_bound_lift
import Proofs.sub_additivity_property

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matroid_structure_entropy_decomposition_determinant_3
open submodule_reindex_membership
variable (A : matroid_structure_entropy_decomposition_determinant_3) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]


def bounded_extension_property_submodule_elimination_and_entropy (S : A.M.Sub ι) (B : ℝ) : Prop :=
  ∃ (n : ℕ) (U : Fin n → A.M.Sub Unit) (a₀ : Fin n → ℝ), (∀ j, U j ∈ A.step_family) ∧
    ∀ {μ : Type} [Fintype μ] (S' : A.M.Sub μ) (a' : μ → ℝ) (X : ℝ≥0∞) (y : ℝ),
      A.mordell_weil_lattice_step (ι ⊕ μ) (add_bounded_sub_properties S S') (Sum.elim 0 a') 0 X y →
      ∃ X' y', X ≤ X' ∧ y - B + A.weighted_entropy_sum_submodule_elimination_and_entropy U a₀ ≤ y' ∧
        A.mordell_weil_lattice_step (Fin n ⊕ μ) (add_bounded_sub_properties (matrix_step_filtration_foundations.singletons_iInf U) S') (Sum.elim a₀ a') 0 X' y'

def sub_additive_bound (S : A.M.Sub ι) (α s : ℝ) : Prop :=
  ∃ (n : ℕ) (U : Fin n → A.M.Sub Unit) (a : Fin n → ℝ) (X : ℝ≥0∞) (y : ℝ),
    (∀ j, U j ∈ A.step_family) ∧
    A.mordell_weil_lattice_step (ι ⊕ Fin n) (add_bounded_sub_properties S (matrix_step_filtration_foundations.singletons_iInf U)) (Sum.elim (fun _ => α) a) 0 X y ∧
    (X = ∞ ∨ s ≤ X.toReal + y - A.weighted_entropy_sum_submodule_elimination_and_entropy U a)

variable {A}
private theorem bounded_iff_bounded_alt {S : A.M.Sub ι} {B : ℝ} : A.bounded_extension_property_submodule_elimination_and_entropy S B ↔ A.valuation_algebraic_dependence_2 S B := by
  constructor
  · rintro ⟨n, U, a₀, hU, h⟩
    refine ⟨Fin n, inferInstance, U, a₀, hU, fun S' a' X y hc => ?_⟩
    obtain ⟨X', y', hX, hy, hc⟩ := h S' a' X y hc
    exact ⟨X', y', hX, by linarith, hc⟩
  · rintro ⟨ν, _, U, a₀, hU, h⟩
    let e := Fintype.equivFin ν
    refine ⟨_, U ∘ e.symm, a₀ ∘ e.symm, fun _ => hU _, fun S' a' X y hc => ?_⟩
    obtain ⟨X', y', hX, hy, hc⟩ := ((h S' a').trans (domination_data_structure.left (b := a₀ ∘ e.symm) e
      (submodule_reindex_membership.map_equiv_pi e U) fun i => congrArg a₀ (e.symm_apply_apply i))) X y hc
    have := weighted_sum_equivariant (A := A) e.symm U a₀
    exact ⟨X', y', hX, by linarith, hc⟩

private theorem sub_additive_bound_intro {S : A.M.Sub ι} {α s : ℝ} {U : μ → A.M.Sub Unit} {a : μ → ℝ} {X y}
    (hU : ∀ j, U j ∈ A.step_family)
    (hc : A.mordell_weil_lattice_step (ι ⊕ μ) (add_bounded_sub_properties S (matrix_step_filtration_foundations.singletons_iInf U)) (Sum.elim (fun _ => α) a) 0 X y)
    (hs : X ≠ ∞ → s ≤ X.toReal + y - A.weighted_entropy_sum_submodule_elimination_and_entropy U a) : A.sub_additive_bound S α s := by
  let e := Fintype.equivFin μ
  refine ⟨_, U ∘ e.symm, a ∘ e.symm, X, y, fun _ => hU _, hc.equiv_reindex ((Equiv.refl ι).sumCongr e)
    (by rw [submodule_reindex_membership.comap_sum_congr, submodule_reindex_membership.map_equiv_refl, submodule_reindex_membership.map_equiv_pi]) (by simp), ?_⟩
  rw [weighted_sum_equivariant]
  exact (em (X = ∞)).imp_right hs

theorem bounded_exists {S : A.M.Sub ι} (h : A.sub_module_closure_inductive S) : ∃ B, A.bounded_extension_property_submodule_elimination_and_entropy S B :=
  (implies_submodule_elimination_and_entropy h).imp fun _ => bounded_iff_bounded_alt.2

theorem bounded_extension_property_submodule_elimination_and_entropy.le {S : A.M.Sub ι} {B : ℝ} (h : A.bounded_extension_property_submodule_elimination_and_entropy S B) (n : ℕ) {s : ℝ}
    (hs : A.sub_additive_bound (nsmul_2 n S) 0 s) : s ≤ n * B := by
  obtain ⟨m, U, a, X, y, hU, hc, hs⟩ := hs
  obtain ⟨hX, hb⟩ := ((bounded_iff_bounded_alt.1 h).nsmul_2 n).bound hU hc
  exact hs.elim (absurd · hX) fun hs => by linarith

theorem matrix_weight_finite_submodule_elimination_and_entropy_3 (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.sub_module_closure_inductive S) : A.total_log_prime_weighted_measure t S ≠ ∞ := by
  classical
  obtain ⟨B, hB⟩ := implies_submodule_elimination_and_entropy h
  obtain ⟨B', hB'⟩ := hB.g_S_bound (g := Matrix.fromRows t 1) fun v w hvw => by
    have := congrArg (· ∘ Sum.inr) hvw
    simp only [Matrix.fromRows_mulVec, Sum.elim_comp_inr] at this
    convert this using 1 <;> exact (Matrix.one_mulVec _).symm
  exact ne_top_of_le_ne_top hB'.ne_infty (matrix_inequality t S)

variable {α s s' : ℝ}
theorem sub_additive_bound.mono {S : A.M.Sub ι} (h : A.sub_additive_bound S α s) (hs : s' ≤ s) :
    A.sub_additive_bound S α s' := by
  obtain ⟨n, U, a, X, y, hU, hc, h⟩ := h
  exact ⟨n, U, a, X, y, hU, hc, h.imp_right hs.trans⟩

theorem sub_additive_bound.equiv_index {S : A.M.Sub ι} (h : A.sub_additive_bound S α s) (e : ι ≃ κ) :
    A.sub_additive_bound (equiv_index e S) α s := by
  obtain ⟨n, U, a, X, y, hU, hc, h⟩ := h
  exact ⟨n, U, a, X, y, hU, hc.equiv_reindex (e.sumCongr (Equiv.refl _))
    (by rw [submodule_reindex_membership.comap_sum_congr, submodule_reindex_membership.map_equiv_refl]) (by simp), h⟩

theorem sub_additive_bound.sub_additive_bound_linear (S : A.M.Sub ι) (α : ℝ) : A.sub_additive_bound S α (α * finite_strict_complete_distance.is_pow_of_succ S) := by
  obtain ⟨X, hc⟩ := mordell_weil_lattice_step.sub_additive_bound_linear S α
  refine ⟨0, Fin.elim0, Fin.elim0, X, _, fun j => j.elim0, hc.equiv_reindex
    (Equiv.sumEmpty ι (Fin 0)).symm (submodule_reindex_membership.map_equiv_symm_inv submodule_reindex_membership.map_equiv_sum_empty) fun _ => rfl, .inr ?_⟩
  rw [empty_zero_submodule_elimination_and_entropy]
  linarith [ENNReal.toReal_nonneg (a := X)]

theorem sub_additive_bound.box_extend {S : A.M.Sub (ι ⊕ κ)} (h' : A.sub_additive_bound (flat S) α s')
    (h : A.sub_additive_bound (submodule_map_sum_elim_zero S) α s) :
    A.sub_additive_bound S α (s + s' + (A.total_log_prime_weighted_measure (left_inclusion_matrix ι κ) S).toReal) := by
  obtain ⟨n, U, a, X, y, hU, hc, hs⟩ := h
  obtain ⟨n', U', a', X', y', hU', hc', hs'⟩ := h'
  obtain ⟨X'', hX, h_constant_bound_2⟩ := mordell_weil_lattice_step.flat_combine_exists_bound hc' hc
  rw [← submodule_reindex_membership.pi_sum_elim_submodule_reindex_membership, Sum.elim_lam_const_lam_const] at h_constant_bound_2
  refine sub_additive_bound_intro (U := Sum.elim U U') (a := Sum.elim a a') (Sum.forall.2 ⟨hU, hU'⟩) h_constant_bound_2
    fun hfin => ?_
  obtain ⟨h12, h0⟩ := ENNReal.add_ne_top.1 (ne_top_of_le_ne_top hfin hX)
  obtain ⟨h1, h2⟩ := ENNReal.add_ne_top.1 h12
  have := ENNReal.toReal_mono hfin hX
  rw [ENNReal.toReal_add h12 h0, ENNReal.toReal_add h1 h2] at this
  rw [additive_submodule_elimination_and_entropy]
  linarith [hs.resolve_left h0, hs'.resolve_left h1]

theorem sub_additive_bound.matrix_row_entry {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι}
    {β : ℝ} (hab : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ α - β)
    (h : A.sub_additive_bound (g_S_bound g S) β s) :
    A.sub_additive_bound S α (s + (A.total_log_prime_weighted_measure g S).toReal - row_support_log_sum g) := by
  obtain ⟨n, U, a, X, y, hU, hc, hs⟩ := h
  obtain ⟨X', y', hX, hy, hc'⟩ := mordell_weil_lattice_step.matrix_row_entry (a := fun _ => α) (b := fun _ => β) hg hab hc
  refine sub_additive_bound_intro (U := Sum.elim (fun _ : κ => ⊥) U) (a := Sum.elim (fun _ => β) a)
    (Sum.forall.2 ⟨fun _ => A.bot_in, hU⟩) (hc'.equiv_reindex (Equiv.sumAssoc ι κ (Fin n))
      (by rw [submodule_reindex_membership.map_equiv_sum_assoc, submodule_reindex_membership.pi_sum_elim_submodule_reindex_membership, submodule_reindex_membership.pi_bot_x]) (by simp))
    fun hfin => ?_
  obtain ⟨h0, h1⟩ := ENNReal.add_ne_top.1 (ne_top_of_le_ne_top hfin hX)
  have := ENNReal.toReal_mono hfin hX
  rw [ENNReal.toReal_add h0 h1] at this
  rw [additive_submodule_elimination_and_entropy, bot_zero]
  linarith [hs.resolve_left h0]

theorem sub_additive_bound.entropy_dual_neg {S : A.M.Sub ι} {U : μ → A.M.Sub Unit} (hU : ∀ j, U j ∈ A.step_family)
    (h : A.sub_additive_bound (add_bounded_sub_properties S (matrix_step_filtration_foundations.singletons_iInf U)) α s) :
    A.sub_additive_bound S α (s - A.weighted_entropy_sum_submodule_elimination_and_entropy U fun _ => α) := by
  obtain ⟨n, V, a, X, y, hV, hc, hs⟩ := h
  refine sub_additive_bound_intro (U := Sum.elim U V) (a := Sum.elim (fun _ => α) a) (Sum.forall.2 ⟨hU, hV⟩)
    (hc.equiv_reindex (Equiv.sumAssoc ι μ (Fin n)) (by rw [submodule_reindex_membership.map_equiv_sum_assoc, submodule_reindex_membership.pi_sum_elim_submodule_reindex_membership])
      (by simp)) fun hfin => ?_
  rw [additive_submodule_elimination_and_entropy]
  linarith [hs.resolve_left hfin]

end matroid_structure_entropy_decomposition_determinant_3
end entropy_decomposition_determinant
