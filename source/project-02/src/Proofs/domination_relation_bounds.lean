module

public import Proofs.sub_elimination_relation
public import Proofs.submodule_reindex_membership

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace adelic_structure
open submodule_reindex_membership
variable {A : adelic_structure} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

theorem sub_elimination_relation.tsum_sigma_equiv_reindex {S : A.M.Sub ι} {T : A.M.Sub κ} {a : ι → ℝ} {b : κ → ℝ} {X y} (h : A.sub_elimination_relation ι S a 0 X y)
    (e : ι ≃ κ) (hT : adelic_structure.bounded_equiv e S = T) (hb : ∀ i, b (e i) = a i) : A.sub_elimination_relation κ T b 0 X y := by
  have hab : (fun k => a (e.symm k)) = b := funext fun k => by rw [← hb, e.apply_symm_apply]
  have h' := h.bounded_equiv e
  rwa [hT, hab] at h'

theorem sum_sum_monotonicity (S : A.M.Sub (ι ⊕ κ)) (T : A.M.Sub μ) (T' : A.M.Sub ν) :
    A.global_relation_ennreal (left_inclusion_matrix ι κ) S ≤
      A.global_relation_ennreal (left_inclusion_matrix (ι ⊕ μ) (κ ⊕ ν)) (bounded_equiv (Equiv.sumSumSumComm ι κ μ ν) (sub_equiv_congr S (sub_equiv_congr T T'))) := by
  refine ENNReal.tsum_le_tsum fun ℓ => mul_le_mul_right ?_ _
  rw [indicator_sum_sum_sum_blocks, smith_normal_form_submatrix_equiv, smith_normal_form_block_diagonal]
  exact le_self_add

theorem sub_elimination_relation.combined_sub_existence {S : A.M.Sub (ι ⊕ κ)} {T : A.M.Sub μ} {T' : A.M.Sub ν} {a : ι → ℝ} {a' : κ → ℝ}
    {b : μ → ℝ} {b' : ν → ℝ} {X X' y y'} (h' : A.sub_elimination_relation (κ ⊕ ν) (sub_equiv_congr (flat S) T') (Sum.elim a' b') 0 X' y')
    (h : A.sub_elimination_relation (ι ⊕ μ) (sub_equiv_congr (invariant_2 S) T) (Sum.elim a b) 0 X y) :
    ∃ X'', X' + A.global_relation_ennreal (left_inclusion_matrix ι κ) S + X ≤ X'' ∧ A.sub_elimination_relation ((ι ⊕ κ) ⊕ (μ ⊕ ν)) (sub_equiv_congr S (sub_equiv_congr T T'))
      (Sum.elim (Sum.elim a a') (Sum.elim b b')) 0 X'' (y + y') := by
  rw [← flat_comm_sum_sum_sum (V := T)] at h'
  rw [← invariant_commutes_with_sum_sum_sum_reassociation (T' := T')] at h
  obtain ⟨X'', hX, hc⟩ := h'.Box_extend h
  refine ⟨X'', le_trans ?_ hX, ?_⟩
  · gcongr
    exact sum_sum_monotonicity S T T'
  · rw [Sum.elim_zero_zero] at hc
    refine hc.tsum_sigma_equiv_reindex (Equiv.sumSumSumComm ι κ μ ν).symm (equiv_submodule_symm rfl) ?_
    rintro ((i | i) | (i | i)) <;> rfl

variable (A) in
def valuation_basis_data (S : A.M.Sub ι) (a : ι → ℝ) (T : A.M.Sub κ) (b : κ → ℝ) (d : ℝ) : Prop :=
  ∀ (X : ℝ≥0∞) (y : ℝ), A.sub_elimination_relation ι S a 0 X y → ∃ X' y', X ≤ X' ∧ y + d ≤ y' ∧ A.sub_elimination_relation κ T b 0 X' y'

namespace valuation_basis_data
variable {S : A.M.Sub ι} {T : A.M.Sub κ} {V : A.M.Sub μ} {a : ι → ℝ} {b : κ → ℝ} {c : μ → ℝ} {d d' : ℝ}

theorem mono (h : A.valuation_basis_data S a T b d) (hd : d' ≤ d) : A.valuation_basis_data S a T b d' := fun X y hc => by
  obtain ⟨X', y', hX, hy, hc'⟩ := h X y hc
  exact ⟨X', y', hX, by linarith, hc'⟩

theorem trans (h : A.valuation_basis_data S a T b d) (h' : A.valuation_basis_data T b V c d') : A.valuation_basis_data S a V c (d + d') := fun X y hc => by
  obtain ⟨X', y', hX, hy, hc'⟩ := h X y hc
  obtain ⟨X'', y'', hX', hy', h_constant_bound⟩ := h' X' y' hc'
  exact ⟨X'', y'', hX.trans hX', by linarith, h_constant_bound⟩

theorem tsum_sigma_equiv_reindex (e : ι ≃ κ) (hT : bounded_equiv e S = T) (hb : ∀ i, b (e i) = a i) : A.valuation_basis_data S a T b 0 :=
  fun X y hc => ⟨X, y, le_rfl, (add_zero y).le, hc.tsum_sigma_equiv_reindex e hT hb⟩

theorem shift_assoc : A.valuation_basis_data (sub_equiv_congr (sub_equiv_congr S T) V) (Sum.elim (Sum.elim a b) c)
    (sub_equiv_congr S (sub_equiv_congr T V)) (Sum.elim a (Sum.elim b c)) 0 :=
  tsum_sigma_equiv_reindex (Equiv.sumAssoc ι κ μ) subspace_assoc_reindex (by rintro ((i | i) | i) <;> rfl)

theorem assoc_right_domination_relation_algebraic_2 : A.valuation_basis_data (sub_equiv_congr S (sub_equiv_congr T V)) (Sum.elim a (Sum.elim b c))
    (sub_equiv_congr (sub_equiv_congr S T) V) (Sum.elim (Sum.elim a b) c) 0 :=
  tsum_sigma_equiv_reindex (Equiv.sumAssoc ι κ μ).symm (equiv_submodule_symm subspace_assoc_reindex) (by rintro (i | i | i) <;> rfl)

theorem swap : A.valuation_basis_data (sub_equiv_congr S (sub_equiv_congr T V)) (Sum.elim a (Sum.elim b c))
    (sub_equiv_congr T (sub_equiv_congr S V)) (Sum.elim b (Sum.elim a c)) 0 :=
  tsum_sigma_equiv_reindex (sum_rotate_equiv ι κ μ) equiv_submodule_sum_rotate (by rintro (i | i | i) <;> rfl)

theorem left (e : ι ≃ κ) (hT : bounded_equiv e S = T) (hb : ∀ i, b (e i) = a i) :
    A.valuation_basis_data (sub_equiv_congr S V) (Sum.elim a c) (sub_equiv_congr T V) (Sum.elim b c) 0 :=
  tsum_sigma_equiv_reindex (e.sumCongr (Equiv.refl μ)) (by rw [sum_congr_map, hT, equiv_refl_map])
    (by rintro (i | i); exacts [hb i, rfl])

theorem right (e : ι ≃ κ) (hT : bounded_equiv e S = T) (hb : ∀ i, b (e i) = a i) :
    A.valuation_basis_data (sub_equiv_congr V S) (Sum.elim c a) (sub_equiv_congr V T) (Sum.elim c b) 0 :=
  tsum_sigma_equiv_reindex ((Equiv.refl μ).sumCongr e) (by rw [sum_congr_map, hT, equiv_refl_map])
    (by rintro (i | i); exacts [rfl, hb i])

theorem shift (α : ℝ) {a' : ι → ℝ} (hb : ∀ i, a' i = a i + α) :
    A.valuation_basis_data S a S a' (α * finite_strict_complete_distance.neg_log S) := fun X y hc => by
  obtain rfl : a' = fun i => a i + α := funext hb
  exact ⟨X, _, le_rfl, le_rfl, hc.shift α⟩

theorem encoding_to {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec)
    (hab : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ a i - b k) :
    A.valuation_basis_data (sub_equiv_congr (mapped_sub g S) V) (Sum.elim b c) (sub_equiv_congr (sub_equiv_congr S ⊥) V) (Sum.elim (Sum.elim a b) c) (-row_support_log_sum g) :=
  fun X y hc => by
    obtain ⟨X', y', hX, hy, hc'⟩ := hc.encoding_to hg hab
    exact ⟨X', y', le_self_add.trans hX, by linarith, hc'⟩

theorem flat (Q : A.M.Sub (ι ⊕ κ)) : A.valuation_basis_data (sub_equiv_congr (flat Q) V) (Sum.elim 0 c) (sub_equiv_congr Q V) (Sum.elim 0 c) 0 := by
  intro X y hc
  obtain ⟨X₀, h₀⟩ := sub_elimination_relation.constant_coefficient (sub_equiv_congr (invariant_2 Q) (⊥ : A.M.Sub Empty)) 0
  have hz : (fun _ => 0 : ι ⊕ Empty → ℝ) = Sum.elim (0 : ι → ℝ) (0 : Empty → ℝ) := Sum.elim_zero_zero.symm
  rw [hz] at h₀
  obtain ⟨X', hX, hc'⟩ := hc.combined_sub_existence h₀
  refine ⟨X', _, (le_self_add.trans le_self_add).trans hX, by simp, hc'.tsum_sigma_equiv_reindex
    ((Equiv.refl _).sumCongr ((Equiv.sumComm _ _).trans (Equiv.sumEmpty μ Empty))) ?_ ?_⟩
  · rw [sum_congr_map, equiv_refl_map, equiv_trans_map, equiv_submodule_sumComm, map_sum_empty_eq_id]
  · rintro ((i | i) | (i | i))
    exacts [rfl, rfl, i.elim, rfl]

theorem invariant_2 (Q : A.M.Sub (ι ⊕ κ)) : A.valuation_basis_data (sub_equiv_congr (invariant_2 Q) V) (Sum.elim 0 c) (sub_equiv_congr Q V) (Sum.elim 0 c) 0 := by
  intro X y hc
  obtain ⟨X₀, h₀⟩ := sub_elimination_relation.constant_coefficient (sub_equiv_congr (adelic_structure.flat Q) (⊥ : A.M.Sub Empty)) 0
  have hz : (fun _ => 0 : κ ⊕ Empty → ℝ) = Sum.elim (0 : κ → ℝ) (0 : Empty → ℝ) := Sum.elim_zero_zero.symm
  rw [hz] at h₀
  obtain ⟨X', hX, hc'⟩ := h₀.combined_sub_existence hc
  refine ⟨X', _, le_add_self.trans hX, by simp, hc'.tsum_sigma_equiv_reindex
    ((Equiv.refl _).sumCongr (Equiv.sumEmpty μ Empty)) ?_ ?_⟩
  · rw [sum_congr_map, equiv_refl_map, map_sum_empty_eq_id]
  · rintro ((i | i) | (i | i))
    exacts [rfl, rfl, rfl, i.elim]

end valuation_basis_data

theorem additive_submodule_elimination_and_entropy (U : ι → A.M.Sub Unit) (U' : κ → A.M.Sub Unit) (a : ι → ℝ) (a' : κ → ℝ) :
    A.weighted_entropy_sum_submodule_elimination_and_entropy (Sum.elim U U') (Sum.elim a a') = A.weighted_entropy_sum_submodule_elimination_and_entropy U a + A.weighted_entropy_sum_submodule_elimination_and_entropy U' a' := by
  simp [weighted_entropy_sum_submodule_elimination_and_entropy, Fintype.sum_sum_type]

theorem equiv_invariant_submodule_elimination_and_entropy (e : κ ≃ ι) (U : ι → A.M.Sub Unit) (a : ι → ℝ) :
    A.weighted_entropy_sum_submodule_elimination_and_entropy (U ∘ e) (a ∘ e) = A.weighted_entropy_sum_submodule_elimination_and_entropy U a :=
  e.sum_comp fun j => a j * finite_strict_complete_distance.neg_log (U j) + Real.binEntropy (finite_strict_complete_distance.neg_log (U j))

theorem bot_zero (a : ι → ℝ) : A.weighted_entropy_sum_submodule_elimination_and_entropy (fun _ => ⊥) a = 0 := by
  simp [weighted_entropy_sum_submodule_elimination_and_entropy, finite_strict_complete_distance.val_bot_eq_zero_matroid_filtration_valuation]

theorem empty_zero_submodule_elimination_and_entropy [IsEmpty ι] (U : ι → A.M.Sub Unit) (a : ι → ℝ) : A.weighted_entropy_sum_submodule_elimination_and_entropy U a = 0 := by
  simp [weighted_entropy_sum_submodule_elimination_and_entropy]

end adelic_structure
end entropy_decomposition_determinant
