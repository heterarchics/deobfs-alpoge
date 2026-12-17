import Proofs.schanuel_main_implications

noncomputable section

namespace bounded_height_framework.schanuel_main

open bounded_height_framework.height_valuation_transfer

namespace wronskian_expansion_rules

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem chain_property {n : ℕ} {D' : Fin n → Derivation L K K} {z : Fin n → K} (h : lattice_pairing_integer_def D' z)
    (E : Derivation L K K) (w : K) : E w = ∑ l, D' l w * E (z l) := by
  have := congrArg E.liftKaehlerDifferential (h.2 w)
  simpa [map_sum, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul] using this

theorem wedge_product_as_determinant {n : ℕ} {D' : Fin n → Derivation L K K} {z : Fin n → K} (h : lattice_pairing_integer_def D' z)
    (D : Fin n → Derivation L K K) (v : Fin n → K) : reindexed_matrix_det D v = reindexed_matrix_det D z * reindexed_matrix_det D' v := by
  unfold reindexed_matrix_det
  rw [← Matrix.det_mul]
  congr 1
  ext a i
  simp only [Matrix.of_apply, Matrix.mul_apply]
  rw [chain_property h (D a) (v i)]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

theorem wronskian_cons_identity {p : ℕ} (D : Fin (p + 1) → Derivation L K K) (r : K) (y : Fin p → K) :
    reindexed_matrix_det D (Fin.cons r y) =
      ∑ k : Fin (p + 1), (-1) ^ (k : ℕ) * D k r * reindexed_matrix_det (D ∘ k.succAbove) y := by
  unfold reindexed_matrix_det
  rw [Matrix.det_succ_column_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 2

theorem wronskian_linear_comb_expansion {p t : ℕ} (D : Fin (p + 1) → Derivation L K K) (c : Fin t → K)
    (y : Fin t → Fin p → K) (r : K) :
    wedge_with_extra_derivation D c y r = ∑ k : Fin (p + 1),
      (-1) ^ (k : ℕ) * D k r * ∑ a, c a * reindexed_matrix_det (D ∘ k.succAbove) (y a) := by
  unfold wedge_with_extra_derivation
  simp_rw [wronskian_cons_identity, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => by ring

end wronskian_expansion_rules

theorem wronskian_expansion_rules : wedge_well_defined_implies_leibniz_rule := by
  intro h_eval_eq_15 L K _ _ _ _ p t D c y r
  refine ⟨fun t' c' y' hf => ?_, fun D' z hD => ⟨?_, ?_, ?_⟩⟩
  · rw [bounded_height_framework.schanuel_main.wronskian_expansion_rules.wronskian_linear_comb_expansion, bounded_height_framework.schanuel_main.wronskian_expansion_rules.wronskian_linear_comb_expansion]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [((h_eval_eq_15 L K p).2 t t' c y c' y').1 hf (D ∘ k.succAbove)]
  · have hz : ∀ l, wedge_with_extra_derivation D' c y (z l) =
        (-1) ^ (l : ℕ) * ∑ a, c a * reindexed_matrix_det (D' ∘ l.succAbove) (y a) := by
      intro l
      rw [bounded_height_framework.schanuel_main.wronskian_expansion_rules.wronskian_linear_comb_expansion, Finset.sum_eq_single l]
      · simp [hD.1 l l]
      · intro k _ hk
        simp [hD.1 k l, hk]
      · intro h; exact absurd (Finset.mem_univ l) h
    rw [bounded_height_framework.schanuel_main.wronskian_expansion_rules.wronskian_linear_comb_expansion]
    simp_rw [hz]
    exact Finset.sum_congr rfl fun l _ => by ring
  · unfold wedge_with_extra_derivation
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [bounded_height_framework.schanuel_main.wronskian_expansion_rules.wedge_product_as_determinant hD D (Fin.cons r (y a))]
    ring
  · unfold evaluated_atom
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [bounded_height_framework.schanuel_main.wronskian_expansion_rules.wedge_product_as_determinant hD D (Fin.cons (c a) (y a))]

end bounded_height_framework.schanuel_main
