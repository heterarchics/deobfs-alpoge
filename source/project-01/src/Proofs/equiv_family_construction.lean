import Proofs.matrix_lattice_reduction
import Proofs.state_type_cardinality

namespace bounded_height_framework_2.witt_vector_valuation_filtration
open Fintype (card)

namespace covering_family_exists

private def index_indicator {s r W : ℕ} (c : state_type_cardinality.state_type_state_type_cardinality s r W) :
    Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r) :=
  fun j => (c.2.2.2.2 j).trans finSumFinEquiv.symm

private theorem equiv_family_existence {s r W : ℕ} (κ : monomial_kind (Fin s ⊕ Fin r)) (hκ : κ.monomial_kind_bounded W)
    (τ : Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)) :
    ∃ c : state_type_cardinality.state_type_state_type_cardinality s r W, c.extract_sum_type_data = κ ∧ index_indicator c = τ := by
  obtain ⟨hb, h0, h1⟩ := hκ
  have hlt : ∀ l, (κ.e l + W).toNat < 2 * W + 1 := fun l => by
    have := hb l
    omega
  refine ⟨(κ.kind, κ.real, fun l => ⟨(κ.e l + W).toNat, hlt l⟩, κ.i₀,
    fun j => (τ j).trans finSumFinEquiv), ?_, ?_⟩
  · have exp_nilpotent_intertiner : state_type_cardinality.state_type_state_type_cardinality.fin_to_finsupp_degree_vector
        ((κ.kind, κ.real, fun l => ⟨(κ.e l + W).toNat, hlt l⟩, κ.i₀,
          fun j => (τ j).trans finSumFinEquiv) : state_type_cardinality.state_type_state_type_cardinality s r W) = κ.e := by
      funext l
      simp only [state_type_cardinality.state_type_state_type_cardinality.fin_to_finsupp_degree_vector]
      split_ifs with hk
      · rw [h0 hk]
        rfl
      · have := hb l
        show (((κ.e l + W).toNat : ℕ) : ℤ) - W = κ.e l
        omega
    obtain ⟨k, b, e, i⟩ := κ
    simp only [state_type_cardinality.state_type_state_type_cardinality.extract_sum_type_data, state_type_cardinality.state_type_state_type_cardinality.kind, exp_nilpotent_intertiner]
    congr 1
    simp only at h1 ⊢
    split_ifs with h
    · exact absurd h.2 (h1 h.1)
    · rfl
  · funext j
    ext x
    simp [index_indicator]

end covering_family_exists

theorem equiv_family_construction : covering_family_exists := by
  intro s r K W hs hK hW
  refine ⟨state_type_cardinality.state_type_state_type_cardinality s r W, inferInstance, state_type_cardinality.state_type_state_type_cardinality.extract_sum_type_data,
    covering_family_exists.index_indicator, state_type_cardinality.cardinality_upper_bound_state_type_cardinality hs hK hW,
    state_type_cardinality.state_type_state_type_cardinality.extracted_data_satisfies_predicate, fun κ hκ τ => ?_⟩
  obtain ⟨c, hc, hτ⟩ := covering_family_exists.equiv_family_existence κ hκ τ
  exact ⟨c, hc, hτ⟩

end bounded_height_framework_2.witt_vector_valuation_filtration
