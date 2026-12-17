module
public import Auxiliary.adjusted_weight_filtration
public import Auxiliary.rank_bounded_filtration
public import Auxiliary.finsupp_poly_embedding
public import Auxiliary.nullstellensatz_degree_bound
public import Auxiliary.witt_vector_shift_deriv

@[expose] public section

noncomputable section
namespace valuation_weight_filtration
open MvPolynomial
open scoped Polynomial ENNReal

namespace mv_poly_rename_fin

theorem mv_poly_rename_to_fin {p n D : ℕ} (hp : D < p) {k : Type*} [Field k] {H : MvPolynomial (V n) k}
    (hH : mv_polynomial_weight_bounded (weight_value p) D H) : ∃ H₀ : MvPolynomial (Fin n) k,
      rename (fun i => ((i, 0) : V n)) H₀ = H ∧ H₀.totalDegree ≤ D := by
  have hinj : Function.Injective (fun i : Fin n => ((i, 0) : V n)) := fun a b h => by simpa using h
  obtain ⟨H₀, rfl⟩ := exists_rename_eq_of_vars_subset_range H _ hinj (by
    intro v frame_derivative_formula
    obtain ⟨a, ha, hva⟩ := (mem_vars v).1 frame_derivative_formula
    have h1 := (Finsupp.le_weight_of_ne_zero' (weight_value p) (Finsupp.mem_support_iff.1 hva)).trans (hH a ha)
    refine ⟨v.1, Prod.ext rfl ?_⟩
    by_contra h
    have : p ≤ p ^ v.2 := Nat.le_self_pow (fun h' => h h'.symm) p
    simp only [weight_value] at h1
    omega)
  refine ⟨H₀, rfl, Finset.sup_le fun a ha => ?_⟩
  have := hH (a.mapDomain fun i => ((i, 0) : V n))
    (by rw [mem_support_iff, coeff_rename_mapDomain _ hinj]; exact mem_support_iff.1 ha)
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index_inj hinj] at this
  simpa [weight_value] using this

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k]

end mv_poly_rename_fin
open mv_poly_rename_fin

end valuation_weight_filtration
