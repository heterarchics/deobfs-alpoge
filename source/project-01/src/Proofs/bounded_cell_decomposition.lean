import Proofs.valuation_ring_extension_2
import Proofs.transcendental_degree_bounds
import Proofs.ideal_elimination_bound
import Proofs.gr_bner_basis_bound

set_option autoImplicit false
namespace derivation_approximation_framework.transcendental_zariski_degree
open MvPolynomial

theorem bounded_cell_decomposition_holds : derivation_approximation_framework.bounded_cell_decomposition_derivation_approximation_framework := by
  intro k _ _ _ N δ
  obtain ⟨B, hB⟩ := comp (k := k) (ι := Fin N) (bounded_degree_ideal_bounds.ideal_elimination_bound.word_map_in_power bounded_degree_ideal_bounds.noetherian_degree_bound.bounded_gr_bner_basis_alias) δ
  refine ⟨B, ?_⟩
  rintro Z ⟨T, hT, e⟩
  obtain ⟨𝒵, h1, h2, h3⟩ := hB Z fun x hx => e.ge fun A hA => hx A (hT A hA) fun y hy => e.le hy A hA
  refine ⟨𝒵, h1, h2, fun W hW => ⟨⟨⟨{A | ∀ y ∈ W, eval y A = 0}, Set.Subset.antisymm (fun x hx => ⟨h2.le ⟨W, hW, hx⟩, fun A hA => hA x hx⟩)
    fun x hx => (h3 W hW).2 x fun A _ hA => hx.2 A hA⟩, (h3 W hW).1⟩, {A | A.totalDegree ≤ B ∧ ∀ y ∈ W, eval y A = 0}, fun A hA => hA.1,
    Set.Subset.antisymm (fun x hx A hA => hA.2 x hx) fun x hx => (h3 W hW).2 x fun A a b => hx A ⟨a, b⟩⟩⟩

end derivation_approximation_framework.transcendental_zariski_degree
