import Proofs.valuation_transfer_conjugation
import Proofs.bounded_field_degree_2
import Proofs.tower_positive_condition_4
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.general_block_matrix
open Matrix filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.K filtration_structure_module_map_teichmuller_2.A data_bundle_almost_complex_lattice_automorphic MvPolynomial
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound renaming_disjoint_prop structure_main_conditions local_data_structure_local_embedding_approximation_2)
variable {D : data_bundle_almost_complex_lattice_automorphic} {𝒞 : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] {e : p_adic_data_structure D 𝒞 p} {L M N d k : ℕ} {a a' : partition_data e L}
  {P B K : Type} [CommRing P] [CommRing B] {𝓗 : Set (sq_matrix D.n ℚ)} {ι : a.R →+* B} {ι' : a'.R →+* B} {ω : B} {ζ : e.w.V} {c : sq_matrix e.s.N B}
  {α : sq_matrix D.n ℚ} {y : vec_2 D.n ℝ} {E E' : symplectic_change_of_basis e} {κ : sq_matrix D.n (contraction_like_map p)}
section
variable {j : e.W →+* P} {u : a.R → P} {u' : a'.R → P} {G Γ : sq_matrix e.s.N P} (T : structure_main_conditions a a' 𝓗 B ι ι' ω ζ k c)
include T
end
section
variable (j : e.W →+* P) (x : a.R →+* P) (x' : a'.R →+* P) (Γ : sq_matrix e.s.N P)
end
variable {a a' : partition_data e (3 * M)} (countable_mv_polynomial : M.Coprime p) (m : a ∈ e.𝒜 _) (m' : a' ∈ e.𝒜 _)
include countable_mv_polynomial m m'
omit countable_mv_polynomial m m' in
theorem valuation_transfer_property_conclusion : step1_valuation_transfer_property := fun _ _ _ _ => ⟨1, one_pos, fun _ _ _ _ _ _ countable_mv_polynomial _ m _ m' _ _ => ⟨fun _ _ _ => ⟨fun h =>
    let ⟨α, y, _, t⟩ := vanishing_set_closure countable_mv_polynomial m m' False fun f u => h f fun α y ζ ζ' Γ' => u α y ζ ζ' Γ' False.elim; ⟨α, y, t⟩, fun h =>
    let ⟨α, y, v, t⟩ := vanishing_set_closure countable_mv_polynomial m m' True fun f u => h f fun α y ζ ζ' Γ' v => u α y ζ ζ' Γ' fun _ => v; ⟨α, y, v trivial, t⟩⟩,
    integrality_transfer_through_injective_map countable_mv_polynomial m m'⟩⟩
end almost_complex_lattice_automorphic.pade_approximation_main.general_block_matrix
