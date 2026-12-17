import Proofs.p_adic_l_function_data
import Proofs.p_adic_galois_automorphism

set_option autoImplicit false
namespace almost_complex_lattice_automorphic.is_axiomatic_p_adic_lfun.general_block_matrix
open almost_complex_lattice_automorphic.number_theoretic_transfer

theorem tau_difference_formula : nonarchimedean_approximation := fun _ ν K b r hp le_add_dup lt hK iso hb r1 => local_ring_discriminant.tau_difference_formula ν K b r hp le_add_dup lt hK iso hb r1
theorem unit_p_adic_valuation_lt_one {p : ℕ} [Fact p.Prime] (u : p_adic_galois_framework.p_adic_field_data p) : u.v.ν p < 1 :=
  u.v.hp.2.trans_lt (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 u.v.hp.1.one_lt))
theorem p_adic_main_theorem : torus_fourier_theta_series := fun p _ u => by
  obtain ⟨g1, g2, eta2_over_eta3_cubed⟩ := local_ring_discriminant.p_adic_main_theorem u.v.ν u.K u.W u.v.le_add_dup (unit_p_adic_valuation_lt_one u) u.hW u.exists_compl_x
    (fun a ha h => (u.div_p_in_V.1 a ha h).trans_eq u.v.hp.2.symm) u.den
  have g : ∀ σ : p_adic_galois_framework.fixed_weight_structure, (∀ a ∈ u.K, σ a = a) → ∃ τ ∈ u.G ∅, ∀ a, IsAlgebraic u.K a → τ a = σ a := fun σ h =>
    (g1 σ h).imp fun τ t => ⟨⟨t.1, fun a ha => (t.2 a (isAlgebraic_algebraMap (⟨a, ha⟩ : u.K))).trans (h a ha),
      fun _ e => (Finset.notMem_empty _ e).elim⟩, t.2⟩
  refine ⟨g, fun z => ?_, eta2_over_eta3_cubed⟩
  obtain ⟨σ, s1, s2⟩ := g2 z
  exact (g σ s1).imp fun τ t => ⟨t.1, fun i ζ e => (t.2 ζ (s2 i ζ e).1).trans (s2 i ζ e).2⟩

end almost_complex_lattice_automorphic.is_axiomatic_p_adic_lfun.general_block_matrix
