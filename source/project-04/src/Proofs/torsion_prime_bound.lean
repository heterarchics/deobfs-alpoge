module
public import Proofs.height_one_valuation_2
public import Proofs.galois_torsion_lift
public import Proofs.galois_descent_valuation
public import Proofs.prime_bound_valuation_log
public import Proofs.prime_ideal_valuation

@[expose] public section

namespace valuation_height_bounds_4

open IsDedekindDomain NumberField WeierstrassCurve Module

theorem theorem_from_to (h_equivariant_perm : p_torsion_product_number_field_valuation_height_bounds_5_3) : prime_bound_from_scalar_weil_pairing := by
  intro F _ _ W p v hΔ hp h_selector_def hj eval2_homogeneous_scaling_compatible_embedding_lifting
  have hd : 1 ≤ finrank ℚ F := Module.finrank_pos
  rcases lt_or_ge p 5 with p_ge_five | p_ge_five
  · omega
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨e, he, hs⟩ := eval2_homogeneous_scaling_compatible_embedding_lifting
  obtain ⟨ρ, hρ, hsum⟩ := weierstrass_torsion_height_sum h_equivariant_perm W p hΔ (by omega) e he hs
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F (AlgebraicClosure F) W.Δ)
    (by norm_num : 0 < 12)
  obtain ⟨L, _, _, _, _, ι, h_basis_ext_3, eL, h_obtained_7, height_invariance_under_field_embedding, h_cast_ne_zero, hsL⟩ :=
    galois_torsion_lift F W p e he.1 hs u
  have hinj : Function.Injective ι := ι.toRingHom.injective
  have m_log_q_le_k : h_basis_ext_3 ^ 12 = algebraMap F L W.Δ := by
    apply hinj
    rw [map_pow, h_obtained_7, hu, AlgHom.commutes]
  have h_rho_3 : ∀ c, algebraMap F L (ρ c) = division_polynomial_product (W.baseChange L) p (eL (zmod_pair_selector p c)) := by
    intro c
    apply hinj
    rw [AlgHom.commutes, hρ c, ← height_invariance_under_field_embedding, weierstrass_point_map_commutes_valuation_height_bounds_5_3 F L (AlgebraicClosure F) W ι p]
  obtain ⟨P, W', e', hD⟩ :=
    galois_descent_p_torsion W hΔ p p_ge_five v h_selector_def hj h_basis_ext_3 m_log_q_le_k eL h_cast_ne_zero hsL ρ h_rho_3 (hsum v)
  have h_sq_le_pow4 := prime_bound_24v_plus1 hD
  have add_order_eq_n := (valuation_at_prime_bounded v hp h_selector_def).2
  have : (p : ℤ) ≤ 144 * (finrank ℚ F : ℤ) + 1 := by omega
  exact_mod_cast this

end valuation_height_bounds_4
