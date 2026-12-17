import Proofs.irreducibility_framework
import Proofs.valuation_equivariance
import Proofs.discriminant_decomposition

set_option autoImplicit false

namespace ideal_saturation_main_theorems
open MvPolynomial derivation_frame_existence derivation_approximation_framework derivation_approximation_framework.discriminant_field_independence ideal_saturation_main_theorems.valuation_equivariance

theorem scheme_morphism_section_maps : auxiliary_data_spectral_sl2_analytic → irreducibility_data → valuation_bound_for_adjoin → scalar_tower_divisibility := by
  intro _ u hL E R τ κ' _ _ _ _ _ _ _ _ _ _ t y D lift_to_zmod_p_pow tb G_composition ge gt va q κ w
  have := mv_poly_zero_coeff algebraic_closure_Q_galois_stabilizer_arithmetic E
  obtain ⟨m, hm, c, l, r, b, ψ, bi, hb⟩ := u.single_element E R τ κ' t y D lift_to_zmod_p_pow tb G_composition ge gt
  obtain ⟨s₀, hs⟩ := va r ψ bi
  obtain ⟨B, _, _, j, pj⟩ := u.pow.1 E R G_composition.fg (Fin s₀ × Fin r)
  let _ : Algebra algebraic_closure_Q_galois_stabilizer_arithmetic B := ((algebraMap E B).comp (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic E)).toAlgebra
  have : IsScalarTower algebraic_closure_Q_galois_stabilizer_arithmetic E B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let z : Equiv.Perm (Fin s₀ × Fin r) → B := fun π => single_element ψ (j ∘ π) / single_element ψ j
  obtain ⟨P, n, n0, P0, hP⟩ := hL algebraic_closure_Q_galois_stabilizer_arithmetic B _ _ z (algebraMap E B ∘ Sum.elim b w) fun i => hs B j pj _
  obtain ⟨g, g_at_base, hg⟩ := hb (Fin (c * n + κ * (n * m)) × Fin s₀)
  obtain ⟨L, _, _, ι, p'⟩ := u.pow.1 E R G_composition.fg (Fin (Fintype.card ((Fin (c * n + κ * (n * m)) × Fin s₀) × Fin r)))
  let _ : Algebra algebraic_closure_Q_galois_stabilizer_arithmetic L := ((algebraMap E L).comp (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic E)).toAlgebra
  have : IsScalarTower algebraic_closure_Q_galois_stabilizer_arithmetic E L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨ε⟩ : Nonempty ((Fin (c * n + κ * (n * m)) × Fin s₀) × Fin r ≃ Fin _) := ⟨Fintype.equivFin _⟩
  have h_reindex_indep := reindexing_preserves_independence p' ε
  choose α β hα hα' hβ using F_maps_I_to_I (F := algebraic_closure_Q_galois_stabilizer_arithmetic) u.pow u.implies_valuation_derivation_transfer_3 G_composition.fg ge bi pj h_reindex_indep
  have index_three : single_element ψ (ι ∘ ε) ≠ 0 := (u.implies_valuation_derivation_transfer_3 algebraic_closure_Q_galois_stabilizer_arithmetic E R G_composition.fg ge r ψ bi _ L _ h_reindex_indep).1
  have term_one_x : z 1 = 1 := div_self (u.implies_valuation_derivation_transfer_3 algebraic_closure_Q_galois_stabilizer_arithmetic E R G_composition.fg ge r ψ bi _ B _ pj).1
  refine ⟨_, n * m, L, inferInstance, inferInstance, inferInstance, inferInstance, ι, (g • single_element ψ (ι ∘ ε)) ^ n * ∏ ν, α ν (aeval z P),
    Nat.mul_pos n0 hm, p', mul_ne_zero (pow_ne_zero _ (smul_ne_zero g_at_base index_three)) (Finset.prod_ne_zero_iff.2 fun ν _ =>
      (map_ne_zero_iff _ (α ν).toRingHom.injective).2 P0), fun D' weighted_derivative_combination i O o => ?_⟩
  have ex : ∀ ν, ∃ π, O.valuation (α ν (z π)) = ht ((α ν : B →+* L) ∘ z) O := fun ν => by
    obtain ⟨x, hx, -, e⟩ := height_attained ((α ν : B →+* L) ∘ z) O
    rcases hx with rfl | ⟨π, rfl⟩
    · exact ⟨1, by rw [term_one_x, map_one, e]⟩
    · exact ⟨π, e⟩
  choose π hπ using ex
  obtain ⟨v, ratio_le_sum_cross, le⟩ := algebra_hom_equiv_invariance ε (algebra_hom_equiv_invariance (perm_on_tagged_product π) (hg L _ (reindexing_preserves_independence h_reindex_indep (perm_on_tagged_product π)))) D' weighted_derivative_combination O o
  have e1 : g • single_element ψ ((ι ∘ ε) ∘ perm_on_tagged_product π) = g • single_element ψ (ι ∘ ε) * ∏ ν, α ν (z (π ν)) := by
    rw [prod_card_bound α hα π, smul_mul_assoc, mul_div_cancel₀ _ index_three]
  rw [e1, map_mul, map_prod] at le
  refine ⟨v, ratio_le_sum_cross, ?_⟩
  rw [map_mul, map_mul, map_pow, map_pow, map_pow, map_prod]
  refine last_active_index (H := ht (algebraMap E L ∘ Sum.elim b w) O) (height_pos_derivation_approximation_framework _ _) (log_height_monomial_bound ?_) ?_ (fun ν => ?_) le
  · rintro _ ⟨a, rfl⟩
    exact ⟨.inl a, rfl⟩
  · refine Fin.cases ?_ (fun a => valuation_le_height (algebraMap E L ∘ Sum.elim b w) O (.inr a)) i
    rw [show one_2 w 0 = 1 from rfl, map_one, map_one]
    exact height_one_le_derivation_approximation_framework _ _
  · have := valuation_equivariance.move (α ν : B →+* L) O (hP _ fun a => by
      show α ν (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic B a) ∈ O
      rw [(α ν).commutes]
      exact o.2 a)
    rw [show (α ν : B →+* L) ∘ algebraMap E B ∘ Sum.elim b w = algebraMap E L ∘ Sum.elim b w from _root_.funext fun a => hα' ν _] at this
    rw [hπ]
    exact this

end ideal_saturation_main_theorems
