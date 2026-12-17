import Proofs.irreducibility_framework
import Proofs.transcendental_extension
set_option autoImplicit false
set_option linter.style.haveILetI false

open MvPolynomial ideal_saturation_main_theorems.transcendental_preservation_and_derivations in
theorem ideal_saturation_main_theorems.typeclass_chain_implication : auxiliary_data_spectral_sl2_analytic → irreducibility_data → is_universal_admissible → residue_map_valuation_subring → diophantine_approximation_transfer_ideal_saturation_main_theorems → diophantine_to_algebraicity_implication := by
  intro o u jet_galois_equivariance_local specialization_extension_property_valuation_independence_properties up s N n d a b p E _ _ τ δ₀ F a0 index_three _ holds_commutation_under_algebra_map ex_mem_degree_sum R _ _ l S x D pt block_map r ψ rational_point_extension
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic E).injective
  obtain ⟨s₁, iterated_power_tower_bounded_height_finiteness⟩ := specialization_extension_property_valuation_independence_properties E R r ψ block_map rational_point_extension
  refine ⟨s₁ + 4, fun L _ _ _ _ ι power_sum_product_bound w => by_contra fun h => ?_⟩
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic L).injective
  letI : Algebra algebraic_closure_Q_galois_stabilizer_arithmetic R := ((algebraMap E R).comp (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic E)).toAlgebra
  haveI : IsScalarTower algebraic_closure_Q_galois_stabilizer_arithmetic E R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have poly_f := rational_point_extension.1
  obtain ⟨e⟩ : Nonempty (Option (Fin r) ↪ Fin (s₁ + 4) × Fin r) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    nlinarith [Nat.zero_le (s₁ * r)])
  obtain ⟨M, M0, -, hM⟩ := (u.implies_valuation_derivation_transfer_3 algebraic_closure_Q_galois_stabilizer_arithmetic E R pt.frame.fg block_map r ψ rational_point_extension (Fin (s₁ + 4)) L ι power_sum_product_bound).2.2 (by simp) e
  obtain ⟨Ω, _, _, j, hj, t⟩ := image_of_e_as_finset (K := derivation_approximation_framework.Φ algebraic_closure_Q_galois_stabilizer_arithmetic ψ ι) h
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  obtain ⟨g, g_at_base, hg⟩ := matrix_of_D_r_w (algebraMap L Ω) j M0
  obtain ⟨R', _, _, i', j', li, det_valuation⟩ := iterated_power_tower_bounded_height_finiteness L Ω _ ι (algebraMap L Ω) j g (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact (Nat.le_add_right _ 4).trans (Nat.le_mul_of_pos_right _ poly_f)) power_sum_product_bound g_at_base fun z => by
      obtain ⟨c, ν, m, q⟩ := hM z
      exact hg c ν _ (fun a => hj ⟨_, m a⟩) q
  have hom := ((o.logHeight_sum_bound s N d).2 E F holds_commutation_under_algebra_map.additive_map_vanishes_on_closure).1
  have tm : ∀ φ : E →+* Ω, span_2 φ (logHeight_sum_bound d F) = logHeight_sum_bound d (map φ F) := fun φ => by
    obtain ⟨ε, -, hε⟩ := (o.logHeight_sum_bound s N d).1
    refine funext fun β => MvPolynomial.ext _ _ fun α => ?_
    rw [hε, span_2, coeff_map, coeff_map, hε]
  obtain ⟨D1, p1⟩ := up N n d E R _ _ l S x D hom pt Ω R' _ i' block_map li
  obtain ⟨D2, p2⟩ := up N n d E R _ _ l S x D hom pt Ω R' _ j' block_map det_valuation
  rw [tm] at p1 p2
  obtain ⟨δ, hδ⟩ := (o.derivation_axioms_2 L Ω).2.1 1 (fun _ => j (algebraMap E L w)) (algebraicIndependent_unique_type_iff.2 t)
  have commutator_N_d : ∀ (φ : E →+* Ω) α, (derivation_coefficient_map_ideal_saturation_main_theorems (δ 0) (map φ F)).coeff α = δ 0 (φ (F.coeff α)) := fun φ α => by
    obtain ⟨-, -, -, -, -, -, -, -, -, m⟩ := o.matrix_substitution_polynomial s N Ω (map φ F)
    rw [(m L (δ 0)).1, coeff_map]
  obtain ⟨Y, hY⟩ := jet_galois_equivariance_local s N n d a b L Ω R' _ _ l l S S _ _ D1 D2 (δ 0) a0 index_three (((o.h_invariance_props s N n d a b E F).2 Ω _).2 holds_commutation_under_algebra_map)
    (((o.h_invariance_props s N n d a b E F).2 Ω _).2 holds_commutation_under_algebra_map) p1 p2 (MvPolynomial.ext _ _ fun α => (commutator_N_d _ α).trans ((δ 0).map_algebraMap _))
  letI : Algebra E Ω := (j.comp (algebraMap E L)).toAlgebra
  refine one_ne_zero ((hδ 0 0).symm.trans ((Module.forall_dual_apply_eq_zero_iff E _).1 fun f => ?_))
  obtain ⟨D', hD⟩ := alg_indep_elim (k := algebraic_closure_Q_galois_stabilizer_arithmetic) (E := E) (δ 0) (fun c => by
    show δ 0 (j (algebraMap E L (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic E c))) = 0
    rw [← IsScalarTower.algebraMap_apply, show j (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic L c) = algebraMap L Ω (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic L c) from hj ⟨_, (derivation_approximation_framework.Φ algebraic_closure_Q_galois_stabilizer_arithmetic ψ ι).algebraMap_mem c⟩,
      Derivation.map_algebraMap]) f
  have z := ex_mem_degree_sum D' (Y.map f) (MvPolynomial.ext _ _ fun α => by
    obtain ⟨-, -, -, -, -, m1, rho_inv_mul_eq_one, -, -, implication_chain_14⟩ := o.matrix_substitution_polynomial s N E F
    obtain ⟨-, -, -, -, -, -, galois_division_valuation, -⟩ := o.matrix_substitution_polynomial s N Ω (map (j.comp (algebraMap E L)) F)
    have c := commutator_N_d (j.comp (algebraMap E L)) α
    rw [hY, galois_division_valuation Y (fun _ => α) (l, l), (m1 Ω _).2.2.1] at c
    rw [(implication_chain_14 algebraic_closure_Q_galois_stabilizer_arithmetic D').1, rho_inv_mul_eq_one (Y.map f) (fun _ => α) (l, l), hD]
    refine (congrArg f c.symm).trans ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun q _ => map_smul f _ (Y q.1 q.2))
  exact (hD w).symm.trans (by rw [z]; rfl)
