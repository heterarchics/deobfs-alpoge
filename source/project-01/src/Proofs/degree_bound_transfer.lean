import Proofs.good_valuation_transfer
import Proofs.algebraic_subring_closure
import Proofs.transcendental_extension
set_option autoImplicit false

open Set
namespace ideal_saturation_main_theorems.B
open ring_hom_row_transfer transcendental_preservation_and_derivations

theorem term_ginvnb : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → transfer_of_degree_bound → transfer_to_algebraically_closed := by
  intro o height_data_distance n p E Ω R R' _ _ _ _ _ _ _ _ _ _ j₀ τ _ tb block_map hn l₀ le r ψ rational_point_extension
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic E).injective
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap E Ω).injective
  have : CharZero R := charZero_of_injective_algebraMap (algebraMap E R).injective
  obtain ⟨m, w₀, hw⟩ : ∃ (m : ℕ) (w : Fin m → R), IntermediateField.adjoin E (range w) = ⊤ := by
    obtain ⟨m, g, e⟩ := ((finite_range fun u : Fin r × Fin r => ψ u.1 / ψ u.2).subset (t := {a | ∃ i i', a = ψ i / ψ i'})
      fun _ ⟨i, i', h⟩ => ⟨(i, i'), h.symm⟩).fin_embedding
    exact ⟨m, g, by rw [e]; exact rational_point_extension.2.2⟩
  have fg : derivation_approximation_framework.field_extension_finitely_generated E R := by rw [derivation_approximation_framework.field_extension_finitely_generated, ← hw]; exact IntermediateField.fg_adjoin_of_finite (finite_range _)
  have fg' : derivation_approximation_framework.field_extension_finitely_generated Ω R' := by rw [derivation_approximation_framework.field_extension_finitely_generated, ← top l₀.1 l₀.2.1 hw]; exact IntermediateField.fg_adjoin_of_finite (finite_range _)
  obtain ⟨η, hη⟩ : ∃ η : Fin n → R, IsTranscendenceBasis E η := by
    obtain ⟨ι, t, b⟩ := exists_isTranscendenceBasis' E R
    obtain ⟨e⟩ := Cardinal.mk_eq_nat_iff.1 (b.cardinalMk_eq_trdeg.trans hn)
    exact ⟨_, b.comp_equiv e.symm⟩
  obtain ⟨s₁, iterated_power_tower_bounded_height_finiteness⟩ := o.specialization_extension_property_valuation_independence_properties E R r ψ block_map rational_point_extension
  refine ⟨s₁ + 4, fun L _ _ _ _ ι power_sum_product_bound w => by_contra fun h => ?_⟩
  let _ : Algebra algebraic_closure_Q_galois_stabilizer_arithmetic R := ((algebraMap E R).comp (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic E)).toAlgebra
  have : IsScalarTower algebraic_closure_Q_galois_stabilizer_arithmetic E R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have poly_f := rational_point_extension.1
  obtain ⟨e⟩ : Nonempty (Option (Fin r) ↪ Fin (s₁ + 4) × Fin r) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    nlinarith [Nat.zero_le (s₁ * r)])
  obtain ⟨M, M0, -, hM⟩ := (o.implies_valuation_derivation_transfer_3 algebraic_closure_Q_galois_stabilizer_arithmetic E R fg block_map r ψ rational_point_extension (Fin (s₁ + 4)) L ι power_sum_product_bound).2.2 (by simp) e
  obtain ⟨F, _, _, _, j, hj, t⟩ : ∃ (F : Type) (_ : Field F) (_ : IsAlgClosed F) (_ : Algebra L F) (j : L →+* F),
      (∀ c ∈ derivation_approximation_framework.Φ algebraic_closure_Q_galois_stabilizer_arithmetic ψ ι, j c = algebraMap L F c) ∧ Transcendental L (j (algebraMap E L w)) := by
    obtain ⟨F, _, _, j, hj, t⟩ := image_of_e_as_finset (K := derivation_approximation_framework.Φ algebraic_closure_Q_galois_stabilizer_arithmetic ψ ι) h
    exact ⟨AlgebraicClosure F, inferInstance, inferInstance, inferInstance, (algebraMap F _).comp j, fun c a =>
      (congrArg (algebraMap F _) (hj ⟨c, a⟩)).trans (IsScalarTower.algebraMap_apply L F _ c).symm,
      (transcendental_algebraMap_iff (algebraMap F (AlgebraicClosure F)).injective).2 t⟩
  obtain ⟨g, g_at_base, hg⟩ := matrix_of_D_r_w (algebraMap L F) j M0
  obtain ⟨T, _, _, i', j', li, det_valuation⟩ := iterated_power_tower_bounded_height_finiteness L F _ ι (algebraMap L F) j g (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact (Nat.le_add_right _ 4).trans (Nat.le_mul_of_pos_right _ poly_f)) power_sum_product_bound g_at_base fun z => by
      obtain ⟨c, ν, m, q⟩ := hM z
      exact hg c ν _ (fun a => hj _ (m a)) q
  let _ : Algebra E F := ((algebraMap L F).comp (algebraMap E L)).toAlgebra
  have : IsScalarTower E L F := .of_algebraMap_eq fun _ => rfl
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap E F).injective
  have : CharZero T := charZero_of_injective_algebraMap (algebraMap F T).injective
  let _ : Algebra E T := ((algebraMap F T).comp (algebraMap E F)).toAlgebra
  have : IsScalarTower E F T := .of_algebraMap_eq fun _ => rfl
  let _ : Algebra E R' := ((algebraMap Ω R').comp (algebraMap E Ω)).toAlgebra
  have : IsScalarTower E Ω R' := .of_algebraMap_eq fun _ => rfl
  obtain ⟨s⟩ : Nonempty (Ω →ₐ[E] F) := ⟨IsAlgClosed.lift⟩
  obtain ⟨α, a1, a2⟩ := (o.to_function.1 E Ω R' R ⟨j₀, l₀.1⟩ fg block_map l₀.2).2.2 F T ⟨i', li.1⟩ s li.2
  let _ : Algebra Ω F := s.toRingHom.toAlgebra
  have : IsScalarTower E Ω F := .of_algebraMap_eq fun c => (s.commutes c).symm
  have k := (height_data_distance Ω F R' T α.toRingHom fg' ⟨a2, top_unique (li.2.1.ge.trans (IntermediateField.adjoin.mono _ _ _
    (range_subset_iff.2 fun a => ⟨j₀ a, a1 a⟩))), li.2.2.trans l₀.2.2.symm⟩ n p).2 (j.comp (algebraMap E L) ∘ τ) le
    ⟨m, j' ∘ w₀, j' ∘ η, top det_valuation.1 det_valuation.2.1 hw, fun l => (algebraic_preserved_under_ring_hom_algebraic_dependence_matroid_closure j' (algebraic_over_adjoin_basis_union hη (w₀ l))).trans (by
      rintro _ ⟨_, ⟨c, rfl⟩ | ⟨b, rfl⟩, rfl⟩
      · refine (algebraic_preserved_under_ring_hom_algebraic_dependence_matroid_closure (j'.comp (algebraMap E R)) (algebraic_over_trans_basis tb c)).trans ?_
        rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
        exact member_is_algebraic (.inl ⟨a, (det_valuation.1 _).symm⟩)
      · exact member_is_algebraic (.inr ⟨b, rfl⟩))⟩
  refine t (algebraic_over_range_iff.1 ((algebraic_preserved_under_ring_hom_algebraic_dependence_matroid_closure (j.comp (algebraMap E L)) (algebraic_over_trans_basis tb w)).trans ?_))
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  exact algebraic_over_range_iff.2 (((k a).restrictScalars E).tower_top L)

end ideal_saturation_main_theorems.B
