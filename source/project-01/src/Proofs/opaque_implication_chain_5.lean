import Proofs.good_valuation_transfer
import Proofs.algebraic_dependence_matroid
set_option autoImplicit false
open IntermediateField Set
namespace ideal_saturation_main_theorems.B
open root_counting_bound

theorem opaque_implication_chain_7 : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → transfer_of_degree_bound → ramification_height → ratio_bounded_by_infimum := fun o height_data_distance de n K R R' _ _ _ _ _ _ j fg ge hn li => by
  classical
  have : CharZero R' := charZero_of_injective_algebraMap (algebraMap (AlgebraicClosure K) R').injective
  let _ : Algebra K R' := ((algebraMap (AlgebraicClosure K) R').comp (algebraMap K (AlgebraicClosure K))).toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) R' := .of_algebraMap_eq fun _ => rfl
  let j' : R →ₐ[K] R' := ⟨j, li.1⟩
  have hn' := li.2.2.trans hn
  have ex : ∃ q, ∃ τ : Fin q → AlgebraicClosure K, generates_over_adjoin_tower n R' τ := by
    obtain ⟨s, hs⟩ := fg
    obtain ⟨m, g, e⟩ := s.finite_toSet.fin_embedding
    obtain ⟨q, τ, η, h⟩ := sup_exponential_weight hn' (j ∘ g)
    refine ⟨q, τ, m, j ∘ g, η, top_unique (li.2.1.ge.trans (adjoin_le_iff.2 (range_subset_iff.2 fun r => ?_))), h⟩
    refine (adjoin_le_iff (T := ((adjoin (AlgebraicClosure K) (range (j ∘ g))).restrictScalars K).comap j')).2 (fun u m => ?_) (hs.ge (mem_top (x := r)))
    obtain ⟨l, rfl⟩ := e.ge m
    exact subset_adjoin (AlgebraicClosure K) _ ⟨l, rfl⟩
  obtain ⟨t, ht⟩ := Nat.find_spec ex
  have le : min_transcendence_degree_bound n (Nat.find ex) (AlgebraicClosure K) R' := fun q τ h => Nat.find_min' ex ⟨τ, h⟩
  have := algebraic_closure_subfield_is_alg_closed (S := range t)
  obtain ⟨R₀, _, _, j₀, f₀, l₀, -⟩ := de n _ (subfield_gen (range t)) _ R' (fun a => ⟨t a, member_is_algebraic ⟨a, rfl⟩⟩) hn' ht
  obtain ⟨d1, d2⟩ := height_data_distance (subfield_gen (range t)) _ R₀ R' j₀ f₀ l₀ n (Nat.find ex)
  obtain ⟨m, w, η, top, al⟩ := ht
  obtain ⟨q, qp, τ, i, h⟩ := implies_4 (K := K) t fun s a => by
    obtain ⟨α, a1, a2⟩ := (o.to_function.1 K _ R' R j' fg ge li.2).2.2 _ R' j' s li.2
    have mp : ∀ y, α y ∈ adjoin (AlgebraicClosure K) (range (α ∘ w)) := fun y => by
      induction top.ge (mem_top (x := y)) using adjoin_induction with
      | mem _ m =>
        obtain ⟨l, rfl⟩ := m
        exact subset_adjoin _ _ ⟨l, rfl⟩
      | algebraMap c =>
        rw [a2]
        exact IntermediateField.algebraMap_mem _ _
      | add _ _ _ _ p q =>
        rw [map_add]
        exact add_mem p q
      | mul _ _ _ _ p q =>
        rw [map_mul]
        exact mul_mem p q
      | inv _ _ p =>
        rw [map_inv₀]
        exact inv_mem p
    refine algebraic_over_closure_implies_dependent (d2 (s ∘ t) (d1.2 le) ⟨m, α ∘ w, α ∘ η, top_unique (li.2.1.ge.trans (adjoin_le_iff.2
      (range_subset_iff.2 fun r => ?_))), fun l => (algebraic_preserved_under_ring_hom_algebraic_dependence_matroid_closure α.toRingHom (al l)).trans ?_⟩ a)
    · have := mp (j' r)
      rwa [a1] at this
    · rintro _ ⟨_, ⟨b, rfl⟩ | ⟨b, rfl⟩, rfl⟩
      exacts [member_is_algebraic (.inl ⟨b, (a2 _).symm⟩), member_is_algebraic (.inr ⟨b, rfl⟩)]
  refine ⟨q, τ, i, ⟨m, w, η, top, fun l => vanishing_ideal_cone_geometry.trans (al l) ?_⟩, fun r u d => qp.trans (le r u d)⟩
  rintro _ (⟨b, rfl⟩ | y)
  · refine (algebraic_preserved_under_ring_hom_algebraic_dependence_matroid_closure (algebraMap (AlgebraicClosure K) R') (h b)).trans ?_
    rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
    exact member_is_algebraic (.inl ⟨c, rfl⟩)
  · exact member_is_algebraic (.inr y)

end ideal_saturation_main_theorems.B
