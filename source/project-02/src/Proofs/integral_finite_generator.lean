import Proofs.diophantine_approximation_conditions

noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding.integral_closure_valuation_properties
open Polynomial

section
variable {E R₁ R₂ : Type} [Field E] [CommRing R₁] [CommRing R₂] [Algebra R₁ E] [Algebra R₂ E]

def hahn_series_algebra_map_eventual_arithmetic_properties (hinj : Function.Injective (algebraMap R₂ E))
    (h : ∀ a : R₁, ∃ b : R₂, algebraMap R₂ E b = algebraMap R₁ E a) : R₁ →+* R₂ where
  toFun a := (h a).choose
  map_one' := hinj (by rw [(h 1).choose_spec, map_one, map_one])
  map_mul' a b := hinj (((h (a * b)).choose_spec).trans ((map_mul _ a b).trans (by
    rw [map_mul, (h a).choose_spec, (h b).choose_spec])))
  map_zero' := hinj (by rw [(h 0).choose_spec, map_zero, map_zero])
  map_add' a b := hinj (((h (a + b)).choose_spec).trans ((map_add _ a b).trans (by
    rw [map_add, (h a).choose_spec, (h b).choose_spec])))

theorem is_integral_of_le_subring (hinj : Function.Injective (algebraMap R₂ E))
    (h : ∀ a : R₁, ∃ b : R₂, algebraMap R₂ E b = algebraMap R₁ E a) {y : E} (hy : IsIntegral R₁ y) :
    IsIntegral R₂ y := by
  obtain ⟨p, hp, he⟩ := hy
  refine ⟨p.map (hahn_series_algebra_map_eventual_arithmetic_properties hinj h), hp.map _, ?_⟩
  rw [eval₂_map]
  have hc : (algebraMap R₂ E).comp (hahn_series_algebra_map_eventual_arithmetic_properties hinj h) = algebraMap R₁ E :=
    RingHom.ext fun a => (h a).choose_spec
  rw [hc]
  exact he

end

section
variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω]

theorem subring_closure_monotone_in_generators (R : Set Ω) {G G' : List L} (h : ∀ a ∈ G, a ∈ G') :
    Subring.closure ((algebraMap L Ω) '' {a | a ∈ G} ∪ R) ≤
      Subring.closure ((algebraMap L Ω) '' {a | a ∈ G'} ∪ R) :=
  Subring.closure_mono (Set.union_subset_union_left _ (Set.image_mono fun a ha => h a ha))

theorem finite_generator_list_existence (R : Set Ω) {c : Ω} (hc : c ∈ Subring.closure (Set.range (algebraMap L Ω) ∪ R)) :
    ∃ G : List L, c ∈ Subring.closure ((algebraMap L Ω) '' {a | a ∈ G} ∪ R) := by
  induction hc using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨a, rfl⟩ | hx
    · exact ⟨[a], Subring.subset_closure (Or.inl ⟨a, List.mem_singleton_self a, rfl⟩)⟩
    · exact ⟨[], Subring.subset_closure (Or.inr hx)⟩
  | zero => exact ⟨[], Subring.zero_mem _⟩
  | one => exact ⟨[], Subring.one_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨G, hG⟩ := hx
    obtain ⟨G', hG'⟩ := hy
    exact ⟨G ++ G', Subring.add_mem _ (subring_closure_monotone_in_generators R (fun a ha => List.mem_append_left _ ha) hG)
      (subring_closure_monotone_in_generators R (fun a ha => List.mem_append_right _ ha) hG')⟩
  | neg x _ hx =>
    obtain ⟨G, hG⟩ := hx
    exact ⟨G, Subring.neg_mem _ hG⟩
  | mul x y _ _ hx hy =>
    obtain ⟨G, hG⟩ := hx
    obtain ⟨G', hG'⟩ := hy
    exact ⟨G ++ G', Subring.mul_mem _ (subring_closure_monotone_in_generators R (fun a ha => List.mem_append_left _ ha) hG)
      (subring_closure_monotone_in_generators R (fun a ha => List.mem_append_right _ ha) hG')⟩

theorem integral_over_finite_subring_closure (R : Set Ω) {y : Ω}
    (hy : IsIntegral (Subring.closure (Set.range (algebraMap L Ω) ∪ R)) y) :
    ∃ G : List L, IsIntegral (Subring.closure ((algebraMap L Ω) '' {a | a ∈ G} ∪ R)) y := by
  obtain ⟨p, hp, he⟩ := hy
  choose G hG using fun k : ℕ => finite_generator_list_existence R (p.coeff k).2
  refine ⟨(List.range (p.natDegree + 1)).flatMap G, ?_⟩
  have h_deg : ∀ k, (p.map (Subring.closure (Set.range (algebraMap L Ω) ∪ R)).subtype).coeff k ∈
      Subring.closure ((algebraMap L Ω) '' {a | a ∈ (List.range (p.natDegree + 1)).flatMap G} ∪ R) := by
    intro k
    rw [coeff_map]
    by_cases hk : k ≤ p.natDegree
    · exact subring_closure_monotone_in_generators R (fun a ha => List.mem_flatMap.2 ⟨k, List.mem_range.2 (by omega), ha⟩) (hG k)
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
      exact Subring.zero_mem _
  have hsub : (↑(p.map (Subring.closure (Set.range (algebraMap L Ω) ∪ R)).subtype).coeffs : Set Ω) ⊆
      Subring.closure ((algebraMap L Ω) '' {a | a ∈ (List.range (p.natDegree + 1)).flatMap G} ∪ R) := by
    intro c hc
    obtain ⟨k, -, rfl⟩ := mem_coeffs_iff.1 hc
    exact h_deg k
  refine ⟨_, (monic_toSubring _ _ hsub).2 (hp.map _), ?_⟩
  have e1 := congrArg (fun q => q.eval y) (map_toSubring _ _ hsub)
  simp only [eval_map] at e1
  exact e1.trans he

end

end integral_closure_valuation_properties
end bounded_height_framework.algebraic_independence_bounding
