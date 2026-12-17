import Proofs.cone_decomposition_fundamental
import Proofs.cone_system_products

open MvPolynomial

namespace bounded_height_framework.height_bound_conjectures_2.Cone

variable {L M : Type} [Field L] [Field M]

private lemma ring_hom_commutes_with_aeval_adic_valuation_main_theorems {σ : Type} (ρ : L →+* M) (x : σ → L) (P : MvPolynomial σ ℤ) :
    ρ (aeval x P) = aeval (ρ ∘ x) P := by
  exact comp_aeval_apply x ρ.toIntAlgHom P

private lemma valuation_le_iff_ratio_in_subring (O : ValuationSubring M) (a b : M) :
    O.valuation a ≤ O.valuation b ↔ (b = 0 ∧ a = 0) ∨ (b ≠ 0 ∧ a / b ∈ O) := by
  by_cases hb : b = 0
  · subst hb
    simp
  · have hvb : 0 < O.valuation b := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hb)
    rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ hvb]
    simp [hb]

private lemma comap_valuation_le_iff_cone_fundamental_theory (ρ : L →+* M) (O : ValuationSubring M) (a b : L) :
    (O.comap ρ).valuation a ≤ (O.comap ρ).valuation b ↔ O.valuation (ρ a) ≤ O.valuation (ρ b) := by
  rw [valuation_le_iff_ratio_in_subring, valuation_le_iff_ratio_in_subring, ValuationSubring.mem_comap, map_div₀]
  simp only [map_eq_zero, ne_eq]

private lemma comap_valuation_unit_iff (ρ : L →+* M) (O : ValuationSubring M) (a : L) :
    (O.comap ρ).valuation a = 1 ↔ O.valuation (ρ a) = 1 := by
  rw [← map_one (O.comap ρ).valuation, ← map_one O.valuation, ← map_one ρ, le_antisymm_iff, le_antisymm_iff,
    comap_valuation_le_iff_cone_fundamental_theory, comap_valuation_le_iff_cone_fundamental_theory]

namespace System

variable (Q : System)

private lemma system_satisfied_under_ring_hom (ρ : L →+* M) (x : Fin Q.N → L) : Q.is_cone_point (ρ ∘ x) ↔ Q.is_cone_point x := by
  simp only [is_cone_point, ← ring_hom_commutes_with_aeval_adic_valuation_main_theorems, map_eq_zero_iff ρ ρ.injective, ne_eq]

private lemma cone_system_map_member (ρ : L →+* M) (x : Fin Q.N → L) {z : Fin Q.r × (Fin Q.N → L)} (hz : z ∈ Q.triple_from_pair x) :
    (z.1, ρ ∘ z.2) ∈ Q.triple_from_pair (ρ ∘ x) := by
  obtain ⟨b, hb⟩ := hz
  refine ⟨ρ ∘ b, fun i => ?_⟩
  have h : Sum.elim (ρ ∘ x) (Sum.elim (ρ ∘ z.2) (ρ ∘ b)) = ρ ∘ Sum.elim x (Sum.elim z.2 b) := by
    funext j
    rcases j with j | j | j <;> rfl
  rw [h, ← ring_hom_commutes_with_aeval_adic_valuation_main_theorems, hb i, map_zero]

private lemma cone_system_map_image (ρ : L →+* M) (x : Fin Q.N → L) (hx : Q.bounded_orbit_point x) :
    Q.triple_from_pair (ρ ∘ x) = (fun z : Fin Q.r × (Fin Q.N → L) => (z.1, ρ ∘ z.2)) '' Q.triple_from_pair x := by
  ext z
  constructor
  · intro hz
    obtain ⟨z', hz', rfl⟩ := hx M ρ z hz
    exact ⟨z', hz', rfl⟩
  · rintro ⟨z', hz', rfl⟩
    exact Q.cone_system_map_member ρ x hz'

end System

theorem cone_ring_hom_compatibility_cone_fundamental_theory_3 : cone_ring_hom_compatibility_cone_fundamental_theory_2 := by
  intro Q L M _ _ ρ x
  refine ⟨Q.system_satisfied_under_ring_hom ρ x, fun z hz => Q.cone_system_map_member ρ x hz, fun hx => ?_⟩
  have himage := Q.cone_system_map_image ρ x hx
  have hinj : Function.Injective fun z : Fin Q.r × (Fin Q.N → L) => (z.1, ρ ∘ z.2) := by
    rintro ⟨S, z⟩ ⟨S', z'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    exact Prod.ext rfl (funext fun p => ρ.injective (congrFun h p))
  refine ⟨?_, ?_, fun O => ⟨fun a => ?_, ?_⟩⟩
  · intro L' _ ρ' z hz
    obtain ⟨z', hz', rfl⟩ := hx L' (ρ'.comp ρ) z hz
    exact ⟨(z'.1, ρ ∘ z'.2), Q.cone_system_map_member ρ x hz', rfl⟩
  · rw [himage, hinj.injOn.encard_image]
  · simp only [System.equiv_structure, himage, Set.forall_mem_image, Function.comp_apply, ← map_zpow₀,
      comap_valuation_le_iff_cone_fundamental_theory]
  · simp only [System.good_function_structure_probabilistic_independence_bounds, himage, Set.exists_mem_image, Function.comp_apply, ← ring_hom_commutes_with_aeval_adic_valuation_main_theorems,
      comap_valuation_unit_iff, ValuationSubring.mem_comap]

end bounded_height_framework.height_bound_conjectures_2.Cone
