import Mathlib
import Proofs.hecke_character_lseries
import Proofs.height_one_rh_property

namespace invariant_function_structure
namespace artin_l_function_frobenius



noncomputable section

variable {G : Type} [Group G] [Finite G]

theorem card_characters_eq_card_group (hab : ∀ a b : G, a * b = b * a) :
    ((Set.finite_univ : (Set.univ : Set (G →* ℂˣ)).Finite).toFinset).card = Nat.card G := by
  let _ : CommGroup G := { ‹Group G› with mul_comm := hab }
  rw [← Set.ncard_eq_toFinset_card _ Set.finite_univ, Set.ncard_univ]
  exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G ℂ

open scoped Classical in
theorem sum_trivial_characters_on_subgroup (hab : ∀ a b : G, a * b = b * a) (I : Subgroup G) (g : G) :
    ∑ ψ ∈ (Set.finite_univ : (Set.univ : Set (G →* ℂˣ)).Finite).toFinset,
      (if ∀ x ∈ I, ψ x = 1 then ((ψ g : ℂˣ) : ℂ) else 0) =
    if g ∈ I then ((Nat.card G / Nat.card I : ℕ) : ℂ) else 0 := by
  let _ : CommGroup G := { ‹Group G› with mul_comm := hab }
  set s := (Set.finite_univ : (Set.univ : Set (G →* ℂˣ)).Finite).toFinset with h_s_def
  have hs : ∀ ψ, ψ ∈ s := fun ψ => by simp [s]
  split_ifs with hg
  · have log_height_bound_2 : ∀ ψ ∈ s, (if ∀ x ∈ I, ψ x = 1 then ((ψ g : ℂˣ) : ℂ) else 0) =
        if ∀ x ∈ I, ψ x = 1 then (1 : ℂ) else 0 := by
      intro ψ _
      by_cases h : ∀ x ∈ I, ψ x = 1
      · rw [ite_eq_left h, ite_eq_left h, h g hg, Units.val_one]
      · rw [ite_eq_right h, ite_eq_right h]
    rw [Finset.sum_congr rfl log_height_bound_2, Finset.sum_boole]
    congr 1
    have existence_of_differentiable_determinant_function : Nat.card (MonoidHom.domRestrictHom I ℂˣ).ker = Nat.card (G ⧸ I) :=
      CommGroup.card_domRestrictHom_ker (M := ℂ) I
    have hcard : (s.filter fun ψ => ∀ x ∈ I, ψ x = 1).card =
        Nat.card (MonoidHom.domRestrictHom I ℂˣ).ker := by
      rw [← Nat.card_eq_finsetCard]
      refine Nat.card_congr (Equiv.subtypeEquivRight fun ψ => ?_)
      simp only [Finset.mem_coe, Finset.mem_filter, hs, true_and, MonoidHom.mem_ker]
      constructor
      · intro h
        ext x
        simp [h x x.2]
      · intro h x hx
        have := DFunLike.congr_fun h ⟨x, hx⟩
        simpa using this
    rw [hcard, existence_of_differentiable_determinant_function, I.card_eq_card_quotient_mul_card_subgroup]
    exact (Nat.mul_div_cancel _ Nat.card_pos).symm
  · have hex : ¬ ∀ φ : G →* ℂˣ, (∀ y ∈ I, φ y = 1) → φ g = 1 := by
      rw [CommGroup.forall_monoidHom_apply_eq_one_iff]
      exact hg
    push Not at hex
    obtain ⟨phi_is_nonzero, phi_bound, h_hex_third⟩ := hex
    set f : (G →* ℂˣ) → ℂ := fun ψ => if ∀ x ∈ I, ψ x = 1 then ((ψ g : ℂˣ) : ℂ) else 0 with h_def_f
    have hf : ∀ ψ, f (phi_is_nonzero * ψ) = (phi_is_nonzero g : ℂ) * f ψ := by
      intro ψ
      have hP : (∀ x ∈ I, (phi_is_nonzero * ψ) x = 1) ↔ (∀ x ∈ I, ψ x = 1) := by
        refine forall₂_congr fun x hx => ?_
        simp [phi_bound x hx]
      by_cases h : ∀ x ∈ I, ψ x = 1
      · simp only [f, ite_eq_left (hP.2 h), ite_eq_left h, MonoidHom.mul_apply, Units.val_mul]
      · simp only [f, ite_eq_right (mt hP.1 h), ite_eq_right h, mul_zero]
    have key : (phi_is_nonzero g : ℂ) * ∑ ψ ∈ s, f ψ = ∑ ψ ∈ s, f ψ := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij' (fun ψ => phi_is_nonzero * ψ) (fun ψ => phi_is_nonzero⁻¹ * ψ) (fun ψ _ => hs _)
        (fun ψ _ => hs _) (fun ψ _ => by simp) (fun ψ _ => by simp) (fun ψ _ => (hf ψ).symm)
    have kernel_nonzero : (phi_is_nonzero g : ℂ) ≠ 1 := by
      intro h
      exact h_hex_third (Units.val_eq_one.mp h)
    have h2 : ((phi_is_nonzero g : ℂ) - 1) * ∑ ψ ∈ s, f ψ = 0 := by
      rw [sub_mul, key, one_mul, sub_self]
    exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr kernel_nonzero)

end

end artin_l_function_frobenius
end invariant_function_structure
