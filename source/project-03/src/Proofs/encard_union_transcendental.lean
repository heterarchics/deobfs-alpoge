module
public import Proofs.valuation_transcendence_bounds_2
import Mathlib.Data.Set.Card.Arithmetic

@[expose] public section

noncomputable section
namespace bounded_height_framework.valuation_transcendence_main
open Module

namespace encard_union_bound_2

theorem encard_union_bound {ι α : Type*} (Z : Set ι) (s : ι → Set α) (n : ℕ)
    (hs : ∀ a ∈ Z, (s a).encard ≤ n) : (⋃ a ∈ Z, s a).encard ≤ n * Z.encard := by
  rcases Z.finite_or_infinite with morphism_evaluation_at_points | morphism_evaluation_at_points
  · obtain ⟨t, rfl⟩ := morphism_evaluation_at_points.exists_finset_coe
    calc (⋃ a ∈ (t : Set ι), s a).encard = (⋃ a ∈ t, s a).encard := by simp
      _ ≤ ∑ a ∈ t, (s a).encard := t.set_encard_biUnion_le s
      _ ≤ ∑ _a ∈ t, (n : ℕ∞) := Finset.sum_le_sum fun a ha => hs a (by simpa using ha)
      _ = n * (t : Set ι).encard := by
        rw [Set.encard_coe_eq_coe_finsetCard, Finset.sum_const, nsmul_eq_mul, mul_comm]
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hempty : (⋃ a ∈ Z, s a) = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun x hx => ?_
        obtain ⟨a, ha, hx⟩ := Set.mem_iUnion₂.mp hx
        have h0 := hs a ha
        simp only [Nat.cast_zero, nonpos_iff_eq_zero, Set.encard_eq_zero] at h0
        simp [h0] at hx
      simp [hempty]
    · rw [Set.encard_eq_top_iff.mpr morphism_evaluation_at_points, ENat.mul_top (by exact_mod_cast hn.ne')]
      exact le_top

end encard_union_bound_2

theorem implies_transcendental_bound_holds : encard_union_bound_2 := by
  intro hP F K _ _ _ hK t n ht hn Z
  refine le_trans (Set.encard_le_encard ?_) (encard_union_bound_2.encard_union_bound Z
    (fun a => {O ∈ approximation_valuation_subrings_valuation_transcendence_main F K | t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1}) n
    fun a _ => (hP F K hK t ht a).trans (by exact_mod_cast hn))
  rintro O ⟨hO, a, ha, t_in_o, complex_sign_to_zmod2⟩
  exact Set.mem_biUnion ha ⟨hO, t_in_o, complex_sign_to_zmod2⟩

end bounded_height_framework.valuation_transcendence_main
