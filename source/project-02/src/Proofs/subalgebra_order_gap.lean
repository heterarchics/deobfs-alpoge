import Proofs.valuation_ring_residue

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.Field
open integral_covering_and_lifting integral_covering_and_lifting.coefficient_bundle
open differential_operator_structure (order_gap_property)

variable {k : Type} [Field k] {g : ℕ}

theorem subalgebra_map_preserves_property {μ : kˣ} {Φ : k⸨X⸩ ≃ₐ[k] k⸨X⸩} (h : graded_automorphism μ Φ) {A : Subalgebra k k⸨X⸩} (hA : order_gap_property g A) :
    order_gap_property g (A.map (Φ : k⸨X⸩ →ₐ[k] k⸨X⸩)) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact (order_preserved_under_frobenius_equiv h f).trans_le (hA.1 f hf)
  · rw [← hA.2]
    congr 1
    ext n
    refine ⟨fun H f hf => order_preserved_under_frobenius_equiv h f ▸ H _ ⟨f, hf, rfl⟩, ?_⟩
    rintro H _ ⟨f, hf, rfl⟩
    exact (order_preserved_under_frobenius_equiv h f).trans_ne (H f hf)

theorem subalgebra_antisymm {A B : Subalgebra k k⸨X⸩} (h : A ≤ B) (hA : order_gap_property g A) (hB : order_gap_property g B) : A = B := by
  have hg : {n : ℕ | ∀ f ∈ B, f.order ≠ -n} = {n : ℕ | ∀ f ∈ A, f.order ≠ -n} :=
    (Set.finite_of_encard_eq_coe hB.2).eq_of_subset_of_encard_le (fun n H f hf => H f (h hf)) (hA.2.trans hB.2.symm).le
  have key : ∀ n : ℕ, ∀ f ∈ B, (∀ m < 1 - (n : ℤ), f.coeff m = 0) → f ∈ A := by
    intro n
    induction n with
    | zero =>
      intro f hf H
      rw [HahnSeries.coeff_order_eq_zero.1 (H _ (by have := hB.1 f hf; omega))]
      exact zero_mem A
    | succ n ih =>
      intro f hf H
      by_cases h0 : f.coeff (-n) = 0
      · exact ih f hf fun m hm => if e : m = -n then e ▸ h0 else H m (by omega)
      have ho : f.order = -n := le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h0) <| not_lt.1 fun hl =>
        h0 (by rw [HahnSeries.coeff_order_eq_zero.1 (H _ (by omega))]; rfl)
      obtain ⟨y, hy, hy0, hn⟩ : ∃ y ∈ A, y ≠ 0 ∧ y.order = -n := by
        rcases n.eq_zero_or_pos with rfl | hn
        · exact ⟨1, one_mem A, one_ne_zero, by simp⟩
        by_contra! H'
        refine (Set.ext_iff.1 hg n).2 (fun y hy e => H' y hy ?_ e) f hf ho
        rintro rfl
        simp only [HahnSeries.order_zero] at e
        omega
      have hc : y.coeff (-n) ≠ 0 := hn ▸ HahnSeries.coeff_order_eq_zero.not.2 hy0
      have hs := subalgebra_closed_under_smul_from_base A (f.coeff (-n) / y.coeff (-n)) hy
      refine (sub_add_cancel f _ ▸ add_mem (ih _ (sub_mem hf (h hs)) fun m hm => ?_) hs :)
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_smul, smul_eq_mul]
      rcases eq_or_ne m (-n) with rfl | e
      · rw [div_mul_cancel₀ _ hc, sub_self]
      · rw [H m (by omega), HahnSeries.coeff_eq_zero_of_lt_order (x := y) (i := m) (by omega), mul_zero, sub_zero]
  exact le_antisymm h fun f hf => key (1 - f.order).toNat f hf fun m hm =>
    HahnSeries.coeff_eq_zero_of_lt_order (by omega)

end bounded_height_framework.height_bound_conjectures_2.Field
