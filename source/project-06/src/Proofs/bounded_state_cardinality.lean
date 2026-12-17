module
public import Proofs.teichmuller_lift_construction

@[expose] public section

namespace bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
open bounded_height_framework.V.height_bound_assembly
open Fintype (card)

namespace bounded_state_cardinality

def tuple_to_state {Φ B : Type} {s : ℕ} (x : B × Φ × Bool × (Fin s → ℤ) × ℕ × ℕ) : combinatorial_data_structure Φ B s :=
  ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩

def bounded_state_finset (Φ B : Type) [Fintype Φ] [Fintype B] (s g : ℕ) : Finset (B × Φ × Bool × (Fin s → ℤ) × ℕ × ℕ) :=
  Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ ×ˢ Fintype.piFinset (fun _ => Finset.Icc (-(g : ℤ)) g) ×ˢ
    Finset.range (g + 1) ×ˢ Finset.range (g + 1)

theorem states_covered_by_bounded_finset (Φ B : Type) [Fintype Φ] [Fintype B] (s g : ℕ) :
    {κ : combinatorial_data_structure Φ B s | bounded_coefficient_property_teichmuller_lift_construction g κ} ⊆ tuple_to_state '' (bounded_state_finset Φ B s g : Set (B × Φ × Bool × (Fin s → ℤ) × ℕ × ℕ)) := by
  intro κ hκ
  obtain ⟨he, hN⟩ := hκ
  refine ⟨(κ.frame, κ.top, κ.side, κ.e, κ.ε, κ.N), ?_, rfl⟩
  simp only [bounded_state_finset, Finset.coe_product, Set.mem_prod, Finset.coe_univ, Set.mem_univ, Finset.coe_range,
    Set.mem_Iio, Fintype.coe_piFinset, Set.mem_pi, Finset.coe_Icc, Set.mem_Icc, true_and]
  refine ⟨fun i _ => ?_, by omega, by omega⟩
  have := he i
  omega

theorem bounded_finset_cardinality (Φ B : Type) [Fintype Φ] [Fintype B] (s g : ℕ) :
    (bounded_state_finset Φ B s g).card = card B * (card Φ * (2 * ((2 * g + 1) ^ s * ((g + 1) * (g + 1))))) := by
  have hI : (Finset.Icc (-(g : ℤ)) g).card = 2 * g + 1 := by
    rw [Int.card_Icc]; omega
  simp [bounded_state_finset, Finset.card_product, Fintype.card_piFinset, hI]

theorem bounded_finset_card_bound_bounded_state_cardinality (Φ B : Type) [Fintype Φ] [Fintype B] (s g : ℕ) (h : s + card Φ + card B ≤ g) :
    (bounded_state_finset Φ B s g).card ≤ (g + 2) ^ (2 * g + 5) := by
  rw [bounded_finset_cardinality]
  have h1 : 2 * g + 1 ≤ (g + 2) ^ 2 := by nlinarith
  have h2 : (2 * g + 1) ^ s ≤ (g + 2) ^ (2 * g) := by
    calc (2 * g + 1) ^ s ≤ ((g + 2) ^ 2) ^ s := Nat.pow_le_pow_left h1 s
      _ = (g + 2) ^ (2 * s) := by rw [← pow_mul, mul_comm]
      _ ≤ (g + 2) ^ (2 * g) := Nat.pow_le_pow_right (by omega) (by omega)
  calc card B * (card Φ * (2 * ((2 * g + 1) ^ s * ((g + 1) * (g + 1)))))
      ≤ (g + 2) * ((g + 2) * ((g + 2) * ((g + 2) ^ (2 * g) * ((g + 2) * (g + 2))))) := by
        gcongr <;> omega
    _ = (g + 2) ^ (2 * g + 5) := by ring

theorem grow_function_dominates_power {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b ≤ G b :=
  calc b ≤ b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.2 b

theorem g_double_exceeds_polynomial {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (g : ℕ) : (g + 2) ^ (2 * g + 5) ≤ G (G g) := by
  have hc : (g + 2) ^ 2 ≤ G g :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 g)
  have h1 : 2 * g + 5 ≤ G g + 2 := by nlinarith
  have h2 : g + 2 ≤ G g + 2 := by nlinarith
  calc (g + 2) ^ (2 * g + 5) ≤ (g + 2) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) h1
    _ ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_left h2 _
    _ ≤ G (G g) := hG.2 (G g)

theorem iterate_growth_lower_bound_field_lifting_and_implicit_function {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (grow_function_dominates_power hG _)

theorem double_iterate_le_99_iterate {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (g : ℕ) : G (G g) ≤ G^[99] g := by
  have h : G^[99] g = G^[97] (G^[2] g) := Function.iterate_add_apply G 97 2 g
  rw [h]
  exact iterate_growth_lower_bound_field_lifting_and_implicit_function hG 97 _

end bounded_state_cardinality

open bounded_state_cardinality in
theorem main_theorem_6 : bounded_state_cardinality := by
  intro G G' hL Φ B _ _ s g h
  have hsub := states_covered_by_bounded_finset Φ B s g
  have hfin := (bounded_state_finset Φ B s g).finite_toSet.image tuple_to_state
  refine ⟨hfin.subset hsub, ?_⟩
  calc {κ : combinatorial_data_structure Φ B s | bounded_coefficient_property_teichmuller_lift_construction g κ}.ncard
      ≤ (tuple_to_state '' (bounded_state_finset Φ B s g : Set (B × Φ × Bool × (Fin s → ℤ) × ℕ × ℕ))).ncard := Set.ncard_le_ncard hsub hfin
    _ ≤ (bounded_state_finset Φ B s g : Set (B × Φ × Bool × (Fin s → ℤ) × ℕ × ℕ)).ncard := Set.ncard_image_le (Finset.finite_toSet _)
    _ = (bounded_state_finset Φ B s g).card := Set.ncard_coe_finset _
    _ ≤ (g + 2) ^ (2 * g + 5) := bounded_finset_card_bound_bounded_state_cardinality Φ B s g h
    _ ≤ G (G g) := g_double_exceeds_polynomial hL.1 g
    _ ≤ G^[99] g := double_iterate_le_99_iterate hL.1 g
    _ ≤ G' g := hL.2 g

end bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
