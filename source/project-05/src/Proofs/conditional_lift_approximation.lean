import Proofs.number_field_main_bound
import Proofs.canonical_height_bounds_2

namespace bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
open bounded_height_framework.V.number_field_p_adic_transfer
open Fintype (card)

theorem conditional_lift_preserves_property : height_place_bounds := by
  intro hP hCD G G' hGG' hSR ζ φ _ _ d A g C hg strong_kernel_prop
  obtain ⟨⟨hmono, house_pow_le_pow_house⟩, is_match_at⟩ := hGG'
  have homogeneous_component_id : ∀ b, b + 2 ≤ G b := fun b =>
    (Nat.le_self_pow (by omega) (b + 2)).trans (house_pow_le_pow_house b)
  have fiber_product_construction : id ≤ G := fun b => (Nat.le_add_right b 2).trans (homogeneous_component_id b)
  have h_g_dominates : g + 2 ≤ G g := homogeneous_component_id g
  have h5 : 5 * G g ≤ G (G g) := by
    have h1 : (G g + 2) ^ 2 ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 := house_pow_le_pow_house (G g)
    nlinarith
  have three_n_le_gn : (5 * G g) ^ 5 ≤ G' g :=
    calc (5 * G g) ^ 5 ≤ (5 * G g + 2) ^ (5 * G g + 2) :=
          (Nat.pow_le_pow_left (by omega) 5).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ G (5 * G g) := house_pow_le_pow_house _
      _ ≤ G^[3] g := hmono h5
      _ ≤ G^[3] (G^[96] g) := hmono.iterate 3 (Function.id_le_iterate_of_id_le fiber_product_construction 96 g)
      _ = G^[99] g := (Function.iterate_add_apply G 3 96 g).symm
      _ ≤ G' g := is_match_at g
  have main_theorem_assembly_3 : d ≤ g := by omega
  have g_le_poly_bound : (g : ℝ) + 2 ≤ G g := by exact_mod_cast h_g_dominates
  refine ⟨(5 * G g) ^ 5, three_n_le_gn, number_field_main_result height_function_axioms_number_field_p_adic_transfer_3 hP hCD d A _ C (G d) (G g)
    (fun F _ _ hd x m hm => hd ▸ hSR F x m hm) (by linarith) ?_ ?_ ?_ ?_ (by linarith) ?_ ?_⟩
  · have : (d : ℝ) ≤ g := by exact_mod_cast main_theorem_assembly_3
    linarith
  · have : (card ζ : ℝ) ≤ g := by exact_mod_cast (by omega : card ζ ≤ g)
    linarith
  · have : (card φ : ℝ) ≤ g := by exact_mod_cast (by omega : card φ ≤ g)
    linarith
  · have : (A : ℝ) ≤ g := by exact_mod_cast (by omega : A ≤ g)
    linarith
  · rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hmono main_theorem_assembly_3
  · push_cast
    nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) (G g)) 5]

end bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
