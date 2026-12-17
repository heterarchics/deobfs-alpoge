module
public import Proofs.matroid_field_bridge

@[expose] public section

noncomputable section
open scoped ENNReal
namespace additive_combinatorics_sieve.Field.reduction_data_field_valuation_galois
open entropy_decomposition_determinant
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : field_bridge_data 𝔽 O M P 𝔓} {ι : O →+* algebraic_closure_zmod P} {R : finite_strict_complete_distance.{0} (algebraic_closure_zmod P)}
  (Z : reduction_data_field_valuation_galois B ι R) {κ κ' : Type} [Fintype κ] [Fintype κ']

theorem sub_eq_of_le_and_same_length {K : Type} [CommRing K] {N : finite_strict_complete_distance.{0} K} {ρ : Type} [Fintype ρ] {A C : N.Sub ρ}
    (h : A ≤ C) (hl : finite_strict_complete_distance.is_pow_of_succ A = finite_strict_complete_distance.is_pow_of_succ C) : A = C := by
  rcases h.lt_or_eq with hlt | heq
  · exact absurd hl (finite_strict_complete_distance.val_strictMono_x hlt).ne
  · exact heq

theorem red_top_is_top_scaled_section_coefficient_bounds_3 : Z.red (⊤ : M.Sub κ) = ⊤ := by
  apply sub_eq_of_le_and_same_length le_top
  rw [Z.preserves_lattice_configuration_box_element, finite_strict_complete_distance.rank_top_formula, finite_strict_complete_distance.rank_top_formula, B.sub_unit_trivial, Z.top_val_eq_one_2]

theorem red_bot_is_bot_scaled_section_coefficient_bounds_3 : Z.red (⊥ : M.Sub κ) = ⊥ := by
  symm
  apply sub_eq_of_le_and_same_length bot_le
  rw [Z.preserves_lattice_configuration_box_element, finite_strict_complete_distance.rank_bot_zero, finite_strict_complete_distance.rank_bot_zero]

theorem red_commut_with_map (t : Matrix κ' κ O) (S : M.Sub κ') :
    Z.red (S.preimage_2 (toF t)) ≤ (Z.red S).preimage_2 (t.map ι) := by
  rw [← matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2]
  exact (Z.image_map_matrix_compatibility t _).trans (Z.red.monotone (matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2.2 le_rfl))

theorem red_commutes_with_supr {J : Type} [Fintype J] (U : J → M.Sub Unit) :
    Z.red (matrix_step_filtration_foundations.singletons_iInf U) = matrix_step_filtration_foundations.singletons_iInf fun j => Z.red (U j) := by
  classical
  have hle : Z.red (matrix_step_filtration_foundations.singletons_iInf U) ≤ matrix_step_filtration_foundations.singletons_iInf fun j => Z.red (U j) := by
    refine le_iInf fun j => ?_
    let e : Matrix Unit J O := fun _ i => if i = j then 1 else 0
    have hF : (fun (_ : Unit) (i : J) => if i = j then (1 : 𝔽) else 0) = toF e := by
      funext a i
      show (if i = j then (1 : 𝔽) else 0) = algebraMap O 𝔽 (if i = j then 1 else 0)
      split_ifs <;> simp
    have hK : (fun (_ : Unit) (i : J) => if i = j then (1 : algebraic_closure_zmod P) else 0) = e.map ι := by
      funext a i
      show (if i = j then (1 : algebraic_closure_zmod P) else 0) = ι (if i = j then 1 else 0)
      split_ifs <;> simp
    have h1 : matrix_step_filtration_foundations.singletons_iInf U ≤ (U j).preimage_2 (toF e) := by
      rw [← hF]
      exact iInf_le (fun j' => (U j').preimage_2 fun (_ : Unit) (i : J) => if i = j' then (1 : 𝔽) else 0) j
    rw [hK]
    exact (Z.red.monotone h1).trans (red_commut_with_map Z e (U j))
  apply sub_eq_of_le_and_same_length hle
  rw [Z.preserves_lattice_configuration_box_element, matrix_step_filtration_foundations.card_pi_unit_eq_sum, matrix_step_filtration_foundations.card_pi_unit_eq_sum]
  exact Finset.sum_congr rfl fun j _ => (Z.preserves_lattice_configuration_box_element (U j)).symm

end additive_combinatorics_sieve.Field.reduction_data_field_valuation_galois
