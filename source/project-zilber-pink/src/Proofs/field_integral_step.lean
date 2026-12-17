module
public import Proofs.periodic_sequence_growth

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space matrix_step_filtration_foundations

namespace reduction_data_field_valuation_galois
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : field_bridge_data 𝔽 O M P 𝔓} {ι : O →+* algebraic_closure_zmod P} {R : finite_strict_complete_distance.{0} (algebraic_closure_zmod P)}
  (Z : reduction_data_field_valuation_galois B ι R)

def field_construction_from_M (c : step_function_structure_matrix_step_filtration_foundations M) : step_function_structure_matrix_step_filtration_foundations R where
  step a := Z.restrict_basis (c.step a)
  fin := by
    have : (Set.range fun a => Z.restrict_basis (c.step a)) = Z.restrict_basis '' Set.range c.step := by
      ext x; simp
    rw [this]; exact c.fin.image _
  deg a := (Z.restrict_basis_properties (c.deg a)).1
  anti _ _ h := Z.restrict_basis_monotone (c.anti h)
  left a := by
    obtain ⟨ε, hε, h⟩ := c.left a
    exact ⟨ε, hε, fun s hs => by simp only [h s hs]⟩
  low := by
    obtain ⟨a, ha⟩ := c.low
    exact ⟨a, by simp only [ha, Z.reduction_of_const_submodule, Z.red_top_is_top_ring_hom_reduction_properties]⟩
  high := by
    obtain ⟨a, ha⟩ := c.high
    exact ⟨a, by simp only [ha, Z.reduction_of_const_submodule, Z.red_of_bot_is_bot]⟩

def filtration_from_basis (c : step_function_structure_matrix_step_filtration_foundations M) (p : algebraic_closure_zmod P × algebraic_closure_zmod P) : R.F := (Z.field_construction_from_M c).box_sum_over_finite_set p

def field_supremum_map (𝔟 : integral_element_structure M) (x : OnePoint (algebraic_closure_zmod P)) (q : ℕ) : R.Sub (Fin q) :=
  ⨆ e, (Z.basis_to_module_map 𝔟 e).map (trunc_times_inverse (one_point_matrix_matrix_step_filtration_foundations x) q e)

def prime_exponent_existence (𝔟 : integral_element_structure M) (x : OnePoint (algebraic_closure_zmod P)) (q : ℕ) : ℝ := q * 𝔟.rank_in_subset - finite_strict_complete_distance.theta_log_map (Z.field_supremum_map 𝔟 x q)

def integrated (c : step_function_structure_matrix_step_filtration_foundations M) (x : OnePoint (algebraic_closure_zmod P)) (q : ℕ) : ℝ := ∫ a, Z.prime_exponent_existence (c.step a) x q

end reduction_data_field_valuation_galois

end additive_combinatorics_sieve.Field
