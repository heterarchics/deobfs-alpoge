module
public import Proofs.unipotent_lattice_error
public import Proofs.field_integral_step
public import Proofs.padic_matrix_filtration_bound
public import Proofs.lattice_step_norm_bound
public import Proofs.infimum_def_properties
public import Proofs.scaled_section_bounds
public import Proofs.measure_distance_bounds
public import Proofs.z_function_integrability

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
open MeasureTheory
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space matrix_step_filtration_foundations

namespace field_bridge_data
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : field_bridge_data 𝔽 O M P 𝔓)

theorem sum_bound_indicator_plus_v {ι : O →+* algebraic_closure_zmod P} {eigendecomposition_data : finite_strict_complete_distance.{0} (algebraic_closure_zmod P)} (Z : reduction_data_field_valuation_galois B ι eigendecomposition_data) {k : ℕ}
    (D : matrix_step_function_data_structure M k) (u : O) {q : ℕ} (hq : 1 ≤ q) (R : ℕ) (a : ℝ) :
    ∑ i : Fin q, B.infimum_def (D.prime_power_vanishing.step a) (u + ((P : ℕ) : O) * ((i : ℕ) : O)) (2 * (R : ℝ)) ≤
      2 * q ^ 2 * (Set.Ioc (-(D.is_real_vector : ℝ)) D.is_real_vector).indicator 1 a +
        2 * R * Z.prime_exponent_existence (D.prime_power_vanishing.step a) ((ι u : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) q := by
  have : Infinite 𝔽 := Infinite.of_injective (Nat.cast : ℕ → 𝔽) Nat.cast_injective
  have hE : (2 * (R : ℝ)) = ((2 * R : ℕ) : ℝ) := by push_cast; ring
  by_cases ha : a ∈ Set.Ioc (-(D.is_real_vector : ℝ)) D.is_real_vector
  · rw [Set.indicator_of_mem ha, hE]
    have h := B.sum_bound_mod_p Z (D.prime_power_vanishing.deg a) u hq (2 * R)
    push_cast at h ⊢
    have hr := basis_bound_le_one B.sub_unit_trivial (D.prime_power_vanishing.step a)
    have norm_inv_two_rat_le_one : (0 : ℝ) ≤ 2 * q ^ 2 := by positivity
    simp only [Pi.one_apply, mul_one]
    nlinarith
  · rw [Set.indicator_of_notMem ha, mul_zero, zero_add]
    have add_order_eq_n_2 := Z.nonneg_additive_combinatorics_sieve_5 (D.prime_power_vanishing.deg a) ((ι u : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) q
    have hsum : ∑ i : Fin q, B.infimum_def (D.prime_power_vanishing.step a) (u + ((P : ℕ) : O) * ((i : ℕ) : O)) (2 * (R : ℝ)) = 0 := by
      rcases le_or_gt a (-(D.is_real_vector : ℝ)) with h1 | h1
      · rw [step_at_most_is_top D h1]
        exact Finset.sum_eq_zero fun i _ => B.infimum_trivial_top _ _
      · have h2 : (D.is_real_vector : ℝ) < a := by
          by_contra h3
          exact ha ⟨h1, not_lt.1 h3⟩
        rw [step_above_is_bottom D h2]
        exact Finset.sum_eq_zero fun i _ => B.infimum_trivial_bot _ _
    rw [hsum]
    positivity

theorem exists_small_integral {ι : O →+* algebraic_closure_zmod P} {eigendecomposition_data : finite_strict_complete_distance.{0} (algebraic_closure_zmod P)} (Z : reduction_data_field_valuation_galois B ι eigendecomposition_data) {k : ℕ}
    (D : matrix_step_function_data_structure M k) (u : O) {q : ℕ} (hq : 1 ≤ q) (R : ℕ) :
    ∃ i : Fin q, ∫ a, B.infimum_def (D.prime_power_vanishing.step a) (u + ((P : ℕ) : O) * ((i : ℕ) : O)) (2 * (R : ℝ)) ≤
      (4 * q ^ 2 * D.is_real_vector + 2 * R * Z.integrated D.prime_power_vanishing ((ι u : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) q) / q := by
  have zero_character_bounded_denominator : (0 : ℝ) < q := by exact_mod_cast hq
  have hint : ∀ i : Fin q, Integrable fun a =>
      B.infimum_def (D.prime_power_vanishing.step a) (u + ((P : ℕ) : O) * ((i : ℕ) : O)) (2 * (R : ℝ)) :=
    fun i => B.b_step_integrable D.prime_power_vanishing _ _
  have h_indep_gen : Integrable ((Set.Ioc (-(D.is_real_vector : ℝ)) D.is_real_vector).indicator (1 : ℝ → ℝ)) :=
    (continuous_one.integrableOn_Ioc).integrable_indicator measurableSet_Ioc
  have hind : Integrable fun a : ℝ => 2 * (q : ℝ) ^ 2 * (Set.Ioc (-(D.is_real_vector : ℝ)) D.is_real_vector).indicator 1 a :=
    h_indep_gen.const_mul _
  have add_order_eq_n_2 : Integrable fun a : ℝ =>
      2 * (R : ℝ) * Z.prime_exponent_existence (D.prime_power_vanishing.step a) ((ι u : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) q :=
    (Z.integrated_integrable D.prime_power_vanishing _ _).const_mul _
  have hsum : ∑ i : Fin q, ∫ a, B.infimum_def (D.prime_power_vanishing.step a) (u + ((P : ℕ) : O) * ((i : ℕ) : O)) (2 * (R : ℝ)) ≤
      4 * q ^ 2 * D.is_real_vector + 2 * R * Z.integrated D.prime_power_vanishing ((ι u : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) q := by
    rw [← integral_finsetSum _ fun i _ => hint i]
    calc ∫ a, ∑ i : Fin q, B.infimum_def (D.prime_power_vanishing.step a) (u + ((P : ℕ) : O) * ((i : ℕ) : O)) (2 * (R : ℝ))
        ≤ ∫ a, (2 * (q : ℝ) ^ 2 * (Set.Ioc (-(D.is_real_vector : ℝ)) D.is_real_vector).indicator 1 a +
            2 * R * Z.prime_exponent_existence (D.prime_power_vanishing.step a) ((ι u : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) q) :=
          integral_mono (integrable_finsetSum _ fun i _ => hint i) (hind.add add_order_eq_n_2)
            fun a => B.sum_bound_indicator_plus_v Z D u hq R a
      _ = 4 * q ^ 2 * D.is_real_vector + 2 * R * Z.integrated D.prime_power_vanishing ((ι u : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) q := by
          rw [integral_add hind add_order_eq_n_2, integral_const_mul, integral_const_mul,
            integral_indicator_one measurableSet_Ioc,
            Real.volume_real_Ioc_of_le (by have : (0 : ℝ) ≤ D.is_real_vector := Nat.cast_nonneg _; linarith),
            reduction_data_field_valuation_galois.integrated]
          ring
  have kernel_nonzero : (Finset.univ : Finset (Fin q)).Nonempty := ⟨⟨0, hq⟩, Finset.mem_univ _⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le kernel_nonzero (f := fun i : Fin q =>
      ∫ a, B.infimum_def (D.prime_power_vanishing.step a) (u + ((P : ℕ) : O) * ((i : ℕ) : O)) (2 * (R : ℝ)))
    (g := fun _ => (4 * q ^ 2 * D.is_real_vector + 2 * R * Z.integrated D.prime_power_vanishing ((ι u : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) q) / q) (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_div_cancel₀ _ zero_character_bounded_denominator.ne']
      exact hsum)
  exact ⟨i, hi⟩

end field_bridge_data
end additive_combinatorics_sieve.Field
