module
public import Proofs.unipotent_lattice_error
public import Proofs.field_integral_step
public import Proofs.arithmetic_progression_sum_bound
public import Proofs.distance_bound_prime_ideal
public import Proofs.scaled_norm_cone_bounds

@[expose] public section

noncomputable section
open scoped NNReal
open MeasureTheory
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space matrix_step_filtration_foundations

namespace field_bridge_data
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : field_bridge_data 𝔽 O M P 𝔓)

theorem B_nonneg (𝔟 : integral_element_structure M) (s : O) (E : ℝ) : 0 ≤ B.infimum_def 𝔟 s E :=
  Real.iInf_nonneg fun _ => ENNReal.toReal_nonneg

theorem dist_bound_congruent_points {ι : O →+* algebraic_closure_zmod P} {upper_bound_nnreal : finite_strict_complete_distance.{0} (algebraic_closure_zmod P)} (Z : reduction_data_field_valuation_galois B ι upper_bound_nnreal) {k : ℕ} (D : matrix_step_function_data_structure M k)
    (hk : 2 ≤ k) {R₀ : ℕ} (hR : ∀ v, D.R v ≤ R₀) {q : ℕ} (hq : 1 ≤ q) {u u' : O} (h_u_le_pow13 : u - u' ∈ 𝔓)
    (hu : D.twisted_all_steps_in_complement (algebraMap O 𝔽 u, 1)) (hu' : D.twisted_all_steps_in_complement (algebraMap O 𝔽 u', 1)) :
    dist (B.pair_equiv_fin_mul.base_point ((k : ℝ≥0)⁻¹ • (D.mk_step_function_data.support_pair (algebraMap O 𝔽 u, 1)).is_rat_of))
        (B.pair_equiv_fin_mul.base_point ((k : ℝ≥0)⁻¹ • (D.mk_step_function_data.support_pair (algebraMap O 𝔽 u', 1)).is_rat_of)) ^ 2 ≤
      4 * (8 * q * R₀ + 4 * (R₀ + 1) * Z.integrated D.mk_step_function_data ((ι u : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) q / (q * k) +
        20 * (R₀ + 1)) := by
  obtain ⟨i, hi⟩ := B.exists_small_integral Z D u hq (R₀ + 1)
  set s : O := u + ((P : ℕ) : O) * ((i : ℕ) : O) with hs
  set theta_product_identities : ℝ := Z.integrated D.mk_step_function_data ((ι u : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) q with h_ring_element
  set I : ℝ := ∫ a, B.infimum_def (D.mk_step_function_data.step a) s (2 * ((R₀ + 1 : ℕ) : ℝ)) with hI
  set tangent_cone_condition : ℝ := (4 * q ^ 2 * D.total_rank_sum + 2 * ((R₀ + 1 : ℕ) : ℝ) * theta_product_identities) / q with h_l1_norm_height
  set S : ℝ := 4 * R₀ + 2 * tangent_cone_condition / k with hS
  have hI0 : 0 ≤ I := integral_nonneg fun a => B.B_nonneg _ _ _
  have h_k_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have pos_power_term : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hS0 : 0 ≤ S := by
    have : 0 ≤ tangent_cone_condition := le_trans hI0 hi
    positivity
  have p_eq_maximal_ideal : ((P : ℕ) : O) ∈ 𝔓 := by
    rw [← Z.ker, RingHom.mem_ker, map_natCast]
    exact CharP.cast_eq_zero _ _
  have side : ∀ t : O, s - t ∈ 𝔓 → D.twisted_all_steps_in_complement (algebraMap O 𝔽 t, 1) →
      dist (B.pair_equiv_fin_mul.base_point ((k : ℝ≥0)⁻¹ • (D.mk_step_function_data.support_pair (algebraMap O 𝔽 t, 1)).is_rat_of))
        (B.pair_equiv_fin_mul.base_point ((k : ℝ≥0)⁻¹ • (D.mk_step_function_data.support_pair (algebraMap O 𝔽 s, 1)).is_rat_of)) ^ 2 ≤ S := by
    intro t hP ht
    by_cases hst : s = t
    · rw [hst, dist_self]
      simpa using hS0
    · refine le_trans (B.distance_bound_via_integral D hk hR hst hP ht) ?_
      rw [hS]
      gcongr
  have h1 := side u (by rw [hs]; simpa using Ideal.mul_mem_right _ _ p_eq_maximal_ideal) hu
  have h2 := side u' (by
    have : s - u' = (u - u') + ((P : ℕ) : O) * ((i : ℕ) : O) := by rw [hs]; ring
    rw [this]; exact Ideal.add_mem _ h_u_le_pow13 (Ideal.mul_mem_right _ _ p_eq_maximal_ideal)) hu'
  set exp_to_GL := B.pair_equiv_fin_mul.base_point ((k : ℝ≥0)⁻¹ • (D.mk_step_function_data.support_pair (algebraMap O 𝔽 u, 1)).is_rat_of)
  set scaled_selection := B.pair_equiv_fin_mul.base_point ((k : ℝ≥0)⁻¹ • (D.mk_step_function_data.support_pair (algebraMap O 𝔽 u', 1)).is_rat_of)
  set xs := B.pair_equiv_fin_mul.base_point ((k : ℝ≥0)⁻¹ • (D.mk_step_function_data.support_pair (algebraMap O 𝔽 s, 1)).is_rat_of)
  have distance_triangle_ineq : dist exp_to_GL scaled_selection ≤ dist exp_to_GL xs + dist scaled_selection xs := by
    simpa [dist_comm xs scaled_selection] using dist_triangle exp_to_GL xs scaled_selection
  have hsq : dist exp_to_GL scaled_selection ^ 2 ≤ 4 * S := by
    have ha := dist_nonneg (x := exp_to_GL) (y := xs)
    have hb := dist_nonneg (x := scaled_selection) (y := xs)
    have h0 := dist_nonneg (x := exp_to_GL) (y := scaled_selection)
    nlinarith [sq_nonneg (dist exp_to_GL xs - dist scaled_selection xs)]
  refine le_trans hsq ?_
  have h_matrix_eq : (D.total_rank_sum : ℝ) ≤ k * R₀ := by exact_mod_cast D_bounded_by_kR0 D hR
  have hsplit : 2 * tangent_cone_condition / k = 8 * q * D.total_rank_sum / k + 4 * (R₀ + 1) * theta_product_identities / (q * k) := by
    rw [h_l1_norm_height]; push_cast; field_simp; ring
  have z_sub_x_ne_zero : 8 * q * (D.total_rank_sum : ℝ) / k ≤ 8 * q * R₀ := by
    rw [div_le_iff₀ h_k_pos]; nlinarith
  have r_nonneg : (0 : ℝ) ≤ R₀ := Nat.cast_nonneg _
  rw [hS, hsplit]
  linarith

end field_bridge_data
end additive_combinatorics_sieve.Field
