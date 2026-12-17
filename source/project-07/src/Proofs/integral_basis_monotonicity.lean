module
public import Proofs.iterated_derivation_integrality
public import Proofs.kaehler_differential_trace

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial IntermediateField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds valuation_height_bounds_4.matrix_filtration_data

namespace integral_basis_monotonicity
open implication_to_heights_valuations_kahler_3

section Regular
variable {k K : Type} [Field k] [Field K] [Algebra k K]

private theorem integral_basis_representation [CharZero k] (h_matrix_identity_2 : kaehler_trace_equivalence_heights_valuations_kahler) (𝓑 : witt_polynomial_data k K)
    (hfin : ∀ f : K, IsIntegral (Algebra.adjoin k {𝓑.t}) f →
      ∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l)
    (hinf : ∀ f : K, IsIntegral (Algebra.adjoin k {𝓑.t⁻¹}) f →
      ∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l)) :
    𝓑.basis_twist_valuation_condition := by
  intro a
  have ht : Transcendental k 𝓑.t := 𝓑.transcendental
  obtain ⟨l₀, j⟩ := a
  have height_of_finite_family_nonneg : 𝓑.t ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  have h_finite_dim : FiniteDimensional k⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  have hj : (j : ℕ) + 2 ≤ 𝓑.d l₀ := by omega
  simp only [witt_polynomial_data.s]
  apply kaehler_differential_span_condition height_of_finite_family_nonneg
  · refine (h_matrix_identity_2 k K 𝓑.t _ ht h_finite_dim).2 fun f hf => ?_
    obtain ⟨c, rfl⟩ := hfin f hf
    have h := trace_dual_basis_recovers_coefficient 𝓑 (fun l => ⟨𝓑.t ^ (j : ℕ) * aeval 𝓑.t (c l),
      mul_mem (pow_mem (mem_adjoin_simple_self k _) _) (aeval_t_in_adjoin_t _ _)⟩) l₀
    have he : 𝓑.t ^ (j : ℕ) * 𝓑.dual l₀ * ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l =
        (∑ l, algebraMap k⟮𝓑.t⟯ K ⟨𝓑.t ^ (j : ℕ) * aeval 𝓑.t (c l),
          mul_mem (pow_mem (mem_adjoin_simple_self k _) _) (aeval_t_in_adjoin_t _ _)⟩ * 𝓑.ω l) * 𝓑.dual l₀ := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [IntermediateField.algebraMap_apply]
      ring
    rw [he, h]
    show 𝓑.t ^ (j : ℕ) * aeval 𝓑.t (c l₀) ∈ Algebra.adjoin k {𝓑.t}
    exact mul_mem (pow_mem (Algebra.self_mem_adjoin_singleton k 𝓑.t) _) (aeval_mem_adjoin_singleton k _)
  · have h_finite_dimensional : FiniteDimensional k⟮𝓑.t⁻¹⟯ K := by rw [adjoin_inv_eq_adjoin_kaehler_differential_adjoin]; exact h_finite_dim
    have hti : Transcendental k 𝓑.t⁻¹ := fun h => ht   (IsAlgebraic.inv_iff.1 h)
    refine (h_matrix_identity_2 k K 𝓑.t⁻¹ _ hti h_finite_dimensional).2 fun f hf => ?_
    obtain ⟨c, rfl⟩ := hinf f hf
    have hmem : ∀ l, -(𝓑.t ^ 2 * 𝓑.t ^ (j : ℕ) * aeval 𝓑.t⁻¹ (c l) / 𝓑.t ^ 𝓑.d l) ∈ k⟮𝓑.t⟯ := fun l =>
      have ht' : 𝓑.t ∈ k⟮𝓑.t⟯ := mem_adjoin_simple_self k _
      neg_mem (div_mem (mul_mem (mul_mem (pow_mem ht' _) (pow_mem ht' _))
        (adjoin_inv_eq_adjoin_kaehler_differential_adjoin (k := k) 𝓑.t ▸ aeval_t_in_adjoin_t _ _)) (pow_mem ht' _))
    have h := trace_dual_basis_recovers_coefficient 𝓑 (fun l => ⟨_, hmem l⟩) l₀
    have he : -(𝓑.t ^ 2 * (𝓑.t ^ (j : ℕ) * 𝓑.dual l₀)) * ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l) =
        (∑ l, algebraMap k⟮𝓑.t⟯ K ⟨_, hmem l⟩ * 𝓑.ω l) * 𝓑.dual l₀ := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [IntermediateField.algebraMap_apply]
      ring
    rw [adjoin_inv_eq_adjoin_kaehler_differential_adjoin, he, h]
    show -(𝓑.t ^ 2 * 𝓑.t ^ (j : ℕ) * aeval 𝓑.t⁻¹ (c l₀) / 𝓑.t ^ 𝓑.d l₀) ∈ Algebra.adjoin k {𝓑.t⁻¹}
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hj
    have hx := power_simplification_neg_t2 height_of_finite_family_nonneg (aeval 𝓑.t⁻¹ (c l₀)) (j : ℕ) n
    rw [← hn] at hx
    rw [hx]
    exact neg_mem (mul_mem (aeval_mem_adjoin_singleton k _)
      (pow_mem (Algebra.self_mem_adjoin_singleton k _) _))

end Regular

section approximation_condition_weighted_triple_approximation
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem height_nonneg_height_reduction_main_theorem (c : F) : 0 ≤ ht c :=
  div_nonneg (Height.zero_le_logHeight₁ c) (Nat.cast_nonneg _)

private theorem poly_height_nonneg_iterate_growth_and_height_nonneg (P : F[X][X]) : 0 ≤ max_coeff_nat_abs P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => height_nonneg_height_reduction_main_theorem _

omit [NumberField F] in
private theorem natDegree_le_of_le {P : F[X][X]} {n n' : ℕ} (h : bounded_bivariate_polynomial P n) (hn : n ≤ n') : bounded_bivariate_polynomial P n' :=
  ⟨h.1.trans hn, fun i => (h.2 i).trans hn⟩

private theorem condition_monotone_in_parameters {t y f : K} {g g' : ℕ} {H H' : ℝ} (h : homogeneous_eval_membership_relation F t y g H f) (hg : g ≤ g')
    (hH : H ≤ H') : homogeneous_eval_membership_relation F t y g' H' f := by
  obtain ⟨A, B, hB, hA, h_l1_norm_height, h_remaining_5, h_m_bound, he⟩ := h
  exact ⟨A, B, hB, natDegree_le_of_le hA hg, h_l1_norm_height.trans hg, fun i j => (h_remaining_5 i j).trans hH,
    fun j => (h_m_bound j).trans hH, he⟩

private theorem mul_one_add_H_monotone {b b' : ℕ} {H : ℝ} (hH : 0 ≤ H) (hb : b ≤ b') :
    (b : ℝ) * (1 + H) ≤ b' * (1 + H) :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (by linarith)

end approximation_condition_weighted_triple_approximation

end integral_basis_monotonicity

open integral_basis_monotonicity

theorem growth_hypothesis_and_basis_existence_imply_lift_property : final_implication_heights_valuations_kahler := by
  intro height_bounds_all h_j_bound_2 h_closed_bound h_main_bound h_matrix_identity_2 _ G G' left_kernel_of_one_minus_eps hrep F K _ _ _ _ P₀ t₀ y₀ g H hK hP₀ total_coeff_degree hH
  have hG : good_function_structure_probabilistic_independence_bounds G := left_kernel_of_one_minus_eps.1
  have h_level_relation_3 : iterated_99_composition G g ≤ G' g := by simpa using left_kernel_of_one_minus_eps.2 g
  obtain ⟨-, -, -, hmono, -, -, -, -, house_pow_le_pow_house, -, -⟩ := h_closed_bound G hG
  have h3 : G^[3] g ≤ iterated_99_composition G g :=
    (hmono 3 99 g g (by norm_num) le_rfl).trans (by simpa using house_pow_le_pow_house 1 (by norm_num) g)
  have h_alg_indep_apply : 0 ≤ H := (poly_height_nonneg_iterate_growth_and_height_nonneg P₀).trans hH
  obtain ⟨t, y, P, e, hP, h_nat_degree_bound, total_coeff_degree_inst, height_growth_bound_2, he, ht₀, hy₀, h_decomp_2, hinf⟩ :=
    height_bounds_all G hG F K P₀ t₀ y₀ g H hK hP₀ total_coeff_degree hH
  obtain ⟨𝓑, rfl, hfin, h_main_6, hcard, hd, hbasis, htable⟩ :=
    h_j_bound_2 h_closed_bound h_main_bound h_matrix_identity_2 G hG hrep F K t y P e g H hK hP h_nat_degree_bound total_coeff_degree_inst height_growth_bound_2 he h_alg_indep_apply h_decomp_2 hinf
  have h_iso : G^[3] g ≤ G' g := h3.trans h_level_relation_3
  have h_apply_8 : ∀ {b : ℕ}, b ≤ G' g → (b : ℝ) * (1 + H) ≤ G' g * (1 + H) :=
    fun hb => mul_one_add_H_monotone h_alg_indep_apply hb
  refine ⟨𝓑, P, y, ⟨hK, hP, natDegree_le_of_le total_coeff_degree_inst h_iso, height_growth_bound_2.trans (h_apply_8 h_iso),
    integral_basis_representation h_matrix_identity_2 𝓑 hfin h_main_6, hfin, h_main_6, hcard.trans h_level_relation_3, fun l => (hd l).trans h_level_relation_3,
    fun l => ⟨condition_monotone_in_parameters (hbasis l).1 h_level_relation_3 (h_apply_8 h_level_relation_3), condition_monotone_in_parameters (hbasis l).2 h_level_relation_3 (h_apply_8 h_level_relation_3)⟩,
    fun l l' a j => (htable l l' a j).trans (h_apply_8 h_level_relation_3)⟩,
    condition_monotone_in_parameters ht₀ h_iso (h_apply_8 h_iso), condition_monotone_in_parameters hy₀ h_iso (h_apply_8 h_iso)⟩

end valuation_height_bounds_4.heights_valuations_kahler
