module
public import Proofs.fibonacci_sum_shift_bound
public import Proofs.companion_shift_matrix
public import Proofs.continuous_lub_selection
public import Proofs.step_function_subunit
public import Proofs.step_sequence_approximation
public import Proofs.step_integral_minimizer

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace additive_combinatorics_sieve.Field.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant entropy_decomposition_determinant.matrix_step_filtration_foundations

variable {𝔽 : Type} [Field 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}

theorem sum_difference_bound_arithmetic_progression (v : theory_with_continuous_lub (M.Sub Unit)) (ib : subspace_embedding M v.T)
    (hib : ∀ S : M.Sub Unit, ib.conjugate_tau S = v.conjugate_tau S) {P : ℕ} (hP : P.Prime) (h_extra_24 : v.T.scalar_map_padic_val_property P) {K : ℕ}
    (hK : 1 ≤ K) (x : v.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X) (hx : v.atom_2 x = 0) {φ : ℝ} (hxb : v.T.main_estimates_and_descent x.pt.1 φ)
    (hφ : 2 * φ ≤ 2 ^ (K + 1)) (h : step_function_structure_matrix_step_filtration_foundations M) (v₀ v₁ : ℤ) :
    ∑ j ∈ Finset.range (2 ^ (K - 1)), v.b (h.box_sum_over_finite_set (((v₀ + P * j : ℤ) : 𝔽), 1)) x ≤
      ∑ j ∈ Finset.range (2 ^ (K - 1)), v.b (h.box_sum_over_finite_set (((v₁ + P * j : ℤ) : 𝔽), 1)) x +
        2 ^ (K - 1) * (4 * (K + 1) * h.digit_weighted_with_piecewise_gamma) := by
  classical
  have hxL : x.pt.1 ∈ v.T.L Unit := x.pt.2
  have cons_le_sum_pairs : v.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 x.pt.1 = 0 := hx
  have reduce_polynomial_identity_to_S : ∀ (p : 𝔽 × 𝔽) (a : ℝ), (h.box_sum_over_finite_set p).step a = (h.step a).box_sum_over_finite_set p := fun p a =>
    step_function_props.step_eval_eq _ a
  have hfin : ∀ p : 𝔽 × 𝔽, (Set.range (h.box_sum_over_finite_set p).step).Finite := fun p =>
    (h.fin.image fun B => B.box_sum_over_finite_set p).subset (by
      rintro _ ⟨a, rfl⟩
      exact ⟨h.step a, ⟨a, rfl⟩, (reduce_polynomial_identity_to_S p a).symm⟩)
  have rational_in_zmultiples_implies_zero : v.T.limit_under_at_top_def (v.conjugate_tau ⊥) x.pt.1 = 0 := by
    rw [theory_with_continuous_lub.lattice_map_bot_is_bot]
    exact ring_like_structure_on_relation.height_of_bot_is_zero hxL
  have h_exists_28 : v.T.limit_under_at_top_def (v.conjugate_tau ⊤) x.pt.1 = 0 := by
    rw [theory_with_continuous_lub.matrix_sub_top_eq_pow]
    have h4 := ring_like_structure_on_relation.height_of_full_pow (ι := Unit) hxL
    rw [ring_like_structure_on_relation.sub_pow_unit_eq_id] at h4
    rw [h4, cons_le_sum_pairs]
    simp
  have hint : ∀ p : 𝔽 × 𝔽, MeasureTheory.Integrable fun a => v.T.limit_under_at_top_def (v.conjugate_tau ((h.box_sum_over_finite_set p).step a)) x.pt.1 :=
    fun p => by
      have h5 := step_integral_minimizer.integrable_finite_range (f := fun S => v.T.limit_under_at_top_def (v.conjugate_tau S) x.pt.1) rational_in_zmultiples_implies_zero (hfin p)
      simpa [h_exists_28] using h5
  have rank_composition_eq : ∀ p : 𝔽 × 𝔽, v.b (h.box_sum_over_finite_set p) x = ∫ a, v.T.limit_under_at_top_def (v.conjugate_tau ((h.box_sum_over_finite_set p).step a)) x.pt.1 := fun p =>
    v.b_as_integral_over_steps _ (hfin p) x hx
  have existence_special_eigenvector : ∀ a : ℝ,
      ∑ j ∈ Finset.range (2 ^ (K - 1)), v.T.limit_under_at_top_def (v.conjugate_tau ((h.box_sum_over_finite_set (((v₀ + P * j : ℤ) : 𝔽), 1)).step a)) x.pt.1 ≤
        ∑ j ∈ Finset.range (2 ^ (K - 1)), v.T.limit_under_at_top_def (v.conjugate_tau ((h.box_sum_over_finite_set (((v₁ + P * j : ℤ) : 𝔽), 1)).step a)) x.pt.1 +
          2 ^ (K - 1) * (4 * (K + 1)) * (h.step a).digit_weighted_with_piecewise_gamma := by
    intro a
    obtain ⟨G, -, hGf, -, h_log_height_bound_11⟩ := basis_construction_existence (h.step a) (h.deg a)
    have reduction_coordinate_height_dichotomy := fibonacci_sum_shift_bound ib G hP h_extra_24 hK hxL hxb hφ v₀ v₁
    simp only [hGf, hib, h_log_height_bound_11] at reduction_coordinate_height_dichotomy
    simp only [reduce_polynomial_identity_to_S]
    have e : (2 : ℝ) ^ (K - 1) * (4 * (K + 1) * (h.step a).digit_weighted_with_piecewise_gamma) =
        2 ^ (K - 1) * (4 * (K + 1)) * (h.step a).digit_weighted_with_piecewise_gamma := by ring
    linarith
  have hI0 := MeasureTheory.integrable_finset_sum (Finset.range (2 ^ (K - 1)))
    (fun (j : ℕ) (_ : j ∈ Finset.range (2 ^ (K - 1))) => hint (((v₀ + P * j : ℤ) : 𝔽), 1))
  have hI1 := MeasureTheory.integrable_finset_sum (Finset.range (2 ^ (K - 1)))
    (fun (j : ℕ) (_ : j ∈ Finset.range (2 ^ (K - 1))) => hint (((v₁ + P * j : ℤ) : 𝔽), 1))
  have hD := (matrix_step_filtration_foundations.step_approximation_integrability.integrable_cocycle h).const_mul ((2 : ℝ) ^ (K - 1) * (4 * (K + 1)))
  have I := MeasureTheory.integral_mono hI0 (hI1.add hD) (fun a => existence_special_eigenvector a)
  simp only [Pi.add_apply] at I
  rw [MeasureTheory.integral_add hI1 hD, MeasureTheory.integral_finset_sum _ (fun j _ => hint _),
    MeasureTheory.integral_finset_sum _ (fun j _ => hint _), MeasureTheory.integral_const_mul] at I
  have e0 : ∑ j ∈ Finset.range (2 ^ (K - 1)), v.b (h.box_sum_over_finite_set (((v₀ + P * j : ℤ) : 𝔽), 1)) x =
      ∑ j ∈ Finset.range (2 ^ (K - 1)),
        ∫ a, v.T.limit_under_at_top_def (v.conjugate_tau ((h.box_sum_over_finite_set (((v₀ + P * j : ℤ) : 𝔽), 1)).step a)) x.pt.1 :=
    Finset.sum_congr rfl fun j _ => rank_composition_eq _
  have e1 : ∑ j ∈ Finset.range (2 ^ (K - 1)), v.b (h.box_sum_over_finite_set (((v₁ + P * j : ℤ) : 𝔽), 1)) x =
      ∑ j ∈ Finset.range (2 ^ (K - 1)),
        ∫ a, v.T.limit_under_at_top_def (v.conjugate_tau ((h.box_sum_over_finite_set (((v₁ + P * j : ℤ) : 𝔽), 1)).step a)) x.pt.1 :=
    Finset.sum_congr rfl fun j _ => rank_composition_eq _
  have eigenvalue_equation_for_P_e : h.digit_weighted_with_piecewise_gamma = ∫ a, (h.step a).digit_weighted_with_piecewise_gamma := rfl
  have e2 : (2 : ℝ) ^ (K - 1) * (4 * (K + 1) * h.digit_weighted_with_piecewise_gamma) =
      2 ^ (K - 1) * (4 * (K + 1)) * ∫ a, (h.step a).digit_weighted_with_piecewise_gamma := by rw [eigenvalue_equation_for_P_e]; ring
  rw [e0, e1]
  linarith

theorem exists_close_element_arithmetic_progression (v : theory_with_continuous_lub (M.Sub Unit)) (ib : subspace_embedding M v.T)
    (hib : ∀ S : M.Sub Unit, ib.conjugate_tau S = v.conjugate_tau S) {P : ℕ} (hP : P.Prime) (h_extra_24 : v.T.scalar_map_padic_val_property P) {K : ℕ}
    (hK : 1 ≤ K) (x : v.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X) (hx : v.atom_2 x = 0) {φ : ℝ} (hxb : v.T.main_estimates_and_descent x.pt.1 φ)
    (hφ : 2 * φ ≤ 2 ^ (K + 1)) (h : step_function_structure_matrix_step_filtration_foundations M) (v₀ v₁ : ℤ) :
    ∃ j₀ : ℕ, j₀ < 2 ^ (K - 1) ∧ ∃ j₁ : ℕ, j₁ < 2 ^ (K - 1) ∧
      v.b (h.box_sum_over_finite_set (((v₀ + P * j₀ : ℤ) : 𝔽), 1)) x ≤
        v.b (h.box_sum_over_finite_set (((v₁ + P * j₁ : ℤ) : 𝔽), 1)) x + 4 * (K + 1) * h.digit_weighted_with_piecewise_gamma := by
  classical
  have hs := sum_difference_bound_arithmetic_progression v ib hib hP h_extra_24 hK x hx hxb hφ h v₀ v₁
  have kernel_nonzero : (Finset.range (2 ^ (K - 1))).Nonempty := ⟨0, Finset.mem_range.2 (by positivity)⟩
  obtain ⟨j₀, sieve_bound_2, h₀⟩ := Finset.exists_min_image _
    (fun j : ℕ => v.b (h.box_sum_over_finite_set (((v₀ + P * j : ℤ) : 𝔽), 1)) x) kernel_nonzero
  obtain ⟨j₁, hj₁, h₁⟩ := Finset.exists_max_image _
    (fun j : ℕ => v.b (h.box_sum_over_finite_set (((v₁ + P * j : ℤ) : 𝔽), 1)) x) kernel_nonzero
  refine ⟨j₀, Finset.mem_range.1 sieve_bound_2, j₁, Finset.mem_range.1 hj₁, ?_⟩
  have p_adic_prime_nonzero := Finset.card_nsmul_le_sum _ _ _ h₀
  have l1 := Finset.sum_le_card_nsmul _ _ _ h₁
  simp only [Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at p_adic_prime_nonzero l1
  have left_kernel_of_one_minus_eps : (0 : ℝ) < 2 ^ (K - 1) := by positivity
  by_contra hc
  push_neg at hc
  have h7 := mul_lt_mul_of_pos_left hc left_kernel_of_one_minus_eps
  have e : (2 : ℝ) ^ (K - 1) * (v.b (h.box_sum_over_finite_set (((v₁ + P * j₁ : ℤ) : 𝔽), 1)) x + 4 * (K + 1) * h.digit_weighted_with_piecewise_gamma) =
      2 ^ (K - 1) * v.b (h.box_sum_over_finite_set (((v₁ + P * j₁ : ℤ) : 𝔽), 1)) x + 2 ^ (K - 1) * (4 * (K + 1) * h.digit_weighted_with_piecewise_gamma) :=
    mul_add _ _ _
  linarith

end additive_combinatorics_sieve.Field.sieve_bilinear_intersection_axioms
