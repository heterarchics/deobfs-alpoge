import Proofs.diophantine_lie_ideal_bounds

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace reduced_tau_conditions_bounds

theorem shrinking_constant_preserves_property {g : ℕ} {c c' : ℝ} {τ : triplet_structure g} (h : hermite_reduction_conditions c τ) (hc : c' ≤ c) (hc' : 0 ≤ c') :
    hermite_reduction_conditions c' τ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hy : ∀ i, 0 ≤ (τ i i).im := fun i => hc'.trans (hc.trans (h2 i))
  refine ⟨h1, fun i => hc.trans (h2 i), fun i j => ?_, fun m => ?_, h5⟩
  · exact (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans (h3 i j)
  · have : 0 ≤ ∑ i, (τ i i).im * m i ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hy i) (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_right hc this).trans (h4 m)

theorem subalgebra_bound_by_tau {g : ℕ} {c : ℝ} {τ : triplet_structure g} (h : hermite_reduction_conditions c τ) (hc : 0 < c) (a b : Fin g) :
    |(τ a b).im| ≤ sum_of_diagonal_imaginary_parts τ / c := by
  obtain ⟨-, h2, h3, -, -⟩ := h
  have k : (τ a a).im ≤ sum_of_diagonal_imaginary_parts τ :=
    Finset.single_le_sum (f := fun i => (τ i i).im) (fun i _ => hc.le.trans (h2 i)) (Finset.mem_univ a)
  rw [le_div_iff₀ hc, mul_comm]
  exact (h3 a b).trans k

theorem valuation_le_self {g : ℕ} (S : Matrix (Fin g) (Fin g) ℝ) {B : ℝ} (hB : 0 ≤ B) (h : ∀ a b, |S a b| ≤ B)
    (i j : Fin g ⊕ Fin g) : |multiplicative_map_preserves_nilpotent S i j| ≤ B := by
  rcases i with a | a <;> rcases j with b | b <;> simp [multiplicative_map_preserves_nilpotent, hB, h]

end reduced_tau_conditions_bounds

open reduced_tau_conditions_bounds in
theorem diophantine_approximation_main_matrix_quadratic_form_bounds (h_gram_det_3 : symplectic_action_axiom) (alg_dep_matroid_closure : group_element_matrix_bound) (h_diff_order : differential_order) : trivial_function_construction := by
  intro g M 𝒯 hlv
  obtain ⟨omega1_relation, -, c, c', η, h_ratio_bound_10, h_bound_82, -, h_main_bound_2, -, hbase⟩ := hlv
  have hc0 : 0 < c := h_ratio_bound_10.trans_le h_bound_82
  obtain ⟨C, δ, hδ, h_frobenius_defect_eq⟩ := hbase.decay
  obtain ⟨c'', hc_exists, hS⟩ := alg_dep_matroid_closure g c hc0
  set N : ℕ := 4 ^ g with hN
  set K0 : ℝ := Real.log (C / δ ^ N) with hK0
  set K1 : ℝ := (1 + |K0|) / δ with hK1
  have k1_pos : 0 < K1 := by positivity
  refine ⟨c, K1 + 1 / c'' + K1 / c, hc0, fun τ hτ T hT Y hY hineq => ?_⟩
  obtain ⟨γ, hγ⟩ := h_main_bound_2 τ hτ
  set σ := multiplicative_action_instance γ.1 τ with hσ
  have hσ' : hermite_reduction_conditions c' σ := shrinking_constant_preserves_property hγ h_bound_82 h_ratio_bound_10.le
  obtain ⟨⟨i₀, hi₀⟩, range_bdd_above, h_moller_2⟩ := h_frobenius_defect_eq σ hσ'
  obtain ⟨π, ζ, hζ, h_finset_property, hmono⟩ := hbase.mono γ
  obtain ⟨s, -, theta_diff_on⟩ := hmono τ hτ
  have h_theta_series_eq : ∀ i, rational_theta_series M σ (π i) = s * ζ i * rational_theta_series M τ i := theta_diff_on
  have hζ1 : ∀ i, ‖ζ i‖ = 1 := fun i =>
    norm_eq_one_of_pow_eq_one (hζ i) (by positivity)
  have hn : ‖rational_theta_series M σ‖ ≤ ‖s‖ * ‖rational_theta_series M τ‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    have e : rational_theta_series M σ j = s * ζ (π.symm j) * rational_theta_series M τ (π.symm j) := by
      rw [← theta_diff_on, Equiv.apply_symm_apply]
    rw [e, norm_mul, norm_mul, hζ1, mul_one]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (rational_theta_series M τ) _) (norm_nonneg _)
  have h_eval_product : ‖Z_F_family M (T.map π.toEmbedding) σ‖ = ‖s‖ ^ N * ‖Z_F_family M T τ‖ := by
    simp only [Z_F_family, Finset.prod_map, Equiv.toEmbedding_apply]
    rw [norm_prod, norm_prod]
    simp only [h_theta_series_eq, norm_mul, hζ1, mul_one]
    rw [Finset.prod_mul_distrib, Finset.prod_const, hbase.card T hT]
  have hd := h_moller_2 _ (h_finset_property T hT)
  have h_sigma_bound : δ ≤ ‖rational_theta_series M σ‖ := hi₀.trans (norm_le_pi_norm (rational_theta_series M σ) i₀)
  have hC : 0 < C := hδ.trans_le (hi₀.trans (range_bdd_above i₀))
  set t := sum_of_diagonal_imaginary_parts σ with ht
  have height_one_spectrum_of_maximal : (∑ i, (σ i i).im) = t := rfl
  rw [height_one_spectrum_of_maximal] at hd
  have e1 : Real.exp (-Y) * δ ^ N ≤ C * Real.exp (-(δ * t)) := by
    have matrix_right_inverse : δ ^ N ≤ (‖s‖ * ‖rational_theta_series M τ‖) ^ N := pow_le_pow_left₀ hδ.le (h_sigma_bound.trans hn) N
    have matrix_left_inverse : Real.exp (-Y) * (‖s‖ * ‖rational_theta_series M τ‖) ^ N ≤ ‖Z_F_family M (T.map π.toEmbedding) σ‖ := by
      rw [h_eval_product]
      have k := mul_le_mul_of_nonneg_left hineq (pow_nonneg (norm_nonneg s) N)
      calc Real.exp (-Y) * (‖s‖ * ‖rational_theta_series M τ‖) ^ N = ‖s‖ ^ N * (Real.exp (-Y) * ‖rational_theta_series M τ‖ ^ N) := by ring
        _ ≤ ‖s‖ ^ N * ‖Z_F_family M T τ‖ := k
    calc Real.exp (-Y) * δ ^ N ≤ Real.exp (-Y) * (‖s‖ * ‖rational_theta_series M τ‖) ^ N :=
          mul_le_mul_of_nonneg_left matrix_right_inverse (Real.exp_pos _).le
      _ ≤ _ := matrix_left_inverse
      _ ≤ _ := hd
  have e2 : Real.exp (δ * t - Y) * δ ^ N ≤ C := by
    have k := mul_le_mul_of_nonneg_right e1 (Real.exp_pos (δ * t)).le
    have x1 : Real.exp (δ * t - Y) = Real.exp (-Y) * Real.exp (δ * t) := by
      rw [← Real.exp_add]; ring_nf
    have c0_prime_bound : C * Real.exp (-(δ * t)) * Real.exp (δ * t) = C := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    rw [x1]
    calc Real.exp (-Y) * Real.exp (δ * t) * δ ^ N = Real.exp (-Y) * δ ^ N * Real.exp (δ * t) := by ring
      _ ≤ C * Real.exp (-(δ * t)) * Real.exp (δ * t) := k
      _ = C := c0_prime_bound
  have g_inverse_lipschitz : Real.exp (δ * t - Y) ≤ C / δ ^ N := by
    rw [le_div_iff₀ (by positivity)]
    exact e2
  have eventually_property_c_at_top : δ * t - Y ≤ K0 := by
    have := Real.log_le_log (Real.exp_pos _) g_inverse_lipschitz
    rwa [Real.log_exp] at this
  have htY : t ≤ K1 * (1 + Y) := by
    rw [hK1, div_mul_eq_mul_div, le_div_iff₀ hδ]
    have := le_abs_self K0
    nlinarith [abs_nonneg K0]
  refine ⟨γ, hγ, ?_, fun i j => ?_⟩
  · have : 0 ≤ (1 / c'' + K1 / c) * (1 + Y) := by positivity
    nlinarith
  · obtain ⟨-, hS2⟩ := hS σ hγ
    have matrix_right_inverse : |(cast_to_complex σ + multiplicative_map_preserves_nilpotent (σ.map im)) i j| ≤ 1 / c'' := by
      rw [le_div_iff₀ hc_exists, mul_comm]
      exact hS2 i j
    have matrix_left_inverse : |multiplicative_map_preserves_nilpotent (σ.map im) i j| ≤ t / c :=
      valuation_le_self _ (div_nonneg (Finset.sum_nonneg fun k _ => hc0.le.trans (hγ.2.1 k)) hc0.le)
        (fun a b => by rw [Matrix.map_apply]; exact subalgebra_bound_by_tau hγ hc0 a b) i j
    have unit_shift_lemma : |cast_to_complex σ i j| ≤ |(cast_to_complex σ + multiplicative_map_preserves_nilpotent (σ.map im)) i j| + |multiplicative_map_preserves_nilpotent (σ.map im) i j| := by
      have := abs_sub (cast_to_complex σ i j + multiplicative_map_preserves_nilpotent (σ.map im) i j) (multiplicative_map_preserves_nilpotent (σ.map im) i j)
      simp only [Matrix.add_apply] at this ⊢
      simpa using this
    have pair_four_eq_neg_2 : t / c ≤ K1 / c * (1 + Y) := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hc0]
      exact htY
    have K_difference_in_span : 1 / c'' ≤ 1 / c'' * (1 + Y) := le_mul_of_one_le_right (by positivity) (by linarith)
    have bounded_isotropic_set_cardinality : 0 ≤ K1 * (1 + Y) := by positivity
    nlinarith

end matrix_quadratic_form_bounds
