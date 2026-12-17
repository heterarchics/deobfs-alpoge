import Proofs.diophantine_lie_ideal_bounds

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace reduced_tau_conditions_bounds

theorem shrinking_constant_preserves_property {g : ℕ} {c c' : ℝ} {τ : valuation_ring_structure g} (h : hermite_reduction_conditions c τ) (hc : c' ≤ c) (hc' : 0 ≤ c') :
    hermite_reduction_conditions c' τ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hy : ∀ i, 0 ≤ (τ i i).im := fun i => hc'.trans (hc.trans (h2 i))
  refine ⟨h1, fun i => hc.trans (h2 i), fun i j => ?_, fun m => ?_, h5⟩
  · exact (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans (h3 i j)
  · have : 0 ≤ ∑ i, (τ i i).im * m i ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hy i) (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_right hc this).trans (h4 m)

theorem imaginary_part_bound_reduced_tau_conditions_bounds {g : ℕ} {c : ℝ} {τ : valuation_ring_structure g} (h : hermite_reduction_conditions c τ) (hc : 0 < c) (a b : Fin g) :
    |(τ a b).im| ≤ sum_of_diagonal_imaginary_parts τ / c := by
  obtain ⟨-, h2, h3, -, -⟩ := h
  have k : (τ a a).im ≤ sum_of_diagonal_imaginary_parts τ :=
    Finset.single_le_sum (f := fun i => (τ i i).im) (fun i _ => hc.le.trans (h2 i)) (Finset.mem_univ a)
  rw [le_div_iff₀ hc, mul_comm]
  exact (h3 a b).trans k

theorem valuation_le_self {g : ℕ} (S : Matrix (Fin g) (Fin g) ℝ) {B : ℝ} (hB : 0 ≤ B) (h : ∀ a b, |S a b| ≤ B)
    (i j : Fin g ⊕ Fin g) : |nil_list S i j| ≤ B := by
  rcases i with a | a <;> rcases j with b | b <;> simp [nil_list, hB, h]

end reduced_tau_conditions_bounds

open reduced_tau_conditions_bounds in
theorem diophantine_approximation_main_matrix_quadratic_form_bounds (h_gram_det : inductive_hypothesis) (alg_dep_matroid_closure : root_counting_bound) (h_diff_order : index_type_option) : diophantine_approximation_property_matrix_quadratic_form_bounds_3 := by
  intro g M 𝒯 hlv
  obtain ⟨omega1_relation, -, c, c', η, h_ratio_bound_5, h_bound_94, -, h_main_bound_3, -, hbase⟩ := hlv
  have hc0 : 0 < c := h_ratio_bound_5.trans_le h_bound_94
  obtain ⟨C, δ, hδ, h_frobenius_defect_eq⟩ := hbase.decay
  obtain ⟨c'', hc_exists_2, hS⟩ := alg_dep_matroid_closure g c hc0
  set N : ℕ := 4 ^ g with hN
  set K0 : ℝ := Real.log (C / δ ^ N) with hK0
  set K1 : ℝ := (1 + |K0|) / δ with hK1
  have k1_pos : 0 < K1 := by positivity
  refine ⟨c, K1 + 1 / c'' + K1 / c, hc0, fun τ hτ T hT Y hY hineq => ?_⟩
  obtain ⟨γ, hγ⟩ := h_main_bound_3 τ hτ
  set σ := H_det_one γ.1 τ with hσ
  have hσ' : hermite_reduction_conditions c' σ := shrinking_constant_preserves_property hγ h_bound_94 h_ratio_bound_5.le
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
  have h_eval_product : ‖chi_extended M (T.map π.toEmbedding) σ‖ = ‖s‖ ^ N * ‖chi_extended M T τ‖ := by
    simp only [chi_extended, Finset.prod_map, Equiv.toEmbedding_apply]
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
    have nat_index_eq : δ ^ N ≤ (‖s‖ * ‖rational_theta_series M τ‖) ^ N := pow_le_pow_left₀ hδ.le (h_sigma_bound.trans hn) N
    have pair_two_eq_add : Real.exp (-Y) * (‖s‖ * ‖rational_theta_series M τ‖) ^ N ≤ ‖chi_extended M (T.map π.toEmbedding) σ‖ := by
      rw [h_eval_product]
      have k := mul_le_mul_of_nonneg_left hineq (pow_nonneg (norm_nonneg s) N)
      calc Real.exp (-Y) * (‖s‖ * ‖rational_theta_series M τ‖) ^ N = ‖s‖ ^ N * (Real.exp (-Y) * ‖rational_theta_series M τ‖ ^ N) := by ring
        _ ≤ ‖s‖ ^ N * ‖chi_extended M T τ‖ := k
    calc Real.exp (-Y) * δ ^ N ≤ Real.exp (-Y) * (‖s‖ * ‖rational_theta_series M τ‖) ^ N :=
          mul_le_mul_of_nonneg_left nat_index_eq (Real.exp_pos _).le
      _ ≤ _ := pair_two_eq_add
      _ ≤ _ := hd
  have e2 : Real.exp (δ * t - Y) * δ ^ N ≤ C := by
    have k := mul_le_mul_of_nonneg_right e1 (Real.exp_pos (δ * t)).le
    have x1 : Real.exp (δ * t - Y) = Real.exp (-Y) * Real.exp (δ * t) := by
      rw [← Real.exp_add]; ring_nf
    have C0prime_lower_bound : C * Real.exp (-(δ * t)) * Real.exp (δ * t) = C := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    rw [x1]
    calc Real.exp (-Y) * Real.exp (δ * t) * δ ^ N = Real.exp (-Y) * δ ^ N * Real.exp (δ * t) := by ring
      _ ≤ C * Real.exp (-(δ * t)) * Real.exp (δ * t) := k
      _ = C := C0prime_lower_bound
  have phi_preserves_sum_condition : Real.exp (δ * t - Y) ≤ C / δ ^ N := by
    rw [le_div_iff₀ (by positivity)]
    exact e2
  have bounded_rational_projection_from_linear_map : δ * t - Y ≤ K0 := by
    have := Real.log_le_log (Real.exp_pos _) phi_preserves_sum_condition
    rwa [Real.log_exp] at this
  have htY : t ≤ K1 * (1 + Y) := by
    rw [hK1, div_mul_eq_mul_div, le_div_iff₀ hδ]
    have := le_abs_self K0
    nlinarith [abs_nonneg K0]
  refine ⟨γ, hγ, ?_, fun i j => ?_⟩
  · have : 0 ≤ (1 / c'' + K1 / c) * (1 + Y) := by positivity
    nlinarith
  · obtain ⟨-, hS2⟩ := hS σ hγ
    have nat_index_eq : |(cast_to_complex σ + nil_list (σ.map im)) i j| ≤ 1 / c'' := by
      rw [le_div_iff₀ hc_exists_2, mul_comm]
      exact hS2 i j
    have pair_two_eq_add : |nil_list (σ.map im) i j| ≤ t / c :=
      valuation_le_self _ (div_nonneg (Finset.sum_nonneg fun k _ => hc0.le.trans (hγ.2.1 k)) hc0.le)
        (fun a b => by rw [Matrix.map_apply]; exact imaginary_part_bound_reduced_tau_conditions_bounds hγ hc0 a b) i j
    have pair_three_eq_mul : |cast_to_complex σ i j| ≤ |(cast_to_complex σ + nil_list (σ.map im)) i j| + |nil_list (σ.map im) i j| := by
      have := abs_sub (cast_to_complex σ i j + nil_list (σ.map im) i j) (nil_list (σ.map im) i j)
      simp only [Matrix.add_apply] at this ⊢
      simpa using this
    have pair_four_eq_neg : t / c ≤ K1 / c * (1 + Y) := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hc0]
      exact htY
    have pair_five_eq_inv : 1 / c'' ≤ 1 / c'' * (1 + Y) := le_mul_of_one_le_right (by positivity) (by linarith)
    have bounded_isotropic_set_cardinality : 0 ≤ K1 * (1 + Y) := by positivity
    nlinarith

end matrix_quadratic_form_bounds
