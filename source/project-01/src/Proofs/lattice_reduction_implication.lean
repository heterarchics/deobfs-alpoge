import Proofs.equiv_polynomial_axioms
import Proofs.height_reduction_main

set_option autoImplicit false
noncomputable section
namespace ideal_saturation_main_theorems.E
open MvPolynomial NumberField Module
open derivation_frame_existence (bounded_growth_embeddings size_bound_class)
open derivation_frame_existence.primcodable_structure (mollified_bound)

theorem chain_of_implications_to_combined_lattice_reduction : auxiliary_data_spectral_sl2_analytic → environment_bundle → monotone_majorization → matrix_action_coefficient_bound → e_lattice_reduction_existence → e_lattice_reduction_dual → e_lattice_reduction_complement → e_combined_lattice_reduction := by
  rintro o e cm ⟨h_comp_bound_3, pair_four_eq_neg, h4⟩ ⟨G₂, pair_two_eq_add, h2⟩ ⟨G₃, pair_three_eq_mul, h3⟩ ⟨G₁, nat_index_eq, h1⟩
  have lower_half_digit := o.matrix_substitution_polynomial
  obtain ⟨g₁, pair_five_eq_inv, equiv_fin_to_finsupp, le⟩ := cm G₁ nat_index_eq
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((e.closure_under_arithmetic_2 _ _).2 a b).1
  have khatri_rao_transpose : Computable fun σ => h_comp_bound_3 σ + g₁ σ + G₃ σ + G₂ σ + σ + 2 := ad (ad (ad (ad (ad pair_four_eq_neg pair_five_eq_inv) pair_three_eq_mul) pair_two_eq_add) Computable.id) (Computable.const 2)
  refine ⟨G₁, nat_index_eq, _, ((e.closure_under_arithmetic_2 _ _).2 khatri_rao_transpose khatri_rao_transpose).2.1, ?_⟩
  intro σ s N n d a b K _ _ F hσ ha hF hb M H hM H1 hG ge
  have a1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have a2 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have hX := one_le_mul_of_one_le_of_one_le a1 a2
  have hH := one_le_mul_of_one_le_of_one_le hX H1
  have sum_type_cardinality_bound : |(discr K : ℝ)| ≤ (M : ℝ) * |(discr K : ℝ)| * H :=
    (le_mul_of_one_le_left (abs_nonneg _) a1).trans (le_mul_of_one_le_right (zero_le_one.trans hX) H1)
  obtain ⟨g, hg⟩ := h2 σ s N n d a b K F hσ ha hF M H hM H1 hG ge
  have r1 : 1 ≤ finrank ℚ K := finrank_pos
  generalize (M : ℝ) * |(discr K : ℝ)| * H = X at sum_type_cardinality_bound hH hg ⊢
  have B := fun c c' k => e.computable_height_bound_3 c c' _ (finrank ℚ K) k X X r1 hH
  have box_power : ∀ c, 1 ≤ mollified_bound c (finrank ℚ K) X := fun c => hH.trans (B c 0 0).1
  have index_three : ∀ c, 0 ≤ mollified_bound c (finrank ℚ K) X := fun c => zero_le_one.trans (box_power c)
  have monotone_in_exponent_height_place_bounds_3 : ∀ c c', c ≤ c' → mollified_bound c (finrank ℚ K) X ≤ mollified_bound c' (finrank ℚ K) X := fun c c' l => (B c c' 0).2.2.1 l le_rfl le_rfl
  have span_2 := fun c c' => ((B c c' 1).2.2.2.2.2.2.1 (one_mul _).ge).1
  obtain ⟨D, norm_quotient_bound, analytic_box_measure_dynamics, io⟩ := h3 σ s N n d a b K F hσ ha hF hb M g _ (box_power _) hG hg
  obtain ⟨γ, t, t0, t1, h_gamma_bound_2, hγ⟩ := h1 N N le_rfl K M D g norm_quotient_bound io
  refine ⟨g * γ, t, t0, t1, h_gamma_bound_2, fun α => ?_⟩
  have hF' := (((o.h_invariance_props s N n d a b K F).1 hF).1 g).1
  replace analytic_box_measure_dynamics := analytic_box_measure_dynamics.trans (span_2 _ _)
  have D1 : (1 : ℝ) ≤ D := by exact_mod_cast norm_quotient_bound
  have H1_pi_plus_terms_le_exp_T := (mul_le_mul analytic_box_measure_dynamics (sum_type_cardinality_bound.trans (B 0 0 0).1) (abs_nonneg _) (index_three _)).trans (B _ 0 0).2.2.2.1
  have cp_log_q_times_H1_pi_le_q_times := ((e.computable_height_bound_3 (G₁ N) (g₁ σ) _ _ 0 _ _ r1 (one_le_mul_of_one_le_of_one_le D1 a2)).2.2.1 ((le N).trans (equiv_fin_to_finsupp (by omega))) le_rfl H1_pi_plus_terms_le_exp_T).trans (span_2 _ _)
  have q := (h4 σ s N n d a b K _ hσ ha hF' _ (box_power _)).1 ((D : K) • γ.val) (fun α => height_bounds_reduction.mono (hg α) (monotone_in_exponent_height_place_bounds_3 _ _ (by omega))) (fun i j => height_bounds_reduction.mono (hγ i j) cp_log_q_times_H1_pi_le_q_times) α
  replace q := height_bounds_reduction.mono q ((mul_le_mul (B 0 0 _).2.1 (B _ 0 _).2.2.2.2.1 (pow_nonneg (index_three _) _) (index_three _)).trans (B _ _ 0).2.2.2.1)
  rw [((lower_half_digit s N K _).2.2.2.1 d hF'.additive_map_vanishes_on_closure).2.1, (lower_half_digit s N K F).2.1, coeff_C_mul, ← Nat.cast_pow, ← Units.val_mul] at q
  have n1 : (s + 1) * d ≤ (σ + 1) * σ := Nat.mul_le_mul (by omega) (by omega)
  have real_combined_power_bound : ∀ A, 2 * A + 4 + (σ + 1) * σ ≤ (A + σ + 2) * (A + σ + 2) := fun A => by nlinarith [Nat.zero_le (A * A), Nat.zero_le (A * σ)]
  have degree_triple := real_combined_power_bound (h_comp_bound_3 σ + g₁ σ + G₃ σ + G₂ σ)
  refine ⟨⟨_, pow_pos norm_quotient_bound _, ?_, q.1⟩, fun ι => le_trans ?_ ((q.2 ι).trans (monotone_in_exponent_height_place_bounds_3 _ _ (le_trans (by omega) degree_triple)))⟩
  · rw [Nat.cast_pow]
    exact (pow_le_pow_left₀ D.cast_nonneg analytic_box_measure_dynamics _).trans ((B _ 0 _).2.2.2.2.1.trans (monotone_in_exponent_height_place_bounds_3 _ _ (le_trans (by omega) degree_triple)))
  · rw [map_mul, norm_mul, map_natCast, Complex.norm_natCast]
    exact le_mul_of_one_le_left (norm_nonneg _) (Nat.one_le_cast.2 (pow_pos norm_quotient_bound _))

end ideal_saturation_main_theorems.E
