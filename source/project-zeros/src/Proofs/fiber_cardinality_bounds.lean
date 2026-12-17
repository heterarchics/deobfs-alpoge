module

public import Proofs.special_embedding_existence
public import Proofs.spectral_approximation_main

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.structured_embedding_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_decomposition_construction
open additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_decomposition_construction.pair_extension_independence spectral_character_approximation.main_structure_spectral_character_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (E : main_structure_spectral_character_approximation L)

theorem card_le_Z : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
  have h2 : (2 : ℝ) ≤ (E.p.1.P : ℕ) := by exact_mod_cast (E.p.1.P).2.two_le
  have h₁ : (Fintype.card E.w.D : ℝ) < 2 ^ Fintype.card E.w.D := by exact_mod_cast Nat.lt_two_pow_self
  have h₂ : (2 : ℝ) ^ Fintype.card E.w.D ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D :=
    pow_le_pow_left₀ (by norm_num) h2 _
  linarith [E.pow_le]

theorem sc_Y_component_nonneg : 0 ≤ E.sc.Y := by
  obtain ⟨P, hP⟩ : E.sc.ω.S.Nonempty :=
    Finset.nonempty_of_sum_ne_zero (f := E.sc.ω.w) (by rw [E.sc.ω.gaussian_sum_one_dim_bound]; norm_num)
  exact (Nat.cast_nonneg _).trans (E.sc.scaled_component_has P hP).2

theorem Q_le_top {m Q : ℕ} (hQ : E.good_norm_condition m 0 Q) : Q ≤ E.top := by
  rcases hQ.2.2 with h | h
  · have lo_sq_bound : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
    exact (Nat.le_mul_of_pos_right Q lo_sq_bound).trans h
  · exact h.le

theorem bound_d_log_sd_le_T_cubed {m Q : ℕ} [NeZero Q] (hQ : E.good_norm_condition m 0 Q) :
    (Fintype.card E.w.D : ℝ) * Real.log Q ≤ 2 * E.Z ^ 6 := by
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have hP : (1 : ℝ) ≤ E.P := by exact_mod_cast (E.p.1.P).2.one_lt.le
  have h_log_height_nonneg_2 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have h_matrix_eq_3 : (Q : ℝ) ≤ (E.P : ℝ) ^ ⌈E.Z ^ 5⌉₊ := by
    have := Q_le_top E hQ
    unfold main_structure_spectral_character_approximation.top at this
    exact_mod_cast this
  have h_log_eq : Real.log Q ≤ ⌈E.Z ^ 5⌉₊ * Real.log E.P := by
    rw [← Real.log_pow]; exact Real.log_le_log h_log_height_nonneg_2 h_matrix_eq_3
  have h_log_bound_166 : (Fintype.card E.w.D : ℝ) * Real.log E.P ≤ Real.log E.Z := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos (by linarith) _) E.pow_le
  have h_l_ne_zero_2 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h_root_subfield : 0 ≤ Real.log E.P := Real.log_nonneg hP
  have moller_character_formula : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
  have hc : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hc0 : (0 : ℝ) ≤ ⌈E.Z ^ 5⌉₊ := Nat.cast_nonneg _
  calc (Fintype.card E.w.D : ℝ) * Real.log Q ≤ Fintype.card E.w.D * (⌈E.Z ^ 5⌉₊ * Real.log E.P) :=
        mul_le_mul_of_nonneg_left h_log_eq moller_character_formula
    _ = ⌈E.Z ^ 5⌉₊ * (Fintype.card E.w.D * Real.log E.P) := by ring
    _ ≤ (E.Z ^ 5 + 1) * E.Z := mul_le_mul hc (h_log_bound_166.trans h_l_ne_zero_2) (by positivity) (by positivity)
    _ ≤ 2 * E.Z ^ 6 := by
        have h5 : (1 : ℝ) ≤ E.Z ^ 5 := one_le_pow₀ (by linarith)
        nlinarith [show E.Z ^ 6 = E.Z ^ 5 * E.Z by ring]

theorem card_fiber_le_exp_T {ι : Type} [Fintype ι] [DecidableEq ι] {κ m Q : ℕ} {q : ι → ℕ} [∀ z, NeZero (q z)]
    {x y : ι} (hQ : E.good_norm_condition m 0 Q) (hq : ∀ z, z ≠ x → q z = Q) (hι : (Fintype.card ι : ℝ) ≤ E.Z ^ κ)
    (hZT : E.Z ^ (κ + 7) ≤ E.sc.T) :
    (Fintype.card (dependent_type_on_complement E.w q x y) : ℝ) ≤ Real.exp E.sc.T := by
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have jac_det_field : (1 : ℝ) ≤ E.Z := by linarith
  have hfac : ∀ γ : ne_pair_subtype x y, (Fintype.card (vec_mod_q E.w.D (q γ.1)) : ℝ) ≤ Real.exp (2 * E.Z ^ 6) := by
    intro γ
    have hQ' : NeZero Q := ⟨by rw [← hq γ.1 γ.2.1]; exact NeZero.ne _⟩
    have he : q γ.1 = Q := hq γ.1 γ.2.1
    refine card_bound_via_log ?_
    rw [he]
    exact bound_d_log_sd_le_T_cubed E hQ
  have h_prod_bound : (Fintype.card (ne_pair_subtype x y) : ℝ) ≤ E.Z ^ κ :=
    (Nat.cast_le.mpr (Fintype.card_subtype_le _)).trans hι
  rw [Fintype.card_pi]
  push_cast
  calc (∏ γ : ne_pair_subtype x y, (Fintype.card (vec_mod_q E.w.D (q γ.1)) : ℝ)) ≤ ∏ sum_over_gamma : ne_pair_subtype x y, Real.exp (2 * E.Z ^ 6) :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun γ _ => hfac γ)
    _ = Real.exp (Fintype.card (ne_pair_subtype x y) * (2 * E.Z ^ 6)) := by
        rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
    _ ≤ Real.exp E.sc.T := by
        refine Real.exp_le_exp.mpr ?_
        calc (Fintype.card (ne_pair_subtype x y) : ℝ) * (2 * E.Z ^ 6) ≤ E.Z ^ κ * (E.Z * E.Z ^ 6) :=
              mul_le_mul h_prod_bound (by nlinarith [pow_pos (by linarith : (0:ℝ) < E.Z) 6]) (by positivity) (by positivity)
          _ = E.Z ^ (κ + 7) := by ring
          _ ≤ E.sc.T := hZT

theorem beta_le_j (j : ℕ) : E.g.β ≤ E.exponential_threshold_diophantine_approximation_main_10 j := by
  have beta_ne_zero : 0 < E.g.β := E.g.beta_pos_x
  unfold main_structure_spectral_character_approximation.exponential_threshold_diophantine_approximation_main_10
  exact le_mul_of_one_le_right beta_ne_zero.le (Real.one_le_exp (mul_nonneg (by positivity) E.g.h_eta_pos_4.le))

theorem pos_and_le_one_fiftieth : 0 < E.eta_times_n1_minus_one ∧ E.eta_times_n1_minus_one ≤ 1 / 50 := by
  have hη := E.g.h_eta_pos_4
  have hN1 : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.h_n1_lower_bound
  have scaled_lambda_le := E.eta_lower_bound
  unfold main_structure_spectral_character_approximation.eta_times_n1_minus_one
  constructor
  · exact mul_pos (by linarith) hη
  · have : ((E.N₁ : ℝ) - 1) * E.g.η ≤ E.N₁ * E.g.η := mul_le_mul_of_nonneg_right (by linarith) hη.le
    linarith

theorem times_exp_le_beta_T_sq {j₁ : ℕ} (hj : j₁ < E.alg_closure_zmod_p_unitary_approximation_setup) (hZT : E.Z ≤ E.sc.T) :
    E.exponential_threshold_diophantine_approximation_main_10 j₁ * Real.exp E.eta_times_n1_minus_one ≤ E.g.β * E.sc.T ^ 2 := by
  have hη := E.g.h_eta_pos_4
  have beta_ne_zero : 0 < E.g.β := E.g.beta_pos_x
  have analytic_approx : (1 : ℝ) ≤ E.sc.T := by linarith [E.sc.sc_T_lower_bound]
  have hK : (E.g.K : ℝ) = E.N₁ * E.alg_closure_zmod_p_unitary_approximation_setup := by exact_mod_cast E.frame_K_transformation
  have j_not_in_k : (j₁ : ℝ) + 1 ≤ E.alg_closure_zmod_p_unitary_approximation_setup := by exact_mod_cast hj
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ E.N₁ := Nat.cast_nonneg _
  have h_linear_map_2 : (j₁ : ℝ) * E.N₁ + (E.N₁ - 1) ≤ E.N₁ * E.alg_closure_zmod_p_unitary_approximation_setup := by nlinarith
  have exp_nilpotent_intertiner : (j₁ : ℝ) * E.N₁ * E.g.η + E.eta_times_n1_minus_one ≤ E.g.K * E.g.η := by
    unfold main_structure_spectral_character_approximation.eta_times_n1_minus_one
    rw [hK]
    have := mul_le_mul_of_nonneg_right h_linear_map_2 hη.le
    linarith
  have opaque_proposition_trivial_proof : Real.exp (E.g.K * E.g.η) ≤ E.sc.T := E.exp_neg_keta_le_three_pow.trans hZT
  calc E.exponential_threshold_diophantine_approximation_main_10 j₁ * Real.exp E.eta_times_n1_minus_one = E.g.β * Real.exp ((j₁ : ℝ) * E.N₁ * E.g.η + E.eta_times_n1_minus_one) := by
        rw [main_structure_spectral_character_approximation.exponential_threshold_diophantine_approximation_main_10, Real.exp_add]; ring
    _ ≤ E.g.β * Real.exp (E.g.K * E.g.η) := by gcongr
    _ ≤ E.g.β * E.sc.T := by gcongr
    _ ≤ E.g.β * E.sc.T ^ 2 := by
        gcongr
        calc E.sc.T = E.sc.T * 1 := (mul_one _).symm
          _ ≤ E.sc.T * E.sc.T := by gcongr
          _ = E.sc.T ^ 2 := (sq _).symm

theorem exp_le_k_one_minus_inv_T {k : ℝ} (hk : 2 ≤ k) : Real.exp E.eta_times_n1_minus_one ≤ k * (1 - 1 / E.sc.T) := by
  obtain ⟨h_last_bound_3, l_ne_one⟩ := pos_and_le_one_fiftieth E
  have hT := E.sc.sc_T_lower_bound
  have he := Real.add_one_le_exp (-E.eta_times_n1_minus_one)
  have hep := Real.exp_pos E.eta_times_n1_minus_one
  have hmul : Real.exp E.eta_times_n1_minus_one * Real.exp (-E.eta_times_n1_minus_one) = 1 := by rw [← Real.exp_add]; simp
  have h1 : Real.exp E.eta_times_n1_minus_one ≤ 50 / 49 := by nlinarith
  have hTi : 1 / E.sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hT
  have h3 : 2 * (1 - 1 / E.sc.T) ≤ k * (1 - 1 / E.sc.T) := mul_le_mul_of_nonneg_right hk (by linarith)
  linarith

end spectral_character_approximation.structured_embedding_approximation

end
