module

public import Proofs.spectral_frame_parameters
public import Proofs.cell_distance_bound
public import Proofs.approximation_bound_zeta
public import Proofs.inner_product_shift_bound
public import Proofs.weighted_integral_cone
import Proofs.bilinear_integral_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.rational_approximation_bounds_2

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation

private theorem antitone_in_c_sieve_weight_fiber_structure_3 {c c' : ℕ} (hcc : c ≤ c') {sc : sieve_parameter_context} {g : Parameters} (h : main_hypothesis_bundle_main_sieve_estimate c' sc g) : main_hypothesis_bundle_main_sieve_estimate c sc g := by
  obtain ⟨⟨he, hτ⟩, hK, k_eta_bound_2, h_bound_122, term_rcuemq, h_beta_lattice, hlo, volume_real_thin_eq, hY⟩ := h
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.sc_T_lower_bound
  have house_pow_le_pow_house : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ analytic_approx hcc
  have h_product_ge_one : (1 : ℝ) ≤ g.β * sc.T := by
    have : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ analytic_approx) h_bound_122
    nlinarith
  have c_power_form : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ h_product_ge_one hcc
  have hpos : 0 < sc.T ^ c := pow_pos (by linarith) c
  refine ⟨⟨le_trans he (inv_anti₀ hpos house_pow_le_pow_house), hτ⟩, hK, k_eta_bound_2, le_trans house_pow_le_pow_house h_bound_122, le_trans c_power_form term_rcuemq,
    le_trans c_power_form h_beta_lattice, hlo, ?_, hY⟩
  intro P hP
  obtain ⟨h1, h2⟩ := volume_real_thin_eq P hP
  refine ⟨h1, le_trans h2 ?_⟩
  have hl : (0 : ℝ) ≤ (⌊sc.lo⌋₊ : ℝ) := Nat.cast_nonneg _
  have : (sc.T ^ c')⁻¹ ≤ (sc.T ^ c)⁻¹ := inv_anti₀ hpos house_pow_le_pow_house
  nlinarith

private theorem rational_inequality_bound_a {T s r : ℝ} (hs : 10 ≤ s) (hT : T = s ^ 2) (hr : r ≤ 3 / 2 * s) :
    (2 / T + 10 / T * (6 * r + 10 / T)) / 2 ≤ 100 / s := by
  subst hT
  have hs0 : 0 < s := by linarith
  have he : (2 / s ^ 2 + 10 / s ^ 2 * (6 * r + 10 / s ^ 2)) / 2 = (s ^ 2 + 30 * r * s ^ 2 + 50) / s ^ 4 := by
    field_simp
    ring
  rw [he, div_le_div_iff₀ (by positivity) hs0]
  have h3 : 0 ≤ s ^ 3 := by positivity
  have h1 := mul_le_mul_of_nonneg_right hr h3
  nlinarith [mul_le_mul_of_nonneg_right hs h3, mul_le_mul_of_nonneg_left hs (le_of_lt hs0)]

private theorem rational_inequality_bound_b {T s r : ℝ} (hs : 10 ≤ s) (hT : T = s ^ 2) (hr : r ≤ 3 / 2 * s) :
    2 / T + 4 * (10 / T) * r ≤ 100 / s := by
  subst hT
  have hs0 : 0 < s := by linarith
  have he : 2 / s ^ 2 + 4 * (10 / s ^ 2) * r = (2 + 40 * r) / s ^ 2 := by
    field_simp
    ring
  rw [he, div_le_div_iff₀ (by positivity) hs0]
  nlinarith [mul_le_mul_of_nonneg_right hr (le_of_lt hs0)]

private theorem sqrt_upper_bound_rational_approximation_bounds_4 {x T : ℝ} (hx : 0 ≤ x) (h : x ^ 2 ≤ 8 * T) : x ≤ 2 * Real.sqrt (2 * T) := by
  calc x = Real.sqrt (x ^ 2) := (Real.sqrt_sq hx).symm
    _ ≤ Real.sqrt (8 * T) := Real.sqrt_le_sqrt h
    _ = 2 * Real.sqrt (2 * T) := by
      rw [show (8 : ℝ) * T = 2 ^ 2 * (2 * T) by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

theorem main_approximation_bound_rational_approximation_bounds_4 (hH : uniform_nonempty_property) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : main_construction_data_additive_combinatorics_sieve), isometry_on_units w.A →
    ∀ (sc : sieve_parameter_context) (g : Parameters) (S z : ℝ), approx_condition_D c sc g S z →
    ∀ (a : ℕ → ℝ → ℝ≥0), g.consistent_weighting a → ∀ (q : ℕ) [NeZero q], Real.log q ≤ z →
    ∀ (J : w.field_sieve_data sc q a) (M : ℕ), (q : ℝ) * (g.β * sc.T) ^ c ≤ M → Real.log M + z ≤ sc.T / 2 →
      (∀ (Q : ℕ) [NeZero Q], M ≤ Q → Q ≤ M * q → Nonempty (w.field_sieve_data sc Q a)) →
    ∀ (q' : ℕ) [NeZero q'], (5 : ℝ) ^ sc.n * sc.T ^ c ≤ q' →
    ∀ ζ' : structure_with_cell_distance_bound w sc q' a,
      (∀ X : product_finite_type → ZMod q', uniform_random_variable X → |norm_from_origin (ζ'.Y X) ^ 2 - weighted_integral_sum_additive_combinatorics_sieve sc.n a a| ≤ 1 / sc.T) →
    ∀ (ceiling_of_N : ℕ) [NeZero ceiling_of_N], (∀ P ∈ sc.ω.S, Nat.Coprime ceiling_of_N P) →
      (ceiling_of_N : ℝ) * q' * (g.β * sc.T) ^ (2 * c) ≤ q →
    ∀ (X₁ : product_finite_type → ZMod q) (E : product_finite_type → ZMod ceiling_of_N) (X' : product_finite_type → ZMod q'), uniform_random_variable (fun o => (X₁ o, E o, X' o)) →
      |inner_product_form (J.Y fun o => X₁ o + ((E o).val : ZMod q) + ((ceiling_of_N * (X' o).val : ℕ) : ZMod q))
                          (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair X₁ E))| ≤ 100 / Real.sqrt sc.T ∧
      ∀ ρ : ℝ≥0, 1 ≤ ρ →
        dist ((J.Y fun o => X₁ o + ((E o).val : ZMod q) + ((ceiling_of_N * (X' o).val : ℕ) : ZMod q)) ⊞₂
            ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair X₁ E))
          (ζ'.Y X' ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair X₁ E)) ^ 2 ≤ 100 / Real.sqrt sc.T := by
  obtain ⟨cd, hcd⟩ := spectral_character_approximation.jacobian_chart_compatibility_lifting.main_approximation_bound_zeta_approximation_and_discrepancy hH
  refine ⟨cd + 3, ?_⟩
  intro c hc w hI sc g S z h_card_bound_14 a ht q _ hqz J M hM h_m_le_z adjoin_le_sup q' _ hq' ζ' hζ' ceiling_of_N _ h_n_inl h_log_le_transfer X₁ E X' hU
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have h_bound_122 : sc.T ^ c ≤ g.β := h_card_bound_14.beta_T_bounds.2.2.2.1
  have h_weight_bound_12 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ analytic_approx
  have beta_in_t : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have h_height_bound_6 : (100 : ℝ) ≤ S := le_trans h_card_bound_14.h_z_lower_bound h_card_bound_14.kappa_z_bound
  have hS2 : S ^ 2 ≤ sc.T := le_trans (pow_le_pow_right₀ (by linarith) (by omega)) h_card_bound_14.s_bound_t
  have hypothesis_z : z ≤ sc.T / 100 := by nlinarith [h_card_bound_14.kappa_z_bound]
  have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have h_radius : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q')
  have card_pos_inst : (1 : ℝ) ≤ ceiling_of_N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne ceiling_of_N)
  have house_pow_le_pow_house : (g.β * sc.T) ^ cd ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ beta_in_t (by omega)
  have hpow2 : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ (2 * c) := pow_le_pow_right₀ beta_in_t (by omega)
  have one_le_dim_2 : (1 : ℝ) ≤ (g.β * sc.T) ^ c := one_le_pow₀ beta_in_t
  have h_bound_126 : (ceiling_of_N : ℝ) ≤ q := by
    have h1 : (ceiling_of_N : ℝ) ≤ ceiling_of_N * q' * (g.β * sc.T) ^ (2 * c) := by
      have : (1 : ℝ) ≤ q' * (g.β * sc.T) ^ (2 * c) := one_le_mul_of_one_le_of_one_le h_radius (one_le_pow₀ beta_in_t)
      nlinarith
    linarith
  have ceiling_le_q : ceiling_of_N ≤ q := by exact_mod_cast h_bound_126
  have m_pos_2 : (1 : ℝ) ≤ M := le_trans (one_le_mul_of_one_le_of_one_le integral_valued_implies_bounded_denominator one_le_dim_2) hM
  haveI : NeZero M := ⟨by intro h; rw [h] at m_pos_2; norm_num at m_pos_2⟩
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)
  have q_one_le : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have h_ceiling_ge_one : 1 ≤ ceiling_of_N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne ceiling_of_N)
  have h_approx_field : w.field_sieve_data sc M a := (adjoin_le_sup M le_rfl (Nat.le_mul_of_pos_right M q_one_le)).some
  have h_witness_31 : w.field_sieve_data sc (ceiling_of_N * M) a :=
    (adjoin_le_sup (ceiling_of_N * M) (Nat.le_mul_of_pos_left M h_ceiling_ge_one) (by rw [mul_comm M q]; exact Nat.mul_le_mul_right M ceiling_le_q)).some
  have log_sum_bound_3 : Real.log ((ceiling_of_N * M : ℕ) : ℝ) ≤ sc.T / 2 := by
    rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    have := Real.log_le_log (by positivity) h_bound_126
    linarith
  have hsupp : ∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico 0 (0 + g.K), μ ∈ g.pairing_map i := by
    intro j μ hj
    by_contra hno
    apply hj
    refine ht.2 j μ fun i hi hμ => hno ⟨i, ?_, hμ⟩
    simp [hi]
  have k_eta_bound_2 : (g.K : ℝ) * g.η ≤ 1 := by
    have := Real.add_one_le_exp ((g.K : ℝ) * g.η)
    linarith [h_card_bound_14.exp_neg_keta_le_three_pow]
  have exp_nilpotent_intertiner : Real.exp (((g.K : ℕ) : ℝ) * g.η) ≤ ((5 : ℕ) : ℝ) * (1 - 1 / sc.T) := by
    have : 1 / sc.T ≤ 1 / 100 := by gcongr
    have := h_card_bound_14.exp_neg_keta_le_three_pow
    push_cast
    linarith
  have hd := hcd w sc g (antitone_in_c_sieve_weight_fiber_structure_3 (by omega) h_card_bound_14.beta_T_bounds) (house_pow_le_pow_house.trans h_card_bound_14.threshold_bound_5) 5 Nat.prime_five
    (by push_cast; linarith) 0 g.K (by simp) (by simpa using exp_nilpotent_intertiner) a sc.n le_rfl J.iterative_join J.le_one ht hsupp q'
    (by
      have : sc.T ^ cd ≤ sc.T ^ c := pow_le_pow_right₀ analytic_approx (by omega)
      have h5 : (0 : ℝ) ≤ ((5 : ℕ) : ℝ) ^ sc.n := by positivity
      exact le_trans (mul_le_mul_of_nonneg_left this h5) (by exact_mod_cast hq'))
    ζ' ceiling_of_N h_n_inl q
    (by
      have h0 : (0 : ℝ) ≤ ceiling_of_N * q' := by positivity
      exact le_trans (mul_le_mul_of_nonneg_left (house_pow_le_pow_house.trans hpow2) h0) h_log_le_transfer)
    (by linarith) M
    (by
      have h0 : (0 : ℝ) ≤ q := by positivity
      exact le_trans (mul_le_mul_of_nonneg_left house_pow_le_pow_house h0) hM)
    log_sum_bound_3 h_approx_field h_witness_31 J X₁ E X' hU
  have h_bound_56 : uniform_random_variable (shifted_pair X₁ (shifted_pair E X')) := hU
  have hU' : uniform_random_variable (shifted_pair (shifted_pair X₁ E) X') := independent_family_measure.indep_equiv_map h_bound_56 (Equiv.prodAssoc _ _ _).symm
  obtain ⟨norm_inv_two_complex_le_one, hX', hind⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp hU'
  obtain ⟨hX₁, -, h_indep_set⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp h_bound_56
  have h_det_unit : uniform_random_variable fun o => X₁ o + ((E o).val : ZMod q) + ((ceiling_of_N * (X' o).val : ℕ) : ZMod q) := by
    have h := (Indep.rel_update hX₁ h_indep_set fun v : ZMod ceiling_of_N × ZMod q' =>
      Equiv.addRight (((v.1).val : ZMod q) + ((ceiling_of_N * v.2.val : ℕ) : ZMod q))).1
    convert h using 2 with o
    simp [shifted_pair, add_assoc]
  have ha : (J.Y fun o => X₁ o + ((E o).val : ZMod q) + ((ceiling_of_N * (X' o).val : ℕ) : ZMod q)).step_mean = 0 := J.mean _ h_det_unit
  have surj_onto_intermediate : (ζ'.Y X').step_mean = 0 := ζ'.mean _ hX'
  have hfix : stabilizer_of_coloring X' (ζ'.Y X') := ζ'.fix _ hX'
  have h_coeff_vanishes_2 : H (shifted_pair X₁ E) ≤ 2 * sc.T := by
    rw [norm_inv_two_complex_le_one.H, Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    have := Real.log_le_log (by positivity) h_bound_126
    linarith
  have h_ratio_bound_6 : 100 * sc.e * sc.T ≤ 1 / sc.T := by
    have valued_unique_under_divisibility : sc.e ≤ (sc.T ^ c)⁻¹ := h_card_bound_14.beta_T_bounds.1.1
    have h3 : sc.T ^ 3 ≤ sc.T ^ c := pow_le_pow_right₀ analytic_approx (by omega)
    have h_g3_fixed : (sc.T ^ c)⁻¹ ≤ (sc.T ^ 3)⁻¹ := inv_anti₀ (by positivity) h3
    have hee : sc.e * sc.T ≤ (sc.T ^ 3)⁻¹ * sc.T := mul_le_mul_of_nonneg_right (valued_unique_under_divisibility.trans h_g3_fixed) valuation_subring_integral.le
    have fiber_product_construction : (sc.T ^ 3)⁻¹ * sc.T * 100 ≤ 1 / sc.T := by
      rw [show (sc.T ^ 3)⁻¹ * sc.T * 100 = 100 / sc.T ^ 2 by field_simp, div_le_div_iff₀ (by positivity) valuation_subring_integral]
      nlinarith
    nlinarith
  have hg : weighted_integral_sum_additive_combinatorics_sieve sc.n a a ≤ z := by
    have h1 := bilinear_form_bound_additive_combinatorics_sieve_3 (n := sc.n) ht J.le_one J.iterative_join.1
    have h2 : (sc.n : ℝ) * ((g.K : ℝ) * g.η) ≤ z * 1 :=
      mul_le_mul h_card_bound_14.n_le_two_en k_eta_bound_2 (by have := g.h_eta_pos_4; positivity) (by linarith [h_card_bound_14.h_z_lower_bound])
    linarith
  have h_j_le_pow_n := abs_le.mp (main_construction_data_additive_combinatorics_sieve.field_sieve_data.squared_norm_approx_error_bound w J h_det_unit)
  have zeta_norm_one := abs_le.mp (hζ' X' hX')
  have not_in_t1 : 1 / sc.T ≤ 1 := by rw [div_le_one valuation_subring_integral]; exact analytic_approx
  have hna : norm_from_origin (J.Y fun o => X₁ o + ((E o).val : ZMod q) + ((ceiling_of_N * (X' o).val : ℕ) : ZMod q)) ≤
      2 * Real.sqrt (2 * sc.T) := sqrt_upper_bound_rational_approximation_bounds_4 (norm_nonneg_normed_cone_structure_3 _) (by linarith [h_j_le_pow_n.1, h_j_le_pow_n.2, zeta_norm_one.1, zeta_norm_one.2])
  have hnx : norm_from_origin (ζ'.Y X') ≤ 2 * Real.sqrt (2 * sc.T) := sqrt_upper_bound_rational_approximation_bounds_4 (norm_nonneg_normed_cone_structure_3 _) (by linarith [h_j_le_pow_n.1, h_j_le_pow_n.2, zeta_norm_one.1, zeta_norm_one.2])
  have hn : |norm_from_origin (J.Y fun o => X₁ o + ((E o).val : ZMod q) + ((ceiling_of_N * (X' o).val : ℕ) : ZMod q)) ^ 2 -
      norm_from_origin (ζ'.Y X') ^ 2| ≤ 2 / sc.T := by
    have h_ramsey_bound : 2 / sc.T = 1 / sc.T + 1 / sc.T := by ring
    rw [abs_le, h_ramsey_bound]; constructor <;> linarith [h_j_le_pow_n.1, h_j_le_pow_n.2, zeta_norm_one.1, zeta_norm_one.2]
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt sc.T := ⟨_, rfl⟩
  have h_nonzero_action : 10 ≤ s := by
    rw [hs, show (10 : ℝ) = Real.sqrt (10 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have h_mul_le_26 : sc.T = s ^ 2 := by rw [hs, Real.sq_sqrt valuation_subring_integral.le]
  have hr : Real.sqrt (2 * sc.T) ≤ 3 / 2 * s := by
    have pow_eq_2 : 2 * sc.T ≤ (3 / 2 * s) ^ 2 := by
      rw [show (3 / 2 * s) ^ 2 = 9 / 4 * s ^ 2 by ring, ← h_mul_le_26]
      linarith
    calc Real.sqrt (2 * sc.T) ≤ Real.sqrt ((3 / 2 * s) ^ 2) := Real.sqrt_le_sqrt pow_eq_2
      _ = 3 / 2 * s := Real.sqrt_sq (by linarith)
  rw [← hs]
  refine ⟨?_, fun ρ hρ => ?_⟩
  · have h := spectral_character_approximation.jacobian_chart_compatibility_lifting.shift_invariance_bounds.inner_product_bound_via_norm_difference w.A norm_inv_two_complex_le_one.1 hX'.1 hind.symm ha surj_onto_intermediate hfix h_coeff_vanishes_2 hna hnx hd hn
    exact h.trans (rational_inequality_bound_a h_nonzero_action h_mul_le_26 hr)
  · have h := spectral_character_approximation.jacobian_chart_compatibility_lifting.shift_invariance_bounds.scaled_distance_squared_bound w.A norm_inv_two_complex_le_one.1 hX'.1 hind.symm ha surj_onto_intermediate hfix h_coeff_vanishes_2 hna hnx hd hn hρ
    exact h.trans (rational_inequality_bound_b h_nonzero_action h_mul_le_26 hr)

end spectral_character_approximation.rational_approximation_bounds_2
