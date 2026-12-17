import Proofs.equiv_polynomial_axioms
import Proofs.valuation_existence

set_option autoImplicit false
noncomputable section
namespace ideal_saturation_main_theorems.E
open MvPolynomial NumberField Module
open derivation_frame_existence (bounded_growth_embeddings size_bound_class)
open derivation_frame_existence.primcodable_structure (mollified_bound tower_bound_properties_computable_height_bounds_4)
open derivation_frame_existence.approximation_valuation_bounds (valuation_mul_eq_one_iff_polynomial_growth_valuation)

namespace height_bounds_and_subspace_theorem
theorem c_smul_formula {m u Z : ℝ} (u1 : 1 ≤ u) (bounded_height_and_index : 1 ≤ Z) (e : u ^ 2 = m + 1) (l : m ≤ Z * u) : u ≤ (2 : ℕ) * Z := by
  have : u ≤ Z + 1 := le_of_mul_le_mul_left (a := u) (by nlinarith) (by linarith)
  push_cast
  linarith

theorem sum_product_algebra_identity {c r c₀ : ℕ} {X H : ℝ} (l : r ≤ c₀) (zero_not_in_domain_I : 0 ≤ X) (H1 : 1 ≤ H) : mollified_bound c r (X * H) ≤ mollified_bound c r X * H ^ (2 * c₀) ^ c := by
  rw [mollified_bound, mollified_bound, ← mul_assoc, mul_pow (2 * X)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ H1 (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 l) c)) (by positivity)

theorem index_type_constructor (o : auxiliary_data_spectral_sl2_analytic) (trace_ball : tower_bound_properties_computable_height_bounds_4) {s N n d a b : ℕ} {K : Type} [Field K] [NumberField K] {F : approximate_eigen_valuation s N K} (hF : good_polynomial_structure_ideal_saturation_main_theorems n d a b F)
    {r σ q c₁ c₂ cm c₆ M c : ℕ} {nat_matrix_to_real : ℕ → ℕ} {Δ : ℝ} (r1 : 1 ≤ r) (r_le_sigma : r ≤ σ) (a2 : 1 ≤ Δ) (hM : 0 < M) (q0 : 0 < q)
    (hG : exists_nonvanishing_homogeneous M fun O => normalized_and_determined n d a b O F)
    (hq : ∀ F' : approximate_eigen_valuation s N K, good_polynomial_structure_ideal_saturation_main_theorems n d a b F' → exists_nonvanishing_homogeneous q fun O => normalized_and_determined n d a b O F' → ramification_condition_ramification_uniformization (N - (n + 1)) d O F')
    (reduction_coordinate_height_dichotomy : ∀ F' : approximate_eigen_valuation s N K, good_polynomial_structure_ideal_saturation_main_theorems n d a b F' → ∀ H : ℝ, 1 ≤ H → (∀ α, size_bound_class H (F'.coeff α)) → ∃ t : ℕ, 0 < t ∧ (t : ℝ) ≤ c₆ * H ^ c₆ ∧
      ∀ α, bounded_growth_embeddings (c₆ * H ^ c₆) ((C ((t : K) ^ ((s + 1) * d)) * F').coeff α))
    (h2 : ∀ F' : approximate_eigen_valuation s N K, good_polynomial_structure_ideal_saturation_main_theorems n d a b F' → ∀ (M : ℕ) (H : ℝ), 0 < M → 1 ≤ H → (exists_nonvanishing_homogeneous M fun O => ramification_condition_ramification_uniformization (N - (n + 1)) d O F') →
      (∀ α, size_bound_class H (F'.coeff α)) → ∃ c₀ ≤ c₂, σ ≤ c₀ ∧ ∀ H' : ℝ, 1 ≤ H' → H ≤ H' ^ (2 * (2 * c₀) ^ nat_matrix_to_real c₀) →
        exists_field_extension_with_height_bound (c₀ * r) (mollified_bound c₂ r (M * Δ) * H') F')
    (h1 : ∀ c₀, σ ≤ c₀ → ∀ H : ℝ, 1 ≤ H → exists_field_extension_with_height_bound (c₀ * r) H F → ∃ (g : GL (Fin N) K) (t : ℕ), 0 < t ∧ (t : ℝ) ≤ mollified_bound c₁ r Δ ∧
      denominator_clearing_matrix_property (M * t) 1 g ∧ ∀ α, size_bound_class (mollified_bound (nat_matrix_to_real c₀) r (M * Δ * H)) ((matrix_substitution_polynomial g.val F).coeff α))
    (hm : ∀ c ≤ c₂, nat_matrix_to_real c ≤ cm) (hc : 2 * c₆ + 2 * cm + 2 * c₂ + q + c₁ + 11 ≤ c) :
    ∃ g : GL (Fin N) K, ∀ α, bounded_growth_embeddings (mollified_bound c r (M * Δ)) ((matrix_substitution_polynomial g.val F).coeff α) := by
  have lower_half_digit := o.matrix_substitution_polynomial
  have a1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hX : (1 : ℝ) ≤ M * Δ := one_le_mul_of_one_le_of_one_le a1 a2
  have l1 : ∀ c (H : ℝ), 1 ≤ H → H ≤ mollified_bound c r H := fun c H h => (trace_ball c 0 r r 0 H H r1 h).1
  have sum_type_cardinality_bound : ∀ k : ℕ, (k : ℝ) ≤ mollified_bound k r (M * Δ) := fun k => (trace_ball 0 0 r r k _ 1 r1 hX).2.1
  have H1_pi_plus_terms_le_exp_T : ∀ {c c' : ℕ} {H H' : ℝ}, 1 ≤ H → c ≤ c' → H ≤ H' → mollified_bound c r H ≤ mollified_bound c' r H' := fun h l l' => (trace_ball _ _ r r 0 _ _ r1 h).2.2.1 l le_rfl l'
  have symmetry_condition : ∀ c, 1 ≤ mollified_bound c r (M * Δ) := fun c => hX.trans (l1 c _ hX)
  have term_mul : ∀ {c c' : ℕ} {x y : ℝ}, 0 ≤ y → x ≤ mollified_bound c r (M * Δ) → y ≤ mollified_bound c' r (M * Δ) → x * y ≤ mollified_bound (c + c' + 1) r (M * Δ) := fun residual_vector h h' =>
    (mul_le_mul h h' residual_vector (zero_le_one.trans (symmetry_condition _))).trans (trace_ball _ _ r r 0 _ 1 r1 hX).2.2.2.1
  have cp : ∀ {c c' c'' : ℕ} {x : ℝ}, 1 ≤ x → x ≤ mollified_bound c' r (M * Δ) → c ≤ c'' → mollified_bound c r x ≤ mollified_bound (c'' * (1 + 1) + c' + 1) r (M * Δ) := fun x1 h l =>
    (H1_pi_plus_terms_le_exp_T x1 l h).trans ((trace_ball _ _ r r 1 _ 1 r1 hX).2.2.2.2.2.2.1 (one_mul r).ge).1
  have power_sum_product_bound : ∀ (c k : ℕ), mollified_bound c r (M * Δ) ^ k ≤ mollified_bound (c + k) r (M * Δ) := fun c k => (trace_ball c 0 r r k _ 1 r1 hX).2.2.2.2.1
  obtain ⟨m, ⟨g, t, t0, t1, image_preserves_family, sz⟩, extended_model⟩ := WellFounded.has_min wellFounded_lt {m : ℕ | ∃ (g : GL (Fin N) K) (t : ℕ), 0 < t ∧
      (t : ℝ) ≤ mollified_bound c₁ r Δ ∧ denominator_clearing_matrix_property (M * t) 1 g ∧ ∀ α, size_bound_class (m + 1 : ℕ) ((matrix_substitution_polynomial g.val F).coeff α)} (by
    obtain ⟨m, h⟩ := valuation_existence_and_monotonicity.all (matrix_substitution_polynomial (1 : GL (Fin N) K).val F)
    refine ⟨m, 1, 1, one_pos, Nat.cast_one.trans_le (a2.trans (l1 _ _ a2)), fun O _ i j => ?_, h⟩
    rw [inv_one, and_self, Nat.cast_one, one_mul, Units.val_one, Matrix.one_apply]
    split_ifs
    exacts [O.one_mem, O.zero_mem])
  have hF' : good_polynomial_structure_ideal_saturation_main_theorems n d a b (matrix_substitution_polynomial g.val F) := (((o.h_invariance_props s N n d a b K F).1 hF).1 g).1
  have m1 : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast m.succ_pos
  obtain ⟨c₀, integral_operator_analytic, h_l_exists_4, h2⟩ := h2 _ hF' (q * (M * t)) _ (Nat.mul_pos q0 (Nat.mul_pos hM t0)) m1 (fun O hO => by
    rw [Nat.cast_mul] at hO
    obtain ⟨v1, v2⟩ := valuation_mul_eq_one_iff_polynomial_growth_valuation O _ _ (natCast_mem O q) (natCast_mem O _) hO
    have i := image_preserves_family O v2
    rw [Nat.cast_mul] at v2
    have f := ((o.stable_form_prop s N n d a b K O F hF.additive_map_vanishes_on_closure).2.2 (hG O (valuation_mul_eq_one_iff_polynomial_growth_valuation O _ _ (natCast_mem O M) (natCast_mem O t) v2).1)).2.1 1 g
      (map_one _) fun k l => by simpa only [Nat.cast_one, one_mul] using i k l
    rw [C_1, one_mul] at f
    exact hq _ hF' O v1 f) sz
  obtain ⟨H, H1, d_n_times_sum_squared_plus_one⟩ : ∃ H : ℝ, 1 ≤ H ∧ H ^ (2 * (2 * c₀) ^ nat_matrix_to_real c₀) = (m + 1 : ℕ) :=
    ⟨_, Real.one_le_rpow m1 (by positivity), Real.rpow_inv_natCast_pow (by positivity) (mul_ne_zero two_ne_zero (pow_ne_zero _ (by omega)))⟩
  obtain ⟨L, _, _, _, g₁, hL, hS⟩ := h2 H H1 d_n_times_sum_squared_plus_one.ge
  have H0 : 0 ≤ H := zero_le_one.trans H1
  have box_power : ((q * (M * t) : ℕ) : ℝ) * Δ ≤ mollified_bound (q + c₁ + 1 + 0 + 1) r (M * Δ) :=
    (show ((q * (M * t) : ℕ) : ℝ) * Δ = q * t * (M * Δ) by push_cast; ring).trans_le (term_mul (c := q + c₁ + 1) (c' := 0) (zero_le_one.trans hX)
      (term_mul t.cast_nonneg (sum_type_cardinality_bound q) (t1.trans (H1_pi_plus_terms_le_exp_T a2 le_rfl (le_mul_of_one_le_left (zero_le_one.trans a2) a1)))) (l1 0 _ hX))
  have box_scalar_multiple : (1 : ℝ) ≤ ((q * (M * t) : ℕ) : ℝ) * Δ :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.mul_pos q0 (Nat.mul_pos hM t0)) a2
  obtain ⟨e, he, homogeneous_valuation_norm_bounds⟩ : ∃ e, e = 2 * c₂ + q + c₁ + 3 ∧ mollified_bound c₂ r (((q * (M * t) : ℕ) : ℝ) * Δ) ≤ mollified_bound e r (M * Δ) :=
    ⟨_, by omega, cp (c'' := c₂) box_scalar_multiple box_power le_rfl⟩
  obtain ⟨g', t', u0, u1, h_integrable_sq, sz'⟩ := h1 c₀ h_l_exists_4 (mollified_bound e r (M * Δ) * H) (one_le_mul_of_one_le_of_one_le (symmetry_condition e) H1)
    ⟨L, inferInstance, inferInstance, inferInstance, Matrix.GeneralLinearGroup.map (algebraMap K L) g * g₁, hL, fun α => by
      have := hS α
      rw [((lower_half_digit s N K F).2.2.2.2.2.1 L _).1, (lower_half_digit s N L _).2.1] at this
      exact valuation_existence_and_monotonicity.mono this (mul_le_mul_of_nonneg_right homogeneous_valuation_norm_bounds H0)⟩
  have h_le_self_pow : 1 ≤ M * Δ * mollified_bound e r (M * Δ) := one_le_mul_of_one_le_of_one_le hX (symmetry_condition e)
  have primrec_snd_unpair : 1 ≤ H ^ (2 * c₀) ^ nat_matrix_to_real c₀ := one_le_pow₀ H1
  obtain ⟨z, hz, tau_le_W⟩ : ∃ z, z = 2 * cm + e + 2 ∧ mollified_bound (nat_matrix_to_real c₀) r (M * Δ * (mollified_bound e r (M * Δ) * H)) ≤ mollified_bound z r (M * Δ) * H ^ (2 * c₀) ^ nat_matrix_to_real c₀ := by
    refine ⟨cm * (1 + 1) + (0 + e + 1) + 1, by omega, ?_⟩
    rw [← mul_assoc]
    exact (sum_product_algebra_identity (r_le_sigma.trans h_l_exists_4) (zero_le_one.trans h_le_self_pow) H1).trans (mul_le_mul_of_nonneg_right
      (cp h_le_self_pow (term_mul (zero_le_one.trans (symmetry_condition e)) (l1 0 _ hX) le_rfl) (hm _ integral_operator_analytic)) (zero_le_one.trans primrec_snd_unpair))
  rw [mul_comm 2, pow_mul] at d_n_times_sum_squared_plus_one
  generalize H ^ (2 * c₀) ^ nat_matrix_to_real c₀ = u at d_n_times_sum_squared_plus_one primrec_snd_unpair tau_le_W
  have le : (m : ℝ) ≤ mollified_bound z r (M * Δ) * u := (Nat.le_floor_iff (mul_nonneg (zero_le_one.trans (symmetry_condition z)) (zero_le_one.trans primrec_snd_unpair))).1 (not_lt.1 (extended_model _
    ⟨g', t', u0, u1, h_integrable_sq, fun α => valuation_existence_and_monotonicity.mono (sz' α) (tau_le_W.trans (by rw [Nat.cast_succ]; exact (Nat.lt_floor_add_one _).le))⟩))
  have fin : ((m + 1 : ℕ) : ℝ) ≤ mollified_bound (2 + z + 1 + 2) r (M * Δ) := d_n_times_sum_squared_plus_one.ge.trans ((pow_le_pow_left₀ (zero_le_one.trans primrec_snd_unpair)
    ((c_smul_formula primrec_snd_unpair (symmetry_condition z) (d_n_times_sum_squared_plus_one.trans (Nat.cast_succ m)) le).trans (term_mul (zero_le_one.trans (symmetry_condition z)) (sum_type_cardinality_bound 2) le_rfl)) 2).trans (power_sum_product_bound _ 2))
  obtain ⟨w, kronecker_delta_index, -, hT⟩ := reduction_coordinate_height_dichotomy _ hF' _ (symmetry_condition _) fun α => valuation_existence_and_monotonicity.mono (sz α) fin
  have period_matrix_col0 : (w : K) ≠ 0 := Nat.cast_ne_zero.2 kronecker_delta_index.ne'
  rw [← ((lower_half_digit s N K _).2.2.2.1 d hF.additive_map_vanishes_on_closure).2.1] at hT
  exact ⟨⟨(w : K) • g.val, (w : K)⁻¹ • (g⁻¹).val, by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ period_matrix_col0, one_smul, Units.mul_inv], by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ period_matrix_col0, one_smul, Units.inv_mul]⟩, fun α => height_bounds_reduction.mono (hT α)
      ((term_mul (pow_nonneg (zero_le_one.trans (symmetry_condition _)) _) (sum_type_cardinality_bound c₆) (power_sum_product_bound _ c₆)).trans (H1_pi_plus_terms_le_exp_T hX (by omega) le_rfl))⟩
end height_bounds_and_subspace_theorem

theorem positivity_and_ratio_bound_existence : auxiliary_data_spectral_sl2_analytic → environment_bundle → monotone_majorization → valuation_subring_transfer_main_implication_chain_5 → matrix_action_coefficient_bound → computable_height_growth_bound → e_combined_lattice_reduction → e_parameterized_lattice_reduction fun b r σ => 0 < b ∧ r ≤ σ := by
  rintro o e equiv_fin_to_finsupp ⟨q, int_to_rat_coe, hq⟩ ⟨c₆, main_result_104, reduction_coordinate_height_dichotomy⟩ ge ⟨c₁, c1, nat_matrix_to_real, cr, h1⟩
  have ad := fun {f g : ℕ → ℕ} (a : Computable f) (b : Computable g) => ((e.closure_under_arithmetic_2 f g).2 a b).1
  have mu := fun {f g : ℕ → ℕ} (a : Computable f) (b : Computable g) => ((e.closure_under_arithmetic_2 f g).2 a b).2.1
  have two : Computable fun _ : ℕ => 2 := Computable.const 2
  obtain ⟨c₂, c2, h2⟩ := ge (fun c => 2 * (2 * c) ^ nat_matrix_to_real c) (mu two ((e.closure_under_arithmetic_2 _ nat_matrix_to_real).2 (mu two Computable.id) cr).2.2.1)
  obtain ⟨g₁, a1, m1, l1⟩ := equiv_fin_to_finsupp c₁ c1
  obtain ⟨seq_E6_toM, complexity_ratio, right_mul_end, lR⟩ := equiv_fin_to_finsupp nat_matrix_to_real cr
  refine ⟨fun σ => 2 * c₆ σ + 2 * seq_E6_toM (c₂ σ) + 2 * c₂ σ + q σ + g₁ σ + 11,
    ad (ad (ad (ad (ad (mu two main_result_104) (mu two (complexity_ratio.comp c2))) (mu two c2)) int_to_rat_coe) a1) (Computable.const 11), ?_⟩
  rintro σ s N n d a b K _ _ F l ha hF ⟨hb, r_le_sigma⟩ M hM hG
  have a2 : (1 : ℝ) ≤ |(discr K : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero K)
    exact_mod_cast this
  have : c₁ N ≤ g₁ σ := (l1 N).trans (m1 (by omega))
  exact height_bounds_and_subspace_theorem.index_type_constructor (c₁ := c₁ N) (cm := seq_E6_toM (c₂ σ)) o e.computable_height_bound_3 hF finrank_pos r_le_sigma a2 hM (hq σ s N n d a b K F l ha hF).1 hG (fun F' h => (hq σ s N n d a b K F' l ha h).2)
    (fun F' h H H1 => (reduction_coordinate_height_dichotomy σ s N n d a b K F' l ha h H H1).2) (fun F' h => h2 σ s N n d a b K F' l ha h hb r_le_sigma)
    (fun c₀ l' H H1 => h1 c₀ s N n d a b K F (l.trans l') ha hF hb M H hM H1 hG) (fun c h => (lR c).trans (right_mul_end h))
    (Nat.add_le_add_right (Nat.add_le_add_left this _) 11)

end ideal_saturation_main_theorems.E
