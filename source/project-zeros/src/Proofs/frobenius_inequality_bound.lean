module

public import Proofs.diophantine_approximation_stability
public import Proofs.empty_module_18
public import Proofs.sieve_transcendence_existence
public import Proofs.frobenius_embedding_identities
public import Proofs.bounded_shift_congruence
public import Proofs.diophantine_approximation_data
public import Proofs.galois_field_decomposition
public import Proofs.quotient_prime_power_card
public import Proofs.frobenius_periodicity

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.frobenius_main_inequality_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem inductive_step_iterated (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → quotient_valid_sections L) (t : ι → ℕ × ℕ) (x y : ι)
      (i j Q : ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, product_finite_type → vec_mod_q E.w.D (q z))
      (τ τ' : L ≃ₐ[ℚ] L) (j₁ j₂ : ℕ),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ((r₁ + r₂ : ℕ) : ℝ) ≤ E.Z ^ 3 →
      E.bounded_increment_path m r₁ F → E.bounded_increment_path m r₂ F' → E.distinct_indexed_pairs (F r₁) (F' r₂) → x ≠ y → t x = (i + 1, j + 1) →
      t y = (i, j) → (∀ z, (t z).1 ≤ r₁ ∧ (t z).2 ≤ r₂) → (∃ e, Q = E.P ^ e) → E.good_norm_condition m (r₁ + r₂) Q →
      E.good_norm_condition m (r₁ + r₂) (Q * E.Υ ^ 2) → E.good_norm_condition m (r₁ + r₂) (Q * E.Υ ^ 4) → q x = Q * E.Υ ^ 2 → (∀ z, z ≠ x → q z = Q) →
      (∀ z, is_admissible_packing E.w E.sc m (q z)) → E.family_independence X → j₁ < E.alg_closure_zmod_p_unitary_approximation_setup → j₂ < E.alg_closure_zmod_p_unitary_approximation_setup →
      F (i + 1) = Function.update (F i) τ (Function.update (F i τ) j₁ (F i τ j₁ + 1)) →
      F' (j + 1) = Function.update (F' j) τ' (Function.update (F' j τ') j₂ (F' j τ' j₂ + 1)) →
      RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
        RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
    ∃ b b' : ℕ,
      (∀ a : 𝓞 L, ∃ s : algebraic_closure_zmod E.p.1.P,
        s ^ ((E.p.1.P : ℕ) ^ b) = E.p.1.ι (τ • a) ∧ s ^ ((E.p.1.P : ℕ) ^ b') = E.p.1.ι (τ' • a)) ∧
      max (((E.p.1.P : ℕ) : ℝ) ^ b * (E.exponential_threshold_diophantine_approximation_main_10 j₁ * Real.exp E.eta_times_n1_minus_one)) (((E.p.1.P : ℕ) : ℝ) ^ b' * (E.exponential_threshold_diophantine_approximation_main_10 j₂ * Real.exp E.eta_times_n1_minus_one)) ≤
        (Nat.card (𝓞 L ⧸ RingHom.ker E.p.1.ι) : ℝ) / 2 * min (((E.p.1.P : ℕ) : ℝ) ^ b * E.exponential_threshold_diophantine_approximation_main_10 j₁) (((E.p.1.P : ℕ) : ℝ) ^ b' * E.exponential_threshold_diophantine_approximation_main_10 j₂) ∧
      (((E.p.1.P : ℕ) : ℝ) ^ b * (E.exponential_threshold_diophantine_approximation_main_10 j₁ * Real.exp E.eta_times_n1_minus_one) ≤ Real.exp (-E.g.η) * (((E.p.1.P : ℕ) : ℝ) ^ b' * E.exponential_threshold_diophantine_approximation_main_10 j₂) ∨
        ((E.p.1.P : ℕ) : ℝ) ^ b' * (E.exponential_threshold_diophantine_approximation_main_10 j₂ * Real.exp E.eta_times_n1_minus_one) ≤ Real.exp (-E.g.η) * (((E.p.1.P : ℕ) : ℝ) ^ b * E.exponential_threshold_diophantine_approximation_main_10 j₁)) ∧
      ((E.p.1.P : ℕ) : ℝ) ^ b ≤ E.Z ^ 3 ∧ ((E.p.1.P : ℕ) : ℝ) ^ b' ≤ E.Z ^ 3 ∧
      E.exponential_threshold_diophantine_approximation_main_10 j₁ * Real.exp E.eta_times_n1_minus_one ≤ E.g.β * E.Z ^ 2 ∧ E.exponential_threshold_diophantine_approximation_main_10 j₂ * Real.exp E.eta_times_n1_minus_one ≤ E.g.β * E.Z ^ 2 ∧
      0 ≤ E.g.β ∧ 0 < E.g.η ∧ E.g.η⁻¹ ≤ E.Z ∧ E.g.η ≤ 1 := by
  intro κ
  refine ⟨0, ?_⟩
  intro E _ ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ _ _ _ _ _ hC hC' proj_converges_ball _ htx _ ht _ _ _ _ _ _ _ _
    hj₁ hj₂ hF hF' existence_of_differentiable_determinant_function
  obtain ⟨f, hf1, card_eq_fintype⟩ := quotient_card_is_prime_power_exponent E.p.1
  have hnorm : Ideal.absNorm E.p.1.ker_2 = E.P ^ f := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]; exact card_eq_fintype
  obtain ⟨h_extra_hypothesis_4, nat_degree_eq_d⟩ := main_structure_spectral_character_approximation.frobenius_order_bound E f hnorm
  obtain ⟨c', hc'⟩ := main_structure_spectral_character_approximation.auts_differ_by_frobenius_power E τ τ' existence_of_differentiable_determinant_function
  have hi : i + 1 ≤ r₁ := by have := (ht x).1; rw [htx] at this; exact this
  have hj : j + 1 ≤ r₂ := by have := (ht x).2; rw [htx] at this; exact this
  have hpos₁ : F r₁ τ j₁ ≠ 0 := by
    have h1 : F (i + 1) τ j₁ = F i τ j₁ + 1 := by rw [hF, Function.update_self, Function.update_self]
    have := monotonicity_of_F_sequence E hC τ j₁ (i + 1) r₁ hi le_rfl
    omega
  have hpos₂ : F' r₂ τ' j₂ ≠ 0 := by
    have h1 : F' (j + 1) τ' j₂ = F' j τ' j₂ + 1 := by rw [hF', Function.update_self, Function.update_self]
    have := monotonicity_of_F_sequence E hC' τ' j₂ (j + 1) r₂ hj le_rfl
    omega
  have kernel_nonzero_2 : ¬ ((f * E.m₁ : ℕ) : ℤ) ∣ (j₁ : ℤ) - j₂ - c' * E.m₁ := by
    intro hd
    exact proj_converges_ball (τ, j₁) (τ', j₂) hj₁ hj₂ hpos₁ hpos₂ (by rw [hc']; exact floor_log_exp_unique E h_extra_hypothesis_4 τ c' j₁ j₂ hj₁ hj₂ hd)
  have lam_pow_bound : (5 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by exact_mod_cast E.lower_bound_on_M
  have hq_inv : (0 : ℝ) < ((E.p.1.P : ℕ) : ℝ) := by linarith
  have hP1 : (1 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by linarith
  have jac_det_field : (1 : ℝ) ≤ E.Z := by linarith [E.lower_bound_z]
  have hη := E.g.h_eta_pos_4
  have hβ := E.g.beta_pos_x
  have hN₁ : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.h_n1_lower_bound
  have hm₁ : (1 : ℝ) ≤ E.m₁ := by exact_mod_cast E.m_one_ge_one
  have log_witness_bound : Real.log ((E.p.1.P : ℕ) : ℝ) = E.N₁ * E.m₁ * E.g.η := E.eta_decay_rate.symm
  have h_pow_eq_exp : ∀ n : ℕ, ((E.p.1.P : ℕ) : ℝ) ^ n = Real.exp (n * (E.N₁ * E.m₁ * E.g.η)) := by
    intro n; rw [← log_witness_bound, Real.exp_nat_mul, Real.exp_log hq_inv]
  have k_div_r_nonneg : (E.g.K : ℝ) = E.N₁ * E.alg_closure_zmod_p_unitary_approximation_setup := by exact_mod_cast E.frame_K_transformation
  have hK : Real.exp (E.N₁ * E.alg_closure_zmod_p_unitary_approximation_setup * E.g.η) ≤ E.Z := by have := E.exp_neg_keta_le_three_pow; rwa [k_div_r_nonneg] at this
  have hPf : ((E.p.1.P : ℕ) : ℝ) ^ f ≤ E.Z := le_trans (pow_le_pow_right₀ hP1 nat_degree_eq_d) E.pow_le
  have hPK : ((E.p.1.P : ℕ) : ℝ) ^ (E.alg_closure_zmod_p_unitary_approximation_setup / E.m₁) ≤ E.Z := by
    rw [h_pow_eq_exp]
    refine le_trans (Real.exp_le_exp.2 ?_) hK
    have h0 : ((E.alg_closure_zmod_p_unitary_approximation_setup / E.m₁ : ℕ) : ℝ) * E.m₁ ≤ E.alg_closure_zmod_p_unitary_approximation_setup := by exact_mod_cast Nat.div_mul_le_self _ _
    have h := mul_le_mul_of_nonneg_right h0 (le_of_lt (mul_pos (by linarith : (0 : ℝ) < E.N₁) hη))
    calc ((E.alg_closure_zmod_p_unitary_approximation_setup / E.m₁ : ℕ) : ℝ) * (E.N₁ * E.m₁ * E.g.η) = ((E.alg_closure_zmod_p_unitary_approximation_setup / E.m₁ : ℕ) : ℝ) * E.m₁ * (E.N₁ * E.g.η) := by ring
      _ ≤ E.alg_closure_zmod_p_unitary_approximation_setup * (E.N₁ * E.g.η) := h
      _ = E.N₁ * E.alg_closure_zmod_p_unitary_approximation_setup * E.g.η := by ring
  obtain ⟨b, b', h_place_height, hD0, local_cont_diff_congruence_2, hb, hb'⟩ := bounded_shift_congruence.exists_bounded_shift_congruence (E.p.1.P : ℕ) E.m₁ f E.alg_closure_zmod_p_unitary_approximation_setup c' j₁ j₂ E.Z
    (by have := E.lower_bound_on_M; omega) hf1 E.m_one_ge_one hj₁ hj₂ hPf hPK kernel_nonzero_2
  have log_bound_17 : Real.log 4 + 1 / 25 ≤ Real.log 5 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 5 / 4)
    rw [Real.log_div (by norm_num) (by norm_num)] at h
    norm_num at h
    linarith
  have h_log_four : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have h_log_two_nonneg := Real.log_two_gt_d9
  have log_five_le_p : Real.log 5 ≤ Real.log ((E.p.1.P : ℕ) : ℝ) := Real.log_le_log (by norm_num) lam_pow_bound
  have hfR : (1 : ℝ) ≤ f := by exact_mod_cast hf1
  have h_height_valuation : Real.log 5 ≤ f * (E.N₁ * E.m₁ * E.g.η) := by
    rw [← log_witness_bound]
    have := mul_le_mul_of_nonneg_right hfR (le_trans (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5)) log_five_le_p)
    linarith
  have h_eta_times_n1 : E.eta_times_n1_minus_one + E.g.η = E.N₁ * E.g.η := by unfold main_structure_spectral_character_approximation.eta_times_n1_minus_one; ring
  have h_eta_bound_6 : E.eta_times_n1_minus_one ≤ 1 / 50 := by linarith [E.eta_lower_bound]
  have h_card_bound_43 : (Nat.card (𝓞 L ⧸ RingHom.ker E.p.1.ι) : ℝ) = Real.exp (f * (E.N₁ * E.m₁ * E.g.η)) := by
    rw [card_eq_fintype]; push_cast; rw [h_pow_eq_exp]
  have ideal_restriction_norm_bound : ∀ n pair_element : ℕ, ((E.p.1.P : ℕ) : ℝ) ^ n * E.exponential_threshold_diophantine_approximation_main_10 pair_element =
      E.g.β * Real.exp (E.N₁ * E.g.η * ((pair_element + n * E.m₁ : ℕ) : ℝ)) := by
    intro n pair_element
    rw [h_pow_eq_exp, main_structure_spectral_character_approximation.exponential_threshold_diophantine_approximation_main_10, mul_left_comm, ← Real.exp_add]
    congr 2
    push_cast; ring
  have key : ∀ X Y : ℝ, X - Y ≤ f * (E.N₁ * E.m₁ * E.g.η) / 2 →
      E.g.β * Real.exp X * Real.exp E.eta_times_n1_minus_one ≤
        Real.exp (f * (E.N₁ * E.m₁ * E.g.η)) / 2 * (E.g.β * Real.exp Y) := by
    intro X Y hXY
    have h2 : Real.exp X * Real.exp E.eta_times_n1_minus_one * 2 ≤ Real.exp (f * (E.N₁ * E.m₁ * E.g.η)) * Real.exp Y := by
      rw [← Real.exp_add, ← Real.exp_add]
      calc Real.exp (X + E.eta_times_n1_minus_one) * 2 = Real.exp (X + E.eta_times_n1_minus_one + Real.log 2) := by
            rw [Real.exp_add (X + E.eta_times_n1_minus_one), Real.exp_log (by norm_num)]
        _ ≤ Real.exp (f * (E.N₁ * E.m₁ * E.g.η) + Y) := Real.exp_le_exp.2 (by linarith)
    have h3 : Real.exp X * Real.exp E.eta_times_n1_minus_one ≤ Real.exp (f * (E.N₁ * E.m₁ * E.g.η)) / 2 * Real.exp Y := by
      linarith
    calc E.g.β * Real.exp X * Real.exp E.eta_times_n1_minus_one = E.g.β * (Real.exp X * Real.exp E.eta_times_n1_minus_one) := by ring
      _ ≤ E.g.β * (Real.exp (f * (E.N₁ * E.m₁ * E.g.η)) / 2 * Real.exp Y) :=
          mul_le_mul_of_nonneg_left h3 hβ.le
      _ = _ := by ring
  have graded_eigenvector_fixed : ∀ X Y : ℝ, X + E.eta_times_n1_minus_one ≤ -E.g.η + Y →
      E.g.β * Real.exp X * Real.exp E.eta_times_n1_minus_one ≤ Real.exp (-E.g.η) * (E.g.β * Real.exp Y) := by
    intro X Y hXY
    have h3 : Real.exp X * Real.exp E.eta_times_n1_minus_one ≤ Real.exp (-E.g.η) * Real.exp Y := by
      rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 hXY
    calc E.g.β * Real.exp X * Real.exp E.eta_times_n1_minus_one = E.g.β * (Real.exp X * Real.exp E.eta_times_n1_minus_one) := by ring
      _ ≤ E.g.β * (Real.exp (-E.g.η) * Real.exp Y) := mul_le_mul_of_nonneg_left h3 hβ.le
      _ = _ := by ring
  have coproduct_pair_prop : 2 * |((j₁ + b * E.m₁ : ℕ) : ℝ) - ((j₂ + b' * E.m₁ : ℕ) : ℝ)| ≤ (f : ℝ) * E.m₁ := by
    have := local_cont_diff_congruence_2; push_cast at this ⊢; exact_mod_cast this
  obtain ⟨hlo, hhi⟩ := abs_le.1 (show |((j₁ + b * E.m₁ : ℕ) : ℝ) - ((j₂ + b' * E.m₁ : ℕ) : ℝ)| ≤ f * E.m₁ / 2 by
    linarith)
  have ha : 0 ≤ (E.N₁ : ℝ) * E.g.η := by positivity
  have moller_column_decomposition : E.N₁ * E.g.η * ((j₁ + b * E.m₁ : ℕ) : ℝ) - E.N₁ * E.g.η * ((j₂ + b' * E.m₁ : ℕ) : ℝ) ≤
      f * (E.N₁ * E.m₁ * E.g.η) / 2 := by
    linarith [mul_le_mul_of_nonneg_left hhi ha]
  have modular_difference_expression_derivative : E.N₁ * E.g.η * ((j₂ + b' * E.m₁ : ℕ) : ℝ) - E.N₁ * E.g.η * ((j₁ + b * E.m₁ : ℕ) : ℝ) ≤
      f * (E.N₁ * E.m₁ * E.g.η) / 2 := by
    linarith [mul_le_mul_of_nonneg_left hlo ha]
  have hF0 : 0 ≤ f * (E.N₁ * E.m₁ * E.g.η) / 2 := by positivity
  have j_not_in_k : ∀ pair_element : ℕ, pair_element < E.alg_closure_zmod_p_unitary_approximation_setup → E.exponential_threshold_diophantine_approximation_main_10 pair_element * Real.exp E.eta_times_n1_minus_one ≤ E.g.β * E.Z ^ 2 := by
    intro pair_element j_eq_j_prime
    have hjj' : (pair_element : ℝ) + 1 ≤ E.alg_closure_zmod_p_unitary_approximation_setup := by exact_mod_cast j_eq_j_prime
    unfold main_structure_spectral_character_approximation.exponential_threshold_diophantine_approximation_main_10
    rw [mul_assoc, ← Real.exp_add]
    have hle : Real.exp (pair_element * E.N₁ * E.g.η + E.eta_times_n1_minus_one) ≤ E.Z := by
      refine le_trans (Real.exp_le_exp.2 ?_) hK
      have := mul_le_mul_of_nonneg_right hjj' ha
      unfold main_structure_spectral_character_approximation.eta_times_n1_minus_one
      linarith
    have h_transform_inv_cancel : E.Z ≤ E.Z ^ 2 := le_self_pow₀ jac_det_field (by norm_num)
    exact mul_le_mul_of_nonneg_left (le_trans hle h_transform_inv_cancel) hβ.le
  refine ⟨b, b', ?_, ?_, ?_, hb, hb', j_not_in_k j₁ hj₁, j_not_in_k j₂ hj₂, hβ.le, hη, ?_, by linarith [E.g.eta_bound_7]⟩
  · intro a
    have hle : b ≤ f * (b + 1) := le_trans (Nat.le_succ b) (Nat.le_mul_of_pos_left (b + 1) hf1)
    refine ⟨E.p.1.ι (τ • a) ^ ((E.p.1.P : ℕ) ^ (f * (b + 1) - b)), ?_, ?_⟩
    · rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hle]
      rw [frobenius_periodicity_of_powers E h_extra_hypothesis_4 hf1 (τ • a) (e₁ := f * (b + 1)) (e₂ := 0) ⟨-((b : ℤ) + 1), by push_cast; ring⟩,
        pow_zero, pow_one]
    · rw [← pow_mul, ← pow_add, hc', mul_smul, frobenius_power_embedding_identity]
      refine frobenius_periodicity_of_powers E h_extra_hypothesis_4 hf1 (τ • a) ?_
      have h := (Int.ModEq.dvd h_place_height).sub (dvd_mul_right (f : ℤ) ((b : ℤ) + 1))
      convert h using 1
      push_cast [Nat.cast_sub hle]
      ring
  · rw [← mul_assoc, ← mul_assoc, ideal_restriction_norm_bound, ideal_restriction_norm_bound, h_card_bound_43, mul_min_of_nonneg _ _ (by positivity)]
    refine max_le (le_min (key _ _ (by linarith)) (key _ _ moller_column_decomposition)) (le_min (key _ _ modular_difference_expression_derivative) (key _ _ (by linarith)))
  · have e1 : ((E.p.1.P : ℕ) : ℝ) ^ b * (E.exponential_threshold_diophantine_approximation_main_10 j₁ * Real.exp E.eta_times_n1_minus_one) =
        E.g.β * Real.exp (E.N₁ * E.g.η * ((j₁ + b * E.m₁ : ℕ) : ℝ)) * Real.exp E.eta_times_n1_minus_one := by
      rw [← mul_assoc, ideal_restriction_norm_bound]
    have e2 : ((E.p.1.P : ℕ) : ℝ) ^ b' * (E.exponential_threshold_diophantine_approximation_main_10 j₂ * Real.exp E.eta_times_n1_minus_one) =
        E.g.β * Real.exp (E.N₁ * E.g.η * ((j₂ + b' * E.m₁ : ℕ) : ℝ)) * Real.exp E.eta_times_n1_minus_one := by
      rw [← mul_assoc, ideal_restriction_norm_bound]
    rw [e1, e2, ideal_restriction_norm_bound b j₁, ideal_restriction_norm_bound b' j₂]
    have hne' : ((j₁ + b * E.m₁ : ℕ) : ℝ) ≠ ((j₂ + b' * E.m₁ : ℕ) : ℝ) := by
      intro h
      have h' : ((j₁ + b * E.m₁ : ℕ) : ℤ) = ((j₂ + b' * E.m₁ : ℕ) : ℤ) := by exact_mod_cast h
      rw [h', sub_self, abs_zero] at hD0
      exact lt_irrefl _ hD0
    rcases lt_or_gt_of_ne hne' with hlt | hlt
    · left
      apply graded_eigenvector_fixed
      have h1 : ((j₁ + b * E.m₁ : ℕ) : ℝ) + 1 ≤ ((j₂ + b' * E.m₁ : ℕ) : ℝ) := by
        have : j₁ + b * E.m₁ < j₂ + b' * E.m₁ := by exact_mod_cast hlt
        exact_mod_cast this
      linarith [mul_le_mul_of_nonneg_left h1 ha]
    · right
      apply graded_eigenvector_fixed
      have h1 : ((j₂ + b' * E.m₁ : ℕ) : ℝ) + 1 ≤ ((j₁ + b * E.m₁ : ℕ) : ℝ) := by
        have : j₂ + b' * E.m₁ < j₁ + b * E.m₁ := by exact_mod_cast hlt
        exact_mod_cast this
      linarith [mul_le_mul_of_nonneg_left h1 ha]
  · have h_log_nonneg_26 : 1 ≤ Real.log ((E.p.1.P : ℕ) : ℝ) := by linarith
    have minpoly_nat_degree_ne_zero : (E.m₁ : ℝ) ≤ E.alg_closure_zmod_p_unitary_approximation_setup := by exact_mod_cast E.m1_le_closure
    have h1 : 1 ≤ E.N₁ * E.alg_closure_zmod_p_unitary_approximation_setup * E.g.η := by
      rw [log_witness_bound] at h_log_nonneg_26
      linarith [mul_le_mul_of_nonneg_right minpoly_nat_degree_ne_zero ha]
    calc E.g.η⁻¹ ≤ E.g.η⁻¹ * (E.N₁ * E.alg_closure_zmod_p_unitary_approximation_setup * E.g.η) := le_mul_of_one_le_right (inv_nonneg.2 hη.le) h1
      _ = E.N₁ * E.alg_closure_zmod_p_unitary_approximation_setup := by field_simp
      _ ≤ E.Z := by rw [← k_div_r_nonneg]; exact E.lower_monotone_in_level

end spectral_character_approximation.main_structure_spectral_character_approximation.frobenius_main_inequality_height_bounds

end
