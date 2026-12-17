module

public import Proofs.zmod_tuple_bijections
public import Proofs.free_lattice_independence
public import Proofs.independence_measure_action
public import Proofs.equidistribution_height_bound
public import Proofs.valuation_ordering_property
public import Proofs.zmod_filter_cardinality

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.shift_estimates

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

private theorem le_invariance_under_agreement {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
    {ξ index_map_x : approximation_data_field_sieve_construction w Γ} {y y' : approximation_data_field_sieve_construction w Δ} {δ : ℝ} (hξ : ∀ X, ξ.Y X = index_map_x.Y X) (hy : ∀ X, y.Y X = y'.Y X)
    (h : Le act ξ y δ) : Le act index_map_x y' δ := by
  refine ⟨h.1, fun A X h_mul_le_16 => ?_⟩
  simp only [← hξ, ← hy]
  exact h.2 A X h_mul_le_16

private theorem push_proj_commute {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (y : approximation_data_field_sieve_construction w (Γ × Δ))
    (X : product_finite_type → Δ) :
    (matrix_word_data.push (matrix_word_data.preimage_2 (Equiv.prodComm Δ Γ) (matrix_word_data.equiv_is_valid _) y)).Y X = (approximation_data_field_sieve_construction.proj y).Y X := by
  classical
  by_cases h : ∃ U : product_finite_type → Γ, uniform_random_variable (shifted_pair X U)
  · obtain ⟨U, hU⟩ := h
    have hU' : uniform_random_variable (shifted_pair U X) := entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_equiv_map hU (Equiv.prodComm Δ Γ)
    rw [matrix_word_data.push_y_evaluates_component _ X U hU, approximation_data_field_sieve_construction.proj_y_action_decomp_via_proj y U X hU']
    rfl
  · have h' : ¬ ∃ C : product_finite_type → Γ, uniform_random_variable (shifted_pair C X) := by
      rintro ⟨C, hC⟩
      exact h ⟨C, entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_equiv_map hC (Equiv.prodComm Γ Δ)⟩
    show matrix_word_data.pushforward_map_predicate_height_bounds _ X = approximation_data_field_sieve_construction.conditional_operator y X
    unfold matrix_word_data.pushforward_map_predicate_height_bounds approximation_data_field_sieve_construction.conditional_operator
    simp [h, h']

private theorem shift_bijective {κ m N N₁ : ℕ} {𝓔 : Finset (is_norm_on_R2 κ m → ℤ)} (D : is_norm_on_R2 κ m → ZMod N₁) :
    Function.Bijective fun x : lifted_state 𝓔 N => shift_modular x D := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun x => (x.1, fun α => x.2 α - ((D α).val : ZMod N)), fun x => ?_, fun x => ?_⟩
  · refine Prod.ext rfl (funext fun α => ?_)
    simp [shift_modular, zmod_shift_add]
  · refine Prod.ext rfl (funext fun α => ?_)
    simp [shift_modular, zmod_shift_add]


private theorem linear_bound_involving_sqrt_m {sc : sieve_parameter_context} {Θ x S τ : ℝ} (hT : zmod_equidistribution_main.sieve_condition sc) (hΘ : 100 ≤ Θ)
    (h_scaled_bound_le_threshold : Θ ^ 3000 ≤ sc.T) (hx0 : 0 ≤ x) (hx : x ≤ 2 * Θ ^ 2) (g_nonzero_tau : 0 ≤ τ) (hτ : τ ≤ x * (sc.T ^ 10)⁻¹)
    (hS0 : 0 ≤ S) (hS : S ≤ x * sc.T ^ (1 / 1000 : ℝ)) :
    x ≤ sc.T ^ (1 / 1000 : ℝ) ∧ τ ≤ 1 ∧ zmod_equidistribution_main.sieve_decay_power sc 1 * √x + 8 * sqrt_three_tau_power_plus_tau_h τ S ≤ zmod_equidistribution_main.sieve_decay_power sc 3 := by
  have analytic_approx : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have h_t_pos_2 : 0 < sc.T := lt_of_lt_of_le (by positivity) analytic_approx
  set t := sc.T ^ (1 / 27000 : ℝ) with ht
  have height_of_finite_family_nonneg : 0 < t := Real.rpow_pos_of_pos h_t_pos_2 _
  have house_pow_le_pow_house : ∀ r : ℝ, sc.T ^ r = t ^ (27000 * r) := by
    intro r
    rw [ht, ← Real.rpow_mul h_t_pos_2.le]
    congr 1
    ring
  have logHeight_nat_bound : ∀ k : ℕ, t ^ (k : ℝ) = t ^ k := fun k => Real.rpow_natCast t k
  have h_tendsto_2 : sc.T = t ^ 27000 := by
    have h1 := house_pow_le_pow_house 1
    rw [Real.rpow_one, mul_one] at h1
    rw [h1]
    exact_mod_cast logHeight_nat_bound 27000
  have t_lower_bound_3 : 3 / 2 ≤ t := by
    by_contra h
    rw [not_le] at h
    have h1 : t ^ 27000 < (3 / 2 : ℝ) ^ 27000 := pow_lt_pow_left₀ h height_of_finite_family_nonneg.le (by norm_num)
    have h2 : (3 / 2 : ℝ) ^ 27000 ≤ 10 ^ 5000 := by
      have h3 : (3 / 2 : ℝ) ^ 27 ≤ 10 ^ 5 := by norm_num
      calc (3 / 2 : ℝ) ^ 27000 = ((3 / 2) ^ 27) ^ 1000 := by rw [← pow_mul]
        _ ≤ (10 ^ 5) ^ 1000 := pow_le_pow_left₀ (by norm_num) h3 _
        _ = 10 ^ 5000 := by rw [← pow_mul]
    rw [h_tendsto_2] at analytic_approx
    exact absurd (lt_of_lt_of_le h1 h2) (not_lt.mpr analytic_approx)
  have height_eq_one_when_in_ring : 1 ≤ t := by linarith
  have h_theta_4 : Θ ≤ t ^ 9 := by
    have h1 : Θ ^ 3000 ≤ (t ^ 9) ^ 3000 := by
      calc Θ ^ 3000 ≤ sc.T := h_scaled_bound_le_threshold
        _ = (t ^ 9) ^ 3000 := by rw [h_tendsto_2, ← pow_mul]
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h1
  have root_le_t : sc.T ^ (1 / 1000 : ℝ) = t ^ 27 := by
    rw [house_pow_le_pow_house, ← logHeight_nat_bound]
    norm_num
  have h_sum_bound_3 : ∀ k : ℕ, ∀ n : ℕ, (27000 : ℝ) * (1 / 3) ^ k = n → zmod_equidistribution_main.sieve_decay_power sc k = (t ^ n)⁻¹ := by
    intro k n main_result_q_submodule_and_formal_series
    unfold zmod_equidistribution_main.sieve_decay_power
    rw [house_pow_le_pow_house, mul_neg, main_result_q_submodule_and_formal_series, Real.rpow_neg height_of_finite_family_nonneg.le, logHeight_nat_bound]
  have weight_product_bound : zmod_equidistribution_main.sieve_decay_power sc 1 = (t ^ 9000)⁻¹ := h_sum_bound_3 1 9000 (by norm_num)
  have h_tail_sum_nonneg_3 : zmod_equidistribution_main.sieve_decay_power sc 3 = (t ^ 1000)⁻¹ := h_sum_bound_3 3 1000 (by norm_num)
  have t_neg_pow_eq : 2 ≤ t ^ 9 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) t_lower_bound_3 9)
  have hx' : x ≤ t ^ 27 := by
    have h_cast_nonneg_4 : 0 ≤ Θ := by linarith
    calc x ≤ 2 * Θ ^ 2 := hx
      _ ≤ t ^ 9 * (t ^ 9) ^ 2 := by gcongr
      _ = t ^ 27 := by ring
  have hpos : ∀ n : ℕ, 0 < t ^ n := fun n => pow_pos height_of_finite_family_nonneg n
  have hmono : ∀ a b : ℕ, a ≤ b → t ^ a ≤ t ^ b := fun a b h => pow_le_pow_right₀ height_eq_one_when_in_ring h
  have hτ' : τ ≤ (t ^ 4000)⁻¹ := by
    calc τ ≤ x * (sc.T ^ 10)⁻¹ := hτ
      _ ≤ t ^ 27 * (t ^ 270000)⁻¹ := by
          rw [h_tendsto_2, ← pow_mul]
          gcongr
      _ = (t ^ 269973)⁻¹ := by
          rw [show (270000 : ℕ) = 27 + 269973 by norm_num, pow_add, mul_inv, ← mul_assoc,
            mul_inv_cancel₀ (hpos 27).ne', one_mul]
      _ ≤ (t ^ 4000)⁻¹ := (inv_le_inv₀ (hpos _) (hpos _)).mpr (hmono _ _ (by norm_num))
  refine ⟨root_le_t ▸ hx', le_trans hτ' (inv_le_one_of_one_le₀ (one_le_pow₀ height_eq_one_when_in_ring)), ?_⟩
  have hS' : S ≤ t ^ 54 := by
    calc S ≤ x * sc.T ^ (1 / 1000 : ℝ) := hS
      _ ≤ t ^ 27 * t ^ 27 := by rw [root_le_t]; gcongr
      _ = t ^ 54 := by ring
  have pow_bound_le_2 : τ ^ (3 / 4 : ℝ) ≤ (t ^ 3000)⁻¹ := by
    calc τ ^ (3 / 4 : ℝ) ≤ ((t ^ 4000)⁻¹) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow g_nonzero_tau hτ' (by norm_num)
      _ = (t ^ 3000)⁻¹ := by
          rw [Real.inv_rpow (hpos _).le, ← logHeight_nat_bound, ← logHeight_nat_bound, ← Real.rpow_mul height_of_finite_family_nonneg.le]
          norm_num
  have h_tau_in_s : τ * S ≤ (t ^ 3000)⁻¹ := by
    calc τ * S ≤ (t ^ 4000)⁻¹ * t ^ 54 := mul_le_mul hτ' hS' hS0 (by positivity)
      _ = (t ^ 3946)⁻¹ := by
          rw [show (4000 : ℕ) = 3946 + 54 by norm_num, pow_add, mul_inv, mul_assoc,
            inv_mul_cancel₀ (hpos 54).ne', mul_one]
      _ ≤ (t ^ 3000)⁻¹ := (inv_le_inv₀ (hpos _) (hpos _)).mpr (hmono _ _ (by norm_num))
  have h_pow_bound_4 : 9 ≤ t ^ 6 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) t_lower_bound_3 6)
  have t_pow_800_bound : 4 ≤ t ^ 800 := by linarith [hmono 6 800 (by norm_num)]
  have hk : sqrt_three_tau_power_plus_tau_h τ S ≤ (t ^ 1100)⁻¹ := by
    unfold sqrt_three_tau_power_plus_tau_h
    rw [Real.sqrt_le_left (by positivity)]
    calc 3 * τ ^ (3 / 4 : ℝ) + τ * S ≤ 4 * (t ^ 3000)⁻¹ := by linarith
      _ ≤ ((t ^ 1100)⁻¹) ^ 2 := by
          rw [inv_pow, ← pow_mul, show (3000 : ℕ) = 800 + 1100 * 2 by norm_num, pow_add, mul_inv,
            ← mul_assoc]
          have : 4 * (t ^ 800)⁻¹ ≤ 1 := by
            rw [mul_inv_le_iff₀ (hpos _)]
            linarith
          have h0 : 0 ≤ (t ^ (1100 * 2))⁻¹ := by positivity
          nlinarith
  have hsx : √x ≤ t ^ 27 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [hmono 0 27 (by norm_num), pow_zero t]
  have h1 : zmod_equidistribution_main.sieve_decay_power sc 1 * √x ≤ (t ^ 1100)⁻¹ := by
    rw [weight_product_bound]
    calc (t ^ 9000)⁻¹ * √x ≤ (t ^ 9000)⁻¹ * t ^ 27 := by gcongr
      _ = (t ^ 8973)⁻¹ := by
          rw [show (9000 : ℕ) = 8973 + 27 by norm_num, pow_add, mul_inv, mul_assoc,
            inv_mul_cancel₀ (hpos 27).ne', mul_one]
      _ ≤ (t ^ 1100)⁻¹ := (inv_le_inv₀ (hpos _) (hpos _)).mpr (hmono _ _ (by norm_num))
  have lam_ge_hundred : 9 ≤ t ^ 100 := by linarith [hmono 6 100 (by norm_num)]
  rw [h_tail_sum_nonneg_3]
  have h_sub_ne_zero : 9 * (t ^ 1100)⁻¹ ≤ (t ^ 1000)⁻¹ := by
    rw [show (1100 : ℕ) = 100 + 1000 by norm_num, pow_add, mul_inv, ← mul_assoc]
    have : 9 * (t ^ 100)⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ (hpos _)]
      linarith
    have h0 : 0 ≤ (t ^ 1000)⁻¹ := by positivity
    nlinarith
  linarith


theorem shift (hH : uniform_nonempty_property) : ∃ C c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), filter_condition_structure c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl uniform_zero_bound : ℕ),
      lifting_structure_weighted_triple_approximation C c sc g ε Θ r κ m N ϖ i₀ kl uniform_zero_bound →
    ∀ 𝓔 : Finset (is_norm_on_R2 κ m → ℤ), Function.Injective (lifted_eval 𝓔 N) →
    ∀ pairwise_ord_bounded : ℝ, (∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ pairwise_ord_bounded) → Real.log pairwise_ord_bounded ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, pairwise_ord_bounded * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : is_norm_on_R2 κ m, w.field_sieve_data sc (Q α.2) (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α),
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N →
      Le (shift_modular (𝓔 := 𝓔) (N₁ := N₁)) (project_shifted_filter (N := N) 𝓔 fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)
        (matrix_word_data.perturbed_element_construction 1 id (matrix_word_data.zero_2 : approximation_data_field_sieve_construction w (is_norm_on_R2 κ m → ZMod N₁))) (zmod_equidistribution_main.sieve_decay_power sc 3) := by
  refine ⟨0, 3000, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl uniform_zero_bound hS 𝓔 _ pairwise_ord_bounded _ _ Q _ _ pair_second_component J N₁ _ hN₁
  classical
  set hat : approximation_data_field_sieve_construction w (ultrametric_germ_davenport (κ := κ) Q × lifted_state 𝓔 N) :=
    matrix_word_data.preimage_2 (fun p : ultrametric_germ_davenport (κ := κ) Q × lifted_state 𝓔 N => shift_by_integer_modulus 1 p.1 p.2) shift_map_is_bijective
      (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)
  let fst_projection_fn : ultrametric_germ_davenport (κ := κ) Q × lifted_state 𝓔 N → (is_norm_on_R2 κ m → ZMod N₁) → ultrametric_germ_davenport (κ := κ) Q × lifted_state 𝓔 N := fun p D =>
    (fun α => p.1 α + ((lifted_eval 𝓔 N p.2 α - lifted_eval 𝓔 N (shift_modular p.2 D) α : ℤ) : ZMod (Q α.2)), shift_modular p.2 D)
  let act : ultrametric_germ_davenport (κ := κ) Q × lifted_state 𝓔 N → (is_norm_on_R2 κ m → ZMod N₁) → ultrametric_germ_davenport (κ := κ) Q × lifted_state 𝓔 N := fun p D =>
    (fun α => p.1 α - (((D α).val : ℕ) : ZMod (Q α.2)), shift_modular p.2 D)
  have transcendence_basis_implies_intermediate_field_generation : ∀ (x : lifted_state 𝓔 N) (D : is_norm_on_R2 κ m → ZMod N₁),
      shift_modular (x.1, fun α => x.2 α - (((D α).val : ℕ) : ZMod N)) D = x := by
    intro x D
    refine Prod.ext rfl (funext fun α => ?_)
    simp [shift_modular, zmod_shift_add]
  have hus : ∀ (x : lifted_state 𝓔 N) (D : is_norm_on_R2 κ m → ZMod N₁),
      ((shift_modular x D).1, fun α => (shift_modular x D).2 α - (((D α).val : ℕ) : ZMod N)) = x := by
    intro x D
    refine Prod.ext rfl (funext fun α => ?_)
    simp [shift_modular, zmod_shift_add]
  have h_card_2 : ∀ D, Function.Bijective fun p => fst_projection_fn p D := by
    intro D
    refine Function.bijective_iff_has_inverse.mpr ⟨fun q =>
      (fun α => q.1 α - ((lifted_eval 𝓔 N (q.2.1, fun β => q.2.2 β - (((D β).val : ℕ) : ZMod N)) α -
        lifted_eval 𝓔 N q.2 α : ℤ) : ZMod (Q α.2)), (q.2.1, fun β => q.2.2 β - (((D β).val : ℕ) : ZMod N))),
      fun p => ?_, fun q => ?_⟩
    · refine Prod.ext (funext fun α => ?_) (hus p.2 D)
      simp only [fst_projection_fn, hus p.2 D]
      ring
    · refine Prod.ext (funext fun α => ?_) (transcendence_basis_implies_intermediate_field_generation q.2 D)
      simp only [fst_projection_fn, transcendence_basis_implies_intermediate_field_generation q.2 D]
      ring
  have hbij : ∀ D, Function.Bijective fun p => act p D := by
    intro D
    refine Function.bijective_iff_has_inverse.mpr ⟨fun q =>
      (fun α => q.1 α + (((D α).val : ℕ) : ZMod (Q α.2)), (q.2.1, fun β => q.2.2 β - (((D β).val : ℕ) : ZMod N))),
      fun p => ?_, fun q => ?_⟩
    · refine Prod.ext (funext fun α => ?_) (hus p.2 D)
      simp only [act]
      ring
    · refine Prod.ext (funext fun α => ?_) (transcendence_basis_implies_intermediate_field_generation q.2 D)
      simp only [act]
      ring
  have hA : Le fst_projection_fn hat (matrix_word_data.zero_2 : approximation_data_field_sieve_construction w (is_norm_on_R2 κ m → ZMod N₁)) 0 := by
    refine ⟨h_card_2, fun A X _ => ?_⟩
    have hg : ∀ p D, shift_by_integer_modulus 1 (fst_projection_fn p D).1 (fst_projection_fn p D).2 = shift_by_integer_modulus (𝓔 := 𝓔) (N := N) 1 p.1 p.2 := by
      intro p D
      funext α
      simp only [shift_by_integer_modulus, fst_projection_fn]
      push_cast
      ring
    have e : hat.Y (fun o => fst_projection_fn (A o) (X o)) = hat.Y A := by
      show (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y (fun o => shift_by_integer_modulus 1 (fst_projection_fn (A o) (X o)).1 (fst_projection_fn (A o) (X o)).2) =
        (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y (fun o => shift_by_integer_modulus 1 (A o).1 (A o).2)
      simp only [hg]
    rw [e, dist_self]
  have hoff : ∀ p : ultrametric_germ_davenport (κ := κ) Q × lifted_state 𝓔 N, ∀ D : is_norm_on_R2 κ m → ZMod N₁,
      (∀ α, (p.2.2 α).val + (D α).val < N) → act p D = fst_projection_fn p D := by
    intro p D hw
    refine Prod.ext (funext fun α => ?_) rfl
    have boolean_component_weight : (p.2.2 α + (((D α).val : ℕ) : ZMod N)).val = (p.2.2 α).val + (D α).val := by
      rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.le_add_left _ _) (hw α)),
        Nat.mod_eq_of_lt (hw α)]
    simp only [act, fst_projection_fn, shift_modular, zmod_shift_add, lifted_eval, boolean_component_weight]
    push_cast
    ring
  set x : ℝ := ((κ * (m + 1) : ℕ) : ℝ) with hx
  set τ : ℝ := ((κ * (m + 1) * N₁ : ℕ) : ℝ) / N with hτ
  set S : ℝ := ∑ α : is_norm_on_R2 κ m, Real.log (Q α.2) with h_s_def_2
  have valuation_bound_submodule_2 : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have h_t_pos_2 : (0 : ℝ) < sc.T := by have := sc.sc_T_lower_bound; linarith
  have hx0 : 0 ≤ x := Nat.cast_nonneg _
  have h_x_le_theta : x ≤ 2 * Θ ^ 2 := by
    have hκ := hS.kappa_le_theta_3
    have h_m_le_n_3 : (m : ℝ) ≤ r := Nat.cast_le.mpr hS.m_le_r
    have hr := hS.r_le
    have hΘ := hS.hundred_le_Theta
    have h_nonneg_expression : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
    rw [hx]
    push_cast
    nlinarith
  have g_nonzero_tau : 0 ≤ τ := by positivity
  have h_sum_elim : τ ≤ x * (sc.T ^ 10)⁻¹ := by
    have t_plus_s1_ne : (0 : ℝ) < sc.T ^ 10 := pow_pos h_t_pos_2 10
    rw [hτ, div_le_iff₀ valuation_bound_submodule_2]
    have e1 : ((κ * (m + 1) * N₁ : ℕ) : ℝ) = x * N₁ := by rw [hx]; push_cast; ring
    rw [e1]
    have h2 : (N₁ : ℝ) ≤ (sc.T ^ 10)⁻¹ * N := by
      rw [inv_mul_eq_div, le_div_iff₀ t_plus_s1_ne]; exact hN₁
    calc x * N₁ ≤ x * ((sc.T ^ 10)⁻¹ * N) := mul_le_mul_of_nonneg_left h2 hx0
      _ = x * (sc.T ^ 10)⁻¹ * N := by ring
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun α _ =>
    Real.log_nonneg (by exact_mod_cast NeZero.one_le)
  have filtered_set_2 : S ≤ x * sc.T ^ (1 / 1000 : ℝ) := by
    have hr0 : (0 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg h_t_pos_2.le _
    calc S ≤ ∑ _α : is_norm_on_R2 κ m, sc.T ^ (1 / 1000 : ℝ) :=
          Finset.sum_le_sum fun α _ => le_trans (pair_second_component α.2) (by linarith)
      _ = x * sc.T ^ (1 / 1000 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hx]
          simp [is_norm_on_R2, Fintype.card_prod, Fintype.card_fin]
  obtain ⟨h_prod_ne_zero, hτ1, h_sum_log_bound_3⟩ := linear_bound_involving_sqrt_m hE.main_hypothesis_implies_conclusion_main_hypothesis_bundle hS.hundred_le_Theta (by simpa using hS.theta_power_le_threshold) hx0 h_x_le_theta g_nonzero_tau h_sum_elim hS0 filtered_set_2
  have hM : matrix_word_data.valuation_ordering_property hat S 8 (zmod_equidistribution_main.sieve_decay_power sc 1 * √x) := by
    have hσ : (Fintype.card (is_norm_on_R2 κ m) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      simpa [is_norm_on_R2, Fintype.card_prod, Fintype.card_fin, hx] using h_prod_ne_zero
    have h := zmod_equidistribution_main.product_equidistribution_bound hE.main_hypothesis_implies_conclusion_main_hypothesis_bundle hσ (fun α => le_trans (pair_second_component α.2) (by
      have := Real.rpow_nonneg h_t_pos_2.le (1 / 1000 : ℝ); linarith)) J (le_refl S)
    have hcard : (Fintype.card (is_norm_on_R2 κ m) : ℝ) = x := by simp [is_norm_on_R2, Fintype.card_prod, Fintype.card_fin, hx]
    rw [hcard] at h
    exact matrix_word_data.pullback_predicate_height_bounds shift_map_is_bijective h
  have h_factorization_6 : ((Finset.univ.filter fun p : (ultrametric_germ_davenport (κ := κ) Q × lifted_state 𝓔 N) × (is_norm_on_R2 κ m → ZMod N₁) =>
      act p.1 p.2 ≠ fst_projection_fn p.1 p.2).card : ℝ) ≤
        τ * (Fintype.card (ultrametric_germ_davenport (κ := κ) Q × lifted_state 𝓔 N) * Fintype.card (is_norm_on_R2 κ m → ZMod N₁)) := by
    refine le_trans ?_ (spectral_character_approximation.zmod_cardinality_bounds.product_zmod_existential_bound 𝓔)
    refine Nat.cast_le.mpr (Finset.card_le_card fun p hp => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    by_contra hn
    push Not at hn
    exact hp (hoff p.1 p.2 hn)
  have hB := matrix_word_data.le_approximate_action hA hbij g_nonzero_tau hτ1 (by convert h_factorization_6) hM
  have hC : Le act (matrix_word_data.perturbed_element_construction 1 Prod.fst (matrix_word_data.zero_2 : approximation_data_field_sieve_construction w (ultrametric_germ_davenport (κ := κ) Q × lifted_state 𝓔 N)))
      (matrix_word_data.perturbed_element_construction 1 id (matrix_word_data.zero_2 : approximation_data_field_sieve_construction w (is_norm_on_R2 κ m → ZMod N₁))) 0 :=
    matrix_word_data.le_entropy_transfer hbij 1 Prod.fst id (fun D B α => B α - (((D α).val : ℕ) : ZMod (Q α.2)))
      (fun D B B' h => funext fun α => by simpa using congrFun h α) (fun _ _ => rfl)
  have hD := matrix_word_data.le_additivity hB hC
  have hE : Le act (matrix_word_data.perturbed_element_construction 1 Prod.fst hat) (matrix_word_data.perturbed_element_construction 1 id (matrix_word_data.zero_2 : approximation_data_field_sieve_construction w (is_norm_on_R2 κ m → ZMod N₁)))
      (0 + zmod_equidistribution_main.sieve_decay_power sc 1 * √x + 8 * sqrt_three_tau_power_plus_tau_h τ S + 0) := by
    refine le_invariance_under_agreement (fun X => ?_) (fun X => ?_) hD
    · simp only [matrix_word_data.add, approximation_data_field_sieve_construction.cycle_add, matrix_word_data.perturbed_element_construction, matrix_word_data.zero_2, normed_smul_metric_space.midpoint_zero_left]
    · simp only [matrix_word_data.add, approximation_data_field_sieve_construction.cycle_add, matrix_word_data.perturbed_element_construction, matrix_word_data.zero_2, normed_smul_metric_space.midpoint_zero_left]
  have hF := matrix_word_data.le_equiv_reindex hE (Equiv.prodComm (lifted_state 𝓔 N) (ultrametric_germ_davenport (κ := κ) Q))
  have hG := matrix_word_data.le_fst_projection (fst_projection_fn := fun x D => shift_modular x D) (fun D => shift_bijective D) (fun p d => rfl) hF
  refine matrix_word_data.le_monotone_in_delta (le_invariance_under_agreement (fun X => push_proj_commute _ X) (fun _ => rfl) hG) ?_
  linarith
