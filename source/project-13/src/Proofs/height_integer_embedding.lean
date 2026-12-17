import Proofs.finite_field_poly_bound
import Proofs.nullspace_transcendence_size
import Proofs.hilbert_nullstellensatz_scale_factor
import Proofs.sieve_parameter_inequalities
import Proofs.mapped_submodule_properties
import Proofs.entropy_distance_monotonicity

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.hilbert_nullstellensatz_core.transcendence_size_parameter.Over
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)
variable [size_parameter_class]

namespace over_main_proposition
variable {ι κ : Type} {n s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem ev_extension_simplicity [Fintype ι] (z : ι → witt_vector_over_Zp p) (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) (pl : ℕ → ι)
    (i : Fin s)
    (F : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => n) :
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (dual_truncated_witt_component (s := s) (k := k) n z ρ pl (.inr (.inl i)))
        (pair_shift (κ := κ) (φ := Unit) (s := s) p n F) = ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) z F := by
  unfold pair_shift ev
  rw [MvPolynomial.aeval_rename]
  congr 2
  funext v
  simp [dual_truncated_witt_component, tree_lift_data.iterated_frobenius, truncated_witt_component, embed_bounded_vector, node_weight_hilbert_nullstellensatz_core]

theorem ev_extension_agree_on_overlap [Fintype ι] [Fintype κ] (z : ι → witt_vector_over_Zp p)
    (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) (pl : ℕ → ι) (i j : Fin s)
    (hij : i ≤ j) : ∀ l ∈ prefix_filter_set κ i, dual_truncated_witt_component (s := s) (k := k) n z ρ pl (.inr (.inl i)) l =
      dual_truncated_witt_component (s := s) (k := k) n z ρ pl (.inr (.inl j)) l := by
  intro l hl
  have key : truncated_witt_component (s := s) (k := k) n z ρ pl (.inr (.inl i)) l =
      truncated_witt_component (s := s) (k := k) n z ρ pl (.inr (.inl j)) l := by
    rcases l with m | c | twisted_determinant | ⟨j', m⟩ | w
    · rfl
    · rfl
    · rfl
    · simp only [prefix_filter_set, Finset.mem_filter, Finset.mem_univ, true_and] at hl
      simp [truncated_witt_component, hl, le_trans hl hij]
    · rfl
  simp only [dual_truncated_witt_component, tree_lift_data.iterated_frobenius, key]

theorem sz_positive_evaluation_agreement_and_positivity (k : ℕ) : (0 : ℝ) < size_parameter_class.sz k := by
  exact_mod_cast (show 0 < size_parameter_class.sz k by have := size_parameter_class.lam_ge_100 k; omega)

end over_main_proposition

open over_main_proposition in
theorem main_theorem_number_field_main_result_2 : over_main_proposition := by
  intro h1 h_aeval_invariance hloc h2 h_sub_ne_zero eval_sum_result ι κ _ _ n s k hι hκ quadratic_form_real_part_nonnegativity hnk h_indicator_sum p _ z ρ pl g τ γ x N dp dq hρ
      hp hN h_scaled_bound_5
    factorial_smul_divided_power sieve_nonzero_cond h_rules_length_le h_good_regime F hF
  by_contra kernel_nonzero
  obtain ⟨i, hi, G, hG, h_min_spec⟩ := nullspace_nonvanishing_witness p _ τ γ _ z s F hF kernel_nonzero
  have hs : 0 < s := by omega
  have hk : 1 ≤ k := by omega
  have hsk := h_indicator_sum.le
  have hθ := h_indicator_sum.pos
  have h_theta_bound_5 := h_indicator_sum.count
  have h_theta_bound_4 := positive_less_than_one k s hk hsk
  have h_theta_bound_3 : (4 * k ^ 2 + 2 * k + 1) * k ≤ size_parameter_class.sz k := by
    have := size_parameter_class.lam_ge_100 k
    nlinarith [Nat.mul_le_mul hk (le_refl (k ^ 2)), Nat.mul_le_mul hk (le_refl k)]
  have h_pos_n : 0 < N := lt_of_lt_of_le (sz_positive_evaluation_agreement_and_positivity k) hN
  let i' : Fin s := ⟨i, hi⟩
  let L : Fin s := ⟨s - 1, by omega⟩
  have ik_le_jk_plus_lk : i' ≤ L := Fin.le_iff_val_le_val.2 (by simp only [i', L]; omega)
  set evaluation_map_hilbert_nullstellensatz_core := dual_truncated_witt_component (s := s) (k := k) n z ρ pl with hyv
  have quad_form_nonneg := h_sub_ne_zero ι κ n s k hι hκ quadratic_form_real_part_nonnegativity hnk h_indicator_sum p z ρ pl g τ γ x N h_good_regime (fun c => (hρ c).1) hp hN h_scaled_bound_5
    i' (fun _ => G) (fun _ => hG)
  have homogeneous_form_eval_diophantine_approximation_main_2 : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (evaluation_map_hilbert_nullstellensatz_core (.inr (.inl L)))
      (∏ _a : Fin (floor_scaled_decay k s (i' + 1) N), pair_shift (κ := κ) (φ := Unit) (s := s) p n G) ≠ 0 := by
    rw [map_prod]
    simp only [hyv, ev_extension_simplicity z ρ pl L G]
    rw [Finset.prod_const]
    exact pow_ne_zero _ h_min_spec
  have hE := h_aeval_invariance p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N evaluation_map_hilbert_nullstellensatz_core (.inr (.inl L)) (base_scale_factor k s) (rule_kernel_hilbert_nullstellensatz_core κ n x i')
    (∏ _a : Fin (floor_scaled_decay k s (i' + 1) N), pair_shift (κ := κ) (φ := Unit) (s := s) p n G) homogeneous_form_eval_diophantine_approximation_main_2 hθ
    (fun R hR => quad_form_nonneg R
      (membership_transfer_to p _ (prefix_filter_set (ι := ι) (φ := Unit) κ i') h_pos_n.le (le_transcendence_size_parameter_3 hθ _) hR).1
      (membership_transfer_to p _ (prefix_filter_set (ι := ι) (φ := Unit) κ i') h_pos_n.le (le_transcendence_size_parameter_4 k s _) hR).2)
  have hL : (boolean_formula.atom (move_type.t (.inr (.inl L)) Finset.univ (base_scale_factor k s)) :
      boolean_formula (move_type (diagram_energy_bounds ι κ Unit s) (message_type ι s (block_count_from_fintype ι n s k)))) = atom_construction_hilbert_nullstellensatz_core_3 κ n L := by
    simp only [atom_construction_hilbert_nullstellensatz_core_3, L, at_last_is_univ_hilbert_nullstellensatz_core hs]
  rw [hL] at hE
  have h_main_result_2 := eval_sum_result h1 hloc h2 ι κ n s k hι hκ quadratic_form_real_part_nonnegativity hnk h_indicator_sum p z ρ pl x N dp dq hρ hp hN h_scaled_bound_5
    factorial_smul_divided_power sieve_nonzero_cond h_rules_length_le i'
  have h_submodule_le : term_to_submodule p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N evaluation_map_hilbert_nullstellensatz_core (atom_construction_hilbert_nullstellensatz_core_3 κ n i') ≤
      term_to_submodule p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N evaluation_map_hilbert_nullstellensatz_core (atom_construction_hilbert_nullstellensatz_core_3 κ n L) := by
    have hsub : prefix_filter_set (ι := ι) (φ := Unit) κ i' ⊆ prefix_filter_set (ι := ι) (φ := Unit) κ L := by
      rw [show prefix_filter_set (ι := ι) (φ := Unit) κ L = Finset.univ from at_last_is_univ_hilbert_nullstellensatz_core hs]; exact
          Finset.subset_univ _
    have hc := hloc p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (evaluation_map_hilbert_nullstellensatz_core (.inr (.inl i'))) (evaluation_map_hilbert_nullstellensatz_core (.inr (.inl L)))
      (prefix_filter_set (ι := ι) (φ := Unit) κ i') (prefix_filter_set (ι := ι) (φ := Unit) κ L) (base_scale_factor k s * N)
      (fun l hl j _ => by rw [hyv, ev_extension_agree_on_overlap z ρ pl i' L ik_le_jk_plus_lk l hl]) hsub
    exact Submodule.comap_mono hc
  have spectrum_map_comp := h1 p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N evaluation_map_hilbert_nullstellensatz_core (atom_construction_hilbert_nullstellensatz_core_3 κ n L) (atom_construction_hilbert_nullstellensatz_core_3 κ n i') (rule_kernel_hilbert_nullstellensatz_core κ n x i')
  have house_zero_eq_zero_house_function_and_theta_polynomials := spectrum_map_comp.2.2.2.2.1 h_submodule_le
  have distance_triangle_ineq := spectrum_map_comp.2.2.2.2.2.1
  have hcard := card_bound_hilbert_nullstellensatz_core (ι := ι) (κ := κ) (φ := Unit) hι hκ
      (by simp only [Fintype.card_unit]; omega) hnk hsk
  have hb : (Fintype.card (tree_node_tree_pullback_submodule (node_weight_hilbert_nullstellensatz_core ι κ Unit n s)) : ℝ) ≤ N :=
    (Nat.cast_le.2 (hcard.trans h_theta_bound_3)).trans hN
  have hR := finrank_scaling_inequality (p := p) (dep := node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) hθ h_pos_n hb
  have hD := finrank_positive_hilbert_nullstellensatz_core p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) h_pos_n
  have ideal_restriction_norm_bound : (base_scale_factor k s / 2) ^ Fintype.card (tree_node_tree_pullback_submodule (node_weight_hilbert_nullstellensatz_core ι κ Unit n s)) ≤
      (Module.finrank (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (weight_lt_submodule_graded_ideal_witt_constructions_2 p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1
          (base_scale_factor k s * N)) : ℝ) /
        Module.finrank (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (filtration_dual p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N) :=
    (le_div_iff₀ (by exact_mod_cast hD)).2 hR
  have h_ih_result : growth_factor_expr k s (i' : ℕ) / (size_parameter_class.sz k : ℝ) ≤ growth_factor_expr k s s / (size_parameter_class.sz k : ℝ) :=
    div_le_div_of_nonneg_right (monotone_hilbert_nullstellensatz_core (by simp only [i']; omega)) (sz_positive_evaluation_agreement_and_positivity k).le
  linarith

end bounded_height_framework.hilbert_nullstellensatz_core.transcendence_size_parameter.Over

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.hilbert_nullstellensatz_core.transcendence_size_parameter.Over
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds
  negation_vector_bounds height_bound_monomial_system
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)
variable [size_parameter_class]

namespace over_number_field_step

variable {F : Type} [Field F] [NumberField F]

theorem degree_of_integer (a : ℤ) : log_house (a : 𝓞 F) = negation_vector a := by
  unfold log_house negation_vector
  congr 2
  have h : ((a : 𝓞 F) : F) = ((a : ℤ) : F) := rfl
  rw [h, house_intCast, Int.cast_abs]

theorem valuation_zero_valuation_coeff_bounds : log_house (0 : 𝓞 F) = 0 := by
  have h := degree_of_integer (F := F) 0
  rw [Int.cast_zero] at h
  rw [h, negation_vector_at_zero_is_zero]

theorem height_nat_upper_bound (k : ℕ) {a B : ℕ} (h : a ≤ B) :
    log_house (a : 𝓞 F) ≤ (k + 1 : ℝ) * Real.log ((B + 2) * (k + 1)) := by
  have e : log_house (a : 𝓞 F) = negation_vector (a : ℤ) := by rw [← degree_of_integer (F := F), Int.cast_natCast]
  rw [e]; exact opaque_function_log_bound k h

theorem mul_le_of_le_mul {Q Q' a J : ℝ} (hQ : 0 ≤ Q) (hQQ' : Q ≤ Q') (left_kernel_of_one_minus_eps : 0 ≤ J)
    (h : Q' * a ≤ J) :
    Q * a ≤ J := by
  rcases le_or_gt 0 a with ha | ha
  · exact (mul_le_mul_of_nonneg_right hQQ' ha).trans h
  · have : Q * a ≤ 0 := by nlinarith
    linarith

end over_number_field_step

open over_number_field_step in
theorem main_theorem_number_field_main_result_3 : over_number_field_step := by
  intro h_15 F _ _ ι κ _ _ n s k c1 c2 matrix_divisibility_implies_subspace_preservation four_element_fin_vector h_indicator_sum Q J pl w g τ γ M q y e ρ x left_kernel_of_one_minus_eps hτ hw h_y_decomp hρ h_representation hA
  have hk : 1 ≤ k := by omega
  obtain ⟨h_bound_7, e2_intertwining, h_inv_twelve_bound, hL⟩ := sz_lower_bound_and_log_inequality h_indicator_sum hk
  have h_r_nonneg : (0:ℝ) < size_parameter_class.sz k := by linarith
  have hJ' : ((Q:ℝ) + 1) * (size_parameter_class.sz k : ℝ) ≤ J := by exact_mod_cast left_kernel_of_one_minus_eps
  have h_log_height_nonneg_2 : (0:ℝ) ≤ Q := Nat.cast_nonneg Q
  have tower_height_le_j : (size_parameter_class.sz k : ℝ) ≤ J := by nlinarith
  have h_pos : (0:ℝ) < J := by linarith
  have j_squared_eq_neg_one : (0:ℝ) ≤ J := h_pos.le
  have he1 : 1 / (size_parameter_class.sz k : ℝ) ≤ inverse_twelve_k_sq k / k := by
    have : 1 / (size_parameter_class.sz k : ℝ) ≤ 2 / (size_parameter_class.sz k : ℝ) := by gcongr; norm_num
    linarith
  have h_cast_le_2 : ((Q:ℝ) + 1) * (size_parameter_class.sz k : ℝ) ≤ (((Q + 1) * size_parameter_class.sz k : ℕ) : ℝ) := by
    push_cast; exact le_rfl
  have hQQ' : (Q:ℝ) ≤ (((Q + 1) * size_parameter_class.sz k : ℕ) : ℝ) := by nlinarith
  have q_pos_2 : 0 < (Q + 1) * size_parameter_class.sz k :=
      Nat.mul_pos (Nat.succ_pos Q) (by have := size_parameter_class.lam_ge_100 k; omega)
  have g_nonzero_tau : ∀ l, 0 ≤ τ l := fun l => (hτ l).1
  obtain ⟨-, hA2, -⟩ := hA
  have h_tm_bound : ∀ m, 1 / (size_parameter_class.sz k : ℝ) ≤ (normalized_index_value x m : ℝ) := fun m => by linarith [(hA2 m).1, g_nonzero_tau m]
  have htT : ∀ l, 1 / (size_parameter_class.sz k : ℝ) ≤ (node_scale_map (κ := κ) x l : ℝ) := by
    have h1 : 1 / (size_parameter_class.sz k : ℝ) ≤ ((1 : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_one, div_le_one h_r_nonneg]; linarith
    intro l
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact h_tm_bound m
    · exact h1
    · exact h1
    · exact h_tm_bound m
    · exact h1
  have hgp : ∀ (gp : ι → Fin (block_count_from_fintype ι n s k + 1)) m, ((gp m : ℕ)) ≤ block_count_with_ceil (Fintype.card ι) n k s :=
    fun gp m => Nat.lt_succ_iff.mp (gp m).isLt
  have log_height_upper_bound_height_bounds_and_monotonicity : ∀ l, (Q:ℝ) * (log_house (y l) - e l * Real.log q) ≤ J := fun l =>
    mul_le_of_le_mul h_log_height_nonneg_2 hQQ' j_squared_eq_neg_one (h_y_decomp l).2
  have norm_nonneg_z : ∀ l : diagram_energy_bounds ι κ Unit s, ((0:ℕ):ℝ) * Real.log q ≤
      ((node_scale_map (κ := κ) x l : ℝ) - 1 / (size_parameter_class.sz k : ℝ)) * J :=
    fun l => by rw [Nat.cast_zero, zero_mul]; exact mul_nonneg (by linarith [htT l]) j_squared_eq_neg_one
  have hs0 : ∀ a : 𝓞 F, (Q:ℝ) * log_house a ≤ J → (Q:ℝ) * (log_house a - ((0:ℕ):ℝ) * Real.log q) ≤ J :=
      fun a h => by
    rw [Nat.cast_zero, zero_mul, sub_zero]; exact h
  have h_l_zero : (Q:ℝ) * log_house (0 : 𝓞 F) ≤ J := by rw [valuation_zero_valuation_coeff_bounds, mul_zero]; exact j_squared_eq_neg_one
  have logHeight_nat_bound : ∀ a : ℕ, a ≤ block_count_with_ceil (Fintype.card ι) n k s → (Q:ℝ) * log_house (a : 𝓞 F) ≤ J := fun a ha =>
    Q_a_le_J h_log_height_nonneg_2 (height_nat_upper_bound k ha) hL h_inv_twelve_bound h_r_nonneg hJ'
  have intertwining_structured_decomposition_partition_3 : ∀ j, (e (pl j) : ℝ) * Real.log q ≤ J / 4 := fun j => by
    have h1 := (h_y_decomp (pl j)).1
    have h2 := mul_le_mul_of_nonneg_right (hτ (pl j)).2 j_squared_eq_neg_one
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext l; rfl
  · intro v l
    change ((truncated_exponent_component (κ := κ) (s := s) (k := k) n e pl v l : ℕ) : ℝ) * Real.log q ≤
        ((node_scale_map (κ := κ) x l : ℝ) - 1 / (size_parameter_class.sz k : ℝ)) * J ∧
      (Q : ℝ) * (log_house (truncated_oval_component (s := s) (k := k) n y ρ pl v l) -
        ((truncated_exponent_component (κ := κ) (s := s) (k := k) n e pl v l : ℕ) : ℝ) * Real.log q) ≤ J
    rcases v with _ | i | ⟨i, gp⟩ <;> rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact ⟨norm_nonneg_z _, hs0 _ h_l_zero⟩
    · exact ⟨norm_nonneg_z _, hs0 _ h_l_zero⟩
    · exact ⟨norm_nonneg_z _, hs0 _ h_l_zero⟩
    · exact ⟨norm_nonneg_z _, hs0 _ h_l_zero⟩
    · exact ⟨norm_nonneg_z _, hs0 _ h_l_zero⟩
    · exact ⟨a_le_t_minus_invR_times_J j_squared_eq_neg_one (h_y_decomp m).1 (hA2 m).1 he1, log_height_upper_bound_height_bounds_and_monotonicity m⟩
    · exact ⟨norm_nonneg_z _, hs0 _ h_l_zero⟩
    · exact ⟨a_le_t_minus_invR_times_J_t_eq_one NNReal.coe_one j_squared_eq_neg_one (intertwining_structured_decomposition_partition_3 j) h_bound_7, log_height_upper_bound_height_bounds_and_monotonicity (pl j)⟩
    · by_cases hji : j ≤ i
      · have boolean_component_weight : truncated_oval_component (s := s) (k := k) n y ρ pl (.inr (.inl i))
            (.inr (.inr (.inr (.inl (j, m))))) = y m :=
          ite_eq_left hji
        have homogeneous_form_eval_diophantine_approximation_main_2 : truncated_exponent_component (κ := κ) (s := s) (k := k) n e pl (.inr (.inl i))
            (.inr (.inr (.inr (.inl (j, m))))) =
            e m := ite_eq_left hji
        rw [boolean_component_weight, homogeneous_form_eval_diophantine_approximation_main_2]; exact ⟨a_le_t_minus_invR_times_J j_squared_eq_neg_one (h_y_decomp m).1 (hA2 m).1 he1, log_height_upper_bound_height_bounds_and_monotonicity m⟩
      · have boolean_component_weight : truncated_oval_component (s := s) (k := k) n y ρ pl (.inr (.inl i))
            (.inr (.inr (.inr (.inl (j, m))))) = 0 :=
          ite_eq_right hji
        have homogeneous_form_eval_diophantine_approximation_main_2 : truncated_exponent_component (κ := κ) (s := s) (k := k) n e pl (.inr (.inl i))
            (.inr (.inr (.inr (.inl (j, m))))) =
            0 := ite_eq_right hji
        rw [boolean_component_weight, homogeneous_form_eval_diophantine_approximation_main_2]; exact ⟨norm_nonneg_z _, hs0 _ h_l_zero⟩
    · exact ⟨norm_nonneg_z _, hs0 _ h_l_zero⟩
    · exact ⟨norm_nonneg_z _, hs0 _ (logHeight_nat_bound _ (hgp gp m))⟩
    · exact ⟨norm_nonneg_z _, hs0 _ (qa_le_j_from_constraints h_log_height_nonneg_2 (h_15 F ι k _ (block_count_with_ceil (Fintype.card ι) n k s) J (ρ c)
          (fun m => (gp m : ℕ)) c1
        q_pos_2 (hgp gp) (hρ c)) h_cast_le_2 h_bound_7 hL h_inv_twelve_bound hJ')⟩
    · exact ⟨norm_nonneg_z _, hs0 _ (logHeight_nat_bound _ (hgp gp _))⟩
    · by_cases hji : j ≤ i
      · have boolean_component_weight : truncated_oval_component (s := s) (k := k) n y ρ pl (.inr (.inr (i, gp)))
            (.inr (.inr (.inr (.inl (j, m))))) =
            ((gp m : ℕ) : 𝓞 F) := ite_eq_left hji
        rw [boolean_component_weight]; exact ⟨norm_nonneg_z _, hs0 _ (logHeight_nat_bound _ (hgp gp m))⟩
      · have boolean_component_weight : truncated_oval_component (s := s) (k := k) n y ρ pl (.inr (.inr (i, gp)))
            (.inr (.inr (.inr (.inl (j, m))))) =
            0 := ite_eq_right hji
        rw [boolean_component_weight]; exact ⟨norm_nonneg_z _, hs0 _ h_l_zero⟩
    · exact ⟨norm_nonneg_z _, hs0 _ h_l_zero⟩
  · intro v boolean_component_weight
    rcases v with _ | i | ⟨i, gp⟩
    · funext l; rfl
    · exact absurd rfl (boolean_component_weight i)
    · funext l; rfl
  · intro r hr l
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    change indicator_weight_function_transcendence_size_parameter κ x i l = node_scale_map (κ := κ) x l ∨
      (indicator_weight_function_transcendence_size_parameter κ x i l = 0 ∧ truncated_oval_component (s := s) (k := k) n y ρ pl (.inr (.inl i)) l = 0)
    unfold indicator_weight_function_transcendence_size_parameter
    split_ifs with hl
    · exact Or.inl rfl
    · refine Or.inr ⟨rfl, ?_⟩
      rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
      · exact absurd (by simp [prefix_filter_set]) hl
      · exact absurd (by simp [prefix_filter_set]) hl
      · exact absurd (by simp [prefix_filter_set]) hl
      · have hji : ¬ j ≤ i := fun h => hl (by simp [prefix_filter_set, h])
        exact ite_eq_right hji
      · exact absurd (by simp [prefix_filter_set]) hl
  · intro r hr f hf
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    obtain ⟨f, -, rfl⟩ := List.mem_map.1 hf
    change y (pl i) ∣ M ∧ 2 * normalized_norm (y (pl i)) ≤ (((1 : ℝ≥0) : ℝ) - 1 / (size_parameter_class.sz k : ℝ)) * J
    obtain ⟨-, h_bound_result, h_pos_weight⟩ := hw i i.2
    rw [h_representation i i.2]
    exact ⟨h_bound_result, two_a_le_t_minus_invR_times_J NNReal.coe_one j_squared_eq_neg_one h_pos_weight h_bound_7⟩

theorem over_result_main : over_statement := by
  intro ι κ _ _ n s k x r hr
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  exact (List.length_map _).trans_le <| (List.length_filter_le _ _).trans <| by simp

end bounded_height_framework.hilbert_nullstellensatz_core.transcendence_size_parameter.Over

end

end
