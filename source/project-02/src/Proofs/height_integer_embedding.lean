import Proofs.polynomial_bound_statements
import Proofs.negation_vector_bounds_2

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.hilbert_nullstellensatz_core.transcendence_size_parameter.Over
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds negation_vector_bounds height_bound_monomial_system
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)
variable [has_nat_size]

namespace height_integer_embedding

variable {F : Type} [Field F] [NumberField F]

theorem height_int_eq_abs (a : ℤ) : log_house (a : 𝓞 F) = negation_vector a := by
  unfold log_house negation_vector
  congr 2
  have h : ((a : 𝓞 F) : F) = ((a : ℤ) : F) := rfl
  rw [h, house_intCast, Int.cast_abs]

theorem zero_valuation_height_bounds_9 : log_house (0 : 𝓞 F) = 0 := by
  have h := height_int_eq_abs (F := F) 0
  rw [Int.cast_zero] at h
  rw [h, negation_vector_at_zero_is_zero]

theorem height_nat_upper_bound (k : ℕ) {a B : ℕ} (h : a ≤ B) :
    log_house (a : 𝓞 F) ≤ (k + 1 : ℝ) * Real.log ((B + 2) * (k + 1)) := by
  have e : log_house (a : 𝓞 F) = negation_vector (a : ℤ) := by rw [← height_int_eq_abs (F := F), Int.cast_natCast]
  rw [e]; exact opaque_function_log_bound k h

theorem monotone_mul_le {Q Q' a J : ℝ} (hQ : 0 ≤ Q) (hQQ' : Q ≤ Q') (left_kernel_of_one_minus_eps : 0 ≤ J) (h : Q' * a ≤ J) :
    Q * a ≤ J := by
  rcases le_or_gt 0 a with ha | ha
  · exact (mul_le_mul_of_nonneg_right hQQ' ha).trans h
  · have : Q * a ≤ 0 := by nlinarith
    linarith

end height_integer_embedding

def over_number_field_main_prop : Prop := divisibility_ideal_closure_properties → evaluation_log_bound → ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι]
    [Fintype κ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → tree_data_validity ι κ Unit n s k →
  ∀ (Q : ℕ) (J : ℝ) (pl : ℕ → ι) (w : ℕ → 𝓞 F) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F) (q : ℕ)
    (y : ι → 𝓞 F) (e : ι → ℕ) (ρ : κ → MvPolynomial ι (𝓞 F)) (x : configuration_type_transcendence_size_parameter_2 ι Unit s k),
    (((Q + 1) * has_nat_size.sz k : ℕ) : ℝ) ≤ J → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ w j ∣ M ∧ cone_height (w j) ≤ J / 4) →
    (∀ l, e l * Real.log q ≤ τ l * J ∧ (((Q + 1) * has_nat_size.sz k : ℕ) : ℝ) * (log_house (y l) - e l * Real.log q) ≤ J) →
    (∀ i, bounded_polynomial_condition_algebraic_number_theory_minkowski_2 k ((Q + 1) * has_nat_size.sz k) J (ρ i)) → (∀ j < s, y (pl j) = w j) → valid_assignment_conditions x (fun j _ => g j) τ γ →
    m3_bound_coefficient n F ≤ J → (∀ l, m3_bound_coefficient n F ≤ τ l * J ∧ approximation_by_surjective_eval n (y l)) →
    (∀ i, ∃ P : MvPolynomial ι ℤ, ρ i = MvPolynomial.map (Int.castRingHom _) P) →
    diophantine_approximation_data_algebraic_number_theory_minkowski (main_structure_instance_transcendence_size_parameter ι κ Unit n s k x) Q J q M (truncated_oval_component (s := s) (k := k) n y ρ pl)
      (truncated_exponent_component (s := s) (k := k) n e pl)

open height_integer_embedding in
theorem over_number_field_main_proof : over_number_field_main_prop := by
  intro flat h_49 F _ _ ι κ _ _ n s k c1 c2 matrix_divisibility_implies_subspace_preservation four_element_fin_vector h_indicator_sum Q J pl w g τ γ M q y e ρ x left_kernel_of_one_minus_eps hτ hw h_y_decomp hρ h_representation hA hF hy hint
  have hk : 1 ≤ k := by omega
  obtain ⟨h_bound_17, e2_intertwining, h_inv_twelve_bound, hL⟩ := sz_and_ratio_bounds h_indicator_sum hk
  have h_r_nonneg : (0:ℝ) < has_nat_size.sz k := by linarith
  have hJ' : ((Q:ℝ) + 1) * (has_nat_size.sz k : ℝ) ≤ J := by exact_mod_cast left_kernel_of_one_minus_eps
  have h_log_height_nonneg_2 : (0:ℝ) ≤ Q := Nat.cast_nonneg Q
  have tower_height_le_j : (has_nat_size.sz k : ℝ) ≤ J := by nlinarith
  have h_pos_2 : (0:ℝ) < J := by linarith
  have j_squared_eq_neg_one : (0:ℝ) ≤ J := h_pos_2.le
  have he1 : 1 / (has_nat_size.sz k : ℝ) ≤ inverse_twelve_k_sq k / k := by
    have : 1 / (has_nat_size.sz k : ℝ) ≤ 2 / (has_nat_size.sz k : ℝ) := by gcongr; norm_num
    linarith
  have h_cast_le_3 : ((Q:ℝ) + 1) * (has_nat_size.sz k : ℝ) ≤ (((Q + 1) * has_nat_size.sz k : ℕ) : ℝ) := by push_cast; exact le_rfl
  have hQQ' : (Q:ℝ) ≤ (((Q + 1) * has_nat_size.sz k : ℕ) : ℝ) := by nlinarith
  have q_pos_2 : 0 < (Q + 1) * has_nat_size.sz k := Nat.mul_pos (Nat.succ_pos Q) (by have := has_nat_size.sigma_tendsto_at_top k; omega)
  have g_nonzero_tau : ∀ l, 0 ≤ τ l := fun l => (hτ l).1
  obtain ⟨-, hA2, -⟩ := hA
  have h_tm_bound : ∀ m, 1 / (has_nat_size.sz k : ℝ) ≤ (normalized_index_value x m : ℝ) := fun m => by linarith [(hA2 m).1, g_nonzero_tau m]
  have htT : ∀ l, 1 / (has_nat_size.sz k : ℝ) ≤ (node_scale_map (κ := κ) x l : ℝ) := by
    have h1 : 1 / (has_nat_size.sz k : ℝ) ≤ ((1 : ℝ≥0) : ℝ) := by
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
    monotone_mul_le h_log_height_nonneg_2 hQQ' j_squared_eq_neg_one (h_y_decomp l).2
  have norm_nonneg_z : ∀ l : diagram_energy_bounds ι κ Unit s, ((0:ℕ):ℝ) * Real.log q ≤ ((node_scale_map (κ := κ) x l : ℝ) - 1 / (has_nat_size.sz k : ℝ)) * J :=
    fun l => by rw [Nat.cast_zero, zero_mul]; exact mul_nonneg (by linarith [htT l]) j_squared_eq_neg_one
  have hs0 : ∀ a : 𝓞 F, (Q:ℝ) * log_house a ≤ J → (Q:ℝ) * (log_house a - ((0:ℕ):ℝ) * Real.log q) ≤ J := fun a h => by
    rw [Nat.cast_zero, zero_mul, sub_zero]; exact h
  have h_l_zero : (Q:ℝ) * log_house (0 : 𝓞 F) ≤ J := by rw [zero_valuation_height_bounds_9, mul_zero]; exact j_squared_eq_neg_one
  have logHeight_nat_bound : ∀ a : ℕ, a ≤ block_count_with_ceil (Fintype.card ι) n k s → (Q:ℝ) * log_house (a : 𝓞 F) ≤ J := fun a ha =>
    Q_a_le_J h_log_height_nonneg_2 (height_nat_upper_bound k ha) hL h_inv_twelve_bound h_r_nonneg hJ'
  have intertwining_structured_decomposition_partition_3 : ∀ j, (e (pl j) : ℝ) * Real.log q ≤ J / 4 := fun j => by
    have h1 := (h_y_decomp (pl j)).1
    have h2 := mul_le_mul_of_nonneg_right (hτ (pl j)).2 j_squared_eq_neg_one
    linarith
  have h_j_bound_5 : ∀ v, (∀ i, v ≠ .inr (.inl i)) → ∀ l, ∃ c : ℤ, truncated_oval_component (s := s) (k := k) n y ρ pl v l = c := by
    intro v frame_derivative_formula l
    rcases v with _ | i | ⟨i, gp⟩
    · exact ⟨0, Int.cast_zero.symm⟩
    · exact absurd rfl (frame_derivative_formula i)
    · rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
      · exact ⟨(gp m : ℕ), (Int.cast_natCast _).symm⟩
      · obtain ⟨P, hP⟩ := hint c
        refine ⟨eval (fun m => ((gp m : ℕ) : ℤ)) P, ?_⟩
        change eval (fun m => ((gp m : ℕ) : 𝓞 F)) (ρ c) = Int.castRingHom _ _
        rw [hP, eval_map, eval₂_comp]
        exact congrArg (eval₂ _ · P) (funext fun m => (Int.cast_natCast _).symm)
      · exact ⟨(gp (pl j) : ℕ), (Int.cast_natCast _).symm⟩
      · by_cases hji : j ≤ i
        · exact ⟨(gp m : ℕ), (ite_eq_left hji).trans (Int.cast_natCast _).symm⟩
        · exact ⟨0, (ite_eq_right hji).trans Int.cast_zero.symm⟩
      · exact ⟨0, Int.cast_zero.symm⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, hF, fun l => ?_, fun v l => ?_, h_j_bound_5⟩
  · funext l; rfl
  · intro v l
    change ((truncated_exponent_component (κ := κ) (s := s) (k := k) n e pl v l : ℕ) : ℝ) * Real.log q ≤
        ((node_scale_map (κ := κ) x l : ℝ) - 1 / (has_nat_size.sz k : ℝ)) * J ∧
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
    · exact ⟨a_le_t_minus_invR_times_J_t_eq_one NNReal.coe_one j_squared_eq_neg_one (intertwining_structured_decomposition_partition_3 j) h_bound_17, log_height_upper_bound_height_bounds_and_monotonicity (pl j)⟩
    · by_cases hji : j ≤ i
      · have frame_derivative_formula : truncated_oval_component (s := s) (k := k) n y ρ pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) = y m :=
          ite_eq_left hji
        have homogeneous_form_eval_diophantine_approximation_main_2 : truncated_exponent_component (κ := κ) (s := s) (k := k) n e pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) =
            e m := ite_eq_left hji
        rw [frame_derivative_formula, homogeneous_form_eval_diophantine_approximation_main_2]; exact ⟨a_le_t_minus_invR_times_J j_squared_eq_neg_one (h_y_decomp m).1 (hA2 m).1 he1, log_height_upper_bound_height_bounds_and_monotonicity m⟩
      · have frame_derivative_formula : truncated_oval_component (s := s) (k := k) n y ρ pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) = 0 :=
          ite_eq_right hji
        have homogeneous_form_eval_diophantine_approximation_main_2 : truncated_exponent_component (κ := κ) (s := s) (k := k) n e pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) =
            0 := ite_eq_right hji
        rw [frame_derivative_formula, homogeneous_form_eval_diophantine_approximation_main_2]; exact ⟨norm_nonneg_z _, hs0 _ h_l_zero⟩
    · exact ⟨norm_nonneg_z _, hs0 _ h_l_zero⟩
    · exact ⟨norm_nonneg_z _, hs0 _ (logHeight_nat_bound _ (hgp gp m))⟩
    · exact ⟨norm_nonneg_z _, hs0 _ (bound_qa_le_j_negation_vector_bounds_3 h_log_height_nonneg_2 (h_49 F ι k _ (block_count_with_ceil (Fintype.card ι) n k s) J (ρ c) (fun m => (gp m : ℕ)) c1
        q_pos_2 (hgp gp) (hρ c)) h_cast_le_3 h_bound_17 hL h_inv_twelve_bound hJ')⟩
    · exact ⟨norm_nonneg_z _, hs0 _ (logHeight_nat_bound _ (hgp gp _))⟩
    · by_cases hji : j ≤ i
      · have frame_derivative_formula : truncated_oval_component (s := s) (k := k) n y ρ pl (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) =
            ((gp m : ℕ) : 𝓞 F) := ite_eq_left hji
        rw [frame_derivative_formula]; exact ⟨norm_nonneg_z _, hs0 _ (logHeight_nat_bound _ (hgp gp m))⟩
      · have frame_derivative_formula : truncated_oval_component (s := s) (k := k) n y ρ pl (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) =
            0 := ite_eq_right hji
        rw [frame_derivative_formula]; exact ⟨norm_nonneg_z _, hs0 _ h_l_zero⟩
    · exact ⟨norm_nonneg_z _, hs0 _ h_l_zero⟩
  · intro v frame_derivative_formula
    rcases v with _ | i | ⟨i, gp⟩
    · funext l; rfl
    · exact absurd rfl (frame_derivative_formula i)
    · funext l; rfl
  · intro r hr l
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    change indicator_weight_hilbert_nullstellensatz_core κ x i l = node_scale_map (κ := κ) x l ∨
      (indicator_weight_hilbert_nullstellensatz_core κ x i l = 0 ∧ truncated_oval_component (s := s) (k := k) n y ρ pl (.inr (.inl i)) l = 0)
    unfold indicator_weight_hilbert_nullstellensatz_core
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
    change y (pl i) ∣ M ∧ 2 * cone_height (y (pl i)) ≤ (((1 : ℝ≥0) : ℝ) - 1 / (has_nat_size.sz k : ℝ)) * J
    obtain ⟨-, h_bound_result_3, h_pos_weight⟩ := hw i i.2
    rw [h_representation i i.2]
    exact ⟨h_bound_result_3, two_a_le_t_minus_invR_times_J NNReal.coe_one j_squared_eq_neg_one h_pos_weight h_bound_17⟩
  · have main : ∀ m, m3_bound_coefficient n F ≤ (normalized_index_value x m : ℝ) * J := fun m => (hy m).1.trans
      (mul_le_mul_of_nonneg_right (by linarith [(hA2 m).1, one_div_pos.2 h_r_nonneg]) j_squared_eq_neg_one)
    have one : m3_bound_coefficient n F ≤ ((1 : ℝ≥0) : ℝ) * J := by rwa [NNReal.coe_one, one_mul]
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    exacts [main m, one, one, main m, one]
  · have zero : approximation_by_surjective_eval n (0 : 𝓞 F) := Int.cast_zero (R := 𝓞 F) ▸ (flat (𝓞 F) n).1 0
    by_cases frame_derivative_formula : ∀ i, v ≠ .inr (.inl i)
    · obtain ⟨c, hc⟩ := h_j_bound_5 v frame_derivative_formula l
      exact hc ▸ (flat (𝓞 F) n).1 c
    · obtain ⟨i, rfl⟩ : ∃ i, v = .inr (.inl i) := by simpa using frame_derivative_formula
      rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
      · exact (hy m).2
      · exact zero
      · exact (hy (pl j)).2
      · change approximation_by_surjective_eval n (if j ≤ i then y m else 0)
        split_ifs
        exacts [(hy m).2, zero]
      · exact zero

theorem over_result_main : over_statement := by
  intro ι κ _ _ n s k x r hr
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  exact (List.length_map _).trans_le <| (List.length_filter_le _ _).trans <| by simp

end bounded_height_framework.hilbert_nullstellensatz_core.transcendence_size_parameter.Over
