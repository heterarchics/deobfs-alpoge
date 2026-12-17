module

public import Proofs.node_poly_submodule_lift
public import Proofs.log_sieve_bound
public import Proofs.weighted_sum_transform
public import Proofs.neron_embedding_fullness

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial normed_smul_metric_space

namespace pullback_submodule_and_distance_bounds

private def clipped_square (a x : ℝ) : ℝ := (max 0 (min x |a|)) ^ 2

private theorem clipped_square_monotone (a : ℝ) {x y : ℝ} (h : x ≤ y) : clipped_square a x ≤ clipped_square a y := by
  unfold clipped_square
  exact pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (min_le_min h le_rfl)) 2

private theorem clipped_square_le_sq (a x : ℝ) : clipped_square a x ≤ a ^ 2 := by
  unfold clipped_square
  rw [← sq_abs a]
  exact pow_le_pow_left₀ (le_max_left _ _) (max_le (abs_nonneg a) (min_le_right _ _)) 2

private theorem at_zero_eq_zero_pullback_submodule_and_distance_bounds (a : ℝ) : clipped_square a 0 = 0 := by
  unfold clipped_square
  rw [min_eq_left (abs_nonneg a)]
  simp

private theorem difference_lower_bound (a : ℝ) (t i : ℕ) (hi : 2 ^ t < i) :
    (2 : ℝ) ^ t * ((Set.Ici (i : ℝ)).indicator (1 : ℝ → ℝ) a + (Set.Iio (1 - (i : ℝ))).indicator 1 a) ≤
      clipped_square a ((i : ℝ) - 1) - clipped_square a ((i : ℝ) - 2) := by
  have h1t : (1 : ℝ) ≤ 2 ^ t := one_le_pow₀ (by norm_num)
  have h2t : (2 : ℝ) ^ t + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt hi
  have hmono := clipped_square_monotone a (show (i : ℝ) - 2 ≤ (i : ℝ) - 1 by linarith)
  have lambda_at_least_100 : (i : ℝ) - 1 ≤ |a| → (2 : ℝ) ^ t ≤ clipped_square a ((i : ℝ) - 1) - clipped_square a ((i : ℝ) - 2) := by
    intro ha
    unfold clipped_square
    rw [min_eq_left ha, min_eq_left (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
    nlinarith
  simp only [Set.indicator, Set.mem_Ici, Set.mem_Iio, Pi.one_apply]
  split_ifs with ha hb hb
  · linarith
  · have := lambda_at_least_100 (by rw [abs_of_pos (by linarith)]; linarith)
    linarith
  · have := lambda_at_least_100 (by rw [abs_of_neg (by linarith)]; linarith)
    linarith
  · linarith

private theorem telescoping_sum_difference_pullback_submodule_and_distance_bounds (f : ℝ → ℝ) (m n : ℕ) (h : m ≤ n) :
    ∑ i ∈ Finset.Ioc m n, (f ((i : ℝ) - 1) - f ((i : ℝ) - 2)) = f ((n : ℝ) - 1) - f ((m : ℝ) - 1) := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [Finset.sum_Ioc_succ_top hmn, ih]
    push_cast
    ring_nf

private theorem dyadic_indicator_sum_bound (a : ℝ) (ν : ℕ) :
    ∑ t ∈ Finset.range ν, (2 : ℝ) ^ t * ∑ i ∈ Finset.Ioc (2 ^ t : ℕ) (2 ^ (t + 1)),
      ((Set.Ici (i : ℝ)).indicator (1 : ℝ → ℝ) a + (Set.Iio (1 - (i : ℝ))).indicator 1 a) ≤ a ^ 2 := by
  calc _ ≤ ∑ t ∈ Finset.range ν, ∑ i ∈ Finset.Ioc (2 ^ t : ℕ) (2 ^ (t + 1)),
          (clipped_square a ((i : ℝ) - 1) - clipped_square a ((i : ℝ) - 2)) := by
        refine Finset.sum_le_sum fun t _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i hi => difference_lower_bound a t i (Finset.mem_Ioc.1 hi).1
    _ = ∑ t ∈ Finset.range ν, (clipped_square a ((2 : ℝ) ^ (t + 1) - 1) - clipped_square a ((2 : ℝ) ^ t - 1)) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [telescoping_sum_difference_pullback_submodule_and_distance_bounds _ _ _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ t))]
        push_cast
        rfl
    _ = clipped_square a ((2 : ℝ) ^ ν - 1) - clipped_square a ((2 : ℝ) ^ 0 - 1) :=
        Finset.sum_range_sub (fun t => clipped_square a ((2 : ℝ) ^ t - 1)) ν
    _ ≤ a ^ 2 := by
        rw [pow_zero, sub_self, at_zero_eq_zero_pullback_submodule_and_distance_bounds, sub_zero]
        exact clipped_square_le_sq a _

private theorem fin_sum_reindexing_identity (F : ℝ → ℝ) (b : ℕ) :
    ∑ m : Fin (2 * (2 * b)), (if (m : ℕ) < b then F (2 * (b : ℝ) - m) else
      if (m : ℕ) < 3 * b then 0 else 1 - F (2 * (b : ℝ) - m)) =
      ∑ i ∈ Finset.Ioc b (2 * b), (F i + 1 - F (1 - i)) := by
  have hfin := Fin.sum_univ_eq_sum_range (fun m : ℕ => if m < b then F (2 * (b : ℝ) - m) else
      if m < 3 * b then 0 else 1 - F (2 * (b : ℝ) - m)) (2 * (2 * b))
  rw [hfin, ← Finset.sum_range_add_sum_Ico _ (show b ≤ 2 * (2 * b) by omega),
    ← Finset.sum_Ico_consecutive _ (show b ≤ 3 * b by omega) (show 3 * b ≤ 2 * (2 * b) by omega)]
  have h1 : ∑ m ∈ Finset.range b, (if m < b then F (2 * (b : ℝ) - m) else
      if m < 3 * b then 0 else 1 - F (2 * (b : ℝ) - m)) = ∑ m ∈ Finset.range b, F (2 * (b : ℝ) - m) :=
    Finset.sum_congr rfl fun m hm => by simp only [Finset.mem_range.1 hm, ↓reduceIte]
  have h2 : ∑ m ∈ Finset.Ico b (3 * b), (if m < b then F (2 * (b : ℝ) - m) else
      if m < 3 * b then 0 else 1 - F (2 * (b : ℝ) - m)) = 0 :=
    Finset.sum_eq_zero fun m hm => by
      obtain ⟨h, h'⟩ := Finset.mem_Ico.1 hm
      simp only [show ¬ m < b by omega, h', ↓reduceIte]
  have h3 : ∑ m ∈ Finset.Ico (3 * b) (2 * (2 * b)), (if m < b then F (2 * (b : ℝ) - m) else
      if m < 3 * b then 0 else 1 - F (2 * (b : ℝ) - m)) =
      ∑ m ∈ Finset.Ico (3 * b) (2 * (2 * b)), (1 - F (2 * (b : ℝ) - m)) :=
    Finset.sum_congr rfl fun m hm => by
      obtain ⟨h, h'⟩ := Finset.mem_Ico.1 hm
      simp only [show ¬ m < b by omega, show ¬ m < 3 * b by omega, ↓reduceIte]
  rw [h1, h2, h3, zero_add]
  have hsplit : ∑ i ∈ Finset.Ioc b (2 * b), (F i + 1 - F (1 - i)) =
      ∑ i ∈ Finset.Ioc b (2 * b), F i + ∑ i ∈ Finset.Ioc b (2 * b), (1 - F (1 - i)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsplit]
  congr 1
  · refine Finset.sum_nbij' (fun m => 2 * b - m) (fun i => 2 * b - i) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_range, Finset.mem_Ioc] at ha ⊢
      omega
    · intro a ha
      simp only [Finset.mem_range, Finset.mem_Ioc] at ha ⊢
      omega
    · intro a ha
      simp only [Finset.mem_range] at ha
      omega
    · intro a ha
      simp only [Finset.mem_Ioc] at ha
      omega
    · intro a ha
      simp only [Finset.mem_range] at ha
      rw [Nat.cast_sub (by omega : a ≤ 2 * b)]
      push_cast
      ring_nf
  · refine Finset.sum_nbij' (fun m => m + 1 - 2 * b) (fun i => i + 2 * b - 1) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_Ico, Finset.mem_Ioc] at ha ⊢
      omega
    · intro a ha
      simp only [Finset.mem_Ico, Finset.mem_Ioc] at ha ⊢
      omega
    · intro a ha
      simp only [Finset.mem_Ico] at ha
      omega
    · intro a ha
      simp only [Finset.mem_Ioc] at ha
      omega
    · intro a ha
      simp only [Finset.mem_Ico] at ha
      rw [Nat.cast_sub (by omega : 2 * b ≤ a + 1)]
      push_cast
      ring_nf

theorem doubling_step_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : matroid_structure_entropy_decomposition_determinant_3) (d : entropy_structure A) (k : ℕ) (node : Fin k → ℤ) (H b : ℕ)
    (z : Fin k → A.M.F),
    Function.Injective node → 1 ≤ H → (∀ v, |node v| ≤ H) → 1 ≤ b → (∀ v, A.finite_step_range_condition (z v)) →
      degree_drop node d (2 * b) (step_sub_module z (2 * b)) ≤ degree_drop node d b (step_sub_module z b) +
        C * k * b * Real.log (2 * H) * ∑ v, ∑ i ∈ Finset.Ioc b (2 * b),
          (finite_strict_complete_distance.is_pow_of_succ ((z v).step (i : ℝ)) + 1 - finite_strict_complete_distance.is_pow_of_succ ((z v).step (1 - (i : ℝ)))) +
        C * entropy_bound_m (12 * k * b) := by
  classical
  obtain ⟨C, hC⟩ := difference_lipschitz
  refine ⟨2 * |C|, by positivity, ?_⟩
  intro A d k node H b z hinj hH extended_node_to_base hb hz
  let derivation_integrality : Fin k → Fin (2 * (2 * b)) → A.M.Sub Unit := fun v m => (z v).step (2 * (b : ℝ) - m)
  let independent_set_extension_defect_element : Fin k → Fin (2 * (2 * b)) → A.M.Sub Unit := fun v m =>
    if (m : ℕ) < b then ⊥ else if (m : ℕ) < 3 * b then (z v).step (2 * (b : ℝ) - m) else ⊤
  let upper_sub : Fin k → Fin (2 * (2 * b)) → A.M.Sub Unit := fun v m => derivation_integrality v m ⊓ independent_set_extension_defect_element v m
  have e2 : step_sub_module z (2 * b) = sub_module_lift derivation_integrality := by
    simp only [step_sub_module, sub_module_lift, derivation_integrality, Nat.cast_mul, Nat.cast_ofNat]
  have e1 : construct_step_submodule z b = sub_module_lift independent_set_extension_defect_element := rfl
  have exponential_inverse_for_level_two : ∀ v, Monotone (derivation_integrality v) := fun v m m' h => (z v).anti (by
    have : ((m : ℕ) : ℝ) ≤ ((m' : ℕ) : ℝ) := Nat.cast_le.mpr h
    linarith)
  have hm1 : ∀ v, Monotone (independent_set_extension_defect_element v) := by
    intro v m m' h
    have h' : (m : ℕ) ≤ m' := h
    have hr : ((m : ℕ) : ℝ) ≤ ((m' : ℕ) : ℝ) := Nat.cast_le.mpr h'
    simp only [independent_set_extension_defect_element]
    split_ifs <;> first | exact bot_le | exact le_top | exact le_rfl | exact (z v).anti (by linarith) | omega
  have hm0 : ∀ v, Monotone (upper_sub v) := fun v => (exponential_inverse_for_level_two v).inf (hm1 v)
  have exists_lift_with_decomposition : ∀ v m, A.sub_module_closure_inductive (derivation_integrality v m) := fun v m => (hz v).2 _
  have hw1 : ∀ v m, A.sub_module_closure_inductive (independent_set_extension_defect_element v m) := by
    intro v m
    simp only [independent_set_extension_defect_element]
    split_ifs
    exacts [bottom_submodule_is_good, (hz v).2 _, top_submodule_is_good]
  have hw0 : ∀ v m, A.sub_module_closure_inductive (upper_sub v m) := fun v m => good_closed_under_meet (exists_lift_with_decomposition v m) (hw1 v m)
  have hb2 : 1 ≤ 2 * b := by omega
  have l1 := hC A d k node H (2 * b) derivation_integrality upper_sub hinj hH extended_node_to_base hb2 exponential_inverse_for_level_two hm0 (fun v m => inf_le_left) exists_lift_with_decomposition hw0
  have choice_q_H_pi_bound := hC A d k node H (2 * b) independent_set_extension_defect_element upper_sub hinj hH extended_node_to_base hb2 hm1 hm0 (fun v m => inf_le_right) hw1 hw0
  obtain ⟨matrix_zero_result, matrix_zero_from_common_eigenvector_annihilation⟩ := degree_equality_pull_double node d hinj hb hz
  have h_intertwine_eq : degree_drop node d (2 * b) (sub_module_lift independent_set_extension_defect_element) = degree_drop node d b (step_sub_module z b) := by
    rw [← e1]
    unfold degree_drop
    rw [matrix_zero_result, matrix_zero_from_common_eigenvector_annihilation]
  have hlg : ∀ U : Fin k → Fin (2 * (2 * b)) → A.M.Sub Unit,
      finite_strict_complete_distance.is_pow_of_succ (sub_module_lift U) = ∑ v, ∑ m, finite_strict_complete_distance.is_pow_of_succ (U v m) := by
    intro U
    unfold sub_module_lift
    rw [finite_strict_complete_distance.rank_of_pi_sub_eq_sum_rank]
    simp only [matrix_step_filtration_foundations.card_pi_unit_eq_sum]
  have log_cubed_sum_eq : ∀ v, ∑ m, finite_strict_complete_distance.is_pow_of_succ (derivation_integrality v m) - ∑ m, finite_strict_complete_distance.is_pow_of_succ (upper_sub v m) +
      (∑ m, finite_strict_complete_distance.is_pow_of_succ (independent_set_extension_defect_element v m) - ∑ m, finite_strict_complete_distance.is_pow_of_succ (upper_sub v m)) = ∑ i ∈ Finset.Ioc b (2 * b),
        (finite_strict_complete_distance.is_pow_of_succ ((z v).step (i : ℝ)) + 1 - finite_strict_complete_distance.is_pow_of_succ ((z v).step (1 - (i : ℝ)))) := by
    intro v
    rw [← fin_sum_reindexing_identity (fun x => finite_strict_complete_distance.is_pow_of_succ ((z v).step x)) b, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [upper_sub, independent_set_extension_defect_element, derivation_integrality]
    split_ifs
    · rw [inf_bot_eq, finite_strict_complete_distance.rank_bot_zero]
      ring
    · rw [inf_idem]
      ring
    · rw [inf_top_eq, approximate_embedding_pairing.rank_top_formula A Unit]
      simp
  have hS : finite_strict_complete_distance.is_pow_of_succ (sub_module_lift derivation_integrality) - finite_strict_complete_distance.is_pow_of_succ (sub_module_lift upper_sub) + (finite_strict_complete_distance.is_pow_of_succ (sub_module_lift independent_set_extension_defect_element) - finite_strict_complete_distance.is_pow_of_succ (sub_module_lift upper_sub)) =
      ∑ v, ∑ i ∈ Finset.Ioc b (2 * b),
        (finite_strict_complete_distance.is_pow_of_succ ((z v).step (i : ℝ)) + 1 - finite_strict_complete_distance.is_pow_of_succ ((z v).step (1 - (i : ℝ)))) := by
    rw [hlg, hlg, hlg, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => log_cubed_sum_eq v
  have hS0 : 0 ≤ ∑ v, ∑ i ∈ Finset.Ioc b (2 * b),
      (finite_strict_complete_distance.is_pow_of_succ ((z v).step (i : ℝ)) + 1 - finite_strict_complete_distance.is_pow_of_succ ((z v).step (1 - (i : ℝ)))) := by
    refine Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun i _ => ?_
    have h0 := finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule ((z v).step (i : ℝ))
    have h1 : finite_strict_complete_distance.is_pow_of_succ ((z v).step (1 - (i : ℝ))) ≤ 1 := by
      have := finite_strict_complete_distance.rank_monotone_in_naturals (le_top : (z v).step (1 - (i : ℝ)) ≤ ⊤)
      rw [approximate_embedding_pairing.rank_top_formula A Unit] at this
      simpa using this
    linarith
  rw [e2, ← h_intertwine_eq]
  rw [show 6 * k * (2 * b) = 12 * k * b by ring] at l1 choice_q_H_pi_bound
  push_cast at l1 choice_q_H_pi_bound
  set S := ∑ v, ∑ i ∈ Finset.Ioc b (2 * b),
      (finite_strict_complete_distance.is_pow_of_succ ((z v).step (i : ℝ)) + 1 - finite_strict_complete_distance.is_pow_of_succ ((z v).step (1 - (i : ℝ)))) with h_s_def_2
  have nonvanishing_log_representation : 0 ≤ Real.log (2 * (H : ℝ)) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ H := by exact_mod_cast hH
    linarith)
  have hL : 0 ≤ (k : ℝ) * b * Real.log (2 * (H : ℝ)) * S := by positivity
  have filter_eval_clear_denominator : 0 ≤ entropy_bound_m (12 * k * b) := nonneg_entropy_decomposition_determinant_5 _
  have degree_upper_bound_2 := le_abs_self C
  have a1 := le_trans (le_abs_self _) l1
  have a2 := le_trans (neg_le_abs _) choice_q_H_pi_bound
  have p1 : 0 ≤ (|C| - C) * ((k : ℝ) * b * Real.log (2 * (H : ℝ)) * S) := mul_nonneg (by linarith) hL
  have p2 : 0 ≤ (|C| - C) * entropy_bound_m (12 * k * b) := mul_nonneg (by linarith) filter_eval_clear_denominator
  have key : (finite_strict_complete_distance.is_pow_of_succ (sub_module_lift derivation_integrality) - finite_strict_complete_distance.is_pow_of_succ (sub_module_lift upper_sub)) * (C * k * (2 * b) * Real.log (2 * H)) +
      (finite_strict_complete_distance.is_pow_of_succ (sub_module_lift independent_set_extension_defect_element) - finite_strict_complete_distance.is_pow_of_succ (sub_module_lift upper_sub)) * (C * k * (2 * b) * Real.log (2 * H)) =
      2 * C * k * b * Real.log (2 * H) * S := by
    rw [← hS]
    ring
  nlinarith

theorem dyadic_step_function_bound {A : matroid_structure_entropy_decomposition_determinant_3} {z : A.M.F} {R : ℕ} (hz : is_step_function_matrix_step_filtration_foundations z R) (ν : ℕ) :
    ∑ t ∈ Finset.range ν, (2 : ℝ) ^ t * ∑ i ∈ Finset.Ioc (2 ^ t : ℕ) (2 ^ (t + 1)),
      (finite_strict_complete_distance.is_pow_of_succ (z.step (i : ℝ)) + 1 - finite_strict_complete_distance.is_pow_of_succ (z.step (1 - (i : ℝ)))) ≤ norm_from_origin z ^ 2 := by
  classical
  have complex_sign_to_zmod2 : ∀ S : A.M.Sub Unit, entropy_decomposition_determinant.val S = finite_strict_complete_distance.is_pow_of_succ S := fun S => finite_strict_complete_distance.val_unfold S
  have top_val_eq : entropy_decomposition_determinant.top_val (A.M.Sub Unit) = 1 := by
    rw [entropy_decomposition_determinant.top_val, complex_sign_to_zmod2, approximate_embedding_pairing.rank_top_formula A Unit]
    simp
  have hT : ∀ i : ℕ, finite_strict_complete_distance.is_pow_of_succ (z.step (i : ℝ)) + 1 - finite_strict_complete_distance.is_pow_of_succ (z.step (1 - (i : ℝ))) =
      ∫ a, ((Set.Ici (i : ℝ)).indicator (1 : ℝ → ℝ) a + (Set.Iio (1 - (i : ℝ))).indicator 1 a) ∂z.pushforward_measure := by
    intro i
    have hI1 : MeasureTheory.Integrable ((Set.Ici (i : ℝ)).indicator (1 : ℝ → ℝ)) z.pushforward_measure :=
      (MeasureTheory.integrable_const (1 : ℝ)).indicator measurableSet_Ici
    have hI2 : MeasureTheory.Integrable ((Set.Iio (1 - (i : ℝ))).indicator (1 : ℝ → ℝ)) z.pushforward_measure :=
      (MeasureTheory.integrable_const (1 : ℝ)).indicator measurableSet_Iio
    rw [MeasureTheory.integral_add hI1 hI2, MeasureTheory.integral_indicator_one measurableSet_Ici,
      MeasureTheory.integral_indicator_one measurableSet_Iio, step_function_structure_entropy_decomposition_determinant.real_icI_eq_val_step, step_function_structure_entropy_decomposition_determinant.real_iio_eq_total_minus_step, top_val_eq, complex_sign_to_zmod2, complex_sign_to_zmod2]
    ring
  have hint : ∀ t i : ℕ, MeasureTheory.Integrable
      (fun a => (Set.Ici (i : ℝ)).indicator (1 : ℝ → ℝ) a + (Set.Iio (1 - (i : ℝ))).indicator 1 a) z.pushforward_measure :=
    fun t i => ((MeasureTheory.integrable_const (1 : ℝ)).indicator measurableSet_Ici).add
      ((MeasureTheory.integrable_const (1 : ℝ)).indicator measurableSet_Iio)
  have hsq : MeasureTheory.Integrable (fun a : ℝ => a ^ 2) z.pushforward_measure := (step_function_structure_entropy_decomposition_determinant.identity_memLp_two z).integrable_sq
  rw [step_function_structure_entropy_decomposition_determinant.second_moment_as_integral]
  calc _ = ∫ a, ∑ t ∈ Finset.range ν, (2 : ℝ) ^ t * ∑ i ∈ Finset.Ioc (2 ^ t : ℕ) (2 ^ (t + 1)),
          ((Set.Ici (i : ℝ)).indicator (1 : ℝ → ℝ) a + (Set.Iio (1 - (i : ℝ))).indicator 1 a) ∂z.pushforward_measure := by
        rw [MeasureTheory.integral_finsetSum _ fun t _ =>
          (MeasureTheory.integrable_finsetSum _ fun i _ => hint t i).const_mul _]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum _ fun i _ => hint t i]
        exact congrArg _ (Finset.sum_congr rfl fun i _ => hT i)
    _ ≤ ∫ a, a ^ 2 ∂z.pushforward_measure :=
        MeasureTheory.integral_mono (MeasureTheory.integrable_finsetSum _ fun t _ =>
          (MeasureTheory.integrable_finsetSum _ fun i _ => hint t i).const_mul _) hsq fun a => dyadic_indicator_sum_bound a ν

end pullback_submodule_and_distance_bounds

end spectral_character_approximation.arithmetic_geometry_heights
