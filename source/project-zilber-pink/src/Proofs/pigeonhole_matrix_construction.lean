module
public import Proofs.step_projection_volume
public import Proofs.binomial_weighted_submodule
public import Proofs.matrix_polynomial_degree_bounds

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_bounds_and_binomial_weights
open matrix_step_filtration_foundations finite_strict_complete_distance normed_smul_metric_space
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem exists_nnreal_scaled_below {c : ℕ → ℕ → ℝ} (hc : ∀ s d, 0 ≤ c s d) {T s₀ W : ℕ} (hW : 0 < W) (hT : s₀ + 2 * W ≤ T)
    {S : ℝ} (hS : ∑ t ∈ Finset.range T, ∑ s ∈ Finset.range (t + 1), c s (t + 1 - s) ≤ S) :
    ∃ a < W, ∃ u < W, (W : ℝ) ^ 2 * c (s₀ + a) (u + 1) ≤ S := by
  by_contra! h
  set F : (Σ _ : ℕ, ℕ) → ℝ := fun q => c q.2 (q.1 + 1 - q.2)
  set f : ℕ × ℕ → (Σ _ : ℕ, ℕ) := fun p => ⟨s₀ + p.1 + p.2, s₀ + p.1⟩
  have hinj : Set.InjOn f ↑(Finset.range W ×ˢ Finset.range W) := by
    rintro ⟨a, u⟩ - ⟨a', u'⟩ - hq
    simp only [f, Sigma.mk.injEq, heq_eq_eq] at hq
    exact Prod.ext (by omega) (by omega)
  have key : ∑ p ∈ Finset.range W ×ˢ Finset.range W, c (s₀ + p.1) (p.2 + 1) ≤ S := by
    calc _ = ∑ p ∈ Finset.range W ×ˢ Finset.range W, F (f p) :=
          Finset.sum_congr rfl fun p _ => by
            simp only [F, f]
            congr 1
            omega
      _ = ∑ q ∈ (Finset.range W ×ˢ Finset.range W).image f, F q := (Finset.sum_image hinj).symm
      _ ≤ ∑ q ∈ (Finset.range T).sigma fun t => Finset.range (t + 1), F q := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun q _ _ => hc _ _
          intro q hq
          simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, f] at hq
          obtain ⟨⟨a, u⟩, ⟨ha, hu⟩, rfl⟩ := hq
          simp only [Finset.mem_sigma, Finset.mem_range]
          omega
      _ ≤ S := by rw [Finset.sum_sigma]; exact hS
  have kernel_nonzero : (Finset.range W ×ˢ Finset.range W).Nonempty := ⟨(0, 0), by simp [hW]⟩
  have lt := Finset.sum_lt_sum_of_nonempty kernel_nonzero (f := fun _ => S)
    (g := fun p => (W : ℝ) ^ 2 * c (s₀ + p.1) (p.2 + 1)) fun p hp => by
      simp only [Finset.mem_product, Finset.mem_range] at hp
      exact h _ hp.1 _ hp.2
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul] at lt
  have := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ (W : ℝ) ^ 2)
  push_cast at lt
  nlinarith

structure triple_complementary_flag (M : finite_strict_complete_distance.{0} K) where
  x₀ : M.F
  x' : M.F
  x₁ : M.F
  R : ℕ
  is_step_fn_filtration : is_step_function_matrix_step_filtration_foundations x₀ R
  pair_snd_has_int_bound : is_step_function_matrix_step_filtration_foundations x' R
  is_step_fn_2 : is_step_function_matrix_step_filtration_foundations x₁ R
  compl : ∀ m : ℤ, IsCompl (x₀.step m) (x'.step (1 - m))

namespace triple_complementary_flag
variable (T : triple_complementary_flag M)

def onepoint_image_finset_probabilistic_independence_bounds (K : Type) [Field K] : Fin 3 → Matrix (Fin 2) (Fin 2) K := ![1, !![0, 1; 1, 0], !![1, -1; 0, 1]]

theorem det_eq_one_eisenstein_lattice_construction (v : Fin 3) : (onepoint_image_finset_probabilistic_independence_bounds K v).det ≠ 0 := by
  fin_cases v <;> simp [onepoint_image_finset_probabilistic_independence_bounds, Matrix.det_fin_two]

theorem pairwise_linear_independence_of_rows : Pairwise fun v w => onepoint_image_finset_probabilistic_independence_bounds K v 0 0 * onepoint_image_finset_probabilistic_independence_bounds K w 0 1 ≠ onepoint_image_finset_probabilistic_independence_bounds K v 0 1 * onepoint_image_finset_probabilistic_independence_bounds K w 0 0 := by
  intro v w hvw
  fin_cases v <;> fin_cases w <;> simp [onepoint_image_finset_probabilistic_independence_bounds] at hvw ⊢

theorem x_values_in_radius (v : Fin 3) : is_step_function_matrix_step_filtration_foundations (![T.x₀, T.x', T.x₁] v) T.R := by
  fin_cases v
  exacts [T.is_step_fn_filtration, T.pair_snd_has_int_bound, T.is_step_fn_2]

def choose_bounded_ideal_data : matrix_step_function_data_structure M 3 := ⟨onepoint_image_finset_probabilistic_independence_bounds K, det_eq_one_eisenstein_lattice_construction, pairwise_linear_independence_of_rows, ![T.x₀, T.x', T.x₁], fun _ => T.R, T.x_values_in_radius⟩
def A (i : ℕ) : M.Sub Unit := T.x₀.step (T.R - i)
def A' (i : ℕ) : M.Sub Unit := T.x'.step (T.R - i)
def P (l : ℤ) : M.Sub Unit := T.x₁.step l

theorem tower_index_monotone : Monotone T.A := fun _ _ h => T.x₀.anti (sub_le_sub_left (Nat.cast_le.2 h) _)
theorem sequence_A_prime_is_monotone : Monotone T.A' := fun _ _ h => T.x'.anti (sub_le_sub_left (Nat.cast_le.2 h) _)
theorem equals_three_R : T.choose_bounded_ideal_data.is_real_vector = 3 * T.R := by
  simp [matrix_step_function_data_structure.is_real_vector, choose_bounded_ideal_data]

theorem A_A_prime_meet_is_bot {e i : ℕ} (he : e ≤ 2 * T.R) (hi : i < e) : T.A i ⊓ T.A' (e - 1 - i) = ⊥ := by
  have h := T.compl ((T.R : ℤ) - i)
  push_cast at h
  have hx : (((e - 1 - i : ℕ) : ℝ)) + i + 1 ≤ 2 * T.R := by
    exact_mod_cast (by omega : e - 1 - i + i + 1 ≤ 2 * T.R)
  refine eq_bot_iff.2 (le_trans (inf_le_inf_left _ (T.x'.anti ?_)) h.inf_eq_bot.le)
  linarith

theorem x0_and_x_prime_sum_zero : T.x₀.step_mean + T.x'.step_mean = 0 := by
  have h : T.x₀.is_orthogonal_pair T.x' := step_function_structure_entropy_decomposition_determinant.neg_relation_dense_criterion dense_irrational fun a ha => by
    have hf : (⌊a⌋ : ℝ) < a := lt_of_le_of_ne (Int.floor_le a) (ha.ne_int ⌊a⌋).symm
    have hc : ⌈a⌉ = ⌊a⌋ + 1 :=
      Int.ceil_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith [Int.lt_floor_add_one a]⟩
    have := T.compl ⌈a⌉
    rw [T.is_step_fn_filtration.1 a, T.pair_snd_has_int_bound.1 (-a), Int.ceil_neg]
    rw [hc] at this ⊢
    convert this using 3
    push_cast; ring
  rw [h.step_mean]
  ring

theorem action_is_reverse (e : ℕ) (y : Fin e → M.W) (i : Fin e) : multiplicative_action_instance M.W (left_J_negation (onepoint_image_finset_probabilistic_independence_bounds K 1) e) y i = y i.rev := by
  rw [mulVec_apply_x, Finset.sum_eq_single i.rev]
  · have : e - 1 - (e - (i + 1)) = (i : ℕ) := by omega
    simp [left_J_negation, onepoint_image_finset_probabilistic_independence_bounds, matrix_row_to_poly, coeff_X_pow, Fin.val_rev, this]
  · intro j _ hj
    have : (i : ℕ) ≠ e - 1 - j := fun h' => hj (Fin.ext (by rw [Fin.val_rev]; omega))
    simp [left_J_negation, onepoint_image_finset_probabilistic_independence_bounds, matrix_row_to_poly, coeff_X_pow, this]
  · simp

theorem times_equals_one_three_step_matrix_construction (e : ℕ) : epsilon_difference_divisibility K e * left_J_negation (onepoint_image_finset_probabilistic_independence_bounds K 2) e = 1 := by
  ext j k
  have hp : ((X - C (1 : K)) ^ (k : ℕ)).natDegree < e := by
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
    exact k.2
  have key : ∑ i : Fin e, (((i : ℕ).choose j : ℕ) : K) * ((X - C (1 : K)) ^ (k : ℕ)).coeff i =
      (taylor 1 ((X - C (1 : K)) ^ (k : ℕ))).coeff j := by
    rw [taylor_coeff, hasseDeriv_apply, sum_over_range' _ (fun n => by simp) e hp, eval_finsetSum,
      ← Fin.sum_univ_eq_sum_range]
    simp
  rw [Matrix.mul_apply, Matrix.one_apply]
  convert key using 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [epsilon_difference_divisibility, left_J_negation, onepoint_image_finset_probabilistic_independence_bounds, matrix_row_to_poly, sub_eq_add_neg]
  · simp [taylor_apply, sub_comp, coeff_X_pow, Fin.val_inj]

theorem le_bound_three_step_matrix_construction (e : ℕ) : T.choose_bounded_ideal_data.atom_collection e ≤ poly_degree_bound_structure T.A T.A' T.P e T.R := by
  have boolean_component_weight : ∀ v, T.choose_bounded_ideal_data.atom_collection e ≤ (singletons_iInf fun j : Fin e => (![T.x₀, T.x', T.x₁] v).step (T.R - (j : ℕ))).map
      (left_J_negation (onepoint_image_finset_probabilistic_independence_bounds K v) e) := fun v => iInf_le _ v
  have h0 : left_J_negation (onepoint_image_finset_probabilistic_independence_bounds K 0) e = 1 := by
    ext i j
    simp [left_J_negation, onepoint_image_finset_probabilistic_independence_bounds, matrix_row_to_poly, Matrix.one_apply, coeff_X_pow, Fin.val_inj]
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le]
  intro f hf
  obtain ⟨y₀, h₀, e₀⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.1 (matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 (boolean_component_weight 0) hf)
  obtain ⟨y₁, h₁, e₁⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.1 (matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 (boolean_component_weight 1) hf)
  obtain ⟨y₂, h₂, e₂⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.1 (matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 (boolean_component_weight 2) hf)
  rw [h0, gl_rep_one] at e₀
  subst e₀
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_membership.2 ⟨(pi_mem_iff_forall _ _).2 fun i => matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_membership.2 ⟨(pi_mem_iff_forall _ _).1 h₀ i, ?_⟩,
    matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x.2 ?_⟩
  · have h := (pi_mem_iff_forall _ _).1 h₁ i.rev
    have hr : ((i.rev : ℕ)) = e - 1 - i := by rw [Fin.val_rev]; omega
    rw [hr] at h
    rw [← e₁, action_is_reverse]
    exact h
  · rw [← e₂, ← action_composition_group_action_height_bounds_2, times_equals_one_three_step_matrix_construction, gl_rep_one]
    refine (pi_mem_iff_forall _ _).2 fun j => ?_
    have h := (pi_mem_iff_forall _ _).1 h₂ j
    show _ ∈ (T.x₁.step (((T.R : ℤ) - ((j : ℕ) : ℤ) : ℤ) : ℝ)).1
    push_cast
    exact h

def vec_single_of_vanishing (s d : ℕ) : ℝ := theta_log_map (T.P (T.R - s)) - theta_log_map (Val T.A T.A' T.P (2 * T.R + d) (T.R - s))

theorem nonneg_three_step_matrix_construction_2 (s d : ℕ) : 0 ≤ T.vec_single_of_vanishing s d := sub_nonneg.2 (rank_monotone_in_naturals (val_le_P _ _))

def class_bounded_equivalence (e : ℕ) : ℝ := ∑ j ∈ Finset.range e, theta_log_map (T.x₁.step ((3 * T.R : ℕ) - j)) - theta_log_map (T.choose_bounded_ideal_data.atom_collection e)

theorem nonneg_three_step_matrix_construction_3 {e : ℕ} (he : e ≤ 2 * T.R) : 0 ≤ T.class_bounded_equivalence e := by
  have h0 : T.choose_bounded_ideal_data.atom_collection e = ⊥ :=
    eq_bot_iff.2 ((T.le_bound_three_step_matrix_construction e).trans (trivial_under_disjointness (fun i hi => T.A_A_prime_meet_is_bot he hi) _).le)
  rw [class_bounded_equivalence, h0, rank_bot_zero, sub_zero]
  exact Finset.sum_nonneg fun _ _ => rank_nonneg_matrix_rank_submodule _

theorem partial_sum_le (t : ℕ) : ∑ s ∈ Finset.range t, T.vec_single_of_vanishing s (t - s) ≤ T.class_bounded_equivalence (2 * T.R + t) := by
  have hS := weight_bound_iterated T.tower_index_monotone T.sequence_A_prime_is_monotone (P := T.P) (e := 2 * T.R)
    (fun i hi => T.A_A_prime_meet_is_bot le_rfl hi) t (T.R : ℤ)
  have hG := rank_monotone_in_naturals (T.le_bound_three_step_matrix_construction (2 * T.R + t))
  have hP : ∑ s ∈ Finset.range t, theta_log_map (T.P (T.R - s)) ≤
      ∑ j ∈ Finset.range (2 * T.R + t), theta_log_map (T.x₁.step ((3 * T.R : ℕ) - j)) := by
    rw [Finset.sum_range_add]
    refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => rank_nonneg_matrix_rank_submodule _)
      (Finset.sum_le_sum fun s _ => le_of_eq ?_)
    simp only [P]
    congr 2
    push_cast
    ring
  simp only [vec_single_of_vanishing, class_bounded_equivalence, Finset.sum_sub_distrib]
  linarith

variable [Infinite K]

theorem double_sum_closed_form_three_step_matrix_construction_3 {z : M.F} {ρ : ℕ} (hz : is_step_function_matrix_step_filtration_foundations z ρ) :
    ∑ e ∈ Finset.range (2 * ρ), ∑ j ∈ Finset.range (e + 1), theta_log_map (z.step (ρ - j)) =
      (p_adic_norm_formula z ^ 2 + (2 * ρ + 1) * z.step_mean + ρ * (ρ + 1) * M.lift_sum_formula) / 2 := by
  let D : matrix_step_function_data_structure M 1 := ⟨fun _ => 1, fun _ => by simp, fun v w h => (h (Subsingleton.elim v w)).elim,
    fun _ => z, fun _ => ρ, fun _ => hz⟩
  have hq : ((1 : K), (0 : K)) ≠ 0 := by simp
  have hR : D.is_real_vector = ρ := by simp [matrix_step_function_data_structure.is_real_vector, D]
  have h2 : ∀ e, theta_log_map (D.atom_collection e) = ∑ j ∈ Finset.range e, theta_log_map (z.step (ρ - j)) := fun e => by
    rw [D.bound_as_sum_of_steps hq, eval_at_pair_k1 D _ hq, hR]
  calc _ = ∑ e ∈ Finset.range (2 * D.is_real_vector), theta_log_map (D.atom_collection (e + 1)) := by
        rw [hR]
        exact Finset.sum_congr rfl fun e _ => (h2 (e + 1)).symm
    _ = _ := by
      rw [D.sum_bound_quadratic_identity hq, eval_at_pair_k1 D _ hq, hR]
      simp [D]

theorem sum_equals_norm_difference {q : K × K} (hq : q ≠ 0) :
    ∑ e ∈ Finset.range (2 * (3 * T.R)), T.class_bounded_equivalence (e + 1) = (p_adic_norm_formula T.x₁ ^ 2 - p_adic_norm_formula (T.choose_bounded_ideal_data.prime_power_vanishing.box_sum_over_finite_set q) ^ 2) / 2 := by
  have h1 := double_sum_closed_form_three_step_matrix_construction_3 (T.is_step_fn_2.mono (by omega : T.R ≤ 3 * T.R))
  have h2 := T.choose_bounded_ideal_data.sum_bound_quadratic_identity hq
  rw [T.equals_three_R] at h2
  have hm : ∑ v, (T.choose_bounded_ideal_data.z v).step_mean = T.x₁.step_mean := by
    rw [Fin.sum_univ_three]
    show T.x₀.step_mean + T.x'.step_mean + T.x₁.step_mean = _
    linarith [T.x0_and_x_prime_sum_zero]
  simp only [class_bounded_equivalence, Finset.sum_sub_distrib]
  rw [h1, h2, hm]
  push_cast
  ring

theorem rho_eval_valuation_match {q : K × K} (hq : q ≠ 0) {s₀ W : ℕ} (hW : 0 < W) (hT : s₀ + 2 * W ≤ 4 * T.R) :
    ∃ a < W, ∃ u < W, (W : ℝ) ^ 2 * T.vec_single_of_vanishing (s₀ + a) (u + 1) ≤ (p_adic_norm_formula T.x₁ ^ 2 - p_adic_norm_formula (T.choose_bounded_ideal_data.prime_power_vanishing.box_sum_over_finite_set q) ^ 2) / 2 := by
  refine exists_nnreal_scaled_below T.nonneg_three_step_matrix_construction_2 hW hT ?_
  rw [← T.sum_equals_norm_difference hq, show 2 * (3 * T.R) = 2 * T.R + 4 * T.R by ring, Finset.sum_range_add]
  refine le_add_of_nonneg_of_le
    (Finset.sum_nonneg fun e he => T.nonneg_three_step_matrix_construction_3 (by
      simp only [Finset.mem_range] at he
      omega))
    (Finset.sum_le_sum fun t _ => ?_)
  exact (T.partial_sum_le (t + 1)).trans_eq (by rw [add_assoc])

end triple_complementary_flag
end entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_bounds_and_binomial_weights
