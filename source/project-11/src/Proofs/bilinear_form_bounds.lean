import Proofs.diophantine_weight_bounds

open scoped NNReal BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous.scale_params
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework
open bounded_height_framework.G (partition_block is_norm_on_R2)

section zeta_distance_bilinear_bounds
variable {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

omit [Fintype σ] in
private theorem kernel_bound_by_diagonal_diophantine_approximation_construction {κ : ℝ} (hκ : 0 ≤ κ) (x y : σ × Fin n) :
    |inner_product_of_up_maps_formula σ n κ x y| ≤ if x.1 = y.1 then (n : ℝ) * κ else 0 := by
  have hm : ((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1 ≤ n := by
    exact_mod_cast (min_le_left _ _).trans_lt x.2.isLt
  unfold inner_product_of_up_maps_formula
  split_ifs
  · rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (by simpa using hm) hκ
  · simp

private theorem bilinear_form_upper_bound_diophantine_approximation_construction (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) (v : σ × Fin n → ℝ) :
    lattice_approximation.bilinear_form_sum_lattice_approximation S v v ≤ n * S.κ * ∑ α, (∑ j, |v (α, j)|) ^ 2 := by
  calc lattice_approximation.bilinear_form_sum_lattice_approximation S v v = ∑ x, ∑ y, v x * inner_product_of_up_maps_formula σ n S.κ x y * v y := rfl
    _ ≤ ∑ x, ∑ y, (if x.1 = y.1 then |v x| * (n * S.κ) * |v y| else 0) := by
        gcongr with x _ y _
        calc v x * inner_product_of_up_maps_formula σ n S.κ x y * v y ≤ |v x| * |inner_product_of_up_maps_formula σ n S.κ x y| * |v y| := by
              rw [← abs_mul, ← abs_mul]; exact le_abs_self _
          _ ≤ |v x| * (if x.1 = y.1 then (n : ℝ) * S.κ else 0) * |v y| := by
              gcongr; exact kernel_bound_by_diagonal_diophantine_approximation_construction S.kappa_nonneg x y
          _ = _ := by split_ifs <;> simp
    _ = ∑ α, ∑ j, ∑ k, |v (α, j)| * (n * S.κ) * |v (α, k)| := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        simp
    _ = n * S.κ * ∑ α, (∑ j, |v (α, j)|) ^ 2 := by
        simp_rw [Finset.mul_sum, sq, Finset.sum_mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring

private theorem bilinear_form_distance_bound_diophantine_approximation_construction (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) (a b : σ × Fin n → ℝ≥0) (B : σ → ℝ) {c : ℝ}
    (hB : ∀ α, ∑ j, |(a (α, j) : ℝ) - b (α, j)| ≤ B α) (hc : 0 ≤ c)
    (h : n * S.κ * ∑ α, B α ^ 2 ≤ c ^ 2) : lattice_approximation.sqrt_bilinear_difference_lattice_approximation S a b ≤ c := by
  have hsq : ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 ≤ ∑ α, B α ^ 2 := by
    gcongr with α; exact hB α
  have hnk : 0 ≤ (n : ℝ) * S.κ := mul_nonneg n.cast_nonneg S.kappa_nonneg
  rw [lattice_approximation.sqrt_bilinear_difference_lattice_approximation, ← Real.sqrt_sq hc]
  exact Real.sqrt_le_sqrt ((bilinear_form_upper_bound_diophantine_approximation_construction S _).trans ((mul_le_mul_of_nonneg_left hsq hnk).trans h))

end zeta_distance_bilinear_bounds

section Weights
variable {n : ℕ}

private theorem indicator_sum_bound_diophantine_approximation_construction {c : ℝ} (hc : 0 ≤ c) (o : ℕ) :
    ∑ j : Fin n, (if (j : ℕ) = o then c else 0) ≤ c := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have h1 : (Finset.univ.filter fun j : Fin n => (j : ℕ) = o).card ≤ 1 :=
    Finset.card_le_one.2 fun a ha b hb => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact Fin.ext (ha.trans hb.symm)
  exact mul_le_of_le_one_left hc (by exact_mod_cast h1)

private theorem near_indicator_sum_bound {c : ℝ} (hc : 0 ≤ c) (o : ℕ) (f : Fin n → ℝ)
    (hf : ∀ j, f j ≤ (if (j : ℕ) = o then c else 0) + 1) : ∑ j, f j ≤ c + n := by
  calc ∑ j, f j ≤ ∑ j : Fin n, ((if (j : ℕ) = o then c else 0) + 1) := by gcongr with j; exact hf j
    _ = (∑ j : Fin n, if (j : ℕ) = o then c else 0) + n := by rw [Finset.sum_add_distrib]; simp
    _ ≤ c + n := by gcongr; exact indicator_sum_bound_diophantine_approximation_construction hc o

private theorem indicator_bound (o i : ℕ) (j : Fin n) :
    (indicator_nnr o i j : ℝ) ≤ (if (j : ℕ) = o then (i : ℝ) else 0) + 1 := by
  unfold indicator_nnr
  split_ifs <;> simp

private theorem sum_bound_diophantine_approximation_construction (o i : ℕ) : ∑ j : Fin n, (indicator_nnr o i j : ℝ) ≤ i + n :=
  near_indicator_sum_bound i.cast_nonneg o _ (indicator_bound o i)

end Weights

variable {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : parameter_data_structure d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem bool_product_sum_of_squares {β : Type} [Fintype β] (M : ℝ) :
    ∑ x : β × Bool, (if x.2 then M else 0) ^ 2 = Fintype.card β * M ^ 2 := by
  simp [Fintype.sum_prod_type]

private theorem Q_polynomial_inequality (h : K.parameter_constraints_decaying_lambda_parameters) :
    (K.Q : ℝ) ^ 13 + K.Q + 1 ≤ 11 / 10 * (K.Q : ℝ) ^ 13 := by
  have h1 := h.Q_pow_gap_exceeds_100 (i := 1) (j := 13) (by norm_num)
  rw [pow_one] at h1
  linarith [h.Q_lower_bound_1]

omit [Fintype ι] [DecidableEq ι] in
private theorem weight_function_bound_diophantine_approximation_construction {s t : partition_block dep → ℝ≥0} (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1) (β : partition_block dep)
    (b : Bool) (j : Fin n) :
    (G.wt dep s t ((β, b), j) : ℝ) ≤ if (j : ℕ) = G.partition_block.snd_2 β then 1 else 0 := by
  unfold G.wt
  split_ifs <;> simp [(hst β).1, (hst β).2]

theorem level_bilinear_form_bound (h : K.parameter_constraints_decaying_lambda_parameters) (hs : valid_dependency_structure K dep τ) :
    lattice_approximation.sqrt_bilinear_difference_lattice_approximation K.level (full_weighted_coefficient K dep τ) (root_weighted_coefficient K dep τ) ≤
      7 / 10 * (K.Q : ℝ) ^ 2 * K.lam_constant := by
  have hc : (Fintype.card (partition_block dep) : ℝ) ≤ K.Q := by exact_mod_cast hs.partition_card_le
  refine bilinear_form_distance_bound_diophantine_approximation_construction K.level _ _
    (Sum.elim (fun _ => 0) fun x : is_norm_on_R2 dep => if x.2 then 0 else (n : ℝ)) ?_
    (by have := h.lam_constant_positive; positivity) ?_
  · rintro (x | ⟨β, _ | _⟩)
    · simp [full_weighted_coefficient, root_weighted_coefficient]
    · calc ∑ j, |(full_weighted_coefficient K dep τ (.inr (β, false), j) : ℝ) -
              root_weighted_coefficient K dep τ (.inr (β, false), j)|
            ≤ ∑ j : Fin n, (1 : ℝ) := by
              gcongr with j
              simpa [full_weighted_coefficient, root_weighted_coefficient] using indicator_bound (n := n) (G.partition_block.snd_2 β) 0 j
        _ = _ := by simp
    · simp [full_weighted_coefficient, root_weighted_coefficient]
  · have hsum : ∑ α : extended_index_type_diophantine_approximation_construction K dep,
        (Sum.elim (fun _ => (0 : ℝ)) (fun x : is_norm_on_R2 dep => if x.2 then 0 else (n : ℝ)) α) ^ 2 =
        Fintype.card (partition_block dep) * (n : ℝ) ^ 2 := by
      simp [Fintype.sum_sum_type, Fintype.sum_prod_type]
    rw [hsum]
    have h4 : 0 ≤ (K.Q : ℝ) ^ 4 * K.lam_constant ^ 2 := by positivity
    calc n * K.level.κ * (Fintype.card (partition_block dep) * (n : ℝ) ^ 2)
        ≤ (2 / 5 * K.Q * K.lam_constant ^ 2) * (K.Q * (K.Q : ℝ) ^ 2) := by
          refine mul_le_mul h.n_kappa_le_bound ?_ (by positivity) (by positivity)
          have := h.Q_geq_n
          gcongr
      _ ≤ (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam_constant) ^ 2 := by nlinarith [h4]

theorem scaled_bilinear_form_bound (h : K.parameter_constraints_decaying_lambda_parameters) (hs : valid_dependency_structure K dep τ) :
    K.scaled_J_constant * lattice_approximation.sqrt_bilinear_difference_lattice_approximation K.level (full_weighted_coefficient K dep τ) 0 ≤ (K.Q : ℝ) ^ 8 *
        K.lam_constant * K.J / 2 := by
  have hc : (Fintype.card (partition_block dep) : ℝ) ≤ K.Q := by exact_mod_cast hs.partition_card_le
  have hM := Q_polynomial_inequality h
  have integral_valued_implies_bounded_denominator : (K.Q : ℝ) ^ 13 + 1 ≤ 2 * (K.Q : ℝ) ^ 13 := by linarith [h.Q_pow_ge_one 13]
  have hgd : lattice_approximation.sqrt_bilinear_difference_lattice_approximation K.level (full_weighted_coefficient K dep τ) 0 ≤ (K.Q : ℝ) ^ 21 * K.lam_constant
      / 2 := by
    refine bilinear_form_distance_bound_diophantine_approximation_construction K.level _ _
      (Sum.elim (fun _ => (K.Q : ℝ) ^ 13 + K.Q + 1) fun _ => 0) ?_
      (by have := h.lam_constant_positive; positivity) ?_
    · rintro (⟨β, i⟩ | x)
      · have hi : ((i : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 13 := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
        calc ∑ j, |(full_weighted_coefficient K dep τ (.inl (β, i), j) : ℝ) - (0 : ℝ≥0)|
              ≤ ∑ j : Fin n, (indicator_nnr (G.partition_block.snd_2 β) ((i : ℕ) + 1) j : ℝ) := by
                gcongr with j
                rw [NNReal.coe_zero, sub_zero, NNReal.abs_eq]
                simp only [full_weighted_coefficient, truncated_coefficient_diophantine_approximation_construction]
                split_ifs <;> simp
          _ ≤ (((i : ℕ) + 1 : ℕ) : ℝ) + n := sum_bound_diophantine_approximation_construction _ _
          _ ≤ _ := by simp only [Sum.elim_inl]; push_cast; linarith [h.Q_geq_n]
      · simp [full_weighted_coefficient]
    · have hsum : ∑ α : extended_index_type_diophantine_approximation_construction K dep,
          (Sum.elim (fun _ => (K.Q : ℝ) ^ 13 + K.Q + 1) (fun _ : is_norm_on_R2 dep => (0 : ℝ)) α) ^ 2 =
          Fintype.card (partition_block dep) * ((K.Q : ℝ) ^ 13 + 1) * ((K.Q : ℝ) ^ 13 + K.Q + 1) ^ 2 := by
        simp [Fintype.sum_sum_type, Fintype.card_prod]
      rw [hsum]
      have q_lam_sq_nonneg : 0 ≤ (K.Q : ℝ) ^ 41 * K.lam_constant ^ 2 := by positivity
      calc n * K.level.κ * (Fintype.card (partition_block dep) * ((K.Q : ℝ) ^ 13 + 1) *
            ((K.Q : ℝ) ^ 13 + K.Q + 1) ^ 2)
          ≤ (2 / 5 * K.Q * K.lam_constant ^ 2) *
              (K.Q * (2 * (K.Q : ℝ) ^ 13) * (11 / 10 * (K.Q : ℝ) ^ 13) ^ 2) := by
            refine mul_le_mul h.n_kappa_le_bound ?_ (by positivity) (by positivity)
            gcongr
        _ ≤ ((K.Q : ℝ) ^ 21 * K.lam_constant / 2) ^ 2 := by
            nlinarith [mul_nonneg (sub_nonneg.2 h.Q_lower_bound_100) q_lam_sq_nonneg]
  calc K.scaled_J_constant * lattice_approximation.sqrt_bilinear_difference_lattice_approximation K.level (full_weighted_coefficient K dep τ) 0
      ≤ K.scaled_J_constant * ((K.Q : ℝ) ^ 21 * K.lam_constant / 2) := by
        gcongr; exact h.pos_constant_q_pow_bounds_3.le
    _ = (K.Q : ℝ) ^ 13 * K.scaled_J_constant * ((K.Q : ℝ) ^ 8 * K.lam_constant / 2) := by ring
    _ = _ := by rw [h.q_pow_13_times_eq_J]; ring

theorem level_count_bound_at_zero (h : K.parameter_constraints_decaying_lambda_parameters) (hs : valid_dependency_structure K dep τ) (ω : ι → ℝ≥0) :
    lattice_approximation.sqrt_bilinear_difference_lattice_approximation K.level (terminal_weighted_coefficient K dep τ ω) 0 ≤ 7 / 10 * (K.Q : ℝ) ^ 14 *
        K.lam_constant := by
  have hc : (Fintype.card (partition_block dep) : ℝ) ≤ K.Q := by exact_mod_cast hs.partition_card_le
  have hM := Q_polynomial_inequality h
  refine bilinear_form_distance_bound_diophantine_approximation_construction K.level _ _ (fun x : is_norm_on_R2 dep => if x.2 then (K.Q : ℝ) ^ 13 + K.Q + 1 else 0)
    ?_ (by have := h.lam_constant_positive; positivity) ?_
  · rintro ⟨β, _ | _⟩
    · simp [terminal_weighted_coefficient]
    · have hr : (degree_bound_diophantine_approximation_construction K τ (G.partition_block.fst_2 β) : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by
        exact_mod_cast (weight_two_sided_bounds hs (G.partition_block.fst_2 β)).2.1
      calc ∑ j, |(terminal_weighted_coefficient K dep τ ω ((β, true), j) : ℝ) - (0 : ℝ≥0)|
            ≤ ∑ j : Fin n, (indicator_nnr (G.partition_block.snd_2 β) (degree_bound_diophantine_approximation_construction K τ (G.partition_block.fst_2 β)) j : ℝ) := by
              gcongr with j
              rw [NNReal.coe_zero, sub_zero, NNReal.abs_eq]
              simp only [terminal_weighted_coefficient]
              split_ifs <;> simp
        _ ≤ (degree_bound_diophantine_approximation_construction K τ (G.partition_block.fst_2 β) : ℝ) + n := sum_bound_diophantine_approximation_construction _ _
        _ ≤ _ := by simp only [↓reduceIte]; linarith [h.Q_geq_n]
  · rw [bool_product_sum_of_squares]
    have h_is_integral_9 : 0 ≤ (K.Q : ℝ) ^ 28 * K.lam_constant ^ 2 := by positivity
    calc n * K.level.κ * (Fintype.card (partition_block dep) * ((K.Q : ℝ) ^ 13 + K.Q + 1) ^ 2)
        ≤ (2 / 5 * K.Q * K.lam_constant ^ 2) * (K.Q * (11 / 10 * (K.Q : ℝ) ^ 13) ^ 2) := by
          refine mul_le_mul h.n_kappa_le_bound ?_ (by positivity) (by positivity)
          gcongr
      _ ≤ (7 / 10 * (K.Q : ℝ) ^ 14 * K.lam_constant) ^ 2 := by nlinarith [h_is_integral_9]

theorem level_count_bound_scaled (h : K.parameter_constraints_decaying_lambda_parameters) (hs : valid_dependency_structure K dep τ) (ω : ι → ℝ≥0)
    (hω : ∀ l, ω l = τ l ∨ ω l = 0) :
    lattice_approximation.sqrt_bilinear_difference_lattice_approximation K.level (terminal_weighted_coefficient K dep τ ω) (((K.Q ^ 13 : ℕ) : ℝ≥0) • G.wt dep 0
        fun β => ω (G.partition_block.fst_2 β)) ≤
      7 / 10 * (K.Q : ℝ) ^ 2 * K.lam_constant := by
  have hc : (Fintype.card (partition_block dep) : ℝ) ≤ K.Q := by exact_mod_cast hs.partition_card_le
  refine bilinear_form_distance_bound_diophantine_approximation_construction K.level _ _ (fun x : is_norm_on_R2 dep => if x.2 then 2 + (n : ℝ) else 0) ?_
    (by have := h.lam_constant_positive; positivity) ?_
  · rintro ⟨β, _ | _⟩
    · simp [terminal_weighted_coefficient, G.wt]
    · refine near_indicator_sum_bound (by norm_num) (G.partition_block.snd_2 β) _ fun j => ?_
      simp only [terminal_weighted_coefficient, G.wt, Pi.smul_apply, smul_eq_mul, ↓reduceIte]
      by_cases hτ : ω (G.partition_block.fst_2 β) = τ (G.partition_block.fst_2 β)
      · obtain ⟨-, -, h1, h2⟩ := weight_two_sided_bounds hs (G.partition_block.fst_2 β)
        by_cases hj : (j : ℕ) = G.partition_block.snd_2 β
        · simp only [hτ, hj, indicator_nnr, ↓reduceIte]
          push_cast
          rw [abs_le]
          constructor <;> linarith
        · simp only [hτ, hj, indicator_nnr, ↓reduceIte, mul_zero]
          split_ifs <;> simp
      · simp only [hτ, ↓reduceIte]
        rw [(hω _).resolve_left hτ]
        split_ifs <;> norm_num
  · rw [bool_product_sum_of_squares]
    have h4 : 0 ≤ (K.Q : ℝ) ^ 4 * K.lam_constant ^ 2 := by positivity
    have hn2 : 2 + (n : ℝ) ≤ 11 / 10 * K.Q := by linarith [h.Q_geq_n, h.Q_lower_bound_100]
    calc n * K.level.κ * (Fintype.card (partition_block dep) * (2 + (n : ℝ)) ^ 2)
        ≤ (2 / 5 * K.Q * K.lam_constant ^ 2) * (K.Q * (11 / 10 * (K.Q : ℝ)) ^ 2) := by
          refine mul_le_mul h.n_kappa_le_bound ?_ (by positivity) (by positivity)
          gcongr
      _ ≤ (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam_constant) ^ 2 := by nlinarith [h4]

theorem level_count_and_weight_sum_bound (h : K.parameter_constraints_decaying_lambda_parameters) (hs : valid_dependency_structure K dep τ) (N : ℕ) (s t : partition_block dep → ℝ≥0)
    (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1) :
    lattice_approximation.sqrt_bilinear_difference_lattice_approximation K.level ((N : ℝ≥0) • G.wt dep s t) 0 ≤ N * (9 / 10 * K.Q * K.lam_constant)
        ∧
      ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ 2 * K.Q := by
  have hc : (Fintype.card (partition_block dep) : ℝ) ≤ K.Q := by exact_mod_cast hs.partition_card_le
  have hcard : ∑ _x : is_norm_on_R2 dep, (1 : ℝ) = 2 * Fintype.card (partition_block dep) := by
    simp [Fintype.card_prod]
    ring
  constructor
  · refine bilinear_form_distance_bound_diophantine_approximation_construction K.level _ _ (fun _ : is_norm_on_R2 dep => (N : ℝ)) ?_
      (by have := h.lam_constant_positive; positivity) ?_
    · rintro ⟨β, b⟩
      calc ∑ j, |(((N : ℝ≥0) • G.wt dep s t) ((β, b), j) : ℝ) - (0 : ℝ≥0)|
            ≤ ∑ j : Fin n, (N : ℝ) * (if (j : ℕ) = G.partition_block.snd_2 β then 1 else 0) := by
              gcongr with j
              rw [NNReal.coe_zero, sub_zero, NNReal.abs_eq, Pi.smul_apply, smul_eq_mul,
                NNReal.coe_mul, NNReal.coe_natCast]
              gcongr
              exact weight_function_bound_diophantine_approximation_construction hst β b j
        _ ≤ N := by simpa using indicator_sum_bound_diophantine_approximation_construction (n := n) N.cast_nonneg (G.partition_block.snd_2 β)
    · have hsum : ∑ _x : is_norm_on_R2 dep, (N : ℝ) ^ 2 = 2 * Fintype.card (partition_block dep) * (N : ℝ) ^ 2 := by
        rw [← hcard, Finset.sum_mul, one_mul]
      rw [hsum]
      have h2 : 0 ≤ (N : ℝ) ^ 2 * (K.Q : ℝ) ^ 2 * K.lam_constant ^ 2 := by positivity
      calc n * K.level.κ * (2 * Fintype.card (partition_block dep) * (N : ℝ) ^ 2)
          ≤ (2 / 5 * K.Q * K.lam_constant ^ 2) * (2 * K.Q * (N : ℝ) ^ 2) := by
            refine mul_le_mul h.n_kappa_le_bound ?_ (by positivity) (by positivity)
            gcongr
        _ ≤ ((N : ℝ) * (9 / 10 * K.Q * K.lam_constant)) ^ 2 := by nlinarith [h2]
  · calc ∑ x, (G.wt (n := n) dep s t x : ℝ)
          = ∑ α : is_norm_on_R2 dep, ∑ j : Fin n, (G.wt dep s t (α, j) : ℝ) := Fintype.sum_prod_type _
      _ ≤ ∑ _α : is_norm_on_R2 dep, (1 : ℝ) := by
          gcongr with α
          exact (Finset.sum_le_sum fun j _ => weight_function_bound_diophantine_approximation_construction hst α.1 α.2 j).trans
            (indicator_sum_bound_diophantine_approximation_construction zero_le_one _)
      _ = 2 * Fintype.card (partition_block dep) := hcard
      _ ≤ 2 * K.Q := by linarith

end multivariate_polynomial_homogeneous.scale_params
