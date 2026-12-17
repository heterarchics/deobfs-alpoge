import Proofs.polynomial_valuation_dichotomy

noncomputable section

namespace bounded_height_framework.valuation_dichotomy_main

open bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework Polynomial Equiv
open Classical


namespace nonvanishing_determinant_and_permutation_symmetry

theorem nonvanishing_4tuple_determinant {F : Type} [Field F] (w : Valuation F Γ)
    (v : Fin 4 → F) (boolean_component_weight : ∀ k, v k ≠ 0) : norm_sup w v ≠ 0 := by
  have hle : w (v 0) ≤ norm_sup w v :=
    Finset.le_sup (f := fun k => w (v k)) (Finset.mem_univ 0)
  intro h0
  rw [h0] at hle
  exact (w.ne_zero_iff.mpr (boolean_component_weight 0)) (le_antisymm hle zero_le)

theorem derivation_nonvanishing_4tuple {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (i j : Fin 4)
    (hi : v i ≠ 0) (hj : v j ≠ 0) (hD : D (v i / v j) ≠ 0) (hn : norm_sup w v ≠ 0) :
    pair_sup D w v ≠ 0 := by
  have hom : derivative_ratio_valuation_dichotomy_main D (v i / v j) ≠ 0 := div_ne_zero hD (div_ne_zero hi hj)
  have hp : pp D w v i j ≠ 0 :=
    div_ne_zero (w.ne_zero_iff.mpr (mul_ne_zero (mul_ne_zero hi hj) (pow_ne_zero _ hom)))
      (pow_ne_zero _ hn)
  have hle : pp D w v i j ≤ pair_sup D w v :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))
  exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hp) hle)

theorem extended_derivation_nonvanishing_key_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F)
    (boolean_component_weight : ∀ k, v k ≠ 0) (height_zero_one_bound : v 0 + v 1 ≠ 0) (he : pair_sup D w v ≠ 0) : key_bound D w δ v ≠ 0 := by
  have hn := nonvanishing_4tuple_determinant w v boolean_component_weight
  have hpos : ∀ k, 0 < w (v k) := fun k => zero_lt_iff.mpr (w.ne_zero_iff.mpr (boolean_component_weight k))
  have hm : min (max (w (v 0)) (w (v 1))) (max (w (v 2)) (w (v 3))) ≠ 0 :=
    ne_of_gt (lt_min (lt_of_lt_of_le (hpos 0) (le_max_left _ _))
      (lt_of_lt_of_le (hpos 2) (le_max_left _ _)))
  have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio w v ≠ 0 := div_ne_zero hm hn
  have hB : ((w (v 0 + v 1) / norm_sup w v) ^ 7 * pair_sup D w v ^ 2 / min_pair_ratio w v ^ 5) ^ 7 ≠ 0 :=
    pow_ne_zero _ (div_ne_zero (mul_ne_zero (pow_ne_zero _ (div_ne_zero
      (w.ne_zero_iff.mpr height_zero_one_bound) hn)) (pow_ne_zero _ he)) (pow_ne_zero _ eval2_homogeneous_scaling_compatible_embedding_lifting))
  have hle : ((w (v 0 + v 1) / norm_sup w v) ^ 7 * pair_sup D w v ^ 2 / min_pair_ratio w v ^ 5) ^ 7 ≤ key_bound D w δ v :=
    le_max_of_le_left (le_max_right _ _)
  exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hB) hle)

theorem main_nonvanishing_and_equality {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (hu : sub_equiv_inductive D u)
    (hB : ∀ i j : Fin 3, cross_pair_norm D w (good_tuple_drop i u) < pair_sup D w u → cross_pair_norm D w (good_tuple_drop j u) < pair_sup D w u → i = j) :
    total_rank_sum D w δ u ≠ 0 ∧ (cross_pair_norm D w u < pair_sup D w u → total_rank_sum D w δ u = key_bound D w δ u) := by
  obtain ⟨i, j, hij⟩ := hu.coprime_quadruple_derivative_nonzero
  have kernel_nonzero_3 := hu.ne
  have hu0 := nonvanishing_4tuple_determinant w u kernel_nonzero_3
  have hep : pair_sup D w u ≠ 0 := derivation_nonvanishing_4tuple D w u i j (kernel_nonzero_3 i) (kernel_nonzero_3 j) hij hu0
  have t0 : good_tuple_drop 0 u = u := by
    funext k
    simp [good_tuple_drop]
  refine ⟨?_, ?_⟩
  · unfold total_rank_sum
    split_ifs with hz
    · set c := hz.choose
      set σ := Equiv.swap (1 : Fin 4) c.succ
      have hσ : ∀ k, good_tuple_drop c u (σ k) = u k := by
        intro k
        simp [good_tuple_drop, σ]
      have boolean_component_weight : ∀ k, good_tuple_drop c u k ≠ 0 := fun k => by
        simp only [good_tuple_drop, Function.comp_apply]
        exact kernel_nonzero_3 _
      have h0 : good_tuple_drop c u 0 = u 0 := by
        simp only [good_tuple_drop, Function.comp_apply]
        rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero c).symm]
      have h1 : good_tuple_drop c u 1 = u c.succ := by
        simp only [good_tuple_drop, Function.comp_apply, Equiv.swap_apply_left]
      have height_zero_one_bound : good_tuple_drop c u 0 + good_tuple_drop c u 1 ≠ 0 := by
        rw [h0, h1]
        exact hu.off 0 c.succ (Fin.succ_ne_zero c).symm
      have homogeneous_form_eval_diophantine_approximation_main_2 : pair_sup D w (good_tuple_drop c u) ≠ 0 := by
        apply derivation_nonvanishing_4tuple D w (good_tuple_drop c u) (σ i) (σ j) (boolean_component_weight _) (boolean_component_weight _)
        · rw [hσ, hσ]
          exact hij
        · exact nonvanishing_4tuple_determinant w _ boolean_component_weight
      exact extended_derivation_nonvanishing_key_bound D w δ (good_tuple_drop c u) boolean_component_weight height_zero_one_bound homogeneous_form_eval_diophantine_approximation_main_2
    · exact pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hep) (le_max_left _ _)))
  · intro hn
    have quadratic_form_real_part_nonnegativity : cross_pair_norm D w (good_tuple_drop 0 u) < pair_sup D w u := by
      rw [t0]
      exact hn
    have hz : exists_small_pair D w u := ⟨0, quadratic_form_real_part_nonnegativity⟩
    have hc : hz.choose = 0 := hB _ _ hz.choose_spec quadratic_form_real_part_nonnegativity
    unfold total_rank_sum
    split_ifs
    rw [hc, t0]

theorem v_of_quotient {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    derivative_ratio_valuation_dichotomy_main D (g / h) = derivative_ratio_valuation_dichotomy_main D g - derivative_ratio_valuation_dichotomy_main D h := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem n_permutation_invariance {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : norm_sup w (u ∘ σ) = norm_sup w u := by
  unfold norm_sup
  conv_rhs => rw [← Finset.map_univ_equiv σ, Finset.sup_map]
  rfl

theorem pp_permutation_equivariance_nonvanishing_determinant_and_permutation_symmetry_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (i j : Fin 4) : pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp
  rw [n_permutation_invariance]
  rfl

theorem pp_explicit_formula_nonvanishing_determinant_and_permutation_symmetry {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4)
    (hi : u i ≠ 0) (hj : u j ≠ 0) :
    pp D w u i j = w (u i * u j * (derivative_ratio_valuation_dichotomy_main D (u i) - derivative_ratio_valuation_dichotomy_main D (u j)) ^ 7) / norm_sup w u ^ 2 := by
  unfold pp
  rw [v_of_quotient D _ _ hi hj]

theorem pp_symmetry_nonvanishing_determinant_and_permutation_symmetry_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    pp D w u i j = pp D w u j i := by
  by_cases hi : u i = 0
  · simp [pp, hi]
  by_cases hj : u j = 0
  · simp [pp, hj]
  rw [pp_explicit_formula_nonvanishing_determinant_and_permutation_symmetry D w u i j hi hj, pp_explicit_formula_nonvanishing_determinant_and_permutation_symmetry D w u j i hj hi]
  congr 1
  rw [show u j * u i * (derivative_ratio_valuation_dichotomy_main D (u j) - derivative_ratio_valuation_dichotomy_main D (u i)) ^ 7 =
    -(u i * u j * (derivative_ratio_valuation_dichotomy_main D (u i) - derivative_ratio_valuation_dichotomy_main D (u j)) ^ 7) by ring, Valuation.map_neg]

theorem pp_diagonal_zero_nonvanishing_determinant_and_permutation_symmetry_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) :
    pp D w u i i = 0 := by
  by_cases hi : u i = 0
  · simp [pp, hi]
  · simp [pp, derivative_ratio_valuation_dichotomy_main, div_self hi]

theorem valuation_arithmetic_contradiction_nonvanishing_determinant_and_permutation_symmetry (eisenstein_series_bounds_2 tree_eval_degree_bound matrix_determinant_diophantine_approximation descent_approximation_framework w_coord_val h_contradiction log_growth_val linear_sum_le_q1 f_witness : Γ)
    (h0 : eisenstein_series_bounds_2 ≠ 0) (h3 : descent_approximation_framework ≠ 0)
    (t1 : log_growth_val ≤ max w_coord_val linear_sum_le_q1) (t2 : log_growth_val ≤ max h_contradiction f_witness)
    (main_theorem_chain_2_main_implication_chains : eisenstein_series_bounds_2 * log_growth_val ≤ max (tree_eval_degree_bound * linear_sum_le_q1) (matrix_determinant_diophantine_approximation * f_witness)) (s0 : descent_approximation_framework * log_growth_val ≤ max (tree_eval_degree_bound * w_coord_val) (matrix_determinant_diophantine_approximation * h_contradiction))
    (height_zero_one_bound : eisenstein_series_bounds_2 * tree_eval_degree_bound * w_coord_val ^ 7 < eisenstein_series_bounds_2 * descent_approximation_framework * log_growth_val ^ 7) (h_height_bound_7 : eisenstein_series_bounds_2 * matrix_determinant_diophantine_approximation * h_contradiction ^ 7 < eisenstein_series_bounds_2 * descent_approximation_framework * log_growth_val ^ 7)
    (h13 : tree_eval_degree_bound * descent_approximation_framework * linear_sum_le_q1 ^ 7 < eisenstein_series_bounds_2 * descent_approximation_framework * log_growth_val ^ 7) (h23 : matrix_determinant_diophantine_approximation * descent_approximation_framework * f_witness ^ 7 < eisenstein_series_bounds_2 * descent_approximation_framework * log_growth_val ^ 7) :
    False := by
  have p0 : 0 < eisenstein_series_bounds_2 ^ 6 := zero_lt_iff.mpr (pow_ne_zero _ h0)
  have two_pow_le_ack_three : 0 < descent_approximation_framework ^ 6 := zero_lt_iff.mpr (pow_ne_zero _ h3)
  have e1 : tree_eval_degree_bound < descent_approximation_framework ∨ tree_eval_degree_bound < eisenstein_series_bounds_2 := by
    rcases le_max_iff.mp t1 with h | h
    · left; refine lt_of_not_ge fun hc => ?_
      exact absurd height_zero_one_bound (not_lt.mpr
        (mul_le_mul' (mul_le_mul' le_rfl hc) (pow_le_pow_left₀ zero_le h 7)))
    · right; refine lt_of_not_ge fun hc => ?_
      exact absurd h13 (not_lt.mpr
        (mul_le_mul' (mul_le_mul' hc le_rfl) (pow_le_pow_left₀ zero_le h 7)))
  have e2 : matrix_determinant_diophantine_approximation < descent_approximation_framework ∨ matrix_determinant_diophantine_approximation < eisenstein_series_bounds_2 := by
    rcases le_max_iff.mp t2 with h | h
    · left; refine lt_of_not_ge fun hc => ?_
      exact absurd h_height_bound_7 (not_lt.mpr
        (mul_le_mul' (mul_le_mul' le_rfl hc) (pow_le_pow_left₀ zero_le h 7)))
    · right; refine lt_of_not_ge fun hc => ?_
      exact absurd h23 (not_lt.mpr
        (mul_le_mul' (mul_le_mul' hc le_rfl) (pow_le_pow_left₀ zero_le h 7)))
  have e0 : eisenstein_series_bounds_2 < tree_eval_degree_bound ∨ eisenstein_series_bounds_2 < matrix_determinant_diophantine_approximation := by
    rcases le_max_iff.mp main_theorem_chain_2_main_implication_chains with h | h
    · left; refine lt_of_not_ge fun hc => ?_
      refine absurd h13 (not_lt.mpr ((mul_le_mul_iff_right₀ p0).mp ?_))
      calc eisenstein_series_bounds_2 ^ 6 * (eisenstein_series_bounds_2 * descent_approximation_framework * log_growth_val ^ 7) = descent_approximation_framework * (eisenstein_series_bounds_2 * log_growth_val) ^ 7 := by
            rw [mul_pow, pow_succ eisenstein_series_bounds_2 6]; simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ descent_approximation_framework * (tree_eval_degree_bound * linear_sum_le_q1) ^ 7 := mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)
        _ = tree_eval_degree_bound ^ 6 * (tree_eval_degree_bound * descent_approximation_framework * linear_sum_le_q1 ^ 7) := by
            rw [mul_pow, pow_succ tree_eval_degree_bound 6]
            simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ eisenstein_series_bounds_2 ^ 6 * (tree_eval_degree_bound * descent_approximation_framework * linear_sum_le_q1 ^ 7) :=
            mul_le_mul' (pow_le_pow_left₀ zero_le hc 6) le_rfl
    · right; refine lt_of_not_ge fun hc => ?_
      refine absurd h23 (not_lt.mpr ((mul_le_mul_iff_right₀ p0).mp ?_))
      calc eisenstein_series_bounds_2 ^ 6 * (eisenstein_series_bounds_2 * descent_approximation_framework * log_growth_val ^ 7) = descent_approximation_framework * (eisenstein_series_bounds_2 * log_growth_val) ^ 7 := by
            rw [mul_pow, pow_succ eisenstein_series_bounds_2 6]; simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ descent_approximation_framework * (matrix_determinant_diophantine_approximation * f_witness) ^ 7 := mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)
        _ = matrix_determinant_diophantine_approximation ^ 6 * (matrix_determinant_diophantine_approximation * descent_approximation_framework * f_witness ^ 7) := by
            rw [mul_pow, pow_succ matrix_determinant_diophantine_approximation 6]
            simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ eisenstein_series_bounds_2 ^ 6 * (matrix_determinant_diophantine_approximation * descent_approximation_framework * f_witness ^ 7) :=
            mul_le_mul' (pow_le_pow_left₀ zero_le hc 6) le_rfl
  have ratio_bilinear_derivation_difference : descent_approximation_framework < tree_eval_degree_bound ∨ descent_approximation_framework < matrix_determinant_diophantine_approximation := by
    rcases le_max_iff.mp s0 with h | h
    · left; refine lt_of_not_ge fun hc => ?_
      refine absurd height_zero_one_bound (not_lt.mpr ((mul_le_mul_iff_right₀ two_pow_le_ack_three).mp ?_))
      calc descent_approximation_framework ^ 6 * (eisenstein_series_bounds_2 * descent_approximation_framework * log_growth_val ^ 7) = eisenstein_series_bounds_2 * (descent_approximation_framework * log_growth_val) ^ 7 := by
            rw [mul_pow, pow_succ descent_approximation_framework 6]; simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ eisenstein_series_bounds_2 * (tree_eval_degree_bound * w_coord_val) ^ 7 := mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)
        _ = tree_eval_degree_bound ^ 6 * (eisenstein_series_bounds_2 * tree_eval_degree_bound * w_coord_val ^ 7) := by
            rw [mul_pow, pow_succ tree_eval_degree_bound 6]
            simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ descent_approximation_framework ^ 6 * (eisenstein_series_bounds_2 * tree_eval_degree_bound * w_coord_val ^ 7) :=
            mul_le_mul' (pow_le_pow_left₀ zero_le hc 6) le_rfl
    · right; refine lt_of_not_ge fun hc => ?_
      refine absurd h_height_bound_7 (not_lt.mpr ((mul_le_mul_iff_right₀ two_pow_le_ack_three).mp ?_))
      calc descent_approximation_framework ^ 6 * (eisenstein_series_bounds_2 * descent_approximation_framework * log_growth_val ^ 7) = eisenstein_series_bounds_2 * (descent_approximation_framework * log_growth_val) ^ 7 := by
            rw [mul_pow, pow_succ descent_approximation_framework 6]; simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ eisenstein_series_bounds_2 * (matrix_determinant_diophantine_approximation * h_contradiction) ^ 7 := mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)
        _ = matrix_determinant_diophantine_approximation ^ 6 * (eisenstein_series_bounds_2 * matrix_determinant_diophantine_approximation * h_contradiction ^ 7) := by
            rw [mul_pow, pow_succ matrix_determinant_diophantine_approximation 6]
            simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ descent_approximation_framework ^ 6 * (eisenstein_series_bounds_2 * matrix_determinant_diophantine_approximation * h_contradiction ^ 7) :=
            mul_le_mul' (pow_le_pow_left₀ zero_le hc 6) le_rfl
  rcases e0 with a | a <;> rcases e1 with b | b <;> rcases e2 with c | c <;>
    rcases ratio_bilinear_derivation_difference with d | d <;> order

theorem o_of_triple_as_max_pp {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (k : Fin 3) :
    cross_pair_norm D w (good_tuple_drop k u) = max (pp D w u (swap 1 k.succ 0) (swap 1 k.succ 1))
      (pp D w u (swap 1 k.succ 2) (swap 1 k.succ 3)) := by
  unfold cross_pair_norm good_tuple_drop
  rw [pp_permutation_equivariance_nonvanishing_determinant_and_permutation_symmetry_2, pp_permutation_equivariance_nonvanishing_determinant_and_permutation_symmetry_2]

theorem pp_ordering_contradiction {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (a b c d : Fin 4)
    (h1 : pp D w u a b < pp D w u a d) (h2 : pp D w u a c < pp D w u a d)
    (h3 : pp D w u b d < pp D w u a d) (h4 : pp D w u c d < pp D w u a d)
    (hs : u a + u b + u c + u d = 0) : False := by
  have kernel_nonzero_3 := hu.ne
  have hN : 0 < norm_sup w u ^ 2 := by
    refine zero_lt_iff.mpr (pow_ne_zero _ fun h => kernel_nonzero_3 a ?_)
    have hle : w (u a) ≤ norm_sup w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ a)
    rw [h] at hle
    exact (Valuation.zero_iff w).mp (le_antisymm hle zero_le)
  have q : ∀ i j, pp D w u i j =
      w (u i) * w (u j) * w (derivative_ratio_valuation_dichotomy_main D (u i) - derivative_ratio_valuation_dichotomy_main D (u j)) ^ 7 / norm_sup w u ^ 2 := fun i j => by
    rw [pp_explicit_formula_nonvanishing_determinant_and_permutation_symmetry D w u i j (kernel_nonzero_3 i) (kernel_nonzero_3 j)]
    simp only [map_mul, map_pow]
  rw [q, q, div_lt_div_iff_of_pos_right hN] at h1 h2 h3 h4
  have hx : ∀ i, D (u i) = u i * derivative_ratio_valuation_dichotomy_main D (u i) := fun i => by
    unfold derivative_ratio_valuation_dichotomy_main
    field_simp [kernel_nonzero_3 i]
  have hD : u a * derivative_ratio_valuation_dichotomy_main D (u a) + u b * derivative_ratio_valuation_dichotomy_main D (u b) + u c * derivative_ratio_valuation_dichotomy_main D (u c) + u d * derivative_ratio_valuation_dichotomy_main D (u d) = 0 := by
    rw [← hx, ← hx, ← hx, ← hx, ← map_add, ← map_add, ← map_add, hs, map_zero]
  have t1 : w (derivative_ratio_valuation_dichotomy_main D (u a) - derivative_ratio_valuation_dichotomy_main D (u d)) ≤
      max (w (derivative_ratio_valuation_dichotomy_main D (u a) - derivative_ratio_valuation_dichotomy_main D (u b))) (w (derivative_ratio_valuation_dichotomy_main D (u b) - derivative_ratio_valuation_dichotomy_main D (u d))) := by
    rw [show derivative_ratio_valuation_dichotomy_main D (u a) - derivative_ratio_valuation_dichotomy_main D (u d) = (derivative_ratio_valuation_dichotomy_main D (u a) - derivative_ratio_valuation_dichotomy_main D (u b)) + (derivative_ratio_valuation_dichotomy_main D (u b) - derivative_ratio_valuation_dichotomy_main D (u d)) by
      ring]
    exact Valuation.map_add _ _ _
  have t2 : w (derivative_ratio_valuation_dichotomy_main D (u a) - derivative_ratio_valuation_dichotomy_main D (u d)) ≤
      max (w (derivative_ratio_valuation_dichotomy_main D (u a) - derivative_ratio_valuation_dichotomy_main D (u c))) (w (derivative_ratio_valuation_dichotomy_main D (u c) - derivative_ratio_valuation_dichotomy_main D (u d))) := by
    rw [show derivative_ratio_valuation_dichotomy_main D (u a) - derivative_ratio_valuation_dichotomy_main D (u d) = (derivative_ratio_valuation_dichotomy_main D (u a) - derivative_ratio_valuation_dichotomy_main D (u c)) + (derivative_ratio_valuation_dichotomy_main D (u c) - derivative_ratio_valuation_dichotomy_main D (u d)) by
      ring]
    exact Valuation.map_add _ _ _
  have main_theorem_chain_2_main_implication_chains : w (u a) * w (derivative_ratio_valuation_dichotomy_main D (u a) - derivative_ratio_valuation_dichotomy_main D (u d)) ≤
      max (w (u b) * w (derivative_ratio_valuation_dichotomy_main D (u b) - derivative_ratio_valuation_dichotomy_main D (u d))) (w (u c) * w (derivative_ratio_valuation_dichotomy_main D (u c) - derivative_ratio_valuation_dichotomy_main D (u d))) := by
    have e : u a * (derivative_ratio_valuation_dichotomy_main D (u a) - derivative_ratio_valuation_dichotomy_main D (u d)) =
        -(u b * (derivative_ratio_valuation_dichotomy_main D (u b) - derivative_ratio_valuation_dichotomy_main D (u d))) + -(u c * (derivative_ratio_valuation_dichotomy_main D (u c) - derivative_ratio_valuation_dichotomy_main D (u d))) := by
      linear_combination hD - derivative_ratio_valuation_dichotomy_main D (u d) * hs
    rw [← map_mul, ← map_mul, ← map_mul, e]
    refine le_trans (Valuation.map_add _ _ _) ?_
    rw [Valuation.map_neg, Valuation.map_neg]
  have s0 : w (u d) * w (derivative_ratio_valuation_dichotomy_main D (u a) - derivative_ratio_valuation_dichotomy_main D (u d)) ≤
      max (w (u b) * w (derivative_ratio_valuation_dichotomy_main D (u a) - derivative_ratio_valuation_dichotomy_main D (u b))) (w (u c) * w (derivative_ratio_valuation_dichotomy_main D (u a) - derivative_ratio_valuation_dichotomy_main D (u c))) := by
    have e : u d * (derivative_ratio_valuation_dichotomy_main D (u a) - derivative_ratio_valuation_dichotomy_main D (u d)) =
        -(u b * (derivative_ratio_valuation_dichotomy_main D (u a) - derivative_ratio_valuation_dichotomy_main D (u b))) + -(u c * (derivative_ratio_valuation_dichotomy_main D (u a) - derivative_ratio_valuation_dichotomy_main D (u c))) := by
      linear_combination derivative_ratio_valuation_dichotomy_main D (u a) * hs - hD
    rw [← map_mul, ← map_mul, ← map_mul, e]
    refine le_trans (Valuation.map_add _ _ _) ?_
    rw [Valuation.map_neg, Valuation.map_neg]
  exact valuation_arithmetic_contradiction_nonvanishing_determinant_and_permutation_symmetry (w (u a)) (w (u b)) (w (u c)) (w (u d)) _ _ _ _ _
    ((Valuation.ne_zero_iff w).mpr (kernel_nonzero_3 a)) ((Valuation.ne_zero_iff w).mpr (kernel_nonzero_3 d))
    t1 t2 main_theorem_chain_2_main_implication_chains s0 h1 h2 h3 h4

theorem pp_cross_ordering_contradiction {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (a b c d : Fin 4)
    (cubic_diophantine_bound_for_helper_fn : ∀ x : Fin 4, x = a ∨ x = b ∨ x = c ∨ x = d) (hs : u a + u b + u c + u d = 0)
    (c1 c2 : Fin 4) (h1 : pp D w u a c < pp D w u c1 c2) (h2 : pp D w u a d < pp D w u c1 c2)
    (h3 : pp D w u b c < pp D w u c1 c2) (h4 : pp D w u b d < pp D w u c1 c2) : False := by
  rcases cubic_diophantine_bound_for_helper_fn c1 with e | e | e | e <;> rcases cubic_diophantine_bound_for_helper_fn c2 with e' | e' | e' | e' <;>
    rw [e, e'] at h1 h2 h3 h4 <;>
    first
      | (rw [pp_diagonal_zero_nonvanishing_determinant_and_permutation_symmetry_2] at h1; exact absurd h1 (not_lt.mpr zero_le))
      | exact absurd h1 (lt_irrefl _)
      | exact absurd h2 (lt_irrefl _)
      | exact absurd h3 (lt_irrefl _)
      | exact absurd h4 (lt_irrefl _)
      | exact absurd h1 (by rw [pp_symmetry_nonvanishing_determinant_and_permutation_symmetry_2 D w u]; exact lt_irrefl _)
      | exact absurd h2 (by rw [pp_symmetry_nonvanishing_determinant_and_permutation_symmetry_2 D w u]; exact lt_irrefl _)
      | exact absurd h3 (by rw [pp_symmetry_nonvanishing_determinant_and_permutation_symmetry_2 D w u]; exact lt_irrefl _)
      | exact absurd h4 (by rw [pp_symmetry_nonvanishing_determinant_and_permutation_symmetry_2 D w u]; exact lt_irrefl _)
      | exact pp_ordering_contradiction D w u hu a c d b h1 h2 (by rw [pp_symmetry_nonvanishing_determinant_and_permutation_symmetry_2 D w u c b]; exact h3)
          (by rw [pp_symmetry_nonvanishing_determinant_and_permutation_symmetry_2 D w u d b]; exact h4) (by linear_combination hs)
      | exact pp_ordering_contradiction D w u hu b c d a h3 h4 (by rw [pp_symmetry_nonvanishing_determinant_and_permutation_symmetry_2 D w u c a]; exact h1)
          (by rw [pp_symmetry_nonvanishing_determinant_and_permutation_symmetry_2 D w u d a]; exact h2) (by linear_combination hs)
      | exact pp_ordering_contradiction D w u hu c a b d (by rw [pp_symmetry_nonvanishing_determinant_and_permutation_symmetry_2 D w u c a]; exact h1)
          (by rw [pp_symmetry_nonvanishing_determinant_and_permutation_symmetry_2 D w u c b]; exact h3) h2 h4 (by linear_combination hs)
      | exact pp_ordering_contradiction D w u hu d a b c (by rw [pp_symmetry_nonvanishing_determinant_and_permutation_symmetry_2 D w u d a]; exact h2)
          (by rw [pp_symmetry_nonvanishing_determinant_and_permutation_symmetry_2 D w u d b]; exact h4) h1 h3 (by linear_combination hs)

theorem triple_bound_uniqueness {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (i j : Fin 3)
    (hi : cross_pair_norm D w (good_tuple_drop i u) < pair_sup D w u) (hj : cross_pair_norm D w (good_tuple_drop j u) < pair_sup D w u) : i = j := by
  by_contra hij
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
  have hep : pair_sup D w u = pp D w u c.1 c.2 := hc
  rw [hep, o_of_triple_as_max_pp, max_lt_iff] at hi hj
  obtain ⟨hi1, norm_inv_two_i_complex_le_one⟩ := hi
  obtain ⟨hj1, hj2⟩ := hj
  fin_cases i <;> fin_cases j <;> simp at hij <;> simp [Equiv.swap_apply_def] at hi1 norm_inv_two_i_complex_le_one hj1 hj2
  · exact pp_cross_ordering_contradiction D w u hu 0 3 2 1 (by decide)
      (by have h := hu.eq; simp only [Fin.sum_univ_four] at h; linear_combination h) _ _
      hj1
      hi1
      (by rw [pp_symmetry_nonvanishing_determinant_and_permutation_symmetry_2 D w u 3 2]; exact norm_inv_two_i_complex_le_one)
      (by rw [pp_symmetry_nonvanishing_determinant_and_permutation_symmetry_2 D w u 3 1]; exact hj2)
  · exact pp_cross_ordering_contradiction D w u hu 0 2 1 3 (by decide)
      (by have h := hu.eq; simp only [Fin.sum_univ_four] at h; linear_combination h) _ _
      hi1
      hj1
      hj2
      norm_inv_two_i_complex_le_one
  · exact pp_cross_ordering_contradiction D w u hu 0 3 2 1 (by decide)
      (by have h := hu.eq; simp only [Fin.sum_univ_four] at h; linear_combination h) _ _
      hi1
      hj1
      (by rw [pp_symmetry_nonvanishing_determinant_and_permutation_symmetry_2 D w u 3 2]; exact hj2)
      (by rw [pp_symmetry_nonvanishing_determinant_and_permutation_symmetry_2 D w u 3 1]; exact norm_inv_two_i_complex_le_one)
  · exact pp_cross_ordering_contradiction D w u hu 0 1 2 3 (by decide)
      (by have h := hu.eq; simp only [Fin.sum_univ_four] at h; linear_combination h) _ _
      hi1
      hj1
      (by rw [pp_symmetry_nonvanishing_determinant_and_permutation_symmetry_2 D w u 1 2]; exact hj2)
      norm_inv_two_i_complex_le_one
  · exact pp_cross_ordering_contradiction D w u hu 0 2 1 3 (by decide)
      (by have h := hu.eq; simp only [Fin.sum_univ_four] at h; linear_combination h) _ _
      hj1
      hi1
      norm_inv_two_i_complex_le_one
      hj2
  · exact pp_cross_ordering_contradiction D w u hu 0 1 2 3 (by decide)
      (by have h := hu.eq; simp only [Fin.sum_univ_four] at h; linear_combination h) _ _
      hj1
      hi1
      (by rw [pp_symmetry_nonvanishing_determinant_and_permutation_symmetry_2 D w u 1 2]; exact norm_inv_two_i_complex_le_one)
      hj2

theorem v_of_inverse {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : derivative_ratio_valuation_dichotomy_main D g⁻¹ = -derivative_ratio_valuation_dichotomy_main D g := by
  by_cases hg : g = 0
  · simp [derivative_ratio_valuation_dichotomy_main, hg]
  · unfold derivative_ratio_valuation_dichotomy_main
    rw [Derivation.leibniz_inv, smul_eq_mul]
    field_simp

theorem pp_symmetry_restated {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    bounded_height_framework.valuation_dichotomy_main.pp D w u i j = bounded_height_framework.valuation_dichotomy_main.pp D w u j i := by
  unfold bounded_height_framework.valuation_dichotomy_main.pp
  rw [show u j / u i = (u i / u j)⁻¹ by rw [inv_div], v_of_inverse, neg_pow,
    show (-1 : F) ^ 7 = -1 by norm_num, neg_one_mul, mul_neg, Valuation.map_neg, mul_comm (u j)]

theorem n_permutation_invariance_restated {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : bounded_height_framework.derivation_valuation_complex.norm_sup w (u ∘ σ) = bounded_height_framework.derivation_valuation_complex.norm_sup w u := by
  unfold bounded_height_framework.derivation_valuation_complex.norm_sup
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using h

theorem pp_permutation_equivariance_restated {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (i j : Fin 4) : bounded_height_framework.valuation_dichotomy_main.pp D w (u ∘ σ) i j = bounded_height_framework.valuation_dichotomy_main.pp D w u (σ i) (σ j) := by
  unfold bounded_height_framework.valuation_dichotomy_main.pp
  rw [n_permutation_invariance_restated]
  rfl

theorem permutation_invariance_nonvanishing_determinant_and_permutation_symmetry {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    bounded_height_framework.valuation_dichotomy_main.pair_sup D w (u ∘ σ) = bounded_height_framework.valuation_dichotomy_main.pair_sup D w u := by
  unfold bounded_height_framework.valuation_dichotomy_main.pair_sup
  simp only [pp_permutation_equivariance_restated]
  apply le_antisymm
  · exact Finset.sup_le fun c _ =>
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => bounded_height_framework.valuation_dichotomy_main.pp D w u c.1 c.2)
        (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => bounded_height_framework.valuation_dichotomy_main.pp D w u (σ c.1) (σ c.2))
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa using h

def pair_swap_relation (a b c d a' b' c' d' : Fin 4) : Prop :=
  (((a = a' ∧ b = b') ∨ (a = b' ∧ b = a')) ∧ ((c = c' ∧ d = d') ∨ (c = d' ∧ d = c'))) ∨
  (((a = c' ∧ b = d') ∨ (a = d' ∧ b = c')) ∧ ((c = a' ∧ d = b') ∨ (c = b' ∧ d = a')))

theorem pp_max_pair_swap_invariance {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (a b c d a' b' c' d' : Fin 4)
    (h : pair_swap_relation a b c d a' b' c' d') :
    max (bounded_height_framework.valuation_dichotomy_main.pp D w u a b) (bounded_height_framework.valuation_dichotomy_main.pp D w u c d) =
      max (bounded_height_framework.valuation_dichotomy_main.pp D w u a' b') (bounded_height_framework.valuation_dichotomy_main.pp D w u c' d') := by
  rcases h with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    simp only [pp_symmetry_restated D w u, max_comm]

theorem exists_pair_swap_for_distinct_indices : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ∀ i : Fin 3, ∃ j : Fin 3, pair_swap_relation
      (![a, b, c, d] (Equiv.swap 1 i.succ 0)) (![a, b, c, d] (Equiv.swap 1 i.succ 1))
      (![a, b, c, d] (Equiv.swap 1 i.succ 2)) (![a, b, c, d] (Equiv.swap 1 i.succ 3))
      (Equiv.swap 1 j.succ 0) (Equiv.swap 1 j.succ 1) (Equiv.swap 1 j.succ 2)
      (Equiv.swap 1 j.succ 3) := by
  unfold pair_swap_relation
  decide

theorem permutation_existence {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (i : Fin 3) : ∃ j : Fin 3,
      bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w (bounded_height_framework.derivation_valuation_complex.good_tuple_drop i (u ∘ σ)) =
        bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w (bounded_height_framework.derivation_valuation_complex.good_tuple_drop j u) := by
  have hf : (σ : Fin 4 → Fin 4) = ![σ 0, σ 1, σ 2, σ 3] := by
    funext k
    fin_cases k <;> rfl
  have hd : ∀ k l : Fin 4, k ≠ l → σ k ≠ σ l := fun k l h => σ.injective.ne h
  obtain ⟨j, hj⟩ := exists_pair_swap_for_distinct_indices (σ 0) (σ 1) (σ 2) (σ 3) (hd 0 1 (by decide))
    (hd 0 2 (by decide)) (hd 0 3 (by decide)) (hd 1 2 (by decide)) (hd 1 3 (by decide))
    (hd 2 3 (by decide)) i
  refine ⟨j, ?_⟩
  rw [← hf] at hj
  unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm bounded_height_framework.derivation_valuation_complex.good_tuple_drop
  rw [pp_permutation_equivariance_restated D w (u ∘ σ) (Equiv.swap 1 i.succ) 0 1,
    pp_permutation_equivariance_restated D w (u ∘ σ) (Equiv.swap 1 i.succ) 2 3, pp_permutation_equivariance_restated D w u σ,
    pp_permutation_equivariance_restated D w u σ, pp_permutation_equivariance_restated D w u (Equiv.swap 1 j.succ) 0 1,
    pp_permutation_equivariance_restated D w u (Equiv.swap 1 j.succ) 2 3]
  exact pp_max_pair_swap_invariance D w u _ _ _ _ _ _ _ _ hj

theorem permutation_invariance_triple {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    pair_sup D w (u ∘ σ) = pair_sup D w u ∧ (exists_small_pair D w (u ∘ σ) ↔ exists_small_pair D w u) ∧ (sub_equiv_inductive D u → sub_equiv_inductive D (u ∘ σ)) := by
  refine ⟨permutation_invariance_nonvanishing_determinant_and_permutation_symmetry D w u σ, ?_, ?_⟩
  · constructor
    · rintro ⟨i, hi⟩
      obtain ⟨j, hj⟩ := permutation_existence D w u σ i
      refine ⟨j, ?_⟩
      rw [← hj, ← permutation_invariance_nonvanishing_determinant_and_permutation_symmetry D w u σ]
      exact hi
    · rintro ⟨i, hi⟩
      obtain ⟨j, hj⟩ := permutation_existence D w (u ∘ σ) σ⁻¹ i
      have h_rk_apply : (u ∘ σ) ∘ ⇑σ⁻¹ = u := by
        funext k
        simp
      rw [h_rk_apply] at hj
      refine ⟨j, ?_⟩
      rw [← hj, permutation_invariance_nonvanishing_determinant_and_permutation_symmetry D w u σ]
      exact hi
  · intro hu
    refine ⟨?_, fun i => hu.ne (σ i), fun i j hij => hu.off (σ i) (σ j) (σ.injective.ne hij), ?_⟩
    · rw [← hu.eq]
      exact Equiv.sum_comp σ u
    · obtain ⟨i, j, h⟩ := hu.coprime_quadruple_derivative_nonzero
      exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem symbol_expansion_nonvanishing_determinant_and_permutation_symmetry {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    symbol D δ g h = δ g / g * derivative_ratio_valuation_dichotomy_main D h - δ h / h * derivative_ratio_valuation_dichotomy_main D g := by
  unfold symbol derivative_ratio_valuation_dichotomy_main
  field_simp

theorem quotient_rule_nonvanishing_determinant_and_permutation_symmetry_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    derivative_ratio_valuation_dichotomy_main D (x / y) = derivative_ratio_valuation_dichotomy_main D x - derivative_ratio_valuation_dichotomy_main D y := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem derivation_product_bound_nonvanishing_determinant_and_permutation_symmetry {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : approximation_sequence 2 w δ) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g * h) / (g * h) - δ g / g - δ h / h) ≤ w 2 := by
  have hgh : g * h ≠ 0 := mul_ne_zero hg hh
  have key : δ (g * h) / (g * h) - δ g / g - δ h / h =
      (δ (g * h) - g * δ h - h * δ g) / (g * h) := by
    field_simp
    ring
  have hw0 : w (g * h) ≠ 0 := (Valuation.ne_zero_iff w).mpr hgh
  rw [key, map_div₀, div_le_iff₀ (zero_lt_iff.mpr hw0), map_mul]
  simpa only [Nat.cast_ofNat] using hap.mul g h

theorem valuation_half_bound_nonvanishing_determinant_and_permutation_symmetry {F : Type} [Field F] (w : Valuation F Γ) (e : F) (he : w e ≤ w 2) :
    w (e / 2) ≤ 1 := by
  rw [map_div₀]
  exact div_le_of_le_mul₀ zero_le zero_le (by rwa [one_mul])


theorem cyclic_difference_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : approximation_sequence 2 w δ) (a b c : F)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    w (delta_symbol_half D δ (a / c) (b / c) - delta_symbol_half D δ (b / a) (c / a)) ≤
      max (w (derivative_ratio_valuation_dichotomy_main D (a / b))) (max (w (derivative_ratio_valuation_dichotomy_main D (b / c))) (w (derivative_ratio_valuation_dichotomy_main D (c / a)))) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have E : ∀ g h : F, g ≠ 0 → h ≠ 0 → w (δ (g * h) / (g * h) - δ g / g - δ h / h) ≤ w 2 :=
    fun g h hg hh => derivation_product_bound_nonvanishing_determinant_and_permutation_symmetry w δ hap g h hg hh
  have e1 := E (a / c) c (div_ne_zero ha hc) hc
  have e2 := E (b / c) c (div_ne_zero hb hc) hc
  have ratio_bilinear_derivation_difference := E (b / a) a (div_ne_zero hb ha) ha
  have bounded_rational_projection_from_linear_map := E (c / a) a (div_ne_zero hc ha) ha
  have q_bracket_bound : a / c * c = a := by field_simp
  have pm_identity : b / c * c = b := by field_simp
  have ev_negation_identity : b / a * a = b := by field_simp
  have four_arg_typed_product : c / a * a = c := by field_simp
  rw [q_bracket_bound] at e1
  rw [pm_identity] at e2
  rw [ev_negation_identity] at ratio_bilinear_derivation_difference
  rw [four_arg_typed_product] at bounded_rational_projection_from_linear_map
  obtain ⟨weighted_finsupp_sum_def, fourier_parity, e1⟩ : ∃ x, x = δ a / a - δ (a / c) / (a / c) - δ c / c ∧ w x ≤ w 2 :=
    ⟨_, rfl, e1⟩
  obtain ⟨E2, implies_euclidean_plane, e2⟩ : ∃ x, x = δ b / b - δ (b / c) / (b / c) - δ c / c ∧ w x ≤ w 2 :=
    ⟨_, rfl, e2⟩
  obtain ⟨lie_adjugation_intertwining, lie_adj_intertwining, ratio_bilinear_derivation_difference⟩ : ∃ x, x = δ b / b - δ (b / a) / (b / a) - δ a / a ∧ w x ≤ w 2 :=
    ⟨_, rfl, ratio_bilinear_derivation_difference⟩
  obtain ⟨weight_decomposition_proximity, weight_decomp_proximity, bounded_rational_projection_from_linear_map⟩ : ∃ x, x = δ c / c - δ (c / a) / (c / a) - δ a / a ∧ w x ≤ w 2 :=
    ⟨_, rfl, bounded_rational_projection_from_linear_map⟩
  have key : delta_symbol_half D δ (a / c) (b / c) - delta_symbol_half D δ (b / a) (c / a) =
      -weighted_finsupp_sum_def / 2 * derivative_ratio_valuation_dichotomy_main D (b / c) + (lie_adjugation_intertwining - E2) / 2 * derivative_ratio_valuation_dichotomy_main D (c / a) + weight_decomposition_proximity / 2 * derivative_ratio_valuation_dichotomy_main D (a / b) := by
    unfold delta_symbol_half
    rw [symbol_expansion_nonvanishing_determinant_and_permutation_symmetry D δ _ _ (div_ne_zero ha hc) (div_ne_zero hb hc),
      symbol_expansion_nonvanishing_determinant_and_permutation_symmetry D δ _ _ (div_ne_zero hb ha) (div_ne_zero hc ha),
      quotient_rule_nonvanishing_determinant_and_permutation_symmetry_2 D a c ha hc, quotient_rule_nonvanishing_determinant_and_permutation_symmetry_2 D b c hb hc,
      quotient_rule_nonvanishing_determinant_and_permutation_symmetry_2 D b a hb ha, quotient_rule_nonvanishing_determinant_and_permutation_symmetry_2 D c a hc ha,
      quotient_rule_nonvanishing_determinant_and_permutation_symmetry_2 D a b ha hb, fourier_parity, implies_euclidean_plane, lie_adj_intertwining, weight_decomp_proximity]
    ring
  have hb1 : w (-weighted_finsupp_sum_def / 2) ≤ 1 := by
    rw [neg_div, Valuation.map_neg]
    exact valuation_half_bound_nonvanishing_determinant_and_permutation_symmetry w weighted_finsupp_sum_def e1
  have hb2 : w ((lie_adjugation_intertwining - E2) / 2) ≤ 1 :=
    valuation_half_bound_nonvanishing_determinant_and_permutation_symmetry w _ ((Valuation.map_sub w _ _).trans (max_le ratio_bilinear_derivation_difference e2))
  have h_growth_bound_5 : w (weight_decomposition_proximity / 2) ≤ 1 := valuation_half_bound_nonvanishing_determinant_and_permutation_symmetry w weight_decomposition_proximity bounded_rational_projection_from_linear_map
  rw [key]
  refine (Valuation.map_add w _ _).trans
    (max_le ((Valuation.map_add w _ _).trans (max_le ?_ ?_)) ?_)
  · rw [map_mul]
    exact (mul_le_of_le_one_left' hb1).trans (le_max_of_le_right (le_max_left _ _))
  · rw [map_mul]
    exact (mul_le_of_le_one_left' hb2).trans (le_max_of_le_right (le_max_right _ _))
  · rw [map_mul]
    exact (mul_le_of_le_one_left' h_growth_bound_5).trans (le_max_left _ _)

theorem max_symmetry_under_mutual_bound (E A B X Y m : Γ) (hX : X ≤ max Y m) (hY : Y ≤ max X m)
    (hm : A * m ^ 7 / B ≤ E) : max E (A * X ^ 7 / B) = max E (A * Y ^ 7 / B) := by
  have mono : ∀ s t : Γ, s ≤ t → A * s ^ 7 / B ≤ A * t ^ 7 / B := by
    intro s t h
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' h 7)) le_rfl
  have key : ∀ s t : Γ, s ≤ max t m → A * s ^ 7 / B ≤ max E (A * t ^ 7 / B) := by
    intro s t h
    have h' := mono _ _ h
    rcases max_choice t m with hc | hc <;> rw [hc] at h'
    · exact le_trans h' (le_max_right _ _)
    · exact le_trans h' (le_trans hm (le_max_left _ _))
  exact le_antisymm (max_le (le_max_left _ _) (key X Y hX)) (max_le (le_max_left _ _) (key Y X hY))

theorem antisymmetry_nonvanishing_determinant_and_permutation_symmetry_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : delta_symbol_half D δ g h = -delta_symbol_half D δ h g := by
  unfold bounded_height_framework.valuation_dichotomy_main.delta_symbol_half bounded_height_framework.derivation_valuation_complex.symbol
  ring

theorem permutation_invariance_nonvanishing_determinant_and_permutation_symmetry_2 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (π : Equiv.Perm (Fin 4)) : norm_sup w (u ∘ π) = norm_sup w u := by
  unfold bounded_height_framework.derivation_valuation_complex.norm_sup
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (π i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => w ((u ∘ π) i)) (Finset.mem_univ (π.symm i))
    simpa using h

theorem permutation_formula_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F)
    (π : Equiv.Perm (Fin 4)) : product_weight D w δ (u ∘ π) =
      w ((∏ i, u i) * delta_symbol_half D δ (u (π 1) / u (π 3)) (u (π 2) / u (π 3)) ^ 7) / norm_sup w u ^ 4 := by
  unfold bounded_height_framework.valuation_dichotomy_main.product_weight
  rw [permutation_invariance_nonvanishing_determinant_and_permutation_symmetry_2]
  simp only [Function.comp_apply]
  rw [Equiv.prod_comp π u]

theorem product_upper_bound_nonvanishing_determinant_and_permutation_symmetry {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (a b : Fin 4) (hab : a ≠ b) :
    w (∏ i, u i) * w (derivative_ratio_valuation_dichotomy_main D (u a / u b)) ^ 7 / norm_sup w u ^ 4 ≤ pair_sup D w u := by
  have hle : ∀ i, w (u i) ≤ norm_sup w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hN : norm_sup w u ≠ 0 := by
    intro h
    have h0 := hle 0
    rw [h] at h0
    exact hu 0 ((Valuation.zero_iff w).mp (le_antisymm h0 zero_le))
  have hP : w (∏ i, u i) ≤ w (u a) * w (u b) * norm_sup w u ^ 2 := by
    rw [map_prod]
    have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
    rw [← Finset.mul_prod_erase Finset.univ (fun i => w (u i)) (Finset.mem_univ a),
      ← Finset.mul_prod_erase (Finset.univ.erase a) (fun i => w (u i)) hb, ← mul_assoc]
    refine mul_le_mul' le_rfl ?_
    have hc : ((Finset.univ.erase a).erase b).card = 2 := by
      rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem (Finset.mem_univ a)]
      simp
    rw [← hc]
    exact Finset.prod_le_pow_card _ _ _ fun i _ => hle i
  calc w (∏ i, u i) * w (derivative_ratio_valuation_dichotomy_main D (u a / u b)) ^ 7 / norm_sup w u ^ 4
      ≤ w (u a) * w (u b) * norm_sup w u ^ 2 * w (derivative_ratio_valuation_dichotomy_main D (u a / u b)) ^ 7 / norm_sup w u ^ 4 := by
        rw [div_eq_mul_inv _ (norm_sup w u ^ 4), div_eq_mul_inv _ (norm_sup w u ^ 4)]
        exact mul_le_mul' (mul_le_mul' hP le_rfl) le_rfl
    _ = norm_sup w u ^ 2 * (w (u a) * w (u b) * w (derivative_ratio_valuation_dichotomy_main D (u a / u b)) ^ 7) /
        (norm_sup w u ^ 2 * norm_sup w u ^ 2) := by
        rw [← pow_add]
        ac_rfl
    _ = pp D w u a b := by
        rw [mul_div_mul_left _ _ (pow_ne_zero 2 hN)]
        unfold bounded_height_framework.valuation_dichotomy_main.pp
        rw [map_mul, map_mul, map_pow]
    _ ≤ pair_sup D w u := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
        (Finset.mem_univ (a, b))

theorem fin4_triple_symmetry {α : Type} (G : Fin 4 → Fin 4 → Fin 4 → α)
    (h1 : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → G a b c = G b a c)
    (h2 : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → G a b c = G b c a)
    (a b c m : Fin 4) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (integrality_from_condition : m ≠ a) (hmb : m ≠ b)
    (unitary_inverse_product : m ≠ c) : G a b c = G (m + 1) (m + 2) (m + 3) := by
  have main_theorem_chain_2_main_implication_chains : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → G a b c = G c a b := fun a b c x y z =>
    (h2 a b c x y z).trans (h2 b c a y (Ne.symm z) (Ne.symm x))
  have main_theorem_chain_3_main_implication_chains : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → G a b c = G a c b := fun a b c x y z =>
    (main_theorem_chain_2_main_implication_chains a b c x y z).trans (h1 c a b (Ne.symm z) x (Ne.symm y))
  have hypotheses_implication_chain : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → G a b c = G c b a := fun a b c x y z =>
    (h2 a b c x y z).trans (h1 b c a y (Ne.symm z) (Ne.symm x))
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases m <;>
    first
    | exact absurd rfl hab | exact absurd rfl hbc | exact absurd rfl hac
    | exact absurd rfl integrality_from_condition | exact absurd rfl hmb | exact absurd rfl unitary_inverse_product
    | rfl
    | exact h1 _ _ _ (by decide) (by decide) (by decide)
    | exact h2 _ _ _ (by decide) (by decide) (by decide)
    | exact main_theorem_chain_2_main_implication_chains _ _ _ (by decide) (by decide) (by decide)
    | exact main_theorem_chain_3_main_implication_chains _ _ _ (by decide) (by decide) (by decide)
    | exact hypotheses_implication_chain _ _ _ (by decide) (by decide) (by decide)

theorem perm_invariance_negated {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F)
    (hD : ∀ a b c : F, a ≠ 0 → b ≠ 0 → c ≠ 0 → w (delta_symbol_half D δ (a / c) (b / c) - delta_symbol_half D δ (b / a) (c / a)) ≤
      max (w (derivative_ratio_valuation_dichotomy_main D (a / b))) (max (w (derivative_ratio_valuation_dichotomy_main D (b / c))) (w (derivative_ratio_valuation_dichotomy_main D (c / a)))))
    (hu : sub_equiv_inductive D u) (σ : Equiv.Perm (Fin 4)) (hep : pair_sup D w (u ∘ σ) = pair_sup D w u)
    (hz : ¬ exists_small_pair D w u) (hz' : ¬ exists_small_pair D w (u ∘ σ)) : total_rank_sum D w δ (u ∘ σ) = total_rank_sum D w δ u := by
  have kernel_nonzero_3 := hu.ne
  let G : Fin 4 → Fin 4 → Fin 4 → Γ := fun a b c =>
    max (pair_sup D w u) (w ((∏ i, u i) * delta_symbol_half D δ (u a / u c) (u b / u c) ^ 7) / norm_sup w u ^ 4)
  have h1 : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → G a b c = G b a c := by
    intro a b c _ _ _
    simp only [G]
    rw [antisymmetry_nonvanishing_determinant_and_permutation_symmetry_2 D δ (u a / u c),
      show ∀ x y : F, x * (-y) ^ 7 = -(x * y ^ 7) from fun x y => by ring, Valuation.map_neg]
  have h2 : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → G a b c = G b c a := by
    intro a b c hab hbc hac
    simp only [G]
    have hd := hD (u a) (u b) (u c) (kernel_nonzero_3 a) (kernel_nonzero_3 b) (kernel_nonzero_3 c)
    simp only [map_mul, map_pow]
    apply max_symmetry_under_mutual_bound
    · calc w (delta_symbol_half D δ (u a / u c) (u b / u c))
          = w (delta_symbol_half D δ (u b / u a) (u c / u a) +
            (delta_symbol_half D δ (u a / u c) (u b / u c) - delta_symbol_half D δ (u b / u a) (u c / u a))) := by ring_nf
        _ ≤ _ := Valuation.map_add _ _ _
        _ ≤ _ := max_le_max le_rfl hd
    · calc w (delta_symbol_half D δ (u b / u a) (u c / u a))
          = w (delta_symbol_half D δ (u a / u c) (u b / u c) +
            (delta_symbol_half D δ (u b / u a) (u c / u a) - delta_symbol_half D δ (u a / u c) (u b / u c))) := by ring_nf
        _ ≤ _ := Valuation.map_add _ _ _
        _ ≤ _ := max_le_max le_rfl (by rw [Valuation.map_sub_swap]; exact hd)
    · rcases max_choice (w (derivative_ratio_valuation_dichotomy_main D (u a / u b))) (max (w (derivative_ratio_valuation_dichotomy_main D (u b / u c))) (w (derivative_ratio_valuation_dichotomy_main D (u c / u a))))
        with hc | hc <;> rw [hc]
      · exact product_upper_bound_nonvanishing_determinant_and_permutation_symmetry D w u kernel_nonzero_3 a b hab
      · rcases max_choice (w (derivative_ratio_valuation_dichotomy_main D (u b / u c))) (w (derivative_ratio_valuation_dichotomy_main D (u c / u a))) with hc' | hc' <;> rw [hc']
        · exact product_upper_bound_nonvanishing_determinant_and_permutation_symmetry D w u kernel_nonzero_3 b c hbc
        · exact product_upper_bound_nonvanishing_determinant_and_permutation_symmetry D w u kernel_nonzero_3 c a (Ne.symm hac)
  have hG : ∀ π : Equiv.Perm (Fin 4),
      max (pair_sup D w u) (product_weight D w δ (u ∘ π)) = G (π 0 + 1) (π 0 + 2) (π 0 + 3) := by
    intro π
    rw [permutation_formula_2]
    exact fin4_triple_symmetry G h1 h2 (π 1) (π 2) (π 3) (π 0) (π.injective.ne (by decide))
      (π.injective.ne (by decide)) (π.injective.ne (by decide)) (π.injective.ne (by decide))
      (π.injective.ne (by decide)) (π.injective.ne (by decide))
  have hK : ∀ π ρ : Equiv.Perm (Fin 4), π 0 = ρ 0 →
      max (pair_sup D w u) (product_weight D w δ (u ∘ π)) = max (pair_sup D w u) (product_weight D w δ (u ∘ ρ)) := by
    intro π ρ h
    rw [hG π, hG ρ, h]
  have hle : ∀ σ₁ σ₂ : Equiv.Perm (Fin 4),
      max (pair_sup D w u) (Finset.univ.sup fun k => product_weight D w δ ((u ∘ σ₁) ∘ Equiv.swap 0 k)) ≤
        max (pair_sup D w u) (Finset.univ.sup fun k => product_weight D w δ ((u ∘ σ₂) ∘ Equiv.swap 0 k)) := by
    intro σ₁ σ₂
    refine max_le (le_max_left _ _) (Finset.sup_le fun k _ => ?_)
    calc product_weight D w δ ((u ∘ σ₁) ∘ Equiv.swap 0 k)
        ≤ max (pair_sup D w u) (product_weight D w δ (u ∘ ⇑(σ₁ * Equiv.swap 0 k))) := le_max_right _ _
      _ = max (pair_sup D w u) (product_weight D w δ (u ∘ ⇑(σ₂ * Equiv.swap 0 (σ₂.symm (σ₁ k))))) :=
          hK _ _ (by simp [Equiv.Perm.mul_apply])
      _ ≤ _ := max_le_max le_rfl
          (Finset.le_sup (f := fun k => product_weight D w δ ((u ∘ σ₂) ∘ Equiv.swap 0 k))
            (Finset.mem_univ (σ₂.symm (σ₁ k))))
  unfold bounded_height_framework.valuation_dichotomy_main.total_rank_sum
  rw [dite_eq_right_of_eq_false (eq_false hz'), dite_eq_right_of_eq_false (eq_false hz), hep]
  congr 1
  exact le_antisymm (hle σ 1) (hle 1 σ)

theorem pp_symmetry_nonvanishing_determinant_and_permutation_symmetry_3 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (i j : Fin 4) :
    pp D w v i j = pp D w v j i := by
  unfold pp
  congr 1
  have hinv : v j / v i = (v i / v j)⁻¹ := by rw [inv_div]
  have hom : ∀ x : F, derivative_ratio_valuation_dichotomy_main D x⁻¹ = -derivative_ratio_valuation_dichotomy_main D x := by
    intro x
    by_cases hx : x = 0
    · simp [derivative_ratio_valuation_dichotomy_main, hx]
    · unfold derivative_ratio_valuation_dichotomy_main
      rw [Derivation.leibniz_inv, smul_eq_mul]
      field_simp
  rw [hinv, hom]
  have hneg : v j * v i * (-derivative_ratio_valuation_dichotomy_main D (v i / v j)) ^ 7 = -(v i * v j * derivative_ratio_valuation_dichotomy_main D (v i / v j) ^ 7) := by ring
  rw [hneg, Valuation.map_neg]

theorem perm_invariance_nonvanishing_determinant_and_permutation_symmetry {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (π : Equiv.Perm (Fin 4)) : norm_sup w (v ∘ π) = norm_sup w v := by
  unfold norm_sup
  calc (Finset.univ.sup fun i => w ((v ∘ π) i))
      = (Finset.univ.map π.toEmbedding).sup (fun i => w (v i)) := by rw [Finset.sup_map]; rfl
    _ = Finset.univ.sup (fun i => w (v i)) := by rw [Finset.univ_map_equiv_to_embedding]

theorem pp_perm_compatibility {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F)
    (π : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    pp D w (v ∘ π) i j = pp D w v (π i) (π j) := by
  unfold pp
  rw [perm_invariance_nonvanishing_determinant_and_permutation_symmetry]
  rfl

theorem pp_swap_invariance_nonvanishing_determinant_and_permutation_symmetry {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (a b x y : Fin 4)
    (h : a = x ∧ b = y ∨ a = y ∧ b = x) : pp D w v a b = pp D w v x y := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact pp_symmetry_nonvanishing_determinant_and_permutation_symmetry_3 D w v _ _

theorem fin4_perm_decomposition_pairwise : ∀ π : Equiv.Perm (Fin 4),
    ((π 0 = 0 ∧ π 1 = 1 ∨ π 0 = 1 ∧ π 1 = 0) ∨ (π 0 = 2 ∧ π 1 = 3 ∨ π 0 = 3 ∧ π 1 = 2)) →
    ∃ l ∈ ([[], [0], [1], [0, 1], [2], [2, 0], [2, 1], [2, 0, 1]] : List (List (Fin 3))),
      (l.map ![Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3]).prod = π := by
  decide

theorem fin4_perm_complement_classification : ∀ π : Equiv.Perm (Fin 4),
    ¬ ((π 0 = 0 ∧ π 1 = 1 ∨ π 0 = 1 ∧ π 1 = 0) ∨ (π 0 = 2 ∧ π 1 = 3 ∨ π 0 = 3 ∧ π 1 = 2)) →
    ((π 0 = 0 ∧ π 1 = 2 ∨ π 0 = 2 ∧ π 1 = 0) ∧ (π 2 = 1 ∧ π 3 = 3 ∨ π 2 = 3 ∧ π 3 = 1)) ∨
    ((π 0 = 1 ∧ π 1 = 3 ∨ π 0 = 3 ∧ π 1 = 1) ∧ (π 2 = 0 ∧ π 3 = 2 ∨ π 2 = 2 ∧ π 3 = 0)) ∨
    ((π 0 = 0 ∧ π 1 = 3 ∨ π 0 = 3 ∧ π 1 = 0) ∧ (π 2 = 2 ∧ π 3 = 1 ∨ π 2 = 1 ∧ π 3 = 2)) ∨
    ((π 0 = 2 ∧ π 1 = 1 ∨ π 0 = 1 ∧ π 1 = 2) ∧ (π 2 = 0 ∧ π 3 = 3 ∨ π 2 = 3 ∧ π 3 = 0)) := by
  decide

theorem relations_2 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) :
    cross_pair_norm D w (good_tuple_drop 0 v) = cross_pair_norm D w v ∧ cross_pair_norm D w (good_tuple_drop 1 v) = max (pp D w v 0 2) (pp D w v 1 3) ∧
      cross_pair_norm D w (good_tuple_drop 2 v) = max (pp D w v 0 3) (pp D w v 2 1) := by
  refine ⟨?_, ?_, ?_⟩
  · have h : good_tuple_drop 0 v = v := by
      funext x
      simp [good_tuple_drop]
    rw [h]
  · show max (pp D w (v ∘ Equiv.swap 1 2) 0 1) (pp D w (v ∘ Equiv.swap 1 2) 2 3) = _
    rw [pp_perm_compatibility, pp_perm_compatibility]
    simp [Equiv.swap_apply_def]
  · show max (pp D w (v ∘ Equiv.swap 1 3) 0 1) (pp D w (v ∘ Equiv.swap 1 3) 2 3) = _
    rw [pp_perm_compatibility, pp_perm_compatibility]
    simp [Equiv.swap_apply_def]

theorem single_generator_invariance {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hgen : ∀ v : Fin 4 → F, sub_equiv_inductive D v → cross_pair_norm D w v < pair_sup D w v →
      key_bound D w δ (v ∘ Equiv.swap 0 1) = key_bound D w δ v ∧
      key_bound D w δ (v ∘ Equiv.swap 2 3) = key_bound D w δ v ∧ key_bound D w δ (swap_last_two v) = key_bound D w δ v)
    (hC : ∀ (v : Fin 4 → F) (τ : Equiv.Perm (Fin 4)), pair_sup D w (v ∘ τ) = pair_sup D w v ∧
      (exists_small_pair D w (v ∘ τ) ↔ exists_small_pair D w v) ∧ (sub_equiv_inductive D v → sub_equiv_inductive D (v ∘ τ)))
    (v : Fin 4 → F) (boolean_component_weight : sub_equiv_inductive D v) (hn : cross_pair_norm D w v < pair_sup D w v) (x : Fin 3) :
    sub_equiv_inductive D (v ∘ ![Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3] x) ∧
      cross_pair_norm D w (v ∘ ![Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3] x) <
        pair_sup D w (v ∘ ![Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3] x) ∧
      key_bound D w δ (v ∘ ![Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3] x) =
        key_bound D w δ v := by
  refine ⟨(hC v _).2.2 boolean_component_weight, ?_, ?_⟩
  · rw [(hC v _).1]
    refine lt_of_eq_of_lt ?_ hn
    unfold cross_pair_norm
    rw [pp_perm_compatibility, pp_perm_compatibility]
    fin_cases x
    · simp [Equiv.swap_apply_def, pp_symmetry_nonvanishing_determinant_and_permutation_symmetry_3 D w v 1 0]
    · simp [Equiv.swap_apply_def, pp_symmetry_nonvanishing_determinant_and_permutation_symmetry_3 D w v 3 2]
    · simp [Equiv.swap_apply_def, Equiv.Perm.mul_apply, max_comm]
  · obtain ⟨h1, h2, h3⟩ := hgen v boolean_component_weight hn
    fin_cases x
    · exact h1
    · exact h2
    · have hac : v ∘ (Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)) = swap_last_two v := by
        funext i
        fin_cases i <;> simp [swap_last_two, Equiv.swap_apply_def]
      show key_bound D w δ (v ∘ (Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4))) = key_bound D w δ v
      rw [hac]
      exact h3

theorem list_product_invariance {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hgen : ∀ v : Fin 4 → F, sub_equiv_inductive D v → cross_pair_norm D w v < pair_sup D w v →
      key_bound D w δ (v ∘ Equiv.swap 0 1) = key_bound D w δ v ∧
      key_bound D w δ (v ∘ Equiv.swap 2 3) = key_bound D w δ v ∧ key_bound D w δ (swap_last_two v) = key_bound D w δ v)
    (hC : ∀ (v : Fin 4 → F) (τ : Equiv.Perm (Fin 4)), pair_sup D w (v ∘ τ) = pair_sup D w v ∧
      (exists_small_pair D w (v ∘ τ) ↔ exists_small_pair D w v) ∧ (sub_equiv_inductive D v → sub_equiv_inductive D (v ∘ τ))) :
    ∀ (l : List (Fin 3)) (v : Fin 4 → F), sub_equiv_inductive D v → cross_pair_norm D w v < pair_sup D w v →
      key_bound D w δ (v ∘ (l.map ![Equiv.swap 0 1, Equiv.swap 2 3,
        Equiv.swap 0 2 * Equiv.swap 1 3]).prod) = key_bound D w δ v := by
  intro l
  induction l with
  | nil => intro v _ _; simp
  | cons x l ih =>
    intro v boolean_component_weight hn
    obtain ⟨hv', hn', hz'⟩ := single_generator_invariance D w δ hgen hC v boolean_component_weight hn x
    rw [List.map_cons, List.prod_cons, Equiv.Perm.coe_mul, ← Function.comp_assoc, ih _ hv' hn', hz']

theorem full_perm_invariance {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hB : ∀ v : Fin 4 → F, sub_equiv_inductive D v → ∀ i j : Fin 3, cross_pair_norm D w (good_tuple_drop i v) < pair_sup D w v →
      cross_pair_norm D w (good_tuple_drop j v) < pair_sup D w v → i = j)
    (hgen : ∀ v : Fin 4 → F, sub_equiv_inductive D v → cross_pair_norm D w v < pair_sup D w v →
      key_bound D w δ (v ∘ Equiv.swap 0 1) = key_bound D w δ v ∧
      key_bound D w δ (v ∘ Equiv.swap 2 3) = key_bound D w δ v ∧ key_bound D w δ (swap_last_two v) = key_bound D w δ v)
    (hC : ∀ (v : Fin 4 → F) (τ : Equiv.Perm (Fin 4)), pair_sup D w (v ∘ τ) = pair_sup D w v ∧
      (exists_small_pair D w (v ∘ τ) ↔ exists_small_pair D w v) ∧ (sub_equiv_inductive D v → sub_equiv_inductive D (v ∘ τ)))
    (v : Fin 4 → F) (boolean_component_weight : sub_equiv_inductive D v) (hn : cross_pair_norm D w v < pair_sup D w v) (π : Equiv.Perm (Fin 4))
    (hπ : cross_pair_norm D w (v ∘ π) < pair_sup D w v) : key_bound D w δ (v ∘ π) = key_bound D w δ v := by
  by_cases hP : (π 0 = 0 ∧ π 1 = 1 ∨ π 0 = 1 ∧ π 1 = 0) ∨ (π 0 = 2 ∧ π 1 = 3 ∨ π 0 = 3 ∧ π 1 = 2)
  · obtain ⟨l, -, hl⟩ := fin4_perm_decomposition_pairwise π hP
    rw [← hl]
    exact list_product_invariance D w δ hgen hC l v boolean_component_weight hn
  · exfalso
    obtain ⟨height_of_finite_family_nonneg, height_eq_one_when_in_ring, height_of_pair_u_one⟩ := relations_2 D w v
    have h0 : cross_pair_norm D w (good_tuple_drop 0 v) < pair_sup D w v := by rwa [height_of_finite_family_nonneg]
    have hnn : cross_pair_norm D w (v ∘ π) = max (pp D w v (π 0) (π 1)) (pp D w v (π 2) (π 3)) := by
      unfold cross_pair_norm
      rw [pp_perm_compatibility, pp_perm_compatibility]
    rcases fin4_perm_complement_classification π hP with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have h1 : cross_pair_norm D w (good_tuple_drop 1 v) < pair_sup D w v := by
        rwa [height_eq_one_when_in_ring, ← pp_swap_invariance_nonvanishing_determinant_and_permutation_symmetry D w v _ _ _ _ ha, ← pp_swap_invariance_nonvanishing_determinant_and_permutation_symmetry D w v _ _ _ _ hb, ← hnn]
      exact absurd (hB v boolean_component_weight 0 1 h0 h1) (by decide)
    · have h1 : cross_pair_norm D w (good_tuple_drop 1 v) < pair_sup D w v := by
        rwa [height_eq_one_when_in_ring, ← pp_swap_invariance_nonvanishing_determinant_and_permutation_symmetry D w v _ _ _ _ ha, ← pp_swap_invariance_nonvanishing_determinant_and_permutation_symmetry D w v _ _ _ _ hb,
          max_comm, ← hnn]
      exact absurd (hB v boolean_component_weight 0 1 h0 h1) (by decide)
    · have h2 : cross_pair_norm D w (good_tuple_drop 2 v) < pair_sup D w v := by
        rwa [height_of_pair_u_one, ← pp_swap_invariance_nonvanishing_determinant_and_permutation_symmetry D w v _ _ _ _ ha, ← pp_swap_invariance_nonvanishing_determinant_and_permutation_symmetry D w v _ _ _ _ hb, ← hnn]
      exact absurd (hB v boolean_component_weight 0 2 h0 h2) (by decide)
    · have h2 : cross_pair_norm D w (good_tuple_drop 2 v) < pair_sup D w v := by
        rwa [height_of_pair_u_one, ← pp_swap_invariance_nonvanishing_determinant_and_permutation_symmetry D w v _ _ _ _ ha, ← pp_swap_invariance_nonvanishing_determinant_and_permutation_symmetry D w v _ _ _ _ hb,
          max_comm, ← hnn]
      exact absurd (hB v boolean_component_weight 0 2 h0 h2) (by decide)

theorem perm_invariance_positive {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F)
    (hB : ∀ v : Fin 4 → F, sub_equiv_inductive D v → ∀ i j : Fin 3, cross_pair_norm D w (good_tuple_drop i v) < pair_sup D w v →
      cross_pair_norm D w (good_tuple_drop j v) < pair_sup D w v → i = j)
    (hgen : ∀ v : Fin 4 → F, sub_equiv_inductive D v → cross_pair_norm D w v < pair_sup D w v →
      key_bound D w δ (v ∘ Equiv.swap 0 1) = key_bound D w δ v ∧ key_bound D w δ (v ∘ Equiv.swap 2 3) = key_bound D w δ v ∧
      key_bound D w δ (swap_last_two v) = key_bound D w δ v)
    (hC : ∀ (v : Fin 4 → F) (τ : Equiv.Perm (Fin 4)), pair_sup D w (v ∘ τ) = pair_sup D w v ∧
      (exists_small_pair D w (v ∘ τ) ↔ exists_small_pair D w v) ∧ (sub_equiv_inductive D v → sub_equiv_inductive D (v ∘ τ)))
    (hu : sub_equiv_inductive D u) (σ : Equiv.Perm (Fin 4)) (hz : exists_small_pair D w u) (hz' : exists_small_pair D w (u ∘ σ)) :
    total_rank_sum D w δ (u ∘ σ) = total_rank_sum D w δ u := by
  rw [total_rank_sum, total_rank_sum, dif_pos hz', dif_pos hz]
  have hep : ∀ (a : Fin 4 → F) (i : Fin 3), pair_sup D w (good_tuple_drop i a) = pair_sup D w a :=
    fun a i => (hC a (Equiv.swap 1 i.succ)).1
  have boolean_component_weight : sub_equiv_inductive D (good_tuple_drop hz.choose u) := (hC u (Equiv.swap 1 hz.choose.succ)).2.2 hu
  have hn : cross_pair_norm D w (good_tuple_drop hz.choose u) < pair_sup D w (good_tuple_drop hz.choose u) := by
    rw [hep]
    exact hz.choose_spec
  have heq : good_tuple_drop hz'.choose (u ∘ σ) =
      good_tuple_drop hz.choose u ∘ (Equiv.swap 1 hz.choose.succ * σ * Equiv.swap 1 hz'.choose.succ) := by
    funext x
    simp [good_tuple_drop]
  rw [heq]
  refine full_perm_invariance D w δ hB hgen hC _ boolean_component_weight hn _ ?_
  rw [← heq, hep]
  exact lt_of_lt_of_eq hz'.choose_spec (hC u σ).1

theorem div_rule_nonvanishing_determinant_and_permutation_symmetry {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : derivative_ratio_valuation_dichotomy_main D (g / h) = derivative_ratio_valuation_dichotomy_main D g - derivative_ratio_valuation_dichotomy_main D h := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem inv_rule {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : derivative_ratio_valuation_dichotomy_main D g⁻¹ = - derivative_ratio_valuation_dichotomy_main D g := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp [derivative_ratio_valuation_dichotomy_main]
  · unfold derivative_ratio_valuation_dichotomy_main
    rw [Derivation.leibniz_inv, smul_eq_mul]
    field_simp

theorem antisymmetry_nonvanishing_determinant_and_permutation_symmetry_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) : delta_symbol_half D δ g h = - delta_symbol_half D δ h g := by
  unfold delta_symbol_half symbol
  rw [mul_comm h g]
  ring

theorem valuation_max_sum_eq {F : Type} [Field F] (w : Valuation F Γ) {a b : F} {e : Γ}
    (h : w (a + b) ≤ e) : max (w a) e = max (w b) e := by
  have key : ∀ x y : F, w (x + y) ≤ e → w x ≤ max (w y) e := by
    intro x y hxy
    calc w x = w ((x + y) + -y) := by rw [add_neg_cancel_right]
      _ ≤ max (w (x + y)) (w (-y)) := w.map_add _ _
      _ ≤ max (w y) e := by
        rw [Valuation.map_neg]; exact max_le (le_max_of_le_right hxy) (le_max_left _ _)
  have h' : w (b + a) ≤ e := by rwa [add_comm]
  exact le_antisymm (max_le (key a b h) (le_max_right _ _)) (max_le (key b a h') (le_max_right _ _))

theorem valuation_max_sub_eq {F : Type} [Field F] (w : Valuation F Γ) {a b : F} {e : Γ}
    (h : w (a - b) ≤ e) : max (w a) e = max (w b) e := by
  have := valuation_max_sum_eq w (a := a) (b := -b) (e := e) (by rwa [← sub_eq_add_neg])
  rwa [Valuation.map_neg] at this

theorem max_mul_cancel {x y e c : Γ} (hc : c ≠ 0)
    (h : max (c * x) (c * e) = max (c * y) (c * e)) : max x e = max y e := by
  rw [← mul_max, ← mul_max] at h
  exact mul_left_cancel₀ hc h

theorem max_monotone_threshold {x y e1 e : Γ} (h : max x e1 = max y e1) (he : e1 ≤ e) :
    max x e = max y e := by
  calc max x e = max (max x e1) e := by rw [max_assoc, max_eq_right he]
    _ = max (max y e1) e := by rw [h]
    _ = max y e := by rw [max_assoc, max_eq_right he]

theorem max_monotone_map {x y e : Γ} (f : Γ → Γ) (hf : Monotone f) (h : max x e = max y e) :
    max (f x) (f e) = max (f y) (f e) := by
  rw [← hf.map_max, ← hf.map_max, h]

theorem max_complex_expression_equality (T s e n J J' : Γ) (hn : n ≤ e) (hT : (s * e) ^ 14 ≤ T)
    (left_kernel_of_one_minus_eps : max J (max (s * e) n) = max J' (max (s * e) n)) :
    max (max ((e * n) ^ 7) T) (max ((s * e) ^ 6 * J ^ 8) (J ^ 14)) =
      max (max ((e * n) ^ 7) T) (max ((s * e) ^ 6 * J' ^ 8) (J' ^ 14)) := by
  set m := max (s * e) n with hm
  have m_plus_one_le_iter : m ^ 14 ≤ max ((e * n) ^ 7) T := by
    rcases le_total (s * e) n with h | h
    · rw [hm, max_eq_right h]
      have : n ^ 14 ≤ (e * n) ^ 7 := by
        rw [show n ^ 14 = (n * n) ^ 7 by rw [mul_pow, ← pow_add]]
        exact pow_le_pow_left' (mul_le_mul_left hn n) 7
      exact le_max_of_le_left this
    · rw [hm, max_eq_left h]; exact le_max_of_le_right hT
  have small : ∀ X : Γ, X ≤ m → max ((s * e) ^ 6 * X ^ 8) (X ^ 14) ≤ max ((e * n) ^ 7) T := by
    intro X hX
    have orthogonal_bracket_yields_scalar : s * e ≤ m := le_max_left _ _
    refine max_le (le_trans ?_ m_plus_one_le_iter) (le_trans (pow_le_pow_left' hX 14) m_plus_one_le_iter)
    calc (s * e) ^ 6 * X ^ 8 ≤ m ^ 6 * m ^ 8 :=
          mul_le_mul' (pow_le_pow_left' orthogonal_bracket_yields_scalar 6) (pow_le_pow_left' hX 8)
      _ = m ^ 14 := by rw [← pow_add]
  by_cases h_in_restrict_support : J ≤ m
  · by_cases j_le_m : J' ≤ m
    · rw [max_eq_left (small J h_in_restrict_support), max_eq_left (small J' j_le_m)]
    · exfalso
      rw [max_eq_right h_in_restrict_support, max_eq_left (le_of_lt (not_le.mp j_le_m))] at left_kernel_of_one_minus_eps
      exact j_le_m (le_of_eq left_kernel_of_one_minus_eps.symm)
  · have hlt := not_le.mp h_in_restrict_support
    rw [max_eq_left hlt.le] at left_kernel_of_one_minus_eps
    have : J' = J := by
      by_cases h' : J' ≤ m
      · rw [max_eq_right h'] at left_kernel_of_one_minus_eps; exact absurd left_kernel_of_one_minus_eps (ne_of_gt hlt)
      · rw [max_eq_left (not_le.mp h').le] at left_kernel_of_one_minus_eps; exact left_kernel_of_one_minus_eps.symm
    rw [this]

theorem derivation_valuation_bound_nonvanishing_determinant_and_permutation_symmetry_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ) (h2 : (2 : F) ≠ 0) {a b c d : F}
    {N : Γ} (hs : a + b + c + d = 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (norm_eq_a : w a ≤ N) (h_sc_reaches : w b ≤ N) (h_n_ne_zero : w c ≤ N) (h_det_nonzero : w d ≤ N) :
    w (b * delta_symbol_half D δ (b / d) (c / d) + a * delta_symbol_half D δ (a / d) (c / d)) ≤ N * w (derivative_ratio_valuation_dichotomy_main D (c / d)) := by
  have e0 : a = a / d * d := (div_mul_cancel₀ a hd).symm
  have e1 : b = b / d * d := (div_mul_cancel₀ b hd).symm
  have e2 : c = c / d * d := (div_mul_cancel₀ c hd).symm
  generalize a / d = residual_vector at e0 ⊢
  generalize b / d = parameter_y_at_least_one at e1 ⊢
  generalize c / d = r at e2 ⊢
  subst e0 e1 e2
  have hy0 : residual_vector ≠ 0 := left_ne_zero_of_mul ha
  have hy1 : parameter_y_at_least_one ≠ 0 := left_ne_zero_of_mul hb
  have hr : r ≠ 0 := left_ne_zero_of_mul hc
  have hsum : residual_vector + parameter_y_at_least_one + r = -1 := by
    have : (residual_vector + parameter_y_at_least_one + r + 1) * d = 0 := by linear_combination hs
    rcases mul_eq_zero.mp this with h | h
    · linear_combination h
    · exact absurd h hd
  have hD0 : D residual_vector + D parameter_y_at_least_one + D r = 0 := by
    have := congrArg D hsum
    simpa [map_add] using this
  have hD1 : D parameter_y_at_least_one = - D residual_vector - D r := by linear_combination hD0
  have fiber_product_construction : parameter_y_at_least_one * d * delta_symbol_half D δ parameter_y_at_least_one r + residual_vector * d * delta_symbol_half D δ residual_vector r =
      d * ((δ residual_vector + δ parameter_y_at_least_one + δ r) / 2) * derivative_ratio_valuation_dichotomy_main D r := by
    unfold delta_symbol_half symbol derivative_ratio_valuation_dichotomy_main
    rw [hD1]
    field_simp
    ring
  rw [fiber_product_construction]
  have h_delta_nonneg : δ 0 = 0 := by
    have := hap.mul 0 0
    simpa using this
  have hδ1 : w (δ 1) ≤ w 2 := by
    have := hap.mul 1 1
    simp only [mul_one, one_mul, map_one] at this
    rwa [show δ 1 - δ 1 - δ 1 = - δ 1 by ring, Valuation.map_neg] at this
  have h_triple_bound : w (δ (-1)) ≤ w 2 := by
    have := hap.add 1 (-1)
    simp only [add_neg_cancel, h_delta_nonneg, map_one, Valuation.map_neg, max_self, mul_one] at this
    have h' : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [h']
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ hδ1)
    rwa [Valuation.map_neg]
  set M' : Γ := max (max 1 (w residual_vector)) (max (w parameter_y_at_least_one) (w r)) with hM'
  have hE : w (δ residual_vector + δ parameter_y_at_least_one + δ r) ≤ w 2 * M' := by
    have eq : δ residual_vector + δ parameter_y_at_least_one + δ r = δ (-1) - (δ (residual_vector + parameter_y_at_least_one) - δ residual_vector - δ parameter_y_at_least_one)
        - (δ (residual_vector + parameter_y_at_least_one + r) - δ (residual_vector + parameter_y_at_least_one) - δ r) := by rw [hsum]; ring
    rw [eq]
    have a1 : w (δ (-1)) ≤ w 2 * M' :=
      le_trans h_triple_bound (le_mul_of_one_le_right' (le_trans (le_max_left _ _) (le_max_left _ _)))
    have a2 : w (δ (residual_vector + parameter_y_at_least_one) - δ residual_vector - δ parameter_y_at_least_one) ≤ w 2 * M' := by
      refine le_trans (hap.add residual_vector parameter_y_at_least_one) (mul_le_mul_right ?_ _)
      exact max_le (le_trans (le_max_right _ _) (le_max_left _ _))
        (le_trans (le_max_left _ _) (le_max_right _ _))
    have a3 : w (δ (residual_vector + parameter_y_at_least_one + r) - δ (residual_vector + parameter_y_at_least_one) - δ r) ≤ w 2 * M' := by
      refine le_trans (hap.add (residual_vector + parameter_y_at_least_one) r) (mul_le_mul_right ?_ _)
      refine max_le (le_trans (w.map_add _ _) (max_le ?_ ?_))
        (le_trans (le_max_right _ _) (le_max_right _ _))
      · exact le_trans (le_max_right _ _) (le_max_left _ _)
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
    exact le_trans (Valuation.map_sub _ _ _)
      (max_le (le_trans (Valuation.map_sub _ _ _) (max_le a1 a2)) a3)
  have exists_lift_with_decomposition : (0 : Γ) < w 2 := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff w).mpr h2
  have implies_euclidean_plane : w ((δ residual_vector + δ parameter_y_at_least_one + δ r) / 2) ≤ M' := by
    rw [Valuation.map_div, div_le_iff₀ exists_lift_with_decomposition, mul_comm]; exact hE
  have level_dvd_m : w d * M' ≤ N := by
    rw [hM', mul_max, mul_max, mul_max, mul_one]
    refine max_le (max_le h_det_nonzero ?_) (max_le ?_ ?_)
    · rw [← map_mul, mul_comm]; exact norm_eq_a
    · rw [← map_mul, mul_comm]; exact h_sc_reaches
    · rw [← map_mul, mul_comm]; exact h_n_ne_zero
  rw [map_mul, map_mul]
  exact mul_le_mul_left (le_trans (mul_le_mul_right implies_euclidean_plane _) level_dvd_m) _

theorem max_pow_seven (x y : Γ) : (max x y) ^ 7 = max (x ^ 7) (y ^ 7) :=
  (show Monotone (fun z : Γ => z ^ 7) from fun _ _ h => pow_le_pow_left' h 7).map_max

theorem max_chain_inequality (N a1 a2 w_coord_val h_contradiction log_growth_val two_pow_aI1_gamma1_le_two_pow_l linear_sum_le_q1 f_witness : Γ) (hN : 0 < N) (h1 : a1 < N)
    (h2 : a2 ≤ N) (ha : N * h_contradiction ≤ max (a1 * two_pow_aI1_gamma1_le_two_pow_l) (N * f_witness)) (hb : two_pow_aI1_gamma1_le_two_pow_l ≤ max w_coord_val h_contradiction)
    (hc : N * linear_sum_le_q1 ≤ max (N * w_coord_val) (a2 * two_pow_aI1_gamma1_le_two_pow_l)) (hd : N * log_growth_val ≤ max (a1 * linear_sum_le_q1) (a2 * f_witness)) :
    let n := max (N * a1 * w_coord_val ^ 7) (a2 * N * f_witness ^ 7)
    N * a2 * h_contradiction ^ 7 ≤ n ∧ a1 * a2 * two_pow_aI1_gamma1_le_two_pow_l ^ 7 ≤ n ∧ a1 * N * linear_sum_le_q1 ^ 7 ≤ n ∧ N * N * log_growth_val ^ 7 ≤ n := by
  intro n
  have n_le_iterate : 0 < N ^ 6 := pow_pos hN 6
  have pow_k_eq_16 : a1 ^ 6 < N ^ 6 := pow_lt_pow_left₀ h1 zero_le (by norm_num)
  have h_pos_anti : a2 ^ 6 ≤ N ^ 6 := pow_le_pow_left' h2 6
  have property_B_monotone_in_R : N ^ 6 * (N * a2 * h_contradiction ^ 7) ≤
      max (a1 ^ 6 * (a1 * a2 * two_pow_aI1_gamma1_le_two_pow_l ^ 7)) (N ^ 6 * (a2 * N * f_witness ^ 7)) := by
    calc N ^ 6 * (N * a2 * h_contradiction ^ 7) = a2 * (N * h_contradiction) ^ 7 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ a2 * (max (a1 * two_pow_aI1_gamma1_le_two_pow_l) (N * f_witness)) ^ 7 := mul_le_mul_right (pow_le_pow_left' ha 7) a2
      _ = max (a1 ^ 6 * (a1 * a2 * two_pow_aI1_gamma1_le_two_pow_l ^ 7)) (N ^ 6 * (a2 * N * f_witness ^ 7)) := by
          rw [max_pow_seven, mul_max]
          congr 1 <;> (simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
  have valuation_sub_le_valuation_derivation_core : N * (a1 * a2 * two_pow_aI1_gamma1_le_two_pow_l ^ 7) ≤ max (a2 * (N * a1 * w_coord_val ^ 7)) (a1 * (N * a2 * h_contradiction ^ 7)) := by
    calc N * (a1 * a2 * two_pow_aI1_gamma1_le_two_pow_l ^ 7) ≤ N * (a1 * a2 * (max w_coord_val h_contradiction) ^ 7) :=
          mul_le_mul_right (mul_le_mul_right (pow_le_pow_left' hb 7) _) _
      _ = max (a2 * (N * a1 * w_coord_val ^ 7)) (a1 * (N * a2 * h_contradiction ^ 7)) := by
          rw [max_pow_seven, mul_max, mul_max]
          congr 1 <;> ac_rfl
  have sc : N ^ 6 * (a1 * N * linear_sum_le_q1 ^ 7) ≤
      max (N ^ 6 * (N * a1 * w_coord_val ^ 7)) (a2 ^ 6 * (a1 * a2 * two_pow_aI1_gamma1_le_two_pow_l ^ 7)) := by
    calc N ^ 6 * (a1 * N * linear_sum_le_q1 ^ 7) = a1 * (N * linear_sum_le_q1) ^ 7 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ a1 * (max (N * w_coord_val) (a2 * two_pow_aI1_gamma1_le_two_pow_l)) ^ 7 := mul_le_mul_right (pow_le_pow_left' hc 7) a1
      _ = max (N ^ 6 * (N * a1 * w_coord_val ^ 7)) (a2 ^ 6 * (a1 * a2 * two_pow_aI1_gamma1_le_two_pow_l ^ 7)) := by
          rw [max_pow_seven, mul_max]
          congr 1 <;> (simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
  have sd : N ^ 6 * (N * N * log_growth_val ^ 7) ≤
      max (a1 ^ 6 * (a1 * N * linear_sum_le_q1 ^ 7)) (a2 ^ 6 * (a2 * N * f_witness ^ 7)) := by
    calc N ^ 6 * (N * N * log_growth_val ^ 7) = N * (N * log_growth_val) ^ 7 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ N * (max (a1 * linear_sum_le_q1) (a2 * f_witness)) ^ 7 := mul_le_mul_right (pow_le_pow_left' hd 7) N
      _ = max (a1 ^ 6 * (a1 * N * linear_sum_le_q1 ^ 7)) (a2 ^ 6 * (a2 * N * f_witness ^ 7)) := by
          rw [max_pow_seven, mul_max]
          congr 1 <;> (simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
  have hn1 : N * a1 * w_coord_val ^ 7 ≤ n := le_max_left _ _
  have hn2 : a2 * N * f_witness ^ 7 ≤ n := le_max_right _ _
  have hX : max (N * a2 * h_contradiction ^ 7) (a1 * a2 * two_pow_aI1_gamma1_le_two_pow_l ^ 7) ≤ n := by
    by_contra hc'
    have hlt := not_le.mp hc'
    have hpos : 0 < max (N * a2 * h_contradiction ^ 7) (a1 * a2 * two_pow_aI1_gamma1_le_two_pow_l ^ 7) := lt_of_le_of_lt zero_le hlt
    rcases le_total (a1 * a2 * two_pow_aI1_gamma1_le_two_pow_l ^ 7) (N * a2 * h_contradiction ^ 7) with h | h
    · rw [max_eq_left h] at hlt hpos
      have e1 : a1 ^ 6 * (a1 * a2 * two_pow_aI1_gamma1_le_two_pow_l ^ 7) < N ^ 6 * (N * a2 * h_contradiction ^ 7) :=
        lt_of_le_of_lt (mul_le_mul_right h _) (mul_lt_mul_of_pos_right pow_k_eq_16 hpos)
      have e2 : N ^ 6 * (a2 * N * f_witness ^ 7) < N ^ 6 * (N * a2 * h_contradiction ^ 7) :=
        mul_lt_mul_of_pos_left (lt_of_le_of_lt hn2 hlt) n_le_iterate
      exact absurd property_B_monotone_in_R (not_le.mpr (max_lt e1 e2))
    · rw [max_eq_right h] at hlt hpos
      have e1 : a2 * (N * a1 * w_coord_val ^ 7) < N * (a1 * a2 * two_pow_aI1_gamma1_le_two_pow_l ^ 7) :=
        lt_of_le_of_lt (mul_le_mul' h2 hn1) (mul_lt_mul_of_pos_left hlt hN)
      have e2 : a1 * (N * a2 * h_contradiction ^ 7) < N * (a1 * a2 * two_pow_aI1_gamma1_le_two_pow_l ^ 7) :=
        lt_of_le_of_lt (mul_le_mul_right h _) (mul_lt_mul_of_pos_right h1 hpos)
      exact absurd valuation_sub_le_valuation_derivation_core (not_le.mpr (max_lt e1 e2))
  have quadratic_relation_eq := le_trans (le_max_left _ _) hX
  have iterated_growth_bound := le_trans (le_max_right _ _) hX
  have iterate_bound_2 : a1 * N * linear_sum_le_q1 ^ 7 ≤ n := by
    refine not_lt.mp fun h => absurd sc (not_le.mpr (max_lt ?_ ?_))
    · exact lt_of_le_of_lt (mul_le_mul_right hn1 _) (mul_lt_mul_of_pos_left h n_le_iterate)
    · exact lt_of_le_of_lt (mul_le_mul' h_pos_anti iterated_growth_bound) (mul_lt_mul_of_pos_left h n_le_iterate)
  have term_tjhvdf : N * N * log_growth_val ^ 7 ≤ n := by
    refine not_lt.mp fun h => absurd sd (not_le.mpr (max_lt ?_ ?_))
    · exact lt_of_le_of_lt (mul_le_mul' pow_k_eq_16.le iterate_bound_2) (mul_lt_mul_of_pos_left h n_le_iterate)
    · exact lt_of_le_of_lt (mul_le_mul' h_pos_anti hn2) (mul_lt_mul_of_pos_left h n_le_iterate)
  exact ⟨quadratic_relation_eq, iterated_growth_bound, iterate_bound_2, term_tjhvdf⟩

theorem perm_invariant_nonvanishing_determinant_and_permutation_symmetry_2 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : norm_sup w (u ∘ σ) = norm_sup w u := by
  unfold norm_sup
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem upper_bound_2 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) :
    w (u i) ≤ norm_sup w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)

theorem attained {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ∃ i, w (u i) = norm_sup w u := by
  obtain ⟨i, -, h⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  exact ⟨i, h.symm⟩

theorem pp_formula {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    pp D w u i j = w (u i) * w (u j) * w (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ^ 7 / norm_sup w u ^ 2 := by
  unfold pp; rw [map_mul, map_mul, map_pow]

theorem symmetric_valuation_nonvanishing_determinant_and_permutation_symmetry {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (g h : F) : w (derivative_ratio_valuation_dichotomy_main D (h / g)) = w (derivative_ratio_valuation_dichotomy_main D (g / h)) := by
  rw [← inv_div g h, inv_rule, Valuation.map_neg]

theorem pp_symmetric_nonvanishing_determinant_and_permutation_symmetry {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) : pp D w u j i = pp D w u i j := by
  rw [pp_formula, pp_formula, symmetric_valuation_nonvanishing_determinant_and_permutation_symmetry D w (u i) (u j), mul_comm (w (u j))]

theorem pp_diagonal_zero_nonvanishing_determinant_and_permutation_symmetry_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (kernel_nonzero_3 : ∀ i, u i ≠ 0) (i : Fin 4) : pp D w u i i = 0 := by
  rw [pp_formula, div_self (kernel_nonzero_3 i)]
  simp [derivative_ratio_valuation_dichotomy_main]

theorem pp_le {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) : pp D w u i j ≤ pair_sup D w u :=
  Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))

theorem valuation_sum_four_le_max {F : Type} [Field F] (w : Valuation F Γ) {x y z t : F}
    (h : x + y + z + t = 0) : w x ≤ max (w y) (max (w z) (w t)) := by
  have : x = -(y + (z + t)) := by linear_combination h
  rw [this, Valuation.map_neg]
  exact le_trans (w.map_add _ _) (max_le_max le_rfl (w.map_add _ _))

theorem valuation_sum_four_strict_lt_contradiction {F : Type} [Field F] (w : Valuation F Γ) {a b c d : F}
    (hs : a + b + c + d = 0) (hb : w b < w a) (hc : w c < w a) (hd : w d < w a) : False :=
  absurd (valuation_sum_four_le_max w hs) (not_le.mpr (max_lt hb (max_lt hc hd)))

theorem valuation_sum_lt_implies_eq_nonvanishing_determinant_and_permutation_symmetry {F : Type} [Field F] (w : Valuation F Γ) {a b : F}
    (h : w (a + b) < w a) : w a = w b := by
  by_contra kernel_nonzero_3
  rcases lt_or_gt_of_ne kernel_nonzero_3 with h' | h'
  · rw [Valuation.map_add_eq_of_lt_right w h'] at h
    exact absurd h (not_lt.mpr h'.le)
  · rw [Valuation.map_add_eq_of_lt_left w h'] at h
    exact lt_irrefl _ h

theorem valuation_sum_ge_max {F : Type} [Field F] (w : Valuation F Γ) {a b : F}
    (h : w b ≤ w (a + b)) : max (w a) (w b) ≤ w (a + b) := by
  refine max_le ?_ h
  by_contra h'
  have hlt := not_le.mp h'
  have := valuation_sum_lt_implies_eq_nonvanishing_determinant_and_permutation_symmetry w hlt
  rw [this] at hlt
  exact absurd h (not_le.mpr hlt)

theorem derivation_scaled_sum_zero {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hs : u 0 + u 1 + u 2 + u 3 = 0) (kernel_nonzero_3 : ∀ i, u i ≠ 0) (b : Fin 4) :
    u 0 * derivative_ratio_valuation_dichotomy_main D (u 0 / u b) + u 1 * derivative_ratio_valuation_dichotomy_main D (u 1 / u b) + u 2 * derivative_ratio_valuation_dichotomy_main D (u 2 / u b) +
      u 3 * derivative_ratio_valuation_dichotomy_main D (u 3 / u b) = 0 := by
  have hDs : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    have := congrArg D hs; simpa [map_add] using this
  have key : ∀ i, u i * derivative_ratio_valuation_dichotomy_main D (u i / u b) = D (u i) - u i * (D (u b) / u b) := by
    intro i
    rw [div_rule_nonvanishing_determinant_and_permutation_symmetry D (kernel_nonzero_3 i) (kernel_nonzero_3 b)]
    unfold derivative_ratio_valuation_dichotomy_main
    rw [mul_sub, mul_div_cancel₀ _ (kernel_nonzero_3 i)]
  rw [key, key, key, key]
  linear_combination hDs - (D (u b) / u b) * hs

theorem valuation_config_contradiction {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (boolean_component_weight : sub_equiv_inductive D v) (hn : cross_pair_norm D w v < pair_sup D w v)
    (h0 : w (v 0) = norm_sup w v) (h3 : w (v 3) = norm_sup w v) (h1 : w (v 1) < norm_sup w v)
    (h2 : w (v 2) < norm_sup w v) : False := by
  have kernel_nonzero_3 := boolean_component_weight.ne
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by
    have := boolean_component_weight.eq; rwa [Fin.sum_univ_four] at this
  set N := norm_sup w v with h_det_nonzero
  have hN : 0 < N := by rw [← h0]; exact zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (kernel_nonzero_3 0))
  have approx_zero_diophantine_approximation_main_3 : ∀ i, w (derivative_ratio_valuation_dichotomy_main D (v i / v i)) = 0 := by
    intro i; rw [div_self (kernel_nonzero_3 i)]; simp [derivative_ratio_valuation_dichotomy_main]
  have equiv_gamma_in_lie_algebra : ∀ i j, w (v i * derivative_ratio_valuation_dichotomy_main D (v i / v j)) = w (v i) * w (derivative_ratio_valuation_dichotomy_main D (v i / v j)) :=
    fun i j => map_mul _ _ _
  have ia : N * w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 2)) ≤
      max (w (v 1) * w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 2))) (N * w (derivative_ratio_valuation_dichotomy_main D (v 2 / v 3))) := by
    have := valuation_sum_four_le_max w (derivation_scaled_sum_zero D v hs kernel_nonzero_3 2)
    rw [equiv_gamma_in_lie_algebra, equiv_gamma_in_lie_algebra, equiv_gamma_in_lie_algebra, equiv_gamma_in_lie_algebra, approx_zero_diophantine_approximation_main_3, mul_zero, h0, h3, symmetric_valuation_nonvanishing_determinant_and_permutation_symmetry D w (v 2) (v 3),
      max_eq_right zero_le] at this
    exact this
  have ib : w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 2)) ≤ max (w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1))) (w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 2))) := by
    have e : derivative_ratio_valuation_dichotomy_main D (v 1 / v 2) = derivative_ratio_valuation_dichotomy_main D (v 1 / v 0) + derivative_ratio_valuation_dichotomy_main D (v 0 / v 2) := by
      rw [div_rule_nonvanishing_determinant_and_permutation_symmetry D (kernel_nonzero_3 1) (kernel_nonzero_3 2), div_rule_nonvanishing_determinant_and_permutation_symmetry D (kernel_nonzero_3 1) (kernel_nonzero_3 0),
        div_rule_nonvanishing_determinant_and_permutation_symmetry D (kernel_nonzero_3 0) (kernel_nonzero_3 2)]; ring
    rw [e, ← symmetric_valuation_nonvanishing_determinant_and_permutation_symmetry D w (v 0) (v 1)]
    exact w.map_add _ _
  have bounded_integrality_implies_subring : N * w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)) ≤
      max (N * w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1))) (w (v 2) * w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 2))) := by
    have hb1 := derivation_scaled_sum_zero D v hs kernel_nonzero_3 1
    have := valuation_sum_four_le_max w (x := v 3 * derivative_ratio_valuation_dichotomy_main D (v 3 / v 1)) (y := v 0 * derivative_ratio_valuation_dichotomy_main D (v 0 / v 1))
      (z := v 2 * derivative_ratio_valuation_dichotomy_main D (v 2 / v 1)) (t := v 1 * derivative_ratio_valuation_dichotomy_main D (v 1 / v 1)) (by linear_combination hb1)
    rw [equiv_gamma_in_lie_algebra, equiv_gamma_in_lie_algebra, equiv_gamma_in_lie_algebra, equiv_gamma_in_lie_algebra, approx_zero_diophantine_approximation_main_3, mul_zero, h0, h3, symmetric_valuation_nonvanishing_determinant_and_permutation_symmetry D w (v 1) (v 3),
      symmetric_valuation_nonvanishing_determinant_and_permutation_symmetry D w (v 1) (v 2), max_eq_left zero_le] at this
    exact this
  have id : N * w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 3)) ≤
      max (w (v 1) * w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3))) (w (v 2) * w (derivative_ratio_valuation_dichotomy_main D (v 2 / v 3))) := by
    have := valuation_sum_four_le_max w (derivation_scaled_sum_zero D v hs kernel_nonzero_3 3)
    rw [equiv_gamma_in_lie_algebra, equiv_gamma_in_lie_algebra, equiv_gamma_in_lie_algebra, equiv_gamma_in_lie_algebra, approx_zero_diophantine_approximation_main_3, mul_zero, h0, max_eq_left zero_le] at this
    exact this
  obtain ⟨quadratic_relation_eq, iterated_growth_bound, iterate_bound_2, term_tjhvdf⟩ := max_chain_inequality N (w (v 1)) (w (v 2)) _ _ _ _ _ _ hN h1 h2.le
    ia ib bounded_integrality_implies_subring id
  have hnn : cross_pair_norm D w v = max (N * w (v 1) * w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1)) ^ 7 / N ^ 2)
      (w (v 2) * N * w (derivative_ratio_valuation_dichotomy_main D (v 2 / v 3)) ^ 7 / N ^ 2) := by
    unfold cross_pair_norm; rw [pp_formula, pp_formula, h0, h3]
  have hN2 : (0 : Γ) < N ^ 2 := pow_pos hN 2
  have key : ∀ Q : Γ, Q ≤ max (N * w (v 1) * w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1)) ^ 7)
      (w (v 2) * N * w (derivative_ratio_valuation_dichotomy_main D (v 2 / v 3)) ^ 7) → Q / N ^ 2 ≤ cross_pair_norm D w v := by
    intro Q hQ
    rw [hnn]
    rcases le_max_iff.mp hQ with h | h
    · exact le_max_of_le_left ((div_le_div_iff_of_pos_right hN2).mpr h)
    · exact le_max_of_le_right ((div_le_div_iff_of_pos_right hN2).mpr h)
  have p_inverse_properties : pp D w v 0 1 ≤ cross_pair_norm D w v := le_max_left _ _
  have h_pp_eq_e2 : pp D w v 2 3 ≤ cross_pair_norm D w v := le_max_right _ _
  have h_pp_nonneg_2 : pp D w v 0 2 ≤ cross_pair_norm D w v := by rw [pp_formula, h0]; exact key _ quadratic_relation_eq
  have intersection_preserves_invariants : pp D w v 1 2 ≤ cross_pair_norm D w v := by rw [pp_formula]; exact key _ iterated_growth_bound
  have h_pp_nonneg : pp D w v 1 3 ≤ cross_pair_norm D w v := by rw [pp_formula, h3]; exact key _ iterate_bound_2
  have linear_relation : pp D w v 0 3 ≤ cross_pair_norm D w v := by rw [pp_formula, h0, h3]; exact key _ term_tjhvdf
  have cross_term_matrix : ∀ i j, pp D w v i j ≤ cross_pair_norm D w v → pp D w v j i ≤ cross_pair_norm D w v := by
    intro i j h; rw [pp_symmetric_nonvanishing_determinant_and_permutation_symmetry]; exact h
  have dg : ∀ i, pp D w v i i ≤ cross_pair_norm D w v := by
    intro i; rw [pp_diagonal_zero_nonvanishing_determinant_and_permutation_symmetry_3 D w v kernel_nonzero_3]; exact zero_le
  have h_pp_le_admissible : ∀ i j, pp D w v i j ≤ cross_pair_norm D w v := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first
      | exact dg _ | exact p_inverse_properties | exact h_pp_nonneg_2 | exact linear_relation | exact intersection_preserves_invariants | exact h_pp_nonneg | exact h_pp_eq_e2
      | exact cross_term_matrix _ _ p_inverse_properties | exact cross_term_matrix _ _ h_pp_nonneg_2 | exact cross_term_matrix _ _ linear_relation | exact cross_term_matrix _ _ intersection_preserves_invariants
      | exact cross_term_matrix _ _ h_pp_nonneg | exact cross_term_matrix _ _ h_pp_eq_e2
  have hep : pair_sup D w v ≤ cross_pair_norm D w v := Finset.sup_le fun c _ => h_pp_le_admissible c.1 c.2
  exact absurd hn (not_lt.mpr hep)

theorem gamma_fraction_rearrangement (x y p q o N : Γ) (hN : N ≠ 0) :
    x * y * (p * q) * o ^ 7 / N ^ 4 = (x * y / N ^ 2) * (p * q * o ^ 7 / N ^ 2) := by
  rw [div_mul_div_comm, div_eq_div_iff (pow_ne_zero _ hN)
    (mul_ne_zero (pow_ne_zero _ hN) (pow_ne_zero _ hN))]
  simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem gamma_fraction_bound_xy (x y p q o N : Γ) (hN : 0 < N) (hx : x ≤ N) (hy : y ≤ N) :
    x * y * (p * q) * o ^ 7 / N ^ 4 ≤ p * q * o ^ 7 / N ^ 2 := by
  rw [gamma_fraction_rearrangement x y p q o N hN.ne']
  refine mul_le_of_le_one_left' ((div_le_one₀ (pow_pos hN 2)).mpr ?_)
  rw [sq]; exact mul_le_mul' hx hy

theorem gamma_fraction_bound_y_only (x y p q o N : Γ) (hN : 0 < N) (hy : y ≤ N) :
    x * y * (p * q) * o ^ 7 / N ^ 4 ≤ x / N * (p * q * o ^ 7 / N ^ 2) := by
  rw [gamma_fraction_rearrangement x y p q o N hN.ne']
  refine mul_le_mul_left ?_ _
  rw [sq, ← div_mul_div_comm]
  exact mul_le_of_le_one_right' ((div_le_one₀ hN).mpr hy)

theorem formula_nonvanishing_determinant_and_permutation_symmetry {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) :
    product_weight D w δ u = w (∏ i, u i) * w (delta_symbol_half D δ (u 1 / u 3) (u 2 / u 3)) ^ 7 / norm_sup w u ^ 4 := by
  unfold product_weight; rw [map_mul, map_pow]

theorem prod_invariant_under_perm {F : Type} [Field F] (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    ∏ i, (u ∘ σ) i = ∏ i, u i := Equiv.prod_comp σ u

theorem pp_permutation_equivariance_nonvanishing_determinant_and_permutation_symmetry_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp; rw [perm_invariant_nonvanishing_determinant_and_permutation_symmetry_2]; rfl

theorem monotone_max_le (f : Γ → Γ) (hf : Monotone f) {a b c : Γ} (ha : f a ≤ c) (hb : f b ≤ c) :
    f (max a b) ≤ c := by
  rw [hf.map_max]; exact max_le ha hb

theorem as_perm_composition {F : Type} (u : Fin 4 → F) :
    swap_last_two u = u ∘ ((Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4))) := by
  funext i; fin_cases i <;> rfl

theorem swap01_composition {F : Type} (u : Fin 4 → F) :
    swap_last_two (u ∘ Equiv.swap 0 1) =
      u ∘ ((Equiv.swap 0 1 * (Equiv.swap 0 2 * Equiv.swap 1 3) : Equiv.Perm (Fin 4))) := by
  funext i; fin_cases i <;> rfl

theorem swap_invariance_eq_val_equal {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F) (boolean_component_weight : sub_equiv_inductive D v)
    (hap : approximation_sequence 2 w δ) (h2 : (2 : F) ≠ 0) (hn : cross_pair_norm D w v < pair_sup D w v)
    (hN : ¬ witt_congruence_pair D w v) (hN' : ¬ witt_congruence_pair D w (v ∘ Equiv.swap 0 1)) (h0 : w (v 0) = norm_sup w v)
    (hD : ∀ a b c : F, a ≠ 0 → b ≠ 0 → c ≠ 0 →
      w (delta_symbol_half D δ (a / c) (b / c) - delta_symbol_half D δ (b / a) (c / a)) ≤
        max (w (derivative_ratio_valuation_dichotomy_main D (a / b))) (max (w (derivative_ratio_valuation_dichotomy_main D (b / c))) (w (derivative_ratio_valuation_dichotomy_main D (c / a))))) :
    max (case_bound D w δ (v ∘ Equiv.swap 0 1)) (max (min_pair_ratio w v * pair_sup D w v) (cross_pair_norm D w v)) =
      max (case_bound D w δ v) (max (min_pair_ratio w v * pair_sup D w v) (cross_pair_norm D w v)) := by
  have kernel_nonzero_3 := boolean_component_weight.ne
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by
    have := boolean_component_weight.eq; rwa [Fin.sum_univ_four] at this
  set N := norm_sup w v with h_det_nonzero
  have valuation_bound_submodule_2 : 0 < N := by
    rw [← h0]; exact zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (kernel_nonzero_3 0))
  have hle : ∀ i, w (v i) ≤ N := fun i => upper_bound_2 w v i
  set P := w (∏ i, v i) with h_divides
  have hP : P = w (v 0) * w (v 1) * w (v 2) * w (v 3) := by
    rw [h_divides, Fin.prod_univ_four, map_mul, map_mul, map_mul]
  set m := max (min_pair_ratio w v * pair_sup D w v) (cross_pair_norm D w v) with hm
  have hf : Monotone (fun x : Γ => P * x ^ 7 / N ^ 4) := fun x y h =>
    (div_le_div_iff_of_pos_right (pow_pos valuation_bound_submodule_2 4)).mpr (mul_le_mul_right (pow_le_pow_left' h 7) P)
  have index_bound : case_bound D w δ v = P * w (delta_symbol_half D δ (v 1 / v 3) (v 2 / v 3)) ^ 7 / N ^ 4 := by
    unfold case_bound; rw [if_neg hN, if_pos h0, formula_nonvanishing_determinant_and_permutation_symmetry]
  have h_m_eq : cross_pair_norm D w v ≤ m := le_max_right _ _
  have hpp : ∀ i j, pp D w v i j = w (v i) * w (v j) * w (derivative_ratio_valuation_dichotomy_main D (v i / v j)) ^ 7 / N ^ 2 :=
    fun i j => pp_formula D w v i j
  by_cases h1 : w (v 1) = N
  · have hjs : case_bound D w δ (v ∘ Equiv.swap 0 1) =
        P * w (delta_symbol_half D δ (v 0 / v 3) (v 2 / v 3)) ^ 7 / N ^ 4 := by
      unfold case_bound
      rw [if_neg hN', if_pos (by rw [perm_invariant_nonvanishing_determinant_and_permutation_symmetry_2]; exact h1), formula_nonvanishing_determinant_and_permutation_symmetry,
        prod_invariant_under_perm, perm_invariant_nonvanishing_determinant_and_permutation_symmetry_2]
      rfl
    have k := derivation_valuation_bound_nonvanishing_determinant_and_permutation_symmetry_2 D w δ hap h2 (a := v 0) (b := v 1) (c := v 2) (d := v 3) (N := N)
      hs (kernel_nonzero_3 0) (kernel_nonzero_3 1) (kernel_nonzero_3 2) (kernel_nonzero_3 3) (hle 0) (hle 1) (hle 2) (hle 3)
    have e1 := valuation_max_sum_eq w k
    rw [map_mul, map_mul, h1, h0] at e1
    have ratio_bilinear_derivation_difference := max_monotone_map _ hf (max_mul_cancel valuation_bound_submodule_2.ne' e1)
    have hb : P * w (derivative_ratio_valuation_dichotomy_main D (v 2 / v 3)) ^ 7 / N ^ 4 ≤ m := by
      have hPa : P = w (v 0) * w (v 1) * (w (v 2) * w (v 3)) := by rw [hP]; ac_rfl
      rw [hPa]
      refine le_trans (gamma_fraction_bound_xy _ _ _ _ _ _ valuation_bound_submodule_2 (hle 0) (hle 1)) (le_trans ?_ h_m_eq)
      rw [← hpp]; unfold cross_pair_norm; exact le_max_right _ _
    rw [hjs, index_bound]
    exact (max_monotone_threshold ratio_bilinear_derivation_difference hb).symm
  · have h_coeff_eq_9 : w (v 1) < N := lt_of_le_of_ne (hle 1) h1
    have hjs : case_bound D w δ (v ∘ Equiv.swap 0 1) =
        P * w (delta_symbol_half D δ (v 3 / v 0) (v 1 / v 0)) ^ 7 / N ^ 4 := by
      unfold case_bound
      rw [if_neg hN', if_neg (by rw [perm_invariant_nonvanishing_determinant_and_permutation_symmetry_2]; exact h1), swap01_composition,
        formula_nonvanishing_determinant_and_permutation_symmetry, prod_invariant_under_perm, perm_invariant_nonvanishing_determinant_and_permutation_symmetry_2]
      rfl
    by_cases h2' : w (v 2) = N
    · have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio w v = 1 := by
        unfold min_pair_ratio
        rw [← h_det_nonzero, show max (w (v 0)) (w (v 1)) = N by rw [h0]; exact max_eq_left (hle 1),
          show max (w (v 2)) (w (v 3)) = N by rw [h2']; exact max_eq_left (hle 3), min_self,
          div_self valuation_bound_submodule_2.ne']
      have h_poly_range_bound_4 : pair_sup D w v ≤ m := by rw [hm, eval2_homogeneous_scaling_compatible_embedding_lifting, one_mul]; exact le_max_left _ _
      have k := derivation_valuation_bound_nonvanishing_determinant_and_permutation_symmetry_2 D w δ hap h2 (a := v 2) (b := v 0) (c := v 1) (d := v 3) (N := N)
        (by linear_combination hs) (kernel_nonzero_3 2) (kernel_nonzero_3 0) (kernel_nonzero_3 1) (kernel_nonzero_3 3) (hle 2) (hle 0) (hle 1) (hle 3)
      rw [antisymmetry_nonvanishing_determinant_and_permutation_symmetry_3 D δ (v 2 / v 3) (v 1 / v 3)] at k
      have e1 := valuation_max_sum_eq w k
      rw [map_mul, map_mul, Valuation.map_neg, h0, h2'] at e1
      have eA := max_mul_cancel valuation_bound_submodule_2.ne' e1
      have generator_difference := hD (v 0) (v 1) (v 3) (kernel_nonzero_3 0) (kernel_nonzero_3 1) (kernel_nonzero_3 3)
      rw [antisymmetry_nonvanishing_determinant_and_permutation_symmetry_3 D δ (v 1 / v 0) (v 3 / v 0)] at generator_difference
      have eB := valuation_max_sub_eq w generator_difference
      rw [Valuation.map_neg] at eB
      have inverse_twelve_k_sq := (max_monotone_threshold eA (le_max_left _ (max (w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1)))
        (max (w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3))) (w (derivative_ratio_valuation_dichotomy_main D (v 3 / v 0))))))).symm.trans
        (max_monotone_threshold eB (le_max_right (w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3))) _))
      have ratio_bilinear_derivation_difference := max_monotone_map _ hf inverse_twelve_k_sq
      have matrix_offdiag_left : P * w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)) ^ 7 / N ^ 4 ≤ m := by
        have hPa : P = w (v 0) * w (v 2) * (w (v 1) * w (v 3)) := by rw [hP]; ac_rfl
        rw [hPa]
        refine le_trans (gamma_fraction_bound_xy _ _ _ _ _ _ valuation_bound_submodule_2 (hle 0) (hle 2)) (le_trans ?_ h_poly_range_bound_4)
        rw [← hpp]; exact pp_le D w v 1 3
      have constant_six_twentyfifths : P * w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1)) ^ 7 / N ^ 4 ≤ m := by
        have hPa : P = w (v 2) * w (v 3) * (w (v 0) * w (v 1)) := by rw [hP]; ac_rfl
        rw [hPa]
        refine le_trans (gamma_fraction_bound_xy _ _ _ _ _ _ valuation_bound_submodule_2 (hle 2) (hle 3)) (le_trans ?_ h_poly_range_bound_4)
        rw [← hpp]; exact pp_le D w v 0 1
      have h_power_bound_3 : P * w (derivative_ratio_valuation_dichotomy_main D (v 3 / v 0)) ^ 7 / N ^ 4 ≤ m := by
        have hPa : P = w (v 1) * w (v 2) * (w (v 3) * w (v 0)) := by rw [hP]; ac_rfl
        rw [hPa]
        refine le_trans (gamma_fraction_bound_xy _ _ _ _ _ _ valuation_bound_submodule_2 (hle 1) (hle 2)) (le_trans ?_ h_poly_range_bound_4)
        rw [← hpp]; exact pp_le D w v 3 0
      have hb := monotone_max_le _ hf matrix_offdiag_left (monotone_max_le _ hf constant_six_twentyfifths (monotone_max_le _ hf matrix_offdiag_left h_power_bound_3))
      rw [hjs, index_bound]
      exact (max_monotone_threshold ratio_bilinear_derivation_difference hb).symm
    · have t_sq_le_iterate_113 : w (v 2) < N := lt_of_le_of_ne (hle 2) h2'
      have h3 : w (v 3) = N := by
        by_contra h3
        exact valuation_sum_four_strict_lt_contradiction w hs (by rw [h0]; exact h_coeff_eq_9) (by rw [h0]; exact t_sq_le_iterate_113)
          (by rw [h0]; exact lt_of_le_of_ne (hle 3) h3)
      exact (valuation_config_contradiction D w v boolean_component_weight hn h0 h3 h_coeff_eq_9 t_sq_le_iterate_113).elim

theorem swap_invariance_lt_val {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F) (boolean_component_weight : sub_equiv_inductive D v)
    (hN : ¬ witt_congruence_pair D w v) (hN' : ¬ witt_congruence_pair D w (v ∘ Equiv.swap 0 1)) (h0 : w (v 0) < norm_sup w v)
    (h1 : w (v 1) < norm_sup w v)
    (hD : ∀ a b c : F, a ≠ 0 → b ≠ 0 → c ≠ 0 →
      w (delta_symbol_half D δ (a / c) (b / c) - delta_symbol_half D δ (b / a) (c / a)) ≤
        max (w (derivative_ratio_valuation_dichotomy_main D (a / b))) (max (w (derivative_ratio_valuation_dichotomy_main D (b / c))) (w (derivative_ratio_valuation_dichotomy_main D (c / a))))) :
    max (case_bound D w δ (v ∘ Equiv.swap 0 1)) (max (min_pair_ratio w v * pair_sup D w v) (cross_pair_norm D w v)) =
      max (case_bound D w δ v) (max (min_pair_ratio w v * pair_sup D w v) (cross_pair_norm D w v)) := by
  have kernel_nonzero_3 := boolean_component_weight.ne
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by
    have := boolean_component_weight.eq; rwa [Fin.sum_univ_four] at this
  set N := norm_sup w v with h_det_nonzero
  have valuation_bound_submodule_2 : 0 < N := lt_of_le_of_lt zero_le (lt_of_le_of_lt' h0.le
    (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (kernel_nonzero_3 0))))
  have hle : ∀ i, w (v i) ≤ N := fun i => upper_bound_2 w v i
  have h23 : w (v 2) = N ∧ w (v 3) = N := by
    obtain ⟨i, hi⟩ := attained w v
    fin_cases i
    · exact absurd hi (ne_of_lt h0)
    · exact absurd hi (ne_of_lt h1)
    · have hi' : w (v 2) = N := hi
      refine ⟨hi', ?_⟩
      by_contra h3
      exact valuation_sum_four_strict_lt_contradiction w (a := v 2) (b := v 0) (c := v 1) (d := v 3)
        (by linear_combination hs) (by rw [hi']; exact h0) (by rw [hi']; exact h1)
        (by rw [hi']; exact lt_of_le_of_ne (hle 3) h3)
    · have hi' : w (v 3) = N := hi
      refine ⟨?_, hi'⟩
      by_contra h2
      exact valuation_sum_four_strict_lt_contradiction w (a := v 3) (b := v 0) (c := v 1) (d := v 2)
        (by linear_combination hs) (by rw [hi']; exact h0) (by rw [hi']; exact h1)
        (by rw [hi']; exact lt_of_le_of_ne (hle 2) h2)
  obtain ⟨h2, h3⟩ := h23
  set P := w (∏ i, v i) with h_divides
  have hP : P = w (v 0) * w (v 1) * w (v 2) * w (v 3) := by
    rw [h_divides, Fin.prod_univ_four, map_mul, map_mul, map_mul]
  set m := max (min_pair_ratio w v * pair_sup D w v) (cross_pair_norm D w v) with hm
  have hf : Monotone (fun x : Γ => P * x ^ 7 / N ^ 4) := fun x y h =>
    (div_le_div_iff_of_pos_right (pow_pos valuation_bound_submodule_2 4)).mpr (mul_le_mul_right (pow_le_pow_left' h 7) P)
  have hpp : ∀ i j, pp D w v i j = w (v i) * w (v j) * w (derivative_ratio_valuation_dichotomy_main D (v i / v j)) ^ 7 / N ^ 2 :=
    fun i j => pp_formula D w v i j
  have index_bound : case_bound D w δ v = P * w (delta_symbol_half D δ (v 3 / v 1) (v 0 / v 1)) ^ 7 / N ^ 4 := by
    unfold case_bound
    rw [if_neg hN, if_neg h0.ne, as_perm_composition, formula_nonvanishing_determinant_and_permutation_symmetry, prod_invariant_under_perm,
      perm_invariant_nonvanishing_determinant_and_permutation_symmetry_2]
    rfl
  have hjs : case_bound D w δ (v ∘ Equiv.swap 0 1) =
      P * w (delta_symbol_half D δ (v 3 / v 0) (v 1 / v 0)) ^ 7 / N ^ 4 := by
    unfold case_bound
    rw [if_neg hN', if_neg (by rw [perm_invariant_nonvanishing_determinant_and_permutation_symmetry_2]; exact h1.ne), swap01_composition,
      formula_nonvanishing_determinant_and_permutation_symmetry, prod_invariant_under_perm, perm_invariant_nonvanishing_determinant_and_permutation_symmetry_2]
    rfl
  have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio w v = max (w (v 0)) (w (v 1)) / N := by
    unfold min_pair_ratio
    rw [← h_det_nonzero, show max (w (v 2)) (w (v 3)) = N by rw [h2, h3, max_self],
      min_eq_left (max_le (hle 0) (hle 1))]
  have d1 := hD (v 3) (v 0) (v 1) (kernel_nonzero_3 3) (kernel_nonzero_3 0) (kernel_nonzero_3 1)
  have d2 := hD (v 0) (v 1) (v 3) (kernel_nonzero_3 0) (kernel_nonzero_3 1) (kernel_nonzero_3 3)
  rw [antisymmetry_nonvanishing_determinant_and_permutation_symmetry_3 D δ (v 1 / v 0) (v 3 / v 0)] at d2
  have eA := valuation_max_sub_eq w d1
  have eB := valuation_max_sub_eq w d2
  rw [Valuation.map_neg] at eB
  have inverse_twelve_k_sq := (max_monotone_threshold eA (le_max_left _ (max (w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1)))
    (max (w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3))) (w (derivative_ratio_valuation_dichotomy_main D (v 3 / v 0))))))).trans
    (max_monotone_threshold eB (le_max_right (max (w (derivative_ratio_valuation_dichotomy_main D (v 3 / v 0)))
      (max (w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1))) (w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3))))) _))
  have ratio_bilinear_derivation_difference := max_monotone_map _ hf inverse_twelve_k_sq
  have h_power_bound_3 : P * w (derivative_ratio_valuation_dichotomy_main D (v 3 / v 0)) ^ 7 / N ^ 4 ≤ m := by
    have hPa : P = w (v 1) * w (v 2) * (w (v 3) * w (v 0)) := by rw [hP]; ac_rfl
    rw [hPa]
    refine le_trans (gamma_fraction_bound_y_only _ _ _ _ _ _ valuation_bound_submodule_2 (hle 2)) (le_trans ?_ (le_max_left _ _))
    rw [← hpp, eval2_homogeneous_scaling_compatible_embedding_lifting]
    exact mul_le_mul' ((div_le_div_iff_of_pos_right valuation_bound_submodule_2).mpr (le_max_right _ _))
      (pp_le D w v 3 0)
  have matrix_offdiag_left : P * w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)) ^ 7 / N ^ 4 ≤ m := by
    have hPa : P = w (v 0) * w (v 2) * (w (v 1) * w (v 3)) := by rw [hP]; ac_rfl
    rw [hPa]
    refine le_trans (gamma_fraction_bound_y_only _ _ _ _ _ _ valuation_bound_submodule_2 (hle 2)) (le_trans ?_ (le_max_left _ _))
    rw [← hpp, eval2_homogeneous_scaling_compatible_embedding_lifting]
    exact mul_le_mul' ((div_le_div_iff_of_pos_right valuation_bound_submodule_2).mpr (le_max_left _ _))
      (pp_le D w v 1 3)
  have constant_six_twentyfifths : P * w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1)) ^ 7 / N ^ 4 ≤ m := by
    have hPa : P = w (v 2) * w (v 3) * (w (v 0) * w (v 1)) := by rw [hP]; ac_rfl
    rw [hPa]
    refine le_trans (gamma_fraction_bound_xy _ _ _ _ _ _ valuation_bound_submodule_2 (hle 2) (hle 3))
      (le_trans ?_ (le_max_right _ _))
    rw [← hpp]; unfold cross_pair_norm; exact le_max_left _ _
  have hb := monotone_max_le _ hf (monotone_max_le _ hf h_power_bound_3 (monotone_max_le _ hf constant_six_twentyfifths matrix_offdiag_left))
    (monotone_max_le _ hf constant_six_twentyfifths (monotone_max_le _ hf matrix_offdiag_left h_power_bound_3))
  rw [hjs, index_bound]
  exact (max_monotone_threshold ratio_bilinear_derivation_difference hb).symm

theorem swap_invariance_alg_closed {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (v : Fin 4 → F) (hA : polynomial_data_structure) (boolean_component_weight : sub_equiv_inductive D v)
    (hw : w 2 < 1) (hap : approximation_sequence 2 w δ) (hfr : q_add_mul_structure w δ q) (hn : cross_pair_norm D w v < pair_sup D w v)
    (hN : ¬ witt_congruence_pair D w v) : key_bound D w δ (v ∘ Equiv.swap 0 1) = key_bound D w δ v := by
  have kernel_nonzero_3 := boolean_component_weight.ne
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by
    have := boolean_component_weight.eq; rwa [Fin.sum_univ_four] at this
  have h2 : (2 : F) ≠ 0 := by
    have e : (algebraMap K F) 2 = 2 := map_ofNat _ 2
    rw [← e]; exact (map_ne_zero_iff _ (algebraMap K F).injective).mpr two_ne_zero
  have hD : ∀ a b c : F, a ≠ 0 → b ≠ 0 → c ≠ 0 →
      w (delta_symbol_half D δ (a / c) (b / c) - delta_symbol_half D δ (b / a) (c / a)) ≤
        max (w (derivative_ratio_valuation_dichotomy_main D (a / b))) (max (w (derivative_ratio_valuation_dichotomy_main D (b / c))) (w (derivative_ratio_valuation_dichotomy_main D (c / a)))) :=
    fun a b c ha hb hc => cyclic_difference_bound D w δ hw hap a b c ha hb hc
  have valuation_bound_submodule_2 : 0 < norm_sup w v := lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (kernel_nonzero_3 0)))
    (upper_bound_2 w v 0)
  have hnA : norm_sup w (v ∘ Equiv.swap 0 1) = norm_sup w v := perm_invariant_nonvanishing_determinant_and_permutation_symmetry_2 w v _
  have hep : pair_sup D w (v ∘ Equiv.swap 0 1) = pair_sup D w v := (permutation_invariance_triple D w v (Equiv.swap 0 1)).1
  have s2 : (Equiv.swap (0 : Fin 4) 1) 2 = 2 := by decide
  have main_theorem_chain_2_main_implication_chains : (Equiv.swap (0 : Fin 4) 1) 3 = 3 := by decide
  have hnn : cross_pair_norm D w (v ∘ Equiv.swap 0 1) = cross_pair_norm D w v := by
    unfold cross_pair_norm
    rw [pp_permutation_equivariance_nonvanishing_determinant_and_permutation_symmetry_3, pp_permutation_equivariance_nonvanishing_determinant_and_permutation_symmetry_3, Equiv.swap_apply_left, Equiv.swap_apply_right, s2, main_theorem_chain_2_main_implication_chains,
      pp_symmetric_nonvanishing_determinant_and_permutation_symmetry]
  have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio w (v ∘ Equiv.swap 0 1) = min_pair_ratio w v := by
    unfold min_pair_ratio; rw [hnA]; congr 2; exact max_comm _ _
  have hbe : w ((v ∘ Equiv.swap 0 1) 0 + (v ∘ Equiv.swap 0 1) 1) = w (v 0 + v 1) := by
    show w (v 1 + v 0) = _; rw [add_comm]
  have hN' : ¬ witt_congruence_pair D w (v ∘ Equiv.swap 0 1) := by
    rintro ⟨-, l_ne_one, h_witness_21⟩
    change w (v 1 + v 0) < w (v 0) at l_ne_one
    change w (v 1 + v 0) < w (v 3) at h_witness_21
    rw [add_comm] at l_ne_one h_witness_21
    have := valuation_sum_lt_implies_eq_nonvanishing_determinant_and_permutation_symmetry w l_ne_one
    exact hN ⟨hn, this ▸ l_ne_one, h_witness_21⟩
  have hsN : min_pair_ratio w v ≤ w (v 0 + v 1) / norm_sup w v := by
    unfold min_pair_ratio
    refine (div_le_div_iff_of_pos_right valuation_bound_submodule_2).mpr ?_
    by_cases hb1 : w (v 0 + v 1) < w (v 1)
    · have h_growth_bound_5 : w (v 3) ≤ w (v 0 + v 1) := not_lt.mp (fun h => hN ⟨hn, hb1, h⟩)
      refine min_le_of_right_le ?_
      have e : w (v 0 + v 1) = w (v 2 + v 3) := by
        rw [show v 0 + v 1 = -(v 2 + v 3) by linear_combination hs, Valuation.map_neg]
      rw [e] at h_growth_bound_5 ⊢; exact valuation_sum_ge_max w h_growth_bound_5
    · exact min_le_of_left_le (valuation_sum_ge_max w (not_lt.mp hb1))
  have hs0 : 0 < min_pair_ratio w v := by
    unfold min_pair_ratio
    refine zero_lt_iff.mpr (div_ne_zero (ne_of_gt (lt_min ?_ ?_)) valuation_bound_submodule_2.ne')
    · exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (kernel_nonzero_3 0)))
        (le_max_left _ _)
    · exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (kernel_nonzero_3 2)))
        (le_max_left _ _)
  have hT : (min_pair_ratio w v * pair_sup D w v) ^ 14 ≤
      ((w (v 0 + v 1) / norm_sup w v) ^ 7 * pair_sup D w v ^ 2 / min_pair_ratio w v ^ 5) ^ 7 := by
    rw [show (min_pair_ratio w v * pair_sup D w v) ^ 14 = ((min_pair_ratio w v * pair_sup D w v) ^ 2) ^ 7 by rw [← pow_mul]]
    refine pow_le_pow_left' ?_ 7
    have e : (min_pair_ratio w v * pair_sup D w v) ^ 2 = min_pair_ratio w v ^ 7 * pair_sup D w v ^ 2 / min_pair_ratio w v ^ 5 := by
      rw [eq_div_iff (pow_ne_zero 5 hs0.ne')]
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    rw [e]
    exact (div_le_div_iff_of_pos_right (pow_pos hs0 5)).mpr
      (mul_le_mul_left (pow_le_pow_left' hsN 7) _)
  have left_kernel_of_one_minus_eps : max (case_bound D w δ (v ∘ Equiv.swap 0 1)) (max (min_pair_ratio w v * pair_sup D w v) (cross_pair_norm D w v)) =
      max (case_bound D w δ v) (max (min_pair_ratio w v * pair_sup D w v) (cross_pair_norm D w v)) := by
    by_cases h0 : w (v 0) = norm_sup w v
    · exact swap_invariance_eq_val_equal D w δ v boolean_component_weight hap h2 hn hN hN' h0 hD
    · by_cases h1 : w (v 1) = norm_sup w v
      · have hu : sub_equiv_inductive D (v ∘ Equiv.swap 0 1) := (permutation_invariance_triple D w v _).2.2 boolean_component_weight
        have h_mul_self_sqrt : (v ∘ Equiv.swap 0 1) ∘ Equiv.swap 0 1 = v := by
          funext i; simp [Equiv.swap_apply_self]
        have := swap_invariance_eq_val_equal D w δ (v ∘ Equiv.swap 0 1) hu hap h2 (by rw [hnn, hep]; exact hn)
          hN' (by rw [h_mul_self_sqrt]; exact hN) (by rw [hnA]; exact h1) hD
        rw [h_mul_self_sqrt, eval2_homogeneous_scaling_compatible_embedding_lifting, hep, hnn] at this
        exact this.symm
      · exact swap_invariance_lt_val D w δ v boolean_component_weight hN hN' (lt_of_le_of_ne (upper_bound_2 w v 0) h0)
          (lt_of_le_of_ne (upper_bound_2 w v 1) h1) hD
  unfold key_bound
  rw [hep, hnn, eval2_homogeneous_scaling_compatible_embedding_lifting, hbe, hnA]
  exact max_complex_expression_equality _ _ _ _ _ _ hn.le hT left_kernel_of_one_minus_eps

theorem valuation_power_bound_nonvanishing_determinant_and_permutation_symmetry (pair_sup nn sc j : Γ) (kernel_nonzero_3 : nn ≤ pair_sup) (eval2_homogeneous_scaling_compatible_embedding_lifting : sc ≤ 1) (hj : j ≤ nn) :
    (sc * pair_sup) ^ 6 * j ^ 8 ≤ (pair_sup * nn) ^ 7 ∧ j ^ 14 ≤ (pair_sup * nn) ^ 7 := by
  constructor
  · calc (sc * pair_sup) ^ 6 * j ^ 8 ≤ (1 * pair_sup) ^ 6 * nn ^ 8 := by gcongr
      _ = pair_sup ^ 6 * nn ^ 7 * nn := by rw [one_mul, pow_succ nn      7, mul_assoc]
      _ ≤ pair_sup ^ 6 * nn ^ 7 * pair_sup := by gcongr
      _ = (pair_sup * nn) ^ 7 := by rw [mul_pow, pow_succ pair_sup 6, mul_right_comm]
  · calc j ^ 14 ≤ nn ^ 14 := by gcongr
      _ = nn ^ 7 * nn ^ 7 := by rw [← pow_add]
      _ ≤ pair_sup ^ 7 * nn ^ 7 := by gcongr
      _ = (pair_sup * nn) ^ 7 := by rw [mul_pow]

theorem valuation_power_bound_variant (pair_sup sc j γ : Γ) (eval2_homogeneous_scaling_compatible_embedding_lifting : sc ≠ 0) (hγ : γ ≤ sc)
    (hj : j * sc ^ 6 ≤ γ ^ 7 * pair_sup) :
    (sc * pair_sup) ^ 6 * j ^ 8 ≤ (γ ^ 7 * pair_sup ^ 2 / sc ^ 5) ^ 7 ∧
      j ^ 14 ≤ (γ ^ 7 * pair_sup ^ 2 / sc ^ 5) ^ 7 := by
  have hs : (0 : Γ) < sc := zero_lt_iff.2 eval2_homogeneous_scaling_compatible_embedding_lifting
  have h_iterate_product_bound_2 : (0 : Γ) < sc ^ 35 := pow_pos hs 35
  have e : (γ ^ 7 * pair_sup ^ 2 / sc ^ 5) ^ 7 = γ ^ 49 * pair_sup ^ 14 / sc ^ 35 := by
    rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
  rw [e]
  constructor
  · rw [le_div_iff₀ h_iterate_product_bound_2]
    refine (mul_le_mul_iff_of_pos_right (pow_pos hs 7)).1 ?_
    calc (sc * pair_sup) ^ 6 * j ^ 8 * sc ^ 35 * sc ^ 7 = pair_sup ^ 6 * (j * sc ^ 6) ^ 8 := by
          apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_pow]; abel
      _ ≤ pair_sup ^ 6 * (γ ^ 7 * pair_sup) ^ 8 := by gcongr
      _ = γ ^ 49 * pair_sup ^ 14 * γ ^ 7 := by
          apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_pow]; abel
      _ ≤ γ ^ 49 * pair_sup ^ 14 * sc ^ 7 := by gcongr
  · rw [le_div_iff₀ h_iterate_product_bound_2]
    refine (mul_le_mul_iff_of_pos_right (pow_pos hs 49)).1 ?_
    calc j ^ 14 * sc ^ 35 * sc ^ 49 = (j * sc ^ 6) ^ 14 := by
          apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_pow]; abel
      _ ≤ (γ ^ 7 * pair_sup) ^ 14 := by gcongr
      _ = γ ^ 49 * γ ^ 49 * pair_sup ^ 14 := by
          apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_pow]; abel
      _ ≤ γ ^ 49 * sc ^ 49 * pair_sup ^ 14 := by gcongr
      _ = γ ^ 49 * pair_sup ^ 14 * sc ^ 49 := by rw [mul_right_comm]

theorem finset_sup_perm_invariant_nonvanishing_determinant_and_permutation_symmetry {α : Type} [SemilatticeSup α] [OrderBot α] (f : Fin 4 → α)
    (σ : Equiv.Perm (Fin 4)) : (Finset.univ.sup fun i => f (σ i)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => f (σ i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem log_deriv_quotient_formula {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : derivative_ratio_valuation_dichotomy_main D (a / b) = D a / a - D b / b := by
  have h := D.leibniz (a / b) b
  rw [div_mul_cancel₀ a hb, smul_eq_mul, smul_eq_mul] at h
  unfold derivative_ratio_valuation_dichotomy_main
  have hab : a / b ≠ 0 := div_ne_zero ha hb
  field_simp
  field_simp at h
  linear_combination (-1) * h

theorem delta_neg_one_bound_nonvanishing_determinant_and_permutation_symmetry {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : approximation_sequence 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h0 : δ 0 = 0 := by
    have := hap.mul 0 0
    simpa using this
  have h1 : w (δ 1) ≤ w 2 := by
    have := hap.mul 1 1
    simp only [mul_one, one_mul, map_one] at this
    have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
    rwa [e, Valuation.map_neg] at this
  have h2 : w (δ (1 + -1) - δ 1 - δ (-1)) ≤ w 2 := by
    have := hap.add 1 (-1)
    simpa using this
  have e : δ (-1) = -(δ (1 + -1) - δ 1 - δ (-1)) - δ 1 := by
    rw [add_neg_cancel, h0]; ring
  rw [e]
  exact Valuation.map_sub_le _ (by rw [Valuation.map_neg]; exact h2) h1

theorem delta_sub_additivity_bound_nonvanishing_determinant_and_permutation_symmetry {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ)
    (b g : F) (hbg : w b ≤ w g) : w (δ (b - g) - δ b + δ g) ≤ w 2 * w g := by
  have h1 : w (δ (b + -g) - δ b - δ (-g)) ≤ w 2 * w g := by
    have := hap.add b (-g)
    rwa [Valuation.map_neg, max_eq_right hbg] at this
  have h2 : w (δ (-1 * g) - -1 * δ g - g * δ (-1)) ≤ w 2 * w g := by
    have := hap.mul (-1) g
    rwa [Valuation.map_neg, map_one, one_mul] at this
  have h3 : w (g * δ (-1)) ≤ w 2 * w g := by
    rw [map_mul, mul_comm]; exact mul_le_mul' (delta_neg_one_bound_nonvanishing_determinant_and_permutation_symmetry w δ hap) le_rfl
  have e : δ (b - g) - δ b + δ g = (δ (b + -g) - δ b - δ (-g)) +
      (δ (-1 * g) - -1 * δ g - g * δ (-1)) + g * δ (-1) := by
    rw [neg_one_mul, ← sub_eq_add_neg]; ring
  rw [e]
  exact Valuation.map_add_le _ (Valuation.map_add_le _ h1 h2) h3

theorem log_deriv_sum_valuation_bound {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ) (u0 u1 witt_vector_generator_root_height_bounds_3_2 : F)
    (h0 : u0 ≠ 0) (h1 : u1 ≠ 0) (h3 : witt_vector_generator_root_height_bounds_3_2 ≠ 0) (hbe : u0 + u1 ≠ 0) (hlt : w (u0 + u1) ≤ w u1)
    (heq : w u0 = w u1) :
    w ((u1 + u0) * delta_symbol_half D δ (u0 / witt_vector_generator_root_height_bounds_3_2) ((u1 + u0) / witt_vector_generator_root_height_bounds_3_2) / (u0 * witt_vector_generator_root_height_bounds_3_2) +
      (u1 / u0) ^ 2 * ((u0 + u1) * delta_symbol_half D δ (u1 / witt_vector_generator_root_height_bounds_3_2) ((u0 + u1) / witt_vector_generator_root_height_bounds_3_2) / (u1 * witt_vector_generator_root_height_bounds_3_2))) * w u1 ≤
      w (D ((u0 + u1) / witt_vector_generator_root_height_bounds_3_2)) := by
  have h2 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero_iff _ (algebraMap K F).injective).2 two_ne_zero
  rw [add_comm u1 u0]
  have hbg : w ((u0 + u1) / witt_vector_generator_root_height_bounds_3_2) ≤ w (u1 / witt_vector_generator_root_height_bounds_3_2) := by
    rw [map_div₀, map_div₀]; exact div_le_div_of_nonneg_right hlt zero_le
  have hh : u0 / witt_vector_generator_root_height_bounds_3_2 = (u0 + u1) / witt_vector_generator_root_height_bounds_3_2 - u1 / witt_vector_generator_root_height_bounds_3_2 := by ring
  have h_sum_bound_2 := delta_sub_additivity_bound_nonvanishing_determinant_and_permutation_symmetry w δ hap _ _ hbg
  rw [← hh] at h_sum_bound_2
  have hD : D (u0 / witt_vector_generator_root_height_bounds_3_2) = D ((u0 + u1) / witt_vector_generator_root_height_bounds_3_2) - D (u1 / witt_vector_generator_root_height_bounds_3_2) := by rw [hh, map_sub]
  have hδ : δ (u0 / witt_vector_generator_root_height_bounds_3_2) = (δ (u0 / witt_vector_generator_root_height_bounds_3_2) - δ ((u0 + u1) / witt_vector_generator_root_height_bounds_3_2) + δ (u1 / witt_vector_generator_root_height_bounds_3_2)) +
      δ ((u0 + u1) / witt_vector_generator_root_height_bounds_3_2) - δ (u1 / witt_vector_generator_root_height_bounds_3_2) := by ring
  have key : (u0 + u1) * delta_symbol_half D δ (u0 / witt_vector_generator_root_height_bounds_3_2) ((u0 + u1) / witt_vector_generator_root_height_bounds_3_2) / (u0 * witt_vector_generator_root_height_bounds_3_2) +
      (u1 / u0) ^ 2 * ((u0 + u1) * delta_symbol_half D δ (u1 / witt_vector_generator_root_height_bounds_3_2) ((u0 + u1) / witt_vector_generator_root_height_bounds_3_2) / (u1 * witt_vector_generator_root_height_bounds_3_2)) =
      (δ (u0 / witt_vector_generator_root_height_bounds_3_2) - δ ((u0 + u1) / witt_vector_generator_root_height_bounds_3_2) + δ (u1 / witt_vector_generator_root_height_bounds_3_2)) * D ((u0 + u1) / witt_vector_generator_root_height_bounds_3_2) * witt_vector_generator_root_height_bounds_3_2 /
        (2 * u0 ^ 2) := by
    unfold delta_symbol_half symbol
    rw [hD]
    generalize δ (u0 / witt_vector_generator_root_height_bounds_3_2) - δ ((u0 + u1) / witt_vector_generator_root_height_bounds_3_2) + δ (u1 / witt_vector_generator_root_height_bounds_3_2) = e at hδ ⊢
    rw [hδ]
    generalize δ ((u0 + u1) / witt_vector_generator_root_height_bounds_3_2) = P
    generalize δ (u1 / witt_vector_generator_root_height_bounds_3_2) = Q
    generalize D ((u0 + u1) / witt_vector_generator_root_height_bounds_3_2) = R
    generalize D (u1 / witt_vector_generator_root_height_bounds_3_2) = S
    field_simp
    ring
  rw [key]
  generalize δ (u0 / witt_vector_generator_root_height_bounds_3_2) - δ ((u0 + u1) / witt_vector_generator_root_height_bounds_3_2) + δ (u1 / witt_vector_generator_root_height_bounds_3_2) = e at h_sum_bound_2 ⊢
  have exists_lift_with_decomposition : (0 : Γ) < w 2 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h2)
  have hw1 : (0 : Γ) < w u1 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h1)
  have h_decomp_5 : (0 : Γ) < w witt_vector_generator_root_height_bounds_3_2 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h3)
  have he : w e * w witt_vector_generator_root_height_bounds_3_2 ≤ w 2 * w u1 := by
    rw [map_div₀] at h_sum_bound_2
    have := mul_le_mul' h_sum_bound_2 (le_refl (w witt_vector_generator_root_height_bounds_3_2))
    rwa [mul_assoc, div_mul_cancel₀ _ h_decomp_5.ne'] at this
  rw [map_div₀, map_mul, map_mul, map_mul, map_pow, heq, div_mul_eq_mul_div,
    div_le_iff₀ (mul_pos exists_lift_with_decomposition (pow_pos hw1 2))]
  calc w e * w (D ((u0 + u1) / witt_vector_generator_root_height_bounds_3_2)) * w witt_vector_generator_root_height_bounds_3_2 * w u1 =
        (w e * w witt_vector_generator_root_height_bounds_3_2) * (w (D ((u0 + u1) / witt_vector_generator_root_height_bounds_3_2)) * w u1) := by
        apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_pow]; abel
    _ ≤ (w 2 * w u1) * (w (D ((u0 + u1) / witt_vector_generator_root_height_bounds_3_2)) * w u1) := by gcongr
    _ = w (D ((u0 + u1) / witt_vector_generator_root_height_bounds_3_2)) * (w 2 * w u1 ^ 2) := by
        apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_pow]; abel

theorem and_formula {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (height_zero_one_bound : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3)) :
    norm_sup w v = max (w (v 1)) (w (v 3)) ∧ min_pair_ratio w v = min (w (v 1)) (w (v 3)) / norm_sup w v := by
  have hnA : norm_sup w v = max (w (v 1)) (w (v 3)) := by
    unfold norm_sup
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      fin_cases i
      · show w (v 0) ≤ _; rw [height_zero_one_bound]; exact le_max_left _ _
      · exact le_max_left _ _
      · show w (v 2) ≤ _; rw [h23]; exact le_max_right _ _
      · exact le_max_right _ _
    · exact max_le (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 1))
        (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 3))
  refine ⟨hnA, ?_⟩
  unfold min_pair_ratio; rw [height_zero_one_bound, h23, max_self, max_self]

theorem valuation_unit_mul_invariant_nonvanishing_determinant_and_permutation_symmetry {F : Type} [Field F] (w : Valuation F Γ) {A B r : F} (hr : w r = 1)
    (h : A = r * B) : w A = w B := by
  rw [h, map_mul, hr, one_mul]

theorem valuation_pow_seven_monotone {F : Type} [Field F] (w : Valuation F Γ) (A z z' : F) (h : w z ≤ w z') :
    w (A * z ^ 7) ≤ w (A * z' ^ 7) := by
  rw [map_mul, map_mul, map_pow, map_pow]; gcongr

theorem deriv_sum_quotient_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a0 a1 a3 : F} (h0 : a0 ≠ 0) (h1 : a1 ≠ 0) (h3 : a3 ≠ 0) :
    a3 * D ((a0 + a1) / a3) = (a0 + a1) * derivative_ratio_valuation_dichotomy_main D (a1 / a3) + a0 * derivative_ratio_valuation_dichotomy_main D (a0 / a1) := by
  rw [log_deriv_quotient_formula D h1 h3, log_deriv_quotient_formula D h0 h1, Derivation.leibniz_div, map_add,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem deriv_sum_zero_simplification {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a0 a1 a2 a3 : F} (h2 : a2 ≠ 0) (h3 : a3 ≠ 0) (hs : a0 + a1 + a2 + a3 = 0) :
    D ((a0 + a1) / a3) = -((a2 / a3) * derivative_ratio_valuation_dichotomy_main D (a2 / a3)) := by
  have e : a0 + a1 = -(a2 + a3) := by linear_combination hs
  rw [e, log_deriv_quotient_formula D h2 h3, Derivation.leibniz_div, map_neg, map_add,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem main_case_disjunction_nonvanishing_determinant_and_permutation_symmetry {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (boolean_component_weight : sub_equiv_inductive D v) (height_zero_one_bound : w (v 0) = w (v 1))
    (h23 : w (v 2) = w (v 3)) (y : F) (hy : w y * w (v 1) ≤ w (D ((v 0 + v 1) / v 3))) :
    w ((∏ i, v i) * y ^ 7) * norm_sup w v ^ 3 ≤ cross_pair_norm D w v ∨
      w ((∏ i, v i) * y ^ 7) * norm_sup w v ^ 3 * min_pair_ratio w v ^ 6 ≤
        (w (v 0 + v 1) / norm_sup w v) ^ 7 * pair_sup D w v := by
  have n0 := boolean_component_weight.ne 0
  have n1 := boolean_component_weight.ne 1
  have norm_of_two_eq_half := boolean_component_weight.ne 2
  have degree_triple := boolean_component_weight.ne 3
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by
    have := boolean_component_weight.eq; rwa [Fin.sum_univ_four] at this
  have H_product_rule : ∏ i, v i = v 0 * v 1 * v 2 * v 3 := Fin.prod_univ_four _
  obtain ⟨hnA, eval2_homogeneous_scaling_compatible_embedding_lifting⟩ := and_formula w v height_zero_one_bound h23
  have hpp : ∀ i j, pp D w v i j ≤ pair_sup D w v := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))
  have mono_order_lt_empty : w (v 0 / v 1) = 1 := by
    rw [map_div₀, height_zero_one_bound, div_self ((Valuation.ne_zero_iff w).2 n1)]
  have dist_witt_vector : w (v 2 / v 3) = 1 := by
    rw [map_div₀, h23, div_self ((Valuation.ne_zero_iff w).2 degree_triple)]
  have p1 : (0 : Γ) < w (v 1) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 n1)
  have two_pow_le_ack_three : (0 : Γ) < w (v 3) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 degree_triple)
  have h_param_power_bound := deriv_sum_zero_simplification D norm_of_two_eq_half degree_triple hs
  rcases le_total (w (v 3)) (w (v 1)) with hA | hB
  ·
    left
    unfold cross_pair_norm
    refine le_trans ?_ (le_max_right (pp D w v 0 1) (pp D w v 2 3))
    unfold pp
    rw [hnA, max_eq_left hA, le_div_iff₀ (pow_pos p1 2)]
    have key : w ((∏ i, v i) * y ^ 7 * v 1 ^ 5) ≤ w (v 2 * v 3 * derivative_ratio_valuation_dichotomy_main D (v 2 / v 3) ^ 7) := by
      calc w ((∏ i, v i) * y ^ 7 * v 1 ^ 5) = w ((∏ i, v i) / v 1 ^ 2 * (y * v 1) ^ 7) := by
            congr 1; field_simp
        _ ≤ w ((∏ i, v i) / v 1 ^ 2 * D ((v 0 + v 1) / v 3) ^ 7) :=
            valuation_pow_seven_monotone w _ _ _ (by rw [map_mul]; exact hy)
        _ = w (v 2 * v 3 * derivative_ratio_valuation_dichotomy_main D (v 2 / v 3) ^ 7) := by
            apply valuation_unit_mul_invariant_nonvanishing_determinant_and_permutation_symmetry w (r := -((v 0 / v 1) * (v 2 / v 3) ^ 7))
              (by rw [Valuation.map_neg, map_mul, map_pow, mono_order_lt_empty, dist_witt_vector, one_pow, one_mul])
            rw [h_param_power_bound, H_product_rule]; field_simp
    simpa only [map_mul, map_pow, mul_assoc, ← pow_add] using key
  ·
    have hW := deriv_sum_quotient_identity D n0 n1 degree_triple
    have h_recursion_snd : w (y * v 1 * v 3) ≤ w (v 3 * D ((v 0 + v 1) / v 3)) := by
      rw [map_mul, map_mul, map_mul, mul_comm (w (v 3))]; exact mul_le_mul' hy le_rfl
    have h_bound_48 : w (v 3 * D ((v 0 + v 1) / v 3)) ≤
        max (w ((v 0 + v 1) * derivative_ratio_valuation_dichotomy_main D (v 1 / v 3))) (w (v 0 * derivative_ratio_valuation_dichotomy_main D (v 0 / v 1))) := by
      rw [hW]; exact Valuation.map_add _ _ _
    rcases le_max_iff.1 (h_recursion_snd.trans h_bound_48) with hi | hi
    · right
      refine le_trans ?_ (mul_le_mul' le_rfl (hpp 1 3))
      unfold pp
      rw [eval2_homogeneous_scaling_compatible_embedding_lifting, hnA, max_eq_right hB, min_eq_left hB]
      have key : w ((∏ i, v i) * y ^ 7 * v 3 ^ 3 * (v 1 / v 3) ^ 6) ≤
          w (((v 0 + v 1) / v 3) ^ 7 * (v 1 * v 3 * derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) ^ 7 / v 3 ^ 2)) := by
        calc w ((∏ i, v i) * y ^ 7 * v 3 ^ 3 * (v 1 / v 3) ^ 6) =
              w ((∏ i, v i) * v 3 ^ 3 * (v 1 / v 3) ^ 6 / (v 1 * v 3) ^ 7 *
                (y * v 1 * v 3) ^ 7) := by
              congr 1; field_simp
          _ ≤ w ((∏ i, v i) * v 3 ^ 3 * (v 1 / v 3) ^ 6 / (v 1 * v 3) ^ 7 *
                ((v 0 + v 1) * derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)) ^ 7) := valuation_pow_seven_monotone w _ _ _ hi
          _ = w (((v 0 + v 1) / v 3) ^ 7 * (v 1 * v 3 * derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) ^ 7 / v 3 ^ 2)) := by
              apply valuation_unit_mul_invariant_nonvanishing_determinant_and_permutation_symmetry w (r := (v 0 / v 1) * (v 2 / v 3))
                (by rw [map_mul, mono_order_lt_empty, dist_witt_vector, one_mul])
              rw [H_product_rule]; field_simp
      simpa only [map_mul, map_pow, map_div₀] using key
    · left
      unfold cross_pair_norm
      refine le_trans ?_ (le_max_left (pp D w v 0 1) (pp D w v 2 3))
      unfold pp
      rw [hnA, max_eq_right hB, le_div_iff₀ (pow_pos two_pow_le_ack_three 2)]
      have key : w ((∏ i, v i) * y ^ 7 * v 3 ^ 5) ≤ w (v 0 * v 1 * derivative_ratio_valuation_dichotomy_main D (v 0 / v 1) ^ 7) := by
        calc w ((∏ i, v i) * y ^ 7 * v 3 ^ 5) =
              w ((∏ i, v i) * v 3 ^ 5 / (v 1 * v 3) ^ 7 * (y * v 1 * v 3) ^ 7) := by
              congr 1; field_simp
          _ ≤ w ((∏ i, v i) * v 3 ^ 5 / (v 1 * v 3) ^ 7 * (v 0 * derivative_ratio_valuation_dichotomy_main D (v 0 / v 1)) ^ 7) :=
              valuation_pow_seven_monotone w _ _ _ hi
          _ = w (v 0 * v 1 * derivative_ratio_valuation_dichotomy_main D (v 0 / v 1) ^ 7) := by
              apply valuation_unit_mul_invariant_nonvanishing_determinant_and_permutation_symmetry w (r := (v 0 / v 1) ^ 7 * (v 2 / v 3))
                (by rw [map_mul, map_pow, mono_order_lt_empty, dist_witt_vector, one_pow, one_mul])
              rw [H_product_rule]; field_simp
      simpa only [map_mul, map_pow, mul_assoc, ← pow_add] using key

theorem swap_invariance_of {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (v : Fin 4 → F) (hA : polynomial_data_structure) (boolean_component_weight : sub_equiv_inductive D v)
    (hw : w 2 < 1) (hap : approximation_sequence 2 w δ) (hfr : q_add_mul_structure w δ q) (hn : cross_pair_norm D w v < pair_sup D w v)
    (hN : witt_congruence_pair D w v) : key_bound D w δ (v ∘ Equiv.swap 0 1) = key_bound D w δ v := by
  have n0 := boolean_component_weight.ne 0
  have n1 := boolean_component_weight.ne 1
  have degree_triple := boolean_component_weight.ne 3
  have hbe : v 0 + v 1 ≠ 0 := boolean_component_weight.off 0 1 (by decide)
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by
    have := boolean_component_weight.eq; rwa [Fin.sum_univ_four] at this
  have hb1 : w (v 0 + v 1) < w (v 1) := hN.2.1
  have h_growth_bound_5 : w (v 0 + v 1) < w (v 3) := hN.2.2
  have height_zero_one_bound : w (v 0) = w (v 1) := by
    have e : v 0 = (v 0 + v 1) + -v 1 := by ring
    conv_lhs => rw [e]
    rw [Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_neg]), Valuation.map_neg]
  have h23 : w (v 2) = w (v 3) := by
    have e : v 2 = -(v 0 + v 1) + -v 3 := by linear_combination hs
    conv_lhs => rw [e]
    rw [Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_neg, Valuation.map_neg]),
      Valuation.map_neg]
  have p1 : (0 : Γ) < w (v 1) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 n1)
  have two_pow_le_ack_three : (0 : Γ) < w (v 3) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 degree_triple)
  obtain ⟨hnA, eval2_homogeneous_scaling_compatible_embedding_lifting⟩ := and_formula w v height_zero_one_bound h23
  have e0 : (v ∘ Equiv.swap 0 1) 0 = v 1 := by simp
  have e1 : (v ∘ Equiv.swap 0 1) 1 = v 0 := by simp
  have e2 : (v ∘ Equiv.swap 0 1) 2 = v 2 := by
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
  have ratio_bilinear_derivation_difference : (v ∘ Equiv.swap 0 1) 3 = v 3 := by
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
  have a_sq_bound : norm_sup w (v ∘ Equiv.swap 0 1) = norm_sup w v :=
    finset_sup_perm_invariant_nonvanishing_determinant_and_permutation_symmetry (fun i => w (v i)) (Equiv.swap 0 1)
  have h_valuation : pair_sup D w (v ∘ Equiv.swap 0 1) = pair_sup D w v := (permutation_invariance_triple D w v (Equiv.swap 0 1)).1
  have h_pp_dichotomy_eq : pp D w (v ∘ Equiv.swap 0 1) 0 1 = pp D w v 0 1 := by
    unfold pp
    rw [a_sq_bound, e0, e1]
    congr 1
    rw [log_deriv_quotient_formula D n1 n0, log_deriv_quotient_formula D n0 n1]
    have e : v 1 * v 0 * (D (v 1) / v 1 - D (v 0) / v 0) ^ 7 =
        -(v 0 * v 1 * (D (v 0) / v 0 - D (v 1) / v 1) ^ 7) := by ring
    rw [e, Valuation.map_neg]
  have h_valuation_dichotomy_eq : pp D w (v ∘ Equiv.swap 0 1) 2 3 = pp D w v 2 3 := by
    unfold pp
    rw [a_sq_bound, e2, ratio_bilinear_derivation_difference]
  have hnn' : cross_pair_norm D w (v ∘ Equiv.swap 0 1) = cross_pair_norm D w v := by
    unfold cross_pair_norm
    rw [h_pp_dichotomy_eq, h_valuation_dichotomy_eq]
  have injection_witness : min_pair_ratio w (v ∘ Equiv.swap 0 1) = min_pair_ratio w v := by
    unfold min_pair_ratio
    rw [a_sq_bound, e0, e1, e2, ratio_bilinear_derivation_difference, max_comm (w (v 1))]
  have h_b_e_scaling : (v ∘ Equiv.swap 0 1) 0 + (v ∘ Equiv.swap 0 1) 1 = v 0 + v 1 := by
    rw [e0, e1, add_comm]
  have hN' : witt_congruence_pair D w (v ∘ Equiv.swap 0 1) := by
    refine ⟨by rw [hnn', h_valuation]; exact hn, ?_, ?_⟩
    · rw [h_b_e_scaling, e1, height_zero_one_bound]; exact hb1
    · rw [h_b_e_scaling, ratio_bilinear_derivation_difference]; exact h_growth_bound_5
  have h_dual_compatibility : ∏ i, (v ∘ Equiv.swap 0 1) i = ∏ i, v i := Equiv.prod_comp (Equiv.swap 0 1) v
  have hjs : case_bound D w δ v = w ((∏ i, v i) * sum_ratio_term D δ v ^ 7) * norm_sup w v ^ 3 := by
    unfold case_bound; rw [if_pos hN]
  have h_j_eq_s : case_bound D w δ (v ∘ Equiv.swap 0 1) =
      w ((∏ i, v i) * sum_ratio_term D δ (v ∘ Equiv.swap 0 1) ^ 7) * norm_sup w v ^ 3 := by
    unfold case_bound; rw [if_pos hN', h_dual_compatibility, a_sq_bound]
  have tensor_eval_eq_one : min_pair_ratio w v ≤ 1 := by
    rw [eval2_homogeneous_scaling_compatible_embedding_lifting, div_le_one₀ (by rw [hnA]; exact lt_max_of_lt_left p1), hnA]; exact min_le_max
  have h_sc_ne_zero : min_pair_ratio w v ≠ 0 := by
    rw [eval2_homogeneous_scaling_compatible_embedding_lifting]
    exact div_ne_zero (lt_min p1 two_pow_le_ack_three).ne' (by rw [hnA]; exact (lt_max_of_lt_left p1).ne')
  have hγ : w (v 0 + v 1) / norm_sup w v ≤ min_pair_ratio w v := by
    rw [eval2_homogeneous_scaling_compatible_embedding_lifting]; exact div_le_div_of_nonneg_right (le_min hb1.le h_growth_bound_5.le) zero_le
  have fourteen_over_lo_bound : ∀ y, w y * w (v 1) ≤ w (D ((v 0 + v 1) / v 3)) →
      max ((min_pair_ratio w v * pair_sup D w v) ^ 6 * (w ((∏ i, v i) * y ^ 7) * norm_sup w v ^ 3) ^ 8)
        ((w ((∏ i, v i) * y ^ 7) * norm_sup w v ^ 3) ^ 14) ≤
      max ((pair_sup D w v * cross_pair_norm D w v) ^ 7)
        (((w (v 0 + v 1) / norm_sup w v) ^ 7 * pair_sup D w v ^ 2 / min_pair_ratio w v ^ 5) ^ 7) := by
    intro y hy
    rcases main_case_disjunction_nonvanishing_determinant_and_permutation_symmetry D w v boolean_component_weight height_zero_one_bound h23 y hy with h | h
    · have := valuation_power_bound_nonvanishing_determinant_and_permutation_symmetry (pair_sup D w v) (cross_pair_norm D w v) (min_pair_ratio w v) _ hn.le tensor_eval_eq_one h
      exact max_le (this.1.trans (le_max_left _ _)) (this.2.trans (le_max_left _ _))
    · have := valuation_power_bound_variant (pair_sup D w v) (min_pair_ratio w v) _ _ h_sc_ne_zero hγ h
      exact max_le (this.1.trans (le_max_right _ _)) (this.2.trans (le_max_right _ _))
  have hz : key_bound D w δ v = max (max ((pair_sup D w v * cross_pair_norm D w v) ^ 7)
      (((w (v 0 + v 1) / norm_sup w v) ^ 7 * pair_sup D w v ^ 2 / min_pair_ratio w v ^ 5) ^ 7))
      (max ((min_pair_ratio w v * pair_sup D w v) ^ 6 * (w ((∏ i, v i) * sum_ratio_term D δ v ^ 7) * norm_sup w v ^ 3) ^ 8)
        ((w ((∏ i, v i) * sum_ratio_term D δ v ^ 7) * norm_sup w v ^ 3) ^ 14)) := by
    unfold key_bound; rw [hjs]
  have hz' : key_bound D w δ (v ∘ Equiv.swap 0 1) = max (max ((pair_sup D w v * cross_pair_norm D w v) ^ 7)
      (((w (v 0 + v 1) / norm_sup w v) ^ 7 * pair_sup D w v ^ 2 / min_pair_ratio w v ^ 5) ^ 7))
      (max ((min_pair_ratio w v * pair_sup D w v) ^ 6 *
          (w ((∏ i, v i) * sum_ratio_term D δ (v ∘ Equiv.swap 0 1) ^ 7) * norm_sup w v ^ 3) ^ 8)
        ((w ((∏ i, v i) * sum_ratio_term D δ (v ∘ Equiv.swap 0 1) ^ 7) * norm_sup w v ^ 3) ^ 14)) := by
    unfold key_bound; rw [h_j_eq_s, h_valuation, hnn', injection_witness, h_b_e_scaling, a_sq_bound]
  by_cases hX : w (sum_ratio_term D δ (v ∘ Equiv.swap 0 1)) = w (sum_ratio_term D δ v)
  · rw [hz, hz']
    simp only [map_mul, map_pow, hX]
  · have hk : w (sum_ratio_term D δ (v ∘ Equiv.swap 0 1) + (v 1 / v 0) ^ 2 * sum_ratio_term D δ v) * w (v 1) ≤
        w (D ((v 0 + v 1) / v 3)) := by
      have hX' : sum_ratio_term D δ (v ∘ Equiv.swap 0 1) =
          (v 1 + v 0) * delta_symbol_half D δ (v 0 / v 3) ((v 1 + v 0) / v 3) / (v 0 * v 3) := by
        unfold sum_ratio_term; rw [e0, e1, ratio_bilinear_derivation_difference]
      rw [hX']
      exact log_deriv_sum_valuation_bound D w δ hap (v 0) (v 1) (v 3) n0 n1 degree_triple hbe hb1.le height_zero_one_bound
    have h_w_eq_ty : w ((v 1 / v 0) ^ 2 * sum_ratio_term D δ v) = w (sum_ratio_term D δ v) := by
      rw [map_mul, map_pow, map_div₀, height_zero_one_bound, div_self p1.ne', one_pow, one_mul]
    rw [Valuation.map_add_of_distinct_val _ (by rw [h_w_eq_ty]; exact hX)] at hk
    have hy' : w (sum_ratio_term D δ (v ∘ Equiv.swap 0 1)) * w (v 1) ≤ w (D ((v 0 + v 1) / v 3)) :=
      le_trans (mul_le_mul' (le_max_left _ _) le_rfl) hk
    have hy : w (sum_ratio_term D δ v) * w (v 1) ≤ w (D ((v 0 + v 1) / v 3)) := by
      rw [← h_w_eq_ty]; exact le_trans (mul_le_mul' (le_max_right _ _) le_rfl) hk
    rw [hz, hz', max_eq_left (fourteen_over_lo_bound _ hy), max_eq_left (fourteen_over_lo_bound _ hy')]

theorem two_ne_zero_in_char_zero_field {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2 : F) ≠ 0 := by
  have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
  rwa [map_ofNat, map_zero] at h

theorem quotient_rule_nonvanishing_determinant_and_permutation_symmetry_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : derivative_ratio_valuation_dichotomy_main D (a / b) = derivative_ratio_valuation_dichotomy_main D a - derivative_ratio_valuation_dichotomy_main D b := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem self_quotient_zero {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a : F} (ha : a ≠ 0) : derivative_ratio_valuation_dichotomy_main D (a / a) = 0 := by
  simp [derivative_ratio_valuation_dichotomy_main, div_self ha]

theorem pp_symmetry_nonvanishing_determinant_and_permutation_symmetry_4 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (i j : Fin 4) :
    pp D w u i j = pp D w u j i := by
  unfold pp
  rw [quotient_rule_nonvanishing_determinant_and_permutation_symmetry_3 D (hu i) (hu j), quotient_rule_nonvanishing_determinant_and_permutation_symmetry_3 D (hu j) (hu i),
    show u j * u i * (derivative_ratio_valuation_dichotomy_main D (u j) - derivative_ratio_valuation_dichotomy_main D (u i)) ^ 7 =
      -(u i * u j * (derivative_ratio_valuation_dichotomy_main D (u i) - derivative_ratio_valuation_dichotomy_main D (u j)) ^ 7) by ring,
    Valuation.map_neg]

theorem valuation_bound_with_ratios {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ) {a b c : F}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    w (delta_symbol_half D δ (a / c) (b / c) - ((δ a / a - δ c / c) * (derivative_ratio_valuation_dichotomy_main D b - derivative_ratio_valuation_dichotomy_main D c) -
      (δ b / b - δ c / c) * (derivative_ratio_valuation_dichotomy_main D a - derivative_ratio_valuation_dichotomy_main D c)) / 2) ≤
      max (w (derivative_ratio_valuation_dichotomy_main D (a / c))) (w (derivative_ratio_valuation_dichotomy_main D (b / c))) := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_in_char_zero_field (K := K)
  have exists_lift_with_decomposition : 0 < w 2 := (Valuation.pos_iff w).mpr h2
  have h_remainder_2 : w (δ a - a / c * δ c - c * δ (a / c)) ≤ w 2 * w a := by
    have := hap.mul (a / c) c
    rwa [← Valuation.map_mul, div_mul_cancel₀ a hc] at this
  have h_remainder_7 : w (δ b - b / c * δ c - c * δ (b / c)) ≤ w 2 * w b := by
    have := hap.mul (b / c) c
    rwa [← Valuation.map_mul, div_mul_cancel₀ b hc] at this
  have key : delta_symbol_half D δ (a / c) (b / c) - ((δ a / a - δ c / c) * derivative_ratio_valuation_dichotomy_main D (b / c) -
      (δ b / b - δ c / c) * derivative_ratio_valuation_dichotomy_main D (a / c)) / 2 =
      ((δ b - b / c * δ c - c * δ (b / c)) / b * derivative_ratio_valuation_dichotomy_main D (a / c) -
        (δ a - a / c * δ c - c * δ (a / c)) / a * derivative_ratio_valuation_dichotomy_main D (b / c)) / 2 := by
    unfold delta_symbol_half symbol derivative_ratio_valuation_dichotomy_main
    field_simp
    ring
  rw [← quotient_rule_nonvanishing_determinant_and_permutation_symmetry_3 D hb hc, ← quotient_rule_nonvanishing_determinant_and_permutation_symmetry_3 D ha hc, key, map_div₀,
    div_le_iff₀ exists_lift_with_decomposition]
  refine (w.map_sub _ _).trans ?_
  have hb' : w ((δ b - b / c * δ c - c * δ (b / c)) / b) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).mpr hb)]; exact h_remainder_7
  have ha' : w ((δ a - a / c * δ c - c * δ (a / c)) / a) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).mpr ha)]; exact h_remainder_2
  rw [Valuation.map_mul, Valuation.map_mul]
  apply max_le
  · calc _ ≤ w 2 * w (derivative_ratio_valuation_dichotomy_main D (a / c)) := mul_le_mul' hb' le_rfl
      _ ≤ _ := by rw [mul_comm]; exact mul_le_mul' (le_max_left _ _) le_rfl
  · calc _ ≤ w 2 * w (derivative_ratio_valuation_dichotomy_main D (b / c)) := mul_le_mul' ha' le_rfl
      _ ≤ _ := by rw [mul_comm]; exact mul_le_mul' (le_max_right _ _) le_rfl

theorem positive_2 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hu : ∀ i, u i ≠ 0) (i : Fin 4) : 0 < norm_sup w u := by
  exact lt_of_lt_of_le ((Valuation.pos_iff w).mpr (hu i))
    (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i))

theorem each_entry_bounded_by {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) :
    w (u i) ≤ norm_sup w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)

theorem permutation_invariant_nonvanishing_determinant_and_permutation_symmetry {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : norm_sup w (u ∘ σ) = norm_sup w u := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => each_entry_bounded_by w u (σ i)
  · refine Finset.sup_le fun i _ => ?_
    have := each_entry_bounded_by w (u ∘ σ) (σ.symm i)
    simpa using this

theorem product_times_power_valuation_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j k l : Fin 4)
    (hP : ∏ m, u m = u i * u j * (u k * u l)) :
    w ((∏ m, u m) * derivative_ratio_valuation_dichotomy_main D (u i / u j) ^ 7) / norm_sup w u ^ 4 =
      pp D w u i j * (w (u k * u l) / norm_sup w u ^ 2) := by
  unfold pp
  rw [hP, show u i * u j * (u k * u l) * derivative_ratio_valuation_dichotomy_main D (u i / u j) ^ 7 =
      u i * u j * derivative_ratio_valuation_dichotomy_main D (u i / u j) ^ 7 * (u k * u l) by ring, Valuation.map_mul,
    show norm_sup w u ^ 4 = norm_sup w u ^ 2 * norm_sup w u ^ 2 by rw [← pow_add], mul_div_mul_comm]

theorem cross_pair_product_bound {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hu : ∀ i, u i ≠ 0) (k l : Fin 4) (hk : k = 0 ∨ k = 1) (hl : l = 2 ∨ l = 3) :
    w (u k * u l) / norm_sup w u ^ 2 ≤ min_pair_ratio w u := by
  have hn := positive_2 w u hu 0
  have hA : w (u k) ≤ max (w (u 0)) (w (u 1)) := by
    rcases hk with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hB : w (u l) ≤ max (w (u 2)) (w (u 3)) := by
    rcases hl with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hM : max (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) ≤ norm_sup w u :=
    max_le (max_le (each_entry_bounded_by w u 0) (each_entry_bounded_by w u 1))
      (max_le (each_entry_bounded_by w u 2) (each_entry_bounded_by w u 3))
  unfold min_pair_ratio
  rw [div_le_iff₀ (pow_pos hn 2), Valuation.map_mul]
  calc w (u k) * w (u l) ≤ max (w (u 0)) (w (u 1)) * max (w (u 2)) (w (u 3)) := mul_le_mul' hA hB
    _ = min (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) *
        max (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) := (min_mul_max _ _).symm
    _ ≤ min (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) * norm_sup w u := mul_le_mul' le_rfl hM
    _ = _ := by rw [pow_two, ← mul_assoc, div_mul_cancel₀ _ hn.ne']

theorem product_bound_with_cross_pair {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j k l : Fin 4)
    (hP : ∏ m, u m = u i * u j * (u k * u l)) (hr : w (u k * u l) / norm_sup w u ^ 2 ≤ min_pair_ratio w u) :
    w ((∏ m, u m) * derivative_ratio_valuation_dichotomy_main D (u i / u j) ^ 7) / norm_sup w u ^ 4 ≤
      max (min_pair_ratio w u * pair_sup D w u) (cross_pair_norm D w u) := by
  rw [product_times_power_valuation_identity D w u i j k l hP, mul_comm (min_pair_ratio w u)]
  exact le_max_of_le_left (mul_le_mul'
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))) hr)

theorem product_bound_with_pp {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j k l : Fin 4)
    (hP : ∏ m, u m = u i * u j * (u k * u l)) (hpp : pp D w u i j ≤ cross_pair_norm D w u)
    (hu : ∀ i, u i ≠ 0) :
    w ((∏ m, u m) * derivative_ratio_valuation_dichotomy_main D (u i / u j) ^ 7) / norm_sup w u ^ 4 ≤
      max (min_pair_ratio w u * pair_sup D w u) (cross_pair_norm D w u) := by
  rw [product_times_power_valuation_identity D w u i j k l hP]
  have hn := positive_2 w u hu 0
  have hr : w (u k * u l) / norm_sup w u ^ 2 ≤ 1 := by
    rw [div_le_one₀ (pow_pos hn 2), Valuation.map_mul, pow_two]
    exact mul_le_mul' (each_entry_bounded_by w u k) (each_entry_bounded_by w u l)
  exact le_max_of_le_right (by simpa using mul_le_mul' hpp hr)

theorem product_universal_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (i j : Fin 4) :
    w ((∏ m, u m) * derivative_ratio_valuation_dichotomy_main D (u i / u j) ^ 7) / norm_sup w u ^ 4 ≤
      max (min_pair_ratio w u * pair_sup D w u) (cross_pair_norm D w u) := by
  have height_zero_one_bound : pp D w u 0 1 ≤ cross_pair_norm D w u := le_max_left _ _
  have eval_sum_result : pp D w u 1 0 ≤ cross_pair_norm D w u := (pp_symmetry_nonvanishing_determinant_and_permutation_symmetry_4 D w u hu 1 0).trans_le height_zero_one_bound
  have h23 : pp D w u 2 3 ≤ cross_pair_norm D w u := le_max_right _ _
  have h32 : pp D w u 3 2 ≤ cross_pair_norm D w u := (pp_symmetry_nonvanishing_determinant_and_permutation_symmetry_4 D w u hu 3 2).trans_le h23
  have h_in_lattice := cross_pair_product_bound w u hu 0 2 (by simp) (by simp)
  have h_product_set_component := cross_pair_product_bound w u hu 0 3 (by simp) (by simp)
  have h_pow_le_7 := cross_pair_product_bound w u hu 1 2 (by simp) (by simp)
  have h_lattice_component := cross_pair_product_bound w u hu 1 3 (by simp) (by simp)
  fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk, Fin.isValue]
  all_goals first
    | (rw [div_self (hu _)]; simp [derivative_ratio_valuation_dichotomy_main])
    | (refine product_bound_with_pp D w u _ _ 2 3 ?_ height_zero_one_bound hu; simp only [Fin.prod_univ_four]; ring1)
    | (refine product_bound_with_pp D w u _ _ 2 3 ?_ eval_sum_result hu; simp only [Fin.prod_univ_four]; ring1)
    | (refine product_bound_with_pp D w u _ _ 0 1 ?_ h23 hu; simp only [Fin.prod_univ_four]; ring1)
    | (refine product_bound_with_pp D w u _ _ 0 1 ?_ h32 hu; simp only [Fin.prod_univ_four]; ring1)
    | (refine product_bound_with_cross_pair D w u _ _ 0 2 ?_ h_in_lattice; simp only [Fin.prod_univ_four]; ring1)
    | (refine product_bound_with_cross_pair D w u _ _ 0 3 ?_ h_product_set_component; simp only [Fin.prod_univ_four]; ring1)
    | (refine product_bound_with_cross_pair D w u _ _ 1 2 ?_ h_pow_le_7; simp only [Fin.prod_univ_four]; ring1)
    | (refine product_bound_with_cross_pair D w u _ _ 1 3 ?_ h_lattice_component; simp only [Fin.prod_univ_four]; ring1)

theorem sup_over_pairs_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) :
    w (∏ m, u m) * (Finset.univ.sup fun c : Fin 4 × Fin 4 => w (derivative_ratio_valuation_dichotomy_main D (u c.1 / u c.2))) ^ 7 /
      norm_sup w u ^ 4 ≤ max (min_pair_ratio w u * pair_sup D w u) (cross_pair_norm D w u) := by
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun c => w (derivative_ratio_valuation_dichotomy_main D (u c.1 / u c.2)))
  rw [hc]
  have := product_universal_bound D w u hu c.1 c.2
  rwa [Valuation.map_mul, Valuation.map_pow] at this

theorem zeta_twist_valuation_symmetry {F : Type} [Field F] (w : Valuation F Γ) (P : F) (N T E : Γ) (x y ζ : F)
    (hζ : w ζ = 1) (h : w (x + ζ * y) ≤ E) (hE : w P * E ^ 7 / N ≤ T) :
    max (w (P * x ^ 7) / N) T = max (w (P * y ^ 7) / N) T := by
  rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
  by_cases hxy : w x = w y
  · rw [hxy]
  · have hy' : w (ζ * y) = w y := by rw [Valuation.map_mul, hζ, one_mul]
    have hmax : w (x + ζ * y) = max (w x) (w y) := by
      rw [← hy']; exact w.map_add_of_distinct_val (by rwa [hy'])
    have hx : w x ≤ E := (le_max_left _ _).trans (hmax ▸ h)
    have hy : w y ≤ E := (le_max_right _ _).trans (hmax ▸ h)
    have mono : ∀ t, t ≤ E → w P * t ^ 7 / N ≤ T := fun t ht => le_trans (by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' ht 7)) le_rfl) hE
    rw [max_eq_right (mono _ hx), max_eq_right (mono _ hy)]

theorem max_product_identity (e n s j t : Γ) (hn : n ≤ e) (ht : s ^ 14 ≤ t) :
    max (max ((e * n) ^ 7) t) (max (s ^ 6 * j ^ 8) (j ^ 14)) =
      max (max ((e * n) ^ 7) t) (max j (max s n) ^ 14) := by
  have hp : ∀ a b : Γ, max a b ^ 14 = max (a ^ 14) (b ^ 14) := fun a b =>
    (pow_left_mono 14).map_max
  rw [hp, hp]
  have hnn : n ^ 14 ≤ (e * n) ^ 7 := by
    rw [mul_pow, show n ^ 14 = n ^ 7 * n ^ 7 by rw [← pow_add]]
    exact mul_le_mul' (pow_le_pow_left' hn 7) le_rfl
  have hsj : s ^ 6 * j ^ 8 ≤ max (s ^ 14) (j ^ 14) := by
    rcases le_total s j with h | h
    · calc s ^ 6 * j ^ 8 ≤ j ^ 6 * j ^ 8 := mul_le_mul' (pow_le_pow_left' h 6) le_rfl
        _ = j ^ 14 := by rw [← pow_add]
        _ ≤ _ := le_max_right _ _
    · calc s ^ 6 * j ^ 8 ≤ s ^ 6 * s ^ 8 := mul_le_mul' le_rfl (pow_le_pow_left' h 8)
        _ = s ^ 14 := by rw [← pow_add]
        _ ≤ _ := le_max_left _ _
  apply le_antisymm
  · apply max_le (le_max_left _ _)
    apply max_le
    · refine hsj.trans (max_le ?_ ?_)
      · exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_left le_rfl))
      · exact le_max_of_le_right (le_max_of_le_left le_rfl)
    · exact le_max_of_le_right (le_max_of_le_left le_rfl)
  · apply max_le (le_max_left _ _)
    apply max_le
    · exact le_max_of_le_right (le_max_right _ _)
    · apply max_le
      · exact le_max_of_le_left (le_max_of_le_right ht)
      · exact le_max_of_le_left (le_max_of_le_left hnn)

theorem positivity_nonvanishing_determinant_and_permutation_symmetry {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hu : ∀ i, u i ≠ 0) : 0 < min_pair_ratio w u := by
  have h0 := (Valuation.pos_iff w).mpr (hu 0)
  have h2 := (Valuation.pos_iff w).mpr (hu 2)
  unfold min_pair_ratio
  exact zero_lt_iff.mpr (div_ne_zero
    (lt_min (lt_max_of_lt_left h0) (lt_max_of_lt_left h2)).ne'
    (positive_2 w u hu 0).ne')

theorem derivation_valuation_bound_nonvanishing_determinant_and_permutation_symmetry_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (hs : min (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) ≤ w (u 0 + u 1)) :
    (min_pair_ratio w u * pair_sup D w u) ^ 14 ≤
      ((w (u 0 + u 1) / norm_sup w u) ^ 7 * pair_sup D w u ^ 2 / min_pair_ratio w u ^ 5) ^ 7 := by
  have eval2_homogeneous_scaling_compatible_embedding_lifting := positivity_nonvanishing_determinant_and_permutation_symmetry w u hu
  have h1 : min_pair_ratio w u ≤ w (u 0 + u 1) / norm_sup w u := by
    unfold min_pair_ratio; rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul' hs le_rfl
  have e1 : min_pair_ratio w u ^ 7 * pair_sup D w u ^ 2 / min_pair_ratio w u ^ 5 = (min_pair_ratio w u * pair_sup D w u) ^ 2 := by
    rw [show min_pair_ratio w u ^ 7 = min_pair_ratio w u ^ 5 * min_pair_ratio w u ^ 2 by rw [← pow_add], mul_assoc,
      mul_div_cancel_left₀ _ (pow_ne_zero 5 eval2_homogeneous_scaling_compatible_embedding_lifting.ne'), mul_pow]
  calc (min_pair_ratio w u * pair_sup D w u) ^ 14 = ((min_pair_ratio w u * pair_sup D w u) ^ 2) ^ 7 := by rw [← pow_mul]
    _ = (min_pair_ratio w u ^ 7 * pair_sup D w u ^ 2 / min_pair_ratio w u ^ 5) ^ 7 := by rw [e1]
    _ ≤ _ := pow_le_pow_left' (by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul' (mul_le_mul' (pow_le_pow_left' h1 7) le_rfl)                     le_rfl) 7

theorem valuation_max_le_sum {F : Type} [Field F] (w : Valuation F Γ) (a b : F)
    (h : w b ≤ w (a + b)) : max (w a) (w b) ≤ w (a + b) := by
  refine max_le ?_ h
  have := w.map_sub (a + b) b
  rw [add_sub_cancel_right] at this
  exact this.trans (max_le le_rfl h)

theorem valuation_strict_dominance_nonvanishing_determinant_and_permutation_symmetry {F : Type} [Field F] (w : Valuation F Γ) (a b : F)
    (h : w (a + b) < w a) : w b = w a := by
  by_contra kernel_nonzero_3
  rcases lt_or_gt_of_ne kernel_nonzero_3 with hlt | hgt
  · rw [w.map_add_eq_of_lt_left hlt] at h; exact lt_irrefl _ h
  · rw [w.map_add_eq_of_lt_right hgt] at h; exact lt_irrefl _ (h.trans hgt)

theorem derivation_min_max_condition {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (hn : cross_pair_norm D w u < pair_sup D w u)
    (hN : ¬ witt_congruence_pair D w u) :
    min (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) ≤ w (u 0 + u 1) := by
  have heq : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have h23 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination heq
  unfold witt_congruence_pair at hN
  push Not at hN
  by_cases h1 : w (u 0 + u 1) < w (u 1)
  · have h3 := hN hn h1
    refine min_le_of_right_le ?_
    have := valuation_max_le_sum w (u 2) (u 3) (by rw [h23, Valuation.map_neg]; exact h3)
    rwa [h23, Valuation.map_neg] at this
  · exact min_le_of_left_le (valuation_max_le_sum w (u 0) (u 1) (not_lt.mp h1))

theorem ratio_identity_nonvanishing_determinant_and_permutation_symmetry {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a b c d : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hab : a + b ≠ 0)
    (hsum : a + b + c + d = 0) :
    derivative_ratio_valuation_dichotomy_main D (a / c) = derivative_ratio_valuation_dichotomy_main D (a / b) * (b / (a + b)) - derivative_ratio_valuation_dichotomy_main D (c / d) * (d / (c + d)) := by
  rw [quotient_rule_nonvanishing_determinant_and_permutation_symmetry_3 D ha hc, quotient_rule_nonvanishing_determinant_and_permutation_symmetry_3 D ha hb, quotient_rule_nonvanishing_determinant_and_permutation_symmetry_3 D hc hd]
  obtain rfl : d = -(a + b + c) := by linear_combination hsum
  rw [show c + -(a + b + c) = -(a + b) by ring]
  have hab' : -(a + b) ≠ 0 := neg_ne_zero.mpr hab
  have habc : a + b + c ≠ 0 := fun h => hd (by rw [h, neg_zero])
  have hcab : c + a + b ≠ 0 := fun h => habc (by linear_combination h)
  unfold derivative_ratio_valuation_dichotomy_main
  simp only [map_neg, map_add]
  field_simp
  ring

theorem valuation_quotient_bound_nonvanishing_determinant_and_permutation_symmetry {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (x s : F)
    (hx : w x ≤ norm_sup w u) (hs : norm_sup w u ≤ w s) (hs0 : s ≠ 0) : w (x / s) ≤ 1 := by
  rw [map_div₀, div_le_one₀ ((Valuation.pos_iff w).mpr hs0)]
  exact hx.trans hs

theorem pp_max_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (i i' j j' : Fin 4)
    (hsum : u i + u i' + u j + u j' = 0) (hs : norm_sup w u ≤ w (u i + u i')) :
    pp D w u i j ≤ max (pp D w u i i') (pp D w u j j') := by
  have hn := positive_2 w u hu 0
  have hab : u i + u i' ≠ 0 := fun h => by
    rw [h, Valuation.map_zero] at hs; exact (not_le.mpr hn) hs
  have hcd : u j + u j' = -(u i + u i') := by linear_combination hsum
  have h_cast_nonneg : u j + u j' ≠ 0 := by rw [hcd]; exact neg_ne_zero.mpr hab
  have hs' : norm_sup w u ≤ w (u j + u j') := by rwa [hcd, Valuation.map_neg]
  have hX : w (u i * u j * (derivative_ratio_valuation_dichotomy_main D (u i / u i') * (u i' / (u i + u i'))) ^ 7) ≤
      w (u i * u i' * derivative_ratio_valuation_dichotomy_main D (u i / u i') ^ 7) := by
    have e : u i * u j * (derivative_ratio_valuation_dichotomy_main D (u i / u i') * (u i' / (u i + u i'))) ^ 7 =
        u i * u i' * derivative_ratio_valuation_dichotomy_main D (u i / u i') ^ 7 * (u j / (u i + u i') * (u i' / (u i + u i')) ^ 6) := by
      field_simp
    rw [e, Valuation.map_mul]
    refine mul_le_of_le_one_right' ?_
    rw [Valuation.map_mul, Valuation.map_pow]
    exact mul_le_one' (valuation_quotient_bound_nonvanishing_determinant_and_permutation_symmetry w u _ _ (each_entry_bounded_by w u j) hs hab)
      (pow_le_one' (valuation_quotient_bound_nonvanishing_determinant_and_permutation_symmetry w u _ _ (each_entry_bounded_by w u i') hs hab) 6)
  have hY : w (u i * u j * (derivative_ratio_valuation_dichotomy_main D (u j / u j') * (u j' / (u j + u j'))) ^ 7) ≤
      w (u j * u j' * derivative_ratio_valuation_dichotomy_main D (u j / u j') ^ 7) := by
    have e : u i * u j * (derivative_ratio_valuation_dichotomy_main D (u j / u j') * (u j' / (u j + u j'))) ^ 7 =
        u j * u j' * derivative_ratio_valuation_dichotomy_main D (u j / u j') ^ 7 * (u i / (u j + u j') * (u j' / (u j + u j')) ^ 6) := by
      field_simp
    rw [e, Valuation.map_mul]
    refine mul_le_of_le_one_right' ?_
    rw [Valuation.map_mul, Valuation.map_pow]
    exact mul_le_one' (valuation_quotient_bound_nonvanishing_determinant_and_permutation_symmetry w u _ _ (each_entry_bounded_by w u i) hs' h_cast_nonneg)
      (pow_le_one' (valuation_quotient_bound_nonvanishing_determinant_and_permutation_symmetry w u _ _ (each_entry_bounded_by w u j') hs' h_cast_nonneg) 6)
  have key : ∀ X Y : F, w (u i * u j * (X - Y) ^ 7) ≤
      max (w (u i * u j * X ^ 7)) (w (u i * u j * Y ^ 7)) := by
    intro X Y
    simp only [Valuation.map_mul, Valuation.map_pow]
    rcases le_total (w X) (w Y) with h | h
    · exact le_max_of_le_right (mul_le_mul' le_rfl
        (pow_le_pow_left' ((w.map_sub X Y).trans (max_le h le_rfl)) 7))
    · exact le_max_of_le_left (mul_le_mul' le_rfl
        (pow_le_pow_left' ((w.map_sub X Y).trans (max_le le_rfl h)) 7))
  have mono : Monotone fun x : Γ => x / norm_sup w u ^ 2 := fun a b h => by
    simp only [div_eq_mul_inv]; exact mul_le_mul' h le_rfl
  unfold pp
  rw [ratio_identity_nonvanishing_determinant_and_permutation_symmetry D (hu i) (hu i') (hu j) (hu j') hab hsum, ← mono.map_max]
  exact mono ((key _ _).trans (max_le_max hX hY))

theorem le_nonvanishing_determinant_and_permutation_symmetry {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (hs : norm_sup w u ≤ w (u 0 + u 1)) :
    pair_sup D w u ≤ cross_pair_norm D w u := by
  have kernel_nonzero_3 := hu.ne
  have heq : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have h23 : norm_sup w u ≤ w (u 2 + u 3) := by
    rwa [show u 2 + u 3 = -(u 0 + u 1) by linear_combination heq, Valuation.map_neg]
  have eval_sum_result : norm_sup w u ≤ w (u 1 + u 0) := by rwa [add_comm]
  have h32 : norm_sup w u ≤ w (u 3 + u 2) := by rwa [add_comm]
  have p_inverse_properties : pp D w u 0 1 ≤ cross_pair_norm D w u := le_max_left _ _
  have h_w_pos_2 : pp D w u 1 0 ≤ cross_pair_norm D w u := (pp_symmetry_nonvanishing_determinant_and_permutation_symmetry_4 D w u kernel_nonzero_3 1 0).trans_le p_inverse_properties
  have h_pp_eq_e2 : pp D w u 2 3 ≤ cross_pair_norm D w u := le_max_right _ _
  have h_sq_le_cube : pp D w u 3 2 ≤ cross_pair_norm D w u := (pp_symmetry_nonvanishing_determinant_and_permutation_symmetry_4 D w u kernel_nonzero_3 3 2).trans_le h_pp_eq_e2
  unfold pair_sup
  refine Finset.sup_le fun c _ => ?_
  obtain ⟨i, j⟩ := c
  fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk, Fin.isValue]
  all_goals first
    | (unfold pp; rw [div_self (kernel_nonzero_3 _)]; simp [derivative_ratio_valuation_dichotomy_main])
    | exact p_inverse_properties | exact h_w_pos_2 | exact h_pp_eq_e2 | exact h_sq_le_cube
    | exact (pp_max_bound D w u kernel_nonzero_3 0 1 2 3 (by linear_combination heq) hs).trans
        (max_le p_inverse_properties h_pp_eq_e2)
    | exact (pp_max_bound D w u kernel_nonzero_3 0 1 3 2 (by linear_combination heq) hs).trans
        (max_le p_inverse_properties h_sq_le_cube)
    | exact (pp_max_bound D w u kernel_nonzero_3 1 0 2 3 (by linear_combination heq) eval_sum_result).trans
        (max_le h_w_pos_2 h_pp_eq_e2)
    | exact (pp_max_bound D w u kernel_nonzero_3 1 0 3 2 (by linear_combination heq) eval_sum_result).trans
        (max_le h_w_pos_2 h_sq_le_cube)
    | exact (pp_max_bound D w u kernel_nonzero_3 2 3 0 1 (by linear_combination heq) h23).trans
        (max_le h_pp_eq_e2 p_inverse_properties)
    | exact (pp_max_bound D w u kernel_nonzero_3 2 3 1 0 (by linear_combination heq) h23).trans
        (max_le h_pp_eq_e2 h_w_pos_2)
    | exact (pp_max_bound D w u kernel_nonzero_3 3 2 0 1 (by linear_combination heq) h32).trans
        (max_le h_sq_le_cube p_inverse_properties)
    | exact (pp_max_bound D w u kernel_nonzero_3 3 2 1 0 (by linear_combination heq) h32).trans
        (max_le h_sq_le_cube h_w_pos_2)

theorem valuation_sup_bound_nonvanishing_determinant_and_permutation_symmetry {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    w (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ≤ Finset.univ.sup fun c : Fin 4 × Fin 4 => w (derivative_ratio_valuation_dichotomy_main D (u c.1 / u c.2)) :=
  Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w (derivative_ratio_valuation_dichotomy_main D (u c.1 / u c.2))) (Finset.mem_univ (i, j))

theorem valuation_product_bound_nonvanishing_determinant_and_permutation_symmetry {F : Type} [Field F] (w : Valuation F Γ) (t e : F) (N E : Γ)
    (ht : w t ≤ N) (he : w e ≤ E) : w (t * e) ≤ E * N := by
  rw [Valuation.map_mul, mul_comm]; exact mul_le_mul' he ht

theorem algebraic_fraction_identity_nonvanishing_determinant_and_permutation_symmetry {F : Type} [Field F] (a0 a1 a2 a3 h_zero_smul L1 L2 pade_approximation_main M0 gram_determinant_properties M2 nilpotent_matrix_norm_bounds : F)
    (h : a0 + a1 + a2 + a3 = 0) (h3 : a3 ≠ 0) :
    ((pade_approximation_main - L1) * (M0 - gram_determinant_properties) - (h_zero_smul - L1) * (nilpotent_matrix_norm_bounds - gram_determinant_properties)) / 2 + a2 / a3 * (((L2 - L1) * (M0 - gram_determinant_properties) - (h_zero_smul -
        L1) * (M2 - gram_determinant_properties)) / 2) =
      (a1 * ((L1 - pade_approximation_main) * (M0 - nilpotent_matrix_norm_bounds) - (h_zero_smul - pade_approximation_main) * (gram_determinant_properties - nilpotent_matrix_norm_bounds)) / 2 + a2 * ((L2 - pade_approximation_main) * (M0 - nilpotent_matrix_norm_bounds) -
          (h_zero_smul - pade_approximation_main) * (M2 - nilpotent_matrix_norm_bounds)) / 2 -
        a0 * ((h_zero_smul - pade_approximation_main) * (gram_determinant_properties - nilpotent_matrix_norm_bounds) - (L1 - pade_approximation_main) * (M0 - nilpotent_matrix_norm_bounds)) / 2 - a2 * ((L2 - pade_approximation_main) * (gram_determinant_properties - nilpotent_matrix_norm_bounds) -
            (L1 - pade_approximation_main) * (M2 - nilpotent_matrix_norm_bounds)) / 2) / a3 := by
  obtain rfl : a0 = -(a1 + a2 + a3) := by linear_combination h
  field_simp
  ring

theorem is_perm_composition_nonvanishing_determinant_and_permutation_symmetry {F : Type} [Field F] (u : Fin 4 → F) :
    swap_last_two u = u ∘ (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3 :
      Equiv.Perm (Fin 4)) := by
  funext i
  fin_cases i <;> simp [swap_last_two, Equiv.swap_apply_of_ne_of_ne]

theorem perm_invariant_nonvanishing_determinant_and_permutation_symmetry_3 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    norm_sup w (swap_last_two u) = norm_sup w u := by
  rw [is_perm_composition_nonvanishing_determinant_and_permutation_symmetry, permutation_invariant_nonvanishing_determinant_and_permutation_symmetry]

theorem product_perm_invariant {F : Type} [Field F] (u : Fin 4 → F) :
    ∏ m, swap_last_two u m = ∏ m, u m := by
  simp [swap_last_two, Fin.prod_univ_four]; ring

theorem valuation_bound_under_negation_condition {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (hn : cross_pair_norm D w u < pair_sup D w u)
    (hN : ¬ witt_congruence_pair D w u) :
    key_bound D w δ u = max (max ((pair_sup D w u * cross_pair_norm D w u) ^ 7)
      (((w (u 0 + u 1) / norm_sup w u) ^ 7 * pair_sup D w u ^ 2 / min_pair_ratio w u ^ 5) ^ 7))
      (max (case_bound D w δ u) (max (min_pair_ratio w u * pair_sup D w u) (cross_pair_norm D w u)) ^ 14) := by
  unfold key_bound
  exact max_product_identity _ _ _ _ _ hn.le
    (derivation_valuation_bound_nonvanishing_determinant_and_permutation_symmetry_3 D w u hu.ne (derivation_min_max_condition D w u hu hn hN))

theorem valuation_sum_bound_linear_combination {F : Type} [Field F] (w : Valuation F Γ) (x y L1 L2 pade_approximation_main gram_determinant_properties M2 nilpotent_matrix_norm_bounds : F)
    (E : Γ) (hx : w (x - ((L1 - pade_approximation_main) * (M2 - nilpotent_matrix_norm_bounds) - (L2 - pade_approximation_main) * (gram_determinant_properties - nilpotent_matrix_norm_bounds)) / 2) ≤ E)
    (hy : w (y - ((L1 - L2) * (nilpotent_matrix_norm_bounds - M2) - (pade_approximation_main - L2) * (gram_determinant_properties - M2)) / 2) ≤ E) :
    w (x + 1 * y) ≤ E := by
  rw [show x + 1 * y = (x - ((L1 - pade_approximation_main) * (M2 - nilpotent_matrix_norm_bounds) - (L2 - pade_approximation_main) * (gram_determinant_properties - nilpotent_matrix_norm_bounds)) / 2) +
    (y - ((L1 - L2) * (nilpotent_matrix_norm_bounds - M2) - (pade_approximation_main - L2) * (gram_determinant_properties - M2)) / 2) by ring]
  exact Valuation.map_add_le w hx hy

theorem valuation_bound_with_cubic_coefficients {F : Type} [Field F] (w : Valuation F Γ)
    (x y p1 p2 r1 r2 a0 a1 a2 a3 h_zero_smul L1 L2 pade_approximation_main M0 gram_determinant_properties M2 nilpotent_matrix_norm_bounds : F) (E : Γ)
    (h : a0 + a1 + a2 + a3 = 0) (h3 : a3 ≠ 0) (hζ : w (a2 / a3) = 1)
    (ha0 : w a0 ≤ w a3) (imaginary_part_inequality : w a1 ≤ w a3) (main_implication_one_holds_number_theoretic_transfer : w a2 ≤ w a3)
    (hx : w (x - ((pade_approximation_main - L1) * (M0 - gram_determinant_properties) - (h_zero_smul - L1) * (nilpotent_matrix_norm_bounds - gram_determinant_properties)) / 2) ≤ E)
    (hy : w (y - ((L2 - L1) * (M0 - gram_determinant_properties) - (h_zero_smul - L1) * (M2 - gram_determinant_properties)) / 2) ≤ E)
    (hp1 : w (p1 - ((L1 - pade_approximation_main) * (M0 - nilpotent_matrix_norm_bounds) - (h_zero_smul - pade_approximation_main) * (gram_determinant_properties - nilpotent_matrix_norm_bounds)) / 2) ≤ E)
    (hp2 : w (p2 - ((L2 - pade_approximation_main) * (M0 - nilpotent_matrix_norm_bounds) - (h_zero_smul - pade_approximation_main) * (M2 - nilpotent_matrix_norm_bounds)) / 2) ≤ E)
    (hr1 : w (r1 - ((h_zero_smul - pade_approximation_main) * (gram_determinant_properties - nilpotent_matrix_norm_bounds) - (L1 - pade_approximation_main) * (M0 - nilpotent_matrix_norm_bounds)) / 2) ≤ E)
    (norm_inv_two_real_le_one : w (r2 - ((L2 - pade_approximation_main) * (gram_determinant_properties - nilpotent_matrix_norm_bounds) - (L1 - pade_approximation_main) * (M2 - nilpotent_matrix_norm_bounds)) / 2) ≤ E)
    (from_membership : w (a1 * p1 + a2 * p2) ≤ E * w a3) (transfer_prop_a : w (a0 * r1 + a2 * r2) ≤ E * w a3) :
    w (x + a2 / a3 * y) ≤ E := by
  have fiber_product_construction := algebraic_fraction_identity_nonvanishing_determinant_and_permutation_symmetry a0 a1 a2 a3 h_zero_smul L1 L2 pade_approximation_main M0 gram_determinant_properties M2 nilpotent_matrix_norm_bounds h h3
  rw [show x + a2 / a3 * y = (x - ((pade_approximation_main - L1) * (M0 - gram_determinant_properties) - (h_zero_smul - L1) * (nilpotent_matrix_norm_bounds - gram_determinant_properties)) / 2) +
      a2 / a3 * (y - ((L2 - L1) * (M0 - gram_determinant_properties) - (h_zero_smul - L1) * (M2 - gram_determinant_properties)) / 2) +
      ((a1 * p1 + a2 * p2) - a1 * (p1 - ((L1 - pade_approximation_main) * (M0 - nilpotent_matrix_norm_bounds) - (h_zero_smul - pade_approximation_main) * (gram_determinant_properties - nilpotent_matrix_norm_bounds)) / 2) -
        a2 * (p2 - ((L2 - pade_approximation_main) * (M0 - nilpotent_matrix_norm_bounds) - (h_zero_smul - pade_approximation_main) * (M2 - nilpotent_matrix_norm_bounds)) / 2) - (a0 * r1 + a2 * r2) +
        a0 * (r1 - ((h_zero_smul - pade_approximation_main) * (gram_determinant_properties - nilpotent_matrix_norm_bounds) - (L1 - pade_approximation_main) * (M0 - nilpotent_matrix_norm_bounds)) / 2) +
        a2 * (r2 - ((L2 - pade_approximation_main) * (gram_determinant_properties - nilpotent_matrix_norm_bounds) - (L1 - pade_approximation_main) * (M2 - nilpotent_matrix_norm_bounds)) / 2)) / a3 by
      linear_combination fiber_product_construction]
  have hpos : 0 < w a3 := (Valuation.pos_iff w).mpr h3
  refine Valuation.map_add_le w (Valuation.map_add_le w hx ?_) ?_
  · rw [Valuation.map_mul, hζ, one_mul]; exact hy
  · rw [map_div₀, div_le_iff₀ hpos]
    refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_sub_le w
      (Valuation.map_sub_le w (Valuation.map_sub_le w from_membership ?_) ?_) transfer_prop_a) ?_) ?_
    · exact valuation_product_bound_nonvanishing_determinant_and_permutation_symmetry w _ _ _ _ imaginary_part_inequality hp1
    · exact valuation_product_bound_nonvanishing_determinant_and_permutation_symmetry w _ _ _ _ main_implication_one_holds_number_theoretic_transfer hp2
    · exact valuation_product_bound_nonvanishing_determinant_and_permutation_symmetry w _ _ _ _ ha0 hr1
    · exact valuation_product_bound_nonvanishing_determinant_and_permutation_symmetry w _ _ _ _ main_implication_one_holds_number_theoretic_transfer norm_inv_two_real_le_one

theorem swap_invariance_of_negation {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (v : Fin 4 → F) (hA : polynomial_data_structure) (boolean_component_weight : sub_equiv_inductive D v)
    (hw : w 2 < 1) (hap : approximation_sequence 2 w δ) (hfr : q_add_mul_structure w δ q) (hn : cross_pair_norm D w v < pair_sup D w v)
    (hN : ¬ witt_congruence_pair D w v) : key_bound D w δ (v ∘ Equiv.swap 2 3) = key_bound D w δ v := by
  have kernel_nonzero_3 := boolean_component_weight.ne
  have heq : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using boolean_component_weight.eq
  have e0 : (v ∘ Equiv.swap 2 3) 0 = v 0 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have e1 : (v ∘ Equiv.swap 2 3) 1 = v 1 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have e2 : (v ∘ Equiv.swap 2 3) 2 = v 3 := by simp
  have ratio_bilinear_derivation_difference : (v ∘ Equiv.swap 2 3) 3 = v 2 := by simp
  have hv' : sub_equiv_inductive D (v ∘ Equiv.swap 2 3) := (permutation_invariance_triple D w v (Equiv.swap 2 3)).2.2 boolean_component_weight
  have hnA : norm_sup w (v ∘ Equiv.swap 2 3) = norm_sup w v := permutation_invariant_nonvanishing_determinant_and_permutation_symmetry w v _
  have hep : pair_sup D w (v ∘ Equiv.swap 2 3) = pair_sup D w v := (permutation_invariance_triple D w v (Equiv.swap 2 3)).1
  have perm_valuation_pair : pp D w (v ∘ Equiv.swap 2 3) 0 1 = pp D w v 0 1 := by unfold pp; rw [e0, e1, hnA]
  have h_prime_cases : pp D w (v ∘ Equiv.swap 2 3) 2 3 = pp D w v 2 3 := by
    rw [← pp_symmetry_nonvanishing_determinant_and_permutation_symmetry_4 D w v kernel_nonzero_3 3 2]; unfold pp; rw [e2, ratio_bilinear_derivation_difference, hnA]
  have hnn : cross_pair_norm D w (v ∘ Equiv.swap 2 3) = cross_pair_norm D w v := by unfold cross_pair_norm; rw [perm_valuation_pair, h_prime_cases]
  have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio w (v ∘ Equiv.swap 2 3) = min_pair_ratio w v := by
    unfold min_pair_ratio; rw [e0, e1, e2, ratio_bilinear_derivation_difference, hnA, max_comm (w (v 3))]
  have H_product_rule : ∏ m, (v ∘ Equiv.swap 2 3) m = ∏ m, v m := by
    rw [Fin.prod_univ_four, Fin.prod_univ_four, e0, e1, e2, ratio_bilinear_derivation_difference]; ring
  have h23 : v 2 + v 3 = -(v 0 + v 1) := by linear_combination heq
  have hN' : ¬ witt_congruence_pair D w (v ∘ Equiv.swap 2 3) := by
    intro h
    apply hN
    unfold witt_congruence_pair at h ⊢
    rw [hnn, hep, e0, e1, ratio_bilinear_derivation_difference] at h
    refine ⟨h.1, h.2.1, ?_⟩
    have : w (v 2 + v 3) < w (v 2) := by rw [h23, Valuation.map_neg]; exact h.2.2
    rw [valuation_strict_dominance_nonvanishing_determinant_and_permutation_symmetry w (v 2) (v 3) this]; exact h.2.2
  have hn' : cross_pair_norm D w (v ∘ Equiv.swap 2 3) < pair_sup D w (v ∘ Equiv.swap 2 3) := by
    rw [hnn, hep]; exact hn
  rw [valuation_bound_under_negation_condition D w δ _ hv' hn' hN', valuation_bound_under_negation_condition D w δ v boolean_component_weight hn hN,
    hep, hnn, eval2_homogeneous_scaling_compatible_embedding_lifting, hnA, e0, e1]
  suffices hjs : max (case_bound D w δ (v ∘ Equiv.swap 2 3)) (max (min_pair_ratio w v * pair_sup D w v) (cross_pair_norm D w v)) =
      max (case_bound D w δ v) (max (min_pair_ratio w v * pair_sup D w v) (cross_pair_norm D w v)) by rw [hjs]
  have sym_implies := sup_over_pairs_bound D w v kernel_nonzero_3
  unfold case_bound
  rw [if_neg hN', if_neg hN, e0, hnA]
  by_cases h0 : w (v 0) = norm_sup w v
  · rw [if_pos h0, if_pos h0]
    unfold product_weight
    rw [H_product_rule, hnA, e1, e2, ratio_bilinear_derivation_difference]
    refine (zeta_twist_valuation_symmetry w _ _ _ _ _ _ 1 (by simp) ?_ sym_implies).symm
    have h1 := valuation_bound_with_ratios D w δ hap (kernel_nonzero_3 1) (kernel_nonzero_3 2) (kernel_nonzero_3 3)
    have h2 := valuation_bound_with_ratios D w δ hap (kernel_nonzero_3 1) (kernel_nonzero_3 3) (kernel_nonzero_3 2)
    exact valuation_sum_bound_linear_combination w _ _ _ _ _ _ _ _ _
      (h1.trans (max_le (valuation_sup_bound_nonvanishing_determinant_and_permutation_symmetry D w v 1 3) (valuation_sup_bound_nonvanishing_determinant_and_permutation_symmetry D w v 2 3)))
      (h2.trans (max_le (valuation_sup_bound_nonvanishing_determinant_and_permutation_symmetry D w v 1 2) (valuation_sup_bound_nonvanishing_determinant_and_permutation_symmetry D w v 3 2)))
  · rw [if_neg h0, if_neg h0]
    have h_finite_family : w (v 0) < norm_sup w v := lt_of_le_of_ne (each_entry_bounded_by w v 0) h0
    have hlt : w (v 0 + v 1) < norm_sup w v := by
      by_contra hc
      exact (not_le.mpr hn) (le_nonvanishing_determinant_and_permutation_symmetry D w v boolean_component_weight (not_lt.mp hc))
    have h_valuation_bound_10 : w (v 1) < norm_sup w v := by
      refine lt_of_le_of_ne (each_entry_bounded_by w v 1) fun h1 => ?_
      rw [w.map_add_eq_of_lt_right (h1 ▸ h_finite_family)] at hlt
      exact lt_irrefl _ (h1 ▸ hlt)
    have kronecker_delta_bound_4 : w (v 2 + v 3) < norm_sup w v := by rw [h23, Valuation.map_neg]; exact hlt
    have ratio_maps_to_one : w (v 2) = norm_sup w v ∧ w (v 3) = norm_sup w v := by
      obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
        Finset.univ_nonempty (fun i => w (v i))
      change norm_sup w v = w (v i) at hi
      fin_cases i <;> simp only [Fin.reduceFinMk, Fin.isValue] at hi
      · exact absurd hi.symm (ne_of_lt h_finite_family)
      · exact absurd hi.symm (ne_of_lt h_valuation_bound_10)
      · refine ⟨hi.symm, ?_⟩
        by_contra h3
        have h_g3_fixed : w (v 3) < w (v 2) := hi ▸ lt_of_le_of_ne (each_entry_bounded_by w v 3) h3
        rw [w.map_add_eq_of_lt_left h_g3_fixed, ← hi] at kronecker_delta_bound_4
        exact lt_irrefl _ kronecker_delta_bound_4
      · refine ⟨?_, hi.symm⟩
        by_contra h2
        have h2' : w (v 2) < w (v 3) := hi ▸ lt_of_le_of_ne (each_entry_bounded_by w v 2) h2
        rw [w.map_add_eq_of_lt_right h2', ← hi] at kronecker_delta_bound_4
        exact lt_irrefl _ kronecker_delta_bound_4
    have h_pos_val : 0 < w (v 3) := (Valuation.pos_iff w).mpr (kernel_nonzero_3 3)
    have idempotent_commutes_with_a : product_weight D w δ (swap_last_two v) =
        w ((∏ m, v m) * delta_symbol_half D δ (v 3 / v 1) (v 0 / v 1) ^ 7) / norm_sup w v ^ 4 := by
      unfold product_weight; rw [product_perm_invariant, perm_invariant_nonvanishing_determinant_and_permutation_symmetry_3]; rfl
    have ea' : product_weight D w δ (swap_last_two (v ∘ Equiv.swap 2 3)) =
        w ((∏ m, v m) * delta_symbol_half D δ (v 2 / v 1) (v 0 / v 1) ^ 7) / norm_sup w v ^ 4 := by
      unfold product_weight; rw [product_perm_invariant, perm_invariant_nonvanishing_determinant_and_permutation_symmetry_3, H_product_rule, hnA]; rfl
    rw [idempotent_commutes_with_a, ea']
    have hζ : w (v 2 / v 3) = 1 := by
      rw [map_div₀, ratio_maps_to_one.1, ratio_maps_to_one.2, div_self (positive_2 w v kernel_nonzero_3 0).ne']
    refine (zeta_twist_valuation_symmetry w _ _ _ _ _ _ (v 2 / v 3) hζ ?_ sym_implies).symm
    have product_le_c_m_sq_both_le_m : w (v 1 * delta_symbol_half D δ (v 1 / v 3) (v 0 / v 3) + v 2 * delta_symbol_half D δ (v 2 / v 3) (v 0 / v 3)) ≤
        w (v 3 * derivative_ratio_valuation_dichotomy_main D (v 0 / v 3)) := by
      have := hA.2.2.1 K F D (v ∘ Equiv.swap 0 2) ((permutation_invariance_triple D w v _).2.2 boolean_component_weight) w δ q hw hap hfr
        (by rw [permutation_invariant_nonvanishing_determinant_and_permutation_symmetry]; simpa [Equiv.swap_apply_of_ne_of_ne] using ratio_maps_to_one.2)
      simpa [Equiv.swap_apply_of_ne_of_ne] using this.1
    have product_le_c_m_sq_one_le_cm : w (v 0 * delta_symbol_half D δ (v 0 / v 3) (v 1 / v 3) + v 2 * delta_symbol_half D δ (v 2 / v 3) (v 1 / v 3)) ≤
        w (v 3 * derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)) := by
      have := hA.2.2.1 K F D
        (v ∘ (Equiv.swap (0 : Fin 4) 1 * Equiv.swap (0 : Fin 4) 2 : Equiv.Perm (Fin 4)))
        ((permutation_invariance_triple D w v _).2.2 boolean_component_weight) w δ q hw hap hfr
        (by rw [permutation_invariant_nonvanishing_determinant_and_permutation_symmetry]; simpa [Equiv.swap_apply_of_ne_of_ne] using ratio_maps_to_one.2)
      simpa [Equiv.swap_apply_of_ne_of_ne] using this.1
    have hx := valuation_bound_with_ratios D w δ hap (kernel_nonzero_3 3) (kernel_nonzero_3 0) (kernel_nonzero_3 1)
    have hy := valuation_bound_with_ratios D w δ hap (kernel_nonzero_3 2) (kernel_nonzero_3 0) (kernel_nonzero_3 1)
    have g23_has_valuation_one := valuation_bound_with_ratios D w δ hap (kernel_nonzero_3 1) (kernel_nonzero_3 0) (kernel_nonzero_3 3)
    have product_le_exponential := valuation_bound_with_ratios D w δ hap (kernel_nonzero_3 2) (kernel_nonzero_3 0) (kernel_nonzero_3 3)
    have c1 := valuation_bound_with_ratios D w δ hap (kernel_nonzero_3 0) (kernel_nonzero_3 1) (kernel_nonzero_3 3)
    have c2 := valuation_bound_with_ratios D w δ hap (kernel_nonzero_3 2) (kernel_nonzero_3 1) (kernel_nonzero_3 3)
    have h_scaled_bound_5 : ∀ i, w (v i) ≤ w (v 3) := fun i => ratio_maps_to_one.2 ▸ each_entry_bounded_by w v i
    have lo := valuation_sup_bound_nonvanishing_determinant_and_permutation_symmetry D w v
    exact valuation_bound_with_cubic_coefficients w _ _ _ _ _ _ (v 0) (v 1) (v 2) (v 3) _ _ _ _ _ _ _ _ _ heq (kernel_nonzero_3 3) hζ
      (h_scaled_bound_5 0) (h_scaled_bound_5 1) (h_scaled_bound_5 2) (hx.trans (max_le (lo 3 1) (lo 0 1)))
      (hy.trans (max_le (lo 2 1) (lo 0 1))) (g23_has_valuation_one.trans (max_le (lo 1 3) (lo 0 3)))
      (product_le_exponential.trans (max_le (lo 2 3) (lo 0 3))) (c1.trans (max_le (lo 0 3) (lo 1 3)))
      (c2.trans (max_le (lo 2 3) (lo 1 3)))
      (product_le_c_m_sq_both_le_m.trans (by rw [Valuation.map_mul, mul_comm]; exact mul_le_mul' (lo 0 3) le_rfl))
      (product_le_c_m_sq_one_le_cm.trans (by rw [Valuation.map_mul, mul_comm]; exact mul_le_mul' (lo 1 3) le_rfl))

theorem max_inequality_valuation_parameters (pair_sup normed_field_to_absolute_value_eq_norm product_cardinality_term τ j : Γ) (kernel_nonzero_3 : normed_field_to_absolute_value_eq_norm ≤ pair_sup) (hs1 : product_cardinality_term ≤ 1) (hτ : τ ≤ product_cardinality_term)
    (hs0 : product_cardinality_term ≠ 0) (hj : j ≤ max normed_field_to_absolute_value_eq_norm ((τ / product_cardinality_term) ^ 7 * (product_cardinality_term * pair_sup))) :
    max ((product_cardinality_term * pair_sup) ^ 6 * j ^ 8) (j ^ 14) ≤ max ((pair_sup * normed_field_to_absolute_value_eq_norm) ^ 7) ((τ ^ 7 * pair_sup ^ 2 / product_cardinality_term ^ 5) ^ 7) := by
  have h0 : 0 < product_cardinality_term := zero_lt_iff.2 hs0
  obtain ⟨ρ, rfl⟩ : ∃ ρ, τ = ρ * product_cardinality_term := ⟨τ / product_cardinality_term, (div_mul_cancel₀ τ hs0).symm⟩
  have rho_cont_diff : ρ ≤ 1 := by
    have : ρ * product_cardinality_term ≤ 1 * product_cardinality_term := by rwa [one_mul]
    exact (mul_le_mul_iff_of_pos_right h0).1 this
  have hq : ρ * product_cardinality_term / product_cardinality_term = ρ := by field_simp
  have hT : ((ρ * product_cardinality_term) ^ 7 * pair_sup ^ 2 / product_cardinality_term ^ 5) ^ 7 = (ρ ^ 7) ^ 7 * (product_cardinality_term * pair_sup) ^ 14 := by field_simp
  rw [hq] at hj
  rw [hT]
  have orthogonal_bracket_yields_scalar : product_cardinality_term * pair_sup ≤ pair_sup := by simpa using mul_le_mul_left hs1 pair_sup
  rcases le_max_iff.1 hj with h | h
  · apply le_max_of_le_left
    apply max_le
    · calc (product_cardinality_term * pair_sup) ^ 6 * j ^ 8 ≤ pair_sup ^ 6 * (normed_field_to_absolute_value_eq_norm ^ 7 * normed_field_to_absolute_value_eq_norm) := by
            rw [← pow_succ]; exact mul_le_mul' (pow_le_pow_left' orthogonal_bracket_yields_scalar 6) (pow_le_pow_left' h 8)
        _ ≤ pair_sup ^ 6 * (normed_field_to_absolute_value_eq_norm ^ 7 * pair_sup) := mul_le_mul_right (mul_le_mul_right kernel_nonzero_3 _) _
        _ = (pair_sup * normed_field_to_absolute_value_eq_norm) ^ 7 := by field_simp
    · calc j ^ 14 ≤ normed_field_to_absolute_value_eq_norm ^ 7 * normed_field_to_absolute_value_eq_norm ^ 7 := by rw [← pow_add]; exact pow_le_pow_left' h 14
        _ ≤ pair_sup ^ 7 * normed_field_to_absolute_value_eq_norm ^ 7 := mul_le_mul_left (pow_le_pow_left' kernel_nonzero_3 7) _
        _ = (pair_sup * normed_field_to_absolute_value_eq_norm) ^ 7 := (mul_pow _ _ _).symm
  · apply le_max_of_le_right
    have hr : ρ ^ 7 ≤ 1 := pow_le_one' rho_cont_diff 7
    apply max_le
    · calc (product_cardinality_term * pair_sup) ^ 6 * j ^ 8 ≤ (product_cardinality_term * pair_sup) ^ 6 * (ρ ^ 7 * (product_cardinality_term * pair_sup)) ^ 8 :=
            mul_le_mul_right (pow_le_pow_left' h 8) _
        _ = (ρ ^ 7) ^ 7 * (ρ ^ 7 * (product_cardinality_term * pair_sup) ^ 14) := by field_simp
        _ ≤ (ρ ^ 7) ^ 7 * (1 * (product_cardinality_term * pair_sup) ^ 14) := mul_le_mul_right (mul_le_mul_left hr _) _
        _ = (ρ ^ 7) ^ 7 * (product_cardinality_term * pair_sup) ^ 14 := by rw [one_mul]
    · calc j ^ 14 ≤ (ρ ^ 7 * (product_cardinality_term * pair_sup)) ^ 14 := pow_le_pow_left' h 14
        _ = (ρ ^ 7) ^ 7 * ((ρ ^ 7) ^ 7 * (product_cardinality_term * pair_sup) ^ 14) := by field_simp
        _ ≤ 1 * ((ρ ^ 7) ^ 7 * (product_cardinality_term * pair_sup) ^ 14) := mul_le_mul_left (pow_le_one' hr 7) _
        _ = (ρ ^ 7) ^ 7 * (product_cardinality_term * pair_sup) ^ 14 := one_mul _

theorem valuation_product_bound_with_min (a c t n h_val_param h_valuation_param h_valuation_product w_gamma W pair_sup normed_field_to_absolute_value_eq_norm : Γ) (ha : a ≠ 0) (hc : c ≠ 0)
    (hn : n = max a c) (perm_valuation_pair : a * a * h_val_param ^ 7 / n ^ 2 ≤ normed_field_to_absolute_value_eq_norm)
    (h_prime_cases : c * c * h_valuation_param ^ 7 / n ^ 2 ≤ normed_field_to_absolute_value_eq_norm) (ne_proof : a * c * h_valuation_product ^ 7 / n ^ 2 ≤ pair_sup)
    (h_extra_21 : a * c * w_gamma ^ 7 / n ^ 2 ≤ pair_sup) (hr1 : a * h_val_param ≤ max (c * h_valuation_param) (t * w_gamma))
    (norm_inv_two_real_le_one : c * h_valuation_param ≤ max (a * h_val_param) (t * w_gamma))
    (hW : a * c ^ 2 * W ≤
      max (max (c * a * h_val_param) (c ^ 2 * h_valuation_param)) (max (t * c * w_gamma) (t * c * h_valuation_product))) :
    a * a * c * c * W ^ 7 * n ^ 3 ≤
      max normed_field_to_absolute_value_eq_norm ((t / n / (min a c / n)) ^ 7 * (min a c / n * pair_sup)) := by
  have ha0 : 0 < a := zero_lt_iff.2 ha
  have hc0 : 0 < c := zero_lt_iff.2 hc
  have quadratic_form_real_part_nonnegativity : n ≠ 0 := (lt_of_lt_of_le ha0 (hn ▸ le_max_left a c)).ne'
  have hm0 : min a c ≠ 0 := by rcases min_choice a c with h | h <;> rw [h] <;> assumption
  have hm : a * c = n * min a c := by
    rcases le_total a c with h | h
    · rw [hn, max_eq_right h, min_eq_left h, mul_comm]
    · rw [hn, max_eq_left h, min_eq_right h]
  have h_poly_bound_3 : ∀ O, a * c * O ^ 7 / n ^ 2 ≤ pair_sup → a * c ^ 2 * W ≤ t * c * O →
      a * a * c * c * W ^ 7 * n ^ 3 ≤ (t / n / (min a c / n)) ^ 7 * (min a c / n * pair_sup) := by
    intro O hO h
    have h1 : a * c * W ≤ t * O := by
      have : a * c * W * c ≤ t * O * c := by
        calc a * c * W * c = a * c ^ 2 * W := by rw [sq]; ac_rfl
          _ ≤ t * c * O := h
          _ = t * O * c := mul_right_comm _ _ _
      exact (mul_le_mul_iff_of_pos_right hc0).1 this
    calc a * a * c * c * W ^ 7 * n ^ 3 = (a * c * W) ^ 7 * n ^ 3 / (a ^ 5 * c ^ 5) := by
          field_simp
      _ ≤ (t * O) ^ 7 * n ^ 3 / (a ^ 5 * c ^ 5) := by gcongr; exact zero_le
      _ = t ^ 7 * (a * c * O ^ 7 / n ^ 2) * n ^ 5 / (a * c) ^ 6 := by field_simp
      _ ≤ t ^ 7 * pair_sup * n ^ 5 / (a * c) ^ 6 := by gcongr; exact zero_le
      _ = (t / n / (min a c / n)) ^ 7 * (min a c / n * pair_sup) := by rw [hm]; field_simp
  have small_valuation_implies_zero_valuation_derivation_core : n = c → c * W ≤ h_val_param → a * a * c * c * W ^ 7 * n ^ 3 ≤ normed_field_to_absolute_value_eq_norm := by
    intro hnc h
    calc a * a * c * c * W ^ 7 * n ^ 3 = a * a * (c * W) ^ 7 / n ^ 2 := by rw [hnc]; field_simp
      _ ≤ a * a * h_val_param ^ 7 / n ^ 2 := by gcongr; exact zero_le
      _ ≤ normed_field_to_absolute_value_eq_norm := perm_valuation_pair
  have transcendence_basis_nonzero_aeval : n = a → a * W ≤ h_valuation_param → a * a * c * c * W ^ 7 * n ^ 3 ≤ normed_field_to_absolute_value_eq_norm := by
    intro hna h
    calc a * a * c * c * W ^ 7 * n ^ 3 = c * c * (a * W) ^ 7 / n ^ 2 := by rw [hna]; field_simp
      _ ≤ c * c * h_valuation_param ^ 7 / n ^ 2 := by gcongr; exact zero_le
      _ ≤ normed_field_to_absolute_value_eq_norm := h_prime_cases
  have combined_param : a * c ^ 2 * W ≤ c * a * h_val_param → c * W ≤ h_val_param := fun h =>
    (mul_le_mul_iff_of_pos_right (zero_lt_iff.2 (mul_ne_zero ha hc))).1
      (by calc c * W * (a * c) = a * c ^ 2 * W := by rw [sq]; ac_rfl
            _ ≤ c * a * h_val_param := h
            _ = h_val_param * (a * c) := by ac_rfl)
  have tower_height_base : a * c ^ 2 * W ≤ c ^ 2 * h_valuation_param → a * W ≤ h_valuation_param := fun h =>
    (mul_le_mul_iff_of_pos_right (zero_lt_iff.2 (pow_ne_zero 2 hc))).1
      (by calc a * W * c ^ 2 = a * c ^ 2 * W := by ac_rfl
            _ ≤ c ^ 2 * h_valuation_param := h
            _ = h_valuation_param * c ^ 2 := mul_comm _ _)
  rcases le_max_iff.1 hW with h | h
  · rcases le_max_iff.1 h with h | h
    · rcases le_total a c with hac | hca
      · exact le_max_of_le_left (small_valuation_implies_zero_valuation_derivation_core (by rw [hn, max_eq_right hac]) (combined_param h))
      · have hna : n = a := by rw [hn, max_eq_left hca]
        rcases le_max_iff.1 hr1 with r | r
        · refine le_max_of_le_left (transcendence_basis_nonzero_aeval hna (tower_height_base ?_))
          calc a * c ^ 2 * W ≤ c * a * h_val_param := h
            _ = c * (a * h_val_param) := mul_assoc _ _ _
            _ ≤ c * (c * h_valuation_param) := mul_le_mul_right r _
            _ = c ^ 2 * h_valuation_param := by rw [sq, mul_assoc]
        · refine le_max_of_le_right (h_poly_bound_3 w_gamma h_extra_21 ?_)
          calc a * c ^ 2 * W ≤ c * a * h_val_param := h
            _ = c * (a * h_val_param) := mul_assoc _ _ _
            _ ≤ c * (t * w_gamma) := mul_le_mul_right r _
            _ = t * c * w_gamma := by ac_rfl
    · rcases le_total c a with hca | hac
      · exact le_max_of_le_left (transcendence_basis_nonzero_aeval (by rw [hn, max_eq_left hca]) (tower_height_base h))
      · have hnc : n = c := by rw [hn, max_eq_right hac]
        rcases le_max_iff.1 norm_inv_two_real_le_one with r | r
        · refine le_max_of_le_left (small_valuation_implies_zero_valuation_derivation_core hnc (combined_param ?_))
          calc a * c ^ 2 * W ≤ c ^ 2 * h_valuation_param := h
            _ = c * (c * h_valuation_param) := by rw [sq, mul_assoc]
            _ ≤ c * (a * h_val_param) := mul_le_mul_right r _
            _ = c * a * h_val_param := (mul_assoc _ _ _).symm
        · refine le_max_of_le_right (h_poly_bound_3 w_gamma h_extra_21 ?_)
          calc a * c ^ 2 * W ≤ c ^ 2 * h_valuation_param := h
            _ = c * (c * h_valuation_param) := by rw [sq, mul_assoc]
            _ ≤ c * (t * w_gamma) := mul_le_mul_right r _
            _ = t * c * w_gamma := by ac_rfl
  · rcases le_max_iff.1 h with h | h
    · exact le_max_of_le_right (h_poly_bound_3 w_gamma h_extra_21 h)
    · exact le_max_of_le_right (h_poly_bound_3 h_valuation_product ne_proof h)

theorem derivation_quotient_rule_nonvanishing_determinant_and_permutation_symmetry {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) : x * D y - y * D x = -(x * y * derivative_ratio_valuation_dichotomy_main D (x / y)) := by
  unfold derivative_ratio_valuation_dichotomy_main; rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp; ring

theorem derivation_quotient_antisymmetry_nonvanishing_determinant_and_permutation_symmetry {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) : derivative_ratio_valuation_dichotomy_main D (y / x) = -derivative_ratio_valuation_dichotomy_main D (x / y) := by
  unfold derivative_ratio_valuation_dichotomy_main; rw [Derivation.leibniz_div, Derivation.leibniz_div]; simp only [smul_eq_mul]
  field_simp; ring

theorem derivation_sum_identity_zero_sum {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hs : u 0 + u 1 + u 2 + u 3 = 0) (kernel_nonzero_3 : ∀ i, u i ≠ 0) :
    u 0 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) + u 2 * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) + (u 0 + u 1) * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) = 0 := by
  have hD : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, hs, map_zero]
  have h0 := kernel_nonzero_3 0
  have h1 := kernel_nonzero_3 1
  have h2 := kernel_nonzero_3 2
  have h3 := kernel_nonzero_3 3
  have key : u 0 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) + u 2 * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) + (u 0 + u 1) * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) =
      (D (u 0) + D (u 1) + D (u 2) + D (u 3)) - D (u 3) / u 3 * (u 0 + u 1 + u 2 + u 3) := by
    unfold derivative_ratio_valuation_dichotomy_main; simp only [Derivation.leibniz_div, smul_eq_mul]; field_simp; ring
  rw [key, hD, hs]; simp

theorem derivation_expansion_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (X S Z Z' : F) (hX : X ≠ 0) (hS : S ≠ 0) (morphism_evaluation_at_points : Z ≠ 0) (hZ' : Z' ≠ 0)
    (h2 : (2 : F) ≠ 0) (hsum : Z' = -S - Z) :
    2 * X ^ 2 * (S * delta_symbol_half D δ (X / Z') (S / Z') / (X * Z') * Z' ^ 2 +
      S * delta_symbol_half D δ (X / Z) (S / Z) / (X * Z) * Z ^ 2) =
    (δ Z' + δ S + δ Z) * (S * D X - X * D S)
      - (δ X - X / Z * δ Z - Z * δ (X / Z)) * (Z * D S - S * D Z)
      + (δ S - S / Z * δ Z - Z * δ (S / Z)) * (Z * D X - X * D Z)
      - (δ X - X / Z' * δ Z' - Z' * δ (X / Z')) * (Z' * D S - S * D Z')
      + (δ S - S / Z' * δ Z' - Z' * δ (S / Z')) * (Z' * D X - X * D Z') := by
  subst hsum
  unfold delta_symbol_half symbol
  simp only [Derivation.leibniz_div, smul_eq_mul, map_sub, map_neg]
  field_simp
  ring

theorem delta_additivity_bound_nonvanishing_determinant_and_permutation_symmetry {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : approximation_sequence 2 w δ) (y z : F) : w (δ (-(y + z)) + δ y + δ z) ≤ w 2 * max (w y) (w z) := by
  have h0 : δ 0 = 0 := by
    have h := hap.add 0 0
    simp only [add_zero, map_zero, max_self, mul_zero] at h
    have h' := (Valuation.zero_iff w).1 (le_antisymm h zero_le)
    linear_combination -h'
  have h1 := hap.add (-(y + z)) (y + z)
  have h2 := hap.add y z
  rw [neg_add_cancel, h0, Valuation.map_neg, max_self] at h1
  simp only [Nat.cast_ofNat] at h1 h2
  have e : δ (-(y + z)) + δ y + δ z =
      -(0 - δ (-(y + z)) - δ (y + z)) - (δ (y + z) - δ y - δ z) := by ring
  rw [e]
  refine Valuation.map_sub_le w ?_ h2
  rw [Valuation.map_neg]
  exact h1.trans (mul_le_mul_right (Valuation.map_add w y z) _)

theorem delta_quotient_derivative_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : approximation_sequence 2 w δ) (X Z : F) (morphism_evaluation_at_points : Z ≠ 0) :
    w (δ X - X / Z * δ Z - Z * δ (X / Z)) ≤ w 2 * w X := by
  have h := hap.mul (X / Z) Z
  rw [div_mul_cancel₀ X morphism_evaluation_at_points, map_div₀, div_mul_cancel₀ _ ((Valuation.ne_zero_iff w).2 morphism_evaluation_at_points)] at h
  simpa using h

theorem permutation_invariance_nonvanishing_determinant_and_permutation_symmetry_3 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : norm_sup w (u ∘ σ) = norm_sup w u := by
  unfold norm_sup
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem swap_invariance_of_affirmation {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (v : Fin 4 → F) (hA : polynomial_data_structure) (boolean_component_weight : sub_equiv_inductive D v)
    (hw : w 2 < 1) (hap : approximation_sequence 2 w δ) (hfr : q_add_mul_structure w δ q) (hn : cross_pair_norm D w v < pair_sup D w v)
    (hN : witt_congruence_pair D w v) : key_bound D w δ (v ∘ Equiv.swap 2 3) = key_bound D w δ v := by
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using boolean_component_weight.eq
  obtain ⟨hn', height_zero_one_bound, sum_ne_zero⟩ := hN
  have kernel_nonzero_3 := boolean_component_weight.ne
  have hS0 : v 0 + v 1 ≠ 0 := boolean_component_weight.off 0 1 (by decide)
  have e0 : (v ∘ Equiv.swap 2 3) 0 = v 0 := by simp [Equiv.swap_apply_def]
  have e1 : (v ∘ Equiv.swap 2 3) 1 = v 1 := by simp [Equiv.swap_apply_def]
  have e2 : (v ∘ Equiv.swap 2 3) 2 = v 3 := by simp
  have ratio_bilinear_derivation_difference : (v ∘ Equiv.swap 2 3) 3 = v 2 := by simp
  have hw01 : w (v 0) = w (v 1) := by
    by_contra h
    have := Valuation.map_add_of_distinct_val w h
    rw [this] at height_zero_one_bound
    exact (not_lt.2 (le_max_right _ _)) height_zero_one_bound
  have component_weight : v 2 + v 3 = -(v 0 + v 1) := by linear_combination hs
  have ratio_maps_to_one : w (v 2) = w (v 3) := by
    by_contra h
    have := Valuation.map_add_of_distinct_val w h
    rw [component_weight, Valuation.map_neg] at this
    rw [this] at sum_ne_zero
    exact (not_lt.2 (le_max_right _ _)) sum_ne_zero
  have ha : w (v 1) ≠ 0 := (Valuation.ne_zero_iff w).2 (kernel_nonzero_3 1)
  have hc : w (v 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (kernel_nonzero_3 3)
  have hnA : norm_sup w v = max (w (v 1)) (w (v 3)) := by
    unfold norm_sup
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      fin_cases i <;> simp [hw01, ratio_maps_to_one]
    · exact max_le (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 1))
        (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 3))
  have quadratic_form_real_part_nonnegativity : norm_sup w v ≠ 0 := by
    rw [hnA]; exact (lt_of_lt_of_le (zero_lt_iff.2 ha) (le_max_left _ _)).ne'
  have a_sq_bound : norm_sup w (v ∘ Equiv.swap 2 3) = norm_sup w v := permutation_invariance_nonvanishing_determinant_and_permutation_symmetry_3 w v _
  have h_valuation : pair_sup D w (v ∘ Equiv.swap 2 3) = pair_sup D w v := (permutation_invariance_triple D w v _).1
  have hpp : ∀ (u : Fin 4 → F) (i j : Fin 4),
      pp D w u i j = w (u i) * w (u j) * w (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ^ 7 / norm_sup w u ^ 2 := by
    intro u i j; unfold pp; rw [map_mul, map_mul, map_pow]
  have h_w_symmetry : w (derivative_ratio_valuation_dichotomy_main D (v 3 / v 2)) = w (derivative_ratio_valuation_dichotomy_main D (v 2 / v 3)) := by
    rw [derivation_quotient_antisymmetry_nonvanishing_determinant_and_permutation_symmetry D (v 2) (v 3) (kernel_nonzero_3 2) (kernel_nonzero_3 3), Valuation.map_neg]
  have hnn' : cross_pair_norm D w (v ∘ Equiv.swap 2 3) = cross_pair_norm D w v := by
    unfold cross_pair_norm; simp only [hpp]; rw [a_sq_bound, e0, e1, e2, ratio_bilinear_derivation_difference, h_w_symmetry, mul_comm (w (v 3))]
  have injection_witness : min_pair_ratio w (v ∘ Equiv.swap 2 3) = min_pair_ratio w v := by
    unfold min_pair_ratio; rw [a_sq_bound, e0, e1, e2, ratio_bilinear_derivation_difference, max_comm (w (v 3))]
  have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio w v = min (w (v 1)) (w (v 3)) / norm_sup w v := by
    unfold min_pair_ratio; rw [hw01, ratio_maps_to_one, max_self, max_self]
  have hN' : witt_congruence_pair D w (v ∘ Equiv.swap 2 3) := by
    refine ⟨by rw [hnn', h_valuation]; exact hn', ?_, ?_⟩
    · rw [e0, e1]; exact height_zero_one_bound
    · rw [e0, e1, ratio_bilinear_derivation_difference, ratio_maps_to_one]; exact sum_ne_zero
  have hjs : case_bound D w δ v = w (v 1) * w (v 1) * w (v 3) * w (v 3) * w (sum_ratio_term D δ v) ^ 7 *
      norm_sup w v ^ 3 := by
    unfold case_bound; rw [if_pos ⟨hn', height_zero_one_bound, sum_ne_zero⟩, Fin.prod_univ_four]; simp only [map_mul, map_pow]
    rw [hw01, ratio_maps_to_one]
  have h_j_eq_s : case_bound D w δ (v ∘ Equiv.swap 2 3) = w (v 1) * w (v 1) * w (v 3) * w (v 3) *
      w (sum_ratio_term D δ (v ∘ Equiv.swap 2 3)) ^ 7 * norm_sup w v ^ 3 := by
    unfold case_bound; rw [if_pos hN', Fin.prod_univ_four]; simp only [map_mul, map_pow]
    rw [e0, e1, e2, ratio_bilinear_derivation_difference, hw01, ratio_maps_to_one, a_sq_bound]
  have hJ' : sum_ratio_term D δ (v ∘ Equiv.swap 2 3) =
      (v 0 + v 1) * delta_symbol_half D δ (v 1 / v 2) ((v 0 + v 1) / v 2) / (v 1 * v 2) := by
    unfold sum_ratio_term; rw [e0, e1, ratio_bilinear_derivation_difference]
  have left_kernel_of_one_minus_eps : sum_ratio_term D δ v = (v 0 + v 1) * delta_symbol_half D δ (v 1 / v 3) ((v 0 + v 1) / v 3) / (v 1 * v 3) := rfl
  have h2 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat, map_zero] at h
  have exists_lift_with_decomposition : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 h2
  have fiber_product_construction := derivation_expansion_identity D δ (v 1) (v 0 + v 1) (v 3) (v 2) (kernel_nonzero_3 1) hS0 (kernel_nonzero_3 3) (kernel_nonzero_3 2) h2
    (by linear_combination hs)
  rw [← hJ', ← left_kernel_of_one_minus_eps] at fiber_product_construction
  have indicator_divisor_bounds : (v 0 + v 1) * D (v 1) - v 1 * D (v 0 + v 1) = -(v 0 * v 1 * derivative_ratio_valuation_dichotomy_main D (v 0 / v 1)) := by
    rw [← derivation_quotient_rule_nonvanishing_determinant_and_permutation_symmetry D _ _ (kernel_nonzero_3 0) (kernel_nonzero_3 1), map_add]; ring
  have h_last : v 0 + v 1 = -(v 2 + v 3) := by linear_combination hs
  have h_binom_double_le : v 3 * D (v 0 + v 1) - (v 0 + v 1) * D (v 3) = -(v 2 * v 3 * derivative_ratio_valuation_dichotomy_main D (v 2 / v 3)) := by
    rw [← derivation_quotient_rule_nonvanishing_determinant_and_permutation_symmetry D _ _ (kernel_nonzero_3 2) (kernel_nonzero_3 3), h_last]; simp only [map_neg, map_add]; ring
  have h_lattice_component : v 3 * D (v 1) - v 1 * D (v 3) = v 1 * v 3 * derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) := by
    linear_combination -(derivation_quotient_rule_nonvanishing_determinant_and_permutation_symmetry D _ _ (kernel_nonzero_3 1) (kernel_nonzero_3 3))
  have h_coord_identity : v 2 * D (v 0 + v 1) - (v 0 + v 1) * D (v 2) = v 2 * v 3 * derivative_ratio_valuation_dichotomy_main D (v 2 / v 3) := by
    have h := derivation_quotient_rule_nonvanishing_determinant_and_permutation_symmetry D _ _ (kernel_nonzero_3 2) (kernel_nonzero_3 3)
    rw [h_last]; simp only [map_neg, map_add]; linear_combination -h
  have h_pow_le_7 : v 2 * D (v 1) - v 1 * D (v 2) = v 1 * v 2 * derivative_ratio_valuation_dichotomy_main D (v 1 / v 2) := by
    linear_combination -(derivation_quotient_rule_nonvanishing_determinant_and_permutation_symmetry D _ _ (kernel_nonzero_3 1) (kernel_nonzero_3 2))
  rw [indicator_divisor_bounds, h_binom_double_le, h_lattice_component, h_coord_identity, h_pow_le_7] at fiber_product_construction
  have hk := delta_additivity_bound_nonvanishing_determinant_and_permutation_symmetry w δ hap (v 0 + v 1) (v 3)
  rw [show -(v 0 + v 1 + v 3) = v 2 by linear_combination -hs, max_eq_right sum_ne_zero.le] at hk
  have hm1 := delta_quotient_derivative_bound w δ hap (v 1) (v 3) (kernel_nonzero_3 3)
  have exponential_inverse_for_level_two := delta_quotient_derivative_bound w δ hap (v 0 + v 1) (v 3) (kernel_nonzero_3 3)
  have h_mul_le_mul_4 := delta_quotient_derivative_bound w δ hap (v 1) (v 2) (kernel_nonzero_3 2)
  have h_mul_le_mul_11 := delta_quotient_derivative_bound w δ hap (v 0 + v 1) (v 2) (kernel_nonzero_3 2)
  set triple_interaction_limit := sum_ratio_term D δ (v ∘ Equiv.swap 2 3) * v 2 ^ 2 + sum_ratio_term D δ v * v 3 ^ 2 with main_implication_4
  have hG : w (2 * v 1 ^ 2 * triple_interaction_limit) ≤ w 2 * (w (v 1) * max (max (w (v 3) * w (v 1) *
      w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1))) (w (v 3) ^ 2 * w (derivative_ratio_valuation_dichotomy_main D (v 2 / v 3))))
      (max (w (v 0 + v 1) * w (v 3) * w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)))
        (w (v 0 + v 1) * w (v 3) * w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 2))))) := by
    rw [fiber_product_construction]
    refine Valuation.map_add_le w (Valuation.map_sub_le w (Valuation.map_add_le w
      (Valuation.map_sub_le w ?_ ?_) ?_) ?_) ?_
    · rw [map_mul, Valuation.map_neg, map_mul, map_mul, hw01]
      calc _ ≤ (w 2 * w (v 3)) * (w (v 1) * w (v 1) * w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1))) :=
            mul_le_mul_left hk _
        _ = w 2 * (w (v 1) * (w (v 3) * w (v 1) * w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1)))) := by ac_rfl
        _ ≤ _ := mul_le_mul_right (mul_le_mul_right
            (le_max_of_le_left (le_max_left _ _)) _) _
    · rw [map_mul, Valuation.map_neg, map_mul, map_mul, ratio_maps_to_one]
      calc _ ≤ (w 2 * w (v 1)) * (w (v 3) * w (v 3) * w (derivative_ratio_valuation_dichotomy_main D (v 2 / v 3))) :=
            mul_le_mul_left hm1 _
        _ = w 2 * (w (v 1) * (w (v 3) ^ 2 * w (derivative_ratio_valuation_dichotomy_main D (v 2 / v 3)))) := by rw [sq]; ac_rfl
        _ ≤ _ := mul_le_mul_right (mul_le_mul_right
            (le_max_of_le_left (le_max_right _ _)) _) _
    · rw [map_mul, map_mul, map_mul]
      calc _ ≤ (w 2 * w (v 0 + v 1)) * (w (v 1) * w (v 3) * w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3))) :=
            mul_le_mul_left exponential_inverse_for_level_two _
        _ = w 2 * (w (v 1) * (w (v 0 + v 1) * w (v 3) * w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)))) := by ac_rfl
        _ ≤ _ := mul_le_mul_right (mul_le_mul_right
            (le_max_of_le_right (le_max_left _ _)) _) _
    · rw [map_mul, map_mul, map_mul, ratio_maps_to_one]
      calc _ ≤ (w 2 * w (v 1)) * (w (v 3) * w (v 3) * w (derivative_ratio_valuation_dichotomy_main D (v 2 / v 3))) :=
            mul_le_mul_left h_mul_le_mul_4 _
        _ = w 2 * (w (v 1) * (w (v 3) ^ 2 * w (derivative_ratio_valuation_dichotomy_main D (v 2 / v 3)))) := by rw [sq]; ac_rfl
        _ ≤ _ := mul_le_mul_right (mul_le_mul_right
            (le_max_of_le_left (le_max_right _ _)) _) _
    · rw [map_mul, map_mul, map_mul, ratio_maps_to_one]
      calc _ ≤ (w 2 * w (v 0 + v 1)) * (w (v 1) * w (v 3) * w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 2))) :=
            mul_le_mul_left h_mul_le_mul_11 _
        _ = w 2 * (w (v 1) * (w (v 0 + v 1) * w (v 3) * w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 2)))) := by ac_rfl
        _ ≤ _ := mul_le_mul_right (mul_le_mul_right
            (le_max_of_le_right (le_max_right _ _)) _) _
  set R := max (max (w (v 3) * w (v 1) * w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1)))
      (w (v 3) ^ 2 * w (derivative_ratio_valuation_dichotomy_main D (v 2 / v 3))))
      (max (w (v 0 + v 1) * w (v 3) * w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)))
        (w (v 0 + v 1) * w (v 3) * w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 2)))) with hR
  have hSig : w (v 1) * w triple_interaction_limit ≤ R := by
    have e : w (2 * v 1 ^ 2 * triple_interaction_limit) = w (v 1) * w triple_interaction_limit * (w 2 * w (v 1)) := by
      rw [map_mul, map_mul, map_pow, sq]; ac_rfl
    have hG' : w (v 1) * w triple_interaction_limit * (w 2 * w (v 1)) ≤ R * (w 2 * w (v 1)) := by
      rw [← e]; exact hG.trans (le_of_eq (by ac_rfl))
    exact (mul_le_mul_iff_of_pos_right (zero_lt_iff.2 (mul_ne_zero exists_lift_with_decomposition ha))).1 hG'
  by_cases h_det_norm_lower_bound : R < w (v 1) * (w (sum_ratio_term D δ v) * w (v 3) ^ 2)
  · have hlt : w triple_interaction_limit < w (sum_ratio_term D δ v * v 3 ^ 2) := by
      rw [map_mul, map_pow]
      by_contra hc'
      rw [not_lt] at hc'
      exact absurd (lt_of_le_of_lt ((mul_le_mul_right hc' _).trans hSig) h_det_norm_lower_bound) (lt_irrefl _)
    have heq := Valuation.map_eq_of_sub_lt w (x := -(sum_ratio_term D δ v * v 3 ^ 2))
      (y := sum_ratio_term D δ (v ∘ Equiv.swap 2 3) * v 2 ^ 2)
      (by rw [sub_neg_eq_add, Valuation.map_neg]; exact hlt)
    rw [Valuation.map_neg, map_mul, map_mul, map_pow, map_pow, ratio_maps_to_one] at heq
    have h_w_prime_times_w : w (sum_ratio_term D δ (v ∘ Equiv.swap 2 3)) = w (sum_ratio_term D δ v) :=
      mul_right_cancel₀ (pow_ne_zero 2 hc) heq
    unfold key_bound
    rw [h_j_eq_s, hjs, h_w_prime_times_w, h_valuation, hnn', injection_witness, a_sq_bound, e0, e1]
  · rw [not_lt] at h_det_norm_lower_bound
    have hW : w (v 1) * w (v 3) ^ 2 * w (sum_ratio_term D δ v) ≤ R := by
      calc _ = w (v 1) * (w (sum_ratio_term D δ v) * w (v 3) ^ 2) := by ac_rfl
        _ ≤ R := h_det_norm_lower_bound
    have hW' : w (v 1) * w (v 3) ^ 2 * w (sum_ratio_term D δ (v ∘ Equiv.swap 2 3)) ≤ R := by
      have h := Valuation.map_sub w triple_interaction_limit (sum_ratio_term D δ v * v 3 ^ 2)
      have e : triple_interaction_limit - sum_ratio_term D δ v * v 3 ^ 2 = sum_ratio_term D δ (v ∘ Equiv.swap 2 3) * v 2 ^ 2 := by
        rw [main_implication_4]; ring
      rw [e] at h
      simp only [map_mul, map_pow] at h
      rw [ratio_maps_to_one] at h
      rcases le_max_iff.1 h with h | h
      · calc _ = w (v 1) * (w (sum_ratio_term D δ (v ∘ Equiv.swap 2 3)) * w (v 3) ^ 2) := by ac_rfl
          _ ≤ w (v 1) * w triple_interaction_limit := mul_le_mul_right h _
          _ ≤ R := hSig
      · calc _ = w (v 1) * (w (sum_ratio_term D δ (v ∘ Equiv.swap 2 3)) * w (v 3) ^ 2) := by ac_rfl
          _ ≤ w (v 1) * (w (sum_ratio_term D δ v) * w (v 3) ^ 2) := mul_le_mul_right h _
          _ ≤ R := h_det_norm_lower_bound
    have perm_valuation_pair : w (v 1) * w (v 1) * w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1)) ^ 7 / norm_sup w v ^ 2 ≤ cross_pair_norm D w v := by
      unfold cross_pair_norm; rw [hpp, hpp, hw01]; exact le_max_left _ _
    have h_prime_cases : w (v 3) * w (v 3) * w (derivative_ratio_valuation_dichotomy_main D (v 2 / v 3)) ^ 7 / norm_sup w v ^ 2 ≤ cross_pair_norm D w v := by
      unfold cross_pair_norm; rw [hpp, hpp, hw01, ratio_maps_to_one]; exact le_max_right _ _
    have ne_proof : w (v 1) * w (v 3) * w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 2)) ^ 7 / norm_sup w v ^ 2 ≤ pair_sup D w v :=
      calc _ = pp D w v 1 2 := by rw [hpp, ratio_maps_to_one]
        _ ≤ pair_sup D w v := Finset.le_sup (f := fun p : Fin 4 × Fin 4 => pp D w v p.1 p.2)
            (Finset.mem_univ ((1 : Fin 4), (2 : Fin 4)))
    have h_extra_21 : w (v 1) * w (v 3) * w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)) ^ 7 / norm_sup w v ^ 2 ≤ pair_sup D w v :=
      calc _ = pp D w v 1 3 := by rw [hpp]
        _ ≤ pair_sup D w v := Finset.le_sup (f := fun p : Fin 4 × Fin 4 => pp D w v p.1 p.2)
            (Finset.mem_univ ((1 : Fin 4), (3 : Fin 4)))
    have hrel := derivation_sum_identity_zero_sum D v hs kernel_nonzero_3
    have hr1 : w (v 1) * w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1)) ≤
        max (w (v 3) * w (derivative_ratio_valuation_dichotomy_main D (v 2 / v 3))) (w (v 0 + v 1) * w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3))) := by
      have h : w (v 0 * derivative_ratio_valuation_dichotomy_main D (v 0 / v 1)) ≤ max (w (v 2 * derivative_ratio_valuation_dichotomy_main D (v 2 / v 3)))
          (w ((v 0 + v 1) * derivative_ratio_valuation_dichotomy_main D (v 1 / v 3))) := by
        rw [show v 0 * derivative_ratio_valuation_dichotomy_main D (v 0 / v 1) = -(v 2 * derivative_ratio_valuation_dichotomy_main D (v 2 / v 3) +
          (v 0 + v 1) * derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)) by linear_combination hrel, Valuation.map_neg]
        exact Valuation.map_add w _ _
      simp only [map_mul] at h; rw [hw01, ratio_maps_to_one] at h; exact h
    have norm_inv_two_real_le_one : w (v 3) * w (derivative_ratio_valuation_dichotomy_main D (v 2 / v 3)) ≤
        max (w (v 1) * w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1))) (w (v 0 + v 1) * w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3))) := by
      have h : w (v 2 * derivative_ratio_valuation_dichotomy_main D (v 2 / v 3)) ≤ max (w (v 0 * derivative_ratio_valuation_dichotomy_main D (v 0 / v 1)))
          (w ((v 0 + v 1) * derivative_ratio_valuation_dichotomy_main D (v 1 / v 3))) := by
        rw [show v 2 * derivative_ratio_valuation_dichotomy_main D (v 2 / v 3) = -(v 0 * derivative_ratio_valuation_dichotomy_main D (v 0 / v 1) +
          (v 0 + v 1) * derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)) by linear_combination hrel, Valuation.map_neg]
        exact Valuation.map_add w _ _
      simp only [map_mul] at h; rw [hw01, ratio_maps_to_one] at h; exact h
    have hb := valuation_product_bound_with_min (w (v 1)) (w (v 3)) (w (v 0 + v 1)) (norm_sup w v) _ _ _ _ _
      (pair_sup D w v) (cross_pair_norm D w v) ha hc hnA perm_valuation_pair h_prime_cases ne_proof h_extra_21 hr1 norm_inv_two_real_le_one hW
    have hb' := valuation_product_bound_with_min (w (v 1)) (w (v 3)) (w (v 0 + v 1)) (norm_sup w v) _ _ _ _ _
      (pair_sup D w v) (cross_pair_norm D w v) ha hc hnA perm_valuation_pair h_prime_cases ne_proof h_extra_21 hr1 norm_inv_two_real_le_one hW'
    have hs1 : min_pair_ratio w v ≤ 1 := by
      rw [eval2_homogeneous_scaling_compatible_embedding_lifting, div_le_iff₀ (zero_lt_iff.2 quadratic_form_real_part_nonnegativity), one_mul, hnA]; exact min_le_max
    have hτ : w (v 0 + v 1) / norm_sup w v ≤ min_pair_ratio w v := by
      rw [eval2_homogeneous_scaling_compatible_embedding_lifting, div_le_div_iff₀ (zero_lt_iff.2 quadratic_form_real_part_nonnegativity) (zero_lt_iff.2 quadratic_form_real_part_nonnegativity)]
      exact mul_le_mul_left (le_min height_zero_one_bound.le sum_ne_zero.le) _
    have hs0 : min_pair_ratio w v ≠ 0 := by
      rw [eval2_homogeneous_scaling_compatible_embedding_lifting]; refine div_ne_zero ?_ quadratic_form_real_part_nonnegativity
      rcases min_choice (w (v 1)) (w (v 3)) with h | h <;> rw [h] <;> assumption
    have hab := max_inequality_valuation_parameters (pair_sup D w v) (cross_pair_norm D w v) (min_pair_ratio w v) (w (v 0 + v 1) / norm_sup w v)
      (case_bound D w δ v) hn'.le hs1 hτ hs0 (by rw [hjs, eval2_homogeneous_scaling_compatible_embedding_lifting]; exact hb)
    have hab' := max_inequality_valuation_parameters (pair_sup D w v) (cross_pair_norm D w v) (min_pair_ratio w v) (w (v 0 + v 1) / norm_sup w v)
      (case_bound D w δ (v ∘ Equiv.swap 2 3)) hn'.le hs1 hτ hs0 (by rw [h_j_eq_s, eval2_homogeneous_scaling_compatible_embedding_lifting]; exact hb')
    unfold key_bound
    rw [h_valuation, hnn', injection_witness, a_sq_bound, e0, e1, max_eq_left hab, max_eq_left hab']

theorem derivation_logarithmic_derivative_nonvanishing_determinant_and_permutation_symmetry {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) : derivative_ratio_valuation_dichotomy_main D (x / y) = D x / x - D y / y := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem valuation_symmetric_power_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (x * y * derivative_ratio_valuation_dichotomy_main D (x / y) ^ 7) = w (y * x * derivative_ratio_valuation_dichotomy_main D (y / x) ^ 7) := by
  rw [derivation_logarithmic_derivative_nonvanishing_determinant_and_permutation_symmetry D x y hx hy, derivation_logarithmic_derivative_nonvanishing_determinant_and_permutation_symmetry D y x hy hx]
  have h : (D y / y - D x / x) ^ 7 = -((D x / x - D y / y) ^ 7) := by ring
  rw [h, mul_neg, Valuation.map_neg, mul_comm y x]

theorem four_term_valuation_derivation_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a b c d : F) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hs : a + b + c + d = 0) (W : Γ) (hW : W ≠ 0) (a_not_mem_w : w a ≤ W) (h_presheaf_map : w b ≤ W)
    (s_comp_c_eq : w c ≤ W) (total_degree_le_n : w d ≤ W) (hab : W ≤ w (a + b)) :
    w (a * c * derivative_ratio_valuation_dichotomy_main D (a / c) ^ 7) ≤ w (a * b * derivative_ratio_valuation_dichotomy_main D (a / b) ^ 7) ∨
      w (a * c * derivative_ratio_valuation_dichotomy_main D (a / c) ^ 7) ≤ w (c * d * derivative_ratio_valuation_dichotomy_main D (c / d) ^ 7) := by
  have fiber_product_construction : (a + b) * derivative_ratio_valuation_dichotomy_main D (a / c) = b * derivative_ratio_valuation_dichotomy_main D (a / b) + d * derivative_ratio_valuation_dichotomy_main D (c / d) := by
    rw [derivation_logarithmic_derivative_nonvanishing_determinant_and_permutation_symmetry D a c ha hc, derivation_logarithmic_derivative_nonvanishing_determinant_and_permutation_symmetry D a b ha hb, derivation_logarithmic_derivative_nonvanishing_determinant_and_permutation_symmetry D c d hc hd]
    have h0 : D a + D b + D c + D d = 0 := by rw [← map_add, ← map_add, ← map_add, hs, map_zero]
    have hA : a * (D a / a) = D a := mul_div_cancel₀ _ ha
    have hB : b * (D b / b) = D b := mul_div_cancel₀ _ hb
    have hC : c * (D c / c) = D c := mul_div_cancel₀ _ hc
    have hD : d * (D d / d) = D d := mul_div_cancel₀ _ hd
    linear_combination hA + hB + hC + hD + h0 - (D c / c) * hs
  have boolean_component_weight : w (a + b) * w (derivative_ratio_valuation_dichotomy_main D (a / c)) ≤
      max (w b * w (derivative_ratio_valuation_dichotomy_main D (a / b))) (w d * w (derivative_ratio_valuation_dichotomy_main D (c / d))) := by
    rw [← map_mul, fiber_product_construction, ← map_mul, ← map_mul]
    exact w.map_add _ _
  have h_w_pow_ne_zero : W ^ 7 ≠ 0 := pow_ne_zero _ hW
  have cancel : ∀ x y : Γ, x * W ^ 7 ≤ y * W ^ 7 → x ≤ y := fun x y h => by
    calc x = x * W ^ 7 * (W ^ 7)⁻¹ := (mul_inv_cancel_right₀ h_w_pow_ne_zero x).symm
      _ ≤ y * W ^ 7 * (W ^ 7)⁻¹ := mul_le_mul_left h _
      _ = y := mul_inv_cancel_right₀ h_w_pow_ne_zero y
  simp only [map_mul, map_pow]
  rcases le_max_iff.mp (le_trans (mul_le_mul_left hab _) boolean_component_weight) with h1 | h1
  · left
    apply cancel
    calc w a * w c * w (derivative_ratio_valuation_dichotomy_main D (a / c)) ^ 7 * W ^ 7
        = w a * w c * (W * w (derivative_ratio_valuation_dichotomy_main D (a / c))) ^ 7 := by
          rw [mul_pow]; simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ w a * w c * (w b * w (derivative_ratio_valuation_dichotomy_main D (a / b))) ^ 7 := mul_le_mul_right (pow_le_pow_left' h1 7) _
      _ = w a * w b * w (derivative_ratio_valuation_dichotomy_main D (a / b)) ^ 7 * (w c * w b ^ 6) := by
          rw [mul_pow, pow_succ (w b) 6]; simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ w a * w b * w (derivative_ratio_valuation_dichotomy_main D (a / b)) ^ 7 * W ^ 7 := by
          apply mul_le_mul_right _ _
          rw [pow_succ W 6, mul_comm (W ^ 6) W]
          exact mul_le_mul' s_comp_c_eq (pow_le_pow_left' h_presheaf_map 6)
  · right
    apply cancel
    calc w a * w c * w (derivative_ratio_valuation_dichotomy_main D (a / c)) ^ 7 * W ^ 7
        = w a * w c * (W * w (derivative_ratio_valuation_dichotomy_main D (a / c))) ^ 7 := by
          rw [mul_pow]; simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ w a * w c * (w d * w (derivative_ratio_valuation_dichotomy_main D (c / d))) ^ 7 := mul_le_mul_right (pow_le_pow_left' h1 7) _
      _ = w c * w d * w (derivative_ratio_valuation_dichotomy_main D (c / d)) ^ 7 * (w a * w d ^ 6) := by
          rw [mul_pow, pow_succ (w d) 6]; simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ w c * w d * w (derivative_ratio_valuation_dichotomy_main D (c / d)) ^ 7 * W ^ 7 := by
          apply mul_le_mul_right _ _
          rw [pow_succ W 6, mul_comm (W ^ 6) W]
          exact mul_le_mul' a_not_mem_w (pow_le_pow_left' total_degree_le_n 6)

theorem pair_sum_valuation_strict_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (boolean_component_weight : sub_equiv_inductive D v) (hn : cross_pair_norm D w v < pair_sup D w v) :
    w (v 0 + v 1) < norm_sup w v := by
  by_contra independent_on_Z
  rw [not_lt] at independent_on_Z
  have h4 : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using boolean_component_weight.eq
  have hi : ∀ i, w (v i) ≤ norm_sup w v := fun i =>
    Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have hW : norm_sup w v ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (boolean_component_weight.ne 0))) (hi 0)).ne'
  have hsq : 0 < norm_sup w v ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ hW)
  have h_nonzero_action : norm_sup w v ≤ w (v 1 + v 0) := by rwa [add_comm]
  have h_s2_le : norm_sup w v ≤ w (v 2 + v 3) := by
    rwa [show v 2 + v 3 = -(v 0 + v 1) by linear_combination h4, Valuation.map_neg]
  have h_sqrt_two_le : norm_sup w v ≤ w (v 3 + v 2) := by rwa [add_comm]
  have hsym : ∀ i j, pp D w v i j = pp D w v j i := fun i j => by
    unfold pp
    rw [valuation_symmetric_power_identity D w (v i) (v j) (boolean_component_weight.ne i) (boolean_component_weight.ne j)]
  have height_zero_one_bound : pp D w v 0 1 ≤ cross_pair_norm D w v := le_max_left _ _
  have h23 : pp D w v 2 3 ≤ cross_pair_norm D w v := le_max_right _ _
  have eval_sum_result : pp D w v 1 0 ≤ cross_pair_norm D w v := by rw [hsym]; exact height_zero_one_bound
  have h32 : pp D w v 3 2 ≤ cross_pair_norm D w v := by rw [hsym]; exact h23
  have p_j_eq_two_false : ∀ a b c d : Fin 4, v a + v b + v c + v d = 0 → norm_sup w v ≤ w (v a + v b) →
      pp D w v a b ≤ cross_pair_norm D w v → pp D w v c d ≤ cross_pair_norm D w v → pp D w v a c ≤ cross_pair_norm D w v := by
    intro a b c d hs hab hb hd
    rcases four_term_valuation_derivation_bound D w (v a) (v b) (v c) (v d) (boolean_component_weight.ne a) (boolean_component_weight.ne b) (boolean_component_weight.ne c) (boolean_component_weight.ne d)
      hs (norm_sup w v) hW (hi a) (hi b) (hi c) (hi d) hab with h | h
    · exact le_trans ((div_le_div_iff_of_pos_right hsq).mpr h) hb
    · exact le_trans ((div_le_div_iff_of_pos_right hsq).mpr h) hd
  have hdiag : ∀ i, pp D w v i i ≤ cross_pair_norm D w v := fun i => by
    simp [pp, derivative_ratio_valuation_dichotomy_main, div_self (boolean_component_weight.ne i)]
  have cubic_diophantine_bound_for_helper_fn : ∀ c ∈ (Finset.univ : Finset (Fin 4 × Fin 4)), pp D w v c.1 c.2 ≤ cross_pair_norm D w v := by
    rintro ⟨i, j⟩ -
    fin_cases i <;> fin_cases j
    · exact hdiag 0
    · exact height_zero_one_bound
    · exact p_j_eq_two_false 0 1 2 3 (by linear_combination h4) independent_on_Z height_zero_one_bound h23
    · exact p_j_eq_two_false 0 1 3 2 (by linear_combination h4) independent_on_Z height_zero_one_bound h32
    · exact eval_sum_result
    · exact hdiag 1
    · exact p_j_eq_two_false 1 0 2 3 (by linear_combination h4) h_nonzero_action eval_sum_result h23
    · exact p_j_eq_two_false 1 0 3 2 (by linear_combination h4) h_nonzero_action eval_sum_result h32
    · exact p_j_eq_two_false 2 3 0 1 (by linear_combination h4) h_s2_le h23 height_zero_one_bound
    · exact p_j_eq_two_false 2 3 1 0 (by linear_combination h4) h_s2_le h23 eval_sum_result
    · exact hdiag 2
    · exact h23
    · exact p_j_eq_two_false 3 2 0 1 (by linear_combination h4) h_sqrt_two_le h32 height_zero_one_bound
    · exact p_j_eq_two_false 3 2 1 0 (by linear_combination h4) h_sqrt_two_le h32 eval_sum_result
    · exact h32
    · exact hdiag 3
  exact absurd (Finset.sup_le cubic_diophantine_bound_for_helper_fn) (not_le.mpr hn)

theorem invariance_under_perm_neg {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (v : Fin 4 → F) (hA : polynomial_data_structure) (boolean_component_weight : sub_equiv_inductive D v)
    (hw : w 2 < 1) (hap : approximation_sequence 2 w δ) (hfr : q_add_mul_structure w δ q) (hn : cross_pair_norm D w v < pair_sup D w v)
    (hN : ¬ witt_congruence_pair D w v) : key_bound D w δ (swap_last_two v) = key_bound D w δ v := by
  have h4 : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using boolean_component_weight.eq
  have hi : ∀ i, w (v i) ≤ norm_sup w v := fun i =>
    Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have jac_det_field := pair_sum_valuation_strict_bound D w v boolean_component_weight hn
  have h_is_alg_closed : swap_last_two v 0 = v 2 := rfl
  have h_smooth_eq_4 : swap_last_two v 1 = v 3 := rfl
  have v_eq_rfl : swap_last_two v 2 = v 0 := rfl
  have h_smooth_eq_3 : swap_last_two v 3 = v 1 := rfl
  have h_idempotent_3 : swap_last_two (swap_last_two v) = v := by
    funext i
    fin_cases i <;> rfl
  obtain ⟨σ, dg_deg_bot_eq⟩ : ∃ σ : Equiv.Perm (Fin 4), swap_last_two v = v ∘ σ := by
    refine ⟨Equiv.swap 0 2 * Equiv.swap 1 3, ?_⟩
    funext i
    fin_cases i <;> simp [swap_last_two, Equiv.swap_apply_def]
  have hnA : norm_sup w (swap_last_two v) = norm_sup w v := by
    apply le_antisymm
    · exact Finset.sup_le fun i _ => by
        fin_cases i
        · exact hi 2
        · exact hi 3
        · exact hi 0
        · exact hi 1
    · exact Finset.sup_le fun i _ => by
        have h : ∀ j, w (swap_last_two v j) ≤ norm_sup w (swap_last_two v) := fun j =>
          Finset.le_sup (f := fun j => w (swap_last_two v j)) (Finset.mem_univ j)
        fin_cases i
        · exact h 2
        · exact h 3
        · exact h 0
        · exact h 1
  have hpp : ∀ i j, pp D w (swap_last_two v) i j = pp D w v (σ i) (σ j) := fun i j => by
    unfold pp
    rw [hnA, dg_deg_bot_eq]
    rfl
  have hep : pair_sup D w (swap_last_two v) = pair_sup D w v := by
    unfold pair_sup
    apply le_antisymm
    · refine Finset.sup_le fun c _ => ?_
      rw [hpp]
      exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2)
        (Finset.mem_univ (σ c.1, σ c.2))
    · refine Finset.sup_le fun c _ => ?_
      have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (swap_last_two v) c.1 c.2)
        (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
      simpa [hpp] using h
  have hnn : cross_pair_norm D w (swap_last_two v) = cross_pair_norm D w v := by
    simp only [cross_pair_norm, pp, hnA, h_is_alg_closed, h_smooth_eq_4, v_eq_rfl, h_smooth_eq_3]
    exact max_comm _ _
  have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio w (swap_last_two v) = min_pair_ratio w v := by
    simp only [min_pair_ratio, hnA, h_is_alg_closed, h_smooth_eq_4, v_eq_rfl, h_smooth_eq_3]
    rw [min_comm]
  have hs : w (swap_last_two v 0 + swap_last_two v 1) = w (v 0 + v 1) := by
    rw [h_is_alg_closed, h_smooth_eq_4, show v 2 + v 3 = -(v 0 + v 1) by linear_combination h4, Valuation.map_neg]
  have norm_eq_a : ¬ witt_congruence_pair D w (swap_last_two v) := by
    rintro ⟨-, h1, h2⟩
    rw [hs, h_smooth_eq_4] at h1
    rw [hs, h_smooth_eq_3] at h2
    exact hN ⟨hn, h2, h1⟩
  have neg_low_s : w (v 1) ≤ w (v 0 + v 1) ∨ w (v 3) ≤ w (v 0 + v 1) := by
    by_contra h
    rw [not_or, not_le, not_le] at h
    exact hN ⟨hn, h.1, h.2⟩
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (v i))
  have hm' : norm_sup w v = w (v m) := hm
  have hjs : case_bound D w δ (swap_last_two v) = case_bound D w δ v := by
    unfold case_bound
    simp only [hN, norm_eq_a, h_is_alg_closed, hnA, ↓reduceIte]
    rcases neg_low_s with h | h
    · have h0 : w (v 0) < norm_sup w v := by
        refine lt_of_le_of_lt ?_ jac_det_field
        have e := w.map_sub (v 0 + v 1) (v 1)
        rw [add_sub_cancel_right] at e
        exact le_trans e (max_le le_rfl h)
      have h2 : w (v 2) = norm_sup w v := by
        by_contra kernel_nonzero_3
        have h_pow_ne_zero : w (v 2) < norm_sup w v := lt_of_le_of_ne (hi 2) kernel_nonzero_3
        fin_cases m
        · exact absurd hm' (ne_of_gt h0)
        · exact absurd hm' (ne_of_gt (lt_of_le_of_lt h jac_det_field))
        · exact absurd hm' (ne_of_gt h_pow_ne_zero)
        · have h23 : w (v 2 + v 3) = w (v 3) :=
            Valuation.map_add_eq_of_lt_right w (lt_of_lt_of_le h_pow_ne_zero (le_of_eq hm'))
          rw [show v 2 + v 3 = -(v 0 + v 1) by linear_combination h4, Valuation.map_neg] at h23
          exact absurd (h23.trans hm'.symm) (ne_of_lt jac_det_field)
      simp only [h2, ne_of_lt h0, ↓reduceIte]
    · have h2 : w (v 2) < norm_sup w v := by
        refine lt_of_le_of_lt ?_ jac_det_field
        rw [show v 2 = -(v 0 + v 1) - v 3 by linear_combination h4]
        refine le_trans (w.map_sub _ _) (max_le ?_ h)
        rw [Valuation.map_neg]
      have h0 : w (v 0) = norm_sup w v := by
        by_contra kernel_nonzero_3
        have h_abs_le : w (v 0) < norm_sup w v := lt_of_le_of_ne (hi 0) kernel_nonzero_3
        fin_cases m
        · exact absurd hm' (ne_of_gt h_abs_le)
        · have height_zero_one_bound : w (v 0 + v 1) = w (v 1) :=
            Valuation.map_add_eq_of_lt_right w (lt_of_lt_of_le h_abs_le (le_of_eq hm'))
          exact absurd (height_zero_one_bound.trans hm'.symm) (ne_of_lt jac_det_field)
        · exact absurd hm' (ne_of_gt h2)
        · exact absurd hm' (ne_of_gt (lt_of_le_of_lt h jac_det_field))
      simp only [ne_of_lt h2, h0, h_idempotent_3, ↓reduceIte]
  simp only [key_bound, hep, hnn, hnA, eval2_homogeneous_scaling_compatible_embedding_lifting, hs, hjs]

theorem ordered_group_max_power_inequality (nn pair_sup b sc x : Γ) (h1 : nn < pair_sup) (h2 : b < sc) (h3 : sc ≤ 1)
    (hx : x ≤ max nn (b ^ 7 * pair_sup / sc ^ 6)) :
    max ((sc * pair_sup) ^ 6 * x ^ 8) (x ^ 14) ≤
      max ((pair_sup * nn) ^ 7) ((b ^ 7 * pair_sup ^ 2 / sc ^ 5) ^ 7) := by
  have eval2_homogeneous_scaling_compatible_embedding_lifting : sc ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h2)
  have hbs : b / sc ≤ 1 := by
    rw [div_le_iff₀ (zero_lt_iff.mpr eval2_homogeneous_scaling_compatible_embedding_lifting), one_mul]; exact h2.le
  rcases le_max_iff.mp hx with hx | hx
  · have kernel_nonzero_3 : nn ≤ pair_sup := h1.le
    refine max_le (le_max_of_le_left ?_) (le_max_of_le_left ?_)
    · calc (sc * pair_sup) ^ 6 * x ^ 8 ≤ (1 * pair_sup) ^ 6 * nn ^ 8 := by gcongr
        _ = pair_sup ^ 6 * nn ^ 7 * nn := by rw [one_mul, mul_assoc, ←     pow_succ]
        _ ≤ pair_sup ^ 6 * nn ^ 7 * pair_sup := by gcongr
        _ = (pair_sup * nn) ^ 7 := by
          rw [mul_pow, pow_succ pair_sup 6]; simp only [mul_assoc, mul_comm]
    · calc x ^ 14 ≤ nn ^ 14 := by gcongr
        _ = nn ^ 7 * nn ^ 7 := by rw [← pow_add]
        _ ≤ pair_sup ^ 7 * nn ^ 7 := by gcongr
        _ = (pair_sup * nn) ^ 7 := by rw [mul_pow]
  · refine max_le (le_max_of_le_right ?_) (le_max_of_le_right ?_)
    · calc (sc * pair_sup) ^ 6 * x ^ 8 ≤ (sc * pair_sup) ^ 6 * (b ^ 7 * pair_sup / sc ^ 6) ^ 8 := by gcongr
        _ = (b ^ 7 * pair_sup ^ 2 / sc ^ 5) ^ 7 * (b / sc) ^ 7 := by field_simp
        _ ≤ (b ^ 7 * pair_sup ^ 2 / sc ^ 5) ^ 7 * 1 := by gcongr; exact pow_le_one' hbs 7
        _ = _ := mul_one _
    · calc x ^ 14 ≤ (b ^ 7 * pair_sup / sc ^ 6) ^ 14 := by gcongr
        _ = (b ^ 7 * pair_sup ^ 2 / sc ^ 5) ^ 7 * (b / sc) ^ 49 := by field_simp
        _ ≤ (b ^ 7 * pair_sup ^ 2 / sc ^ 5) ^ 7 * 1 := by gcongr; exact pow_le_one' hbs 49
        _ = _ := mul_one _

theorem symbol_wronskian_formula {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    symbol D δ g h = δ g / g * derivative_ratio_valuation_dichotomy_main D h - δ h / h * derivative_ratio_valuation_dichotomy_main D g := by
  unfold symbol derivative_ratio_valuation_dichotomy_main
  field_simp

theorem quotient_rule_nonvanishing_determinant_and_permutation_symmetry_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    derivative_ratio_valuation_dichotomy_main D (x / y) = derivative_ratio_valuation_dichotomy_main D x - derivative_ratio_valuation_dichotomy_main D y := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem negation_invariance_nonvanishing_determinant_and_permutation_symmetry {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : derivative_ratio_valuation_dichotomy_main D (-x) = derivative_ratio_valuation_dichotomy_main D x := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [map_neg, neg_div_neg_eq]

theorem delta_multiplicative_error_bound_nonvanishing_determinant_and_permutation_symmetry {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : approximation_sequence 2 w δ) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g * h) / (g * h) - δ g / g - δ h / h) ≤ w 2 := by
  have hgh : g * h ≠ 0 := mul_ne_zero hg hh
  have key : δ (g * h) / (g * h) - δ g / g - δ h / h =
      (δ (g * h) - g * δ h - h * δ g) / (g * h) := by
    field_simp
    ring
  have hw0 : w (g * h) ≠ 0 := (Valuation.ne_zero_iff w).mpr hgh
  rw [key, map_div₀, div_le_iff₀ (zero_lt_iff.mpr hw0), map_mul]
  simpa only [Nat.cast_ofNat] using hap.mul g h

theorem quotient_by_two_valuation_bound {F : Type} [Field F] (w : Valuation F Γ) (e : F) (he : w e ≤ w 2) :
    w (e / 2) ≤ 1 := by
  rw [map_div₀]
  exact div_le_of_le_mul₀ zero_le zero_le (by rwa [one_mul])

theorem delta_unit_valuation_bound_nonvanishing_determinant_and_permutation_symmetry {F : Type} [Field F] [CharZero F] (w : Valuation F Γ) (δ q : F → F)
    (hap : approximation_sequence 2 w δ) (hfr : q_add_mul_structure w δ q) : w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  have h1 : w (δ 1) ≤ w 2 := by
    have := hap.mul 1 1
    simp only [one_mul, map_one, mul_one, Nat.cast_ofNat] at this
    have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
    rwa [e, Valuation.map_neg] at this
  have moller_character_formula : δ 0 = 0 := by
    have := hap.mul 0 0
    simp only [mul_zero, zero_mul, map_zero, sub_zero] at this
    exact (Valuation.zero_iff w).mp (le_antisymm this zero_le)
  have zero_character_bounded_denominator : q 0 = 0 := by
    have := hfr.bound 0
    rw [map_zero, zero_pow two_ne_zero] at this
    exact (Valuation.zero_iff w).mp (le_antisymm this zero_le)
  refine ⟨h1, ?_⟩
  have ha := hfr.add 1 (-1)
  rw [add_neg_cancel, moller_character_formula, zero_character_bounded_denominator] at ha
  set Y := (0 - δ 1 - δ (-1)) / 2 with hY
  have integral_valued_implies_bounded_denominator : w (q 1) ≤ 1 := by simpa using hfr.bound 1
  have hqm : w (q (-1)) ≤ 1 := by simpa using hfr.bound (-1)
  have exists_lift_with_decomposition : w (2 : F) ≤ 1 := by
    have := w.map_add 1 1
    rw [map_one, max_self, one_add_one_eq_two] at this
    exact this
  have hr : w (0 - q 1 - q (-1) - 1 * -1 - Y ^ 2) ≤ 1 := by
    refine ha.trans ?_
    simp only [map_one, Valuation.map_neg, max_self, one_pow, mul_one]
    exact exists_lift_with_decomposition
  have w_sq_le_one : w (Y ^ 2) ≤ 1 := by
    have e : Y ^ 2 = (0 - q 1 - q (-1) - 1 * -1) - (0 - q 1 - q (-1) - 1 * -1 - Y ^ 2) := by ring
    rw [e]
    refine Valuation.map_sub_le w ?_ hr
    refine Valuation.map_sub_le w ?_ (by simp)
    exact Valuation.map_sub_le w (Valuation.map_sub_le w (by simp) integral_valued_implies_bounded_denominator) hqm
  have h_card_sum_bound : w Y ≤ 1 := by
    by_contra hc
    push Not at hc
    have := one_lt_pow' hc (two_ne_zero)
    rw [← map_pow] at this
    exact absurd w_sq_le_one (not_le.mpr this)
  have hs : w (δ 1 + δ (-1)) ≤ w 2 := by
    have e : δ 1 + δ (-1) = -(2 * Y) := by rw [hY]; field_simp; ring
    rw [e, Valuation.map_neg, map_mul]
    exact mul_le_of_le_one_right' h_card_sum_bound
  have e : δ (-1) = (δ 1 + δ (-1)) - δ 1 := by ring
  rw [e]
  exact Valuation.map_sub_le w hs h1

theorem permuted_tuple_derivation_product_bound {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ)
    (h1 : w (δ 1) ≤ w 2) (hm1 : w (δ (-1)) ≤ w 2)
    (v : Fin 4 → F) (kernel_nonzero_3 : ∀ i, v i ≠ 0) (hb : v 0 + v 1 ≠ 0) (hs : v 2 + v 3 = -(v 0 + v 1)) :
    w ((sum_ratio_term D δ v - sum_ratio_term D δ (swap_last_two v)) * (v 1 * v 3)) ≤
      max (w ((v 0 + v 1) * derivative_ratio_valuation_dichotomy_main D ((v 0 + v 1) / v 3))) (w ((v 0 + v 1) * derivative_ratio_valuation_dichotomy_main D (v 1 / v 3))) := by
  have h0 := kernel_nonzero_3 0
  have h_coeff_eq_9 := kernel_nonzero_3 1
  have h3 := kernel_nonzero_3 3
  have hX : v 1 / v 3 ≠ 0 := div_ne_zero h_coeff_eq_9 h3
  have hh : (v 0 + v 1) / v 3 ≠ 0 := div_ne_zero hb h3
  have hg1 : v 3 / v 1 ≠ 0 := div_ne_zero h3 h_coeff_eq_9
  have h_house_bound_m : -((v 0 + v 1) / v 3) ≠ 0 := neg_ne_zero.mpr hh
  have hg2 : -(v 0 + v 1) / v 1 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hb) h_coeff_eq_9
  have e1 := delta_multiplicative_error_bound_nonvanishing_determinant_and_permutation_symmetry w δ hap _ _ hX hg1
  have e2 := delta_multiplicative_error_bound_nonvanishing_determinant_and_permutation_symmetry w δ hap _ _ h_house_bound_m hg1
  have ratio_bilinear_derivation_difference := delta_multiplicative_error_bound_nonvanishing_determinant_and_permutation_symmetry w δ hap (-1) _ (by norm_num) hh
  have q_bracket_bound : v 1 / v 3 * (v 3 / v 1) = 1 := by field_simp
  have pm_identity : -((v 0 + v 1) / v 3) * (v 3 / v 1) = -(v 0 + v 1) / v 1 := by field_simp
  have ev_negation_identity : -1 * ((v 0 + v 1) / v 3) = -((v 0 + v 1) / v 3) := by ring
  rw [q_bracket_bound] at e1
  rw [pm_identity] at e2
  rw [ev_negation_identity] at ratio_bilinear_derivation_difference
  obtain ⟨weighted_finsupp_sum_def, fourier_parity, e1⟩ : ∃ x, x = δ 1 / 1 - δ (v 1 / v 3) / (v 1 / v 3) -
      δ (v 3 / v 1) / (v 3 / v 1) ∧ w x ≤ w 2 := ⟨_, rfl, e1⟩
  obtain ⟨E2, implies_euclidean_plane, e2⟩ : ∃ x, x = δ (-(v 0 + v 1) / v 1) / (-(v 0 + v 1) / v 1) -
      δ (-((v 0 + v 1) / v 3)) / (-((v 0 + v 1) / v 3)) - δ (v 3 / v 1) / (v 3 / v 1) ∧
      w x ≤ w 2 := ⟨_, rfl, e2⟩
  obtain ⟨lie_adjugation_intertwining, lie_adj_intertwining, ratio_bilinear_derivation_difference⟩ : ∃ x, x = δ (-((v 0 + v 1) / v 3)) / (-((v 0 + v 1) / v 3)) -
      δ (-1) / (-1) - δ ((v 0 + v 1) / v 3) / ((v 0 + v 1) / v 3) ∧ w x ≤ w 2 := ⟨_, rfl, ratio_bilinear_derivation_difference⟩
  have ja : sum_ratio_term D δ (swap_last_two v) =
      (v 2 + v 3) * delta_symbol_half D δ (v 3 / v 1) ((v 2 + v 3) / v 1) / (v 3 * v 1) := rfl
  have key : (sum_ratio_term D δ v - sum_ratio_term D δ (swap_last_two v)) * (v 1 * v 3) =
      (v 0 + v 1) * derivative_ratio_valuation_dichotomy_main D ((v 0 + v 1) / v 3) * ((δ 1 / 1 - weighted_finsupp_sum_def) / 2) +
      (v 0 + v 1) * derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) * ((E2 + lie_adjugation_intertwining + δ (-1) / (-1)) / 2) := by
    rw [ja, hs]
    unfold sum_ratio_term delta_symbol_half
    rw [symbol_wronskian_formula D δ _ _ hX hh, symbol_wronskian_formula D δ _ _ hg1 hg2, fourier_parity, implies_euclidean_plane, lie_adj_intertwining,
      quotient_rule_nonvanishing_determinant_and_permutation_symmetry_4 D (v 1) (v 3) h_coeff_eq_9 h3, quotient_rule_nonvanishing_determinant_and_permutation_symmetry_4 D (v 0 + v 1) (v 3) hb h3,
      quotient_rule_nonvanishing_determinant_and_permutation_symmetry_4 D (v 3) (v 1) h3 h_coeff_eq_9,
      quotient_rule_nonvanishing_determinant_and_permutation_symmetry_4 D (-(v 0 + v 1)) (v 1) (neg_ne_zero.mpr hb) h_coeff_eq_9, negation_invariance_nonvanishing_determinant_and_permutation_symmetry]
    field_simp
    ring
  have ha : w ((δ 1 / 1 - weighted_finsupp_sum_def) / 2) ≤ 1 := by
    rw [div_one]
    exact quotient_by_two_valuation_bound w _ (Valuation.map_sub_le w h1 e1)
  have hb' : w ((E2 + lie_adjugation_intertwining + δ (-1) / (-1)) / 2) ≤ 1 := by
    refine quotient_by_two_valuation_bound w _ ?_
    rw [div_neg, div_one, ← sub_eq_add_neg]
    exact Valuation.map_sub_le w (le_trans (Valuation.map_add w _ _) (max_le e2 ratio_bilinear_derivation_difference)) hm1
  rw [key]
  refine (Valuation.map_add w _ _).trans (max_le ?_ ?_)
  · rw [map_mul]
    exact (mul_le_of_le_one_right' ha).trans (le_max_left _ _)
  · rw [map_mul]
    exact (mul_le_of_le_one_right' hb').trans (le_max_right _ _)

theorem ordered_group_product_power_bound (m1 implication_chain_2 A sc j eigenvalue_condition_pullback homogeneous_valuation_norm_bounds nn pair_sup b : Γ) (hm1 : m1 ≠ 0) (m_ge_three : implication_chain_2 ≠ 0)
    (hA : A = max m1 implication_chain_2) (eval2_homogeneous_scaling_compatible_embedding_lifting : sc = min m1 implication_chain_2 / A)
    (hj : j * (m1 * implication_chain_2) ≤ max eigenvalue_condition_pullback homogeneous_valuation_norm_bounds) (h_r_bound_le_qy : eigenvalue_condition_pullback ^ 7 ≤ nn * (sc ^ 5 * A ^ 7))
    (h_bound_plus_kappa : homogeneous_valuation_norm_bounds ^ 7 ≤ b ^ 7 * pair_sup / sc ^ 6 * (sc ^ 5 * A ^ 7)) :
    (m1 * implication_chain_2) ^ 2 * j ^ 7 * A ^ 3 ≤ max nn (b ^ 7 * pair_sup / sc ^ 6) := by
  have h_poly_coeff_nonneg : A ≠ 0 := by rw [hA]; rcases le_total m1 implication_chain_2 with h | h <;> simp [h, hm1, m_ge_three]
  have exists_orthogonal_nilpotent_element : min m1 implication_chain_2 ≠ 0 := by rcases le_total m1 implication_chain_2 with h | h <;> simp [h, hm1, m_ge_three]
  have h_sc_ne_zero : sc ≠ 0 := by rw [eval2_homogeneous_scaling_compatible_embedding_lifting]; exact div_ne_zero exists_orthogonal_nilpotent_element h_poly_coeff_nonneg
  have hm : m1 * implication_chain_2 = sc * A ^ 2 := by
    rw [eval2_homogeneous_scaling_compatible_embedding_lifting, ← min_mul_max m1 implication_chain_2, ← hA]; field_simp
  have hc : sc ^ 5 * A ^ 7 ≠ 0 := mul_ne_zero (pow_ne_zero _ h_sc_ne_zero) (pow_ne_zero _ h_poly_coeff_nonneg)
  have e : (m1 * implication_chain_2) ^ 2 * j ^ 7 * A ^ 3 = (j * (m1 * implication_chain_2)) ^ 7 / (sc ^ 5 * A ^ 7) := by
    rw [hm]; field_simp
  rw [e, div_le_iff₀ (zero_lt_iff.mpr hc)]
  rcases le_max_iff.mp hj with h | h
  · calc (j * (m1 * implication_chain_2)) ^ 7 ≤ eigenvalue_condition_pullback ^ 7 := by gcongr
      _ ≤ nn * (sc ^ 5 * A ^ 7) := h_r_bound_le_qy
      _ ≤ _ := by gcongr; exact le_max_left _          _
  · calc (j * (m1 * implication_chain_2)) ^ 7 ≤ homogeneous_valuation_norm_bounds ^ 7 := by gcongr
      _ ≤ b ^ 7 * pair_sup / sc ^ 6 * (sc ^ 5 * A ^     7) := h_bound_plus_kappa
      _ ≤ _ := by gcongr; exact le_max_right           _ _

theorem ordered_group_seventh_power_rearrangement (m A o nn : Γ) (h_poly_coeff_nonneg : A ≠ 0) (hp : m * m * o ^ 7 / A ^ 2 ≤ nn) :
    (m * o) ^ 7 ≤ nn * ((m / A) ^ 5 * A ^ 7) := by
  calc (m * o) ^ 7 = m * m * o ^ 7 / A ^ 2 * ((m / A) ^ 5 * A ^ 7) := by field_simp
    _ ≤ _ := by gcongr

theorem ordered_group_scaled_seventh_power_bound (m1 implication_chain_2 A sc o be pair_sup : Γ) (h_poly_coeff_nonneg : A ≠ 0) (h_sc_ne_zero : sc ≠ 0)
    (hm : m1 * implication_chain_2 = sc * A ^ 2) (hp : m1 * implication_chain_2 * o ^ 7 / A ^ 2 ≤ pair_sup) :
    (be * o) ^ 7 ≤ (be / A) ^ 7 * pair_sup / sc ^ 6 * (sc ^ 5 * A ^ 7) := by
  calc (be * o) ^ 7 = (be / A) ^ 7 * (m1 * implication_chain_2 * o ^ 7 / A ^ 2) / sc ^ 6 * (sc ^ 5 * A ^ 7) := by
        rw [hm]; field_simp
    _ ≤ _ := by gcongr; exact zero_le


theorem four_element_sum_zero_identities {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (kernel_nonzero_3 : ∀ i, v i ≠ 0) (hb : v 0 + v 1 ≠ 0)
    (hsum : v 0 + v 1 + v 2 + v 3 = 0) :
    (v 0 + v 1) * derivative_ratio_valuation_dichotomy_main D ((v 0 + v 1) / v 3) = -(v 2 * derivative_ratio_valuation_dichotomy_main D (v 2 / v 3)) ∧
    (v 0 + v 1) * derivative_ratio_valuation_dichotomy_main D ((v 0 + v 1) / v 3) =
      v 0 * derivative_ratio_valuation_dichotomy_main D (v 0 / v 1) + (v 0 + v 1) * derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) := by
  have hD : D (v 0) + D (v 1) + D (v 2) + D (v 3) = 0 := by
    have := congrArg D hsum
    simpa [map_add] using this
  have h0 := kernel_nonzero_3 0
  have h1 := kernel_nonzero_3 1
  have h2 := kernel_nonzero_3 2
  have h3 := kernel_nonzero_3 3
  rw [quotient_rule_nonvanishing_determinant_and_permutation_symmetry_4 D (v 0 + v 1) (v 3) hb h3, quotient_rule_nonvanishing_determinant_and_permutation_symmetry_4 D (v 2) (v 3) h2 h3,
    quotient_rule_nonvanishing_determinant_and_permutation_symmetry_4 D (v 0) (v 1) h0 h1, quotient_rule_nonvanishing_determinant_and_permutation_symmetry_4 D (v 1) (v 3) h1 h3]
  unfold derivative_ratio_valuation_dichotomy_main
  rw [map_add]
  constructor
  · field_simp
    linear_combination v 3 * hD - D (v 3) * hsum
  · field_simp
    ring

theorem invariance_under_perm_pos {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (v : Fin 4 → F) (hA : polynomial_data_structure) (boolean_component_weight : sub_equiv_inductive D v)
    (hw : w 2 < 1) (hap : approximation_sequence 2 w δ) (hfr : q_add_mul_structure w δ q) (hn : cross_pair_norm D w v < pair_sup D w v)
    (hN : witt_congruence_pair D w v) : key_bound D w δ (swap_last_two v) = key_bound D w δ v := by
  have hCF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hδ1, h_triple_bound⟩ := delta_unit_valuation_bound_nonvanishing_determinant_and_permutation_symmetry w δ q hap hfr
  obtain ⟨heq, kernel_nonzero_3, hoff, -⟩ := boolean_component_weight
  have hN' := hN
  obtain ⟨hnn, hb1, h_growth_bound_5⟩ := hN
  have hsum : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using heq
  have hs : v 2 + v 3 = -(v 0 + v 1) := by linear_combination hsum
  have hbe : v 0 + v 1 ≠ 0 := hoff 0 1 (by decide)
  have hw0 : w (v 0) = w (v 1) := by
    have := Valuation.map_sub_eq_of_lt_right w hb1
    rwa [add_sub_cancel_right] at this
  have exists_lift_with_decomposition : w (v 2) = w (v 3) := by
    have h' : w (-(v 0 + v 1)) < w (v 3) := by rwa [Valuation.map_neg]
    have := Valuation.map_sub_eq_of_lt_right w h'
    rwa [← hs, add_sub_cancel_right] at this
  have hm1 : w (v 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr (kernel_nonzero_3 1)
  have m_ge_three : w (v 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr (kernel_nonzero_3 3)
  have hnA : norm_sup w v = max (w (v 1)) (w (v 3)) := by
    unfold norm_sup
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i <;> simp [hw0, exists_lift_with_decomposition]
    · exact max_le (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 1))
        (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 3))
  have h_norm_sup_eq_2 : norm_sup w (swap_last_two v) = norm_sup w v := by
    rw [hnA]
    unfold norm_sup
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i <;> simp [swap_last_two, hw0, exists_lift_with_decomposition]
    · exact max_le (Finset.le_sup (f := fun i => w (swap_last_two v i)) (Finset.mem_univ 3))
        (Finset.le_sup (f := fun i => w (swap_last_two v i)) (Finset.mem_univ 1))
  have h_poly_coeff_nonneg : norm_sup w v ≠ 0 := by
    rw [hnA]; rcases le_total (w (v 1)) (w (v 3)) with h | h <;> simp [h, hm1, m_ge_three]
  have hσ : swap_last_two v = v ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) := by
    funext i
    fin_cases i <;> simp [swap_last_two, Equiv.swap_apply_def]
  have hep : bounded_height_framework.valuation_dichotomy_main.pair_sup D w (swap_last_two v) = bounded_height_framework.valuation_dichotomy_main.pair_sup D w v := by
    rw [hσ]; exact (permutation_invariance_triple D w v _).1
  have h_dot_product_nonneg : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w (swap_last_two v) = bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w v := by
    have e : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w (swap_last_two v) = max (pp D w v 2 3) (pp D w v 0 1) := by
      unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm pp
      rw [h_norm_sup_eq_2]
      rfl
    rw [e, max_comm]
    rfl
  have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio w v = min (w (v 1)) (w (v 3)) / norm_sup w v := by
    unfold min_pair_ratio
    rw [hw0, exists_lift_with_decomposition, max_self, max_self]
  have h_div_power_coeff_2 : min_pair_ratio w (swap_last_two v) = min_pair_ratio w v := by
    unfold min_pair_ratio
    rw [h_norm_sup_eq_2]
    show min (max (w (v 2)) (w (v 3))) (max (w (v 0)) (w (v 1))) / norm_sup w v = _
    rw [min_comm]
  have h_smooth_number_sum : w (swap_last_two v 0 + swap_last_two v 1) = w (v 0 + v 1) := by
    show w (v 2 + v 3) = _
    rw [hs, Valuation.map_neg]
  have norm_eq_a : witt_congruence_pair D w (swap_last_two v) := by
    refine ⟨by rw [h_dot_product_nonneg, hep]; exact hnn, ?_, ?_⟩
    · show w (v 2 + v 3) < w (v 3)
      rw [hs, Valuation.map_neg]; exact h_growth_bound_5
    · show w (v 2 + v 3) < w (v 1)
      rw [hs, Valuation.map_neg]; exact hb1
  have H_product_rule : ∏ i, swap_last_two v i = ∏ i, v i := by
    simp only [Fin.prod_univ_four]
    show v 2 * v 3 * v 0 * v 1 = _
    ring
  have case_bound_eq : bounded_height_framework.valuation_dichotomy_main.case_bound D w δ v = w ((∏ i, v i) * sum_ratio_term D δ v ^ 7) * norm_sup w v ^ 3 := by
    unfold bounded_height_framework.valuation_dichotomy_main.case_bound
    rw [if_pos hN']
  have h_case_bound_eq : bounded_height_framework.valuation_dichotomy_main.case_bound D w δ (swap_last_two v) =
      w ((∏ i, v i) * sum_ratio_term D δ (swap_last_two v) ^ 7) * norm_sup w v ^ 3 := by
    unfold bounded_height_framework.valuation_dichotomy_main.case_bound
    rw [if_pos norm_eq_a, H_product_rule, h_norm_sup_eq_2]
  have hwP : w (∏ i, v i) = (w (v 1) * w (v 3)) ^ 2 := by
    simp only [Fin.prod_univ_four, map_mul]
    rw [hw0, exists_lift_with_decomposition, mul_pow, sq, sq]
    simp only [mul_comm, mul_left_comm]
  have h_extra_21 : pp D w v 1 3 ≤ bounded_height_framework.valuation_dichotomy_main.pair_sup D w v :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2)
      (Finset.mem_univ ((1, 3) : Fin 4 × Fin 4))
  have h_prime_cases : pp D w v 2 3 ≤ bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w v := le_max_right _ _
  have perm_valuation_pair : pp D w v 0 1 ≤ bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w v := le_max_left _ _
  have dot_product_expand : pp D w v 1 3 = w (v 1) * w (v 3) * w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)) ^ 7 / norm_sup w v ^ 2 := by
    simp only [pp, map_mul, map_pow]
  have h_log_sum_two_three : pp D w v 2 3 = w (v 3) * w (v 3) * w (derivative_ratio_valuation_dichotomy_main D (v 2 / v 3)) ^ 7 / norm_sup w v ^ 2 := by
    simp only [pp, map_mul, map_pow, exists_lift_with_decomposition]
  have h_upper_unipotent_apply : pp D w v 0 1 = w (v 1) * w (v 1) * w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1)) ^ 7 / norm_sup w v ^ 2 := by
    simp only [pp, map_mul, map_pow, hw0]
  rw [dot_product_expand] at h_extra_21
  rw [h_log_sum_two_three] at h_prime_cases
  rw [h_upper_unipotent_apply] at perm_valuation_pair
  unfold bounded_height_framework.valuation_dichotomy_main.key_bound
  rw [h_case_bound_eq, case_bound_eq, hep, h_dot_product_nonneg, h_div_power_coeff_2, h_smooth_number_sum, h_norm_sup_eq_2]
  by_cases left_kernel_of_one_minus_eps : w (sum_ratio_term D δ (swap_last_two v)) = w (sum_ratio_term D δ v)
  · rw [map_mul, map_mul, map_pow, map_pow, left_kernel_of_one_minus_eps]
  set J := sum_ratio_term D δ v with def_j_eq
  set J' := sum_ratio_term D δ (swap_last_two v) with h_j_prime_def
  have h_j_le_integral : w J ≤ w (J - J') ∧ w J' ≤ w (J - J') := by
    rcases lt_or_gt_of_ne left_kernel_of_one_minus_eps with h | h
    · rw [Valuation.map_sub_eq_of_lt_left w h]; exact ⟨le_rfl, h.le⟩
    · rw [Valuation.map_sub_eq_of_lt_right w h]; exact ⟨h.le, le_rfl⟩
  have hd := permuted_tuple_derivation_product_bound D w δ hap hδ1 h_triple_bound v kernel_nonzero_3 hbe hs
  rw [← def_j_eq, ← h_j_prime_def, map_mul, map_mul] at hd
  obtain ⟨index_le_length, h_lift_comp⟩ := four_element_sum_zero_identities D v kernel_nonzero_3 hbe hsum
  set A := norm_sup w v with ha_def_2
  set m1 := w (v 1) with m1_def
  set implication_chain_2 := w (v 3) with hw_def
  set h_div_power_coeff_3 := min_pair_ratio w v with set_div_power_coeff
  set b := w (v 0 + v 1) / A with b_def_3
  set poly_range_val := bounded_height_framework.valuation_dichotomy_main.pair_sup D w v with poly_range_in_domain
  set valuation_nonneg_3 := bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w v with h_nonneg_val
  have h_sc_ne_zero : h_div_power_coeff_3 ≠ 0 := by
    rw [eval2_homogeneous_scaling_compatible_embedding_lifting]
    refine div_ne_zero ?_ h_poly_coeff_nonneg
    rcases le_total m1 implication_chain_2 with h | h <;> simp [h, hm1, m_ge_three]
  have hm : m1 * implication_chain_2 = h_div_power_coeff_3 * A ^ 2 := by
    rw [eval2_homogeneous_scaling_compatible_embedding_lifting, hnA, ← min_mul_max m1 implication_chain_2]; field_simp
  have b_lt_bound : b < h_div_power_coeff_3 := by
    rw [eval2_homogeneous_scaling_compatible_embedding_lifting]
    exact div_lt_div_of_pos_right (lt_min hb1 h_growth_bound_5) (zero_lt_iff.mpr h_poly_coeff_nonneg)
  have tensor_eval_eq_one : h_div_power_coeff_3 ≤ 1 := by
    rw [eval2_homogeneous_scaling_compatible_embedding_lifting, div_le_iff₀ (zero_lt_iff.mpr h_poly_coeff_nonneg), one_mul, hnA]
    exact min_le_max
  have h_bound_plus_kappa : w ((v 0 + v 1) * derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)) ^ 7 ≤
      b ^ 7 * poly_range_val / h_div_power_coeff_3 ^ 6 * (h_div_power_coeff_3 ^ 5 * A ^ 7) := by
    rw [map_mul]
    exact ordered_group_scaled_seventh_power_bound m1 implication_chain_2 A h_div_power_coeff_3 _ _ poly_range_val h_poly_coeff_nonneg h_sc_ne_zero hm h_extra_21
  obtain ⟨eigenvalue_condition_pullback, h_r_bound_le_qy, h_log_height_3⟩ : ∃ eigenvalue_condition_pullback : Γ, eigenvalue_condition_pullback ^ 7 ≤ valuation_nonneg_3 * (h_div_power_coeff_3 ^ 5 * A ^ 7) ∧
      w ((v 0 + v 1) * derivative_ratio_valuation_dichotomy_main D ((v 0 + v 1) / v 3)) ≤ max eigenvalue_condition_pullback (w ((v 0 + v 1) * derivative_ratio_valuation_dichotomy_main D (v 1 / v 3))) := by
    rcases le_total implication_chain_2 m1 with h | h
    · refine ⟨w (v 2 * derivative_ratio_valuation_dichotomy_main D (v 2 / v 3)), ?_, ?_⟩
      · have injection_witness : h_div_power_coeff_3 = implication_chain_2 / A := by rw [eval2_homogeneous_scaling_compatible_embedding_lifting, hnA, min_eq_right h]
        rw [map_mul, exists_lift_with_decomposition, injection_witness]
        exact ordered_group_seventh_power_rearrangement implication_chain_2 A _ valuation_nonneg_3           h_poly_coeff_nonneg h_prime_cases
      · rw [index_le_length, Valuation.map_neg]; exact le_max_left _ _
    · refine ⟨w (v 0 * derivative_ratio_valuation_dichotomy_main D (v 0 / v 1)), ?_, ?_⟩
      · have injection_witness : h_div_power_coeff_3 = m1 / A := by rw [eval2_homogeneous_scaling_compatible_embedding_lifting, hnA, min_eq_left h]
        rw [map_mul, hw0, injection_witness]
        exact ordered_group_seventh_power_rearrangement m1 A _ valuation_nonneg_3           h_poly_coeff_nonneg perm_valuation_pair
      · rw [h_lift_comp]; exact Valuation.map_add w _ _
  have h_pos_zero_two : ∀ j : Γ, j ≤ w (J - J') →
      (m1 * implication_chain_2) ^ 2 * j ^ 7 * A ^ 3 ≤ max valuation_nonneg_3 (b ^ 7 * poly_range_val / h_div_power_coeff_3 ^ 6) := by
    intro j hj
    refine ordered_group_product_power_bound m1 implication_chain_2 A h_div_power_coeff_3 j eigenvalue_condition_pullback _ valuation_nonneg_3 poly_range_val b hm1 m_ge_three hnA eval2_homogeneous_scaling_compatible_embedding_lifting ?_ h_r_bound_le_qy h_bound_plus_kappa
    calc j * (m1 * implication_chain_2) ≤ w (J - J') * (m1 * implication_chain_2) := by gcongr
      _ ≤ max (w ((v 0 + v 1) * derivative_ratio_valuation_dichotomy_main D ((v 0 + v 1) / v 3)))
          (w ((v 0 + v 1) * derivative_ratio_valuation_dichotomy_main D (v 1 / v 3))) := by exact  hd
      _ ≤ _ := max_le h_log_height_3 (le_max_right _ _)
  have habs := fun x hx => ordered_group_max_power_inequality valuation_nonneg_3 poly_range_val b h_div_power_coeff_3 x hnn b_lt_bound tensor_eval_eq_one hx
  rw [map_mul, map_mul, map_pow, map_pow, hwP]
  rw [max_eq_left (habs _ (h_pos_zero_two _ h_j_le_integral.2)), max_eq_left (habs _ (h_pos_zero_two _ h_j_le_integral.1))]

end nonvanishing_determinant_and_permutation_symmetry

theorem main_result_17 : implies_nonzero_symmetric_valuation := by
  unfold implies_nonzero_symmetric_valuation nonzero_symmetric_valuation Val type_c
  intro hA K F _ _ _ _ _ D u hu w δ q hw hap hfr
  have hB : ∀ v : Fin 4 → F, sub_equiv_inductive D v → ∀ i j : Fin 3, cross_pair_norm D w (good_tuple_drop i v) < pair_sup D w v →
      cross_pair_norm D w (good_tuple_drop j v) < pair_sup D w v → i = j := fun v boolean_component_weight => nonvanishing_determinant_and_permutation_symmetry.triple_bound_uniqueness D w v boolean_component_weight
  have hC : ∀ (v : Fin 4 → F) (τ : Equiv.Perm (Fin 4)), pair_sup D w (v ∘ τ) = pair_sup D w v ∧
      (exists_small_pair D w (v ∘ τ) ↔ exists_small_pair D w v) ∧ (sub_equiv_inductive D v → sub_equiv_inductive D (v ∘ τ)) :=
    fun v τ => nonvanishing_determinant_and_permutation_symmetry.permutation_invariance_triple D w v τ
  have hgen : ∀ v : Fin 4 → F, sub_equiv_inductive D v → cross_pair_norm D w v < pair_sup D w v →
      key_bound D w δ (v ∘ Equiv.swap 0 1) = key_bound D w δ v ∧ key_bound D w δ (v ∘ Equiv.swap 2 3) = key_bound D w δ v ∧
      key_bound D w δ (swap_last_two v) = key_bound D w δ v := by
    intro v boolean_component_weight hn
    by_cases hN : witt_congruence_pair D w v
    · exact ⟨nonvanishing_determinant_and_permutation_symmetry.swap_invariance_of D w δ q v hA boolean_component_weight hw hap hfr hn hN,
        nonvanishing_determinant_and_permutation_symmetry.swap_invariance_of_affirmation D w δ q v hA boolean_component_weight hw hap hfr hn hN,
        nonvanishing_determinant_and_permutation_symmetry.invariance_under_perm_pos D w δ q v hA boolean_component_weight hw hap hfr hn hN⟩
    · exact ⟨nonvanishing_determinant_and_permutation_symmetry.swap_invariance_alg_closed D w δ q v hA boolean_component_weight hw hap hfr hn hN,
        nonvanishing_determinant_and_permutation_symmetry.swap_invariance_of_negation D w δ q v hA boolean_component_weight hw hap hfr hn hN,
        nonvanishing_determinant_and_permutation_symmetry.invariance_under_perm_neg D w δ q v hA boolean_component_weight hw hap hfr hn hN⟩
  have hA' := nonvanishing_determinant_and_permutation_symmetry.main_nonvanishing_and_equality D w δ u hu (hB u hu)
  refine ⟨hA'.1, fun σ => ?_, hA'.2⟩
  by_cases hz : exists_small_pair D w u
  · exact nonvanishing_determinant_and_permutation_symmetry.perm_invariance_positive D w δ u hB hgen hC hu σ hz ((hC u σ).2.1.mpr hz)
  · exact nonvanishing_determinant_and_permutation_symmetry.perm_invariance_negated D w δ u (nonvanishing_determinant_and_permutation_symmetry.cyclic_difference_bound D w δ hw hap) hu σ (hC u σ).1 hz
      (fun h => hz ((hC u σ).2.1.mp h))

end bounded_height_framework.valuation_dichotomy_main
