import Proofs.height_product_formulation
section

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open _root_.NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem log_sum_inequality_bound {n : ℕ} (f : Fin (n + 1) → ℝ) (hf : ∀ r, 0 < f r)
    (k : Fin (n + 1)) {a c : ℝ} (hc : 0 < c) (ha : f k ≤ c * a) :
    ((n : ℝ) + 1) * Real.log (f k) - ∑ r, Real.log (f r) - n * Real.log c ≤
      ∑ i : Fin n, Real.log (a / f (k.succAbove i)) := by
  have ha0 : 0 < a := pos_of_mul_pos_right ((hf k).trans_le ha) hc.le
  have nonvanishing_log_representation : Real.log (f k) ≤ Real.log c + Real.log a := by
    rw [← Real.log_mul hc.ne' ha0.ne']
    exact Real.log_le_log (hf k) ha
  have hsplit : ∑ r, Real.log (f r) = Real.log (f k) + ∑ i : Fin n, Real.log (f (k.succAbove i)) :=
    Fin.sum_univ_succAbove _ k
  have log_height_division_bound : ∑ i : Fin n, Real.log (a / f (k.succAbove i)) =
      n * Real.log a - ∑ i : Fin n, Real.log (f (k.succAbove i)) := by
    rw [Finset.sum_congr rfl fun i _ => Real.log_div ha0.ne' (hf (k.succAbove i)).ne',
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [log_height_division_bound, hsplit]
  nlinarith [mul_le_mul_of_nonneg_left nonvanishing_log_representation hn]

omit [NumberField K] in
private theorem linear_independent_succ_above_height_and_lattice_definitions_2 (n : ℕ) (k : Fin (n + 1)) :
    LinearIndependent K fun i => unit_vector_matrix (K := K) n (k.succAbove i) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  obtain ⟨G, h_g_le_k, h_q_2⟩ : ∃ G : Fin (n + 1) → K, G k = 0 ∧ ∀ i, G (k.succAbove i) = g i :=
    ⟨Fin.insertNth k 0 g, Fin.insertNth_apply_same _ _ _, Fin.insertNth_apply_succAbove _ _ _⟩
  have hsum : ∑ r, G r • unit_vector_matrix (K := K) n r = 0 := by
    rw [Fin.sum_univ_succAbove _ k, h_g_le_k, zero_smul, zero_add]
    simpa only [h_q_2] using hg
  have hypothesis_name : ∀ j : Fin n, G 0 + G j.succ = 0 := by
    intro j
    have h := congrFun hsum j
    simpa [Finset.sum_apply, unit_vector_matrix, Fin.sum_univ_succ, Fin.succ_ne_zero, Fin.succ_inj] using h
  have h0 : G 0 = 0 := by
    by_cases hk : k = 0
    · exact hk ▸ h_g_le_k
    · obtain ⟨s, rfl⟩ := Fin.exists_succ_eq.mpr hk
      have := hypothesis_name s
      rw [h_g_le_k, add_zero] at this
      exact this
  have hG : ∀ r, G r = 0 := by
    intro r
    refine Fin.cases h0 (fun j => ?_) r
    have := hypothesis_name j
    rw [h0, zero_add] at this
    exact this
  intro i
  rw [← h_q_2 i]
  exact hG _

omit [NumberField K] in
private theorem succ_above_dot_product_identity {n : ℕ} (x : Fin (n + 1) → K) (hx : ∑ i, x i = 0)
    (r : Fin (n + 1)) :
    unit_vector_matrix n r ⬝ᵥ (fun j : Fin n => x j.succ) = if r = 0 then -x 0 else x r := by
  rw [Fin.sum_univ_succ] at hx
  refine Fin.cases ?_ (fun s => ?_) r
  · simp [dotProduct, unit_vector_matrix]
    linear_combination hx
  · simp [dotProduct, unit_vector_matrix, Fin.succ_ne_zero, Fin.succ_inj]

theorem sum_zero_vector_height_bound_instance : sum_zero_vector_height_bound_height_and_lattice_definitions_3 := by
  classical
  intro K _ _ n hn x hsum norm_sq_le_bound
  have hx0 : ∀ r, x r ≠ 0 := by
    intro r
    have h := norm_sq_le_bound {r} (Finset.singleton_nonempty r) (by
      intro h
      have := congrArg Finset.card h
      rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at this
      omega)
    simpa using h
  have psi_single_dot_v_eq_psi_v := succ_above_dot_product_identity x hsum
  have h_matrix_inverse : ∀ (w : InfinitePlace K) r,
      w (unit_vector_matrix n r ⬝ᵥ (fun j : Fin n => x j.succ)) = w (x r) := by
    intro w r
    rw [psi_single_dot_v_eq_psi_v r]
    split_ifs with h
    · rw [h, InfinitePlace.coe_apply, InfinitePlace.coe_apply, AbsoluteValue.map_neg]
    · rfl
  have h_f : ∀ (v : FinitePlace K) r,
      v (unit_vector_matrix n r ⬝ᵥ (fun j : Fin n => x j.succ)) = v (x r) := by
    intro v r
    rw [psi_single_dot_v_eq_psi_v r]
    split_ifs with h
    · rw [h, FinitePlace.coe_apply, FinitePlace.coe_apply, AbsoluteValue.map_neg]
    · rfl
  have x_in_d : x 0 = -∑ j : Fin n, x j.succ := by
    rw [Fin.sum_univ_succ] at hsum
    linear_combination hsum
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h_in_cone : ∀ w : InfinitePlace K, ∃ k, w (x k) = infinite_place_sup_norm_height_and_lattice_definitions w x := fun w => exists_eq_ciSup_of_finite
  have h_norm_ne_zero : ∀ v : FinitePlace K, ∃ k, v (x k) = finite_place_sup_norm v x := fun v => exists_eq_ciSup_of_finite
  choose scaling_factor_is_one_and_matrix_factorization h_in_cone using h_in_cone
  choose local_system_index_fintype h_norm_ne_zero using h_norm_ne_zero
  have sup_norm_pos : ∀ w : InfinitePlace K, 0 < infinite_place_sup_norm_height_and_lattice_definitions w x := fun w => by
    rw [← h_in_cone w]; exact InfinitePlace.pos_iff.mpr (hx0 _)
  have finite_place_sup_pos : ∀ v : FinitePlace K, 0 < finite_place_sup_norm v x := fun v => by
    rw [← h_norm_ne_zero v]; exact FinitePlace.pos_iff.mpr (hx0 _)
  have limit_of_frobenius_twists : ∀ w : InfinitePlace K, infinite_place_sup_norm_height_and_lattice_definitions w x ≤ n * infinite_place_sup_norm_height_and_lattice_definitions w (fun j : Fin n => x j.succ) := by
    intro w
    have hy : ∀ j : Fin n, w (x j.succ) ≤ infinite_place_sup_norm_height_and_lattice_definitions w (fun j : Fin n => x j.succ) := fun j =>
      le_ciSup (Finite.bddAbove_range (fun j : Fin n => w (x j.succ))) j
    have hy0 : 0 ≤ infinite_place_sup_norm_height_and_lattice_definitions w (fun j : Fin n => x j.succ) :=
      (apply_nonneg w _).trans (hy ⟨0, by omega⟩)
    change (⨆ i, w (x i)) ≤ _
    refine ciSup_le fun r => ?_
    refine Fin.cases ?_ (fun s => ?_) r
    · change w (x 0) ≤ _
      rw [x_in_d, InfinitePlace.coe_apply, AbsoluteValue.map_neg]
      refine (AbsoluteValue.sum_le _ _ _).trans ?_
      refine (Finset.sum_le_sum fun j _ => hy j).trans ?_
      simp
    · exact (hy s).trans (le_mul_of_one_le_left hy0 hn1)
  have evaluate_at_onepoint : ∀ v : FinitePlace K, finite_place_sup_norm v x ≤ 1 * finite_place_sup_norm v (fun j : Fin n => x j.succ) := by
    intro v
    rw [one_mul]
    have hy : ∀ j : Fin n, v (x j.succ) ≤ finite_place_sup_norm v (fun j : Fin n => x j.succ) := fun j =>
      le_ciSup (Finite.bddAbove_range (fun j : Fin n => v (x j.succ))) j
    have hy0 : 0 ≤ finite_place_sup_norm v (fun j : Fin n => x j.succ) :=
      (apply_nonneg v _).trans (hy ⟨0, by omega⟩)
    change (⨆ i, v (x i)) ≤ _
    refine ciSup_le fun r => ?_
    refine Fin.cases ?_ (fun s => hy s) r
    change v (x 0) ≤ _
    rw [x_in_d, FinitePlace.coe_apply, AbsoluteValue.map_neg, ← FinitePlace.coe_apply]
    exact Finset.sum_induction _ (fun z => v z ≤ finite_place_sup_norm v (fun j : Fin n => x j.succ))
      (fun a b ha hb => (FinitePlace.add_le v a b).trans (max_le ha hb)) (by simpa using hy0)
      (fun j _ => hy j)
  have hU : (⋃ r, Function.mulSupport fun v : FinitePlace K => v (x r)).Finite :=
    Set.finite_iUnion fun r => FinitePlace.hasFiniteMulSupport (hx0 r)
  set U := hU.toFinset
  have h_subset_range : ∀ r, Function.mulSupport (fun v : FinitePlace K => v (x r)) ⊆ (U : Set (FinitePlace
      K)) :=
    fun r v boolean_component_weight => Finset.mem_coe.mpr (hU.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨r, boolean_component_weight⟩))
  have h_not_in_lead : ∀ v, v ∉ U → ∀ r, v (x r) = 1 := by
    intro v boolean_component_weight r
    by_contra h
    exact boolean_component_weight (Finset.mem_coe.mp (h_subset_range r (Function.mem_mulSupport.mpr h)))
  set P : FinitePlace K → Prop := fun v => ∃ i j, v (x i) ≠ v (x j) with h_p_def
  have h_remaining_assumption : ∀ v, ¬ P v → ∀ r, finite_place_sup_norm v x = v (x r) := by
    intro v boolean_component_weight r
    simp only [h_p_def, not_exists, not_not] at boolean_component_weight
    unfold finite_place_sup_norm
    rw [show (fun i => v (x i)) = fun _ => v (x r) from funext fun i => boolean_component_weight i r]
    exact ciSup_const
  have h_product_bound_2 : ∀ v, P v → v ∈ U := by
    intro v boolean_component_weight
    by_contra h
    obtain ⟨i, j, hij⟩ := boolean_component_weight
    exact hij (by rw [h_not_in_lead v h i, h_not_in_lead v h j])
  set T := U.filter P with ht_def
  refine ⟨T, fun w => (scaling_factor_is_one_and_matrix_factorization w).succAbove, fun v => (local_system_index_fintype v).succAbove,
    And.intro (fun w => linear_independent_succ_above_height_and_lattice_definitions_2 n _)
      (fun v _ => linear_independent_succ_above_height_and_lattice_definitions_2 n _), ?_, ?_⟩
  ·
    unfold product_abs_norms_finite_places normalized_place_height
    congr 1
    rw [Real.log_prod fun v _ => Nat.cast_ne_zero.mpr
      (Ideal.absNorm_eq_zero_iff.not.mpr v.maximalIdeal.ne_bot)]
    rw [finsum_eq_sum_of_support_subset (s := U), ht_def, Finset.sum_filter]
    intro v boolean_component_weight
    rw [Function.mem_support] at boolean_component_weight
    refine Finset.mem_coe.mpr (h_product_bound_2 v ?_)
    by_contra h
    exact boolean_component_weight (if_neg h)
  ·
    set d : ℝ := (Module.finrank ℚ K : ℝ) with hd
    have moller_character_formula : 0 < d := by rw [hd]; exact_mod_cast Module.finrank_pos
    have h_nonzero_conductor : ∑ w : InfinitePlace K, (w.mult : ℝ) = d := by
      rw [hd]; exact_mod_cast InfinitePlace.sum_mult_eq
    have mul_support_subset_2 : Function.mulSupport (fun v : FinitePlace K => finite_place_sup_norm v x) ⊆ (U : Set (FinitePlace
        K)) := by
      intro v boolean_component_weight
      by_contra h
      apply Function.mem_mulSupport.mp boolean_component_weight
      have hP : ¬ P v := fun hp => h (Finset.mem_coe.mpr (h_product_bound_2 v hp))
      rw [h_remaining_assumption v hP 0, h_not_in_lead v (fun h' => h (Finset.mem_coe.mpr h')) 0]
    have aeval_rel_zero : Real.log (height_product_height_and_lattice_definitions x) = ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infinite_place_sup_norm_height_and_lattice_definitions w x) +
        ∑ v ∈ U, Real.log (finite_place_sup_norm v x) := by
      unfold height_product_height_and_lattice_definitions
      rw [finprod_eq_prod_of_mulSupport_subset _ mul_support_subset_2]
      rw [Real.log_mul (Finset.prod_ne_zero_iff.mpr fun w _ => (pow_pos (sup_norm_pos w) _).ne')
        (Finset.prod_ne_zero_iff.mpr fun v _ => (finite_place_sup_pos v).ne'),
        Real.log_prod fun w _ => (pow_pos (sup_norm_pos w) _).ne', Real.log_prod fun v _ => (finite_place_sup_pos
            v).ne']
      simp only [Real.log_pow]
    have hpf : ∀ r, ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w (x r)) +
        ∑ v ∈ U, Real.log (v (x r)) = 0 := by
      intro r
      have h := prod_abs_eq_one (hx0 r)
      rw [finprod_eq_prod_of_mulSupport_subset _ (h_subset_range r)] at h
      have h' := congrArg Real.log h
      rw [Real.log_one, Real.log_mul (Finset.prod_ne_zero_iff.mpr fun w _ =>
          (pow_pos (InfinitePlace.pos_iff.mpr (hx0 r)) _).ne')
        (Finset.prod_ne_zero_iff.mpr fun v _ => (FinitePlace.pos_iff.mpr (hx0 r)).ne'),
        Real.log_prod fun w _ => (pow_pos (InfinitePlace.pos_iff.mpr (hx0 r)) _).ne',
        Real.log_prod fun v _ => (FinitePlace.pos_iff.mpr (hx0 r)).ne'] at h'
      simpa only [Real.log_pow] using h'
    set e : ℝ := ∑ v ∈ U.filter (fun v => ¬ P v), Real.log (finite_place_sup_norm v x) with he
    have h_log_sum_split : ∑ v ∈ U, Real.log (finite_place_sup_norm v x) = ∑ v ∈ T, Real.log (finite_place_sup_norm v x) + e := by
      rw [he, ht_def, Finset.sum_filter_add_sum_filter_not]
    have h_log_sum_eq : ∀ r, ∑ v ∈ U, Real.log (v (x r)) = ∑ v ∈ T, Real.log (v (x r)) + e := by
      intro r
      rw [← Finset.sum_filter_add_sum_filter_not U P, he, ← ht_def]
      congr 1
      exact Finset.sum_congr rfl fun v boolean_component_weight => by rw [h_remaining_assumption v (Finset.mem_filter.mp boolean_component_weight).2 r]
    have hA : ∀ w : InfinitePlace K, ((n : ℝ) + 1) * Real.log (infinite_place_sup_norm_height_and_lattice_definitions w x) -
        ∑ r, Real.log (w (x r)) - n * Real.log n ≤
        ∑ i : Fin n, Real.log (infinite_place_sup_norm_height_and_lattice_definitions w (fun j : Fin n => x j.succ) /
          w (unit_vector_matrix n ((scaling_factor_is_one_and_matrix_factorization w).succAbove i) ⬝ᵥ (fun j : Fin n => x j.succ))) := by
      intro w
      simp only [h_matrix_inverse]
      rw [← h_in_cone w]
      exact log_sum_inequality_bound (fun r => w (x r)) (fun r => InfinitePlace.pos_iff.mpr (hx0 r))
        (scaling_factor_is_one_and_matrix_factorization w) quadratic_form_real_part_nonnegativity (by show w (x (scaling_factor_is_one_and_matrix_factorization w)) ≤ _; rw [h_in_cone w]; exact limit_of_frobenius_twists w)
    have hB : ∀ v : FinitePlace K, ((n : ℝ) + 1) * Real.log (finite_place_sup_norm v x) - ∑ r, Real.log (v (x r)) ≤
        ∑ i : Fin n, Real.log (finite_place_sup_norm v (fun j : Fin n => x j.succ) /
          v (unit_vector_matrix n ((local_system_index_fintype v).succAbove i) ⬝ᵥ (fun j : Fin n => x j.succ))) := by
      intro v
      simp only [h_f]
      rw [← h_norm_ne_zero v]
      have := log_sum_inequality_bound (fun r => v (x r)) (fun r => FinitePlace.pos_iff.mpr (hx0 r))
        (local_system_index_fintype v) one_pos (by show v (x (local_system_index_fintype v)) ≤ _; rw [h_norm_ne_zero v]; exact evaluate_at_onepoint v)
      simpa only [Real.log_one, mul_zero, sub_zero] using this
    have h_a_exists : ((n : ℝ) + 1) * ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infinite_place_sup_norm_height_and_lattice_definitions w x) -
        ∑ r, ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w (x r)) - d * (n * Real.log n) ≤
        ∑ w : InfinitePlace K, ∑ i : Fin n, (w.mult : ℝ) *
          Real.log (infinite_place_sup_norm_height_and_lattice_definitions w (fun j : Fin n => x j.succ) /
            w (unit_vector_matrix n ((scaling_factor_is_one_and_matrix_factorization w).succAbove i) ⬝ᵥ (fun j : Fin n => x j.succ))) := by
      have hle := Finset.sum_le_sum fun (w : InfinitePlace K) (_ : w ∈ Finset.univ) =>
        mul_le_mul_of_nonneg_left (hA w) (Nat.cast_nonneg (w.mult))
      refine le_of_eq_of_le ?_ (hle.trans_eq (Finset.sum_congr rfl fun w _ => by
          rw [Finset.mul_sum]))
      rw [← h_nonzero_conductor, Finset.mul_sum, Finset.sum_comm, Finset.sum_mul, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Finset.mul_sum]
      ring
    have card_eq_sum_dep : ((n : ℝ) + 1) * ∑ v ∈ T, Real.log (finite_place_sup_norm v x) - ∑ r, ∑ v ∈ T, Real.log (v (x r)) ≤
        ∑ v ∈ T, ∑ i : Fin n, Real.log (finite_place_sup_norm v (fun j : Fin n => x j.succ) /
          v (unit_vector_matrix n ((local_system_index_fintype v).succAbove i) ⬝ᵥ (fun j : Fin n => x j.succ))) := by
      refine le_of_eq_of_le ?_ (Finset.sum_le_sum fun v (_ : v ∈ T) => hB v)
      rw [Finset.mul_sum, Finset.sum_comm, ← Finset.sum_sub_distrib]
    have h_sum_log : ∑ r, ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w (x r)) +
        ∑ r, ∑ v ∈ T, Real.log (v (x r)) = -(((n : ℝ) + 1) * e) := by
      rw [← Finset.sum_add_distrib]
      have : ∀ r, ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w (x r)) +
          ∑ v ∈ T, Real.log (v (x r)) = -e := fun r => by linarith [hpf r, h_log_sum_eq r]
      simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    unfold normalized_log_sum_height_and_lattice_definitions degree_weight_finsupp
    beta_reduce
    rw [← hd, le_div_iff₀ moller_character_formula]
    have hgoal : (((n : ℝ) + 1) * (Real.log (height_product_height_and_lattice_definitions x) / d) - n * Real.log n) * d =
        ((n : ℝ) + 1) * Real.log (height_product_height_and_lattice_definitions x) - d * (n * Real.log n) := by
      first | (field_simp; ring) | field_simp
    rw [hgoal, aeval_rel_zero, h_log_sum_split]
    linarith [h_a_exists, card_eq_sum_dep, h_sum_log]

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
