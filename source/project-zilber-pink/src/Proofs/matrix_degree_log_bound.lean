module
public import Proofs.local_factor_decomposition

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace integer_matrix_height_bounds
open matroid_structure_entropy_decomposition_determinant_3 matroid_structure_entropy_decomposition_determinant_4.Sub Matrix
variable {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ']

theorem fromRows_additive_matrix_word_quotient_entropy (g : Matrix κ ι ℤ) (g' : Matrix κ' ι ℤ) :
    row_support_log_sum (fromRows g g') = row_support_log_sum g + row_support_log_sum g' := by
  rw [row_support_log_sum, Fintype.sum_sum_type]
  rfl

theorem sparse_matrix_log_bound {g : Matrix κ ι ℤ} {n : ℕ}
    (h : ∀ k, ∃ s : Finset ι, s.card ≤ n ∧ ∀ i, g k i ≠ 0 → i ∈ s) :
    row_support_log_sum g ≤ Fintype.card κ * Real.log (1 + n) := by
  unfold row_support_log_sum
  refine (Finset.sum_le_card_nsmul _ _ (Real.log (1 + n)) fun k _ => ?_).trans (by simp)
  obtain ⟨s, hs, hk⟩ := h k
  gcongr
  exact (Finset.card_le_card fun i hi => hk i (by simpa using hi)).trans hs

theorem log_linear_upper_bound_by_entropy {m : ℕ} {x : ℝ} (hx : 0 < x) (h : x ≤ 1 + m) : m * Real.log x ≤ entropy_bound_m m := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [entropy_bound_m]
  · unfold entropy_bound_m
    gcongr
    linarith [show (1 : ℝ) ≤ m by exact_mod_cast hm]

theorem log_two_linear_bound (m : ℕ) : m * Real.log 2 ≤ entropy_bound_m m := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [entropy_bound_m]
  · exact log_linear_upper_bound_by_entropy two_pos (by norm_cast; omega)

theorem bounded_entry_log_bound {g : Matrix κ ι ℤ} {q : ℕ} (h : ∀ k i, (g k i).natAbs ≤ q) :
    Real.log (matrix_max_abs_entry g) ≤ Real.log q := by
  rcases (matrix_max_abs_entry g).eq_zero_or_pos with h0 | h0
  · simp [h0, Real.log_natCast_nonneg]
  · exact Real.log_le_log (by exact_mod_cast h0) (mod_cast Finset.sup_le fun p _ => h p.1 p.2)

variable {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) {S S' : A.M.Sub ι}

theorem degree_bound_with_inverse [DecidableEq ι] (hS : A.sub_module_closure_inductive S) {g : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} {c : ℤ}
    (hc : c ≠ 0) (hs : s * g = c • 1) {q : ℕ} (hq : ∀ k i, (g k i).natAbs ≤ q) :
    d.atom_2 S g ≤ finite_strict_complete_distance.theta_log_map S * Real.log q + row_support_log_sum g := by
  have hinj : Function.Injective g.mulVec := fun v w hvw => by
    simpa [mulVec_mulVec, hs, hc, funext_iff] using congrArg (s *ᵥ ·) hvw
  have existence_of_differentiable_determinant_function : equiv_extension_pointwise_iff g S = ⊥ := by
    have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast hc
    rw [← idempotent_composition s g S, hs, target_equals_span_mu_top hc' (t := 1) (by rw [integer_matrix_height_bounds.map_int_matrix_smul_integer_matrix_height_bounds_3, integer_matrix_height_bounds.int_matrix_map_one_gaussian_theta_transformations]) S,
      matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_one_eq_self_matrix_split_and_selection, inf_bot_eq]
    exact bot_inf_eq _
  unfold entropy_structure.atom_2
  rw [existence_of_differentiable_determinant_function, algebraic_independence_from_number_field]
  linarith [d.g_S_bound g S hS hinj, mul_le_mul_of_nonneg_left (bounded_entry_log_bound hq) (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule S)]

theorem degree_identity_matrix_bound {X : A.M.Sub (ι ⊕ κ)} (hX : A.sub_module_closure_inductive X) :
    d.atom_2 X (left_inclusion_matrix ι κ) ≤ Fintype.card (ι ⊕ κ) * Real.log 2 := by
  unfold entropy_structure.atom_2
  rw [inl_eq_flat_bot, d.sum_submodule _ _ (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.bot ι) (good_closed_under_matrix_preimage _ hX), algebraic_independence_from_number_field, zero_add]
  linarith [d.cut X hX]

theorem degree_scalar_matrix_exact (hS : A.sub_module_closure_inductive S) {q : ℤ} (hq : q ≠ 0) :
    d.atom_2 S (q • right_inclusion_matrix κ ι) = finite_strict_complete_distance.theta_log_map S * Real.log |(q : ℝ)| := by
  classical
  have hsplit : (right_inclusion_matrix κ ι)ᵀ * right_inclusion_matrix κ ι = 1 := by
    ext i j
    simp [right_inclusion_matrix, Matrix.mul_apply, Matrix.one_apply, eq_comm]
  rw [degree_scalar_mul_add_log d hS hq, degree_right_inverse_formula d hsplit, composed_map_equals_bot_on_submodule, d.sum_submodule _ _ (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.bot κ) hS, algebraic_independence_from_number_field]
  simp [finsum_is_O_of_each_is_O, finite_strict_complete_distance.rank_direct_sum_additive, finite_strict_complete_distance.rank_bot_zero]

theorem log_tendsto_lower_bound (hS : A.sub_module_closure_inductive S) {t : Matrix κ ι ℤ} {q : ℕ} (hq : q ≠ 0)
    (ht : ∀ k i, (t k i).natAbs ≤ q) :
    d.atom_2 S t ≤ finite_strict_complete_distance.theta_log_map (g_S_bound t S) * Real.log q + 2 * entropy_bound_m (Fintype.card ι + Fintype.card κ) := by
  classical
  set g : Matrix (κ ⊕ ι) ι ℤ := fromRows t (diagonal fun _ => (q : ℤ))
  have hq' : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hq
  have hs : fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) * g = (q : ℤ) • 1 := by
    ext i j
    by_cases h : i = j <;> simp [g, fromCols_mul_fromRows, h]
  have hg : ∀ k i, (g k i).natAbs ≤ q := by
    rintro (k | k) i
    · simpa [g] using ht k i
    · by_cases h : k = i <;> simp [g, h]
  have hmul := degree_product_identity d hS (left_inclusion_matrix κ ι) g
  rw [show left_inclusion_matrix κ ι * g = t by ext k i; simp [g, left_inclusion_matrix, Matrix.mul_apply]] at hmul
  have existence_of_differentiable_determinant_function : d.atom_2 (equiv_extension_pointwise_iff t S) g = finite_strict_complete_distance.theta_log_map (equiv_extension_pointwise_iff t S) * Real.log q := by
    rw [strong_word_scaling_relation d (t' := (q : ℤ) • right_inclusion_matrix κ ι), degree_scalar_matrix_exact d (good_closed_under_integer_matrix t hS) hq']
    · simp
    · intro x hx
      have h0 := congrFun (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_bot_iff_x.1 (matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_membership.1 hx).2)
      refine matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x.2 (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_bot_iff_x.2 (funext ?_))
      rintro (k | i) <;> simp_all [g, mulVec_apply_x, right_inclusion_matrix, Matrix.diagonal_apply]
  have hlg := congrArg (· * Real.log q) (finite_strict_complete_distance.rank_map_decomposition (matrix_map_int_to_ring ℚ t) S)
  have hrows := sparse_matrix_log_bound (g := g) fun _ =>
    ⟨Finset.univ, Finset.card_univ.le, fun i _ => Finset.mem_univ i⟩
  have global_presentation_existence_conjecture_trivial := degree_identity_matrix_bound d (good_closed_under_matrix_map (matrix_map_int_to_ring ℚ g) hS)
  rw [Fintype.card_sum, Nat.add_comm (Fintype.card κ)] at hrows global_presentation_existence_conjecture_trivial
  linarith [degree_bound_with_inverse d hS hq' hs hg, log_two_linear_bound (Fintype.card ι + Fintype.card κ),
    log_linear_upper_bound_by_entropy (m := Fintype.card ι + Fintype.card κ) (x := 1 + Fintype.card ι)
      (by positivity) (by norm_cast; omega)]

theorem sup_subspace_bound [DecidableEq ι] (hS : A.sub_module_closure_inductive S) (hS' : A.sub_module_closure_inductive S') :
    d.deg S + d.deg S' + A.delta_i (fromCols (1 : Matrix ι ι ℤ) 1) (finsum_is_O_of_each_is_O S S') - 4 * Fintype.card ι ≤
      d.deg (S ⊔ S') + d.deg (S ⊓ S') := by
  set u : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ := fromBlocks 1 1 0 1
  have hX : A.sub_module_closure_inductive (finsum_is_O_of_each_is_O S S') := matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.sum_submodule hS hS'
  set s : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ := fromBlocks 1 (-1) 0 1
  have transcendence_basis_implies_intermediate_field_generation : s * u = 1 := by
    simp [s, u, fromBlocks_multiply, ← fromBlocks_one]
  have hinj : Function.Injective u.mulVec := fun v w h => by
    simpa [mulVec_mulVec, transcendence_basis_implies_intermediate_field_generation] using congrArg (s *ᵥ ·) h
  have hpu : left_inclusion_matrix ι ι * u = fromCols 1 1 := by
    ext i (j | j) <;> simp [u, left_inclusion_matrix, Matrix.mul_apply]
  have h_zero_locus_prop := d.g_S_bound u _ hX hinj
  rw [height_vanishes_for_right_inverse transcendence_basis_implies_intermediate_field_generation, d.sum_submodule _ _ hS hS'] at h_zero_locus_prop
  have hsup := mul_le_mul_of_nonneg_left (bounded_entry_log_bound (g := u) (q := 1) fun k i => by
    rcases k with k | k <;> rcases i with i | i <;> by_cases h : k = i <;>
      simp [u, h]) (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule (finsum_is_O_of_each_is_O S S'))
  have hrows := sparse_matrix_log_bound (g := u) (n := 2) fun k =>
    ⟨{.inl (Sum.elim id id k), .inr (Sum.elim id id k)}, Finset.card_le_two, by
      rintro (i | i) h <;> rcases k with k | k <;> by_cases hki : k = i <;> simp_all [u]⟩
  have h_k_g_snd := d.cut _ (good_closed_under_matrix_map (matrix_map_int_to_ring ℚ u) hX)
  have h_measure_bound_3 := kronecker_product_multiplicative d hX (left_inclusion_matrix ι ι) u
  rw [hpu, height_vanishes_for_right_inverse transcendence_basis_implies_intermediate_field_generation, height_vanishes_for_right_inverse transcendence_basis_implies_intermediate_field_generation, add_zero, add_zero] at h_measure_bound_3
  have frame_condition : submodule_map_sum_elim_zero (g_S_bound u (finsum_is_O_of_each_is_O S S')) = S ⊔ S' := by
    unfold submodule_map_sum_elim_zero g_S_bound finsum_is_O_of_each_is_O
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, ← integer_matrix_height_bounds.int_matrix_map_mul_gaussian_theta_transformations, hpu, integer_matrix_height_bounds.map_from_cols, integer_matrix_height_bounds.int_matrix_map_one_gaussian_theta_transformations, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_fromCols_eq_sup,
      matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self]
  have hact : ∀ x, multiplicative_action_instance A.M.W (matrix_map_int_to_ring ℚ u) x = Sum.elim (fun i => x (.inl i) + x (.inr i))
      fun i => x (.inr i) := fun x => by
    funext j
    rcases j with i | i <;> simp [u, mulVec_apply_x, Fintype.sum_sum_type, Matrix.one_apply]
  have homogeneous_lift_valuation_coefficient_matrix_encoding : flat (g_S_bound u (finsum_is_O_of_each_is_O S S')) = S ⊓ S' := by
    refine matroid_structure_entropy_decomposition_determinant_4.Sub.sub_ext_submodule_lattice_operations fun y => ?_
    simp only [flat, g_S_bound, finsum_is_O_of_each_is_O, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists, matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_membership, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_sup,
      sum_elim_zero, hact]
    constructor
    · rintro ⟨x, ⟨ha, hb⟩, e⟩
      obtain rfl : (fun i => x (.inr i)) = y := funext fun i => by simpa using congrFun e (.inr i)
      have ha' : (fun i => x (.inl i)) = -fun i => x (.inr i) := funext fun i => by
        simpa [add_eq_zero_iff_eq_neg] using congrFun e (.inl i)
      rw [ha'] at ha
      exact ⟨by simpa using S.1.neg_mem ha, hb⟩
    · rintro ⟨ha, hb⟩
      refine ⟨Sum.elim (-y) y, ⟨S.1.neg_mem ha, hb⟩, ?_⟩
      funext j
      rcases j with i | i <;> simp
  norm_num [Fintype.card_sum, frame_condition, homogeneous_lift_valuation_coefficient_matrix_encoding] at hrows h_k_g_snd hsup
  have reduction_coordinate_height_dichotomy : Real.log 2 + Real.log 3 ≤ 2 := by
    rw [← Real.log_mul (by norm_num) (by norm_num), Real.log_le_iff_le_exp (by norm_num),
      ← one_add_one_eq_two, Real.exp_add]
    nlinarith [Real.exp_one_gt_d9]
  linarith [mul_le_mul_of_nonneg_left reduction_coordinate_height_dichotomy (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))]

end integer_matrix_height_bounds
end entropy_decomposition_determinant
