import Proofs.twisted_set_matrix_algebra
import Proofs.cayley_transform_stability

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_factorization_inductive
open Matrix Finset
variable {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} {ϖ u v m : integer_vector r} {s : Finset (integer_vector r)} {col I : Finset (Fin r)}

theorem card_parity_filter {π : ℤ} : #(p_adic_field_data s I π) = #{m ∈ s | Even (col_defect_vanishes I m + π)} := by
  rw [card_filter, p_adic_field_data, card_filter]
  exact sum_coe_sort s fun m => if Even (col_defect_vanishes I m + π) then 1 else 0
section
variable {R : Type} [Ring R] {K K' S T Z : R} (i : K * K' = 1) (a : S * K = K' * S ∧ S * K' = K * S) (b : T * K = K' * T ∧ T * K' = K * T)
  (c : S * T = T * S)
include i a b c
theorem four_R_le_A1R [IsDedekindFiniteMonoid R] (s : S * S = 1) (t : T * T = 1) (d : S * Z = -(Z * S))
    (e : T * (K' * Z * K) = -(K' * Z * K * T)) : K ^ 4 * Z = Z * K ^ 4 := by
  have j := mul_eq_one_comm.1 i
  have f : T * Z * T = -(K' * K' * Z * K * K) := by
    linear_combination (norm := noncomm_ring) K' * e * T * K - K' * b.2 * Z * K * T * K - j * T * Z * K * T * K -
      T * Z * K * b.1 - T * Z * i * T - K' * K' * Z * K * t * K
  have g : S * (K' * K' * Z * K * K) = -(K * K * Z * K' * K' * S) := by
    linear_combination (norm := noncomm_ring) a.2 * K' * Z * K * K + K * a.2 * Z * K * K + K * K * d * K * K -
      K * K * Z * a.1 * K - K * K * Z * K' * a.1
  have h : K * K * Z * K' * K' = K' * K' * Z * K * K := by
    linear_combination (norm := noncomm_ring) g * S - S * f * S + c * Z * T * S + T * d * T * S - T * Z * c * S -
      T * Z * T * s - f - K * K * Z * K' * K' * s
  linear_combination (norm := noncomm_ring) K * K * h * K * K - K ^ 4 * Z * K' * j * K - K ^ 4 * Z * j +
    K * i * K' * Z * K ^ 4 + i * Z * K ^ 4
theorem fourth_power_fixed [IsDedekindFiniteMonoid R] (d : S * Z = -Z) (e : T * (K' * Z) = K' * Z) : K ^ 4 * Z = Z := by
  have j := mul_eq_one_comm.1 i
  have f : T * Z = K' * K' * Z := by linear_combination (norm := noncomm_ring) K' * e - K' * b.2 * Z - j * T * Z
  have h : K * K * Z = K' * K' * Z := by
    linear_combination (norm := noncomm_ring) S * f + a.2 * K' * Z + K * a.2 * Z + K * K * d - c * Z - T * d + f
  linear_combination (norm := noncomm_ring) K * K * h + K * i * K' * Z + i * Z
end

theorem prod_neg_one_pow {ι : Type} (s : Finset ι) (a : ι → ℤ) : ∏ i ∈ s, (-1 : ℝ) ^ a i = (-1) ^ ∑ i ∈ s, a i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s m ih => rw [prod_insert m, sum_insert m, ih, zpow_add₀ (by norm_num)]
set_option maxHeartbeats 1000000 in
theorem compose_power_map : def_main_inductive_step := by
  intro r A ϖ s col E η μ w hη extract_witness_from_existential_bounded_field_degree_framework I I' β π t
  classical
  have eta_pos : ∀ i, (η i : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.2 (left_ne_zero_of_mul (hη i).2.ne')
  let c : integer_vector r → ℝ := fun b => (∏ i, η i ^ b i)⁻¹
  let Y := fun b => def_height_bounds_and_constructions_4 A ϖ s col b - (c b : ℂ) • (def_height_bounds_and_constructions_4 A ϖ s col b)ᵀ
  have c0 : ∀ b ∈ β, 0 < c b := fun b m => inv_pos.2 (by
    have := prod_pos (s := univ) fun i _ => zpow_pos (hη i).2 (b i)
    simp only [mul_zpow, prod_mul_distrib, ← _root_.zpow_mul] at this
    rwa [prod_neg_one_pow, show ∑ i, _ = _ from (dotProduct_comm _ _).trans
      ((t.compose_power_map b m).2.1 _ ⟨_, rfl⟩), zpow_zero, mul_one] at this)
  have x1 := fun b m => w.col_product_relations (t.compose_power_map b m).1
  have c0_prime_bound : ∀ b ∈ β, def_height_bounds_and_constructions_4 A ϖ s col b * ((def_height_bounds_and_constructions_4 A ϖ s col b)ᵀ * def_height_bounds_and_constructions_4 A ϖ s col b) = def_height_bounds_and_constructions_4 A ϖ s col b := fun b m => by
    rw [← mul_assoc, (x1 b m).1, linear_map_lift, col_diag_commute (d' := fun _ => 1) fun p q e => if_pos (by
      simpa using (w.up (t.compose_power_map b m).1 p.2).1.1 (e ▸ q.2)), diagonal_one, mul_one]
  have n0_times_c0_cubed_bound : ∀ b ∈ β, (def_height_bounds_and_constructions_4 A ϖ s col b)ᵀ * (def_height_bounds_and_constructions_4 A ϖ s col b)ᵀ = 0 := fun b m => by rw [← transpose_mul, (x1 b m).2.2, transpose_zero]
  have y2 : ∀ b ∈ β, Y b * Y b = -(c b : ℂ) • digit_weighted_with_piecewise_gamma fun p : s => (b ⬝ᵥ wt A ϖ p) ^ 2 := fun b m => by
    simp only [Y, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, x1 b m, n0_times_c0_cubed_bound b m, smul_zero, zero_sub, sub_zero, neg_smul]
    rw [← neg_add', ← smul_add, linear_map_lift, linear_map_lift, diagonal_add]
    refine congrArg (fun d => -((c b : ℂ) • diagonal d)) (funext fun p => ?_)
    obtain ⟨-, a, b⟩ := w.up (t.compose_power_map b m).1 p.2
    simp only [mem_filter, mem_univ, true_and]
    generalize _ ⬝ᵥ wt A ϖ p.1 = x at a b
    interval_cases x <;> simp
  have h_zero_set_cover : ∀ b ∈ β, Y b * (Y b * Y b) = -(c b : ℂ) • Y b := fun b m => by
    have a := (x1 b m).2.2
    have d := congrArg transpose (c0_prime_bound b m)
    simp only [transpose_mul, transpose_transpose, mul_assoc] at d
    simp only [Y, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, a, c0_prime_bound b m, n0_times_c0_cubed_bound b m, d, ← mul_assoc (def_height_bounds_and_constructions_4 A ϖ s col b) (def_height_bounds_and_constructions_4 A ϖ s col b),
      ← mul_assoc (def_height_bounds_and_constructions_4 A ϖ s col b)ᵀ (def_height_bounds_and_constructions_4 A ϖ s col b)ᵀ, zero_mul, mul_zero]
    module
  have point_y_coordinate : ∀ b ∈ β, ∀ b' ∈ β, b ≠ b' → Y b * Y b' = Y b' * Y b := fun b m b' m' n => by
    have k : ∀ u v, triangular_group_structure A I u → triangular_group_structure A I v → u ⬝ᵥ A *ᵥ v = 0 → Commute (def_height_bounds_and_constructions_4 A ϖ s col u) (def_height_bounds_and_constructions_4 A ϖ s col v) := fun u v a a' e =>
      sub_eq_zero.1 ((w.commutator_x a a' (by omega)).trans (by simp [e]))
    have e := (t.compose_power_map b m).2.2.2 b' m' n
    have a := (t.compose_power_map b m).1
    have a' := (t.compose_power_map b' m').1
    simp only [Y, w.transfer_data_e7_padic_matrix_and_dense_action]
    exact ((k _ _ a a' e).sub_right (((k _ _ a a'.neg_2 (by simp [mulVec_neg, e])).smul_right _).smul_right _)).sub_left
      ((((k _ _ a.neg_2 a' (by simp [e])).sub_right (((k _ _ a.neg_2 a'.neg_2 (by simp [mulVec_neg, e])).smul_right _).smul_right
        _)).smul_left _).smul_left _)
  have E_in_algebra : ∀ {M N : algebraic_structure_data_centralizer_adjoin_approximation s}, entries_in_ring E M → entries_in_ring E N → entries_in_ring E (M * N) := fun a b p q => sum_mem fun k _ => mul_mem (a p k) (b k q)
  have h_gamma_bound_9 : entries_in_ring E (1 : algebraic_structure_data_centralizer_adjoin_approximation s) := fun p q => by rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
  obtain ⟨K, K', ⟨kappa_injective, matrix_right_inverse⟩, matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2, K_difference_in_span⟩ : ∃ K K' : algebraic_structure_data_centralizer_adjoin_approximation s, (K * K' = 1 ∧ entries_in_ring E K ∧ entries_in_ring E K' ∧ Kᴴ * diagonal (fun p : s =>
      ∏ i, (η i : ℂ) ^ p.1 i) * K = diagonal fun p : s => ∏ i, (η i : ℂ) ^ p.1 i) ∧
      (∀ I₁, I ⊆ I₁ → seminorm_structure (factorial_power_bound_inductive_growth_and_conjugacy_bounds A ϖ s col I₁) K K' ∧ seminorm_structure (factorial_power_bound_inductive_growth_and_conjugacy_bounds A ϖ s col I₁) K' K) ∧
      (∀ T, ((∀ b ∈ β, T * Y b = Y b * T) → T * K = K * T) ∧ ((∀ b ∈ β, T * Y b = -Y b * T) → T * K = K' * T)) ∧
      (∀ Z, K ^ 4 * Z = Z * K ^ 4 → ∀ b ∈ β, Y b * Z = Z * Y b) ∧ ∀ Z : algebraic_structure_data_centralizer_adjoin_approximation s, K ^ 4 * Z = Z → K * Z = Z ∧ ∀ b ∈ β, Y b * Z = 0 := by
    have scaling_factor_existence := fun b m => (t.compose_power_map b m).1
    clear y2
    replace x1 := fun b m => (x1 b m).2.2
    clear t
    induction β using Finset.induction with
    | empty => exact ⟨1, 1, ⟨by simp, h_gamma_bound_9, h_gamma_bound_9, by simp⟩, by simp [seminorm_structure], by simp⟩
    | insert b β n ih =>
      simp only [forall_mem_insert] at c0 x1 c0_prime_bound n0_times_c0_cubed_bound h_zero_set_cover scaling_factor_existence ⊢
      obtain ⟨G, G', ⟨g_at_base, g1, g2, eta2_over_eta3_cubed⟩, analytic_zeta_polynomial_dependence_result, integer_null_vector_existence_result, existence_bound_lie_auxiliary, main_hypotheses_implication_lie_lattice_entry_bounds⟩ := ih c0.2 c0_prime_bound.2 n0_times_c0_cubed_bound.2 h_zero_set_cover.2
        (fun a m a' m' => point_y_coordinate a (mem_insert_of_mem m) a' (mem_insert_of_mem m')) scaling_factor_existence.2 x1.2
      have cg : Commute (Y b) G := (integer_null_vector_existence_result _).1 fun a m => point_y_coordinate b (mem_insert_self _ _) a (mem_insert_of_mem m) fun e => n (e ▸ m)
      obtain ⟨u, u1, double_submodule_via_product⟩ := gen c0.1 h_zero_set_cover.1 g_at_base cg
      have i := cayley_transform_inverse c0.1 h_zero_set_cover.1 u
      have c_i_in_E : (c b : ℂ) ∈ E := by simp only [c]; push_cast; exact inv_mem (prod_mem fun i _ => zpow_mem (hη i).1 _)
      have sub_zero_one : (u : ℂ) ∈ E := SubfieldClass.ratCast_mem E u
      have orthogonal_complement_factorization : ∀ Y : algebraic_structure_data_centralizer_adjoin_approximation s, entries_in_ring E Y → entries_in_ring E (ceil_t_pow (c b) u Y) := fun Y a p q => add_mem (h_gamma_bound_9 p q) (mul_mem (div_mem
        (mul_mem (ofNat_mem E 2) sub_zero_one) (add_mem (one_mem _) (mul_mem c_i_in_E (pow_mem sub_zero_one 2)))) (add_mem (a p q) (mul_mem sub_zero_one (E_in_algebra a a p q))))
      have Y_function_D_at_four : entries_in_ring E (Y b) := fun p q => sub_mem (column_vector_is_algebraic_over_Q E p q) (mul_mem c_i_in_E (column_vector_is_algebraic_over_Q E q p))
      have c1 : Commute G (ceil_t_pow (c b) u (Y b)) := cayley_transform_intertwines u cg.symm
      have c2 : G' * ceil_t_pow (c b) u (-Y b) = ceil_t_pow (c b) u (-Y b) * G' := cayley_transform_intertwines u (by
        rw [← mul_one (G' * _), ← g_at_base, ← mul_assoc, mul_assoc G', cg.neg_left.eq, ← mul_assoc, mul_eq_one_comm.1 g_at_base, one_mul])
      refine ⟨G * ceil_t_pow (c b) u (Y b), ceil_t_pow (c b) u (-Y b) * G', ⟨by rw [mul_assoc, ← mul_assoc _ _ G', i, one_mul, g_at_base], E_in_algebra g1 (orthogonal_complement_factorization _ Y_function_D_at_four),
        E_in_algebra (orthogonal_complement_factorization _ fun p q => neg_mem (Y_function_D_at_four p q)) g2, ?_⟩, fun I₁ l => ?_, fun T => ⟨fun a => ?_, fun a => ?_⟩, fun Z e => ?_, fun Z e => ?_⟩
      · have a := diagonal_conjugation_commutation (A := A) (ϖ := ϖ) (s := s) (col := col) (v := b) eta_pos
        have a' := congrArg transpose a
        rw [transpose_smul, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose] at a'
        have z : ∏ i, (η i : ℂ) ^ b i ≠ 0 := prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (eta_pos i)
        rw [conjTranspose_mul, mul_assoc _ Gᴴ, mul_assoc, ← mul_assoc _ G, eta2_over_eta3_cubed, ← mul_assoc,
          show (ceil_t_pow (c b) u (Y b))ᴴ = ceil_t_pow (c b) u (Y b)ᴴ by simp [ceil_t_pow], ← cayley_transform_intertwines (Y := -Y b) u (by
            simp [Y, c, mul_sub, sub_mul, a, a', smul_smul, z, matrix_is_symmetric, show (def_height_bounds_and_constructions_4 A ϖ s col b)ᵀᴴ = def_height_bounds_and_constructions_4 A ϖ s col b by rw [← matrix_is_symmetric, conjTranspose_conjTranspose]]), mul_assoc,
          mul_eq_one_comm.1 i, mul_one]
      · have a := cayley_transform_pair_stability c0.1 (w.p_adic_span_submodule _ (col_elem_in_span (scaling_factor_existence.1.mono l))) (w.p_adic_span_submodule _ (w.transpose_col_vector_membership (scaling_factor_existence.1.mono l))) x1.1 n0_times_c0_cubed_bound.1 c0_prime_bound.1 u
        exact ⟨(analytic_zeta_polynomial_dependence_result I₁ l).1.mul a.1, a.2.mul (analytic_zeta_polynomial_dependence_result I₁ l).2⟩
      · rw [← mul_assoc, (integer_null_vector_existence_result T).1 a.2, mul_assoc, cayley_transform_intertwines u a.1, mul_assoc]
      · rw [← mul_assoc, (integer_null_vector_existence_result T).2 a.2, mul_assoc, cayley_transform_intertwines u a.1, ← mul_assoc, c2]
      · refine ⟨u1 Z e, existence_bound_lie_auxiliary Z (((IsUnit.of_mul_eq_one _ i).pow 4).mul_right_cancel ?_)⟩
        rwa [mul_assoc, mul_assoc, (Commute.pow_right (cayley_transform_intertwines u (u1 Z e).symm) 4).eq, ← mul_assoc, ← c1.mul_pow]
      · have a : ceil_t_pow (c b) u (Y b) * Z = Z := by simp [ceil_t_pow, add_mul, mul_assoc, double_submodule_via_product Z e]
        have := main_hypotheses_implication_lie_lattice_entry_bounds Z (by simpa only [c1.mul_pow, pow_succ (ceil_t_pow (c b) u (Y b)), pow_zero, one_mul, mul_assoc, a] using e)
        exact ⟨by rw [mul_assoc, a, this.1], double_submodule_via_product Z e, this.2⟩
  have n_drop_first_var := mul_eq_one_comm.1 kappa_injective
  have real_commutation_property : ∀ i π, trace_sequence (p_adic_field_data s (I' i) π) * K = K' * trace_sequence (p_adic_field_data s (I' i) π) ∧ trace_sequence (p_adic_field_data s (I' i) π) * K' = K * trace_sequence (p_adic_field_data s (I' i) π) := fun i π => by
    refine (fun a => ⟨a, ?_⟩) ((unit_shift_lemma _).2 fun b m => ?_)
    swap
    · rw [← one_mul (_ * K'), ← kappa_injective, mul_assoc, ← mul_assoc K', ← a, mul_assoc _ K, kappa_injective, mul_one]
    · have a := (t.compose_power_map b m).2.2.1 i
      have a' : Odd (col_defect_vanishes (I' i) (-b)) := by simpa [col_defect_vanishes] using a
      simp only [Y, w.transfer_data_e7_padic_matrix_and_dense_action, mul_sub, mul_smul_comm, commutation_with_column_vector, a.neg_one_zpow, a'.neg_one_zpow, neg_mul, sub_mul, smul_mul_assoc]
      module
  have tt : ∀ U V : Finset s, trace_sequence U * trace_sequence V = trace_sequence V * trace_sequence U := fun _ _ => indicator_vec _ _
  have sq : ∀ b ∈ β, (-c b : ℂ) ≠ 0 := fun b m => neg_ne_zero.2 (Complex.ofReal_ne_zero.2 (c0 b m).ne')
  refine ⟨K, K', fun I₁ l => ⟨⟨kappa_injective, matrix_right_inverse⟩, fun σ => ((unit_shift_lemma _).1 fun b m => ?_).symm, fun X m => ⟨(matrix_left_inverse I₁ l).1 X m, (matrix_left_inverse I₁ l).2 X m⟩⟩,
    fun C h => (unit_shift_lemma C).1 fun b m => h _ (sub_mem (col_elem_in_span (t.compose_power_map b m).1) (Submodule.smul_mem _ _ (w.transpose_col_vector_membership (t.compose_power_map b m).1))),
    fun σ Z m pp a0 a1 => Matrix.ext fun p q => by_contra fun n => ?_, fun _ tb => ⟨?_, fun V hV => ?_⟩⟩
  · have k : ∀ b : integer_vector r, b ⬝ᵥ μ σ = 0 → Commute (def_height_bounds_and_constructions_4 A ϖ s col b) (digit_weighted_with_piecewise_gamma fun p : s => p.1 ⬝ᵥ μ σ) := fun b e =>
      sub_eq_zero.1 ((commutator_with_dot_product_matrix _).trans (by rw [e, zero_smul]))
    have e := (t.compose_power_map b m).2.1 _ ⟨σ, rfl⟩
    simp only [Y, w.transfer_data_e7_padic_matrix_and_dense_action]
    exact ((k b e).sub_left (((k _ (by simp [e])).smul_left _).smul_left _)).symm
  · have e := pair_four_eq_neg_2 Z (four_R_le_A1R kappa_injective (real_commutation_property 0 _) (real_commutation_property 1 _) (tt _ _) (matrix_U_is_involutive _) (matrix_U_is_involutive _) a0 a1)
    rw [mul_assoc K', (unit_shift_lemma Z).1 fun b m => (e b m).symm, ← mul_assoc K', n_drop_first_var, one_mul] at a1
    obtain ⟨r1, -, minimum_exponential_sum_implies_zero_derivative⟩ := nonzero_entry_implies_nonzero_weight m pp n
    obtain ⟨i, v⟩ := t.tr _ _ ⟨σ, rfl⟩ minimum_exponential_sum_implies_zero_derivative r1 fun b k => by
      have c1 : Z * (Y b * Y b) = Y b * Y b * Z := (Commute.mul_left (e b k) (e b k)).symm
      rw [y2 b k, mul_smul_comm, smul_mul_assoc] at c1
      have c2 := sq_eq_sq_iff_eq_or_eq_neg.1 (support_constraint_from_commuting_diagonal (smul_right_injective _ (sq b k) c1) n)
      have z := (t.compose_power_map b k).2.1 _ ⟨σ, rfl⟩
      have abs_le_one_cases := w.pos (q.1 - p.1 + b) fun e => r1 (by rw [eq_neg_of_add_eq_zero_left e, neg_dotProduct, z, neg_zero])
      have main_result_step_three := w.pos (q.1 - p.1 + -b) fun e => r1 (by rw [add_neg_eq_zero.1 e, z])
      rw [w.e_is_idempotent, minimum_exponential_sum_implies_zero_derivative.1, (t.compose_power_map b k).1.1] at abs_le_one_cases
      rw [w.e_is_idempotent, minimum_exponential_sum_implies_zero_derivative.1, (t.compose_power_map b k).1.neg_2.1, mulVec_neg, dotProduct_neg] at main_result_step_three
      rw [w.col_dot_symm, ← w.log_ratio_expr] at abs_le_one_cases main_result_step_three ⊢
      omega
    have := congrFun₂ (Fin.forall_fin_two (p := fun i => trace_sequence (p_adic_field_data s (I' i) (π i)) * Z = -(Z * trace_sequence (p_adic_field_data s (I' i) (π i)))).2 ⟨a0, a1⟩ i) p q
    simp only [trace_sequence, diagonal_mul, Matrix.neg_apply, mul_diagonal, mem_up_iff] at this
    rw [← sub_add_cancel q.1 p.1, col_defect_additive] at this
    simp only [add_assoc, Int.even_add (m := col_defect_vanishes (I' i) (q.1 - p.1)), v, true_iff] at this
    refine n (?_ : Z p q = 0)
    split_ifs at this
    exacts [by linear_combination -this / 2, by linear_combination this / 2]
  · simpa only [card_parity_filter] using tb.cd
  obtain ⟨π', e⟩ : ∃ π' : Fin 2 → ℤ, ∀ i, V i = p_adic_field_data s (I' i) (π' i) := (Classical.skolem (p := fun i t => V i = p_adic_field_data s (I' i) t)).1
    fun i => (hV i).elim (⟨_, ·⟩) fun e =>
    ⟨π i + 1, e.1.trans (Finset.ext fun p => by simp only [mem_compl, mem_up_iff]; grind)⟩
  obtain ⟨p₀, h₀⟩ : ∃ p₀ : s, ∀ p ∈ V 0, p ∉ V 1 → (∀ b ∈ β, b ⬝ᵥ wt A ϖ p = 0) → p = p₀ := by
    by_cases x : ∃ p ∈ V 0, p ∉ V 1 ∧ ∀ b ∈ β, b ⬝ᵥ wt A ϖ p = 0
    swap
    · exact ⟨⟨0, w.z.1⟩, fun p a b c => absurd ⟨p, a, b, c⟩ x⟩
    obtain ⟨q, a', b', c'⟩ := x
    refine ⟨q, fun p a b c => tb.cr.elim (fun ⟨f_i_nonzero, f1, f2⟩ => absurd ?_ b) fun f => Subtype.ext (f _ p.2 _ q.2
      (fun b m => ⟨c b m, c' b m⟩) (Fin.forall_fin_two.2 (by simp only [e, mem_up_iff] at a b a' b'; grind)))⟩
    have k : ∀ W : Finset s, ¬ (W = (p_adic_field_data s (I' 0) (π 0))ᶜ ∧ #W = #(p_adic_field_data s (I' 0) (π 0))) := fun W ⟨u, v⟩ => f2 (by
      rw [← card_parity_filter, two_mul, ← Fintype.card_coe s, ← card_add_card_compl (p_adic_field_data s (I' 0) (π 0)), ← u, v])
    have v1 := hV 1
    simp only [← f_i_nonzero, ← f1] at v1
    exact (((hV 0).resolve_right (k _)).trans (v1.resolve_right (k _)).symm).le a
  refine le_of_eq_of_le ?_ (rank_in_subset _ _ (LinearMap.proj p₀) fun x a b => funext fun p => by_contra fun n => ?_)
  · rw [linear_map_lift, rank_diagonal, Fintype.card_subtype]
    simpa [-univ_eq_attach] using ((hV 0).elim (congrArg card) And.right).symm
  have f_i_nonzero : ∀ p ∉ V 0, (linear_map_lift (V 0) *ᵥ x) p = 0 := fun p h => by simp [linear_map_lift, mulVec_diagonal, h]
  generalize linear_map_lift (V 0) *ᵥ x = x at a b n f_i_nonzero
  have f1 : ∀ p ∈ V 1, ∀ q, (K' * of fun p (_ : s) => x p) p q = 0 := fun p h q => show (K' *ᵥ x) p = 0 by
    simpa [← mulVec_mulVec, linear_map_lift, mulVec_diagonal, h] using congrFun a p
  obtain ⟨g_at_base, g1⟩ := K_difference_in_span (of fun p _ => x p) (fourth_power_fixed kappa_injective (real_commutation_property 0 (π' 0)) (real_commutation_property 1 (π' 1)) (tt _ _) (Matrix.ext fun p q => by
    by_cases h : p ∈ V 0 <;> simp [← e, trace_sequence, h, f_i_nonzero]) (Matrix.ext fun p q => by by_cases h : p ∈ V 1 <;> simp [← e, trace_sequence, h, f1]))
  rw [← g_at_base, ← mul_assoc, n_drop_first_var, one_mul] at f1
  refine n (h₀ p (by_contra fun h => n (f_i_nonzero p h)) (fun h => n (f1 p h p)) (fun b m => ?_) ▸ b)
  have := congrFun₂ ((mul_assoc (Y b) _ _).trans ((congrArg _ (g1 b m)).trans (mul_zero _))) p p
  rw [y2 b m, smul_mul_assoc, digit_weighted_with_piecewise_gamma, Matrix.smul_apply, diagonal_mul] at this
  exact_mod_cast pow_eq_zero_iff two_ne_zero |>.1 (Int.cast_eq_zero.1 ((mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left
    (sq b m))).resolve_right n))

end almost_complex_lattice_automorphic.matrix_factorization_inductive
