import Proofs.lattice_matrix_transfer
import Proofs.tau_matrix_decomposition
import Proofs.hermitian_pos_semidefinite
import Proofs.block_matrix_quadratic_form

set_option autoImplicit false
noncomputable section
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace complex_torus_lattice.P.full_hypotheses
open Matrix
open matrix_quadratic_form_bounds (valuation_ring_structure real_matrix fin_g_coproduct symm_implies cast_to_complex weight_data)
open Fintype (card)
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem int_matrix_map_to_ring {α β R : Type} [Ring R] (a : Matrix α β ℤ) (i : α) (k : β) : integer_matrix_cocycle R a i k = (a i k : R) := rfl
theorem product_of_powers_of_two_bound {α β : Type} {p : Matrix α κ ℤ} {q : Matrix κ β ℤ} {A B Y : ℕ} (hp : ∀ i j, |p i j| ≤ A) (hq : ∀ i j, |q i j| ≤ B) (hY : card κ ≤ Y) (i : α) (j : β) :
    |(p * q) i j| ≤ (Y * (A * B) : ℕ) := by
  rw [mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((A : ℤ) * B) fun k _ => ?_).trans ?_)
  · rw [abs_mul]
    exact mul_le_mul (hp i k) (hq k j) (abs_nonneg _) (Int.natCast_nonneg _)
  · rw [Finset.card_univ, nsmul_eq_mul]
    exact_mod_cast Nat.mul_le_mul_right _ hY
theorem triple_matrix_product_entry_bound {p : Matrix ι κ ℤ} {q : Matrix κ κ ℤ} {r : Matrix κ ι ℤ} {Y : ℕ} (hp : ∀ i j, |p i j| ≤ Y) (hq : ∀ i j, |q i j| ≤ Y) (hr : ∀ i j, |r i j| ≤ Y)
    (hY : card κ ≤ Y) (i j : ι) : |(p * q * r) i j| ≤ (Y ^ 5 : ℕ) := (product_of_powers_of_two_bound (product_of_powers_of_two_bound hp hq hY) hr hY i j).trans_eq (by push_cast; ring)

theorem submodule_integer_span_bound (W : Submodule ℚ (Matrix ι ι ℚ)) {Y Z : ℕ} (h : W ≤ Submodule.span ℚ {x | x ∈ W ∧ ∃ z : Matrix ι ι ℤ, x = integer_matrix_cocycle ℚ z ∧ ∀ i j, |z i j| ≤ Y})
    (h1 : Y ≤ Z) (h2 : card ι * card ι * Y ≤ Z) : choice_admissibility Z {a | integer_matrix_cocycle ℚ a ∈ W} := fun a m => by
  obtain ⟨f, hf, sp, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ {x | x ∈ W ∧ ∃ z : Matrix ι ι ℤ, x = integer_matrix_cocycle ℚ z ∧ ∀ i j, |z i j| ≤ Y}
  have rk := (Submodule.span ℚ {x | x ∈ W ∧ ∃ z : Matrix ι ι ℤ, x = integer_matrix_cocycle ℚ z ∧ ∀ i j, |z i j| ≤ Y}).finrank_le
  rw [Module.finrank_matrix, Module.finrank_self, mul_one] at rk
  obtain ⟨q, e⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (sp.ge (h m))
  have mono_product_construction := fun i => (hf i).1
  choose z int_mv_polynomial_eval fin2_to_int_embedding using fun i => (hf i).2
  have k : integer_matrix_cocycle ℚ (a - ∑ l, ⌊q l⌋ • z l) = ∑ l, Int.fract (q l) • f l := by
    ext i j
    have := congrFun (congrFun e i) j
    simp only [Matrix.sum_apply, Matrix.smul_apply, int_mv_polynomial_eval, int_matrix_map_to_ring, smul_eq_mul, Matrix.sub_apply, Int.fract, sub_mul, Finset.sum_sub_distrib] at this ⊢
    push_cast
    rw [this]
  rw [← sub_add_cancel a (∑ l, ⌊q l⌋ • z l)]
  refine AddSubgroup.add_mem _ (AddSubgroup.subset_closure ?_) (AddSubgroup.sum_mem _ fun l _ => AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure ?_) _)
  swap
  · exact ⟨show integer_matrix_cocycle ℚ (z l) ∈ W from int_mv_polynomial_eval l ▸ mono_product_construction l, fun i j => (fin2_to_int_embedding l i j).trans (Nat.cast_le.2 h1)⟩
  refine ⟨?_, fun i j => ?_⟩
  · show integer_matrix_cocycle ℚ _ ∈ W
    rw [k]
    exact W.sum_mem fun l _ => W.smul_mem _ (mono_product_construction l)
  have : |integer_matrix_cocycle ℚ (a - ∑ l, ⌊q l⌋ • z l) i j| ≤ Z := by
    rw [k, Matrix.sum_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (Y : ℚ) fun l _ => ?_).trans ?_)
    · rw [Matrix.smul_apply, smul_eq_mul, abs_mul, int_mv_polynomial_eval, int_matrix_map_to_ring, abs_of_nonneg (Int.fract_nonneg _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Int.fract_lt_one _).le).trans (by exact_mod_cast fin2_to_int_embedding l i j)
    · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact_mod_cast (Nat.mul_le_mul_right Y rk).trans h2
  rw [int_matrix_map_to_ring] at this
  exact_mod_cast this

theorem pull {j : Matrix ι ι ℝ} {j' : Matrix κ κ ℝ} {a : Matrix κ ι ℤ} {a' : Matrix ι κ ℤ} {δ : ℕ} {E : Matrix κ κ ℤ} (δ0 : 0 < δ) (e : a' * a = δ • 1)
    (c : integer_matrix_cocycle ℝ a * j = j' * integer_matrix_cocycle ℝ a) (h : structure_involution_properties 1 (graded_system.orthogonal_rep_trivial j') E) : structure_involution_properties 1 (graded_system.orthogonal_rep_trivial j) (aᵀ * E * a) := by
  obtain ⟨pair_element, ⟨sk, pd⟩, -⟩ := h
  have d : (δ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 δ0.ne'
  have e' : integer_matrix_cocycle ℝ a' * integer_matrix_cocycle ℝ a = (δ : ℝ) • 1 := by
    rw [← int_matrix_cast_mul, e]
    ext i k
    rw [int_matrix_map_to_ring, Matrix.smul_apply, Matrix.smul_apply, one_apply, one_apply]
    split_ifs <;> simp
  refine ⟨smul_right_injective _ d ?_, ⟨?_, ?_⟩, fun s => by simp [graded_system.orthogonal_rep_trivial]⟩
  · have : integer_matrix_cocycle ℝ a' * integer_matrix_cocycle ℝ a * (j * j) = integer_matrix_cocycle ℝ a' * integer_matrix_cocycle ℝ a * -1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ j, c, Matrix.mul_assoc j', c, ← Matrix.mul_assoc j', show j' * j' = -1 from pair_element]
      simp
    rw [e', Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.one_mul] at this
    exact this
  · simp only [transpose_mul, transpose_transpose, sk, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  · have := pd.conjTranspose_mul_mul_same (B := integer_matrix_cocycle ℝ a) fun x y k => smul_right_injective _ d (by
      simpa only [mulVec_mulVec, e', smul_mulVec, one_mulVec] using congrArg (integer_matrix_cocycle ℝ a' *ᵥ ·) k)
    refine (congrArg PosDef ?_).mp this
    show _ * (j'ᵀ * integer_matrix_cocycle ℝ E) * _ = jᵀ * integer_matrix_cocycle ℝ (aᵀ * E * a)
    rw [int_matrix_cast_mul, int_matrix_cast_mul, conjTranspose_eq_transpose_of_trivial, show integer_matrix_cocycle ℝ aᵀ = (integer_matrix_cocycle ℝ a)ᵀ from rfl]
    simp only [← Matrix.mul_assoc, ← transpose_mul, c]

variable {h : ℕ} {τ : valuation_ring_structure h}
theorem tau_matrix_decomposition (m : τ ∈ symm_implies h) : (-cast_to_complex τ)ᵀ * integer_matrix_cocycle ℝ (-J (Fin h) ℤ) = matrix_quadratic_form_bounds.neg_j_times_tau τ := by
  have : integer_matrix_cocycle ℝ (J (Fin h) ℤ) = J (Fin h) ℝ := by ext (i | i) (k | k) <;> simp [J, one_apply, apply_ite]
  rw [int_matrix_cast_neg, this, transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  exact eq_neg_of_add_eq_zero_left ((matrix_quadratic_form_bounds.period_domain_axiom_holds_matrix_quadratic_form_bounds h).1 τ m).2.1
theorem cont_diff_at_fderiv_phi_symm (m : τ ∈ symm_implies h) : structure_involution_properties 1 (graded_system.orthogonal_rep_trivial (-cast_to_complex τ)) (-J (Fin h) ℤ) :=
  ⟨(neg_mul_neg (cast_to_complex τ) (cast_to_complex τ)).trans ((matrix_quadratic_form_bounds.period_domain_axiom_holds_matrix_quadratic_form_bounds h).1 τ m).1, ⟨by rw [transpose_neg, J_transpose],
    (congrArg PosDef (tau_matrix_decomposition m)).mpr ((matrix_quadratic_form_bounds.period_domain_axiom_holds_matrix_quadratic_form_bounds h).1 τ m).2.2.1⟩, fun s => by simp [graded_system.orthogonal_rep_trivial]⟩
theorem neg_matrix_lie_algebra_identity : rational_lie_subalgebra_of_real_matrix (-cast_to_complex τ) = matrix_quadratic_form_bounds.minimal_sub_object τ := congrArg sInf (Set.ext fun 𝔥 => Submodule.neg_mem_iff (matrix_quadratic_form_bounds.real_span_lie 𝔥) (x := cast_to_complex τ))
theorem neg_j_entry_bound_by_one (i k : fin_g_coproduct h) : |(-J (Fin h) ℤ) i k| ≤ 1 := by
  rcases i with i | i <;> rcases k with k | k <;> simp [J, one_apply] <;> split_ifs <;> simp
theorem k_le_two_r_pow_k (k R X : ℕ) : R ≤ power_sum_product_bound k R X :=
  (approximation_growth_bounds.E_geq_R_monotone_lower_bound k R).trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (Nat.le_add_left 2 X) _))
end complex_torus_lattice.P.full_hypotheses

open Matrix complex_torus_lattice.P.full_hypotheses Fintype in
theorem complex_torus_lattice.P.main_theorem_assembly_3 (red : complex_torus_lattice.torus_shift_covering) (proj_comp_distrib : complex_torus_lattice.invariant_diagonal_intersection) (bounded_cover_monotone : complex_torus_lattice.pairwise_projection_bound) (gen : complex_torus_lattice.property_extension) (hpr : complex_torus_lattice.adjoint_preserves_lattice_membership) (num : complex_torus_lattice.ackermann_growth_bounds_3) : complex_torus_lattice.core_implies_bound := by
  intro ι _ _ h R X τ j ⟨sigma_tendsto_at_top, sc⟩ ⟨a, b, b_prime_anticommutes_with_a, eval_multivariate_polynomial_galois_valuation_descent, commutator_maps_B_to_L⟩ core
  obtain ⟨-, rR, hR⟩ := sc h le_rfl
  have m := core.1.1
  have c2 : card (matrix_quadratic_form_bounds.fin_g_coproduct h) = h + h := by simp
  have c1 : card ι ≤ card (matrix_quadratic_form_bounds.fin_g_coproduct h) := by
    rw [← rank_one (R := ℤ) (n := ι), ← b_prime_anticommutes_with_a]
    exact (rank_mul_le_right b a).trans a.rank_le_card_height
  obtain ⟨γ, ⟨j₁, ρ₁⟩, E₁, w, g1, g2, choice_I2_lower_bound, wt⟩ := red Unit ι (.orthogonal_rep_trivial j) 1 ⟨_, pull one_pos (b_prime_anticommutes_with_a.trans (one_smul _ _).symm) eval_multivariate_polynomial_galois_valuation_descent (cont_diff_at_fderiv_phi_symm m)⟩
  obtain rfl : ρ₁ = 1 := MonoidHom.ext fun _ => ρ₁.map_one
  replace g1 : integer_matrix_cocycle ℝ γ.1 * j₁ = j * integer_matrix_cocycle ℝ γ.1 := g1.1
  replace g2 : integer_matrix_cocycle ℝ γ⁻¹.1 * j = j₁ * integer_matrix_cocycle ℝ γ⁻¹.1 := g2.1
  have anticommute : γ⁻¹.1 * b * (a * γ.1) = 1 := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc b, b_prime_anticommutes_with_a, Matrix.one_mul, Units.inv_mul]
  have tau_symplectic_action : integer_matrix_cocycle ℝ (a * γ.1) * j₁ = -matrix_quadratic_form_bounds.cast_to_complex τ * integer_matrix_cocycle ℝ (a * γ.1) := by rw [int_matrix_cast_mul, Matrix.mul_assoc, g1, ← Matrix.mul_assoc, eval_multivariate_polynomial_galois_valuation_descent, Matrix.mul_assoc]
  obtain ⟨N, hN, -, pr⟩ := (proj_comp_distrib ι h R X τ j₁ sigma_tendsto_at_top hR ⟨_, _, anticommute, tau_symplectic_action, by
    rw [int_matrix_cast_mul, Matrix.mul_assoc, commutator_maps_B_to_L, ← Matrix.mul_assoc, g2, Matrix.mul_assoc]⟩ m).2 core
  have poly_f : (0 : ℝ) < matrix_quadratic_form_bounds.N.subgroup_map h := Nat.cast_pos.2 (matrix_quadratic_form_bounds.N.positivity_siegel_theta_bound_2 h)
  obtain ⟨c', pi_form_sum, c0, main_theorem_chain_3_main_implication_chains⟩ := matrix_quadratic_form_bounds.transform_inverse_bound_unconditional h (1 / matrix_quadratic_form_bounds.N.subgroup_map h) (one_div_pos.2 poly_f) R sigma_tendsto_at_top (by omega) (by rw [one_div, inv_inv]; exact Nat.cast_le.2 rR)
  have pair_zero_eq_eq : (0 : ℝ) < 1 / (card ι + 1).factorial := one_div_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos _))
  have m0 := lt_min pair_zero_eq_eq c0
  have hypotheses_implication_chain := (main_theorem_chain_3_main_implication_chains τ core.1).1
  rw [← tau_matrix_decomposition m] at hypotheses_implication_chain
  have lift_to_zmod_p_pow : (card ι + 1).factorial ≤ approximation_growth_bounds.E 2 R :=
    approximation_growth_bounds.up (approximation_growth_bounds.le_one_of_le_enum sigma_tendsto_at_top (approximation_growth_bounds.Le.le_factorial (approximation_growth_bounds.Le.add (approximation_growth_bounds.Le.le_of_le_R (by omega)) approximation_growth_bounds.Le.le_of_le_default)))
  have sum_is_type_fn := bounded_cover_monotone Unit ι (matrix_quadratic_form_bounds.fin_g_coproduct h) (.orthogonal_rep_trivial j₁) (.orthogonal_rep_trivial (-matrix_quadratic_form_bounds.cast_to_complex τ)) (approximation_growth_bounds.E 2 R) N _ 1 E₁ _ w _ ⊥ (sigma_tendsto_at_top.E 2) (approximation_growth_bounds.T_lower_bound_via_x 2 (by omega)) m0 (by
      rcases min_choice (1 / ((card ι + 1).factorial : ℝ)) c' with e | e <;> rw [e]
      · rw [one_div, inv_inv]; exact Nat.cast_le.2 lift_to_zmod_p_pow
      · exact pi_form_sum) choice_I2_lower_bound (cont_diff_at_fderiv_phi_symm m) ((matrix_quadratic_form_bounds.condition_implies_tau_property_matrix_quadratic_form_bounds ι ι _ _ _ pair_zero_eq_eq wt).1 _ m0 (min_le_left _ _))
    ((matrix_quadratic_form_bounds.condition_implies_tau_property_matrix_quadratic_form_bounds _ ι _ _ _ c0 hypotheses_implication_chain).1 _ m0 (min_le_right _ _)) pr
  obtain ⟨a₁, u₁, δ, -, a₁', δ0, e₁, mollified_bound⟩ := gen ι (matrix_quadratic_form_bounds.fin_g_coproduct h) R _ _ sigma_tendsto_at_top (by omega) sum_is_type_fn
    ⟨a * γ.1, ⟨tau_symplectic_action, fun s _ => by simp [graded_system.orthogonal_rep_trivial]⟩, 1, one_pos, _, anticommute.trans (one_smul _ _).symm⟩
  have residual_vector : power_sum_product_bound 1 R (power_sum_product_bound 12 (approximation_growth_bounds.E 2 R) N) ≤ power_sum_product_bound 16 R X := num.1 1 15 16 R _ X sigma_tendsto_at_top (by omega) (by omega) (by
    rw [power_sum_product_bound, approximation_growth_bounds.E_add_cancel]
    exact num.1 14 4 15 R N X sigma_tendsto_at_top (by omega) (by omega) hN)
  have parameter_y_at_least_one := k_le_two_r_pow_k 16 R X
  have y2 := (num.2.1 16 R X sigma_tendsto_at_top).1
  have h_zero_set_cover : power_sum_product_bound 16 R X ^ 8 ≤ power_sum_product_bound 17 R X := ((num.2.1 0 R _ sigma_tendsto_at_top).2.2 8 (le_trans (by norm_num) sigma_tendsto_at_top)).2.1.trans (num.1 1 16 17 R _ X sigma_tendsto_at_top (by omega) (by omega) le_rfl)
  have def_delta_weighted_term : power_sum_product_bound 17 R X ^ card ι ≤ power_sum_product_bound 24 R X := ((num.2.1 0 R _ sigma_tendsto_at_top).2.2 _ (by omega)).2.1.trans (num.1 1 17 24 R _ X sigma_tendsto_at_top (by omega) (by omega) le_rfl)
  have h_self_of_nhds_2 : power_sum_product_bound 17 R X ≤ power_sum_product_bound 24 R X := num.1 17 0 24 R X X sigma_tendsto_at_top (by omega) (by omega) (num.2.1 0 R X sigma_tendsto_at_top).1
  have box_power : ∀ i k, |a₁ i k| ≤ power_sum_product_bound 16 R X := fun i k => (mollified_bound i k).1.trans (Nat.cast_le.2 residual_vector)
  have box_scalar_multiple : ∀ i k, |a₁' i k| ≤ power_sum_product_bound 16 R X := fun i k => (mollified_bound k i).2.trans (Nat.cast_le.2 residual_vector)
  generalize power_sum_product_bound 16 R X = Y at parameter_y_at_least_one y2 h_zero_set_cover box_power box_scalar_multiple
  have eigenvalue_condition_pullback : 1 ≤ Y := le_trans (by norm_num) (le_trans sigma_tendsto_at_top parameter_y_at_least_one)
  have discriminant_coeff : card (matrix_quadratic_form_bounds.fin_g_coproduct h) ≤ Y := by omega
  have aux_expression : card ι ≤ Y := by omega
  have p : ∀ k ≤ 8, Y ^ k ≤ power_sum_product_bound 17 R X := fun k l => (Nat.pow_le_pow_right eigenvalue_condition_pullback l).trans h_zero_set_cover
  have factorial_bound_le := triple_matrix_product_entry_bound (p := a₁ᵀ) (fun i k => box_power k i) (fun i k => (neg_j_entry_bound_by_one i k).trans (Nat.one_le_cast.2 eigenvalue_condition_pullback)) box_power discriminant_coeff
  refine ⟨γ, j₁, _, g1, (pull δ0 e₁ u₁.1 (cont_diff_at_fderiv_phi_symm m)).2.1, submodule_integer_span_bound (rational_lie_subalgebra_of_real_matrix j₁).toSubmodule (Y := Y ^ 5) (fun y my => ?_) ((p 5 (by omega)).trans h_self_of_nhds_2) ?_,
    fun i k => (factorial_bound_le i k).trans (Nat.cast_le.2 ((p 5 (by omega)).trans h_self_of_nhds_2)), (le_abs_self _).trans ((det_le (abv := AbsoluteValue.abs) factorial_bound_le).trans ?_)⟩
  · have H := hpr ι (matrix_quadratic_form_bounds.fin_g_coproduct h) j₁ _ a₁ a₁' δ δ0 e₁ u₁.1
    obtain ⟨x, max_valuation, rfl⟩ := (H y).1 my
    replace max_valuation : x ∈ Submodule.span ℚ _ := core.2 ((neg_matrix_lie_algebra_identity (τ := τ)).le max_valuation)
    clear my
    induction max_valuation using Submodule.span_induction with
    | mem x k =>
      obtain ⟨k, z, rfl, fin2_to_int_embedding⟩ := k
      refine Submodule.subset_span ⟨(H _).2 ⟨_, (neg_matrix_lie_algebra_identity (τ := τ)).ge k, rfl⟩, a₁' * z * a₁, by rw [int_matrix_cast_mul, int_matrix_cast_mul]; rfl,
        triple_matrix_product_entry_bound box_scalar_multiple (fun i k => le_trans ?_ (Nat.cast_le.2 y2)) box_power discriminant_coeff⟩
      exact_mod_cast fin2_to_int_embedding i k
    | zero => rw [Matrix.mul_zero, Matrix.zero_mul]; exact zero_mem _
    | add x y _ _ hx hy => rw [Matrix.mul_add, Matrix.add_mul]; exact add_mem hx hy
    | smul q x _ hx => rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ _ hx
  · exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul aux_expression aux_expression)).trans (((show _ = Y ^ 7 by ring).trans_le (p 7 (by omega))).trans h_self_of_nhds_2)
  · rw [nsmul_eq_mul]
    have : (card ι).factorial * (Y ^ 5) ^ card ι ≤ power_sum_product_bound 24 R X := by
      refine le_trans ?_ ((Nat.pow_le_pow_left (p 6 (by omega)) _).trans def_delta_weighted_term)
      rw [pow_succ' Y 5, mul_pow]
      exact Nat.mul_le_mul_right _ ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left aux_expression _))
    exact_mod_cast this
