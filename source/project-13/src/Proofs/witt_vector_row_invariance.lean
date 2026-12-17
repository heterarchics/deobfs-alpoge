import Proofs.matrix_row_update_split

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski

namespace witt_matrix_row_combination_invariance

variable {p : ℕ} [Fact p.Prime]

def witt_vector_matrix_row_combination {A : Type} (a b c d : witt_vector_over_Zp p) (w : Matrix Bool A (witt_vector_over_Zp p)) : Matrix Bool A (witt_vector_over_Zp p) :=
  fun α l => if α then c * w false l + d * w true l else a * w false l + b * w true l

theorem row_combination_special_case {A : Type} (t : witt_vector_over_Zp p) (w : Matrix Bool A (witt_vector_over_Zp p)) :
    matrix_row_swap t w = witt_vector_matrix_row_combination 1 t 0 1 w := by
  funext α l
  cases α <;> simp [matrix_row_swap, matrix_row_update_add, witt_vector_matrix_row_combination]

theorem invertible_matrix_preserved_under_row_op {A : Type} {w : Matrix Bool A (witt_vector_over_Zp p)} (hw : matrix_submodule_retraction w) {a b c d : witt_vector_over_Zp p}
    (h : IsUnit (a * d - b * c)) : matrix_submodule_retraction (witt_vector_matrix_row_combination a b c d w) := by
  have h0 : a.coeff 0 * d.coeff 0 - b.coeff 0 * c.coeff 0 ≠ 0 := by
    have := (h.map (WittVector.constantCoeff (p := p) (R := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))).ne_zero
    simpa [map_sub, map_mul] using this
  unfold matrix_submodule_retraction at hw ⊢
  rw [Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  have key := hw (fun α => if α then g true * d.coeff 0 + g false * b.coeff 0
      else g true * c.coeff 0 + g false * a.coeff 0) (by
    funext l
    have := congr_fun hg l
    simp only [Fintype.sum_bool, witt_vector_matrix_row_combination, WittVector.add_coeff_zero, WittVector.mul_coeff_zero,
        Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ite_true, Bool.false_eq_true, ite_false] at this ⊢
    linear_combination this)
  have ceiling_quotient_formula := key true
  have degree_formula_local_embedding_approximation := key false
  simp only [ite_true, Bool.false_eq_true, ite_false] at ceiling_quotient_formula degree_formula_local_embedding_approximation
  intro α
  cases α
  · have e : g false * (a.coeff 0 * d.coeff 0 - b.coeff 0 * c.coeff 0) = 0 := by
      linear_combination d.coeff 0 * degree_formula_local_embedding_approximation - c.coeff 0 * ceiling_quotient_formula
    exact (mul_eq_zero.mp e).resolve_right h0
  · have e : g true * (a.coeff 0 * d.coeff 0 - b.coeff 0 * c.coeff 0) = 0 := by
      linear_combination a.coeff 0 * ceiling_quotient_formula - b.coeff 0 * degree_formula_local_embedding_approximation
    exact (mul_eq_zero.mp e).resolve_right h0

variable {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ζ : greedy_basis_inductive W n} {ξ : morphism_family_type W n} {κ : ℝ}
  {A : Type} [Fintype A] [DecidableEq A] {Z : A → product_finite_type → ZMod (p ^ n)}

theorem row_addition_invariance_witt_matrix_row_combination_invariance (hξ : good_morphism_structure ζ ξ κ) (morphism_evaluation_at_points : uniform_random_variable (fun ω α => Z α ω))
    {M M' : Matrix Bool A (witt_vector_over_Zp p)}
    (hM : matrix_submodule_retraction M) (a : Bool × Fin n → ℝ≥0) (α γ : Bool) (χ : witt_vector_over_Zp p) (hαγ : α ≠ γ)
    (h_pos_zero_two : ∀ m, tag_of (fun i => a (α, i)) m ≤ tag_of (fun i => a (γ, i)) m)
    (hM' : M' = M.updateRow α (M α + χ • M γ)) : ξ Z M a = ξ Z M' a := by
  subst hM'
  have := hξ.shear_map Z M a α γ 0 χ hαγ morphism_evaluation_at_points hM (fun m => by simpa using h_pos_zero_two m)
  simpa only [pow_zero, one_mul] using this.symm

theorem row_scaling_invariance_witt_matrix_row_combination_invariance (hξ : good_morphism_structure ζ ξ κ) (morphism_evaluation_at_points : uniform_random_variable (fun ω α => Z α ω))
    {M M' : Matrix Bool A (witt_vector_over_Zp p)}
    (hM : matrix_submodule_retraction M) (a : Bool × Fin n → ℝ≥0) (u : Bool → witt_vector_over_Zp p) (hu : ∀ α, IsUnit (u α))
    (hM' : M' = Matrix.of fun α l => u α * M α l) : ξ Z M' a = ξ Z M a := by
  subst hM'
  exact hξ.unit Z M a u morphism_evaluation_at_points hM hu

theorem norm_inequality_true_false (j : Fin n) (m : ℕ) :
    tag_of (fun i => indicator_pair_function j (true, i)) m ≤ tag_of (fun i => indicator_pair_function j (false, i)) m := by
  have hr : tag_of (fun i => indicator_pair_function j (false, i)) m = if m ≤ (j : ℕ) then 1 else 0 := by
    unfold tag_of indicator_pair_function
    rw [Fintype.sum_eq_single j (fun i hi => by simp [hi])]
    simp
  rw [hr]
  unfold tag_of indicator_pair_function
  by_cases hj : (j : ℕ) = 0
  · rw [Finset.sum_eq_zero (fun i _ => by simp; omega)]
    exact zero_le
  · rw [Fintype.sum_eq_single (⟨(j : ℕ) - 1, by have := j.isLt; omega⟩ : Fin n) (fun i hi => ?_)]
    · simp only
      split_ifs <;> first | rfl | exact zero_le | omega
    · have : (i : ℕ) + 1 ≠ j := fun h => hi (Fin.ext (by simp; omega))
      simp [this]

theorem column_addition_invariance (hξ : good_morphism_structure ζ ξ κ) (morphism_evaluation_at_points : uniform_random_variable (fun ω α => Z α ω))
    {w : Matrix Bool A (witt_vector_over_Zp p)}
    (hw : matrix_submodule_retraction w) (j : Fin n) {N N' : witt_vector_over_Zp p} (h : IsUnit (N' - N)) :
    ξ Z (matrix_row_swap N w) (indicator_pair_function j) = ξ Z (witt_vector_matrix_row_combination 1 N 1 N' w) (indicator_pair_function j) := by
  set χ : witt_vector_over_Zp p := ↑h.unit⁻¹
  have hχ : χ * (N' - N) = 1 := h.val_inv_mul
  have h_chi : IsUnit χ := h.unit⁻¹.isUnit
  rw [row_combination_special_case]
  calc ξ Z (witt_vector_matrix_row_combination 1 N 0 1 w) (indicator_pair_function j) = ξ Z (witt_vector_matrix_row_combination 1 N χ (χ * N') w) (indicator_pair_function j) :=
        row_addition_invariance_witt_matrix_row_combination_invariance (M := witt_vector_matrix_row_combination 1 N 0 1 w) hξ morphism_evaluation_at_points (invertible_matrix_preserved_under_row_op hw (by simp)) _ true false χ
            (by decide)
          (norm_inequality_true_false j) (by
            funext α l
            cases α
            · simp [witt_vector_matrix_row_combination, Matrix.updateRow_apply]
            · simp [witt_vector_matrix_row_combination, Matrix.updateRow_apply]
              linear_combination (w true l) * hχ)
    _ = ξ Z (witt_vector_matrix_row_combination 1 N 1 N' w) (indicator_pair_function j) :=
        row_scaling_invariance_witt_matrix_row_combination_invariance (M := witt_vector_matrix_row_combination 1 N 1 N' w) hξ morphism_evaluation_at_points
            (invertible_matrix_preserved_under_row_op hw (by convert h using 1; ring)) _ (fun α => if α then χ else 1)
          (fun α => by cases α <;> simp [h_chi])
          (by
            funext α l
            cases α
            · simp [witt_vector_matrix_row_combination]
            · simp [witt_vector_matrix_row_combination]
              ring)

theorem row_swap_symmetry_witt_matrix_row_combination_invariance_3 (hξ : good_morphism_structure ζ ξ κ) (morphism_evaluation_at_points : uniform_random_variable (fun ω α => Z α ω))
    {w : Matrix Bool A (witt_vector_over_Zp p)}
    {N N' : witt_vector_over_Zp p} (hM : matrix_submodule_retraction (witt_vector_matrix_row_combination 1 N 1 N' w)) (a : Bool × Fin n → ℝ≥0) :
    ξ Z (witt_vector_matrix_row_combination 1 N' 1 N w) a = ξ Z (witt_vector_matrix_row_combination 1 N 1 N' w) fun q => a (!q.1, q.2) := by
  have e := hξ.sub Z (witt_vector_matrix_row_combination 1 N 1 N' w) ⟨(! ·), Bool.not_injective⟩
      (fun q => a (!q.1, q.2)) morphism_evaluation_at_points hM
    (fun q hq => absurd ⟨!q.1, by simp⟩ hq)
  rw [e]
  have hsub : (witt_vector_matrix_row_combination 1 N 1 N' w).submatrix (⟨(! ·), Bool.not_injective⟩ : Bool ↪ Bool) id =
      witt_vector_matrix_row_combination 1 N' 1 N w := by
    funext α l
    cases α <;> simp [witt_vector_matrix_row_combination]
  rw [hsub]
  congr 1
  funext q
  simp

theorem vector_sum_decomposition (j : Fin n) :
    (indicator_pair_function j + fun q => indicator_pair_function j (!q.1, q.2)) = two_weight_function j := by
  funext q
  rcases q with ⟨α, i⟩
  cases α <;> simp [indicator_pair_function, two_weight_function, add_comm]

theorem column_shift_equals_scalar_row_op (hξ : good_morphism_structure ζ ξ κ) (morphism_evaluation_at_points : uniform_random_variable (fun ω α => Z α ω))
    {w : Matrix Bool A (witt_vector_over_Zp p)}
    (hw : matrix_submodule_retraction w) (j : Fin n) {N N' : witt_vector_over_Zp p} (h : IsUnit (N' - N)) (s : witt_vector_over_Zp p) :
    ξ Z (witt_vector_matrix_row_combination 1 N 1 N' w) (two_weight_function j) = ξ Z (matrix_row_swap s w) (two_weight_function j) := by
  rw [row_combination_special_case]
  calc ξ Z (witt_vector_matrix_row_combination 1 N 1 N' w) (two_weight_function j) = ξ Z (witt_vector_matrix_row_combination 1 N 0 (N' - N) w) (two_weight_function j) :=
        row_addition_invariance_witt_matrix_row_combination_invariance (M := witt_vector_matrix_row_combination 1 N 1 N' w) hξ morphism_evaluation_at_points
            (invertible_matrix_preserved_under_row_op hw (by convert h using 1; ring)) _ true
          false (-1) (by decide) (fun _ => le_rfl) (by
            funext α l
            cases α
            · simp [witt_vector_matrix_row_combination, Matrix.updateRow_apply]
            · simp [witt_vector_matrix_row_combination, Matrix.updateRow_apply]
              ring)
    _ = ξ Z (witt_vector_matrix_row_combination 1 N 0 1 w) (two_weight_function j) :=
        row_scaling_invariance_witt_matrix_row_combination_invariance (M := witt_vector_matrix_row_combination 1 N 0 1 w) hξ morphism_evaluation_at_points (invertible_matrix_preserved_under_row_op hw (by simp)) _
          (fun α => if α then N' - N else 1) (fun α => by cases α <;> simp [h]) (by
            funext α l
            cases α
            · simp [witt_vector_matrix_row_combination]
            · simp [witt_vector_matrix_row_combination])
    _ = ξ Z (witt_vector_matrix_row_combination 1 s 0 1 w) (two_weight_function j) :=
        row_addition_invariance_witt_matrix_row_combination_invariance (M := witt_vector_matrix_row_combination 1 N 0 1 w) hξ morphism_evaluation_at_points
            (invertible_matrix_preserved_under_row_op hw (by simp)) _ false true (s - N)
          (by decide) (fun _ => le_rfl) (by
            funext α l
            cases α
            · simp [witt_vector_matrix_row_combination, Matrix.updateRow_apply]
              ring
            · simp [witt_vector_matrix_row_combination, Matrix.updateRow_apply])

end witt_matrix_row_combination_invariance

open witt_matrix_row_combination_invariance in
theorem convolution_shift_property_main : witt_matrix_row_combination_invariance := by
  intro p _ _ W n ζ ξ κ hξ A _ _ Z w j N N' s morphism_evaluation_at_points hw h
  have h' : IsUnit (N' - N) := by simpa using h.neg
  have hM : matrix_submodule_retraction (witt_vector_matrix_row_combination 1 N 1 N' w) := invertible_matrix_preserved_under_row_op hw (by convert h' using 1; ring)
  rw [column_addition_invariance hξ morphism_evaluation_at_points hw j h', column_addition_invariance hξ morphism_evaluation_at_points hw j h, row_swap_symmetry_witt_matrix_row_combination_invariance_3 hξ morphism_evaluation_at_points hM,
      ← hξ.add Z _ _ _ morphism_evaluation_at_points hM,
    vector_sum_decomposition, column_shift_equals_scalar_row_op hξ morphism_evaluation_at_points hw j h' s]

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations

end

end

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski

private theorem evaluation_two_element_sum {p : ℕ} [Fact p.Prime] [NeZero p] (W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p) {k : ℕ}
    {N : Fin (k + 2) → OnePoint (AlgebraicClosure (ZMod p))} (hN : Function.Injective N)
    (a b : W.M.F)
    (s : OnePoint (AlgebraicClosure (ZMod p))) :
    mackey_prime_characteristic p N (Fin.cons a (Fin.cons b 0) : Fin (k + 2) → W.M.F) s = a ⊞₂ b := by
  classical
  have height_zero_one_bound : N 0 ≠ N 1 := hN.ne (by simp)
  unfold mackey_prime_characteristic
  refine (probabilistic_independence_bounds.extend_finset_zero p _ s (N := {N 0, N 1}) ?_ ?_).trans ?_
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro w hw hw'
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hw
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw'
    rw [hN.extend_apply]
    refine Fin.cases (fun h => absurd rfl h.1) (fun i h => ?_) v hw'
    exact Fin.cases (fun h' => absurd rfl h'.2) (fun j _ => rfl) i h
  · refine (probabilistic_independence_bounds.agg_pair_eq_binary_op p _ s height_zero_one_bound).trans ?_
    rw [hN.extend_apply, hN.extend_apply]
    rfl

private theorem lipschitz_mackey_prime_distance_and_weight_swap {p : ℕ} [Fact p.Prime] [NeZero p] (W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p) {k : ℕ}
    {N : Fin k → OnePoint (AlgebraicClosure (ZMod p))} (hN : Function.Injective N)
    (z z' : Fin k → W.M.F)
    (s : OnePoint (AlgebraicClosure (ZMod p))) :
    dist (mackey_prime_characteristic p N z s) (mackey_prime_characteristic p N z' s) ≤ ∑ v, dist (z v) (z' v) := by
  classical
  unfold mackey_prime_characteristic
  refine (probabilistic_independence_bounds.dist_agg_le_sum_dist p _ _ _ s).trans_eq ?_
  rw [Finset.sum_image hN.injOn]
  simp only [hN.extend_apply]

theorem distance_sum_bound_fiber_degree_bound_chain_3 : distance_bound_convolution := by
  intro p _ _ W k N u s hN
  have hK : Function.Injective (fun v => embed_zmod_to_algebraic_closure (N v : ZMod p)) := fun v w h =>
    hN ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h))
  set u' : Fin (k + 2) → W.M.F := Fin.cons (u 0) (Fin.cons (u 1) 0)
  have h_lift_preserves_pair := evaluation_two_element_sum W hK (u 0) (u 1) (constant_term_to_one_point s)
  calc dist (mackey_prime_characteristic p (fun v => embed_zmod_to_algebraic_closure (N v : ZMod p)) u (constant_term_to_one_point s)) (u 0 ⊞₂ u 1)
      = dist (mackey_prime_characteristic p (fun v => embed_zmod_to_algebraic_closure (N v : ZMod p)) u (constant_term_to_one_point s))
          (mackey_prime_characteristic p (fun v => embed_zmod_to_algebraic_closure (N v : ZMod p)) u' (constant_term_to_one_point s)) := by rw [h_lift_preserves_pair]
    _ ≤ ∑ v, dist (u v) (u' v) := lipschitz_mackey_prime_distance_and_weight_swap W hK u u' _
    _ = ∑ v : Fin k, normed_smul_metric_space.norm_from_origin (u v.succ.succ) := by
      simp [Fin.sum_univ_succ, u', normed_smul_metric_space.norm_from_origin]

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski

namespace teichmuller_update_unit_preservation

variable {p : ℕ} [Fact p.Prime] {A : Type}

theorem teichmuller_update_coeff_zero (t : witt_vector_over_Zp p) (w : Matrix Bool A (witt_vector_over_Zp p)) (α : Bool) (l : A) :
    (matrix_row_swap t w α l).coeff 0 =
      (w α l).coeff 0 + if α = false then t.coeff 0 * (w true l).coeff 0 else 0 := by
  cases α <;> simp [matrix_row_swap, matrix_row_update_add, WittVector.add_coeff_zero, WittVector.mul_coeff_zero]

theorem matrix_weighted_preservation (t : witt_vector_over_Zp p) {w : Matrix Bool A (witt_vector_over_Zp p)} (hw : matrix_submodule_retraction w) :
    matrix_submodule_retraction (matrix_row_swap t w) := by
  unfold matrix_submodule_retraction at *
  rw [Fintype.linearIndependent_iff] at *
  intro g hg
  have key := hw (fun α => if α then g true + g false * t.coeff 0 else g false) (by
    rw [Fintype.sum_bool] at hg ⊢
    funext l
    have e := congrFun hg l
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        teichmuller_update_coeff_zero] at e ⊢
    simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero] at e ⊢
    linear_combination e)
  have h0 : g false = 0 := by simpa using key false
  have h1 : g true = 0 := by simpa [h0] using key true
  intro i
  cases i <;> assumption

theorem zmod_difference_is_unit {a b : ℤ} (h : (a : ZMod p) ≠ (b : ZMod p)) :
    IsUnit ((a : witt_vector_over_Zp p) - (b : witt_vector_over_Zp p)) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  rw [← WittVector.constantCoeff_apply, map_sub, map_intCast, map_intCast]
  intro e
  apply h
  have e' : algebraMap (ZMod p) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (a : ZMod p) =
      algebraMap (ZMod p) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (b : ZMod p) := by
    simpa [sub_eq_zero] using e
  exact (algebraMap (ZMod p) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).injective e'

end teichmuller_update_unit_preservation

open teichmuller_update_unit_preservation

theorem main_result_placeholder_fiber_degree_bound_chain : teichmuller_update_unit_preservation := by
  intro h_intro_12 h_weight_bound_4 h_regularization intro_3 intro_param p _ _ W n ζ ξ κ _ _ _ _ h_ring orbit_separation A _ _ Z w j k N c s morphism_evaluation_at_points hw
      hinj hunit
    hc0 hc1 hcle
  show dist (mackey_prime_characteristic p (fun v => embed_zmod_to_algebraic_closure (N v : ZMod p))
      (fun v => c v • ξ Z (matrix_row_swap (N v : witt_vector_over_Zp p) w) (indicator_pair_function j))
      (constant_term_to_one_point s)) ((∑ v, c v) • ξ Z (matrix_row_swap s w) (indicator_pair_function j)) ≤ √(2 * κ)
  have hframe : ∀ t : witt_vector_over_Zp p, matrix_submodule_retraction (matrix_row_swap t w) := fun t => matrix_weighted_preservation t hw
  have h_red : ∀ v, norm_from_origin (ξ Z (matrix_row_swap (N v : witt_vector_over_Zp p) w) (indicator_pair_function j)) =
      norm_from_origin (ξ Z (matrix_row_swap s w) (indicator_pair_function j)) := by
    intro v
    have h1 := (h_weight_bound_4 p W n ζ ξ κ h_ring Z (matrix_row_swap (N v : witt_vector_over_Zp p) w) j morphism_evaluation_at_points (hframe _)).1
    have h2 := (h_weight_bound_4 p W n ζ ξ κ h_ring Z (matrix_row_swap s w) j morphism_evaluation_at_points (hframe s)).1
    exact (pow_left_inj₀ (normed_smul_metric_space.norm_nonneg_normed_cone_structure_2 _) (normed_smul_metric_space.norm_nonneg_normed_cone_structure_2 _) two_ne_zero).1 (h1.trans h2.symm)
  obtain ⟨-, g2, eta2_over_eta3_cubed⟩ := h_weight_bound_4 p W n ζ ξ κ h_ring Z (matrix_row_swap s w) j morphism_evaluation_at_points (hframe s)
  have kernel_nonzero : (N 0 : ZMod p) ≠ (N 1 : ZMod p) := fun e => by
    have := congrArg Fin.val (hinj e)
    simp at this
  have h_lift_preserves_pair := h_intro_12 p W n ζ ξ κ h_ring Z w j (N 0) (N 1) s morphism_evaluation_at_points hw (zmod_difference_is_unit kernel_nonzero)
  have approx_result := intro_param p W k N (fun v =>
      c v • ξ Z (matrix_row_swap (N v : witt_vector_over_Zp p) w) (indicator_pair_function j)) s hinj
  simp only [hc0, hc1, one_smul, h_lift_preserves_pair, normed_smul_metric_space.norm_smul_normed_cone_structure, h_red] at approx_result
  rw [← Finset.sum_mul] at approx_result
  have h_separation := intro_3 p W n ζ ξ κ h_ring orbit_separation Z w j (k + 2) N c s morphism_evaluation_at_points hw hinj hunit hcle
  have hsum : ∑ v, c v = (∑ v : Fin k, c v.succ.succ) + 2 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succ_zero_eq_one, hc0, hc1]
    ring
  have h_sum_eq_4 : ∑ v, (c v : ℝ) = ((∑ v : Fin k, c v.succ.succ : ℝ≥0) : ℝ) + 2 := by
    rw [← NNReal.coe_sum, hsum]
    push_cast
    ring
  rw [h_sum_eq_4] at h_separation
  rw [hsum]
  exact h_regularization p W _ _ _ _ κ h_separation (by exact_mod_cast approx_result) g2 eta2_over_eta3_cubed

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations

end

end
