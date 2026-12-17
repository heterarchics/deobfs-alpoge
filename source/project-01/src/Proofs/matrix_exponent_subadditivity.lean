module

public import Proofs.extension_entropy_bound

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
open Flat (eval_subst_valuation)
variable {A B M ι ι' κ κ' : Type} [Fintype A] [Fintype B] [Fintype M] [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  (F : Flat) {s G R : ℝ}

theorem flat_instance_indexed_norm_entropy_fiber.graded_restriction_preserves_property (a : flat_instance_indexed_norm_entropy_fiber) (g : ∀ v, a.X v → ℕ) (e : ℕ) (h : ∀ x, a.T x ≠ 0 → e ≤ ∑ v, g v (x v)) :
    (a.flat_set_T fun x => if ∑ v, g v (x v) = e then a.T x else 0).filtered_ring_structure_witt_verschiebung_filtration a := by
  classical
  let A (v : a.V) (x x' : ∀ v, a.X v) : Polynomial ℚ := if x v = x' v then Polynomial.X ^ g v (x v) else 0
  have hA (x x') : ∏ v, A v x x' = if x = x' then Polynomial.X ^ ∑ v, g v (x v) else 0 := by
    simp only [A, prod_ite_zero, prod_pow_eq_pow_sum, mem_univ, forall_true_left, funext_iff]
  refine ⟨{ Z := a.V, place := a.y, p := id, p' := id, hp := fun _ => rfl, hp' := fun _ => rfl, A := A
            loc := fun v _ _ _ _ h h' => by simp only [A, h v rfl, h' v rfl] }, e, fun x i hi => ?_,
    fun x x' _ hx => ?_⟩
  · change ∀ v, a.X v at x
    change (∑ x', (∏ v, A v x x') * Polynomial.C (a.T x')).coeff i =
      if i = e then if ∑ v, g v (x v) = e then a.T x else 0 else 0
    simp only [hA, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, Polynomial.coeff_mul_C, Polynomial.coeff_X_pow,
      one_mul]
    by_cases h0 : a.T x = 0
    · simp [h0]
    · have := h x h0
      split_ifs <;> first | rfl | omega
  · obtain rfl : x = x' := funext fun v => not_not.1 fun ratio_le_sum_cross => hx v (ite_eq_right ratio_le_sum_cross)
    exact le_rfl

theorem interpolation_bound_indexed_norm_entropy_fiber (hs : 0 ≤ s) (t : weighted_family B) (u : weighted_family A) (k : B → A → ℚ) (hR : 0 ≤ R) (ht : ∀ l, ‖t.d l‖ ≤ R)
    (hu : ∀ l, ‖u.d l‖ ≤ R) : eval_subst_valuation (growth_estimate s t u k).y ≤ s + 4 * R := by
  have h₀ (p q : grid_pair) : dist (p + q) q = ‖p‖ := by simp
  have h₁ := length_perturbation_bound (growth_estimate s t u k).y (Sum.elim (fun _ => !₂[0, s]) fun _ => 0) hR (by
    rintro (l | l)
    · exact (h₀ (t.d l) _).trans_le (ht l)
    · exact (dist_zero_right _).trans_le (hu l))
  have h₂ := convex_hull_monotone_indexed_norm_entropy_fiber_2 (Sum.elim (fun _ : t.L => (!₂[0, s] : grid_pair)) fun _ : u.L => 0) ![!₂[0, s], 0] (by
    rintro (l | l)
    exacts [subset_convexHull ℝ _ ⟨0, rfl⟩, subset_convexHull ℝ _ ⟨1, rfl⟩])
  have h₃ : dist (!₂[0, s] : grid_pair) 0 = s := by simp [EuclideanSpace.norm_eq, Real.sqrt_sq hs]
  rw [length_two_points, h₃] at h₂
  exact h₁.trans (add_le_add h₂ (mul_le_mul_of_nonneg_right Real.pi_le_four hR))

omit [Fintype A] in
theorem weighted_family.sum_of_bounded_elements_is_bounded {a : ι → weighted_family A} (hR : 0 ≤ R) (h : ∀ i l, ‖(a i).d l‖ ≤ R) (o) : ‖(main_existence_theorem_homogeneous_approximation_4 a).d o‖ ≤ R := by
  rcases o with _ | ⟨i, l⟩
  exacts [norm_zero.trans_le hR, h i l]

variable (b : κ → weighted_family A) (a : ι → weighted_family A)

theorem T_decomposition_inl_inr (s : ℝ) (m : Matrix κ ι ℚ) (z) : (onepoint_action s b a m).T z =
    m (z (.inl none)) (z (.inr none)) * (onepoint_action s b a fun _ _ => 1).T z := by
  refine Eq.symm ((mul_sum ..).trans (sum_congr rfl fun β _ => (mul_sum ..).trans (sum_congr rfl fun α _ => ?_)))
  by_cases hβ : z (.inl none) = β.1
  · by_cases hα : z (.inr none) = α.1
    · rw [hβ, hα, ← mul_assoc, ← mul_assoc, mul_ite, mul_one, mul_zero]
    · have h := weighted_family.pi_T_zero_outside_support (a := a) (z := fun l => z (.inr l)) hα
      exact (mul_eq_zero_of_right _ (mul_eq_zero_of_right _ h)).trans (mul_eq_zero_of_right _ h).symm
  · have h (c : ℚ) : c * _ * (weighted_family.main_existence_theorem_homogeneous_approximation_4 a).T α (fun l => z (.inr l)) = 0 := mul_eq_zero_of_left
      (mul_eq_zero_of_right _ (weighted_family.pi_T_zero_outside_support (a := b) (z := fun l => z (.inl l)) hβ)) _
    exact (mul_eq_zero_of_right _ (h _)).trans (h _).symm

theorem matrix_restriction_characterization (s : ℝ) (m m' : Matrix κ ι ℚ) (T : (∀ v, (onepoint_action s b a m).X v) → ℚ)
    (h : ∀ z, m' (z (.inl none)) (z (.inr none)) * (onepoint_action s b a fun _ _ => 1).T z = T z) :
    onepoint_action s b a m' = (onepoint_action s b a m).flat_set_T T :=
  congrArg (onepoint_action s b a m).flat_set_T (funext fun z => (T_decomposition_inl_inr b a s m' z).trans (h z))

theorem double_sum_selection_value (s : ℝ) (m : Matrix κ ι ℚ) (z) : (onepoint_action s b a m).step_integral z =
    (weighted_family.main_existence_theorem_homogeneous_approximation_4 b).step_integral (fun l => z (.inl l)) + (weighted_family.main_existence_theorem_homogeneous_approximation_4 a).step_integral (fun l => z (.inr l)) - s * Real.log (Fintype.card A) :=
  (flat_instance_indexed_norm_entropy_fiber.up_adds_constant ..).trans ((congrArg (· + _) (sum_selection_value ..)).trans (sub_eq_add_neg ..).symm)

theorem zero_matrix_exponent_zero : (onepoint_action s b a 0).ex F G = 0 :=
  flat_instance_indexed_norm_entropy_fiber.ex_zero_when_T_zero F G (funext fun z => (T_decomposition_inl_inr b a s 0 z).trans (zero_mul _))

theorem exponent_subadditivity (hs : 0 ≤ s) (m : M → Matrix κ ι ℚ) (hR : 0 ≤ R) (hb : ∀ k l, ‖(b k).d l‖ ≤ R)
    (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : s + 4 * R ≤ G) (h0 : 0 < G) :
    (onepoint_action s b a (∑ j, m j)).ex F G ≤ ∑ j, (onepoint_action s b a (m j)).ex F G := by
  have hV : eval_subst_valuation (onepoint_action s b a 0).y ≤ G :=
    (interpolation_bound_indexed_norm_entropy_fiber hs _ _ (fun _ _ => 0) hR (weighted_family.sum_of_bounded_elements_is_bounded hR hb) (weighted_family.sum_of_bounded_elements_is_bounded hR ha)).trans hG
  refine le_trans (le_of_eq (congrArg (flat_instance_indexed_norm_entropy_fiber.ex F G) (matrix_restriction_characterization b a s 0 _ _ fun z => ?_)))
    (flat_instance_indexed_norm_entropy_fiber.ex_sum_to_prod F (onepoint_action s b a 0) (fun j => (onepoint_action s b a (m j)).T) h0 hV)
  refine (congrArg (· * _) (Matrix.sum_apply ..)).trans ((sum_mul ..).trans (Eq.symm ?_))
  exact (Finset.sum_apply ..).trans (sum_congr rfl fun j _ => T_decomposition_inl_inr b a s (m j) z)

theorem exponent_row_partition_bound [Inhabited M] [dec : DecidableEq M] (m : Matrix κ ι ℚ) (ρ : κ → M) (γ : ι → M)
    (h : ∀ k i, m k i ≠ 0 → ρ k = γ i) (hs : 0 < s) :
    ∑ μ, (onepoint_action s b a fun k i => if ρ k = μ then m k i else 0).ex F s ≤ (onepoint_action s b a m).ex F s := by
  obtain rfl : dec = fun μ μ' => Classical.propDecidable (μ = μ') := Subsingleton.elim ..
  classical
  let c : ∀ v, (onepoint_action s b a m).X v → M :=
    Sum.rec (Option.rec ρ fun _ _ => default) (Option.rec γ fun _ _ => default)
  let S : Finset (onepoint_action s b a m).V := {.inl none, .inr none}
  have hc : (onepoint_action s b a m).consistent_coloring S c := fun z hz => by
    have e := h _ _ (left_ne_zero_of_mul ((T_decomposition_inl_inr b a s m z).symm.trans_ne hz))
    have ratio_le_sum_cross : ∀ v ∈ S, c v (z v) = ρ (z (.inl none)) := fun v ratio_le_sum_cross => by
      rcases mem_insert.1 ratio_le_sum_cross with rfl | ratio_le_sum_cross
      · rfl
      · obtain rfl := mem_singleton.1 ratio_le_sum_cross
        exact e.symm
    exact fun u hu v hv' => (ratio_le_sum_cross u hu).trans (ratio_le_sum_cross v hv').symm
  have hV : s ≤ eval_subst_valuation fun v : S => (onepoint_action s b a m).y v := by
    have h₁ := convex_hull_monotone_indexed_norm_entropy_fiber_2 ![(0 : grid_pair) + !₂[0, s], 0] (fun v : S => (onepoint_action s b a m).y v) fun j => by
      refine subset_convexHull ℝ _ ?_
      fin_cases j
      exacts [⟨⟨.inl none, mem_insert_self ..⟩, rfl⟩, ⟨⟨.inr none, mem_insert_of_mem (mem_singleton_self _)⟩, rfl⟩]
    rw [length_two_points] at h₁
    refine le_trans (le_of_eq ?_) h₁
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq hs.le]
  refine le_trans (le_of_eq (sum_congr rfl fun μ _ => congrArg (flat_instance_indexed_norm_entropy_fiber.ex F s) ?_))
    (flat_instance_indexed_norm_entropy_fiber.fiber_entropy_bound F (onepoint_action s b a m) S c hc (mem_insert_self ..) hs hV)
  refine matrix_restriction_characterization b a s m _ _ fun z => ?_
  exact (ite_mul ..).trans (if_congr Iff.rfl (T_decomposition_inl_inr b a s m z).symm (zero_mul _))

theorem exponent_degree_filter_bound (m : Matrix κ ι ℚ) (ρ : κ → ℕ) (γ : ι → ℕ) (e : ℕ) (h : ∀ k i, m k i ≠ 0 → e ≤ ρ k + γ i)
    (hG : 0 < G) : (onepoint_action s b a fun k i => if ρ k + γ i = e then m k i else 0).ex F G ≤ (onepoint_action s b a m).ex F G := by
  let g : ∀ v, (onepoint_action s b a m).X v → ℕ := Sum.rec (Option.rec ρ fun _ _ => 0) (Option.rec γ fun _ _ => 0)
  have hg (z : ∀ v, (onepoint_action s b a m).X v) : ∑ v, g v (z v) = ρ (z (.inl none)) + γ (z (.inr none)) :=
    (Fintype.sum_sum_type fun v => g v (z v)).trans (congrArg₂ (· + ·)
      ((Fintype.sum_option fun v => g (.inl v) (z (.inl v))).trans ((congrArg _ sum_const_zero).trans (add_zero _)))
      ((Fintype.sum_option fun v => g (.inr v) (z (.inr v))).trans ((congrArg _ sum_const_zero).trans (add_zero _))))
  refine le_trans (le_of_eq (congrArg (flat_instance_indexed_norm_entropy_fiber.ex F G) ?_)) ((flat_instance_indexed_norm_entropy_fiber.graded_restriction_preserves_property (onepoint_action s b a m) g e fun z hz =>
    (h _ _ (left_ne_zero_of_mul ((T_decomposition_inl_inr b a s m z).symm.trans_ne hz))).trans (hg z).ge).ex_upper_bound_probabilistic_independence_bounds_2 F hG)
  refine matrix_restriction_characterization b a s m _ _ fun z => ?_
  exact (ite_mul ..).trans (if_congr (iff_of_eq (congrArg (· = e) (hg z).symm)) (T_decomposition_inl_inr b a s m z).symm (zero_mul _))

omit [Fintype A] in
theorem weighted_family.eval_shift_additive (c : ℝ) (z) : (main_existence_theorem_homogeneous_approximation_4 fun i => (a i).up c).step_integral z = (main_existence_theorem_homogeneous_approximation_4 a).step_integral z + c := by
  refine (add_zero _).trans ((Fintype.sum_option fun o => (main_existence_theorem_homogeneous_approximation_4 fun i => (a i).up c).wt o (z o)).trans (Eq.symm ?_))
  refine (congrArg (· + c) ((add_zero _).trans (Fintype.sum_option fun o => (main_existence_theorem_homogeneous_approximation_4 a).wt o (z o)))).trans ?_
  exact add_right_comm ..

theorem exponent_shift_scaling (m : Matrix κ ι ℚ) (c c' : ℝ) :
    (onepoint_action s (fun k => (b k).up c) (fun i => (a i).up c') m).ex F G =
      Real.exp ((c + c') / G) * (onepoint_action s b a m).ex F G := by
  refine Eq.trans (flat_instance_indexed_norm_entropy_fiber.ex_invariant_under_reindex F G ((onepoint_action s b a m).up (c + c'))
    (onepoint_action s (fun k => (b k).up c) (fun i => (a i).up c') m).wt (onepoint_action s b a m).kronecker_delta_index fun z => ?_) (flat_instance_indexed_norm_entropy_fiber.ex_shift_by_up F _ _)
  have key {x y x' y' w : ℝ} (h : x' = x + c) (h' : y' = y + c') : x' + y' - w = x + y - w + (c + c') := by linarith
  exact (double_sum_selection_value (fun k => (b k).up c) (fun i => (a i).up c') s m z).trans
    ((key (weighted_family.eval_shift_additive b c _) (weighted_family.eval_shift_additive a c' _)).trans
      ((flat_instance_indexed_norm_entropy_fiber.up_adds_constant ..).trans (congrArg (· + (c + c')) (double_sum_selection_value b a s m z))).symm)

theorem submatrix_reindexing_leq (m : Matrix κ ι ℚ) (e : ι' ≃ ι) (f : κ' ≃ κ) :
    (onepoint_action s b a m).structure_dominance_transitive_closure (onepoint_action s (b ∘ f) (a ∘ e) (m.submatrix f e)) := by
  refine flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.up (flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.trans ?_ (preserved_under_loc (weighted_family.loc_map_reindex b f) (weighted_family.loc_map_reindex a e) _).mapped_sub) _
  rw [invariant_under_pullback s _ _ _ _ fun g => ?_]
  · exact flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.Le_refl _
  · exact Fintype.sum_equiv (f.prodCongr (Equiv.refl A)) _ _ fun β =>
      Fintype.sum_equiv (e.prodCongr (Equiv.refl A)) _ _ fun α => rfl

theorem exponent_submatrix_invariance (m : Matrix κ ι ℚ) (e : ι' ≃ ι) (f : κ' ≃ κ) :
    (onepoint_action s (b ∘ f) (a ∘ e) (m.submatrix f e)).ex F G = (onepoint_action s b a m).ex F G := by
  refine flat_instance_indexed_norm_entropy_fiber.morphism_ex_invariant F G ?_ (submatrix_reindexing_leq b a m e f)
  simpa [Function.comp_assoc] using submatrix_reindexing_leq (s := s) (b ∘ f) (a ∘ e) (m.submatrix f e) e.symm f.symm

theorem exponent_right_multiplication_bound (a' : ι' → weighted_family A) (m : Matrix κ ι ℚ) (q : Matrix ι ι' ℚ)
    (h : ∀ i i', q i i' ≠ 0 → (a' i').structure_dominance_transitive_closure (a i)) (hR : 0 ≤ R) (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : 0 < G) :
    (onepoint_action s b a' (m * q)).ex F G ≤
      (onepoint_action s b a m).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card (ι × ι')) / G) := by
  rw [onepoint_action, onepoint_action, flat_instance_indexed_norm_entropy_fiber.ex_shift_by_up, flat_instance_indexed_norm_entropy_fiber.ex_shift_by_up, mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (matrix_combination_entropy_bound F s _ a a' q h _ hR ha hG))
    (Real.exp_pos _).le
  refine congrArg (fun k => (growth_estimate s (weighted_family.main_existence_theorem_homogeneous_approximation_4 b) (weighted_family.main_existence_theorem_homogeneous_approximation_4 a') k).ex F G) (funext₂ fun β α => ?_)
  split_ifs <;> simp [Matrix.mul_apply]

theorem exponent_left_multiplication_bound (b' : κ' → weighted_family A) (m : Matrix κ ι ℚ) (p : Matrix κ' κ ℚ)
    (h : ∀ k' k, p k' k ≠ 0 → (b' k').structure_dominance_transitive_closure (b k)) (hR : 0 ≤ R) (hb : ∀ k l, ‖(b k).d l‖ ≤ R) (hG : 0 < G) :
    (onepoint_action s b' a (p * m)).ex F G ≤
      (onepoint_action s b a m).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card (κ × κ')) / G) := by
  rw [onepoint_action, onepoint_action, flat_instance_indexed_norm_entropy_fiber.ex_shift_by_up, flat_instance_indexed_norm_entropy_fiber.ex_shift_by_up, mul_assoc, ex_symmetry_negation, ex_symmetry_negation F G s (weighted_family.main_existence_theorem_homogeneous_approximation_4 b)]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_)
    (matrix_combination_entropy_bound F (-s) _ b b' (fun k k' => p k' k) (fun k k' => h k' k) _ hR hb hG)) (Real.exp_pos _).le
  refine congrArg (fun k => (growth_estimate (-s) (weighted_family.main_existence_theorem_homogeneous_approximation_4 a) (weighted_family.main_existence_theorem_homogeneous_approximation_4 b') k).ex F G) (funext₂ fun α β => ?_)
  split_ifs <;> simp [Matrix.mul_apply, mul_comm]

open Classical in
private theorem single_matrix_decomposition (k : κ) (i : ι) (c : ℚ) : onepoint_action s b a (Matrix.single k i c) =
    (growth_estimate s ((weighted_family.main_existence_theorem_homogeneous_approximation_4 b).reindex_T (Prod.mk k)) ((weighted_family.main_existence_theorem_homogeneous_approximation_4 a).reindex_T (Prod.mk i)) fun β α =>
      c * if β = α then 1 else 0).up (-(s * Real.log (Fintype.card A))) := by
  refine congrArg (flat_instance_indexed_norm_entropy_fiber.up · _) (invariant_under_pullback s _ _ _ _ fun f => ?_).symm
  simp [Fintype.sum_prod_type, Matrix.single_apply, ite_and, eq_comm]

open Classical in
theorem single_matrix_leq_pair (k : κ) (i : ι) (c : ℚ) : (onepoint_action s b a (Matrix.single k i c)).structure_dominance_transitive_closure (computable_pair_computable_function_closure_5_2 s (b k) (a i)) :=
  single_matrix_decomposition b a k i c ▸ ((scalar_mul_indexed_norm_entropy_fiber ..).trans
    (preserved_under_loc (weighted_family.pi_loc_at_inclusion b k) (weighted_family.pi_loc_at_inclusion a i) _).mapped_sub).up _

open Classical in
theorem pair_leq_single_matrix (k : κ) (i : ι) : (computable_pair_computable_function_closure_5_2 s (b k) (a i)).structure_dominance_transitive_closure (onepoint_action s b a (Matrix.single k i 1)) := by
  rw [single_matrix_decomposition]
  simp only [one_mul]
  exact (preserved_under_loc (weighted_family.fiber_loc_at_pi_inclusion b k) (weighted_family.fiber_loc_at_pi_inclusion a i) _).mapped_sub.up _

theorem exponent_entrywise_bound (hs : 0 ≤ s) (m : Matrix κ ι ℚ) (hR : 0 ≤ R) (hb : ∀ k l, ‖(b k).d l‖ ≤ R)
    (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : s + 4 * R ≤ G) (h0 : 0 < G) :
    (onepoint_action s b a m).ex F G ≤ ∑ k, ∑ i, (computable_pair_computable_function_closure_5_2 s (b k) (a i)).ex F G := by
  classical
  have h := exponent_subadditivity F b a hs (fun p : κ × ι => Matrix.single p.1 p.2 (m p.1 p.2)) hR hb ha hG h0
  simp only [Fintype.sum_prod_type, ← Matrix.matrix_eq_sum_single] at h
  refine h.trans (sum_le_sum fun k _ => sum_le_sum fun i _ => ?_)
  convert (single_matrix_leq_pair b a k i (m k i)).ex_upper_bound_probabilistic_independence_bounds_2 F h0

theorem ex_exp_shift (t u : weighted_family A) (c c' : ℝ) :
    (computable_pair_computable_function_closure_5_2 s (t.up c) (u.up c')).ex F G = Real.exp ((c + c') / G) * (computable_pair_computable_function_closure_5_2 s t u).ex F G := by
  rw [computable_pair_computable_function_closure_5_2, computable_pair_computable_function_closure_5_2, up_additive_indexed_norm_entropy_fiber, flat_instance_indexed_norm_entropy_fiber.ex_shift_by_up, flat_instance_indexed_norm_entropy_fiber.ex_shift_by_up, flat_instance_indexed_norm_entropy_fiber.ex_shift_by_up, mul_left_comm]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
