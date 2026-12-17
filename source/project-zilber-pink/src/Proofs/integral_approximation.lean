module

public import Proofs.majorization_multilinear_bound

@[expose] public section

open Finset

namespace entropy_decomposition_determinant

open summation_exp_bounds

set_option linter.unusedSectionVars false

variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] {O : growth_class_entropy_decomposition_determinant_3}

omit [∀ v, Fintype (X v)] in
theorem sign_type_approximation_property.e_vanishes_above_R {S : (∀ v, X v) → ℚ} (h : sign_type_approximation_property O S (0 : (∀ v, Y v) → ℚ)) : S = 0 := by
  by_contra hS
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hS
  obtain ⟨n₀, -, hn⟩ := h 1 one_pos
  obtain ⟨J, -, A, e, Z, one_point_weighted_sum_probabilistic_independence_bounds⟩ := hn 1 le_rfl (⌈n₀ 1⌉₊ + 1)
    (by push_cast; linarith [Nat.le_ceil (n₀ 1)]) (1 / (2 * (S x : ℝ) ^ (⌈n₀ 1⌉₊ + 1)))
  have key := one_point_weighted_sum_probabilistic_independence_bounds fun v _ => x v
  simp [tensor_scaling, factor_sum_product, nat_poly_bound_growth_bound_predicates] at key
  rw [mul_right_comm, inv_mul_cancel₀ (pow_ne_zero _ (by exact_mod_cast hx))] at key
  have h1 : Real.exp (-1 + -⌈n₀ 1⌉₊) < 2⁻¹ :=
    (Real.exp_le_exp.2 (by linarith [Nat.cast_nonneg (α := ℝ) ⌈n₀ 1⌉₊])).trans_lt
      (Real.exp_neg_one_lt_d9.trans (by norm_num))
  obtain ⟨h2, h3⟩ := abs_sub_lt_iff.1 (key.trans_lt h1)
  have : (0 : ℝ) < Z (fun v _ => x v) := by linarith
  have : (Z (fun v _ => x v) : ℝ) < 1 := by linarith
  norm_cast at *
  omega

namespace OrderDual

variable [Nonempty V]

theorem order_dual_growth_bound_order_dual_approximation_3 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    (h : sign_type_approximation_property O S T) :
    ∃ r : ℝ, ∀ η : ℝ, 0 < η → ∀ L : ℝ, 1 ≤ L → O.lift_chain_structure fun C n => ∀ k ≤ n, ∀ θ : ℝ,
      approximation_property_entropy_decomposition_determinant_3 θ (Real.exp (-(L * C) * n)) (Real.exp (η * n)) (Real.exp (r * n)) (nat_poly_bound_growth_bound_predicates k S)
        (nat_poly_bound_growth_bound_predicates k T) := by
  obtain ⟨r, hr, hA⟩ := h.approx
  refine ⟨r + height_one_inv_le_two T, fun η hη L hL => ?_⟩
  set c : ℝ := (Fintype.card (∀ v, X v) : ℝ)
  have hc : 0 ≤ c / η := by positivity
  have hl := iterated_sum_nonneg T
  refine (growth_class_entropy_decomposition_determinant_3.lift_chain_structure.scaling (hA η hη) (one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ 1 + c / η)
    hL)).mono fun C hC n ⟨_, hn⟩ k hk θ => ?_
  have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
  have transition_matrix_existence := Nat.cast_nonneg (α := ℝ) k
  by_cases main_result_q_submodule_and_formal_series : (n : ℝ) ≤ (1 + c / η) * k
  · refine (hn k (by nlinarith) θ).mono (Real.exp_le_exp.2 ?_) (Real.exp_le_exp.2 (by nlinarith))
      (Real.exp_le_exp.2 (by nlinarith))
    nlinarith [mul_le_mul_of_nonneg_left main_result_q_submodule_and_formal_series (by positivity : 0 ≤ L * C)]
  · refine (trivial_majorization_of_multilinear_operator (nat_poly_bound_growth_bound_predicates k S) hT h0 k θ).mono (Real.exp_pos _).le ?_
      ((pow_le_exp_mul hl k).trans (Real.exp_le_exp.2 (by nlinarith)))
    rw [card_pi_fin_arrow, Nat.cast_pow]
    have e : c * k = η * (c / η * k) := by field_simp
    exact (pow_le_exp_mul (Nat.cast_nonneg _) k).trans (Real.exp_le_exp.2 (by nlinarith))

theorem approximable_by_cones.exists_sum_bound {S T R : (∀ v, X v) → ℚ} (hA : approximable_by_cones T R) (hT : Integral T) (h0 : T ≠ 0)
    (hR : Integral R) (hTR : Integral (T + R)) (h : sign_type_approximation_property O S T) : sign_type_approximation_property O (S + R) (T + R) := by
  obtain ⟨r, hr⟩ := order_dual_growth_bound_order_dual_approximation_3 hT h0 h
  refine sign_type_approximation_property.integral_approx_from_filter_bound hTR (r + height_one_inv_le_two R) fun η hη => ?_
  have hl := iterated_sum_nonneg R
  refine (((hr (η / 2) (by positivity) (2 + height_one_inv_le_two R) (by linarith)).tower_le_prod
    (O.filter_contains_threshold (2 * 2 / (η / 2) ^ 2))).tower_le_prod (O.filter_contains_threshold 1)).mono
    fun C hC n ⟨⟨hF, hn⟩, hn1⟩ θ => ?_
  have hb := approximation_property_entropy_decomposition_determinant_3.bind_2 (θ := θ) (S := nat_poly_bound_growth_bound_predicates n (S + R)) (κ := Fin (n + 1)) (acc := 0) (W := 0)
    (fun x => by rw [multilinear_sum_decomposition_by_degree, Rat.cast_sum, mul_sum]; simp)
    fun k => hA.majorization_transfer_with_exponential_scaling hR (Nat.lt_succ_iff.1 k.2) (hF k (Nat.lt_succ_iff.1 k.2) θ)
  have quadratic_form_real_part_nonnegativity := Nat.cast_nonneg (α := ℝ) n
  refine hb.mono ?_ ?_ (le_of_eq (by rw [← Real.exp_add]; ring_nf))
  · rw [Fintype.card_fin, zero_add, ← Real.exp_add]
    refine (mul_le_mul_of_nonneg_right (by simpa using Real.add_one_le_exp n)
      (Real.exp_pos _).le).trans ?_
    have := mul_nonneg (sub_nonneg.2 hC) quadratic_form_real_part_nonnegativity
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith [mul_nonneg hl this])
  · rw [Fintype.card_fin]
    have h2 := x_le_exp_x_over_40 (by positivity : 0 < η / 2) hn
    calc ((n + 1 : ℕ) : ℝ) * Real.exp (η / 2 * n)
        ≤ Real.exp (η / 2 * n) * Real.exp (η / 2 * n) := by
          push_cast; exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = Real.exp (η * n) := by rw [← Real.exp_add]; ring_nf

theorem integral_finite_sum_order_dual_approximation {ι : Type} (s : Finset ι) {F : ι → (∀ v, X v) → ℚ} (h : ∀ i, Integral (F i)) :
    Integral (∑ i ∈ s, F i) := by
  choose f hf using h
  exact fun x => ⟨∑ i ∈ s, f i x, by simp [Finset.sum_apply, hf]⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem integral_sum_with_disjoint_support {S T : ι → (∀ v, X v) → ℚ} (μ : ∀ v, X v → Option ι)
    (hS : ∀ i, Integral (S i)) (hT : ∀ i, Integral (T i) ∧ T i ≠ 0)
    (nonconstant_ideal : ∀ i x, S i x ≠ 0 → ∀ v, μ v (x v) = none)
    (image_in_domain : ∀ i x, T i x ≠ 0 → ∀ v, μ v (x v) = some i) (h : ∀ i, sign_type_approximation_property O (S i) (T i)) :
    sign_type_approximation_property O (∑ i, S i) (∑ i, T i) := by
  have hP : ∀ (s : Finset ι) i, Integral (s.piecewise T S i) := fun s i => by
    by_cases hi : i ∈ s <;> simp [hi, hS, (hT i).1]
  suffices ∀ s : Finset ι, sign_type_approximation_property O (∑ i, S i) (∑ i, s.piecewise T S i) by simpa using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using sign_type_approximation_property.existence_from_fintype_bound (integral_finite_sum_order_dual_approximation _ hS) (approximation_data_structure_inner_product_convergence.identity_2 _)
  | insert j s hj ih =>
    have hE := integral_finite_sum_order_dual_approximation univ (hP (insert j s))
    refine ih.trans hE ?_
    have e : ∑ i ∈ univ.erase j, (insert j s).piecewise T S i =
        ∑ i ∈ univ.erase j, s.piecewise T S i :=
      sum_congr rfl fun i hi => piecewise_insert_of_ne _ _ _ (ne_of_mem_erase hi)
    rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ _ (mem_univ j), e,
      piecewise_insert_self, piecewise_eq_of_notMem _ _ _ hj]
    rw [← add_sum_erase _ _ (mem_univ j), e, piecewise_insert_self] at hE
    have hR := integral_finite_sum_order_dual_approximation (univ.erase j) (hP s)
    refine approximable_by_cones.exists_sum_bound ⟨fun v a => μ v a = some j, image_in_domain j, fun x hx v => ?_⟩ (hT j).1 (hT j).2 hR hE
      (h j)
    rw [Finset.sum_apply] at hx
    obtain ⟨i, hi, hx⟩ := exists_ne_zero_of_sum_ne_zero hx
    by_cases his : i ∈ s
    · rw [piecewise_eq_of_mem _ _ _ his] at hx
      simpa [image_in_domain i x hx v] using ne_of_mem_erase hi
    · rw [piecewise_eq_of_notMem _ _ _ his] at hx
      simp [nonconstant_ideal i x hx v]

def conditional_restriction {A : V → Type} (o : Option ι) (g : ∀ v, A v → X v) (S : (∀ v, X v) → ℚ)
    (z : ∀ v, Option ι × A v) : ℚ :=
  if ∀ v, (z v).1 = o then S fun v => g v (z v).2 else 0

section
variable {A : V → Type} [∀ v, Fintype (A v)] {o : Option ι} {g : ∀ v, A v → X v}
  {S : (∀ v, X v) → ℚ}

private theorem conditional_restriction_integral (h : Integral S) : Integral (conditional_restriction o g S) := fun z => by
  unfold conditional_restriction
  split_ifs
  exacts [h _, ⟨0, by simp⟩]

theorem conditional_restriction_relation : integer_factorizable (conditional_restriction o g S) S :=
  integer_factorizable.sub_2 (fun _ z => if z.1 = o then 1 else 0) (fun v z => g v z.2) fun z => by
    simp only [conditional_restriction, apply_ite Int.cast, Int.cast_one, Int.cast_zero, Fintype.prod_boole]
    split_ifs <;> simp

theorem nonzero_implies_tag_match {z : ∀ v, Option ι × A v} (h : conditional_restriction o g S z ≠ 0) (v : V) : (z v).1 = o := by
  by_contra boolean_component_weight
  exact h (if_neg fun h' => boolean_component_weight (h' v))

theorem constant_tag_evaluation (a : ∀ v, A v) : conditional_restriction o g S (fun v => (o, a v)) = S fun v => g v (a v) :=
  if_pos fun _ => rfl
end

theorem integral_sum_le_product {W : ι → V → Type} [∀ i v, Fintype (W i v)] {S : ι → (∀ v, X v) → ℚ}
    {T : ∀ i, (∀ v, W i v) → ℚ} (hS : ∀ i, Integral (S i)) (hT : ∀ i, Integral (T i) ∧ T i ≠ 0)
    (h : ∀ i, sign_type_approximation_property O (S i) (T i)) : sign_type_approximation_property O (∑ i, S i) (singletons_iInf T) := by
  have hD := Integral.singletons_iInf fun i => (hT i).1
  by_cases hX : IsEmpty (∀ v, X v)
  · rw [show ∑ i, S i = 0 from funext fun x => isEmptyElim x]
    exact sign_type_approximation_property.existence_from_fintype_bound hD (zero_dominates _).lift_zmod_equidistribution_approximation
  obtain ⟨x₀⟩ := not_isEmpty_iff.1 hX
  choose y hy using fun i => Function.ne_iff.1 (hT i).2
  let w₀ : ∀ v i, W i v := fun v i => y i v
  have key := integral_sum_with_disjoint_support (fun v (z : Option ι × X v × ∀ i, W i v) => z.1)
    (S := fun i => conditional_restriction none (fun v a => a.1) (S i))
    (T := fun i => conditional_restriction (some i) (fun v a => a.2 i) (T i))
    (fun i => conditional_restriction_integral (hS i))
    (fun i => ⟨conditional_restriction_integral (hT i).1,
      Function.ne_iff.2 ⟨fun v => (some i, x₀ v, w₀ v), by rw [constant_tag_evaluation]; exact hy i⟩⟩)
    (fun i x hx v => nonzero_implies_tag_match hx v) (fun i x hx v => nonzero_implies_tag_match hx v) fun i =>
      sign_type_approximation_property.dominates_add_le (conditional_restriction_integral (hT i).1) conditional_restriction_relation.lift_zmod_equidistribution_approximation
        ((h i).relation_via_integral_equivalence_reverse (conditional_restriction_integral (hT i).1)
        (approximation_data_structure_inner_product_convergence.sub' (fun v b => (some i, x₀ v, Function.update (w₀ v) i b)) fun z => by
          simp [conditional_restriction]))
  exact sign_type_approximation_property.dominates_add_le hD
    (approximation_data_structure_inner_product_convergence.sub' (fun v x => (none, x, w₀ v)) fun x => by simp [Finset.sum_apply, conditional_restriction])
    (key.relation_via_integral_equivalence_reverse hD (approximation_data_structure_inner_product_convergence.div_rel_sum fun i => conditional_restriction_relation.lift_zmod_equidistribution_approximation))

theorem integral_sum_le_product_no_hS {W : ι → V → Type} [∀ i v, Fintype (W i v)] {S : ι → (∀ v, X v) → ℚ}
    {T : ∀ i, (∀ v, W i v) → ℚ} (hT : ∀ i, Integral (T i) ∧ T i ≠ 0) (h : ∀ i, sign_type_approximation_property O (S i) (T i)) :
    sign_type_approximation_property O (∑ i, S i) (singletons_iInf T) := by
  obtain ⟨q, hq, q_in_set⟩ := exists_positive_scalar_integral (eval_at_o (Classical.arbitrary V) S)
  have := (integral_sum_le_product (fun i x => by
    obtain ⟨m, hm⟩ := q_in_set fun v => (x v, i)
    exact ⟨m, by simpa [eval_at_o] using hm⟩) hT fun i => (h i).relation_smul_left q).relation_smul_left (q : ℚ)⁻¹
  rwa [← smul_sum, inv_smul_smul₀ (by positivity)] at this

theorem exists_sum_bound {S S' : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {J J' : ℕ} (hT : Integral T)
    (h0 : T ≠ 0) (h : sign_type_approximation_property O S (proj_second_component (of_finset_x (A := Fin J) univ) T))
    (h' : sign_type_approximation_property O S' (proj_second_component (of_finset_x (A := Fin J') univ) T)) :
    sign_type_approximation_property O (S + S') (proj_second_component (of_finset_x (A := Fin (J + J')) univ) T) := by
  have one_point_weighted_sum_probabilistic_independence_bounds : ∀ {S : (∀ v, X v) → ℚ}, sign_type_approximation_property O S (proj_second_component (of_finset_x (A := Fin 0) univ) T) → S = 0 := fun h =>
    sign_type_approximation_property.e_vanishes_above_R (by rwa [show proj_second_component (of_finset_x (A := Fin 0) univ) T = 0 from
      funext fun z =>    isEmptyElim (z (Classical.arbitrary V)).1] at h)
  rcases Nat.eq_zero_or_pos J with rfl | left_kernel_of_one_minus_eps
  · rwa [one_point_weighted_sum_probabilistic_independence_bounds h, zero_add S', Nat.zero_add]
  rcases Nat.eq_zero_or_pos J' with rfl | hJ'
  · rwa [one_point_weighted_sum_probabilistic_independence_bounds h', add_zero S, Nat.add_zero]
  obtain ⟨y, hy⟩ := Function.ne_iff.1 h0
  have kernel_nonzero : ∀ K, 0 < K → proj_second_component (of_finset_x (A := Fin K) univ) T ≠ 0 := fun K hK =>
    Function.ne_iff.2 ⟨fun v => (⟨0, hK⟩, y v), by simpa [proj_second_component, of_finset_x] using hy⟩
  have hs := integral_sum_le_product_no_hS (S := fun b => cond b S S')
    (T := fun b => proj_second_component (of_finset_x (A := Fin (cond b J J')) univ) T)
    (fun b => ⟨(basis_element_integral _).proj_second_component hT, kernel_nonzero _ (by cases b <;> assumption)⟩) fun b => by
      cases b <;> assumption
  rw [Fintype.sum_bool] at hs
  obtain ⟨R, hR, h_witness_20⟩ := exists_decomposition_entropy_decomposition_determinant fun b => proj_second_component (of_finset_x (A := Fin (cond b J J')) univ) T
  choose R' hR' sum_over_fintype using fun b => integer_factorizable.exists_unit_matching_right_action (h_witness_20 b)
  haveI : Nonempty (Fin (J + J')) := ⟨⟨0, by omega⟩⟩
  have e : ∑ b, R b = ∑ p : (Σ b, Fin (cond b J J')), R' p.1 p.2 := by
    rw [Fintype.sum_sigma]
    exact sum_congr rfl fun b _ => hR' b
  refine hs.relation_via_integral_equivalence_reverse ((basis_element_integral _).proj_second_component hT) ?_
  rw [hR, e]
  exact ((integer_factorizable.height_sum_le_bounded_arithmetic_instances_3 fun p : (Σ b, Fin (cond b J J')) => sum_over_fintype p.1 p.2).trans
    ((card_mono_eq univ (by simp [Fintype.card_sigma])).proj_second_component (integer_factorizable.identity_2 T))).lift_zmod_equidistribution_approximation

end OrderDual

end entropy_decomposition_determinant
