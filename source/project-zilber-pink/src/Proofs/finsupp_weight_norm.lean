module
public import Proofs.proposition_field_indicator

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open Fintype (card)
noncomputable section
variable {D i j lo hi lo' hi' : ℕ} {H : ℕ → ℕ} {P : root_system_parameters → Prop} {a b w : p_adic_condition} {ι : Type}

private lemma sum_map_additive_circuit_complexity_encoding_3 (e e' : root_system_parameters) : step_integral (e + e') = step_integral e + step_integral e' := by
  unfold step_integral; exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
private lemma sum_map_single_circuit_complexity_encoding_3 (i : ℕ) (k : ℤ) : step_integral (Finsupp.single i k) = k := by
  unfold step_integral; exact Finsupp.sum_single_index rfl
private lemma sum_map_finite_support {e : root_system_parameters} (h : ∀ j ∈ e.support, j < i) : step_integral e = ∑ k ∈ range i, e k := by
  unfold step_integral; exact Finsupp.sum_of_support_subset e (fun j hj => mem_range.2 (h j hj)) _ (fun _ _ => rfl)
private lemma nat_abs_sum_formula_circuit_complexity_encoding_3 {e : root_system_parameters} {s : Finset ℕ} (h : e.support ⊆ s) : level_bound e = ∑ k ∈ s, (e k).natAbs := by
  unfold level_bound; exact Finsupp.sum_of_support_subset e h _ (fun _ _ => rfl)
private lemma nat_abs_sum_subadditive_circuit_complexity_encoding_3 (e e' : root_system_parameters) : level_bound (e + e') ≤ level_bound e + level_bound e' := by
  rw [nat_abs_sum_formula_circuit_complexity_encoding_3 Finsupp.support_add, nat_abs_sum_formula_circuit_complexity_encoding_3 (subset_union_left : e.support ⊆ e.support ∪ e'.support),
    nat_abs_sum_formula_circuit_complexity_encoding_3 (subset_union_right : e'.support ⊆ e.support ∪ e'.support), ← sum_add_distrib]
  exact sum_le_sum fun k _ => by simp only [Finsupp.add_apply]; exact Int.natAbs_add_le _ _
private lemma nat_abs_sum_single_circuit_complexity_encoding_3 (i : ℕ) (k : ℤ) : level_bound (Finsupp.single i k) = k.natAbs := by
  unfold level_bound; exact Finsupp.sum_single_index rfl
private lemma natabs_le_bound (e : root_system_parameters) (k : ℕ) : (e k).natAbs ≤ level_bound e := by
  rw [nat_abs_sum_formula_circuit_complexity_encoding_3 (subset_insert k e.support)]
  exact single_le_sum (f := fun j => (e j).natAbs) (fun _ _ => Nat.zero_le _) (mem_insert_self k _)

private lemma int_cast_as_single_zero (z : ℤ) : (z : p_adic_condition) = AddMonoidAlgebra.single 0 z := by rfl

private def wt (D : ℕ) (e : root_system_parameters) : ℝ := 2 ^ ((level_bound e : ℝ) / D)
private lemma weight_at_least_one_circuit_complexity_encoding (D : ℕ) (e : root_system_parameters) : 1 ≤ wt D e := Real.one_le_rpow one_le_two (by positivity)
private lemma with_top_int_add_le_add (D : ℕ) (e e' : root_system_parameters) : wt D (e + e') ≤ wt D e * wt D e' := by
  unfold wt
  rw [← Real.rpow_add two_pos, ← add_div]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  exact_mod_cast nat_abs_sum_subadditive_circuit_complexity_encoding_3 e e'
private lemma weighted_norm_expansion {s : Finset root_system_parameters} (h : w.coeff.support ⊆ s) :
    p_adic_norm_formula D w = ∑ e ∈ s, |(w.coeff e : ℝ)| * wt D e := by
  unfold p_adic_norm_formula; exact Finsupp.sum_of_support_subset _ h _ (fun _ _ => by simp)
private lemma weighted_norm_single (e : root_system_parameters) (z : ℤ) : p_adic_norm_formula D (AddMonoidAlgebra.single e z) = |(z : ℝ)| * wt D e := by
  unfold p_adic_norm_formula; rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]; rfl
private lemma single_term_le_weighted_norm (e : root_system_parameters) : |(w.coeff e : ℝ)| * wt D e ≤ p_adic_norm_formula D w := by
  rw [weighted_norm_expansion (subset_insert e _)]
  exact single_le_sum (f := fun e => |(w.coeff e : ℝ)| * wt D e)
    (fun e _ => mul_nonneg (abs_nonneg _) (zero_le_one.trans (weight_at_least_one_circuit_complexity_encoding D e))) (mem_insert_self e _)
private lemma coeff_abs_sum_le_weighted_norm : ∑ e ∈ w.coeff.support, |(w.coeff e : ℝ)| ≤ p_adic_norm_formula D w := by
  rw [weighted_norm_expansion subset_rfl]
  exact sum_le_sum fun e _ => le_mul_of_one_le_right (abs_nonneg _) (weight_at_least_one_circuit_complexity_encoding D e)

lemma norm_nonneg_normed_cone_structure_3 (D w) : 0 ≤ p_adic_norm_formula D w := by
  rw [weighted_norm_expansion subset_rfl]; exact sum_nonneg fun e _ => mul_nonneg (abs_nonneg _) (zero_le_one.trans (weight_at_least_one_circuit_complexity_encoding D e))
@[simp] lemma norm_zero_normed_cone_structure_3 : p_adic_norm_formula D 0 = 0 := by simp [p_adic_norm_formula]
@[simp] lemma weighted_norm_one : p_adic_norm_formula D 1 = 1 := by rw [AddMonoidAlgebra.one_def, weighted_norm_single]; simp [wt, level_bound]
@[simp] lemma weighted_norm_neg : p_adic_norm_formula D (-w) = p_adic_norm_formula D w := by
  unfold p_adic_norm_formula; rw [AddMonoidAlgebra.coeff_neg, Finsupp.sum_neg_index (by simp)]; simp
lemma coeff_sum_add_bound : p_adic_norm_formula D (a + b) ≤ p_adic_norm_formula D a + p_adic_norm_formula D b := by
  rw [weighted_norm_expansion (w := a + b) (s := a.coeff.support ∪ b.coeff.support) Finsupp.support_add,
    weighted_norm_expansion (w := a) (s := a.coeff.support ∪ b.coeff.support) subset_union_left,
    weighted_norm_expansion (w := b) (s := a.coeff.support ∪ b.coeff.support) subset_union_right, ← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Int.cast_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (zero_le_one.trans (weight_at_least_one_circuit_complexity_encoding D e))
lemma norm_finset_sum_le_circuit_complexity_encoding (s : Finset ι) (f : ι → p_adic_condition) : p_adic_norm_formula D (∑ i ∈ s, f i) ≤ ∑ i ∈ s, p_adic_norm_formula D (f i) := by
  exact Finset.le_sum_of_subadditive (p_adic_norm_formula D) norm_zero_normed_cone_structure_3.le (fun _ _ => coeff_sum_add_bound) s f
lemma norm_mul_le_circuit_complexity_encoding : p_adic_norm_formula D (a * b) ≤ p_adic_norm_formula D a * p_adic_norm_formula D b := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single a, ← AddMonoidAlgebra.sum_coeff_single b]
  rw [Finsupp.sum, Finsupp.sum, sum_mul_sum]
  refine (norm_finset_sum_le_circuit_complexity_encoding _ _).trans ?_
  rw [weighted_norm_expansion (w := a) subset_rfl, weighted_norm_expansion (w := b) subset_rfl, sum_mul_sum]
  refine sum_le_sum fun e _ => (norm_finset_sum_le_circuit_complexity_encoding _ _).trans (sum_le_sum fun e' _ => ?_)
  rw [AddMonoidAlgebra.single_mul_single, weighted_norm_single, Int.cast_mul, abs_mul]
  calc |(a.coeff e : ℝ)| * |(b.coeff e' : ℝ)| * wt D (e + e')
      ≤ |(a.coeff e : ℝ)| * |(b.coeff e' : ℝ)| * (wt D e * wt D e') :=
        mul_le_mul_of_nonneg_left (with_top_int_add_le_add D e e') (by positivity)
    _ = _ := by ring
lemma norm_finset_prod_le_circuit_complexity_encoding (s : Finset ι) (f : ι → p_adic_condition) : p_adic_norm_formula D (∏ i ∈ s, f i) ≤ ∏ i ∈ s, p_adic_norm_formula D (f i) := by
  refine Finset.prod_hom_rel (r := fun x y => p_adic_norm_formula D x ≤ y) weighted_norm_one.le (fun k x y h => ?_)
  exact norm_mul_le_circuit_complexity_encoding.trans (mul_le_mul_of_nonneg_left h (norm_nonneg_normed_cone_structure_3 _ _))
lemma is_sign_type_value.ball_bounds (h : is_sign_type_value w) : p_adic_norm_formula D w ≤ 1 := by obtain ⟨s, rfl⟩ := h; cases s <;> simp
lemma unit_norm_leq_one (p : Prop) : p_adic_norm_formula D (lift_equiv p) ≤ 1 := (is_sign_type_value.lift_equiv p).ball_bounds
lemma norm_mono_le_two {p : SignType × ℤ} (h : |p.2| ≤ D) : p_adic_norm_formula D (mono i p) ≤ 2 := by
  unfold mono
  rw [weighted_norm_single]
  have h1 : |((p.1 : ℤ) : ℝ)| ≤ 1 := by cases p.1 <;> simp
  have h3 : (p.2.natAbs : ℝ) ≤ D := by
    have : (p.2.natAbs : ℤ) ≤ D := by rw [Int.natCast_natAbs]; exact h
    exact_mod_cast this
  have h2 : wt D (Finsupp.single i p.2) ≤ 2 := by
    unfold wt; rw [nat_abs_sum_single_circuit_complexity_encoding_3]
    calc (2 : ℝ) ^ ((p.2.natAbs : ℝ) / D) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (div_le_one_of_le₀ h3 (Nat.cast_nonneg _))
      _ = 2 := Real.rpow_one 2
  calc _ ≤ 1 * 2 := mul_le_mul h1 h2 (zero_le_one.trans (weight_at_least_one_circuit_complexity_encoding _ _)) zero_le_one
    _ = 2 := one_mul 2
lemma norm_of_exponent_eq_pow (e : root_system_parameters) : p_adic_norm_formula D (single_element_monomial e) = 2 ^ ((level_bound e : ℝ) / D) := by unfold single_element_monomial; rw [weighted_norm_single]; simp [wt]
lemma coeff_bound_via_house {c : ℕ} (h : p_adic_norm_formula D w ≤ 2 ^ c) (e : root_system_parameters) : |w.coeff e| ≤ 2 ^ c := by
  have h2 : |(w.coeff e : ℝ)| ≤ 2 ^ c :=
    (le_mul_of_one_le_right (abs_nonneg _) (weight_at_least_one_circuit_complexity_encoding D e)).trans ((single_term_le_weighted_norm e).trans h)
  exact_mod_cast h2
lemma s_limit_upper_bound {c : ℕ} (hD : 0 < D) (h : p_adic_norm_formula D w ≤ 2 ^ c) {e : root_system_parameters} (he : e ∈ w.coeff.support) : level_bound e ≤ D * c := by
  have h1 : (1 : ℝ) ≤ |(w.coeff e : ℝ)| := by exact_mod_cast Int.one_le_abs (Finsupp.mem_support_iff.1 he)
  have h2 : wt D e ≤ 2 ^ c :=
    (le_mul_of_one_le_left (zero_le_one.trans (weight_at_least_one_circuit_complexity_encoding D e)) h1).trans ((single_term_le_weighted_norm e).trans h)
  unfold wt at h2
  rw [← Real.rpow_natCast, Real.rpow_le_rpow_left_iff one_lt_two, div_le_iff₀ (by exact_mod_cast hD)] at h2
  exact_mod_cast (show (level_bound e : ℝ) ≤ (D : ℝ) * c by linarith)

private lemma support_in_interval_single {e : root_system_parameters} (z : ℤ) (h : ∀ j ∈ e.support, lo ≤ j ∧ j < hi) :
    central_idempotent_structure lo hi (AddMonoidAlgebra.single e z) := by
  intro e' coroot_commutes_with_other_e
  rw [AddMonoidAlgebra.coeff_single] at coroot_commutes_with_other_e
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset coroot_commutes_with_other_e)]
  exact h
lemma central_idempotent_structure.mono (h : central_idempotent_structure lo hi w) (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : central_idempotent_structure lo' hi' w := by
  exact fun e he j hj => ⟨h1.trans (h e he j hj).1, (h e he j hj).2.trans_le h2⟩
lemma central_idempotent_structure.integrable_zero_2 : central_idempotent_structure lo hi 0 := by intro e he; simp at he
lemma central_idempotent_structure.val_int_int_cast (z : ℤ) : central_idempotent_structure lo hi (z : p_adic_condition) := by rw [int_cast_as_single_zero]; exact support_in_interval_single z (by simp)
lemma is_sign_type_value.term_soudpy (h : is_sign_type_value w) : central_idempotent_structure lo hi w := by obtain ⟨s, rfl⟩ := h; rw [← SignType.intCast_cast]; exact central_idempotent_structure.val_int_int_cast _
lemma central_idempotent_structure.add (h : central_idempotent_structure lo hi a) (h' : central_idempotent_structure lo hi b) : central_idempotent_structure lo hi (a + b) := by
  intro e he
  rcases Finset.mem_union.1 (Finsupp.support_add he) with h1 | h1
  exacts [h e h1, h' e h1]
lemma central_idempotent_structure.mul (h : central_idempotent_structure lo hi a) (h' : central_idempotent_structure lo hi b) : central_idempotent_structure lo hi (a * b) := by
  intro e he j hj
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.1 (AddMonoidAlgebra.support_coeff_mul_subset a b he)
  rcases Finset.mem_union.1 (Finsupp.support_add hj) with h1 | h1
  exacts [h x hx j h1, h' y hy j h1]
lemma central_idempotent_structure.height_sum_le_bounded_arithmetic_instances_3 {s : Finset ι} {f : ι → p_adic_condition} (h : ∀ i ∈ s, central_idempotent_structure lo hi (f i)) : central_idempotent_structure lo hi (∑ i ∈ s, f i) := by
  exact Finset.sum_induction f (central_idempotent_structure lo hi) (fun _ _ => central_idempotent_structure.add) central_idempotent_structure.integrable_zero_2 h
lemma central_idempotent_structure.height_prod_le {s : Finset ι} {f : ι → p_adic_condition} (h : ∀ i ∈ s, central_idempotent_structure lo hi (f i)) : central_idempotent_structure lo hi (∏ i ∈ s, f i) := by
  exact Finset.prod_induction f (central_idempotent_structure lo hi) (fun _ _ => central_idempotent_structure.mul) (by simpa using central_idempotent_structure.val_int_int_cast (lo := lo) (hi := hi) 1) h
lemma mono_is_bounded (p : SignType × ℤ) (h1 : lo ≤ i) (h2 : i < hi) : central_idempotent_structure lo hi (mono i p) := by
  unfold mono; exact support_in_interval_single _ fun j hj => by rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hj)]; exact ⟨h1, h2⟩
lemma basis_element_in_band {e : root_system_parameters} (h : ∀ j ∈ e.support, lo ≤ j ∧ j < hi) : central_idempotent_structure lo hi (single_element_monomial e) := support_in_interval_single 1 h

private lemma weighted_sum_coeff_expansion :
    eval_predicate P w = ∑ e ∈ w.coeff.support, if P e then w.coeff e * (2 : ℚ) ^ (-step_integral e) else 0 := rfl
lemma evaluation_additive_circuit_complexity_encoding : eval_predicate P (a + b) = eval_predicate P a + eval_predicate P b := by
  unfold eval_predicate; rw [AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun e x y => by split_ifs <;> push_cast <;> ring)
lemma evaluation_finite_sum_circuit_complexity_encoding (s : Finset ι) (f : ι → p_adic_condition) : eval_predicate P (∑ i ∈ s, f i) = ∑ i ∈ s, eval_predicate P (f i) := by
  exact map_sum (AddMonoidHom.mk' (eval_predicate P) fun _ _ => evaluation_additive_circuit_complexity_encoding) f s
lemma evaluation_int_mul (z : ℤ) : eval_predicate P ((z : p_adic_condition) * w) = z * eval_predicate P w := by
  have := map_zsmul (AddMonoidHom.mk' (eval_predicate P) fun _ _ => evaluation_additive_circuit_complexity_encoding) z w
  simpa [zsmul_eq_mul] using this
lemma evaluation_single (e : root_system_parameters) (z : ℤ) :
    eval_predicate P (AddMonoidAlgebra.single e z) = if P e then z * (2 : ℚ) ^ (-step_integral e) else 0 := by
  unfold eval_predicate; rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
private lemma evaluation_mul_helper (hP : ∀ e, ∀ e' ∈ b.coeff.support, (P (e + e') ↔ P e)) :
    eval_predicate P (a * b) = eval_predicate P a * ev b := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single a, ← AddMonoidAlgebra.sum_coeff_single b]
  conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single a, ← AddMonoidAlgebra.sum_coeff_single b]
  simp only [Finsupp.sum, sum_mul_sum, AddMonoidAlgebra.single_mul_single, evaluation_finite_sum_circuit_complexity_encoding, evaluation_single, ev, ↓reduceIte]
  refine sum_congr rfl fun e _ => sum_congr rfl fun e' coroot_commutes_with_other_e => ?_
  rw [hP e e' coroot_commutes_with_other_e, sum_map_additive_circuit_complexity_encoding_3, neg_add, zpow_add₀ two_ne_zero]
  split_ifs <;> push_cast <;> ring
lemma mul_maps_to_mul : ev (a * b) = ev a * ev b := evaluation_mul_helper (P := fun _ => True) fun _ _ _ => Iff.rfl
lemma evaluation_mono (p : SignType × ℤ) : ev (mono i p) = (p.1 : ℤ) * (2 : ℚ) ^ (-p.2) := by
  unfold ev mono; rw [evaluation_single, sum_map_single_circuit_complexity_encoding_3, ite_eq_left trivial]
lemma evaluation_int_cast (z : ℤ) : ev (z : p_adic_condition) = z := by rw [int_cast_as_single_zero]; unfold ev; rw [evaluation_single]; simp [step_integral]
lemma evaluation_mul_single_support (hP : ∀ e h, P (e + Finsupp.single i h) ↔ P e) (hb : central_idempotent_structure i (i + 1) b) :
    eval_predicate P (a * b) = eval_predicate P a * ev b := by
  refine evaluation_mul_helper fun e e' coroot_commutes_with_other_e => ?_
  have hs : e'.support ⊆ {i} := fun j hj => by
    have := hb e' coroot_commutes_with_other_e j hj; rw [Finset.mem_singleton]; omega
  rw [Finsupp.support_subset_singleton.1 hs]
  exact hP e _
lemma condition_shift_single (h : j ≤ i) (e : root_system_parameters) (k : ℤ) : partial_sum_bound_circuit_complexity_encoding H j (e + Finsupp.single i k) ↔ partial_sum_bound_circuit_complexity_encoding H j e := by
  have key : ∀ j' < j, ∑ m ∈ range (j' + 1), (e + Finsupp.single i k) m = ∑ m ∈ range (j' + 1), e m := by
    intro j' hj'
    refine sum_congr rfl fun m hm => ?_
    rw [mem_range] at hm
    rw [Finsupp.add_apply, Finsupp.single_apply, ite_eq_right (by omega), add_zero]
  unfold partial_sum_bound_circuit_complexity_encoding
  exact forall₂_congr fun j' hj' => by rw [key j' hj']
private lemma condition_succ_char (h : central_idempotent_structure 0 (i + 1) w) {e : root_system_parameters} (he : e ∈ w.coeff.support) :
    partial_sum_bound_circuit_complexity_encoding H (i + 1) e ↔ partial_sum_bound_circuit_complexity_encoding H i e ∧ 0 < step_integral e ∧ step_integral e ≤ H i := by
  have ht := sum_map_finite_support (i := i + 1) fun j hj => (h e he j hj).2
  unfold partial_sum_bound_circuit_complexity_encoding
  rw [Nat.forall_lt_succ_right, ht]
private lemma condition_bound_at_pred (hi : 1 ≤ i) (h : central_idempotent_structure 0 i w) {e : root_system_parameters} (he : e ∈ w.coeff.support)
    (hw : partial_sum_bound_circuit_complexity_encoding H i e) : 0 < step_integral e ∧ step_integral e ≤ H (i - 1) := by
  obtain ⟨l, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
  simpa using ((condition_succ_char (H := H) h he).1 hw).2

private lemma evaluation_congr_support {Q : root_system_parameters → Prop} (h : ∀ e ∈ w.coeff.support, (P e ↔ Q e)) : eval_predicate P w = eval_predicate Q w := by
  rw [weighted_sum_coeff_expansion, weighted_sum_coeff_expansion]
  exact sum_congr rfl fun e he => by simp only [h e he]
private lemma count_split_by_predicate (Q : root_system_parameters → Prop) :
    eval_predicate P w = eval_predicate (fun e => P e ∧ Q e) w + eval_predicate (fun e => P e ∧ ¬ Q e) w := by
  simp only [weighted_sum_coeff_expansion, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases hp : P e <;> by_cases hq : Q e <;> simp [hp, hq]
private lemma count_bounded_by_degree {k : ℤ} (h : ∀ e ∈ w.coeff.support, P e → step_integral e ≤ k) : dyadic_rational (-k) (eval_predicate P w) := by
  refine ⟨∑ e ∈ w.coeff.support, if P e then w.coeff e * 2 ^ (k - step_integral e).toNat else 0, ?_⟩
  rw [weighted_sum_coeff_expansion, Int.cast_sum, mul_sum]
  refine sum_congr rfl fun e he => ?_
  split_ifs with hp
  · have h1 := h e he hp
    push_cast
    rw [show ((2 : ℚ) ^ (k - step_integral e).toNat) = (2 : ℚ) ^ (k - step_integral e) by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]]
    rw [mul_left_comm, ← zpow_add₀ two_ne_zero, show -k + (k - step_integral e) = -step_integral e by ring]
  · simp
private lemma abs_count_bounded_by_valuation {k : ℕ} (h : ∀ e ∈ w.coeff.support, P e → (k : ℤ) ≤ step_integral e) :
    (|eval_predicate P w| : ℝ) ≤ p_adic_norm_formula D w / 2 ^ k := by
  have h1 : |eval_predicate P w| ≤ (∑ e ∈ w.coeff.support, |(w.coeff e : ℚ)|) / 2 ^ k := by
    rw [weighted_sum_coeff_expansion, sum_div]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e he => ?_)
    split_ifs with hp
    · rw [abs_mul, abs_of_pos (zpow_pos two_pos (-step_integral e) : (0 : ℚ) < 2 ^ (-step_integral e)), div_eq_mul_inv, ← zpow_natCast, ← zpow_neg]
      refine mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ one_le_two ?_) (abs_nonneg _)
      have := h e he hp; omega
    · rw [abs_zero]; positivity
  have h2 := (Rat.cast_le (K := ℝ)).2 h1
  push_cast at h2 ⊢
  exact h2.trans (div_le_div_of_nonneg_right coeff_abs_sum_le_weighted_norm (by positivity))

lemma abs_partial_sum_bounded (hi : 1 ≤ i) (h : central_idempotent_structure 0 i w) : (|phi_from_scaled H i w| : ℝ) ≤ p_adic_norm_formula D w := by
  have := abs_count_bounded_by_valuation (D := D) (P := partial_sum_bound_circuit_complexity_encoding H i) (w := w) (k := 0) fun e he hw => (condition_bound_at_pred hi h he hw).1.le
  unfold phi_from_scaled
  simpa using this
lemma partial_sum_valuation_bound (hi : 1 ≤ i) (h : central_idempotent_structure 0 i w) : dyadic_rational (-(H (i - 1) : ℤ)) (phi_from_scaled H i w) := by
  exact count_bounded_by_degree fun e he hw => (condition_bound_at_pred hi h he hw).2
lemma partial_sum_stabilizes (hi : 1 ≤ i) (h : central_idempotent_structure 0 i w) (hH : H (i - 1) ≤ H i) : phi_from_scaled H (i + 1) w = phi_from_scaled H i w := by
  unfold phi_from_scaled
  refine evaluation_congr_support fun e he => ?_
  rw [condition_succ_char (h.mono le_rfl (Nat.le_succ i)) he]
  constructor
  · exact fun h' => h'.1
  · intro hw
    have := condition_bound_at_pred hi h he hw
    exact ⟨hw, this.1, this.2.trans (by exact_mod_cast hH)⟩
lemma partial_sum_single_term (h : 0 < H 0) (z : ℤ) :
    phi_from_scaled H 1 (single_element_monomial (Finsupp.single 0 (H 0)) * (z : p_adic_condition)) = z / 2 ^ H 0 := by
  unfold phi_from_scaled single_element_monomial
  rw [mul_comm, evaluation_int_mul, evaluation_single, sum_map_single_circuit_complexity_encoding_3, ite_eq_left ?_]
  · simp [zpow_neg, div_eq_mul_inv]
  · intro j hj
    obtain rfl : j = 0 := by omega
    simp [h]

lemma approx_mod_integer.identity_2 {ε : ℚ} (h : 0 ≤ ε) (a : ℚ) : approx_mod_integer ε a a := ⟨0, by simpa using h⟩
lemma approx_mod_integer.trans {ε ε' a b c : ℚ} (h : approx_mod_integer ε a b) (h' : approx_mod_integer ε' b c) : approx_mod_integer (ε + ε') a c := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨z', hz'⟩ := h'
  refine ⟨z + z', ?_⟩
  have := abs_add_le (a - b - z) (b - c - z')
  push_cast
  rw [show a - c - ((z : ℚ) + z') = (a - b - z) + (b - c - z') by ring]
  linarith
lemma approx_mod_integer.mono {ε ε' a b : ℚ} (h : approx_mod_integer ε a b) (h' : ε ≤ ε') : approx_mod_integer ε' a b := by
  obtain ⟨z, hz⟩ := h; exact ⟨z, hz.trans h'⟩
lemma approx_mod_integer.approx_add_shift {ε a b : ℚ} (h : approx_mod_integer ε a b) (c : ℚ) : approx_mod_integer ε (a + c) (b + c) := by
  obtain ⟨z, hz⟩ := h; exact ⟨z, by rwa [show a + c - (b + c) - (z : ℚ) = a - b - z by ring]⟩

theorem trunc {c s : ℕ} (h : central_idempotent_structure 0 (i + 1) w) (hn : p_adic_norm_formula D w ≤ 2 ^ c) (hH : c + s ≤ H i) :
    approx_mod_integer (1 / 2 ^ s) (phi_from_scaled H i w) (phi_from_scaled H (i + 1) w) := by
  have e1 := count_split_by_predicate (P := partial_sum_bound_circuit_complexity_encoding H i) (w := w) (fun e => step_integral e ≤ 0)
  have e2 := count_split_by_predicate (P := fun e => partial_sum_bound_circuit_complexity_encoding H i e ∧ ¬ step_integral e ≤ 0) (w := w) (fun e => step_integral e ≤ H i)
  have g_inverse_lipschitz : eval_predicate (fun e => (partial_sum_bound_circuit_complexity_encoding H i e ∧ ¬ step_integral e ≤ 0) ∧ step_integral e ≤ H i) w = phi_from_scaled H (i + 1) w := by
    unfold phi_from_scaled
    refine evaluation_congr_support fun e he => ?_
    rw [condition_succ_char h he, not_le]
    tauto
  obtain ⟨z, hz⟩ := count_bounded_by_degree (P := fun e => partial_sum_bound_circuit_complexity_encoding H i e ∧ step_integral e ≤ 0) (w := w) (k := 0) fun e _ he => he.2
  rw [neg_zero, zpow_zero, one_mul] at hz
  have hr := abs_count_bounded_by_valuation (D := D) (P := fun e => (partial_sum_bound_circuit_complexity_encoding H i e ∧ ¬ step_integral e ≤ 0) ∧ ¬ step_integral e ≤ H i) (w := w)
    (k := c + s) fun e _ he => by have := he.2; push_cast; omega
  refine ⟨z, ?_⟩
  have key : phi_from_scaled H i w - phi_from_scaled H (i + 1) w - z =
      eval_predicate (fun e => (partial_sum_bound_circuit_complexity_encoding H i e ∧ ¬ step_integral e ≤ 0) ∧ ¬ step_integral e ≤ H i) w := by
    rw [show phi_from_scaled H i w = eval_predicate (partial_sum_bound_circuit_complexity_encoding H i) w from rfl, e1, e2, g_inverse_lipschitz, hz]; ring
  rw [key]
  have h3 : (|eval_predicate (fun e => (partial_sum_bound_circuit_complexity_encoding H i e ∧ ¬ step_integral e ≤ 0) ∧ ¬ step_integral e ≤ H i) w| : ℝ) ≤ ((1 / 2 ^ s : ℚ) : ℝ) := by
    refine hr.trans ?_
    rw [div_le_iff₀ (by positivity)]
    push_cast
    calc p_adic_norm_formula D w ≤ 2 ^ c := hn
      _ = 1 / 2 ^ s * 2 ^ (c + s) := by rw [pow_add]; field_simp
  exact_mod_cast h3

lemma equiv_modulo_i.identity_2 (w : p_adic_condition) : equiv_modulo_i i w w := fun _ _ _ => rfl
lemma equiv_modulo_i.mul {a' b' : p_adic_condition} (h : equiv_modulo_i i a' a) (h' : equiv_modulo_i i b' b) : equiv_modulo_i i (a' * b') (a * b) := by
  intro P hP L
  calc eval_predicate P (L * (a' * b')) = eval_predicate P ((L * b') * a') := by congr 1; ring
    _ = eval_predicate P ((L * b') * a) := h P hP _
    _ = eval_predicate P ((L * a) * b') := by congr 1; ring
    _ = eval_predicate P ((L * a) * b) := h' P hP _
    _ = eval_predicate P (L * (a * b)) := by congr 1; ring
lemma equiv_modulo_i.height_sum_le_bounded_arithmetic_instances_3 {s : Finset ι} {f f' : ι → p_adic_condition} (h : ∀ k ∈ s, equiv_modulo_i i (f' k) (f k)) :
    equiv_modulo_i i (∑ k ∈ s, f' k) (∑ k ∈ s, f k) := by
  intro P hP L
  rw [mul_sum, mul_sum, evaluation_finite_sum_circuit_complexity_encoding, evaluation_finite_sum_circuit_complexity_encoding]
  exact sum_congr rfl fun k hk => h k hk P hP L
lemma equiv_modulo_i.height_prod_le {s : Finset ι} {f f' : ι → p_adic_condition} (h : ∀ k ∈ s, equiv_modulo_i i (f' k) (f k)) :
    equiv_modulo_i i (∏ k ∈ s, f' k) (∏ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact equiv_modulo_i.identity_2 1
  | @insert k s hk ih =>
    rw [prod_insert hk, prod_insert hk]
    exact (h k (mem_insert_self k s)).mul (ih fun k' hk' => h k' (mem_insert_of_mem hk'))
lemma equiv_modulo_i.phi_from_scaled {a' : p_adic_condition} (h : equiv_modulo_i i a' a) (L : p_adic_condition) : phi_from_scaled H i (L * a') = phi_from_scaled H i (L * a) := by
  exact h (partial_sum_bound_circuit_complexity_encoding H i) (fun e k => condition_shift_single le_rfl e k) L
private lemma binary_representation_exists : ∀ {c n : ℕ}, n < 2 ^ c → ∃ b : Fin c → SignType, (n : ℤ) = ∑ k, (b k : ℤ) * 2 ^ k.1 := by
  intro c
  induction c with
  | zero => intro n hn; exact ⟨Fin.elim0, by simp at hn; simp [hn]⟩
  | succ c ih =>
    intro n hn
    obtain ⟨b, hb⟩ := ih (n := n / 2) (by rw [pow_succ] at hn; omega)
    refine ⟨Fin.cons (α := fun _ => SignType) (if n % 2 = 1 then 1 else 0) b, ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, pow_zero, mul_one, pow_succ]
    have : ∑ k : Fin c, (b k : ℤ) * (2 ^ k.1 * 2) = 2 * ∑ k : Fin c, (b k : ℤ) * 2 ^ k.1 := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    rw [this, ← hb]
    split_ifs with h2 <;> simp only [SignType.coe_one, SignType.coe_zero] <;> omega
lemma dirichlet_data_nonempty {c : ℕ} {z : ℤ} (h : |z| ≤ 2 ^ c) :
    ∃ b : Fin (c + 1) → SignType, z = ∑ k, (b k : ℤ) * 2 ^ k.1 := by
  obtain ⟨b, hb⟩ := binary_representation_exists (c := c + 1) (n := z.natAbs) (by
    have h1 : (z.natAbs : ℤ) ≤ 2 ^ c := by rw [Int.natCast_natAbs]; exact h
    have h2 : z.natAbs ≤ 2 ^ c := by exact_mod_cast h1
    exact lt_of_le_of_lt h2 (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self c)))
  rcases le_or_gt 0 z with hz | hz
  · exact ⟨b, by rw [← hb, Int.natCast_natAbs, abs_of_nonneg hz]⟩
  · refine ⟨fun k => -b k, ?_⟩
    simp only [SignType.coe_neg, neg_mul, sum_neg_distrib, ← hb]
    rw [Int.natCast_natAbs, abs_of_neg hz, neg_neg]
def shifted_finsupp_encoding {R : Type} [Fintype R] (v : R → ℕ) (d : ℕ) (n : R → ℕ) : root_system_parameters := ∑ k, Finsupp.single (v k) ((n k : ℤ) - d)
section shifted_finsupp_encoding
variable {R : Type} [Fintype R] {v : R → ℕ} {d : ℕ}
private lemma eval_at_injective_image (boolean_component_weight : v.Injective) (n : R → ℕ) (r : R) : shifted_finsupp_encoding v d n (v r) = (n r : ℤ) - d := by
  simp [shifted_finsupp_encoding, Finsupp.single_apply, boolean_component_weight.eq_iff]
private lemma eval_outside_range_is_zero (n : R → ℕ) (hj : j ∉ Set.range v) : shifted_finsupp_encoding v d n j = 0 := by
  simp only [Set.mem_range, not_exists] at hj
  simp [shifted_finsupp_encoding, hj]
private lemma eval_map_injective_circuit_complexity_encoding (boolean_component_weight : v.Injective) {N : ℕ} :
    Function.Injective fun n : R → Fin N => shifted_finsupp_encoding v d fun r => n r := by
  intro n n' hnn
  funext r
  have := congrArg (fun e : root_system_parameters => e (v r)) hnn
  simp only [eval_at_injective_image boolean_component_weight] at this
  exact Fin.ext (by omega)
private lemma surjective_onto_bounded_elementary (boolean_component_weight : v.Injective) {e : root_system_parameters} (hl : level_bound e ≤ d) (he : ∀ j ∈ e.support, j ∈ Set.range v) :
    ∃ n : R → Fin (2 * d + 1), (shifted_finsupp_encoding v d fun r => n r) = e := by
  refine ⟨fun r => ⟨(e (v r) + d).toNat, ?_⟩, ?_⟩
  · have := natabs_le_bound e (v r); omega
  · ext j
    by_cases hj : j ∈ Set.range v
    · obtain ⟨r, rfl⟩ := hj
      rw [eval_at_injective_image boolean_component_weight]
      have := natabs_le_bound e (v r)
      dsimp only
      omega
    · rw [eval_outside_range_is_zero _ hj]
      by_contra kernel_nonzero
      exact hj (he j (Finsupp.mem_support_iff.2 (Ne.symm kernel_nonzero)))
end shifted_finsupp_encoding

private lemma mono_sign_power_membership (s : SignType) (k : ℕ) : equiv_modulo_i i (mono i (s, -(k : ℤ))) (((s : ℤ) * 2 ^ k : ℤ) : p_adic_condition) := by
  intro P hP L
  rw [evaluation_mul_single_support hP (mono_is_bounded _ le_rfl (Nat.lt_succ_self i)), evaluation_mul_single_support hP (central_idempotent_structure.val_int_int_cast _), evaluation_mono,
    evaluation_int_cast]
  push_cast [neg_neg, zpow_natCast]
  ring

theorem scaled_convolution_partition_identity {R : Type} [Fintype R] {v : R → ℕ} (boolean_component_weight : v.Injective) {c : ℕ} (hD : 0 < D) (h : p_adic_norm_formula D w ≤ 2 ^ c)
    (hw : ∀ e ∈ w.coeff.support, ∀ j ∈ e.support, j ∈ Set.range v) :
    ∃ b : (R → Fin (2 * (D * c) + 1)) → Fin (c + 1) → SignType,
      equiv_modulo_i i (∑ n, ∑ k, single_element_monomial (shifted_finsupp_encoding v (D * c) fun r => n r) * mono i (b n k, -(k.1 : ℤ))) w := by
  have hb : ∀ n : R → Fin (2 * (D * c) + 1), ∃ b : Fin (c + 1) → SignType,
      w.coeff (shifted_finsupp_encoding v (D * c) fun r => n r) = ∑ k, (b k : ℤ) * 2 ^ k.1 := fun n => dirichlet_data_nonempty (coeff_bound_via_house h _)
  choose b hb using hb
  refine ⟨b, ?_⟩
  have hsub : w.coeff.support ⊆
      Finset.univ.image (fun n : R → Fin (2 * (D * c) + 1) => (shifted_finsupp_encoding v (D * c) fun r => n r)) := by
    intro e he
    obtain ⟨n, hn⟩ := surjective_onto_bounded_elementary boolean_component_weight (d := D * c) (s_limit_upper_bound hD h he) (hw e he)
    exact mem_image.2 ⟨n, mem_univ _, hn⟩
  have h1 : ∀ n : R → Fin (2 * (D * c) + 1), ∑ k, single_element_monomial (shifted_finsupp_encoding v (D * c) fun r => n r) * (((b n k : ℤ) * 2 ^ k.1 : ℤ) : p_adic_condition)
      = AddMonoidAlgebra.single (shifted_finsupp_encoding v (D * c) fun r => n r) (w.coeff (shifted_finsupp_encoding v (D * c) fun r => n r)) := by
    intro n
    rw [← mul_sum, ← Int.cast_sum, ← hb n, int_cast_as_single_zero, single_element_monomial, AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
  have hw' : w = ∑ n : R → Fin (2 * (D * c) + 1), ∑ k, single_element_monomial (shifted_finsupp_encoding v (D * c) fun r => n r) * (((b n k : ℤ) * 2 ^ k.1 : ℤ) : p_adic_condition) := by
    simp only [h1]
    calc w = w.coeff.sum AddMonoidAlgebra.single := (AddMonoidAlgebra.sum_coeff_single w).symm
      _ = ∑ e ∈ Finset.univ.image (fun n : R → Fin (2 * (D * c) + 1) => (shifted_finsupp_encoding v (D * c) fun r => n r)),
            AddMonoidAlgebra.single e (w.coeff e) :=
          Finsupp.sum_of_support_subset _ hsub _ (fun _ _ => by simp)
      _ = _ := sum_image fun n _ n' _ hnn => eval_map_injective_circuit_complexity_encoding boolean_component_weight hnn
  conv_rhs => rw [hw']
  exact equiv_modulo_i.height_sum_le_bounded_arithmetic_instances_3 fun n _ => equiv_modulo_i.height_sum_le_bounded_arithmetic_instances_3 fun k _ => (equiv_modulo_i.identity_2 _).mul (mono_sign_power_membership _ _)

end
end entropy_decomposition_determinant.circuit_complexity_encoding
