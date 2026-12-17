module

public import Proofs.proposition_field_indicator

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open Fintype (card)
noncomputable section
variable {D i j lo hi lo' hi' : ℕ} {H : ℕ → ℕ} {P : search_witness → Prop} {a b w : main_structure_valuation_derivation_bounds_2} {ι : Type}

private lemma sum_map_additive_circuit_complexity_encoding_2 (e e' : search_witness) : step_integral (e + e') = step_integral e + step_integral e' :=
  Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
private lemma sum_map_single_circuit_complexity_encoding_2 (i : ℕ) (k : ℤ) : step_integral (Finsupp.single i k) = k := Finsupp.sum_single_index rfl
private lemma sum_map_zero_x : step_integral 0 = 0 := rfl
private lemma sum_map_finite_range {e : search_witness} (h : ∀ j ∈ e.support, j < i) : step_integral e = ∑ k ∈ range i, e k :=
  Finsupp.sum_of_support_subset e (fun j hj => mem_range.2 (h j hj)) _ fun _ _ => rfl
private lemma nat_abs_sum_formula_circuit_complexity_encoding_2 {e : search_witness} {s : Finset ℕ} (h : e.support ⊆ s) : edge_length e = ∑ k ∈ s, (e k).natAbs :=
  Finsupp.sum_of_support_subset e h _ fun _ _ => rfl
private lemma nat_abs_sum_subadditive_circuit_complexity_encoding_2 (e e' : search_witness) : edge_length (e + e') ≤ edge_length e + edge_length e' := by
  rw [nat_abs_sum_formula_circuit_complexity_encoding_2 (Finsupp.support_add (g₁ := e) (g₂ := e')), nat_abs_sum_formula_circuit_complexity_encoding_2 (e := e) subset_union_left,
    nat_abs_sum_formula_circuit_complexity_encoding_2 (e := e') subset_union_right, ← sum_add_distrib]
  exact sum_le_sum fun k _ => Int.natAbs_add_le _ _
private lemma nat_abs_sum_single_circuit_complexity_encoding_2 (i : ℕ) (k : ℤ) : edge_length (Finsupp.single i k) = k.natAbs := Finsupp.sum_single_index rfl
private lemma coeff_natAbs_le_total (e : search_witness) (k : ℕ) : (e k).natAbs ≤ edge_length e := by
  rw [nat_abs_sum_formula_circuit_complexity_encoding_2 (subset_insert k e.support)]
  exact single_le_sum (f := fun k => (e k).natAbs) (fun _ _ => Nat.zero_le _) (mem_insert_self _ _)

private lemma int_cast_equals_single_zero (z : ℤ) : (z : main_structure_valuation_derivation_bounds_2) = AddMonoidAlgebra.single 0 z := by
  rw [AddMonoidAlgebra.intCast_def, Int.cast_id]
private lemma expand_as_basis_sum (w : main_structure_valuation_derivation_bounds_2) : w = ∑ e ∈ w.coeff.support, AddMonoidAlgebra.single e (w.coeff e) :=
  (AddMonoidAlgebra.sum_coeff_single w).symm

private def wt (D : ℕ) (e : search_witness) : ℝ := 2 ^ ((edge_length e : ℝ) / D)
private lemma wt_ge_one (D : ℕ) (e : search_witness) : 1 ≤ wt D e := Real.one_le_rpow one_le_two (by positivity)
private lemma weight_nonneg_circuit_complexity_encoding_2 (D : ℕ) (e : search_witness) : 0 ≤ wt D e := zero_le_one.trans (wt_ge_one D e)
private lemma with_top_int_add_le_add (D : ℕ) (e e' : search_witness) : wt D (e + e') ≤ wt D e * wt D e' := by
  unfold wt
  rw [← Real.rpow_add two_pos, ← add_div]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg D))
  exact_mod_cast nat_abs_sum_subadditive_circuit_complexity_encoding_2 e e'
private lemma norm_expansion_formula_circuit_complexity_encoding {s : Finset search_witness} (h : w.coeff.support ⊆ s) :
    norm_from_origin D w = ∑ e ∈ s, |(w.coeff e : ℝ)| * wt D e :=
  Finsupp.sum_of_support_subset w.coeff h _ fun _ _ => by simp
private lemma weight_single_eq_abs_times_weight (e : search_witness) (z : ℤ) : norm_from_origin D (AddMonoidAlgebra.single e z) = |(z : ℝ)| * wt D e := by
  rw [norm_from_origin, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp), wt]
private lemma coeff_abs_le_weight (e : search_witness) : |(w.coeff e : ℝ)| * wt D e ≤ norm_from_origin D w := by
  rw [norm_expansion_formula_circuit_complexity_encoding (subset_insert e w.coeff.support)]
  exact single_le_sum (f := fun e => |(w.coeff e : ℝ)| * wt D e)
    (fun e _ => mul_nonneg (abs_nonneg _) (weight_nonneg_circuit_complexity_encoding_2 D e)) (mem_insert_self _ _)
private lemma sum_abs_coeff_le_weight : ∑ e ∈ w.coeff.support, |(w.coeff e : ℝ)| ≤ norm_from_origin D w := by
  rw [norm_expansion_formula_circuit_complexity_encoding Subset.rfl]
  exact sum_le_sum fun e _ => le_mul_of_one_le_right (abs_nonneg _) (wt_ge_one D e)

lemma norm_nonneg_normed_cone_structure_2 (D w) : 0 ≤ norm_from_origin D w :=
  (mul_nonneg (abs_nonneg _) (weight_nonneg_circuit_complexity_encoding_2 D 0)).trans (coeff_abs_le_weight (w := w) 0)
@[simp] lemma norm_zero_normed_cone_structure_2 : norm_from_origin D 0 = 0 := by simp [norm_from_origin]
@[simp] lemma weight_one : norm_from_origin D 1 = 1 := by simp [AddMonoidAlgebra.one_def, weight_single_eq_abs_times_weight, wt, edge_length]
@[simp] lemma weight_neg_circuit_complexity_encoding : norm_from_origin D (-w) = norm_from_origin D w := by
  rw [norm_expansion_formula_circuit_complexity_encoding (w := -w) (s := w.coeff.support) (by simp), norm_expansion_formula_circuit_complexity_encoding (w := w) Subset.rfl]
  simp
lemma weight_add_le : norm_from_origin D (a + b) ≤ norm_from_origin D a + norm_from_origin D b := by
  have h : (a + b).coeff.support ⊆ a.coeff.support ∪ b.coeff.support := by
    rw [AddMonoidAlgebra.coeff_add]; exact Finsupp.support_add
  rw [norm_expansion_formula_circuit_complexity_encoding h, norm_expansion_formula_circuit_complexity_encoding (w := a) subset_union_left, norm_expansion_formula_circuit_complexity_encoding (w := b) subset_union_right,
    ← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  rw [← add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Int.cast_add]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (weight_nonneg_circuit_complexity_encoding_2 D e)
private lemma weight_finset_sum_le (s : Finset ι) (f : ι → main_structure_valuation_derivation_bounds_2) : norm_from_origin D (∑ i ∈ s, f i) ≤ ∑ i ∈ s, norm_from_origin D (f i) :=
  Finset.le_sum_of_subadditive (norm_from_origin D) norm_zero_normed_cone_structure_2.le (fun _ _ => weight_add_le) s f
lemma weight_mul_le_circuit_complexity_encoding : norm_from_origin D (a * b) ≤ norm_from_origin D a * norm_from_origin D b := by
  conv_lhs => rw [expand_as_basis_sum a, expand_as_basis_sum b, sum_mul_sum]
  rw [norm_expansion_formula_circuit_complexity_encoding (w := a) Subset.rfl, norm_expansion_formula_circuit_complexity_encoding (w := b) Subset.rfl, sum_mul_sum]
  refine (weight_finset_sum_le _ _).trans (sum_le_sum fun e _ => (weight_finset_sum_le _ _).trans (sum_le_sum fun e' _ => ?_))
  rw [AddMonoidAlgebra.single_mul_single, weight_single_eq_abs_times_weight, Int.cast_mul, abs_mul, mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left (with_top_int_add_le_add D e e') (by positivity)
lemma weight_finset_sum_le_public (s : Finset ι) (f : ι → main_structure_valuation_derivation_bounds_2) : norm_from_origin D (∑ i ∈ s, f i) ≤ ∑ i ∈ s, norm_from_origin D (f i) := weight_finset_sum_le s f
lemma weight_finset_prod_le_circuit_complexity_encoding (s : Finset ι) (f : ι → main_structure_valuation_derivation_bounds_2) : norm_from_origin D (∏ i ∈ s, f i) ≤ ∏ i ∈ s, norm_from_origin D (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [prod_insert hk, prod_insert hk]
    exact weight_mul_le_circuit_complexity_encoding.trans (mul_le_mul_of_nonneg_left ih (norm_nonneg_normed_cone_structure_2 _ _))
lemma is_sign_type_value.bounded_z_le_R (h : is_sign_type_value w) : norm_from_origin D w ≤ 1 := by
  obtain ⟨s, rfl⟩ := h
  cases s <;> simp
lemma weight_valuation_le_one (p : Prop) : norm_from_origin D (ite_one_zero p) ≤ 1 := (is_sign_type_value.ite_one_zero p).bounded_z_le_R
lemma weight_mono_le_two {p : SignType × ℤ} (h : |p.2| ≤ D) : norm_from_origin D (mono i p) ≤ 2 := by
  have h1 : |((p.1 : ℤ) : ℝ)| ≤ 1 := by cases p.1 <;> simp
  have h2 : wt D (Finsupp.single i p.2) ≤ 2 := by
    refine (Real.rpow_le_rpow_of_exponent_le one_le_two (div_le_one_of_le₀ ?_ (Nat.cast_nonneg D))).trans
      (Real.rpow_one 2).le
    rw [nat_abs_sum_single_circuit_complexity_encoding_2, Nat.cast_le]
    exact Int.ofNat_le.1 ((Int.natCast_natAbs p.2).trans_le h)
  rw [mono, weight_single_eq_abs_times_weight]
  exact (mul_le_of_le_one_left (weight_nonneg_circuit_complexity_encoding_2 _ _) h1).trans h2
lemma weight_of_basis_element_eq_pow (e : search_witness) : norm_from_origin D (single_element_monomial e) = 2 ^ ((edge_length e : ℝ) / D) := by simp [single_element_monomial, weight_single_eq_abs_times_weight, wt]
lemma coeff_bound_via_house {c : ℕ} (h : norm_from_origin D w ≤ 2 ^ c) (e : search_witness) : |w.coeff e| ≤ 2 ^ c := by
  have := ((le_mul_of_one_le_right (abs_nonneg _) (wt_ge_one D e)).trans (coeff_abs_le_weight (w := w) e)).trans h
  exact_mod_cast this
lemma valuation_bound_by_height {c : ℕ} (hD : 0 < D) (h : norm_from_origin D w ≤ 2 ^ c) {e : search_witness} (he : e ∈ w.coeff.support) : edge_length e ≤ D * c := by
  have h1 : (1 : ℝ) ≤ |(w.coeff e : ℝ)| := by exact_mod_cast Int.one_le_abs (Finsupp.mem_support_iff.1 he)
  have h2 : wt D e ≤ 2 ^ (c : ℝ) := by
    rw [Real.rpow_natCast]
    exact ((le_mul_of_one_le_left (weight_nonneg_circuit_complexity_encoding_2 D e) h1).trans (coeff_abs_le_weight e)).trans h
  rw [wt, Real.rpow_le_rpow_left_iff one_lt_two, div_le_iff₀' (by exact_mod_cast hD)] at h2
  exact_mod_cast h2

private lemma single_in_band {e : search_witness} (z : ℤ) (h : ∀ j ∈ e.support, lo ≤ j ∧ j < hi) :
    support_in_range lo hi (AddMonoidAlgebra.single e z) := fun e' coroot_commutes_with_other_e => by
  rw [AddMonoidAlgebra.coeff_single] at coroot_commutes_with_other_e
  rwa [mem_singleton.1 (Finsupp.support_single_subset coroot_commutes_with_other_e)]
lemma support_in_range.mono (h : support_in_range lo hi w) (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : support_in_range lo' hi' w :=
  fun e he j hj => ⟨h1.trans (h e he j hj).1, (h e he j hj).2.trans_le h2⟩
lemma support_in_range.zero_2 : support_in_range lo hi 0 := fun e he => by simp at he
lemma support_in_range.eval_int_cast (z : ℤ) : support_in_range lo hi (z : main_structure_valuation_derivation_bounds_2) := int_cast_equals_single_zero z ▸ single_in_band z (by simp)
lemma is_sign_type_value.poly_range_in_domain (h : is_sign_type_value w) : support_in_range lo hi w := by
  obtain ⟨s, rfl⟩ := h
  rw [← SignType.intCast_cast]
  exact support_in_range.eval_int_cast _
lemma support_in_range.add (h : support_in_range lo hi a) (h' : support_in_range lo hi b) : support_in_range lo hi (a + b) := fun e he => by
  rw [AddMonoidAlgebra.coeff_add] at he
  exact (mem_union.1 (Finsupp.support_add he)).elim (h e) (h' e)
lemma support_in_range.mul (h : support_in_range lo hi a) (h' : support_in_range lo hi b) : support_in_range lo hi (a * b) := fun e he j hj => by
  obtain ⟨e₁, h₁, e₂, h₂, rfl⟩ := Finset.mem_add.1 (AddMonoidAlgebra.support_coeff_mul_subset a b he)
  exact (mem_union.1 (Finsupp.support_add hj)).elim (h e₁ h₁ j) (h' e₂ h₂ j)
lemma support_in_range.growth_bound_finset_sum {s : Finset ι} {f : ι → main_structure_valuation_derivation_bounds_2} (h : ∀ i ∈ s, support_in_range lo hi (f i)) : support_in_range lo hi (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => support_in_range.add) support_in_range.zero_2 h
lemma support_in_range.finset_prod_x {s : Finset ι} {f : ι → main_structure_valuation_derivation_bounds_2} (h : ∀ i ∈ s, support_in_range lo hi (f i)) : support_in_range lo hi (∏ i ∈ s, f i) :=
  Finset.prod_induction f _ (fun _ _ => support_in_range.mul) is_sign_type_value.one_2.poly_range_in_domain h
lemma monomial_in_band (p : SignType × ℤ) (h1 : lo ≤ i) (h2 : i < hi) : support_in_range lo hi (mono i p) :=
  single_in_band _ fun j hj => by
    rw [mem_singleton.1 (Finsupp.support_single_subset hj)]
    exact ⟨h1, h2⟩
lemma basis_element_in_band {e : search_witness} (h : ∀ j ∈ e.support, lo ≤ j ∧ j < hi) : support_in_range lo hi (single_element_monomial e) := single_in_band 1 h

private lemma weighted_sum_zero_circuit_complexity_encoding : eval_predicate P 0 = 0 := by simp [eval_predicate]
private lemma weighted_sum_coeff_expansion :
    eval_predicate P w = ∑ e ∈ w.coeff.support, if P e then w.coeff e * (2 : ℚ) ^ (-step_integral e) else 0 := rfl
lemma weighted_sum_additive_circuit_complexity_encoding : eval_predicate P (a + b) = eval_predicate P a + eval_predicate P b := by
  unfold eval_predicate
  rw [AddMonoidAlgebra.coeff_add]
  refine Finsupp.sum_add_index' (fun e => by simp) fun e x y => ?_
  split_ifs <;> simp [add_mul]
lemma eval_finset_sum_circuit_complexity_encoding (s : Finset ι) (f : ι → main_structure_valuation_derivation_bounds_2) : eval_predicate P (∑ i ∈ s, f i) = ∑ i ∈ s, eval_predicate P (f i) :=
  map_sum (⟨⟨eval_predicate P, weighted_sum_zero_circuit_complexity_encoding⟩, fun _ _ => weighted_sum_additive_circuit_complexity_encoding⟩ : main_structure_valuation_derivation_bounds_2 →+ ℚ) f s
lemma eval_int_mul (z : ℤ) : eval_predicate P ((z : main_structure_valuation_derivation_bounds_2) * w) = z * eval_predicate P w := by
  rw [← zsmul_eq_mul, ← zsmul_eq_mul]
  exact map_zsmul (⟨⟨eval_predicate P, weighted_sum_zero_circuit_complexity_encoding⟩, fun _ _ => weighted_sum_additive_circuit_complexity_encoding⟩ : main_structure_valuation_derivation_bounds_2 →+ ℚ) z w
lemma eval_single_circuit_complexity_encoding (e : search_witness) (z : ℤ) :
    eval_predicate P (AddMonoidAlgebra.single e z) = if P e then z * (2 : ℚ) ^ (-step_integral e) else 0 := by
  rw [eval_predicate, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
private lemma eval_mul_support_invariant (hP : ∀ e, ∀ e' ∈ b.coeff.support, (P (e + e') ↔ P e)) :
    eval_predicate P (a * b) = eval_predicate P a * ev b := by
  conv_lhs => rw [expand_as_basis_sum a, expand_as_basis_sum b, sum_mul_sum]
  rw [weighted_sum_coeff_expansion (w := a), ev, weighted_sum_coeff_expansion (w := b), sum_mul_sum, eval_finset_sum_circuit_complexity_encoding]
  refine sum_congr rfl fun e _ => ?_
  rw [eval_finset_sum_circuit_complexity_encoding]
  refine sum_congr rfl fun e' coroot_commutes_with_other_e => ?_
  rw [AddMonoidAlgebra.single_mul_single, eval_single_circuit_complexity_encoding, ite_eq_left trivial, if_congr (hP e e' coroot_commutes_with_other_e) rfl rfl]
  split_ifs
  · rw [sum_map_additive_circuit_complexity_encoding_2, neg_add, zpow_add₀ two_ne_zero, Int.cast_mul, mul_mul_mul_comm]
  · rw [zero_mul]
lemma ev_mul_approximation : ev (a * b) = ev a * ev b := eval_mul_support_invariant fun _ _ _ => Iff.rfl
lemma ev_mono (p : SignType × ℤ) : ev (mono i p) = (p.1 : ℤ) * (2 : ℚ) ^ (-p.2) := by
  rw [ev, mono, eval_single_circuit_complexity_encoding, ite_eq_left trivial, sum_map_single_circuit_complexity_encoding_2]
lemma ev_int_cast (z : ℤ) : ev (z : main_structure_valuation_derivation_bounds_2) = z := by
  simp [ev, int_cast_equals_single_zero, eval_single_circuit_complexity_encoding, sum_map_zero_x]
lemma eval_mul_shift_invariant (hP : ∀ e h, P (e + Finsupp.single i h) ↔ P e) (hb : support_in_range i (i + 1) b) :
    eval_predicate P (a * b) = eval_predicate P a * ev b := by
  refine eval_mul_support_invariant fun e e' coroot_commutes_with_other_e => ?_
  have hs : e'.support ⊆ {i} := fun j hj => by
    have := hb e' coroot_commutes_with_other_e j hj
    exact mem_singleton.2 (by omega)
  rw [Finsupp.support_subset_singleton.1 hs]
  exact hP e _
lemma cond_add_single_ge (h : j ≤ i) (e : search_witness) (k : ℤ) : partial_sum_bound_circuit_complexity_encoding H j (e + Finsupp.single i k) ↔ partial_sum_bound_circuit_complexity_encoding H j e := by
  refine forall₂_congr fun l hl => ?_
  have : ∑ m ∈ range (l + 1), (e + Finsupp.single i k) m = ∑ m ∈ range (l + 1), e m :=
    sum_congr rfl fun m hm => by
      have : m ≠ i := by have := mem_range.1 hm; omega
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne this, add_zero]
  rw [this]
private lemma cond_succ_iff {e : search_witness} :
    partial_sum_bound_circuit_complexity_encoding H (i + 1) e ↔ partial_sum_bound_circuit_complexity_encoding H i e ∧ 0 < ∑ k ∈ range (i + 1), e k ∧ ∑ k ∈ range (i + 1), e k ≤ H i := by
  simp only [partial_sum_bound_circuit_complexity_encoding, Nat.forall_lt_succ_right]
private lemma cond_succ_support_iff (h : support_in_range 0 (i + 1) w) {e : search_witness} (he : e ∈ w.coeff.support) :
    partial_sum_bound_circuit_complexity_encoding H (i + 1) e ↔ partial_sum_bound_circuit_complexity_encoding H i e ∧ 0 < step_integral e ∧ step_integral e ≤ H i := by
  rw [cond_succ_iff, sum_map_finite_range fun j hj => (h e he j hj).2]
private lemma cond_support_bound (hi : 1 ≤ i) (h : support_in_range 0 i w) {e : search_witness} (he : e ∈ w.coeff.support)
    (hw : partial_sum_bound_circuit_complexity_encoding H i e) : 0 < step_integral e ∧ step_integral e ≤ H (i - 1) := by
  obtain ⟨i, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
  exact ((cond_succ_support_iff h he).1 hw).2

private lemma eval_congr_x {Q : search_witness → Prop} (h : ∀ e ∈ w.coeff.support, (P e ↔ Q e)) : eval_predicate P w = eval_predicate Q w :=
  sum_congr rfl fun e he => if_congr (h e he) rfl rfl
private lemma eval_split_predicate (Q : search_witness → Prop) :
    eval_predicate P w = eval_predicate (fun e => P e ∧ Q e) w + eval_predicate (fun e => P e ∧ ¬ Q e) w := by
  simp only [weighted_sum_coeff_expansion, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases P e <;> by_cases Q e <;> simp [*]
private lemma eval_divisibility {k : ℤ} (h : ∀ e ∈ w.coeff.support, P e → step_integral e ≤ k) : dyadic_rational (-k) (eval_predicate P w) := by
  refine ⟨∑ e ∈ w.coeff.support, if P e then w.coeff e * 2 ^ (k - step_integral e).toNat else 0, ?_⟩
  rw [weighted_sum_coeff_expansion, Int.cast_sum, mul_sum]
  refine sum_congr rfl fun e he => ?_
  split_ifs with hp
  · push_cast
    rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 (h e he hp)), mul_left_comm, ← zpow_add₀ two_ne_zero]
    congr 2
    ring
  · simp
private lemma eval_upper_bound_circuit_complexity_encoding {k : ℕ} (h : ∀ e ∈ w.coeff.support, P e → (k : ℤ) ≤ step_integral e) :
    (|eval_predicate P w| : ℝ) ≤ norm_from_origin D w / 2 ^ k := by
  refine le_trans ?_ (div_le_div_of_nonneg_right sum_abs_coeff_le_weight (by positivity))
  rw [weighted_sum_coeff_expansion, Rat.cast_sum, sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e he => ?_)
  split_ifs with hp
  · push_cast
    rw [abs_mul, div_eq_mul_inv, ← zpow_natCast, ← zpow_neg, abs_of_pos (zpow_pos (two_pos (α := ℝ)) _)]
    exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ one_le_two (neg_le_neg (h e he hp))) (abs_nonneg _)
  · rw [Rat.cast_zero, abs_zero]
    positivity

lemma abs_trunc_le_bound (hi : 1 ≤ i) (h : support_in_range 0 i w) : (|eval_with_bound H i w| : ℝ) ≤ norm_from_origin D w := by
  simpa [eval_with_bound] using eval_upper_bound_circuit_complexity_encoding (D := D) (k := 0) fun e he hw => (cond_support_bound (H := H) hi h he hw).1.le
lemma neg_trunc_is_sign_type (hi : 1 ≤ i) (h : support_in_range 0 i w) : dyadic_rational (-(H (i - 1) : ℤ)) (eval_with_bound H i w) :=
  eval_divisibility fun _ he hw => (cond_support_bound hi h he hw).2
lemma trunc_stable_when_H_increases (hi : 1 ≤ i) (h : support_in_range 0 i w) (hH : H (i - 1) ≤ H i) : eval_with_bound H (i + 1) w = eval_with_bound H i w := by
  refine eval_congr_x fun e he => ?_
  rw [cond_succ_support_iff (h.mono le_rfl (Nat.le_succ i)) he, and_iff_left_iff_imp]
  intro hw
  obtain ⟨h1, h2⟩ := cond_support_bound hi h he hw
  exact ⟨h1, h2.trans (Int.ofNat_le.2 hH)⟩
lemma trunc_single_at_zero (h : 0 < H 0) (z : ℤ) :
    eval_with_bound H 1 (single_element_monomial (Finsupp.single 0 (H 0)) * (z : main_structure_valuation_derivation_bounds_2)) = z / 2 ^ H 0 := by
  have hw : partial_sum_bound_circuit_complexity_encoding H 1 (Finsupp.single 0 (H 0)) := by simpa [partial_sum_bound_circuit_complexity_encoding] using h
  rw [eval_with_bound, mul_comm, eval_int_mul, single_element_monomial, eval_single_circuit_complexity_encoding, ite_eq_left hw, sum_map_single_circuit_complexity_encoding_2]
  simp [div_eq_mul_inv]

lemma approx_mod_integer.Le_refl {ε : ℚ} (h : 0 ≤ ε) (a : ℚ) : approx_mod_integer ε a a := ⟨0, by simpa using h⟩
lemma approx_mod_integer.trans {ε ε' a b c : ℚ} (h : approx_mod_integer ε a b) (h' : approx_mod_integer ε' b c) : approx_mod_integer (ε + ε') a c := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨z', hz'⟩ := h'
  refine ⟨z + z', le_trans ?_ ((abs_add_le _ _).trans (add_le_add hz hz'))⟩
  refine le_of_eq (congrArg _ ?_)
  push_cast
  ring
lemma approx_mod_integer.mono {ε ε' a b : ℚ} (h : approx_mod_integer ε a b) (h' : ε ≤ ε') : approx_mod_integer ε' a b := h.imp fun _ k => k.trans h'
lemma approx_mod_integer.Le_add_right {ε a b : ℚ} (h : approx_mod_integer ε a b) (c : ℚ) : approx_mod_integer ε (a + c) (b + c) := by
  simpa only [approx_mod_integer, add_sub_add_right_eq_sub] using h

theorem trunc {c s : ℕ} (h : support_in_range 0 (i + 1) w) (hn : norm_from_origin D w ≤ 2 ^ c) (hH : c + s ≤ H i) :
    approx_mod_integer (1 / 2 ^ s) (eval_with_bound H i w) (eval_with_bound H (i + 1) w) := by
  obtain ⟨z, hz⟩ : dyadic_rational (-0) (eval_predicate (fun e => partial_sum_bound_circuit_complexity_encoding H i e ∧ step_integral e ≤ 0) w) := eval_divisibility fun _ _ h => h.2
  have h_j_bound_5 := eval_upper_bound_circuit_complexity_encoding (D := D) (w := w) (k := c + s)
    (P := fun e => (partial_sum_bound_circuit_complexity_encoding H i e ∧ ¬ step_integral e ≤ 0) ∧ ¬ step_integral e ≤ H i) fun e _ h => by have := h.2; omega
  have hnext : eval_with_bound H (i + 1) w = eval_predicate (fun e => (partial_sum_bound_circuit_complexity_encoding H i e ∧ ¬ step_integral e ≤ 0) ∧ step_integral e ≤ H i) w :=
    eval_congr_x fun e he => by rw [cond_succ_support_iff h he, not_le, and_assoc]
  refine ⟨z, ?_⟩
  rw [hnext, eval_with_bound, eval_split_predicate fun e => step_integral e ≤ 0, hz,
    eval_split_predicate (P := fun e => partial_sum_bound_circuit_complexity_encoding H i e ∧ ¬ step_integral e ≤ 0) fun e => step_integral e ≤ H i]
  have hle : norm_from_origin D w / 2 ^ (c + s) ≤ 1 / 2 ^ s := by
    rw [pow_add, ← div_div]
    exact div_le_div_of_nonneg_right ((div_le_one (by positivity)).2 hn) (by positivity)
  have hq : |eval_predicate (fun e => (partial_sum_bound_circuit_complexity_encoding H i e ∧ ¬ step_integral e ≤ 0) ∧ ¬ step_integral e ≤ H i) w| ≤ 1 / 2 ^ s := by
    rw [← Rat.cast_le (K := ℝ)]
    push_cast
    exact h_j_bound_5.trans hle
  convert hq using 2
  rw [neg_zero, zpow_zero]
  ring

lemma equiv_modulo_i.Le_refl (w : main_structure_valuation_derivation_bounds_2) : equiv_modulo_i i w w := fun _ _ _ => rfl
lemma equiv_modulo_i.mul {a' b' : main_structure_valuation_derivation_bounds_2} (h : equiv_modulo_i i a' a) (h' : equiv_modulo_i i b' b) : equiv_modulo_i i (a' * b') (a * b) := fun P hP L => by
  rw [← mul_assoc, h' P hP, mul_right_comm, h P hP, mul_assoc, mul_comm b]
lemma equiv_modulo_i.growth_bound_finset_sum {s : Finset ι} {f f' : ι → main_structure_valuation_derivation_bounds_2} (h : ∀ k ∈ s, equiv_modulo_i i (f' k) (f k)) :
    equiv_modulo_i i (∑ k ∈ s, f' k) (∑ k ∈ s, f k) := fun P hP L => by
  rw [mul_sum, mul_sum, eval_finset_sum_circuit_complexity_encoding, eval_finset_sum_circuit_complexity_encoding]
  exact sum_congr rfl fun k hk => h k hk P hP L
lemma equiv_modulo_i.finset_prod_x {s : Finset ι} {f f' : ι → main_structure_valuation_derivation_bounds_2} (h : ∀ k ∈ s, equiv_modulo_i i (f' k) (f k)) :
    equiv_modulo_i i (∏ k ∈ s, f' k) (∏ k ∈ s, f k) := by
  induction s using Finset.induction_on with
  | empty => exact equiv_modulo_i.Le_refl _
  | insert k s hk ih =>
    rw [prod_insert hk, prod_insert hk]
    exact (h k (mem_insert_self _ _)).mul (ih fun l hl => h l (mem_insert_of_mem hl))
lemma equiv_modulo_i.eval_with_bound {a' : main_structure_valuation_derivation_bounds_2} (h : equiv_modulo_i i a' a) (L : main_structure_valuation_derivation_bounds_2) : eval_with_bound H i (L * a') = eval_with_bound H i (L * a) :=
  h _ (fun e k => cond_add_single_ge le_rfl e k) L
private lemma nat_binary_representation : ∀ {c n : ℕ}, n < 2 ^ c → ∃ b : Fin c → SignType, (n : ℤ) = ∑ k, (b k : ℤ) * 2 ^ k.1
  | 0, n, h => ⟨Fin.elim0, by simpa using h⟩
  | c + 1, n, h => by
    by_cases hn : n < 2 ^ c
    · obtain ⟨b, hb⟩ := nat_binary_representation hn
      exact ⟨Fin.snoc (α := fun _ => SignType) b 0, by simp [Fin.sum_univ_castSucc, hb]⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 hn)
      obtain ⟨b, hb⟩ := nat_binary_representation (c := c) (n := m) (by rw [pow_succ] at h; omega)
      exact ⟨Fin.snoc (α := fun _ => SignType) b 1, by simp [Fin.sum_univ_castSucc, hb]⟩
lemma exp_tower_bound {c : ℕ} {z : ℤ} (h : |z| ≤ 2 ^ c) :
    ∃ b : Fin (c + 1) → SignType, z = ∑ k, (b k : ℤ) * 2 ^ k.1 := by
  have hlt : z.natAbs < 2 ^ (c + 1) := by
    have : z.natAbs ≤ 2 ^ c := by exact_mod_cast (Int.natCast_natAbs z).trans_le h
    exact this.trans_lt (Nat.pow_lt_pow_succ one_lt_two)
  obtain ⟨b, hb⟩ := nat_binary_representation hlt
  rcases Int.natAbs_eq z with e | e
  · exact ⟨b, e.trans hb⟩
  · exact ⟨fun k => -b k, by rw [e, hb]; simp⟩
def shifted_finsupp_encoding {R : Type} [Fintype R] (v : R → ℕ) (d : ℕ) (n : R → ℕ) : search_witness := ∑ k, Finsupp.single (v k) ((n k : ℤ) - d)
section shifted_finsupp_encoding
variable {R : Type} [Fintype R] {v : R → ℕ} {d : ℕ}
private lemma shifted_finsupp_at_image (fatou_component : v.Injective) (n : R → ℕ) (r : R) : shifted_finsupp_encoding v d n (v r) = (n r : ℤ) - d := by
  rw [shifted_finsupp_encoding, Finsupp.finsetSum_apply, Fintype.sum_eq_single r fun r' hr => Finsupp.single_eq_of_ne (fatou_component.ne hr).symm,
    Finsupp.single_eq_same]
private lemma shifted_finsupp_outside_range (n : R → ℕ) (hj : j ∉ Set.range v) : shifted_finsupp_encoding v d n j = 0 := by
  rw [shifted_finsupp_encoding, Finsupp.finsetSum_apply]
  exact sum_eq_zero fun r _ => Finsupp.single_eq_of_ne fun e => hj ⟨r, e.symm⟩
private lemma shifted_finsupp_injective (fatou_component : v.Injective) {N : ℕ} :
    Function.Injective fun n : R → Fin N => shifted_finsupp_encoding v d fun r => n r := fun n n' h => by
  ext r
  have := congrArg (fun e : search_witness => e (v r)) h
  simp only [shifted_finsupp_at_image fatou_component] at this
  omega
private lemma shifted_finsupp_surjective_bounded (fatou_component : v.Injective) {e : search_witness} (hl : edge_length e ≤ d) (he : ∀ j ∈ e.support, j ∈ Set.range v) :
    ∃ n : R → Fin (2 * d + 1), (shifted_finsupp_encoding v d fun r => n r) = e := by
  have hb : ∀ r, (e (v r)).natAbs ≤ d := fun r => (coeff_natAbs_le_total e _).trans hl
  refine ⟨fun r => ⟨(e (v r) + d).toNat, by have := hb r; omega⟩, Finsupp.ext fun j => ?_⟩
  by_cases hj : j ∈ Set.range v
  · obtain ⟨r, rfl⟩ := hj
    have := hb r
    simp only [shifted_finsupp_at_image fatou_component]
    omega
  · rw [shifted_finsupp_outside_range _ hj, Finsupp.notMem_support_iff.1 (mt (he j) hj)]
end shifted_finsupp_encoding

private lemma sign_type_monomial_evaluation (s : SignType) (k : ℕ) : equiv_modulo_i i (mono i (s, -(k : ℤ))) (((s : ℤ) * 2 ^ k : ℤ) : main_structure_valuation_derivation_bounds_2) :=
  fun P hP L => by
    rw [eval_mul_shift_invariant hP (monomial_in_band _ le_rfl (Nat.lt_succ_self i)), ev_mono, mul_comm L, eval_int_mul, mul_comm]
    simp

theorem bit_decode {R : Type} [Fintype R] {v : R → ℕ} (fatou_component : v.Injective) {c : ℕ} (hD : 0 < D) (h : norm_from_origin D w ≤ 2 ^ c)
    (hw : ∀ e ∈ w.coeff.support, ∀ j ∈ e.support, j ∈ Set.range v) :
    ∃ b : (R → Fin (2 * (D * c) + 1)) → Fin (c + 1) → SignType,
      equiv_modulo_i i (∑ n, ∑ k, single_element_monomial (shifted_finsupp_encoding v (D * c) fun r => n r) * mono i (b n k, -(k.1 : ℤ))) w := by
  set ex : (R → Fin (2 * (D * c) + 1)) → search_witness := fun n => shifted_finsupp_encoding v (D * c) fun r => n r with hex
  choose b hb using fun n => exp_tower_bound (coeff_bound_via_house h (ex n))
  refine ⟨b, ?_⟩
  have hsupp : w.coeff.support ⊆ univ.image ex := fun e he => by
    obtain ⟨n, hn⟩ := shifted_finsupp_surjective_bounded fatou_component (valuation_bound_by_height hD h he) (hw e he)
    exact mem_image.2 ⟨n, mem_univ _, hn⟩
  have hsum : ∑ n, ∑ k, single_element_monomial (ex n) * (((b n k : ℤ) * 2 ^ k.1 : ℤ) : main_structure_valuation_derivation_bounds_2) = w := by
    conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single w,
      Finsupp.sum_of_support_subset _ hsupp _ fun _ _ => AddMonoidAlgebra.single_zero _,
      sum_image (shifted_finsupp_injective fatou_component).injOn]
    refine sum_congr rfl fun n _ => ?_
    rw [← mul_sum, ← Int.cast_sum, ← hb n, int_cast_equals_single_zero, single_element_monomial, AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
  rw [← hsum]
  exact equiv_modulo_i.growth_bound_finset_sum fun n _ => equiv_modulo_i.growth_bound_finset_sum fun k _ => (equiv_modulo_i.Le_refl _).mul (sign_type_monomial_evaluation _ _)

end
end entropy_decomposition_determinant.circuit_complexity_encoding
