module
public import Proofs.valuation_proper_family

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

open valuation_derivation_degree.V char_p_frobenius_coefficients IntermediateField Module Polynomial

namespace extension_data_valuation_ring_integral_closure

variable {k L index_degree sum_type_with_bool_pair : Type} [Field k] [Field L] [Algebra k L] [Field index_degree] [Field sum_type_with_bool_pair] [Algebra index_degree sum_type_with_bool_pair]
  {R : extension_data_valuation_ring_integral_closure k L index_degree sum_type_with_bool_pair}

variable {ι : Type} {x : L} {y : ι → L}

theorem transcendental_linear_independence_derivation_preserves_valuation_lt_one_group (hx : Transcendental index_degree (R.reduce_element x)) (hy : ∀ j, y j ∈ R.W)
    (hli : LinearIndependent index_degree⟮R.reduce_element x⟯ fun j => R.reduce_element (y j)) :
    R.linear_independent_reductions fun q : ℕ × ι => x ^ q.1 * y q.2 := by
  have hxo := powers_of_transcendental_are_proper (R := R) hx
  refine ⟨fun q => mul_mem (hxo.mem q.1) (hy q.2), ?_⟩
  have hg : LinearIndependent index_degree fun i : ℕ => AdjoinSimple.gen index_degree (R.reduce_element x) ^ i := by
    refine LinearIndependent.of_comp (index_degree⟮R.reduce_element x⟯.val.toLinearMap) ?_
    convert hxo.linearIndependent using 1
    ext i
    simp [coeff_pow_x]
  convert linearIndependent_smul hg hli using 1
  ext q
  simp [coeff_mul_2 (hxo.mem q.1) (hy q.2), coeff_pow_x, Algebra.smul_def]

private theorem aeval_expand_coeff (s : Finset ι) (c : ι → k[X]) {N : ℕ} (hN : ∀ j ∈ s, (c j).natDegree < N) :
    ∑ j ∈ s, aeval x (c j) * y j = ∑ q ∈ Finset.range N ×ˢ s, (c q.2).coeff q.1 • (x ^ q.1 * y q.2) := by
  rw [Finset.sum_product_right]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [aeval_eq_sum_range' (hN j hj), Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => smul_mul_assoc _ _ _

private theorem nat_degree_lt_sup_degree_plus_one (s : Finset ι) (c : ι → k[X]) :
    ∀ j ∈ s, (c j).natDegree < s.sup (fun j => (c j).natDegree) + 1 :=
  fun _ hj => Nat.lt_succ_of_le (Finset.le_sup (f := fun j => (c j).natDegree) hj)

private theorem valuation_coeff_le_valuation_sum (hx : Transcendental index_degree (R.reduce_element x)) (hy : ∀ j, y j ∈ R.W)
    (hli : LinearIndependent index_degree⟮R.reduce_element x⟯ fun j => R.reduce_element (y j)) (s : Finset ι) (c : ι → k[X]) {j : ι}
    (hj : j ∈ s) (i : ℕ) :
    R.valuation_map_derivation_preserves_valuation_lt_one_group (algebraMap k L ((c j).coeff i)) ≤ R.valuation_map_derivation_preserves_valuation_lt_one_group (∑ j ∈ s, aeval x (c j) * y j) := by
  have hN := nat_degree_lt_sup_degree_plus_one s c
  by_cases hi : i < s.sup (fun j => (c j).natDegree) + 1
  · rw [aeval_expand_coeff s c hN]
    exact (transcendental_linear_independence_derivation_preserves_valuation_lt_one_group hx hy hli).val_sum_geq_coeff_val _ (fun q => (c q.2).coeff q.1) (i := (i, j))
      (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, hj⟩)
  · rw [coeff_eq_zero_of_natDegree_lt ((hN j hj).trans_le (not_lt.mp hi)), map_zero, map_zero]
    exact zero_le

private theorem valuation_sum_eq_coeff_valuation (hx : Transcendental index_degree (R.reduce_element x)) (hy : ∀ j, y j ∈ R.W)
    (hli : LinearIndependent index_degree⟮R.reduce_element x⟯ fun j => R.reduce_element (y j)) {s : Finset ι} (hs : s.Nonempty)
    (c : ι → k[X]) :
    ∃ j ∈ s, ∃ i, R.valuation_map_derivation_preserves_valuation_lt_one_group (∑ j ∈ s, aeval x (c j) * y j) = R.valuation_map_derivation_preserves_valuation_lt_one_group (algebraMap k L ((c j).coeff i)) := by
  rw [aeval_expand_coeff s c (nat_degree_lt_sup_degree_plus_one s c)]
  obtain ⟨q, hq, e⟩ := (transcendental_linear_independence_derivation_preserves_valuation_lt_one_group hx hy hli).val_sum_eq_min_coeff_val
    ((Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _)).product hs) (fun q => (c q.2).coeff q.1)
  exact ⟨q.2, (Finset.mem_product.mp hq).2, q.1, e⟩

private theorem linear_independence_aeval_coefficients (hx : Transcendental index_degree (R.reduce_element x)) (hy : ∀ j, y j ∈ R.W)
    (hli : LinearIndependent index_degree⟮R.reduce_element x⟯ fun j => R.reduce_element (y j)) {s : Finset ι} {c : ι → k[X]}
    (h : ∑ j ∈ s, aeval x (c j) * y j = 0) {j : ι} (hj : j ∈ s) : c j = 0 := by
  ext i
  have := valuation_coeff_le_valuation_sum hx hy hli s c hj i
  rw [h, map_zero, le_zero_iff, Valuation.zero_iff] at this
  rw [coeff_zero]
  exact FaithfulSMul.algebraMap_injective k L (by rw [this, map_zero])

private theorem denominator_clearing_for_transcendence_basis {g : L} (hg : g ∈ k⟮x⟯) :
    ∃ r q : k[X], aeval x q ≠ 0 ∧ g * aeval x q = aeval x r := by
  obtain ⟨r, q, rfl⟩ := (mem_adjoin_simple_iff (F := k) g).mp hg
  by_cases hq : aeval x q = 0
  · exact ⟨0, 1, by simp, by simp [hq]⟩
  · exact ⟨r, q, hq, div_mul_cancel₀ _ hq⟩

theorem linear_independent_from_relation (hx : Transcendental index_degree (R.reduce_element x)) (hy : ∀ j, y j ∈ R.W)
    (hli : LinearIndependent index_degree⟮R.reduce_element x⟯ fun j => R.reduce_element (y j)) : LinearIndependent k⟮x⟯ y := by
  classical
  refine linearIndependent_iff'.mpr fun s g hg j hj => ?_
  choose r q hq hrq using fun l => denominator_clearing_for_transcendence_basis (x := x) (g l).2
  have hQ : ∏ l ∈ s, aeval x (q l) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ => hq l
  have key : ∀ l ∈ s, (g l : L) * ∏ m ∈ s, aeval x (q m) = aeval x (r l * ∏ m ∈ s.erase l, q m) := by
    intro l hl
    rw [← Finset.mul_prod_erase s _ hl, ← mul_assoc, hrq l, map_mul, map_prod]
  have hg' : ∑ l ∈ s, (g l : L) * y l = 0 := by simpa only [Algebra.smul_def, IntermediateField.algebraMap_apply] using hg
  have hsum : ∑ l ∈ s, aeval x (r l * ∏ m ∈ s.erase l, q m) * y l = 0 := by
    calc _ = ∑ l ∈ s, ((g l : L) * ∏ m ∈ s, aeval x (q m)) * y l :=
          Finset.sum_congr rfl fun l hl => by rw [← key l hl]
      _ = (∏ m ∈ s, aeval x (q m)) * ∑ l ∈ s, (g l : L) * y l := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by ring
      _ = 0 := by rw [hg', mul_zero]
  have h0 : (g j : L) * ∏ m ∈ s, aeval x (q m) = 0 := by
    rw [key j hj, linear_independence_aeval_coefficients hx hy hli hsum hj, map_zero]
  exact_mod_cast (mul_eq_zero.mp h0).resolve_right hQ

theorem finrank_bound_by_rational_function_field [transcendental_extension_class_valuation_derivation_degree k L] (hx : Transcendental index_degree (R.reduce_element x)) :
    finrank index_degree⟮R.reduce_element x⟯ sum_type_with_bool_pair ≤ finrank k⟮x⟯ L := by
  have := transcendental_finite_dimensional_valuation_derivation_degree (transcendental_over_base_field (R := R) hx)
  let b := Basis.ofVectorSpace index_degree⟮R.reduce_element x⟯ sum_type_with_bool_pair
  choose y hy hyr using fun j => valuation_surjective_derivation_preserves_valuation_lt_one_group (R := R) (b j)
  have hli : LinearIndependent index_degree⟮R.reduce_element x⟯ fun j => R.reduce_element (y j) := by
    simpa only [hyr] using b.linearIndependent
  have hind := linear_independent_from_relation hx hy hli
  have := hind.finite
  cases nonempty_fintype (Basis.ofVectorSpaceIndex index_degree⟮R.reduce_element x⟯ sum_type_with_bool_pair)
  rw [finrank_eq_card_basis b]
  exact hind.fintype_card_le_finrank

theorem base_change_fiber_data.powers_times_y_span (h : R.base_change_fiber_data x y) : R.linear_independent_reductions fun q : ℕ × ι => x ^ q.1 * y q.2 :=
  transcendental_linear_independence_derivation_preserves_valuation_lt_one_group h.transcendental_element.transcendental h.mem h.linearIndependent

theorem base_change_fiber_data.linear_independent_from_relation (h : R.base_change_fiber_data x y) : LinearIndependent k⟮x⟯ y :=
  extension_data_valuation_ring_integral_closure.linear_independent_from_relation h.transcendental_element.transcendental h.mem h.linearIndependent

theorem base_change_fiber_data.finite_2 [transcendental_extension_class_valuation_derivation_degree k L] (h : R.base_change_fiber_data x y) : Finite ι := by
  have := transcendental_finite_dimensional_valuation_derivation_degree (transcendental_over_base_field (R := R) h.transcendental_element.transcendental)
  exact h.linear_independent_from_relation.finite

theorem base_change_fiber_data.card_eq_finrank_from_relation [Fintype ι] (h : R.base_change_fiber_data x y) : Fintype.card ι = finrank k⟮x⟯ L := by
  rw [← h.transcendental_element.finrank_eq, finrank_eq_card_basis (Basis.mk h.linearIndependent h.span_eq_top.ge)]

theorem base_change_fiber_data.span_is_top_from_relation [transcendental_extension_class_valuation_derivation_degree k L] (h : R.base_change_fiber_data x y) :
    Submodule.span k⟮x⟯ (Set.range y) = ⊤ := by
  have := transcendental_finite_dimensional_valuation_derivation_degree (transcendental_over_base_field (R := R) h.transcendental_element.transcendental)
  have := h.finite_2
  cases nonempty_fintype ι
  exact h.linear_independent_from_relation.span_eq_top_of_card_eq_finrank' h.card_eq_finrank_from_relation

theorem base_change_fiber_data.val_sum_geq_coeff_val [Fintype ι] (h : R.base_change_fiber_data x y) (c : ι → k[X]) (j : ι) (i : ℕ) :
    R.valuation_map_derivation_preserves_valuation_lt_one_group (algebraMap k L ((c j).coeff i)) ≤ R.valuation_map_derivation_preserves_valuation_lt_one_group (∑ j, aeval x (c j) * y j) :=
  valuation_coeff_le_valuation_sum h.transcendental_element.transcendental h.mem h.linearIndependent Finset.univ c
    (Finset.mem_univ j) i

theorem base_change_fiber_data.valuation_full_sum_eq_coeff_valuation [Fintype ι] [Nonempty ι] (h : R.base_change_fiber_data x y) (c : ι → k[X]) :
    ∃ j i, R.valuation_map_derivation_preserves_valuation_lt_one_group (∑ j, aeval x (c j) * y j) = R.valuation_map_derivation_preserves_valuation_lt_one_group (algebraMap k L ((c j).coeff i)) := by
  obtain ⟨j, -, i, e⟩ := valuation_sum_eq_coeff_valuation h.transcendental_element.transcendental h.mem h.linearIndependent
    Finset.univ_nonempty c
  exact ⟨j, i, e⟩

theorem valuation_aeval_coefficient_bounds (hx : Transcendental index_degree (R.reduce_element x)) (p : k[X]) :
    (∀ i, R.valuation_map_derivation_preserves_valuation_lt_one_group (algebraMap k L (p.coeff i)) ≤ R.valuation_map_derivation_preserves_valuation_lt_one_group (aeval x p)) ∧
      ∃ i, R.valuation_map_derivation_preserves_valuation_lt_one_group (aeval x p) = R.valuation_map_derivation_preserves_valuation_lt_one_group (algebraMap k L (p.coeff i)) := by
  have hy : ∀ _ : Unit, (1 : L) ∈ R.W := fun _ => R.W.one_mem
  have hli : LinearIndependent index_degree⟮R.reduce_element x⟯ fun _ : Unit => R.reduce_element (1 : L) := by
    simp only [coeff_one_2]
    exact (linearIndependent_subsingleton_index_iff _).mpr fun _ => one_ne_zero
  have e : aeval x p = ∑ j : Unit, aeval x ((fun _ => p) j) * (fun _ => (1 : L)) j := by simp
  refine ⟨fun i => ?_, ?_⟩
  · rw [e]
    exact valuation_coeff_le_valuation_sum (y := fun _ => (1 : L)) hx hy hli Finset.univ (fun _ => p) (Finset.mem_univ ()) i
  · obtain ⟨_, _, i, h⟩ := valuation_sum_eq_coeff_valuation (y := fun _ => (1 : L)) hx hy hli Finset.univ_nonempty
      (fun _ => p)
    exact ⟨i, by rw [e]; exact h⟩

end extension_data_valuation_ring_integral_closure

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
