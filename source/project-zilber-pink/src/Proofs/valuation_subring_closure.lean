import Proofs.valuation_subring_frobenius
import Proofs.valuation_subring_finiteness

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.derivations_valuations_frobenius.P
open Polynomial Module Finset

theorem root_in_subring_closure_with_valuation {Ω : Type} [Field Ω] (S : Subring Ω) (w : ValuationSubring Ω) (P : Polynomial Ω) (y : Ω)
    (h1 : ∀ i, P.coeff i ∈ S ∧ P.coeff i ∈ w) (h2 : ∃ i, w.valuation (P.coeff i) = 1) (h3 : P.eval y = 0) (hy : y ∈ w) :
    ∃ s ∈ Subring.closure (insert y (S : Set Ω)), (∃ a ∈ S, w.valuation a = 1 ∧ w.valuation (s - a) < 1) ∧
      ∀ O : ValuationSubring Ω, (∀ i, P.coeff i ∈ O) → s ∈ O ∧ s * y ∈ O := by
  classical
  have ne : ((range (P.natDegree + 1)).filter fun i => w.valuation (P.coeff i) = 1).Nonempty := h2.imp fun i e =>
    mem_filter.2 ⟨mem_range_succ_iff.2 (le_natDegree_of_ne_zero fun z => by simp [z] at e), e⟩
  obtain ⟨j, delta_x_expansion_sum, delta_eq_difference⟩ := exists_max_image _ id ne
  obtain ⟨ring_int_embedding, delta_x_expansion_sum⟩ := mem_filter.1 delta_x_expansion_sum
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (mem_range.1 ring_int_embedding)
  rw [eval_eq_sum_range, hd, add_assoc, sum_range_add] at h3
  refine ⟨∑ i ∈ range (d + 1), P.coeff (j + i) * y ^ i, sum_mem fun i _ => mul_mem (Subring.subset_closure (.inr (h1 _).1))
    (pow_mem (Subring.subset_closure (.inl rfl)) i), ⟨_, (h1 j).1, delta_x_expansion_sum, ?_⟩, fun O hO => ?_⟩
  · rw [sum_range_succ', pow_zero, mul_one, add_zero, add_sub_cancel_right]
    refine w.valuation.map_sum_lt one_ne_zero fun i hi => ?_
    rw [map_mul]
    refine mul_lt_one_of_lt_of_le (((w.valuation_le_one_iff _).2 (h1 _).2).lt_of_ne fun e => ?_)
      ((w.valuation_le_one_iff _).2 (pow_mem hy _))
    have := delta_eq_difference _ (mem_filter.2 ⟨mem_range.2 (by have := mem_range.1 hi; omega), e⟩)
    simp at this
  by_cases c : y ∈ O
  · have := sum_mem (t := range (d + 1)) fun i _ => mul_mem (hO (j + i)) (pow_mem c i)
    exact ⟨this, mul_mem this c⟩
  have c' := (O.mem_or_inv_mem y).resolve_left c
  have y0_in_domain_X : y ≠ 0 := fun z => c (z ▸ zero_mem _)
  have e : (∑ i ∈ range (d + 1), P.coeff (j + i) * y ^ i) * y = -∑ i ∈ range j, P.coeff i * y⁻¹ ^ (j - 1 - i) := by
    refine eq_neg_of_add_eq_zero_right (mul_left_cancel₀ (pow_ne_zero j y0_in_domain_X) (.trans ?_ ((congrArg (· * y) h3).trans (by simp))))
    simp only [mul_add, add_mul, mul_sum, sum_mul]
    refine congrArg₂ _ (sum_congr rfl fun i hi => ?_) (sum_congr rfl fun i _ => by ring)
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_lt (mem_range.1 hi)
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel_left, inv_pow]
    field_simp
    ring
  have m := e ▸ neg_mem (sum_mem (t := range j) fun i _ => mul_mem (hO i) (pow_mem c' (j - 1 - i)))
  exact ⟨mul_inv_cancel_right₀ y0_in_domain_X (∑ i ∈ range (d + 1), P.coeff (j + i) * y ^ i) ▸ mul_mem m c', m⟩

variable {Ω : Type} [Field Ω] {K L : Subfield Ω} {w : ValuationSubring Ω} {N : ℕ}
theorem Z_satisfies_relation {a s : Ω} (h : w.valuation a = 1) (h' : w.valuation (s - a) < 1) : w.valuation s = 1 :=
  (w.valuation.map_eq_of_sub_lt (h ▸ h')).trans h
theorem unit_avoidance_subset : jet_extension_local := fun _ _ S w P y a b c d => (root_in_subring_closure_with_valuation S w P y a b c d).imp fun _ h => ⟨h.1, h.2.1.elim fun _ e => Z_satisfies_relation e.2.1 e.2.2, h.2.2⟩
theorem scaling {ι : Type} [Fintype ι] (w : ValuationSubring Ω) (c : ι → Ω) (h : ∃ i, c i ≠ 0) :
    ∃ j, c j ≠ 0 ∧ ∀ i, c i / c j ∈ w := by
  obtain ⟨i₀, h⟩ := h
  obtain ⟨j, -, hj⟩ := exists_max_image univ (fun i => w.valuation (c i)) ⟨i₀, mem_univ _⟩
  exact ⟨j, fun z => h (by simpa [z] using hj i₀ (mem_univ _)), fun i => (w.valuation_le_one_iff _).1 (by
    rw [map_div₀]; exact div_le_one_of_le₀ (hj i (mem_univ _)) zero_le)⟩

theorem rel (d : filtered_ring_structure_witt_verschiebung_filtration K L N) (w : ValuationSubring Ω) {ι : Type} [Fintype ι] (x : ι → Ω) (hx : ∀ i, x i ∈ L)
    (h : N < Fintype.card ι) : ∃ c : ι → Ω, (∀ i, c i ∈ K ∧ c i ∈ w) ∧ (∃ i, c i = 1) ∧ ∑ i, c i * x i = 0 := by
  classical
  obtain ⟨-, b, hb⟩ := d
  obtain ⟨g, g1, i, g2⟩ := Fintype.not_linearIndependent_iff.1 fun li : LinearIndependent K x => h.not_ge (by
    have := linearIndependent_le_span_aux' x li (Set.range b) (Set.range_subset_iff.2 fun i => hb _ (hx i))
    exact this.trans ((Fintype.card_range_le b).trans_eq (Fintype.card_fin N)))
  obtain ⟨j, ring_int_embedding, delta_x_expansion_sum⟩ := scaling w (fun i => (g i : Ω)) ⟨i, fun e => g2 (Subtype.ext e)⟩
  refine ⟨fun i => g i / g j, fun i => ⟨div_mem (g i).2 (g j).2, delta_x_expansion_sum i⟩, ⟨j, div_self ring_int_embedding⟩, ?_⟩
  simp only [div_mul_eq_mul_div, ← sum_div]
  exact div_eq_zero_iff.2 (.inl g1)

theorem exists_unit_element_in_L (d : filtered_ring_structure_witt_verschiebung_filtration K L N) {y : Ω} (h : y ∈ L) (hy : y ∈ w) : ∃ s ∈ L, (∃ a ∈ K, w.valuation a = 1 ∧ w.valuation (s - a) < 1) ∧
    ∀ O : ValuationSubring Ω, (∀ a ∈ K, a ∈ w → a ∈ O) → s ∈ O ∧ s * y ∈ O := by
  obtain ⟨c, c1, ⟨i, c2⟩, abs_le_one_cases⟩ := rel d w (fun i : Fin (N + 1) => y ^ i.1) (fun i => pow_mem h _) (by simp)
  have co : ∀ j, (∑ i : Fin (N + 1), monomial i.1 (c i)).coeff j ∈ K ∧ (∑ i : Fin (N + 1), monomial i.1 (c i)).coeff j ∈ w :=
    fun j => by
      simp only [finsetSum_coeff, coeff_monomial]
      exact ⟨sum_mem fun i _ => ite_mem.2 ⟨fun _ => (c1 i).1, fun _ => zero_mem _⟩,
        sum_mem fun i _ => ite_mem.2 ⟨fun _ => (c1 i).2, fun _ => zero_mem _⟩⟩
  obtain ⟨s, s1, s2, cancellation_mod_three⟩ := root_in_subring_closure_with_valuation K.toSubring w _ y co ⟨i, by simp [coeff_monomial, Fin.val_inj, c2]⟩
    (by simpa [eval_finsetSum] using abs_le_one_cases) hy
  exact ⟨s, (Subring.closure_le (t := L.toSubring)).2 (Set.insert_subset h d.1) s1, s2, fun O o => cancellation_mod_three O fun j =>
    o _ (co j).1 (co j).2⟩

theorem unit_mul_mem_iff {a : Ω} : w.valuation a = 1 ↔ a ≠ 0 ∧ a ∈ w ∧ a⁻¹ ∈ w := by
  rw [← w.valuation_le_one_iff, ← w.valuation_le_one_iff, map_inv₀]
  exact ⟨fun e => ⟨fun z => by simp [z] at e, by simp [e]⟩, fun ⟨z, b, c⟩ =>
    b.antisymm ((inv_le_one₀ (w.valuation.pos_iff.2 z)).1 c)⟩
theorem normed_field_ideal_divisibility {a : Ω} : w.valuation a < 1 ↔ a = 0 ∨ a⁻¹ ∉ w := by
  rw [← w.valuation_le_one_iff, map_inv₀, not_le]
  obtain rfl | z := eq_or_ne a 0
  · simp
  · rw [one_lt_inv₀ (w.valuation.pos_iff.2 z), or_iff_right z]

theorem inst_mem_setOf (d : filtered_ring_structure_witt_verschiebung_filtration K L N) {w' : ValuationSubring Ω} (e : ∀ a ∈ K, a ∈ w ↔ a ∈ w') (n : ¬ ∀ y ∈ L, y ∈ w ↔ y ∈ w') :
    ∃ s ∈ L, w.valuation s = 1 ∧ w'.valuation s < 1 ∧ ∀ O : ValuationSubring Ω, (∀ a ∈ K, a ∈ w → a ∈ O) → s ∈ O := by
  by_cases H : ∀ y ∈ L, y ∈ w → y ∈ w'
  · refine absurd (fun y a => ⟨H y a, fun b => ?_⟩) n
    obtain ⟨s, s1, ⟨c, c1, c2, abs_le_one_cases⟩, cancellation_mod_three⟩ := exists_unit_element_in_L d a b
    obtain ⟨c0, main_result_step_three, linear_bound_coefficient⟩ := unit_mul_mem_iff.1 c2
    obtain ⟨u0, -, u⟩ := unit_mul_mem_iff.1 (Z_satisfies_relation (w := w) (unit_mul_mem_iff.2 ⟨c0, (e _ c1).2 main_result_step_three, (e _ (inv_mem c1)).2 linear_bound_coefficient⟩)
      (normed_field_ideal_divisibility.2 ((normed_field_ideal_divisibility.1 abs_le_one_cases).imp_right (mt (H _ (inv_mem (sub_mem s1 (d.1 c1))))))))
    exact inv_mul_cancel_left₀ u0 y ▸ mul_mem u (cancellation_mod_three w fun a x => (e a x).2).2
  push Not at H
  obtain ⟨y, a, b, c⟩ := H
  obtain ⟨s, s1, ⟨_, -, c2, abs_le_one_cases⟩, cancellation_mod_three⟩ := exists_unit_element_in_L d a b
  refine ⟨s, s1, Z_satisfies_relation c2 abs_le_one_cases, normed_field_ideal_divisibility.2 (.inr fun i => c ?_), fun O o => (cancellation_mod_three O o).1⟩
  exact inv_mul_cancel_left₀ (unit_mul_mem_iff.1 (Z_satisfies_relation c2 abs_le_one_cases)).1 y ▸ mul_mem i (cancellation_mod_three w' fun a x => (e a x).1).2

theorem r_le_f_r {a : Ω} (h : a ∈ w) : w.valuation a ≤ 1 := (w.valuation_le_one_iff a).2 h

theorem proper_subgroup_existence : complex_factorization := by
  classical
  intro Ω _ K L N d r w f x h1 h2 h3
  choose! s s1 s2 cancellation_mod_three existence_bound_nat_param using fun i j (n : i ≠ j) => inst_mem_setOf d (fun a x => ⟨h1 i j a x, h1 j i a x⟩) (mt (h2 i j) n)
  choose t t1 t2 sum_bounded_by_next_growth using fun i k => exists_unit_element_in_L d ((h3 i).1 k).1 ((h3 i).1 k).2
  obtain ⟨h, g1, g2, eta2_over_eta3_cubed⟩ : ∃ h : Fin r → Ω, (∀ i, h i ∈ L) ∧ (∀ i, (w i).valuation (h i) = 1) ∧
      ∀ i j k, i ≠ j → (w j).valuation (h i * x i k) < 1 := by
    refine ⟨fun i => (∏ j ∈ univ.erase i, s i j) * ∏ k, t i k, fun i => mul_mem (prod_mem fun j a => s1 i j (mem_erase.1 a).1.symm)
      (prod_mem fun k _ => t1 i k), fun i => ?_, fun i j k n => ?_⟩
    · rw [map_mul, map_prod, map_prod, prod_eq_one fun j a => s2 i j (mem_erase.1 a).1.symm,
        prod_eq_one fun k _ => (t2 i k).elim fun _ e => Z_satisfies_relation e.2.1 e.2.2, mul_one]
    · simp only
      rw [← mul_prod_erase _ _ (mem_erase.2 ⟨n.symm, mem_univ j⟩), ← prod_erase_mul _ _ (mem_univ k), mul_assoc, mul_assoc,
        mul_assoc, map_mul]
      exact mul_lt_one_of_lt_of_le (cancellation_mod_three i j n) (r_le_f_r (mul_mem (prod_mem fun l a => existence_bound_nat_param i l (mem_erase.1 (mem_erase.1 a).2).1.symm _
        (h1 i j)) (mul_mem (prod_mem fun l _ => (sum_bounded_by_next_growth i l _ (h1 i j)).1) (sum_bounded_by_next_growth i k _ (h1 i j)).2)))
  by_contra! H
  obtain ⟨i₀, -⟩ := exists_ne_zero_of_sum_ne_zero (Nat.ne_zero_of_lt H)
  obtain ⟨c, c1, ⟨⟨i, k⟩, c2⟩, abs_le_one_cases⟩ := rel d (w i₀) (fun a : Σ i, Fin (f i) => h a.1 * x a.1 a.2)
    (fun a => mul_mem (g1 _) ((h3 _).1 _).1) (by simpa using H)
  refine ((h3 i).2 (fun k => c ⟨i, k⟩) (fun k => ⟨(c1 _).1, h1 _ _ _ (c1 _).1 (c1 _).2⟩) ?_ k).ne (by rw [c2, map_one])
  rw [Fintype.sum_sigma, ← add_sum_erase _ _ (mem_univ i), add_eq_zero_iff_eq_neg] at abs_le_one_cases
  simp only [mul_left_comm _ (h i), ← mul_sum] at abs_le_one_cases
  rw [← one_mul ((w i).valuation _), ← g2 i, ← map_mul, abs_le_one_cases, Valuation.map_neg, g2]
  exact (w i).valuation.map_sum_lt one_ne_zero fun j a => (w i).valuation.map_sum_lt one_ne_zero fun k _ => by
    rw [mul_comm, map_mul]
    exact mul_lt_one_of_lt_of_le (eta2_over_eta3_cubed j i k (mem_erase.1 a).1) (r_le_f_r (h1 _ _ _ (c1 _).1 (c1 _).2))

theorem nat_poly_bound_growth_bound_predicates {π : Ω} (h : valuation_subring K w π) {ι : Type} [Finite ι] (y : ι → Ω) : ∃ j : ℕ, ∀ i, π ^ j * y i ∈ w := by
  choose j hj using h.2.2.2.2
  obtain ⟨M, hM⟩ := (Set.finite_range fun i => j (y i)).bddAbove
  refine ⟨M, fun i => ?_⟩
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' (hM ⟨i, rfl⟩)
  rw [pow_add, mul_assoc]
  exact mul_mem (pow_mem ((w.valuation_le_one_iff π).1 h.2.2.1.le) a) (hj _)

theorem dual_rep [CharZero Ω] {π : Ω} (d : filtered_ring_structure_witt_verschiebung_filtration K L N) (h : valuation_subring K w π) : ∃ (n : ℕ) (e : Fin n → Ω), (∀ i, e i ∈ L) ∧ ∀ z ∈ L,
    (∀ O : ValuationSubring Ω, (∀ a ∈ K, a ∈ w → a ∈ O) → z ∈ O) → ∃ a : Fin n → Ω, (∀ i, a i ∈ K ∧ a i ∈ w) ∧ z = ∑ i, a i * e i := by
  classical
  let E := L.toIntermediateField (K := K) fun x => d.1 x.2
  let O := w.comap K.subtype
  obtain ⟨b₀, hb⟩ := d.2
  have : FiniteDimensional K (Submodule.span K (Set.range b₀)) := .span_of_finite K (Set.finite_range _)
  have : FiniteDimensional K E := Submodule.finiteDimensional_of_le (S₁ := E.toSubalgebra.toSubmodule) hb
  obtain ⟨s, b, ib⟩ := FiniteDimensional.exists_is_basis_integral O K E
  let b' := (Algebra.traceForm K E).dualBasis (traceForm_nondegenerate K E) b
  refine ⟨_, fun i => b' (s.equivFin.symm i), fun i => (b' _).2, fun z hz H => ⟨fun i => b'.repr ⟨z, hz⟩ (s.equivFin.symm i),
    fun i => ⟨(b'.repr _ _).2, ?_⟩, ?_⟩⟩
  · have int_seq_to_bounded_denom : IsIntegral O (⟨z, hz⟩ : E) := (isIntegral_algHom_iff (E.val.restrictScalars O) Subtype.val_injective).1
      (cell_lifting_data.T.integral_criterion_via_valuation_subrings_valuation_galois_descent fun O' o => H O' fun a x y => o ⟨⟨a, x⟩, y⟩)
    obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_trace (L := K) (int_seq_to_bounded_denom.mul (ib (s.equivFin.symm i))))
    simp only [b', LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply, ← ht]
    exact t.2
  · rw [s.equivFin.symm.sum_comp fun j => (b'.repr ⟨z, hz⟩ j : Ω) * b' j]
    exact (congrArg E.val (b'.sum_repr ⟨z, hz⟩)).symm.trans (by rw [map_sum]; rfl)

theorem bounded_on : refinement_generator_step := by
  intro Ω _ _ K L w π N d h θ h1 h2
  obtain ⟨n, e, e1, e2⟩ := dual_rep d h
  obtain ⟨j, hj⟩ := nat_poly_bound_growth_bound_predicates h e
  obtain ⟨l, hl⟩ := nat_poly_bound_growth_bound_predicates h fun i => θ (π ^ j * e i)
  have scale_submodule := fun j => pow_mem ((w.valuation_le_one_iff π).1 h.2.2.1.le) j
  have graph_subalgebra := pow_mem (d.1 h.1) j
  have k : ∀ a ∈ K, a ∈ w → ∀ b ∈ L, b ∈ w → θ (a * b) - a * θ b ∈ w := fun a x y b z u =>
    sub_add_cancel (θ (a * b) - a * θ b) (b * θ a) ▸ add_mem (h1 a (d.1 x) b z y u) (mul_mem u (h2 a x y))
  have key : ∀ z ∈ L, (∀ O : ValuationSubring Ω, (∀ a ∈ K, a ∈ w → a ∈ O) → z ∈ O) → π ^ (l + j) * θ z ∈ w := fun z hz H => by
    obtain ⟨a, a1, a2⟩ := e2 z hz H
    have bound_iterated := mul_mem (scale_submodule l) (k _ (pow_mem h.1 j) (scale_submodule j) z hz (H w fun _ _ => id))
    have k_leq_R_bound : π ^ l * θ (π ^ j * z) ∈ w := by
      rw [a2, mul_sum, map_sum, mul_sum]
      refine sum_mem fun i _ => ?_
      have := add_mem (mul_mem (scale_submodule l) (k _ (a1 i).1 (a1 i).2 _ (mul_mem graph_subalgebra (e1 i)) (hj i))) (mul_mem (a1 i).2 (hl i))
      rw [mul_left_comm (π ^ j)]
      convert this using 1
      ring
    convert sub_mem k_leq_R_bound bound_iterated using 1
    ring
  refine ⟨l + j, fun y a b => ?_⟩
  obtain ⟨s, s1, ⟨_, -, c2, abs_le_one_cases⟩, cancellation_mod_three⟩ := exists_unit_element_in_L d a b
  obtain ⟨s0, existence_bound_nat_param, iterated_ack_right_bound⟩ := unit_mul_mem_iff.1 (Z_satisfies_relation c2 abs_le_one_cases)
  convert mul_mem iterated_ack_right_bound (sub_mem (sub_mem (key _ (mul_mem s1 a) fun O o => (cancellation_mod_three O o).2) (mul_mem b (key s s1 fun O o => (cancellation_mod_three O o).1)))
    (mul_mem (scale_submodule (l + j)) (h1 s s1 y a existence_bound_nat_param b))) using 1
  field_simp
  ring

end almost_complex_lattice_automorphic.derivations_valuations_frobenius.P
