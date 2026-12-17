import Proofs.coordinate_derivations_basis

noncomputable section

open MvPolynomial bounded_height_framework.V.extended_scheme_height_properties

namespace bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain.witt_vector_dual_submodule

variable {k K : Type} [Field k] [Field K] [Algebra k K]

section LocalRing

variable {Y : presentation_data_descent_data_frobenius_lifting k K} {b : Fin (Y.M + 1)} {q : PrimeSpectrum (Y.invert_coordinate b)}

private theorem product_not_in_prime_ideal {s t : Y.invert_coordinate b} (hs : s ∉ q.asIdeal) (ht : t ∉ q.asIdeal) :
    s * t ∉ q.asIdeal := fun h => (q.isPrime.mem_or_mem h).elim hs ht

private theorem mul_closed_in_local_ring {y w : K} (hy : y ∈ Y.germ_image_set b q) (hw : w ∈ Y.germ_image_set b q) :
    y * w ∈ Y.germ_image_set b q := by
  obtain ⟨s, hs, hsy⟩ := hy
  obtain ⟨t, ht, h_const_apply⟩ := hw
  refine ⟨s * t, product_not_in_prime_ideal hs ht, ?_⟩
  have e : ((s * t : Y.invert_coordinate b) : K) * (y * w) = ((s : K) * y) * ((t : K) * w) := by
    rw [MulMemClass.coe_mul]; ring
  rw [e]
  exact mul_mem hsy h_const_apply

private theorem add_closed_in_local_ring {y w : K} (hy : y ∈ Y.germ_image_set b q) (hw : w ∈ Y.germ_image_set b q) :
    y + w ∈ Y.germ_image_set b q := by
  obtain ⟨s, hs, hsy⟩ := hy
  obtain ⟨t, ht, h_const_apply⟩ := hw
  refine ⟨s * t, product_not_in_prime_ideal hs ht, ?_⟩
  have e : ((s * t : Y.invert_coordinate b) : K) * (y + w) =
      (t : K) * ((s : K) * y) + (s : K) * ((t : K) * w) := by
    rw [MulMemClass.coe_mul]; ring
  rw [e]
  exact add_mem (mul_mem t.2 hsy) (mul_mem s.2 h_const_apply)

private theorem neg_closed_in_local_ring {y : K} (hy : y ∈ Y.germ_image_set b q) : -y ∈ Y.germ_image_set b q := by
  obtain ⟨s, hs, hsy⟩ := hy
  exact ⟨s, hs, by rw [mul_neg]; exact neg_mem hsy⟩

variable (Y b q) in
private def local_ring_subring : Subring K where
  carrier := Y.germ_image_set b q
  mul_mem' := mul_closed_in_local_ring
  one_mem' := ring_element_in_localization Y b q (one_mem _)
  add_mem' := add_closed_in_local_ring
  zero_mem' := ring_element_in_localization Y b q (zero_mem _)
  neg_mem' := neg_closed_in_local_ring

private theorem subring_membership_iff {y : K} : y ∈ local_ring_subring Y b q ↔ y ∈ Y.germ_image_set b q := Iff.rfl

private theorem sub_closed_in_local_ring {y w : K} (hy : y ∈ Y.germ_image_set b q) (hw : w ∈ Y.germ_image_set b q) :
    y - w ∈ Y.germ_image_set b q := by
  rw [sub_eq_add_neg]; exact add_closed_in_local_ring hy (neg_closed_in_local_ring hw)

private theorem denominator_clearing_witt_vector_dual_submodule {ι : Type} [Finite ι] (y : ι → K)
    (hy : ∀ i, y i ∈ Y.germ_image_set b q) :
    ∃ t : Y.invert_coordinate b, t ∉ q.asIdeal ∧ ∀ i, (t : K) * y i ∈ Y.invert_coordinate b := by
  classical
  have := Fintype.ofFinite ι
  choose s hs hsy using hy
  refine ⟨∏ i, s i, fun h => ?_, fun i => ?_⟩
  · exact (q.asIdeal.primeCompl.prod_mem fun i _ => hs i) h
  · rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    have e : (((∏ j ∈ Finset.univ.erase i, s j) * s i : Y.invert_coordinate b) : K) * y i =
        ((∏ j ∈ Finset.univ.erase i, s j : Y.invert_coordinate b) : K) * ((s i : K) * y i) := by
      rw [MulMemClass.coe_mul]; ring
    rw [e]
    exact mul_mem (Subtype.prop _) (hsy i)

private theorem derivation_preserves_local_ring_witt_vector_dual_submodule (E : Derivation k K K) (hE : ∀ y ∈ Y.invert_coordinate b, E y ∈ Y.invert_coordinate b)
    {y : K} (hy : y ∈ Y.germ_image_set b q) : E y ∈ Y.germ_image_set b q := by
  obtain ⟨s, hs, hsy⟩ := hy
  refine ⟨s * s, product_not_in_prime_ideal hs hs, ?_⟩
  have e : ((s * s : Y.invert_coordinate b) : K) * E y =
      (s : K) * E ((s : K) * y) - E (s : K) * ((s : K) * y) := by
    rw [E.leibniz, smul_eq_mul, smul_eq_mul, MulMemClass.coe_mul]; ring
  rw [e]
  exact sub_mem (mul_mem s.2 (hE _ hsy)) (mul_mem (hE _ s.2) hsy)

private theorem derivation_preserves_subring_from_generators (E : Derivation k K K)
    (hE : ∀ i, E (Y.x i / Y.x b) ∈ Y.invert_coordinate b) : ∀ y ∈ Y.invert_coordinate b, E y ∈ Y.invert_coordinate b := by
  intro y hy
  have hy' : y ∈ Algebra.adjoin k (Set.range fun i => Y.x i / Y.x b) := hy
  clear hy
  induction hy' using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hE i
  | algebraMap r => rw [E.map_algebraMap]; exact zero_mem _
  | add x w _ _ hx hw => rw [map_add]; exact add_mem hx hw
  | mul x w hx' hw' hx hw =>
    have hx'' : x ∈ Y.invert_coordinate b := hx'
    have hw'' : w ∈ Y.invert_coordinate b := hw'
    rw [E.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx'' hw) (mul_mem hw'' hx)

private theorem mem_witt_vector_char {J : Submodule (Y.invert_coordinate b) K} {w : derivation_with_scalar_type k K} :
    w ∈ derivation_stabilizing_submodule Y b J ↔ (∀ y ∈ Y.invert_coordinate b, w.1 y ∈ Y.invert_coordinate b) ∧ (∀ h ∈ J, w.1 h ∈ J) ∧
      w.2 + w.1 (Y.x b) / Y.x b ∈ Y.invert_coordinate b := Iff.rfl

end LocalRing

private theorem derivation_of_product {ι : Type} (E : Derivation k K K) {z : ι → K} (hz : ∀ i, z i ≠ 0)
    (a : ι → ℕ) (S : Finset ι) :
    E (∏ i ∈ S, z i ^ a i) = (∑ i ∈ S, (a i : K) * (E (z i) / z i)) * ∏ i ∈ S, z i ^ a i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, E.leibniz, ih, E.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul]
    have h_val_cj_eq_cprime := hz j
    rcases Nat.eq_zero_or_pos (a j) with h | h
    · simp only [h, Nat.cast_zero, zero_mul, zero_add, pow_zero, one_mul, mul_zero, add_zero]
    · obtain ⟨r, hr⟩ : ∃ r, a j = r + 1 := ⟨a j - 1, by omega⟩
      simp only [hr, Nat.add_sub_cancel, pow_succ, Nat.cast_add, Nat.cast_one]
      field_simp
      ring

variable [CharZero k] {n s d : ℕ} {Y₀ Y : presentation_data_descent_data_frobenius_lifting k K} {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k}
  {b₀ : Fin (Y₀.M + 1)} {b : Fin (Y.M + 1)} {q : PrimeSpectrum (Y.invert_coordinate b)} {z : Fin n → K}
  {a : Fin n → ℕ} {l : Fin s}

omit [CharZero k] in
private theorem partial_derivative_of_monomial (hz : ∀ i, z i ≠ 0) (D : Derivation k K K) (m : Fin n)
    (hD : ∀ i, D (z i) = if i = m then 1 else 0) :
    nonzero_component_or_one z a m * D (∏ i, z i ^ a i) = (a m : K) * ∏ i, z i ^ a i := by
  rw [derivation_of_product D hz a, ← mul_assoc]
  congr 1
  simp only [hD, ite_div, one_div, zero_div, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  unfold nonzero_component_or_one
  split_ifs with h
  · field_simp [hz m]
  · have h0 : a m = 0 := by omega
    simp [h0]

omit [CharZero k] in
private theorem witt_component_in_local_ring (hloc : kaehler_smoothness_witness_condition Y₀ Y g d b₀ b q z a l) (m : Fin n) :
    nonzero_component_or_one z a m ∈ Y.germ_image_set b q := by
  unfold nonzero_component_or_one
  split_ifs
  · exact (hloc.1 m).1
  · exact ring_element_in_localization Y b q (one_mem _)

omit [CharZero k] in
private theorem denominator_nonzero_witt_vector_dual_submodule (hloc : kaehler_smoothness_witness_condition Y₀ Y g d b₀ b q z a l) :
    eval_poly_divided_by_power Y₀ g d b₀ l ≠ 0 :=
  div_ne_zero hloc.2.2.1 (pow_ne_zero _ (Y₀.x_ne b₀))

omit [CharZero k] in
private theorem monomial_product_nonzero_witt_vector_dual_submodule (hloc : kaehler_smoothness_witness_condition Y₀ Y g d b₀ b q z a l) :
    ∏ i, z i ^ a i ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hloc.1 i).2.1

omit [CharZero k] in
private theorem scaled_partial_derivative_in_local_ring (hloc : kaehler_smoothness_witness_condition Y₀ Y g d b₀ b q z a l)
    (D : Derivation k K K) (m : Fin n) (hD : ∀ i, D (z i) = if i = m then 1 else 0)
    (closed_under_d : ∀ w ∈ Y.germ_image_set b q, D w ∈ Y.germ_image_set b q) (l' : Fin s) :
    nonzero_component_or_one z a m * D (eval_poly_divided_by_power Y₀ g d b₀ l') / eval_poly_divided_by_power Y₀ g d b₀ l ∈ Y.germ_image_set b q := by
  have rational_in_zmultiples_implies_zero := denominator_nonzero_witt_vector_dual_submodule hloc
  have hπ := monomial_product_nonzero_witt_vector_dual_submodule hloc
  have h_val_bound_6 := partial_derivative_of_monomial (a := a) (fun i => (hloc.1 i).2.1) D m hD
  obtain ⟨u, hu, hfu⟩ : ∃ u ∈ Y.germ_image_set b q, eval_poly_divided_by_power Y₀ g d b₀ l' = u * ∏ i, z i ^ a i :=
    ⟨_, hloc.2.2.2.2 l', (div_mul_cancel₀ _ hπ).symm⟩
  obtain ⟨w, hw, h_val_lt_one_17⟩ : ∃ w ∈ Y.germ_image_set b q, ∏ i, z i ^ a i = w * eval_poly_divided_by_power Y₀ g d b₀ l :=
    ⟨_, hloc.2.2.2.1, (div_mul_cancel₀ _ rational_in_zmultiples_implies_zero).symm⟩
  have e : nonzero_component_or_one z a m * D (eval_poly_divided_by_power Y₀ g d b₀ l') / eval_poly_divided_by_power Y₀ g d b₀ l =
      ((a m : K) * u + nonzero_component_or_one z a m * D u) * w := by
    rw [hfu, D.leibniz, smul_eq_mul, smul_eq_mul]
    have e2 : nonzero_component_or_one z a m * (u * D (∏ i, z i ^ a i) + (∏ i, z i ^ a i) * D u) =
        u * (nonzero_component_or_one z a m * D (∏ i, z i ^ a i)) +
          (∏ i, z i ^ a i) * (nonzero_component_or_one z a m * D u) := by
      ring
    rw [e2, h_val_bound_6, h_val_lt_one_17]
    field_simp
  rw [e]
  refine mul_closed_in_local_ring (add_closed_in_local_ring (mul_closed_in_local_ring ?_ hu) (mul_closed_in_local_ring (witt_component_in_local_ring hloc m)
    (closed_under_d u hu))) hw
  exact ring_element_in_localization Y b q (natCast_mem _ _)

omit [CharZero k] in
private theorem quotient_by_monomial_in_local_ring (hloc : kaehler_smoothness_witness_condition Y₀ Y g d b₀ b q z a l) {h : K}
    (hh : h ∈ span_of_eval_divided_by_power Y₀ Y g d b₀ b) : h / ∏ i, z i ^ a i ∈ Y.germ_image_set b q := by
  have hh' : h ∈ Submodule.span (Y.invert_coordinate b) (Set.range (eval_poly_divided_by_power Y₀ g d b₀)) := hh
  clear hh
  induction hh' using Submodule.span_induction with
  | mem x hx => obtain ⟨l', rfl⟩ := hx; exact hloc.2.2.2.2 l'
  | zero => rw [zero_div]; exact ring_element_in_localization Y b q (zero_mem _)
  | add x w _ _ hx hw => rw [add_div]; exact add_closed_in_local_ring hx hw
  | smul r x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]
    exact mul_closed_in_local_ring (ring_element_in_localization Y b q r.2) hx

omit [CharZero k] in
private theorem derivation_preserves_witt_vector_dual_submodule (E : Derivation k K K) (hE : ∀ y ∈ Y.invert_coordinate b, E y ∈ Y.invert_coordinate b)
    (hgen : ∀ l', E (eval_poly_divided_by_power Y₀ g d b₀ l') ∈ span_of_eval_divided_by_power Y₀ Y g d b₀ b) :
    ∀ h ∈ span_of_eval_divided_by_power Y₀ Y g d b₀ b, E h ∈ span_of_eval_divided_by_power Y₀ Y g d b₀ b := by
  intro h hh
  have hh' : h ∈ Submodule.span (Y.invert_coordinate b) (Set.range (eval_poly_divided_by_power Y₀ g d b₀)) := hh
  clear hh
  induction hh' using Submodule.span_induction with
  | mem x hx => obtain ⟨l', rfl⟩ := hx; exact hgen l'
  | zero => rw [map_zero]; exact zero_mem _
  | add x w _ _ hx hw => rw [map_add]; exact add_mem hx hw
  | smul r x hx' hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, E.leibniz, smul_eq_mul, smul_eq_mul, mul_comm x]
    have hx'' : x ∈ span_of_eval_divided_by_power Y₀ Y g d b₀ b := hx'
    exact add_mem ((span_of_eval_divided_by_power Y₀ Y g d b₀ b).smul_mem r hx)
      ((span_of_eval_divided_by_power Y₀ Y g d b₀ b).smul_mem ⟨E r, hE r r.2⟩ hx'')

private theorem log_derivative_in_local_ring (hloc : kaehler_smoothness_witness_condition Y₀ Y g d b₀ b q z a l) (E : Derivation k K K)
    (h_special_derivation : ∀ y ∈ Y.invert_coordinate b, E y ∈ Y.invert_coordinate b)
    (h_nonneg_product_15 : ∀ h ∈ span_of_eval_divided_by_power Y₀ Y g d b₀ b, E h ∈ span_of_eval_divided_by_power Y₀ Y g d b₀ b) (m : Fin n)
    (ham : 0 < a m) : E (z m) / z m ∈ Y.germ_image_set b q := by
  classical
  have hz : ∀ i, z i ≠ 0 := fun i => (hloc.1 i).2.1
  have h_xj_in_o : ∀ i, z i ∈ Y.germ_image_set b q := fun i => (hloc.1 i).1
  have h_existence : ∀ y ∈ Y.germ_image_set b q, E y ∈ Y.germ_image_set b q := fun y hy => derivation_preserves_local_ring_witt_vector_dual_submodule E h_special_derivation hy
  have rational_in_zmultiples_implies_zero := denominator_nonzero_witt_vector_dual_submodule hloc
  have hπ := monomial_product_nonzero_witt_vector_dual_submodule hloc
  obtain ⟨w, hw, h_val_lt_one_17⟩ : ∃ w ∈ Y.germ_image_set b q, ∏ i, z i ^ a i = w * eval_poly_divided_by_power Y₀ g d b₀ l :=
    ⟨_, hloc.2.2.2.1, (div_mul_cancel₀ _ rational_in_zmultiples_implies_zero).symm⟩
  have hfl : eval_poly_divided_by_power Y₀ g d b₀ l ∈ span_of_eval_divided_by_power Y₀ Y g d b₀ b := Submodule.subset_span ⟨l, rfl⟩
  have h1 : E (∏ i, z i ^ a i) / ∏ i, z i ^ a i ∈ Y.germ_image_set b q := by
    have e : E (∏ i, z i ^ a i) = E w * eval_poly_divided_by_power Y₀ g d b₀ l + w * E (eval_poly_divided_by_power Y₀ g d b₀ l) := by
      rw [h_val_lt_one_17, E.leibniz, smul_eq_mul, smul_eq_mul]; ring
    have e2 : E (∏ i, z i ^ a i) / ∏ i, z i ^ a i = E w * (eval_poly_divided_by_power Y₀ g d b₀ l / ∏ i, z i ^ a i) +
        w * (E (eval_poly_divided_by_power Y₀ g d b₀ l) / ∏ i, z i ^ a i) := by
      rw [e]; ring
    rw [e2]
    exact add_closed_in_local_ring (mul_closed_in_local_ring (h_existence w hw) (hloc.2.2.2.2 l))
      (mul_closed_in_local_ring hw (quotient_by_monomial_in_local_ring hloc (h_nonneg_product_15 _ hfl)))
  rw [derivation_of_product E hz a Finset.univ, mul_div_assoc, div_self hπ, mul_one] at h1
  have h_prime_ideal_2 : ∏ j ∈ Finset.univ.erase m, z j ∈ Y.germ_image_set b q :=
    subring_membership_iff.mp (prod_mem fun j _ => subring_membership_iff.mpr (h_xj_in_o j))
  have h2 := mul_closed_in_local_ring h1 h_prime_ideal_2
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m), add_mul, Finset.sum_mul] at h2
  have h3 : ∑ i ∈ Finset.univ.erase m, (a i : K) * (E (z i) / z i) *
      ∏ j ∈ Finset.univ.erase m, z j ∈ Y.germ_image_set b q := by
    refine subring_membership_iff.mp (sum_mem fun i hi => subring_membership_iff.mpr ?_)
    have e : (a i : K) * (E (z i) / z i) * ∏ j ∈ Finset.univ.erase m, z j =
        (a i : K) * E (z i) * ∏ j ∈ (Finset.univ.erase m).erase i, z j := by
      rw [← Finset.mul_prod_erase _ _ hi]
      field_simp [hz i]
    rw [e]
    refine mul_closed_in_local_ring (mul_closed_in_local_ring (ring_element_in_localization Y b q (natCast_mem _ _))
      (h_existence _ (h_xj_in_o i))) ?_
    exact subring_membership_iff.mp (prod_mem fun j _ => subring_membership_iff.mpr (h_xj_in_o j))
  have h4 : (a m : K) * E (z m) * (∏ j ∈ Finset.univ.erase m, z j) / z m ∈ Y.germ_image_set b q := by
    have := sub_closed_in_local_ring h2 h3
    convert this using 1
    field_simp [hz m]
    ring
  have h5 := (hloc.1 m).2.2 _ (mul_closed_in_local_ring (ring_element_in_localization Y b q (natCast_mem _ _))
    (h_existence _ (h_xj_in_o m))) h4
  have ha0 : (a m : K) ≠ 0 := by
    rw [← map_natCast (algebraMap k K)]
    exact (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr ham.ne')
  have hinv : ((a m : K))⁻¹ ∈ Y.germ_image_set b q := by
    refine ring_element_in_localization Y b q ?_
    rw [← map_natCast (algebraMap k K), ← map_inv₀]
    exact Subalgebra.algebraMap_mem _ _
  have := mul_closed_in_local_ring hinv h5
  convert this using 1
  field_simp

theorem witt_basis_construction (hK : has_transcendence_basis k K n) (hloc : kaehler_smoothness_witness_condition Y₀ Y g d b₀ b q z a l) :
    ∃ (D : Fin n → Derivation k K K) (v : Module.Basis (Fin (n + 1)) K (derivation_with_scalar_type k K)),
      (∀ m i, D m (z i) = if i = m then 1 else 0) ∧
      (∀ m, ∀ w ∈ Y.germ_image_set b q, D m w ∈ Y.germ_image_set b q) ∧
      ⇑v = extended_basis_from_derivations (nonzero_component_or_one z a) D (Y.x b) ∧
      (∀ (E : Derivation k K K) (c : K), v.repr (E, c) 0 = c + E (Y.x b) / Y.x b ∧
        ∀ m : Fin n, v.repr (E, c) m.succ = E (z m) / nonzero_component_or_one z a m) ∧
      (∀ m, ∃ t : Y.invert_coordinate b, t ∉ q.asIdeal ∧
        (t : K) • v m ∈ derivation_stabilizing_submodule Y b (span_of_eval_divided_by_power Y₀ Y g d b₀ b)) ∧
      ∀ w ∈ derivation_stabilizing_submodule Y b (span_of_eval_divided_by_power Y₀ Y g d b₀ b), ∀ m, v.repr w m ∈ Y.germ_image_set b q := by
  classical
  obtain ⟨D, hD, closed_under_d, hsum⟩ := coordinate_derivations_existence hK hloc
  have hζ : ∀ m, nonzero_component_or_one z a m ≠ 0 := fun m => by
    unfold nonzero_component_or_one
    split_ifs
    exacts [(hloc.1 m).2.1, one_ne_zero]
  obtain ⟨v, fatou_component, h_divisibility_4⟩ := basis_repr_formula hζ hD hsum
  refine ⟨D, v, hD, closed_under_d, fatou_component, h_divisibility_4, fun m => ?_, fun w hw m => ?_⟩
  · refine Fin.cases ?_ (fun m => ?_) m
    · refine ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h), ?_⟩
      rw [fatou_component, extended_basis_from_derivations, Fin.cons_zero, OneMemClass.coe_one, one_smul]
      refine mem_witt_vector_char.mpr ⟨fun _ _ => zero_mem _, fun _ _ => zero_mem _, ?_⟩
      simp only [Derivation.zero_apply, zero_div, add_zero]
      exact one_mem _
    · obtain ⟨t₁, ht₁, h₁⟩ := denominator_clearing_witt_vector_dual_submodule (q := q)
        (fun i : Fin (Y.M + 1) => nonzero_component_or_one z a m * D m (Y.x i / Y.x b))
        (fun i => mul_closed_in_local_ring (witt_component_in_local_ring hloc m)
          (closed_under_d m _ (ring_element_in_localization Y b q (div_x_b_mem_fractional_ideal Y b i))))
      obtain ⟨t₂, ht₂, h₂⟩ := denominator_clearing_witt_vector_dual_submodule (q := q)
        (fun l' : Fin s => nonzero_component_or_one z a m * D m (eval_poly_divided_by_power Y₀ g d b₀ l') / eval_poly_divided_by_power Y₀ g d b₀ l)
        (scaled_partial_derivative_in_local_ring hloc (D m) m (hD m) (closed_under_d m))
      refine ⟨t₁ * t₂, product_not_in_prime_ideal ht₁ ht₂, ?_⟩
      have hE : ∀ y ∈ Y.invert_coordinate b,
          (((t₁ * t₂ : Y.invert_coordinate b) : K) • nonzero_component_or_one z a m • D m) y ∈ Y.invert_coordinate b := by
        refine derivation_preserves_subring_from_generators _ fun i => ?_
        have e : (((t₁ * t₂ : Y.invert_coordinate b) : K) • nonzero_component_or_one z a m • D m) (Y.x i / Y.x b) =
            (t₂ : K) * ((t₁ : K) * (nonzero_component_or_one z a m * D m (Y.x i / Y.x b))) := by
          simp only [Derivation.smul_apply, smul_eq_mul, MulMemClass.coe_mul]; ring
        rw [e]
        exact mul_mem t₂.2 (h₁ i)
      have rational_in_zmultiples_implies_zero := denominator_nonzero_witt_vector_dual_submodule hloc
      rw [fatou_component, extended_basis_from_derivations, Fin.cons_succ, Prod.smul_mk]
      refine mem_witt_vector_char.mpr ⟨hE, derivation_preserves_witt_vector_dual_submodule _ hE fun l' => ?_, ?_⟩
      · have e : (((t₁ * t₂ : Y.invert_coordinate b) : K) • nonzero_component_or_one z a m • D m) (eval_poly_divided_by_power Y₀ g d b₀ l') =
            ((t₁ : K) * ((t₂ : K) * (nonzero_component_or_one z a m * D m (eval_poly_divided_by_power Y₀ g d b₀ l') /
              eval_poly_divided_by_power Y₀ g d b₀ l))) * eval_poly_divided_by_power Y₀ g d b₀ l := by
          simp only [Derivation.smul_apply, smul_eq_mul, MulMemClass.coe_mul]
          field_simp
        rw [e]
        exact (span_of_eval_divided_by_power Y₀ Y g d b₀ b).smul_mem ⟨_, mul_mem t₁.2 (h₂ l')⟩
          (Submodule.subset_span ⟨l, rfl⟩)
      · have e : ((t₁ * t₂ : Y.invert_coordinate b) : K) • -(nonzero_component_or_one z a m * D m (Y.x b) / Y.x b) +
            (((t₁ * t₂ : Y.invert_coordinate b) : K) • nonzero_component_or_one z a m • D m) (Y.x b) / Y.x b = 0 := by
          simp only [Derivation.smul_apply, smul_eq_mul]; ring
        rw [e]
        exact zero_mem _
  · obtain ⟨E, c⟩ := w
    obtain ⟨h_special_derivation, h_nonneg_product_15, trunc_error_bound_2⟩ := mem_witt_vector_char.mp hw
    refine Fin.cases ?_ (fun m => ?_) m
    · rw [(h_divisibility_4 E c).1]
      exact ring_element_in_localization Y b q trunc_error_bound_2
    · rw [(h_divisibility_4 E c).2 m]
      unfold nonzero_component_or_one
      split_ifs with ham
      · exact log_derivative_in_local_ring hloc E h_special_derivation h_nonneg_product_15 m ham
      · rw [div_one]
        exact derivation_preserves_local_ring_witt_vector_dual_submodule E h_special_derivation (hloc.1 m).1

end bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain.witt_vector_dual_submodule
