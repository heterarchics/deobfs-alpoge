import Proofs.seminorm_closure_implications

noncomputable section

open scoped LaurentSeries
open MvPolynomial

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.hahn_series_coefficient_bounds
open coefficient_bundle

variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g : ℕ}

private theorem hahn_map_composition (C : step_function_structure_matrix_step_filtration_foundations R g) (ρ : R →+* R') (σ : R' →+* R'') :
    (C.map ρ).map σ = C.map (σ.comp ρ) := by
  simp only [step_function_structure_matrix_step_filtration_foundations.map]
  congr 1

private def power_series_map_add_monoid_hom (ρ : R →+* R') : R⸨X⸩ →+* R'⸨X⸩ where
  toFun y := y.map ρ
  map_one' := by
    ext n
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_one]
    split_ifs <;> simp
  map_mul' _ _ := HahnSeries.map_mul ρ.toNonUnitalRingHom
  map_zero' := by ext; simp
  map_add' _ _ := HahnSeries.map_add ρ.toAddMonoidHom

private theorem hahn_map_coeff (ρ : R →+* R') (y : R⸨X⸩) (n : ℤ) :
    (power_series_map_add_monoid_hom ρ y).coeff n = ρ (y.coeff n) :=
  HahnSeries.map_coeff y ρ n

private theorem hahn_map_smul (ρ : R →+* R') (a : R) (y : R⸨X⸩) :
    power_series_map_add_monoid_hom ρ (a • y) = ρ a • power_series_map_add_monoid_hom ρ y := by
  ext n
  simp [hahn_map_coeff, HahnSeries.coeff_smul]

private def hahn_correction_term (C : step_function_structure_matrix_step_filtration_foundations R g) (i j : ℕ) : R⸨X⸩ :=
  C.f i * C.f j - ∑ l ∈ Finset.range (i + j + 4 * g + 1), (C.f i * C.f j).coeff (-(l : ℤ)) • C.f l

private theorem matrix_map_commutes_hahn_series_coefficient_bounds (C : step_function_structure_matrix_step_filtration_foundations R g) (ρ : R →+* R') (i j : ℕ) :
    hahn_correction_term (C.map ρ) i j = power_series_map_add_monoid_hom ρ (hahn_correction_term C i j) := by
  have hf : ∀ l, (C.map ρ).f l = power_series_map_add_monoid_hom ρ (C.f l) := fun _ => rfl
  simp only [hahn_correction_term, hf, ← map_mul, map_sub, map_sum, hahn_map_smul, hahn_map_coeff]

private theorem coeff_vanishes_below_degree_hahn_series_coefficient_bounds_2 {C : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.good_hypotheses) (i : ℕ) {n : ℤ}
    (hn : n < -((i + 2 * g : ℕ) : ℤ)) : (C.f i).coeff n = 0 := by
  by_cases hi : i ∈ C.cardinality_delta_norm_bounds
  · rw [hC.zero i hi]
    rfl
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨n.natAbs, by omega⟩
  have hm : m ∉ C.cardinality_delta_norm_bounds := fun h => by
    have := (hC.range m h).2
    push_cast at hn
    omega
  rw [hC.valuation_subring_span_decomposition i hi m hm]
  split_ifs with h
  · push_cast at hn
    omega
  · rfl

private theorem product_coeff_vanishes_large_degree {C : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.good_hypotheses) (i j l : ℕ)
    (hl : i + j + 4 * g < l) : (C.f i * C.f j).coeff (-(l : ℤ)) = 0 := by
  have hi : (((-((i + 2 * g : ℕ) : ℤ)) : ℤ) : WithTop ℤ) ≤ (C.f i).orderTop :=
    HahnSeries.le_orderTop_iff_forall.2 fun n hn =>
      coeff_vanishes_below_degree_hahn_series_coefficient_bounds_2 hC i (by exact_mod_cast hn)
  have hj : (((-((j + 2 * g : ℕ) : ℤ)) : ℤ) : WithTop ℤ) ≤ (C.f j).orderTop :=
    HahnSeries.le_orderTop_iff_forall.2 fun n hn =>
      coeff_vanishes_below_degree_hahn_series_coefficient_bounds_2 hC j (by exact_mod_cast hn)
  apply HahnSeries.coeff_eq_zero_of_lt_orderTop
  refine lt_of_lt_of_le ?_ (le_trans (add_le_add hi hj) HahnSeries.orderTop_add_le_mul)
  rw [← WithTop.coe_add, WithTop.coe_lt_coe]
  push_cast
  omega

private theorem span_element_finite_expansion {C : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.good_hypotheses) {y : R⸨X⸩}
    (hy : y ∈ Submodule.span R (Set.range C.f)) (K : ℕ)
    (hK : ∀ l, K ≤ l → l ∉ C.cardinality_delta_norm_bounds → y.coeff (-(l : ℤ)) = 0) :
    y = ∑ l ∈ Finset.range K, y.coeff (-(l : ℤ)) • C.f l := by
  classical
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hy
  have log_height_bound : ∀ l : ℕ, y.coeff (-(l : ℤ)) • C.f l = c l • C.f l := by
    intro l
    by_cases hl : l ∈ C.cardinality_delta_norm_bounds
    · simp [hC.zero l hl]
    congr 1
    rw [← hc, Finsupp.sum, HahnSeries.coeff_sum]
    simp only [HahnSeries.coeff_smul, smul_eq_mul]
    rw [Finset.sum_eq_single l]
    · simp [hC.valuation_subring_span_decomposition l hl l hl]
    · intro m _ hml
      by_cases hm : m ∈ C.cardinality_delta_norm_bounds
      · simp [hC.zero m hm]
      · rw [hC.valuation_subring_span_decomposition m hm l hl]
        simp [Ne.symm hml]
    · intro hl'
      simp [Finsupp.notMem_support_iff.1 hl']
  calc y = ∑ l ∈ c.support, y.coeff (-(l : ℤ)) • C.f l := by
        conv_lhs => rw [← hc]
        rw [Finsupp.sum]
        exact Finset.sum_congr rfl fun l _ => (log_height_bound l).symm
    _ = ∑ l ∈ c.support ∪ Finset.range K, y.coeff (-(l : ℤ)) • C.f l := by
        refine Finset.sum_subset Finset.subset_union_left fun l _ hl => ?_
        rw [log_height_bound, Finsupp.notMem_support_iff.1 hl, zero_smul]
    _ = ∑ l ∈ Finset.range K, y.coeff (-(l : ℤ)) • C.f l := by
        refine (Finset.sum_subset Finset.subset_union_right fun l _ hl => ?_).symm
        by_cases hg : l ∈ C.cardinality_delta_norm_bounds
        · rw [hC.zero l hg, smul_zero]
        · rw [hK l (by simpa using hl) hg, zero_smul]

private theorem matrix_entry_vanishes {C : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.good_hypotheses) (i j : ℕ) :
    hahn_correction_term C i j = 0 := by
  rw [hahn_correction_term, sub_eq_zero]
  exact span_element_finite_expansion hC (hC.mul i j) _ fun l hl _ =>
    product_coeff_vanishes_large_degree hC i j l (by omega)

private def obstruction_set (C : step_function_structure_matrix_step_filtration_foundations R g) {N : ℕ} (co : Fin N → ℕ × ℤ) (v : Fin N → R) : Set R :=
  {a | (∃ i j n, a = (hahn_correction_term C i j).coeff n) ∨
    (∃ j i, j ∉ C.cardinality_delta_norm_bounds ∧ i ∉ C.cardinality_delta_norm_bounds ∧ a = (C.f j).coeff (-(i : ℤ)) - if i = j then 1 else 0) ∨
    ∃ k, a = C.pad_with_one co k - v k}

private theorem obstruction_set_vanishing_iff (C : step_function_structure_matrix_step_filtration_foundations R g) {N : ℕ} (co : Fin N → ℕ × ℤ)
    (v : Fin N → R) (σ : R →+* R') :
    (∀ a ∈ obstruction_set C co v, σ a = 0) ↔ (∀ i j, hahn_correction_term (C.map σ) i j = 0) ∧
      (∀ j ∉ C.cardinality_delta_norm_bounds, ∀ i ∉ C.cardinality_delta_norm_bounds, ((C.map σ).f j).coeff (-(i : ℤ)) = if i = j then 1 else 0) ∧
      ∀ k, (C.map σ).pad_with_one co k = σ (v k) := by
  have hf : ∀ j n, ((C.map σ).f j).coeff n = σ ((C.f j).coeff n) := fun j n => HahnSeries.map_coeff (C.f j) σ n
  have co_intertwining : ∀ k, (C.map σ).pad_with_one co k = σ (C.pad_with_one co k) := fun k => HahnSeries.map_coeff _ σ _
  constructor
  · intro h
    refine ⟨fun i j => ?_, fun j hj i hi => ?_, fun k => ?_⟩
    · ext n
      rw [matrix_map_commutes_hahn_series_coefficient_bounds, hahn_map_coeff, h _ (Or.inl ⟨i, j, n, rfl⟩), HahnSeries.coeff_zero]
    · have := h _ (Or.inr (Or.inl ⟨j, i, hj, hi, rfl⟩))
      rw [map_sub, sub_eq_zero] at this
      rw [hf, this]
      split_ifs <;> simp
    · have := h _ (Or.inr (Or.inr ⟨k, rfl⟩))
      rw [map_sub, sub_eq_zero] at this
      rw [co_intertwining, this]
  · rintro ⟨h₁, h₂, h₃⟩ a (⟨i, j, n, rfl⟩ | ⟨j, i, hj, hi, rfl⟩ | ⟨k, rfl⟩)
    · rw [← hahn_map_coeff, ← matrix_map_commutes_hahn_series_coefficient_bounds, h₁, HahnSeries.coeff_zero]
    · rw [map_sub, ← hf, h₂ j hj i hi]
      split_ifs <;> simp
    · rw [map_sub, ← co_intertwining, h₃, sub_self]

private theorem seminorm_bound_preserved_under_map (σ : R →+* R') (ν : RingSeminorm R') (ν' : RingSeminorm R)
    (hν : ∀ a, ν' a = ν (σ a)) {s : ℕ} {y : R⸨X⸩} (h : bounded_by_m ν' s y) : bounded_by_m ν s (power_series_map_add_monoid_hom σ y) :=
  ⟨fun n hn => by rw [hahn_map_coeff, h.1 n hn, map_zero],
    fun w => by rw [hahn_map_coeff, ← hν]; exact h.2 w⟩

private def preimage_indices (σ : R →+* R') (ν : RingSeminorm R') : RingSeminorm R where
  toFun a := ν (σ a)
  map_zero' := by simp
  add_le' a b := by simp only [map_add]; exact map_add_le_add ν _ _
  neg' a := by simp only [map_neg]; exact map_neg_eq_map ν _
  mul_le' a b := by simp only [map_mul]; exact map_mul_le_mul ν _ _

theorem main_implication_chain_2 : compound_implication_two := by
  intro _ diophantine_approximation_property_main_result g N S co hg hS co_intertwining
  classical
  let J : Ideal (MvPolynomial (Option (Fin N)) ℤ) :=
    Ideal.span {(small g : MvPolynomial (Option (Fin N)) ℤ) * X none - 1}
  let R₁ := MvPolynomial (Option (Fin N)) ℤ ⧸ J
  let t₁ : R₁ := Ideal.Quotient.mk J (X none)
  have ht₁ : (small g : R₁) * t₁ = 1 := by
    rw [← sub_eq_zero, ← map_natCast (Ideal.Quotient.mk J), ← map_mul, ← map_one (Ideal.Quotient.mk J),
      ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  let v : Fin N → R₁ := fun k => Ideal.Quotient.mk J (X (some k))
  let x : ℕ × ℤ → R₁ := fun p => if h : ∃ k, co k = p then v h.choose else 0
  obtain ⟨C₁, hr_intro, is_unit_preserved_under_ring_map, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ := diophantine_approximation_property_main_result R₁ g S t₁ x hg hS ht₁
  let I : Ideal R₁ := Ideal.span (obstruction_set C₁ co v)
  let π : R₁ →+* R₁ ⧸ I := Ideal.Quotient.mk I
  obtain ⟨hπ₁, hπ₂, h_obstruction⟩ := (obstruction_set_vanishing_iff C₁ co v π).1 fun a ha =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ha)
  refine ⟨R₁ ⧸ I, inferInstance, π t₁, C₁.map π, ?_, ?_, hr_intro, ?_, ?_, ?_⟩
  · rw [← map_natCast π, ← map_mul, ht₁, map_one]
  · have h_aux_3 := (is_unit_preserved_under_ring_map (R₁ ⧸ I) π).1
    refine ⟨hr_intro ▸ hS.1, hr_intro ▸ hS.2, h_aux_3.base.1, h_aux_3.base.2.1, hπ₂, fun i j => ?_⟩
    have h0 := hπ₁ i j
    rw [hahn_correction_term, sub_eq_zero] at h0
    rw [h0]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  · have hcomp : (aeval (fun o : Option (Fin N) => o.elim (π t₁) ((C₁.map π).pad_with_one co))).toRingHom =
        π.comp (Ideal.Quotient.mk J) := by
      refine MvPolynomial.ringHom_ext (fun r => by simp) fun o => ?_
      cases o with
      | none => simp [t₁, π]
      | some k => simpa using h_obstruction k
    intro r
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨P, congrArg (· P) hcomp⟩
  · intro L _ D h_j_bound_5 h_etale_chart_2 h_clearable_product h_valuation_bound_4
    let ρ₀ : MvPolynomial (Option (Fin N)) ℤ →+* L :=
      eval₂Hom (Int.castRingHom L) fun o => o.elim (small g : L)⁻¹ (D.pad_with_one co)
    have left_kernel_of_one_minus_eps : ∀ a ∈ J, ρ₀ a = 0 := by
      intro a ha
      refine (Ideal.span_le (I := RingHom.ker ρ₀)).2 ?_ ha
      rintro _ rfl
      simp [ρ₀, mul_inv_cancel₀ h_j_bound_5]
    let ρ₁ : R₁ →+* L := Ideal.Quotient.lift J ρ₀ left_kernel_of_one_minus_eps
    have hC : C₁.map ρ₁ = D := by
      refine (is_unit_preserved_under_ring_map L ρ₁).2 D inferInstance h_etale_chart_2 h_clearable_product h_valuation_bound_4 fun p hp => ?_
      have h : ∃ k, co k = p := by
        rw [← Set.mem_range, co_intertwining]
        exact hp
      have hxp : x p = v h.choose := dite_eq_left_of_eq_true (eq_true h)
      rw [hxp, Ideal.Quotient.lift_mk, eval₂Hom_X']
      show D.c p.1 p.2 = D.c (co h.choose).1 (co h.choose).2
      rw [h.choose_spec]
    have hI : ∀ a ∈ I, ρ₁ a = 0 := by
      intro a ha
      refine (Ideal.span_le (I := RingHom.ker ρ₁)).2 ?_ ha
      intro b hb
      refine (obstruction_set_vanishing_iff C₁ co v ρ₁).2 ⟨fun i j => ?_, fun j hj i hi => ?_, fun k => ?_⟩ b hb
      · rw [hC]
        exact matrix_entry_vanishes h_etale_chart_2 i j
      · rw [hC]
        exact h_etale_chart_2.valuation_subring_span_decomposition j (by rw [← hC]; exact hj) i (by rw [← hC]; exact hi)
      · rw [hC, Ideal.Quotient.lift_mk, eval₂Hom_X']
        rfl
    refine ⟨Ideal.Quotient.lift I ρ₁ hI, ?_⟩
    rw [hahn_map_composition, Ideal.Quotient.lift_comp_mk, hC]
  · intro R' _ ρ ν h_one_le_nu h_nu_pos h_val_nonzero_5 j
    have hx : ∀ p, preimage_indices (ρ.comp π) ν (x p) ≤ 2 := by
      intro p
      by_cases h : ∃ k, co k = p
      · have hk := h_obstruction h.choose
        have hxp : x p = v h.choose := dite_eq_left_of_eq_true (eq_true h)
        show ν (ρ (π (x p))) ≤ 2
        rw [hxp]
        rw [← hk]
        exact h_val_nonzero_5 h.choose
      · have hxp : x p = 0 := dite_eq_right_of_eq_false (eq_false h)
        show ν (ρ (π (x p))) ≤ 2
        rw [hxp, map_zero, map_zero, map_zero]
        norm_num
    have := homogeneous_poly_eval_bound_galois_valuation_analytic_structure (preimage_indices (ρ.comp π) ν) (by show ν (ρ (π 1)) ≤ 1; rw [map_one, map_one]; exact h_one_le_nu) h_nu_pos hx j
    rw [hahn_map_composition]
    exact seminorm_bound_preserved_under_map (ρ.comp π) ν _ (fun _ => rfl) this

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.hahn_series_coefficient_bounds
