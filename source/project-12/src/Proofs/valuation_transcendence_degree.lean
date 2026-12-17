import Proofs.diophantine_approximation_frame

noncomputable section

namespace bounded_height_framework.valuation_dichotomy_main.equal_sums_powers_main

open bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework
open Classical MvPolynomial IntermediateField NumberField Height Module

namespace def_structured_instance

theorem alg_closed_elem_is_algebra_map (K L : Type) [Field K] [IsAlgClosed K] [Field L] [Algebra K L] (x : L)
    (hx : IsAlgebraic K x) : ∃ c : K, algebraMap K L c = x := by
  have hi : IsIntegral K x := hx.isIntegral
  have hd : (minpoly K x).degree = 1 :=
    IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hi)
  have hn : (minpoly K x).natDegree = 1 := Polynomial.natDegree_eq_of_degree_eq_some hd
  obtain ⟨c, hc⟩ := minpoly.natDegree_eq_one_iff.mp hn
  exact ⟨c, hc⟩

theorem alg_closed_transitive_property (K F L : Type) [Field K] [IsAlgClosed K] [Field F] [Field L] [Algebra K F]
    [Algebra F L] [Algebra K L] [IsScalarTower K F L] [FiniteDimensional F L] (hF : transcendental_degree_one_with_rational_algebraic K F) :
    transcendental_degree_one_with_rational_algebraic K L := by
  refine ⟨?_, fun x hx => alg_closed_elem_is_algebra_map K L x hx⟩
  obtain ⟨⟨t, pred_trace, hfin⟩, -⟩ := hF
  set φ : F →ₐ[K] L := IsScalarTower.toAlgHom K F L with hφ
  have hinj : Function.Injective (algebraMap F L) := (algebraMap F L).injective
  refine ⟨algebraMap F L t, (transcendental_algebraMap_iff hinj).mpr pred_trace, ?_⟩
  have is_unit_preserved_under_ring_map : IntermediateField.map φ K⟮t⟯ = K⟮algebraMap F L t⟯ := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    rfl
  have hmem : ∀ y : K⟮t⟯, φ (y : F) ∈ K⟮algebraMap F L t⟯ := by
    intro y
    rw [← is_unit_preserved_under_ring_map]
    exact (IntermediateField.mem_map _).mpr ⟨y, y.2, rfl⟩
  let e : K⟮t⟯ →+* K⟮algebraMap F L t⟯ :=
    { toFun := fun y => ⟨φ (y : F), hmem y⟩
      map_one' := by ext; simp
      map_mul' := fun y z => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun y z => by ext; simp }
  let _ : Algebra K⟮t⟯ K⟮algebraMap F L t⟯ := e.toAlgebra
  have _ : IsScalarTower K⟮t⟯ K⟮algebraMap F L t⟯ L :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have _ : Module.Finite K⟮t⟯ L := Module.Finite.trans F L
  exact Module.Finite.of_restrictScalars_finite K⟮t⟯ K⟮algebraMap F L t⟯ L

theorem exists_eighth_root_extension (K F : Type) [Field K] [IsAlgClosed K] [Field F] [Algebra K F] (hF : transcendental_degree_one_with_rational_algebraic K F)
    (w : Fin 4 → F) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra F L) (_ : Algebra K L) (_ : IsScalarTower K F L) (a : Fin 4 → L),
      FiniteDimensional F L ∧ Algebra.adjoin F (Set.range a) = ⊤ ∧ (∀ i, a i ^ 8 = algebraMap F L (w i)) ∧
        transcendental_degree_one_with_rational_algebraic K L := by
  classical
  have hr : ∀ i, ∃ z : AlgebraicClosure F, z ^ 8 = algebraMap F (AlgebraicClosure F) (w i) :=
    fun i => IsAlgClosed.exists_pow_nat_eq _ (by norm_num)
  choose r hr using hr
  let E : IntermediateField F (AlgebraicClosure F) := IntermediateField.adjoin F (Set.range r)
  have hint : ∀ x ∈ Set.range r, IsIntegral F x := fun x _ => Algebra.IsIntegral.isIntegral x
  have : FiniteDimensional F E := IntermediateField.finiteDimensional_adjoin hint
  let a : Fin 4 → E := fun i => ⟨r i, IntermediateField.subset_adjoin F _ ⟨i, rfl⟩⟩
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, a, inferInstance, ?_,
    fun i => Subtype.ext (hr i), alg_closed_transitive_property K F E hF⟩
  apply Subalgebra.map_injective (f := E.val) Subtype.val_injective
  rw [AlgHom.map_adjoin, ← Set.range_comp, Algebra.map_top, IntermediateField.range_val]
  have hra : (E.val ∘ a) = r := rfl
  rw [hra]
  exact (IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
    (fun x hx => (hint x hx).isAlgebraic)).symm

theorem valuation_trivial_on_base_valuation_extension_theory {K F : Type} [Field K] [Field F] [Algebra K F] {v : Valuation F Γ}
    (boolean_component_weight : theory_with_continuous_lub K v) (c : K) (hc : c ≠ 0) : v (algebraMap K F c) = 1 := by
  have h0 : v (algebraMap K F c) ≠ 0 := by
    rw [Ne, Valuation.zero_iff, map_eq_zero_iff _ (algebraMap K F).injective]
    exact hc
  obtain ⟨x, hx⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hl := boolean_component_weight.1 (algebraMap K F c)
  have ho := boolean_component_weight.2 c
  rw [← hx] at hl ho ⊢
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  rw [← WithZero.coe_one, WithZero.coe_inj]
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  ext
  · simpa using hl
  · simpa using ho

theorem exists_element_val_lt_one {F : Type} [Field F] {v : Valuation F Γ} (ht : ∃ t, valuation_int_part (v t) ≠ 0) :
    ∃ s : F, s ≠ 0 ∧ v s < 1 := by
  obtain ⟨t, ht⟩ := ht
  have height_of_finite_family_nonneg : t ≠ 0 := by
    rintro rfl
    simp [valuation_int_part] at ht
  have h1 : v t ≠ 1 := by
    intro h
    rw [h] at ht
    simp [valuation_int_part] at ht
    exact ht rfl
  rcases lt_or_gt_of_ne h1 with h | h
  · exact ⟨t, height_of_finite_family_nonneg, h⟩
  · refine ⟨t⁻¹, inv_ne_zero height_of_finite_family_nonneg, ?_⟩
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ h

theorem trdeg_eq_one_under_property {K F : Type} [Field K] [Field F] [Algebra K F] (hF : transcendental_degree_one_with_rational_algebraic K F) :
    Algebra.trdeg K F = 1 := by
  obtain ⟨⟨t0, pred_trace, hfin⟩, -⟩ := hF
  have hind : AlgebraicIndependent K (fun _ : Unit => t0) :=
    algebraicIndependent_unique_type_iff.mpr pred_trace
  have halg : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range fun _ : Unit => t0)) F := by
    rw [Set.range_const, ← IntermediateField.isAlgebraic_adjoin_iff_top]
    exact Algebra.IsAlgebraic.of_finite _ _
  have hb := hind.isTranscendenceBasis_iff_isAlgebraic.mpr halg
  have := hb.cardinalMk_eq_trdeg
  simpa using this.symm

theorem valuation_bounded_on_adjoin_valuation_extension_theory {K F : Type} [Field K] [Field F] [Algebra K F] {v : Valuation F Γ}
    (boolean_component_weight : theory_with_continuous_lub K v) (g : F) (hg : v g ≤ 1) (x : F)
    (hx : x ∈ Algebra.adjoin K (Set.range fun _ : Unit => g)) : v x ≤ 1 := by
  induction hx using Algebra.adjoin_induction with
  | mem x h =>
    obtain ⟨_, rfl⟩ := h
    exact hg
  | algebraMap c =>
    by_cases hc : c = 0
    · simp [hc]
    · exact (valuation_trivial_on_base_valuation_extension_theory boolean_component_weight c hc).le
  | add x y _ _ hx hy => exact (v.map_add x y).trans (max_le hx hy)
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact mul_le_one' hx hy

theorem valuation_bounded_on_polynomial_eval_valuation_extension_theory {K F : Type} [Field K] [Field F] [Algebra K F] {v : Valuation F Γ}
    (boolean_component_weight : theory_with_continuous_lub K v) (g : F) (hg : v g ≤ 1) (s : F) (hs : v s ≤ 1)
    (r : Polynomial (Algebra.adjoin K (Set.range fun _ : Unit => g))) :
    v (Polynomial.aeval s r) ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  apply v.map_sum_le
  intro i _
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (valuation_bounded_on_adjoin_valuation_extension_theory boolean_component_weight g hg _ (r.coeff i).2) (pow_le_one' hs i)

theorem approximation_by_base_element_valuation_extension_theory (K F : Type) [Field K] [IsAlgClosed K] [Field F] [Algebra K F] (hF : transcendental_degree_one_with_rational_algebraic K F)
    (v : Valuation F Γ) (boolean_component_weight : theory_with_continuous_lub K v) (ht : ∃ t, valuation_int_part (v t) ≠ 0) (g : F) (hg : v g ≤ 1) :
    ∃ c : K, v (g - algebraMap K F c) < 1 := by
  classical
  by_cases hgt : Transcendental K g
  swap
  · obtain ⟨c, hc⟩ := hF.2 g (not_not.mp hgt)
    exact ⟨c, by simp [hc]⟩
  obtain ⟨s, hs0, hs⟩ := exists_element_val_lt_one ht
  have hind : AlgebraicIndependent K (fun _ : Unit => g) :=
    algebraicIndependent_unique_type_iff.mpr hgt
  have hb : IsTranscendenceBasis K (fun _ : Unit => g) :=
    hind.isTranscendenceBasis_of_trdeg_le_of_finite (by rw [trdeg_eq_one_under_property hF]; simp)
  have := hb.isAlgebraic
  obtain ⟨p, hp, hps⟩ :=
    Algebra.IsAlgebraic.isAlgebraic (R := Algebra.adjoin K (Set.range fun _ : Unit => g)) s
  obtain ⟨q, hpq, hq⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  simp only [map_zero, sub_zero] at hpq hq
  rw [Polynomial.X_dvd_iff] at hq
  have hqs : Polynomial.aeval s q = 0 := by
    rw [hpq, map_mul, map_pow, Polynomial.aeval_X] at hps
    exact (mul_eq_zero.mp hps).resolve_left (pow_ne_zero _ hs0)
  have hsplit := Polynomial.divX_mul_X_add q
  have hc0 : ((q.coeff 0 : Algebra.adjoin K (Set.range fun _ : Unit => g)) : F) =
      -(Polynomial.aeval s q.divX * s) := by
    have := congrArg (Polynomial.aeval s) hsplit
    rw [hqs, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at this
    rw [eq_neg_iff_add_eq_zero, add_comm]
    simpa using this
  have cons_le_sum_pairs : v ((q.coeff 0 : Algebra.adjoin K (Set.range fun _ : Unit => g)) : F) < 1 := by
    rw [hc0, Valuation.map_neg, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (valuation_bounded_on_polynomial_eval_valuation_extension_theory boolean_component_weight g hg s hs.le _)) hs
  have hmem : ((q.coeff 0 : Algebra.adjoin K (Set.range fun _ : Unit => g)) : F) ∈
      Algebra.adjoin K {g} := by simpa [Set.range_const] using (q.coeff 0).2
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨R, hR⟩ := hmem
  have hR' : Polynomial.aeval g R =
      ((q.coeff 0 : Algebra.adjoin K (Set.range fun _ : Unit => g)) : F) := hR
  have homogeneous_submodule_as_span := (IsAlgClosed.splits R).eq_prod_roots
  have complex_sign_to_zmod2 := congrArg (fun P => v (Polynomial.aeval g P)) homogeneous_submodule_as_span
  rw [map_mul, Polynomial.aeval_C, map_multiset_prod, Multiset.map_map, map_mul,
    map_multiset_prod, Multiset.map_map] at complex_sign_to_zmod2
  by_contra hno
  simp only [not_exists, not_lt] at hno
  have hlc : R.leadingCoeff ≠ 0 := by
    intro h0
    rw [Polynomial.leadingCoeff_eq_zero] at h0
    rw [h0, map_zero] at hR'
    apply hq
    ext
    simpa using hR'.symm
  have independent_on_Z : 1 ≤ v (Polynomial.aeval g R) := by
    rw [complex_sign_to_zmod2, valuation_trivial_on_base_valuation_extension_theory boolean_component_weight _ hlc, one_mul]
    apply Multiset.one_le_prod_map
    intro a _
    simpa using hno a
  rw [hR'] at independent_on_Z
  exact absurd cons_le_sum_pairs (not_lt.mpr independent_on_Z)

def int_to_valuation_group (a : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex ((0 : ℝ), a)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem int_to_val_zero_is_one : int_to_valuation_group 0 = 1 := by
  rfl

theorem int_to_val_additive (a b : ℤ) : int_to_valuation_group a * int_to_valuation_group b = int_to_valuation_group (a + b) := by
  unfold int_to_valuation_group
  rw [← WithZero.coe_mul, ← ofAdd_add]
  congr 2
  rw [← toLex_add, Prod.mk_add_mk, add_zero]

theorem int_to_val_order_preserving (a b : ℤ) : int_to_valuation_group a ≤ int_to_valuation_group b ↔ a ≤ b := by
  unfold int_to_valuation_group
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  simp

theorem int_to_val_exponent_negation (a : ℤ) : valuation_int_part (int_to_valuation_group a) = -a := by
  unfold valuation_int_part int_to_valuation_group
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
  simp

theorem neg_of_int_is_unit (a : ℤ) : log_cubed_bound (int_to_valuation_group a) = 0 := by
  unfold log_cubed_bound int_to_valuation_group
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
  simp

theorem valuation_eq_neg_of_int {F : Type} [Field F] (v : Valuation F Γ) (boolean_component_weight : ∀ g, log_cubed_bound (v g) = 0) (g : F)
    (hg : g ≠ 0) : v g = int_to_valuation_group (-valuation_int_part (v g)) := by
  obtain ⟨x, hx⟩ := WithZero.ne_zero_iff_exists.mp ((Valuation.ne_zero_iff v).mpr hg)
  have h1 := boolean_component_weight g
  rw [← hx] at h1 ⊢
  obtain ⟨r, m, rfl⟩ : ∃ (r : ℝ) (m : ℤ), x = Multiplicative.ofAdd (toLex (r, m)) :=
    ⟨(ofLex (Multiplicative.toAdd x)).1, (ofLex (Multiplicative.toAdd x)).2, by simp⟩
  unfold log_cubed_bound at h1
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe] at h1
  simp only [toAdd_ofAdd, ofLex_toLex] at h1
  subst h1
  unfold valuation_int_part
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
  simp [int_to_valuation_group]

theorem valuation_mul_additive_valuation_extension_theory {F : Type} [Field F] (v : Valuation F Γ) (boolean_component_weight : ∀ g, log_cubed_bound (v g) = 0)
    (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) : valuation_int_part (v (g * h)) = valuation_int_part (v g) + valuation_int_part (v h) := by
  rw [map_mul]
  conv_lhs => rw [valuation_eq_neg_of_int v boolean_component_weight g hg, valuation_eq_neg_of_int v boolean_component_weight h hh]
  rw [int_to_val_additive, int_to_val_exponent_negation]
  ring

theorem valuation_one_exponent_zero {F : Type} [Field F] (v : Valuation F Γ) : valuation_int_part (v 1) = 0 := by
  rw [map_one, ← int_to_val_zero_is_one, int_to_val_exponent_negation, neg_zero]

theorem valuation_int_part_of_zero : valuation_int_part (0 : Γ) = 0 := by
  unfold valuation_int_part
  rw [dif_pos rfl]

def scaled_valuation_valuation_extension_theory {F : Type} [Field F] (v : Valuation F Γ) (n : ℤ) (boolean_component_weight : ∀ g, log_cubed_bound (v g) = 0)
    (hn : 0 < n) (hd : ∀ g, n ∣ valuation_int_part (v g)) : Valuation F Γ where
  toFun g := if g = 0 then 0 else int_to_valuation_group (-(valuation_int_part (v g) / n))
  map_zero' := if_pos rfl
  map_one' := by
    rw [if_neg one_ne_zero, valuation_one_exponent_zero, Int.zero_ediv, neg_zero, int_to_val_zero_is_one]
  map_mul' g h := by
    by_cases hg : g = 0
    · simp [hg]
    by_cases hh : h = 0
    · simp [hh]
    rw [if_neg hg, if_neg hh, if_neg (mul_ne_zero hg hh), int_to_val_additive,
      valuation_mul_additive_valuation_extension_theory v boolean_component_weight g h hg hh, Int.add_ediv_of_dvd_left (hd g), neg_add]
  map_add_le_max' g h := by
    by_cases hgh : g + h = 0
    · rw [if_pos hgh]
      exact zero_le'
    by_cases hg : g = 0
    · simp [hg]
    by_cases hh : h = 0
    · simp [hh]
    rw [if_neg hgh, if_neg hg, if_neg hh]
    rcases le_max_iff.mp (v.map_add g h) with h1 | h1
    · apply le_max_of_le_left
      rw [valuation_eq_neg_of_int v boolean_component_weight (g + h) hgh] at h1
      rw [valuation_eq_neg_of_int v boolean_component_weight g hg, int_to_val_order_preserving] at h1
      rw [int_to_val_order_preserving, neg_le_neg_iff]
      exact Int.ediv_le_ediv hn (by omega)
    · apply le_max_of_le_right
      rw [valuation_eq_neg_of_int v boolean_component_weight (g + h) hgh] at h1
      rw [valuation_eq_neg_of_int v boolean_component_weight h hh, int_to_val_order_preserving] at h1
      rw [int_to_val_order_preserving, neg_le_neg_iff]
      exact Int.ediv_le_ediv hn (by omega)

theorem scaled_valuation_unfold {F : Type} [Field F] (v : Valuation F Γ) (n : ℤ)
    (boolean_component_weight : ∀ g, log_cubed_bound (v g) = 0) (hn : 0 < n) (hd : ∀ g, n ∣ valuation_int_part (v g)) (g : F) :
    scaled_valuation_valuation_extension_theory v n boolean_component_weight hn hd g = if g = 0 then 0 else int_to_valuation_group (-(valuation_int_part (v g) / n)) := rfl

theorem exists_normalized_valuation (K F : Type) [Field K] [Field F] [Algebra K F] (v : Valuation F Γ) (boolean_component_weight : theory_with_continuous_lub K v)
    (ht : ∃ t, valuation_int_part (v t) ≠ 0) :
    ∃ v' : Valuation F Γ, theory_with_continuous_lub K v' ∧ (∃ t, valuation_int_part (v' t) = 1) ∧ ∀ g, v' g ≤ 1 ↔ v g ≤ 1 := by
  obtain ⟨t, ht⟩ := ht
  have hv1 := boolean_component_weight.1
  let H : AddSubgroup ℤ :=
    { carrier := {m | ∃ g : F, g ≠ 0 ∧ valuation_int_part (v g) = m}
      zero_mem' := ⟨1, one_ne_zero, valuation_one_exponent_zero v⟩
      add_mem' := by
        rintro _ _ ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
        exact ⟨g * h, mul_ne_zero hg hh, valuation_mul_additive_valuation_extension_theory v hv1 g h hg hh⟩
      neg_mem' := by
        rintro _ ⟨g, hg, rfl⟩
        refine ⟨g⁻¹, inv_ne_zero hg, ?_⟩
        have := valuation_mul_additive_valuation_extension_theory v hv1 g g⁻¹ hg (inv_ne_zero hg)
        rw [mul_inv_cancel₀ hg, valuation_one_exponent_zero v] at this
        omega }
  obtain ⟨a, ha⟩ := Int.subgroup_cyclic H
  have hmem : ∀ m, m ∈ H ↔ a ∣ m := fun m => by
    rw [ha, AddSubgroup.mem_closure_singleton]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k, by rw [smul_eq_mul, mul_comm]⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k, by rw [smul_eq_mul, mul_comm]⟩
  have height_of_finite_family_nonneg : t ≠ 0 := by
    rintro rfl
    apply ht
    rw [map_zero, valuation_int_part_of_zero]
  have w_height_bound : valuation_int_part (v t) ∈ H := ⟨t, height_of_finite_family_nonneg, rfl⟩
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact ht (zero_dvd_iff.mp ((hmem _).mp w_height_bound))
  have hn : 0 < |a| := abs_pos.mpr ha0
  have hd : ∀ g, |a| ∣ valuation_int_part (v g) := by
    intro g
    by_cases hg : g = 0
    · rw [hg, map_zero, valuation_int_part_of_zero]
      exact dvd_zero _
    · exact (abs_dvd _ _).mpr ((hmem _).mp ⟨g, hg, rfl⟩)
  have nat_le_mul_height_2 : |a| ∈ H := by
    rcases abs_choice a with h | h <;> rw [h]
    · exact (hmem _).mpr dvd_rfl
    · exact (hmem _).mpr (dvd_neg.mpr dvd_rfl)
  obtain ⟨permuted_u_nonzero, hg0, gcd_ne_zero⟩ := nat_le_mul_height_2
  refine ⟨scaled_valuation_valuation_extension_theory v |a| hv1 hn hd, ⟨?_, ?_⟩, ⟨permuted_u_nonzero, ?_⟩, ?_⟩
  · intro g
    rw [scaled_valuation_unfold]
    split_ifs
    · unfold log_cubed_bound
      rw [dif_pos rfl]
    · exact neg_of_int_is_unit _
  · intro c
    rw [scaled_valuation_unfold]
    split_ifs
    · exact valuation_int_part_of_zero
    · rw [int_to_val_exponent_negation, neg_neg, boolean_component_weight.2 c, Int.zero_ediv]
  · rw [scaled_valuation_unfold, if_neg hg0, int_to_val_exponent_negation, neg_neg, gcd_ne_zero,
      Int.ediv_self (ne_of_gt hn)]
  · intro g
    rw [scaled_valuation_unfold]
    split_ifs with hg
    · simp [hg]
    · conv_rhs => rw [valuation_eq_neg_of_int v hv1 g hg]
      rw [← int_to_val_zero_is_one, int_to_val_order_preserving, int_to_val_order_preserving, neg_nonpos, neg_nonpos,
        Int.ediv_nonneg_iff_of_pos hn]

theorem derivation_extension_valuation_extension_theory (K F L : Type) [Field K] [Field F] [Field L] [Algebra K F] [Algebra F L] [Algebra K L] [IsScalarTower K F L] [CharZero K] [FiniteDimensional F L] (D : Derivation K F F) :
    ∃ def_weighted_class : Derivation K L L, ∀ g, def_weighted_class (algebraMap F L g) = algebraMap F L (D g) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : Algebra.IsSeparable F L := inferInstance
  have : Algebra.FormallyEtale F L := Algebra.FormallyEtale.of_isSeparable F L
  let φ : Ω[F⁄K] →ₗ[F] L := (Algebra.linearMap F L).comp D.liftKaehlerDifferential
  let ψ : Ω[L⁄K] →ₗ[L] L := (φ.liftBaseChange L).comp
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K F L).symm.toLinearMap
  refine ⟨ψ.compDer (KaehlerDifferential.D K L), fun g => ?_⟩
  simp [ψ, φ, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

def kernel_intermediate_field_valuation_extension_theory (K L : Type) [Field K] [Field L] [Algebra K L] (D : Derivation K L L) :
    IntermediateField K L where
  carrier := {x | D x = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_add, ha, hb, add_zero]
  zero_mem' := by simp
  algebraMap_mem' c := by simp
  inv_mem' a ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [Derivation.leibniz_inv, ha, smul_zero]

def derivation_restrict_valuation_extension_theory (K L : Type) [Field K] [Field L] [Algebra K L] (D : Derivation K L L)
    (S : IntermediateField K L) (hS : ∀ s ∈ S, D s = 0) : Derivation S L L :=
  Derivation.mk'
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun m x => by
        rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, D.leibniz,
          IntermediateField.algebraMap_apply, hS m m.2, smul_zero, add_zero, smul_eq_mul] }
    (fun a b => D.leibniz a b)

theorem derivation_vanishes_on_integral (K L : Type) [Field K] [Field L] [Algebra K L] [CharZero K]
    (D : Derivation K L L) (S : IntermediateField K L) (hS : ∀ s ∈ S, D s = 0) (x : L)
    (hx : IsIntegral S x) : D x = 0 := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have : CharZero S := charZero_of_injective_algebraMap (algebraMap K S).injective
  have h0 := (derivation_restrict_valuation_extension_theory K L D S hS).map_aeval (minpoly S x) x
  rw [minpoly.aeval, map_zero] at h0
  have kernel_nonzero_3 := (minpoly.irreducible hx).separable.aeval_derivative_ne_zero (minpoly.aeval S x)
  rcases smul_eq_zero.mp h0.symm with h | h
  · exact absurd h kernel_nonzero_3
  · exact h

theorem derivation_proportional (K F L : Type) [Field K] [Field F] [Field L] [Algebra K F] [Algebra F L]
    [Algebra K L] [IsScalarTower K F L] [CharZero K] [FiniteDimensional F L] (t : F)
    (ht : FiniteDimensional K⟮t⟯ F) (def_weighted_class : Derivation K L L) (h_diff_det : def_weighted_class (algebraMap F L t) ≠ 0)
    (E : Derivation K L L) (x : L) :
    E x = E (algebraMap F L t) / def_weighted_class (algebraMap F L t) * def_weighted_class x := by
  set c := E (algebraMap F L t) / def_weighted_class (algebraMap F L t)
  set D' : Derivation K L L := E - c • def_weighted_class with hD'
  have h_def_weighted : ∀ y, D' y = E y - c * def_weighted_class y := fun y => by
    rw [hD', Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]
  set S := kernel_intermediate_field_valuation_extension_theory K L D'
  have hS : ∀ s ∈ S, D' s = 0 := fun s hs => hs
  have htS : t ∈ S.comap (IsScalarTower.toAlgHom K F L) := by
    show D' (algebraMap F L t) = 0
    rw [h_def_weighted, div_mul_cancel₀ _ h_diff_det, sub_self]
  have hle : K⟮t⟯ ≤ S.comap (IsScalarTower.toAlgHom K F L) :=
    IntermediateField.adjoin_simple_le_iff.mpr htS
  have h_bound_product : ∀ y : K⟮t⟯, D' (algebraMap F L y) = 0 := fun y => hle y.2
  have hF : ∀ y : F, D' (algebraMap F L y) = 0 := by
    intro y
    have hy : IsIntegral K⟮t⟯ y := IsIntegral.of_finite _ _
    have hyS := IsIntegral.map_of_comp_eq
      (((algebraMap F L).comp (algebraMap K⟮t⟯ F)).codRestrict S fun z => h_bound_product z)
      (algebraMap F L) (by ext; rfl) hy
    exact derivation_vanishes_on_integral K L D' S hS _ hyS
  have hxS := IsIntegral.map_of_comp_eq ((algebraMap F L).codRestrict S hF) (RingHom.id L)
    (by ext; rfl) (IsIntegral.of_finite F x)
  have := derivation_vanishes_on_integral K L D' S hS _ hxS
  rw [h_def_weighted, RingHom.id_apply, sub_eq_zero] at this
  exact this

theorem kaehler_differential_trivial (K F L : Type) [Field K] [Field F] [Field L] [Algebra K F] [Algebra F L] [Algebra K L] [IsScalarTower K F L] [CharZero K] [FiniteDimensional F L] (t : F) (ht : FiniteDimensional K⟮t⟯ F)
    (def_weighted_class : Derivation K L L) (h_diff_det : def_weighted_class (algebraMap F L t) ≠ 0) (ω : Ω[L⁄K])
    (hω : def_weighted_class.liftKaehlerDifferential ω = 0) : ω = 0 := by
  by_contra kernel_nonzero_3
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero L kernel_nonzero_3
  have approx_implies_eq : φ = (φ.compDer (KaehlerDifferential.D K L) (algebraMap F L t) /
      def_weighted_class (algebraMap F L t)) • def_weighted_class.liftKaehlerDifferential := by
    apply Derivation.liftKaehlerDifferential_unique
    ext x
    change φ (KaehlerDifferential.D K L x) = ((_ : L) • def_weighted_class.liftKaehlerDifferential)
      (KaehlerDifferential.D K L x)
    rw [LinearMap.smul_apply, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul]
    exact derivation_proportional K F L t ht def_weighted_class h_diff_det (φ.compDer (KaehlerDifferential.D K L)) x
  apply hφ
  rw [approx_implies_eq, LinearMap.smul_apply, hω, smul_zero]

theorem exponent_of_lex_multiplicative (u : Multiplicative (ℝ ×ₗ ℤ)) :
    valuation_int_part (u : Γ) = -(ofLex (Multiplicative.toAdd u)).2 := by
  simp [valuation_int_part]

theorem unit_of_lex_multiplicative (u : Multiplicative (ℝ ×ₗ ℤ)) :
    log_cubed_bound (u : Γ) = (ofLex (Multiplicative.toAdd u)).1 := by
  simp [log_cubed_bound]

theorem valuation_order_anti_reversal {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (log_cubed_zero : log_cubed_bound γ = 0) (log_le_sub_one : log_cubed_bound δ = 0) :
    γ ≤ δ ↔ valuation_int_part δ ≤ valuation_int_part γ := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.1 hδ
  rw [unit_of_lex_multiplicative] at log_cubed_zero log_le_sub_one
  rw [exponent_of_lex_multiplicative, exponent_of_lex_multiplicative, WithZero.coe_le_coe, ← Multiplicative.toAdd_le,
    Prod.Lex.le_iff, log_cubed_zero, log_le_sub_one]
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact absurd h (lt_irrefl _)
    · omega
  · intro h
    exact Or.inr ⟨rfl, by omega⟩

theorem valuation_multiplicative_to_additive {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) : valuation_int_part (γ * δ) = valuation_int_part γ + valuation_int_part δ := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.1 hδ
  rw [← WithZero.coe_mul, exponent_of_lex_multiplicative, exponent_of_lex_multiplicative, exponent_of_lex_multiplicative, toAdd_mul]
  have : (ofLex (Multiplicative.toAdd u + Multiplicative.toAdd v)).2 =
      (ofLex (Multiplicative.toAdd u)).2 + (ofLex (Multiplicative.toAdd v)).2 := rfl
  rw [this]
  ring

theorem valuation_one_trivial_valuation_extension_theory : log_cubed_bound (1 : Γ) = 0 ∧ valuation_int_part (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, unit_of_lex_multiplicative, exponent_of_lex_multiplicative, toAdd_one]
  exact ⟨rfl, rfl⟩

theorem valuation_power_linear_valuation_extension_theory {γ : Γ} (hγ : γ ≠ 0) (n : ℕ) : valuation_int_part (γ ^ n) = n * valuation_int_part γ := by
  induction n with
  | zero => rw [pow_zero, valuation_one_trivial_valuation_extension_theory.2]; simp
  | succ n ih =>
    rw [pow_succ, valuation_multiplicative_to_additive (pow_ne_zero _ hγ) hγ, ih]
    push_cast
    ring

theorem valuation_bounded_below_by_power (K F : Type) [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (hw : theory_with_continuous_lub K w) (g h : F) (hg : 1 < w g) : ∃ n : ℕ, w (h / g ^ n) ≤ 1 := by
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at hg
  have h_weight_eq_4 : w g ≠ 0 := (w.ne_zero_iff).2 hg0
  have h_val_neg : valuation_int_part (w g) < 0 := by
    have h1 := (valuation_order_anti_reversal h_weight_eq_4 one_ne_zero (hw.1 g) valuation_one_trivial_valuation_extension_theory.1).not.mp (not_le.2 hg)
    rw [valuation_one_trivial_valuation_extension_theory.2] at h1
    omega
  by_cases hh : h = 0
  · exact ⟨0, by simp [hh]⟩
  refine ⟨(valuation_int_part (w h)).natAbs, ?_⟩
  set n := (valuation_int_part (w h)).natAbs with hn
  have hq : h / g ^ n ≠ 0 := div_ne_zero hh (pow_ne_zero _ hg0)
  have hsplit : valuation_int_part (w h) = valuation_int_part (w (h / g ^ n)) + n * valuation_int_part (w g) := by
    conv_lhs => rw [show h = h / g ^ n * g ^ n by rw [div_mul_cancel₀ _ (pow_ne_zero _ hg0)]]
    rw [map_mul, map_pow, valuation_multiplicative_to_additive ((w.ne_zero_iff).2 hq) (pow_ne_zero _ h_weight_eq_4),
      valuation_power_linear_valuation_extension_theory h_weight_eq_4]
  rw [← map_one w, valuation_order_anti_reversal ((w.ne_zero_iff).2 hq) (by simp) (hw.1 _) (hw.1 _),
    map_one, valuation_one_trivial_valuation_extension_theory.2]
  have h1 : (n : ℤ) * valuation_int_part (w g) ≤ -(n : ℤ) := by nlinarith
  have h2 : -(n : ℤ) ≤ valuation_int_part (w h) := by
    rw [hn, Int.natCast_natAbs]
    exact neg_abs_le _
  linarith

theorem valuation_trivial_implies_le_one (K F : Type) [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (hw : theory_with_continuous_lub K w) (ht : ∀ t, valuation_int_part (w t) = 0) (g : F) : w g ≤ 1 := by
  by_cases hg : g = 0
  · simp [hg]
  rw [← map_one w, valuation_order_anti_reversal ((w.ne_zero_iff).2 hg) (by simp) (hw.1 _) (hw.1 _), ht, ht]

theorem valuation_subring_is_whole_field (F L : Type) [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]
    (V : ValuationSubring L) (hV : ∀ g, algebraMap F L g ∈ V) (y : L) : y ∈ V := by
  let _ : Algebra F V := ((algebraMap F L).codRestrict V hV).toAlgebra
  have : IsScalarTower F V L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hi : IsIntegral V y := (Algebra.IsIntegral.isIntegral (R := F) y).tower_top
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi
  rw [← hz]
  exact z.2

theorem minpoly_coefficients_bounded (K F L : Type) [Field K] [Field F] [Field L] [Algebra K F] [Algebra F L]
    [FiniteDimensional F L] (x : L) (w : Valuation F Γ) (hw : theory_with_continuous_lub K w)
    (hx : ∀ O : ValuationSubring L, (∀ g, algebraMap F L g ∈ O ↔ w g ≤ 1) → x ∈ O) (i : ℕ) :
    w ((minpoly F x).coeff i) ≤ 1 := by
  let A := w.valuationSubring
  let _ : Algebra A L := ((algebraMap F L).comp (algebraMap A F)).toAlgebra
  have : IsScalarTower A F L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hint : IsIntegral A x := by
    by_contra hn
    have hxR : x ∉ (integralClosure A L).toSubring := fun h =>
      hn ((mem_integralClosure_iff _ _).1 h)
    obtain ⟨V, h_vars_subset, hxV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hxR
    have hA : ∀ g, w g ≤ 1 → algebraMap F L g ∈ V := fun g hg =>
      h_vars_subset ((mem_integralClosure_iff A L).2 (isIntegral_algebraMap (x := (⟨g, hg⟩ : A))))
    by_cases cubic_diophantine_bound_for_helper_fn : ∀ g, algebraMap F L g ∈ V
    · exact hxV (valuation_subring_is_whole_field F L V cubic_diophantine_bound_for_helper_fn x)
    obtain ⟨permuted_u_nonzero, hg0⟩ := not_forall.1 cubic_diophantine_bound_for_helper_fn
    refine hxV (hx V fun g => ⟨fun hgV => ?_, hA g⟩)
    by_contra h_approx_bound_9
    obtain ⟨n, hn⟩ := valuation_bounded_below_by_power K F w hw g permuted_u_nonzero (not_le.1 h_approx_bound_9)
    apply hg0
    have hg : g ≠ 0 := by
      rintro rfl
      simp at h_approx_bound_9
    have : algebraMap F L permuted_u_nonzero = algebraMap F L (permuted_u_nonzero / g ^ n) * algebraMap F L g ^ n := by
      rw [← map_pow, ← map_mul, div_mul_cancel₀ _ (pow_ne_zero _ hg)]
    rw [this]
    exact mul_mem (hA _ hn) (pow_mem hgV n)
  have exists_orthogonal_nilpotent_element := minpoly.isIntegrallyClosed_eq_field_fractions' F hint
  rw [exists_orthogonal_nilpotent_element, Polynomial.coeff_map]
  exact ((minpoly A x).coeff i).2

theorem integral_element_is_from_base (K F L : Type) [Field K] [IsAlgClosed K] [Field F] [Field L] [Algebra K F] [Algebra F L]
    [Algebra K L] [IsScalarTower K F L] [FiniteDimensional F L]
    (hconst : ∀ g : F, (∀ w : Valuation F Γ, theory_with_continuous_lub K w → w g ≤ 1) → ∃ c : K, g = algebraMap K F c) (x : L)
    (hx : ∀ w : Valuation F Γ, theory_with_continuous_lub K w → (∃ t, valuation_int_part (w t) ≠ 0) → ∀ O : ValuationSubring L,
      (∀ g, algebraMap F L g ∈ O ↔ w g ≤ 1) → x ∈ O) :
    ∃ c : K, x = algebraMap K L c := by
  have hc : ∀ i, ∃ c : K, (minpoly F x).coeff i = algebraMap K F c := fun i =>
    hconst _ fun w hw => by
      by_cases ht : ∃ t, valuation_int_part (w t) ≠ 0
      · exact minpoly_coefficients_bounded K F L x w hw (hx w hw ht) i
      · exact valuation_trivial_implies_le_one K F w hw (fun t => not_not.1 (not_exists.1 ht t)) _
  have hlift : minpoly F x ∈ Polynomial.lifts (algebraMap K F) :=
    (Polynomial.lifts_iff_coeff_lifts _).2 fun n => by
      obtain ⟨c, hc⟩ := hc n
      exact ⟨c, hc.symm⟩
  have hxi : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift (minpoly.monic hxi)
  have hxK : IsIntegral K x := ⟨q, hqm, by
    rw [← Polynomial.aeval_def, ← Polynomial.aeval_map_algebraMap F, hq, minpoly.aeval]⟩
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one K x
    (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hxK))
  exact ⟨c, hc.symm⟩

theorem valuation_extends_to_algebraic_extension (F L : Type) [Field F] [Field L] [Algebra F L] [Algebra.IsAlgebraic F L]
    (v : Valuation F Γ) : ∃ O : ValuationSubring L, ∀ g, algebraMap F L g ∈ O ↔ v g ≤ 1 := by
  classical
  let f : v.valuationSubring →+* L := (algebraMap F L).comp v.valuationSubring.subtype
  obtain ⟨A, hA, hloc⟩ := IsLocalRing.exists_factor_valuationRing f
  refine ⟨A, fun g => ⟨fun hg => ?_, fun hg => hA ⟨g, hg⟩⟩⟩
  by_contra boolean_component_weight
  push Not at boolean_component_weight
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at boolean_component_weight
  have hinv : v g⁻¹ ≤ 1 := by
    rw [map_inv₀]
    exact (inv_lt_one₀ (lt_trans zero_lt_one boolean_component_weight)).2 boolean_component_weight |>.le
  have hu : IsUnit (f.codRestrict A.toSubring hA ⟨g⁻¹, hinv⟩) := by
    refine IsUnit.of_mul_eq_one ⟨algebraMap F L g, hg⟩ ?_
    apply Subtype.ext
    simp [f, hg0]
  obtain ⟨y, hy⟩ := (hloc.map_nonunit _ hu).exists_left_inv
  have hyg : (y : F) = g := by
    have h1 : (y : F) * g⁻¹ = 1 := by simpa using congrArg Subtype.val hy
    field_simp at h1
    exact h1
  have : v g ≤ 1 := hyg ▸ y.2
  exact absurd boolean_component_weight (not_lt.2 this)

theorem trivial_valuation_implies_one (γ : Γ) (h0 : γ ≠ 0) (hl : log_cubed_bound γ = 0) (ho : valuation_int_part γ = 0) : γ = 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have h1 : (ofLex (Multiplicative.toAdd x)).1 = 0 := by simpa [log_cubed_bound] using hl
  have h2 : (ofLex (Multiplicative.toAdd x)).2 = 0 := by simpa [valuation_int_part] using ho
  have h3 : x = 1 := by
    have h4 : ofLex (Multiplicative.toAdd x) = (0, 0) := Prod.ext h1 h2
    have h5 : Multiplicative.toAdd x = 0 := by
      rw [← toLex_ofLex (Multiplicative.toAdd x), h4]; rfl
    simpa using congrArg Multiplicative.ofAdd h5
  simp [h3]

theorem valuation_trivial_on_base_field_valuation_extension_theory (K F : Type) [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)
    (boolean_component_weight : theory_with_continuous_lub K v) (c : K) (hc : c ≠ 0) : v (algebraMap K F c) = 1 :=
  trivial_valuation_implies_one _ ((Valuation.ne_zero_iff v).mpr ((map_ne_zero (algebraMap K F)).mpr hc))
    (boolean_component_weight.1 _) (boolean_component_weight.2 c)

theorem derivation_preserves_valuation_subring_eighth_power (K F L : Type) [Field K] [Field F] [Field L] [Algebra K F] [Algebra F L]
    [Algebra K L] [IsScalarTower K F L] [CharZero K] (D : Derivation K F F)
    (def_weighted_class : Derivation K L L) (hDL : ∀ g, def_weighted_class (algebraMap F L g) = algebraMap F L (D g))
    (v : Valuation F Γ) (boolean_component_weight : theory_with_continuous_lub K v) (hreg : ∀ g, v g ≤ 1 → v (D g) ≤ 1)
    (O : ValuationSubring L) (hO : ∀ g, algebraMap F L g ∈ O ↔ v g ≤ 1) (x : L) (g : F)
    (hg : v g = 1) (hx : x ^ 8 = algebraMap F L g) : x ∈ O ∧ def_weighted_class x ∈ O := by
  have hg0 : g ≠ 0 := by
    intro h
    simp [h] at hg
  have hx0 : x ≠ 0 := by
    rintro rfl
    apply hg0
    apply (algebraMap F L).injective
    simpa using hx.symm
  have integral_g_j : algebraMap F L g ∈ O := (hO g).2 hg.le
  have h_x_ne_zero : x ∈ O := by
    rcases O.mem_or_inv_mem x with h | h
    · exact h
    · have e : x = x ^ 8 * x⁻¹ ^ 7 := by field_simp
      rw [e, hx]
      exact mul_mem integral_g_j (pow_mem h 7)
  refine ⟨h_x_ne_zero, ?_⟩
  have z_sub_x_ne_zero : (8 : F) = algebraMap K F 8 := (map_ofNat (algebraMap K F) 8).symm
  have h_one_le_pow_7 : v (8 : F) = 1 := by
    rw [z_sub_x_ne_zero]
    exact valuation_trivial_on_base_field_valuation_extension_theory K F v boolean_component_weight 8 (by norm_num)
  have hD : def_weighted_class x = x * algebraMap F L (D g / (8 * g)) := by
    have e := def_weighted_class.leibniz_pow (a := x) 8
    rw [hx, hDL] at e
    rw [map_div₀, map_mul, ← hx, map_ofNat, e]
    simp only [nsmul_eq_mul, smul_eq_mul, Nat.add_one_sub_one]
    have h_eight_ne_zero_2 : (8 : L) ≠ 0 := by
      rw [← map_ofNat (algebraMap K L) 8]
      exact (map_ne_zero _).mpr (by norm_num)
    field_simp
    ring
  rw [hD]
  refine mul_mem h_x_ne_zero ((hO _).2 ?_)
  rw [map_div₀, map_mul, h_one_le_pow_7, hg, one_mul, div_one]
  exact hreg g hg.le

theorem derivation_preserves_valuation_subring_subring_closure (K F L : Type) [Field K] [Field F] [Field L] [Algebra K F] [Algebra F L] [Algebra K L] [IsScalarTower K F L] [CharZero K] (D : Derivation K F F) (def_weighted_class : Derivation K L L)
    (hDL : ∀ g, def_weighted_class (algebraMap F L g) = algebraMap F L (D g)) (v : Valuation F Γ) (boolean_component_weight : theory_with_continuous_lub K v)
    (hreg : ∀ g, v g ≤ 1 → v (D g) ≤ 1) (O : ValuationSubring L) (hO : ∀ g, algebraMap F L g ∈ O ↔ v g ≤ 1)
    (b : Fin 4 → L) (hb : ∀ i, ∃ g, v g = 1 ∧ b i ^ 8 = algebraMap F L g) (z : L)
    (hz : z ∈ Subring.closure ({x : L | ∃ g : F, v g ≤ 1 ∧ x = algebraMap F L g} ∪ Set.range b)) :
    z ∈ O ∧ def_weighted_class z ∈ O := by
  refine Subring.closure_induction (p := fun z _ => z ∈ O ∧ def_weighted_class z ∈ O) ?_ ?_ ?_ ?_ ?_ ?_ hz
  · rintro x (⟨g, hg, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨(hO g).2 hg, by rw [hDL]; exact (hO _).2 (hreg g hg)⟩
    · obtain ⟨g, hg, z_sub_x_ne_zero⟩ := hb i
      exact derivation_preserves_valuation_subring_eighth_power K F L D def_weighted_class hDL v boolean_component_weight hreg O hO (b i) g hg z_sub_x_ne_zero
  · simp only [map_zero]
    exact ⟨zero_mem O, zero_mem O⟩
  · exact ⟨one_mem O, by rw [Derivation.map_one_eq_zero]; exact zero_mem O⟩
  · rintro x y - - ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    exact ⟨add_mem hx1 hy1, by rw [map_add]; exact add_mem hx2 hy2⟩
  · rintro x - ⟨hx1, hx2⟩
    exact ⟨neg_mem hx1, by rw [map_neg]; exact neg_mem hx2⟩
  · rintro x y - - ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    refine ⟨mul_mem hx1 hy1, ?_⟩
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx1 hy2) (mul_mem hy1 hx2)

theorem valuation_element_decomposition (γ : Γ) (h0 : γ ≠ 0) (hl : log_cubed_bound γ = 0) :
    γ = ((Multiplicative.ofAdd (toLex ((0 : ℝ), -valuation_int_part γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨x, rfl⟩ : ∃ x : Multiplicative (ℝ ×ₗ ℤ), γ = x := ⟨_, (WithZero.coe_unzero h0).symm⟩
  unfold log_cubed_bound at hl
  unfold valuation_int_part
  rw [dif_neg h0] at hl ⊢
  rw [neg_neg, ← hl]
  rfl

theorem valuation_integer_order_characterization (a b : ℤ) :
    ((Multiplicative.ofAdd (toLex ((0 : ℝ), a)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ≤
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), b)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ↔ a ≤ b := by
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  simp

theorem gamma_one_eq_multiplicative_zero :
    (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) :=
  rfl

theorem valuation_trivial_on_nonzero_base_field (K F : Type) [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)
    (boolean_component_weight : theory_with_continuous_lub K v) (c : K) (hc : c ≠ 0) : v (algebraMap K F c) = 1 := by
  have h0 : v (algebraMap K F c) ≠ 0 := (Valuation.ne_zero_iff v).2 ((map_ne_zero _).2 hc)
  rw [valuation_element_decomposition _ h0 (boolean_component_weight.1 _), boolean_component_weight.2 c, neg_zero, gamma_one_eq_multiplicative_zero]

theorem valuation_le_one_on_base_field_valuation_extension_theory (K F : Type) [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)
    (boolean_component_weight : theory_with_continuous_lub K v) (c : K) : v (algebraMap K F c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (valuation_trivial_on_nonzero_base_field K F v boolean_component_weight c hc).le

theorem valuation_div_by_unit_le_one (K F : Type) [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)
    (boolean_component_weight : theory_with_continuous_lub K v) (π : F) (hπ : valuation_int_part (v π) = 1) (x : F) (hx : v x < 1) : v (x / π) ≤ 1 := by
  have pi_ne_zero_2 : v π ≠ 0 := by
    intro h
    rw [h] at hπ
    simp [valuation_int_part] at hπ
  rw [map_div₀, div_le_one₀ (zero_lt_iff.2 pi_ne_zero_2)]
  by_cases hx0 : v x = 0
  · rw [hx0]
    exact zero_le
  rw [valuation_element_decomposition _ hx0 (boolean_component_weight.1 x)] at hx ⊢
  rw [valuation_element_decomposition _ pi_ne_zero_2 (boolean_component_weight.1 π), hπ, valuation_integer_order_characterization]
  rw [gamma_one_eq_multiplicative_zero, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex] at hx
  simp at hx
  omega

theorem valuation_subring_val_le_one (F L : Type) [Field F] [Field L] [Algebra F L] (v : Valuation F Γ)
    (O : ValuationSubring L) (hO : ∀ g, algebraMap F L g ∈ O ↔ v g ≤ 1) (g : F) (hg : v g ≤ 1) :
    O.valuation (algebraMap F L g) ≤ 1 :=
  (O.valuation_le_one_iff _).2 ((hO g).2 hg)

theorem valuation_subring_val_lt_one (F L : Type) [Field F] [Field L] [Algebra F L] (v : Valuation F Γ)
    (O : ValuationSubring L) (hO : ∀ g, algebraMap F L g ∈ O ↔ v g ≤ 1) (g : F) (hg : v g < 1) :
    O.valuation (algebraMap F L g) < 1 := by
  by_cases hg0 : g = 0
  · simp [hg0]
  by_contra h
  rw [not_lt] at h
  have l_pos : 0 < O.valuation (algebraMap F L g) := lt_of_lt_of_le zero_lt_one h
  have hinv : algebraMap F L g⁻¹ ∈ O := by
    rw [← O.valuation_le_one_iff, map_inv₀, map_inv₀]
    exact (inv_le_one₀ l_pos).2 h
  have h2 := (hO _).1 hinv
  rw [map_inv₀, inv_le_one₀ ((Valuation.pos_iff v).2 hg0)] at h2
  exact absurd hg (not_lt.2 h2)

theorem valuation_subring_val_eq_one_valuation_extension_theory (F L : Type) [Field F] [Field L] [Algebra F L] (v : Valuation F Γ)
    (O : ValuationSubring L) (hO : ∀ g, algebraMap F L g ∈ O ↔ v g ≤ 1) (g : F) (hg : v g = 1) :
    O.valuation (algebraMap F L g) = 1 := by
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at hg
  have h1 := valuation_subring_val_le_one F L v O hO g hg.le
  have h2 := valuation_subring_val_le_one F L v O hO g⁻¹ (by rw [map_inv₀, hg, inv_one])
  rw [map_inv₀, map_inv₀] at h2
  have l_pos : 0 < O.valuation (algebraMap F L g) :=
    (Valuation.pos_iff _).2 ((map_ne_zero _).2 hg0)
  exact le_antisymm h1 ((inv_le_one₀ l_pos).1 h2)

theorem approximation_eighth_root_element (K F L : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Field L]
    [Algebra K F] [Algebra F L] [Algebra K L] [IsScalarTower K F L] (v : Valuation F Γ)
    (boolean_component_weight : theory_with_continuous_lub K v) (π : F) (hπ : valuation_int_part (v π) = 1)
    (hres : ∀ g, v g ≤ 1 → ∃ c : K, v (g - algebraMap K F c) < 1) (O : ValuationSubring L)
    (hO : ∀ g, algebraMap F L g ∈ O ↔ v g ≤ 1) (S : Subring L)
    (hS : ∀ g, v g ≤ 1 → algebraMap F L g ∈ S) (b : L) (h_lin_indep : b ∈ S) (g : F) (hg : v g = 1)
    (hb : b ^ 8 = algebraMap F L g) :
    ∃ (c : K) (z' s' : L), z' ∈ S ∧ s' ∈ S ∧ O.valuation s' = 1 ∧
      (b - algebraMap K L c) * s' = algebraMap F L π * z' := by
  obtain ⟨c, hc⟩ := hres g hg.le
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, sub_zero, hg] at hc
    exact lt_irrefl _ hc
  set p : Polynomial K := Polynomial.X ^ 8 - Polynomial.C c with poly_map_exists
  have h_nat_degree_bound : p.Monic := Polynomial.monic_X_pow_sub_C c (by norm_num)
  have hp := (IsAlgClosed.splits p).eq_prod_roots_of_monic h_nat_degree_bound
  have hnd : p.roots.Nodup :=
    Polynomial.nodup_roots (Polynomial.separable_X_pow_sub_C c (by norm_num) hc0)
  have homogeneous_form_eval_diophantine_approximation_main_2 : b ^ 8 - algebraMap K L c = (p.roots.map (fun r => b - algebraMap K L r)).prod := by
    have h := congrArg (Polynomial.aeval b) hp
    rw [map_multiset_prod, Multiset.map_map] at h
    simpa [poly_map_exists, Function.comp_def] using h
  have alg_elem_in_bot_over_alg_closed : algebraMap F L (g - algebraMap K F c) = b ^ 8 - algebraMap K L c := by
    rw [map_sub, hb, ← IsScalarTower.algebraMap_apply]
  have h_j_bound_2 := valuation_subring_val_lt_one F L v O hO _ hc
  have hconst : ∀ r : K, algebraMap K L r ∈ S := fun r => by
    rw [IsScalarTower.algebraMap_apply K F L]
    exact hS _ (valuation_le_one_on_base_field_valuation_extension_theory K F v boolean_component_weight r)
  obtain ⟨sum_three_permuted_u_equals_one, hr0, valuation_lt_one_2⟩ : ∃ sum_three_permuted_u_equals_one ∈ p.roots, O.valuation (b - algebraMap K L sum_three_permuted_u_equals_one) < 1 := by
    by_contra cubic_diophantine_bound_for_helper_fn
    simp only [not_exists, not_and, not_lt] at cubic_diophantine_bound_for_helper_fn
    have h1 : 1 ≤ ((p.roots.map (fun r => b - algebraMap K L r)).map O.valuation).prod := by
      apply Multiset.one_le_prod
      intro a ha
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 ha
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
      exact cubic_diophantine_bound_for_helper_fn r hr
    rw [← map_multiset_prod, ← homogeneous_form_eval_diophantine_approximation_main_2, ← alg_elem_in_bot_over_alg_closed] at h1
    exact absurd h_j_bound_2 (not_lt.2 h1)
  refine ⟨sum_three_permuted_u_equals_one, algebraMap F L ((g - algebraMap K F c) / π),
    ((p.roots.erase sum_three_permuted_u_equals_one).map (fun r => b - algebraMap K L r)).prod, ?_, ?_, ?_, ?_⟩
  · exact hS _ (valuation_div_by_unit_le_one K F v boolean_component_weight π hπ _ hc)
  · apply Subring.multiset_prod_mem
    intro a ha
    obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 ha
    exact sub_mem h_lin_indep (hconst r)
  · rw [map_multiset_prod]
    apply Multiset.prod_eq_one
    intro a ha
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 ha
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
    have kernel_nonzero_3 : r ≠ sum_three_permuted_u_equals_one := ((Multiset.Nodup.mem_erase_iff hnd).1 hr).1
    have h1 : O.valuation (algebraMap K L (sum_three_permuted_u_equals_one - r)) = 1 := by
      rw [IsScalarTower.algebraMap_apply K F L]
      exact valuation_subring_val_eq_one_valuation_extension_theory F L v O hO _ (valuation_trivial_on_nonzero_base_field K F v boolean_component_weight _ (sub_ne_zero.2 kernel_nonzero_3.symm))
    have heq : b - algebraMap K L r = (b - algebraMap K L sum_three_permuted_u_equals_one) + algebraMap K L (sum_three_permuted_u_equals_one - r) := by
      rw [map_sub]
      ring
    rw [heq, Valuation.map_add_eq_of_lt_right _ (h1 ▸ valuation_lt_one_2), h1]
  · have pi_ne_zero_2 : π ≠ 0 := by
      rintro rfl
      simp [valuation_int_part] at hπ
    rw [Multiset.prod_map_erase (f := fun r => b - algebraMap K L r) hr0, ← homogeneous_form_eval_diophantine_approximation_main_2, ← alg_elem_in_bot_over_alg_closed, ← map_mul,
      mul_div_cancel₀ _ pi_ne_zero_2]

theorem approximation_closed_under_add_mul_valuation_extension_theory (K F L : Type) [Field K] [Field F] [Field L] [Algebra K F] [Algebra F L]
    [Algebra K L] (O : ValuationSubring L) (π : F) (S : Subring L)
    (hconst : ∀ r : K, algebraMap K L r ∈ S) (derivation_pair_in_closure total_scale : L)
    (h1 : ∃ (c : K) (z' s' : L), z' ∈ S ∧ s' ∈ S ∧ O.valuation s' = 1 ∧
      (derivation_pair_in_closure - algebraMap K L c) * s' = algebraMap F L π * z')
    (h2 : ∃ (c : K) (z' s' : L), z' ∈ S ∧ s' ∈ S ∧ O.valuation s' = 1 ∧
      (total_scale - algebraMap K L c) * s' = algebraMap F L π * z') (hz2 : total_scale ∈ S) :
    (∃ (c : K) (z' s' : L), z' ∈ S ∧ s' ∈ S ∧ O.valuation s' = 1 ∧
      (derivation_pair_in_closure + total_scale - algebraMap K L c) * s' = algebraMap F L π * z') ∧
    (∃ (c : K) (z' s' : L), z' ∈ S ∧ s' ∈ S ∧ O.valuation s' = 1 ∧
      (derivation_pair_in_closure * total_scale - algebraMap K L c) * s' = algebraMap F L π * z') := by
  obtain ⟨c1, parameter_y_at_least_one, s1, hy1, hs1, hv1, e1⟩ := h1
  obtain ⟨c2, y2, s2, hy2, pfaffian_as_determinant_of_submatrix, global_presentation_existence_conjecture_trivial, e2⟩ := h2
  have hc1 : algebraMap K L c1 ∈ S := hconst c1
  refine ⟨⟨c1 + c2, parameter_y_at_least_one * s2 + y2 * s1, s1 * s2, add_mem (mul_mem hy1 pfaffian_as_determinant_of_submatrix) (mul_mem hy2 hs1),
    mul_mem hs1 pfaffian_as_determinant_of_submatrix, by rw [map_mul, hv1, global_presentation_existence_conjecture_trivial, one_mul], ?_⟩,
    ⟨c1 * c2, parameter_y_at_least_one * total_scale * s2 + algebraMap K L c1 * y2 * s1, s1 * s2, ?_, mul_mem hs1 pfaffian_as_determinant_of_submatrix,
      by rw [map_mul, hv1, global_presentation_existence_conjecture_trivial, one_mul], ?_⟩⟩
  · rw [map_add]
    linear_combination s2 * e1 + s1 * e2
  · exact add_mem (mul_mem (mul_mem hy1 hz2) pfaffian_as_determinant_of_submatrix) (mul_mem (mul_mem hc1 hy2) hs1)
  · rw [map_mul]
    linear_combination total_scale * s2 * e1 + algebraMap K L c1 * s1 * e2

theorem approximation_subring_closure (K F L : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Field L] [Algebra K F] [Algebra F L]
    [Algebra K L] [IsScalarTower K F L] (v : Valuation F Γ) (boolean_component_weight : theory_with_continuous_lub K v) (π : F) (hπ : valuation_int_part (v π) = 1)
    (hres : ∀ g, v g ≤ 1 → ∃ c : K, v (g - algebraMap K F c) < 1) (O : ValuationSubring L)
    (hO : ∀ g, algebraMap F L g ∈ O ↔ v g ≤ 1) (b : Fin 4 → L) (hb : ∀ i, ∃ g, v g = 1 ∧ b i ^ 8 = algebraMap F L g)
    (z : L) (hz : z ∈ Subring.closure ({x : L | ∃ g : F, v g ≤ 1 ∧ x = algebraMap F L g} ∪ Set.range b)) :
    ∃ (c : K) (z' s' : L), z' ∈ Subring.closure ({x : L | ∃ g : F, v g ≤ 1 ∧ x = algebraMap F L g} ∪ Set.range b) ∧ s' ∈ Subring.closure ({x : L | ∃ g : F, v g ≤ 1 ∧ x = algebraMap F L g} ∪ Set.range b) ∧
      O.valuation s' = 1 ∧ (z - algebraMap K L c) * s' = algebraMap F L π * z' := by
  have hS : ∀ g, v g ≤ 1 → algebraMap F L g ∈
      Subring.closure ({x : L | ∃ g : F, v g ≤ 1 ∧ x = algebraMap F L g} ∪ Set.range b) :=
    fun g hg => Subring.subset_closure (Or.inl ⟨g, hg, rfl⟩)
  have hconst : ∀ r : K, algebraMap K L r ∈
      Subring.closure ({x : L | ∃ g : F, v g ≤ 1 ∧ x = algebraMap F L g} ∪ Set.range b) := by
    intro r
    rw [IsScalarTower.algebraMap_apply K F L]
    exact hS _ (valuation_le_one_on_base_field_valuation_extension_theory K F v boolean_component_weight r)
  have pi_ne_zero_2 : π ≠ 0 := by
    rintro rfl
    simp [valuation_int_part] at hπ
  induction hz using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨g, hg, rfl⟩ | ⟨i, rfl⟩
    · obtain ⟨c, hc⟩ := hres g hg
      refine ⟨c, algebraMap F L ((g - algebraMap K F c) / π), 1,
        hS _ (valuation_div_by_unit_le_one K F v boolean_component_weight π hπ _ hc), one_mem _, map_one _, ?_⟩
      rw [mul_one, ← map_mul, mul_div_cancel₀ _ pi_ne_zero_2, map_sub, ← IsScalarTower.algebraMap_apply]
    · obtain ⟨g, hg, h_scaled_degree_bound⟩ := hb i
      exact approximation_eighth_root_element K F L v boolean_component_weight π hπ hres O hO _ hS (b i)
        (Subring.subset_closure (Or.inr ⟨i, rfl⟩)) g hg h_scaled_degree_bound
  | zero => exact ⟨0, 0, 1, zero_mem _, one_mem _, map_one _, by simp⟩
  | one => exact ⟨1, 0, 1, zero_mem _, one_mem _, map_one _, by simp⟩
  | add x y hx hy h1 h2 => exact (approximation_closed_under_add_mul_valuation_extension_theory K F L O π _ hconst x y h1 h2 hy).1
  | neg x hx h1 =>
    obtain ⟨c, z', s', hz', hs', hv', e⟩ := h1
    refine ⟨-c, -z', s', neg_mem hz', hs', hv', ?_⟩
    rw [map_neg]
    linear_combination -e
  | mul x y hx hy h1 h2 => exact (approximation_closed_under_add_mul_valuation_extension_theory K F L O π _ hconst x y h1 h2 hy).2

theorem gamma_log_exp_relation (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) (hlg : log_cubed_bound γ = 0) (log_le_sub_one : log_cubed_bound δ = 0)
    (specialized_chart_implication : valuation_int_part δ = 1) : γ = δ ^ valuation_int_part γ := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hδ
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hlg log_le_sub_one specialized_chart_implication ⊢
  rw [← WithZero.coe_zpow, WithZero.coe_inj]
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  rw [toAdd_zpow]
  have hy : (ofLex (Multiplicative.toAdd y)).2 = -1 := by omega
  ext
  · simp [hlg, log_le_sub_one]
  · simp [hy]

theorem delta_lt_one (δ : Γ) (hδ : δ ≠ 0) (hl : log_cubed_bound δ = 0) (specialized_chart_implication : valuation_int_part δ = 1) : δ < 1 := by
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hδ
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl specialized_chart_implication
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one]
  have hy : Multiplicative.toAdd y = toLex ((0 : ℝ), (-1 : ℤ)) := by
    apply ofLex.injective
    ext
    · simpa using hl
    · simp only [ofLex_toLex]; omega
  rw [hy, Prod.Lex.lt_iff]
  right
  simp

theorem main_existence_eighth_root_generators (K F L : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Field L] [Algebra K F] [Algebra F L]
    [Algebra K L] [IsScalarTower K F L] (v : Valuation F Γ) (boolean_component_weight : theory_with_continuous_lub K v) (π : F) (hπ : valuation_int_part (v π) = 1)
    (hres : ∀ g, v g ≤ 1 → ∃ c : K, v (g - algebraMap K F c) < 1) (w : Fin 4 → F) (hw : ∀ i, w i ≠ 0)
    (z_sub_x_ne_zero : ∀ i, (8 : ℤ) ∣ valuation_int_part (v (w i))) (a : Fin 4 → L) (ha : ∀ i, a i ^ 8 = algebraMap F L (w i))
    (hgen : Algebra.adjoin F (Set.range a) = ⊤) (O : ValuationSubring L)
    (hO : ∀ g, algebraMap F L g ∈ O ↔ v g ≤ 1) :
    ∃ b : Fin 4 → L, (∀ i, ∃ g, v g = 1 ∧ b i ^ 8 = algebraMap F L g) ∧ ∀ y ∈ O, ∃ z s : L,
      z ∈ Subring.closure ({x : L | ∃ g : F, v g ≤ 1 ∧ x = algebraMap F L g} ∪ Set.range b) ∧ s ∈ Subring.closure ({x : L | ∃ g : F, v g ≤ 1 ∧ x = algebraMap F L g} ∪ Set.range b) ∧ O.valuation s = 1 ∧ y * s = z := by
  have hlg := boolean_component_weight.1
  have h_val_nonzero_3 : v π ≠ 0 := by
    intro h
    rw [h] at hπ
    simp [valuation_int_part] at hπ
  have pi_ne_zero_2 : π ≠ 0 := fun h => h_val_nonzero_3 (by rw [h, map_zero])
  have h_val_lt_one_14 : v π < 1 := delta_lt_one (v π) h_val_nonzero_3 (hlg π) hπ
  have complex_sign_to_zmod2 : ∀ g : F, g ≠ 0 → v g = v π ^ valuation_int_part (v g) := fun g hg =>
    gamma_log_exp_relation _ _ ((map_ne_zero v).2 hg) h_val_nonzero_3 (hlg g) (hlg π) hπ
  have hp0 : algebraMap F L π ≠ 0 := (map_ne_zero _).2 pi_ne_zero_2
  have truncated_lemma : ∀ i, valuation_int_part (v (w i)) = 8 * (valuation_int_part (v (w i)) / 8) := fun i =>
    (Int.mul_ediv_cancel' (z_sub_x_ne_zero i)).symm
  let b : Fin 4 → L := fun i => a i / algebraMap F L π ^ (valuation_int_part (v (w i)) / 8)
  have hb : ∀ i, ∃ g, v g = 1 ∧ b i ^ 8 = algebraMap F L g := by
    intro i
    refine ⟨w i / π ^ (8 * (valuation_int_part (v (w i)) / 8)), ?_, ?_⟩
    · rw [map_div₀, map_zpow₀, ← truncated_lemma i, ← complex_sign_to_zmod2 (w i) (hw i)]
      exact div_self ((map_ne_zero v).2 (hw i))
    · simp only [b, div_pow, ha i, map_div₀, map_zpow₀]
      rw [← zpow_natCast (_ ^ _), ← zpow_mul, mul_comm]
      norm_num
  set S : Subring L := Subring.closure
    ({x : L | ∃ g : F, v g ≤ 1 ∧ x = algebraMap F L g} ∪ Set.range b) with hS
  have comap_witness : ∀ x ∈ S, x ∈ O := by
    intro x hx
    have hle : S ≤ O.toSubring := by
      rw [hS, Subring.closure_le]
      rintro x (⟨g, hg, rfl⟩ | ⟨i, rfl⟩)
      · exact (hO g).2 hg
      · obtain ⟨g, hg1, iterate_lower_bound⟩ := hb i
        by_cases corollary_Q : b i = 0
        · rw [corollary_Q]
          exact O.zero_mem
        have h1 : b i ^ 8 ∈ O := iterate_lower_bound ▸ (hO g).2 hg1.le
        rcases O.mem_or_inv_mem (b i) with h | h
        · exact h
        · have e : b i = b i ^ 8 * (b i)⁻¹ ^ 7 := by
            rw [inv_pow, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero _ corollary_Q)]
            ring
          show b i ∈ O
          rw [e]
          exact mul_mem h1 (pow_mem h 7)
    exact hle hx
  have h_normalized_blowup : algebraMap F L π ∈ S := Subring.subset_closure (Or.inl ⟨π, h_val_lt_one_14.le, rfl⟩)
  have w_pow_in_ring : O.valuation (algebraMap F L π) < 1 := by
    refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 ((hO π).2 h_val_lt_one_14.le)) fun h => ?_
    have hi : (algebraMap F L π)⁻¹ ∈ O :=
      (O.valuation_le_one_iff _).1 (by rw [map_inv₀, h, inv_one])
    rw [← map_inv₀, hO, map_inv₀] at hi
    have : (1 : Γ) ≤ v π := by
      calc (1 : Γ) = v π * (v π)⁻¹ := (mul_inv_cancel₀ h_val_nonzero_3).symm
        _ ≤ v π := mul_le_of_le_one_right' hi
    exact absurd h_val_lt_one_14 (not_lt.2 this)
  have c_choice : ∀ c : K, c ≠ 0 → O.valuation (algebraMap K L c) = 1 := by
    intro c hc
    have hc' : algebraMap K F c ≠ 0 := (map_ne_zero _).2 hc
    have h1 : v (algebraMap K F c) = 1 := by rw [complex_sign_to_zmod2 _ hc', boolean_component_weight.2 c, zpow_zero]
    rw [IsScalarTower.algebraMap_apply K F L]
    apply le_antisymm ((O.valuation_le_one_iff _).2 ((hO _).2 h1.le))
    have hi : (algebraMap F L (algebraMap K F c))⁻¹ ∈ O := by
      rw [← map_inv₀]
      exact (hO _).2 (by rw [map_inv₀, h1, inv_one])
    rw [← O.valuation_le_one_iff, map_inv₀] at hi
    have kernel_nonzero_3 : O.valuation (algebraMap F L (algebraMap K F c)) ≠ 0 :=
      (map_ne_zero _).2 ((map_ne_zero _).2 hc')
    calc (1 : O.ValueGroup) = O.valuation (algebraMap F L (algebraMap K F c)) *
          (O.valuation (algebraMap F L (algebraMap K F c)))⁻¹ := (mul_inv_cancel₀ kernel_nonzero_3).symm
      _ ≤ O.valuation (algebraMap F L (algebraMap K F c)) := mul_le_of_le_one_right' hi
  have h_ratio_well_def : Algebra.adjoin F (Set.range b) = ⊤ := by
    rw [eq_top_iff, ← hgen, Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have e : a i = algebraMap F L (π ^ (valuation_int_part (v (w i)) / 8)) * b i := by
      simp only [b, map_zpow₀]
      rw [mul_div_cancel₀ _ (zpow_ne_zero _ hp0)]
    rw [e]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin ⟨i, rfl⟩)
  have hrep : ∀ y : L, ∃ n : ℕ, ∃ z0 ∈ S, y * algebraMap F L π ^ n = z0 := by
    intro y
    have hy : y ∈ Algebra.adjoin F (Set.range b) := h_ratio_well_def ▸ Algebra.mem_top
    induction hy using Algebra.adjoin_induction with
    | mem x hx => exact ⟨0, x, Subring.subset_closure (Or.inr hx), by simp⟩
    | algebraMap g =>
      by_cases hg : g = 0
      · exact ⟨0, 0, S.zero_mem, by simp [hg]⟩
      refine ⟨(-valuation_int_part (v g)).toNat, algebraMap F L (g * π ^ (-valuation_int_part (v g)).toNat),
        Subring.subset_closure (Or.inl ⟨_, ?_, rfl⟩), by simp⟩
      have injective_power_product := complex_sign_to_zmod2 g hg
      generalize valuation_int_part (v g) = m at injective_power_product ⊢
      rw [map_mul, map_pow, injective_power_product, ← zpow_natCast, ← zpow_add₀ h_val_nonzero_3]
      have hm : m + ((-m).toNat : ℤ) = ((m + ((-m).toNat : ℤ)).toNat : ℤ) :=
        (Int.toNat_of_nonneg (by omega)).symm
      rw [hm, zpow_natCast]
      exact pow_le_one' h_val_lt_one_14.le _
    | add x y _ _ hx hy =>
      obtain ⟨n1, derivation_pair_in_closure, coordinate_satisfies_H, e1⟩ := hx
      obtain ⟨norm_of_two_eq_half, total_scale, hz2, e2⟩ := hy
      refine ⟨n1 + norm_of_two_eq_half, derivation_pair_in_closure * algebraMap F L π ^ norm_of_two_eq_half + total_scale * algebraMap F L π ^ n1,
        S.add_mem (S.mul_mem coordinate_satisfies_H (S.pow_mem h_normalized_blowup _)) (S.mul_mem hz2 (S.pow_mem h_normalized_blowup _)), ?_⟩
      rw [← e1, ← e2]
      ring
    | mul x y _ _ hx hy =>
      obtain ⟨n1, derivation_pair_in_closure, coordinate_satisfies_H, e1⟩ := hx
      obtain ⟨norm_of_two_eq_half, total_scale, hz2, e2⟩ := hy
      refine ⟨n1 + norm_of_two_eq_half, derivation_pair_in_closure * total_scale, S.mul_mem coordinate_satisfies_H hz2, ?_⟩
      rw [← e1, ← e2]
      ring
  have hdesc : ∀ n : ℕ, ∀ y ∈ O, ∀ z0 ∈ S, y * algebraMap F L π ^ n = z0 →
      ∃ z ∈ S, ∃ s ∈ S, O.valuation s = 1 ∧ y * s = z := by
    intro n
    induction n with
    | zero =>
      intro y _ z0 norm_nonneg_z e
      exact ⟨z0, norm_nonneg_z, 1, S.one_mem, map_one _, by rw [← e]; simp⟩
    | succ n ih =>
      intro y hy z0 norm_nonneg_z e
      obtain ⟨c, z', s', hz', hs', hs1, hc⟩ := approximation_subring_closure K F L v boolean_component_weight π hπ hres O hO b hb z0 norm_nonneg_z
      have hc0 : c = 0 := by
        by_contra hc0
        have h1 := c_choice c hc0
        have e2 : algebraMap K L c * s' = z0 * s' - algebraMap F L π * z' := by
          rw [← hc]
          ring
        have hy1 : O.valuation y ≤ 1 := (O.valuation_le_one_iff _).2 hy
        have coordinate_satisfies_H : O.valuation z' ≤ 1 := (O.valuation_le_one_iff _).2 (comap_witness z' hz')
        have hA : O.valuation (z0 * s') < 1 := by
          rw [← e, map_mul, hs1, mul_one, map_mul, map_pow, pow_succ, ← mul_assoc]
          refine lt_of_le_of_lt (mul_le_mul_left (mul_le_one' hy1 (pow_le_one' w_pow_in_ring.le _)) _) ?_
          rwa [one_mul]
        have hB : O.valuation (algebraMap F L π * z') < 1 := by
          rw [map_mul]
          exact lt_of_le_of_lt (mul_le_of_le_one_right' coordinate_satisfies_H) w_pow_in_ring
        have hC := O.valuation.map_sub (z0 * s') (algebraMap F L π * z')
        rw [← e2, map_mul, h1, hs1, one_mul] at hC
        exact absurd (lt_of_le_of_lt hC (max_lt hA hB)) (lt_irrefl _)
      rw [hc0, map_zero, sub_zero] at hc
      have ratio_bilinear_derivation_difference : (y * s') * algebraMap F L π ^ n = z' := by
        apply mul_left_cancel₀ hp0
        rw [← hc, ← e]
        ring
      obtain ⟨z, hz, s, hs, h_s1_ne_zero, bounded_rational_projection_from_linear_map⟩ := ih (y * s') (mul_mem hy (comap_witness s' hs')) z' hz' ratio_bilinear_derivation_difference
      exact ⟨z, hz, s' * s, S.mul_mem hs' hs, by rw [map_mul, hs1, h_s1_ne_zero, one_mul],
        by rw [← bounded_rational_projection_from_linear_map]; ring⟩
  refine ⟨b, hb, fun y hy => ?_⟩
  obtain ⟨n, z0, norm_nonneg_z, e⟩ := hrep y
  obtain ⟨z, hz, s, hs, hs1, e'⟩ := hdesc n y hy z0 norm_nonneg_z e
  exact ⟨z, s, hz, hs, hs1, e'⟩

theorem integer_val_one_eq_zero : valuation_int_part (1 : Γ) = 0 := by
  unfold valuation_int_part
  simp
  rfl

theorem gamma_le_one_iff_nonneg_int_val (γ : Γ) (h : log_cubed_bound γ = 0) : γ ≤ 1 ↔ 0 ≤ valuation_int_part γ := by
  rcases eq_or_ne γ 0 with rfl | hγ
  · simp [valuation_int_part]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h ⊢
  rw [← WithZero.coe_one, WithZero.coe_le_coe, ← Multiplicative.toAdd_le, toAdd_one,
    Prod.Lex.le_iff]
  simp only [ofLex_zero, Prod.fst_zero, Prod.snd_zero, h, lt_irrefl, true_and, false_or]
  omega


theorem derivation_preserves_valuation_subring_valuation_extension_theory (K F L : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Field L] [Algebra K F] [Algebra F L]
    [Algebra K L] [IsScalarTower K F L] (D : Derivation K F F) (def_weighted_class : Derivation K L L)
    (hDL : ∀ g, def_weighted_class (algebraMap F L g) = algebraMap F L (D g)) (u : Fin 4 → F) (a : Fin 4 → L)
    (hF : transcendental_degree_one_with_rational_algebraic K F) (hD : derivation_kernel_condition D) (hu : ∀ i, u i ≠ 0) (hu0 : u 0 = 1)
    (h_extra_12 : valuation_divisibility_property_valuation_dichotomy_main K u (fun _ e => 8 ∣ e)) (ha : ∀ i, a i ^ 8 = algebraMap F L (u i))
    (hgen : Algebra.adjoin F (Set.range a) = ⊤) (v : Valuation F Γ) (boolean_component_weight : theory_with_continuous_lub K v) (ht : ∃ t, valuation_int_part (v t) ≠ 0)
    (O : ValuationSubring L) (hO : ∀ g, algebraMap F L g ∈ O ↔ v g ≤ 1) :
    (∀ y ∈ O, def_weighted_class y ∈ O) ∧ O ∈ upper_range_set K L := by
  obtain ⟨v', hv', ⟨π, hπ⟩, h_mul_self_sqrt⟩ := exists_normalized_valuation K F v boolean_component_weight ht
  have hres := approximation_by_base_element_valuation_extension_theory K F hF v' hv' ⟨π, by rw [hπ]; exact one_ne_zero⟩
  have hreg : ∀ g, v' g ≤ 1 → v' (D g) ≤ 1 := hD.reg v' hv'
  have h_comap_bound : ∀ g, algebraMap F L g ∈ O ↔ v' g ≤ 1 := fun g => (hO g).trans (h_mul_self_sqrt g).symm
  have hA := h_extra_12 v' hv' ⟨π, hπ⟩
  have z_sub_x_ne_zero : ∀ i, (8 : ℤ) ∣ valuation_int_part (v' (u i)) := by
    intro i
    have hi : (8 : ℤ) ∣ valuation_int_part (v' (u i)) - valuation_int_part (norm_sup v' u) := hA i
    have h0 : (8 : ℤ) ∣ valuation_int_part (v' (u 0)) - valuation_int_part (norm_sup v' u) := hA 0
    rw [hu0, map_one, integer_val_one_eq_zero, zero_sub, dvd_neg] at h0
    simpa using dvd_add hi h0
  obtain ⟨b, hb, hy⟩ := main_existence_eighth_root_generators K F L v' hv' π hπ hres u hu z_sub_x_ne_zero a ha hgen O h_comap_bound
  have hH := fun z hz => derivation_preserves_valuation_subring_subring_closure K F L D def_weighted_class hDL v' hv' hreg O h_comap_bound b hb z hz
  have h_val_one_unit : ∀ s : L, O.valuation s = 1 → s ≠ 0 ∧ s⁻¹ ∈ O := by
    intro s hs
    have hs0 : s ≠ 0 := by rintro rfl; simp at hs
    refine ⟨hs0, ?_⟩
    rw [← O.valuation_le_one_iff, map_inv₀, hs, inv_one]
  have hconst : ∀ c : K, algebraMap K L c ∈ O := by
    intro c
    rw [IsScalarTower.algebraMap_apply K F L, h_comap_bound, gamma_le_one_iff_nonneg_int_val _ (hv'.1 _), hv'.2 c]
  have h_val_lt_one_11 : O.valuation (algebraMap F L π) < 1 := by
    have hle : v' π ≤ 1 := (gamma_le_one_iff_nonneg_int_val _ (hv'.1 π)).2 (by rw [hπ]; norm_num)
    have h_level_bound : v' π ≠ 1 := by
      intro h; rw [h, integer_val_one_eq_zero] at hπ; exact zero_ne_one hπ
    have pi_ne_zero_2 : π ≠ 0 := by rintro rfl; rw [map_zero] at hπ; simp [valuation_int_part] at hπ
    refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 ((h_comap_bound π).2 hle)) fun h => h_level_bound ?_
    have hinv : v' π⁻¹ ≤ 1 := by
      rw [← h_comap_bound, map_inv₀, ← O.valuation_le_one_iff, map_inv₀, h, inv_one]
    have h1 : v' π * v' π⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ pi_ne_zero_2, map_one]
    refine le_antisymm hle ?_
    calc (1 : Γ) = v' π * v' π⁻¹ := h1.symm
      _ ≤ v' π * 1 := mul_le_mul_right hinv _
      _ = v' π := mul_one _
  have h_residue_eq : ∀ z ∈ Subring.closure
      ({x : L | ∃ g : F, v' g ≤ 1 ∧ x = algebraMap F L g} ∪ Set.range b),
      ∃ c : K, O.valuation (z - algebraMap K L c) < 1 := by
    intro z hz
    obtain ⟨c, z', s', hz', -, hs', he⟩ := approximation_subring_closure K F L v' hv' π hπ hres O h_comap_bound b hb z hz
    refine ⟨c, ?_⟩
    have z_prime_in_o := (hH z' hz').1
    have global_presentation_existence_conjecture_trivial := congrArg O.valuation he
    rw [map_mul, map_mul, hs', mul_one] at global_presentation_existence_conjecture_trivial
    rw [global_presentation_existence_conjecture_trivial]
    calc O.valuation (algebraMap F L π) * O.valuation z'
        ≤ O.valuation (algebraMap F L π) * 1 :=
          mul_le_mul_right ((O.valuation_le_one_iff _).2 z_prime_in_o) _
      _ = O.valuation (algebraMap F L π) := mul_one _
      _ < 1 := h_val_lt_one_11
  refine ⟨fun y h_key_input => ?_, hconst, fun y h_key_input => ?_⟩
  · obtain ⟨z, s, hz, hs, integrality_under_hasse_derivative_property, unique_derivation_implies_homogeneous_irreducibility⟩ := hy y h_key_input
    obtain ⟨-, hDz⟩ := hH z hz
    obtain ⟨-, hDs⟩ := hH s hs
    obtain ⟨hs0, hsi⟩ := h_val_one_unit s integrality_under_hasse_derivative_property
    have h_d_eq_eval : def_weighted_class y = (def_weighted_class z - y * def_weighted_class s) * s⁻¹ := by
      rw [← unique_derivation_implies_homogeneous_irreducibility, Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_sub_cancel_left, mul_comm s,
        mul_assoc, mul_inv_cancel₀ hs0, mul_one]
    rw [h_d_eq_eval]
    exact mul_mem (sub_mem hDz (mul_mem h_key_input hDs)) hsi
  · obtain ⟨z, s, hz, hs, integrality_under_hasse_derivative_property, unique_derivation_implies_homogeneous_irreducibility⟩ := hy y h_key_input
    obtain ⟨char_zero_extension, hcz⟩ := h_residue_eq z hz
    obtain ⟨cs, hcs⟩ := h_residue_eq s hs
    have decomp_vanishing : cs ≠ 0 := by
      rintro rfl
      rw [map_zero, sub_zero, integrality_under_hasse_derivative_property] at hcs
      exact lt_irrefl _ hcs
    refine ⟨char_zero_extension / cs, ?_⟩
    have kernel_nonzero_3 : algebraMap K L cs ≠ 0 := (map_ne_zero _).2 decomp_vanishing
    have e : algebraMap K L char_zero_extension / algebraMap K L cs * algebraMap K L cs = algebraMap K L char_zero_extension :=
      div_mul_cancel₀ _ kernel_nonzero_3
    have v_le_bound_expr : (y - algebraMap K L (char_zero_extension / cs)) * s =
        (z - algebraMap K L char_zero_extension) - algebraMap K L (char_zero_extension / cs) * (s - algebraMap K L cs) := by
      rw [← unique_derivation_implies_homogeneous_irreducibility, map_div₀]
      linear_combination -e
    have h_projection := congrArg O.valuation v_le_bound_expr
    rw [map_mul, integrality_under_hasse_derivative_property, mul_one] at h_projection
    rw [h_projection]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hcz ?_)
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hconst _))) hcs

theorem derivation_lift_preserves_valuation_subring (K L : Type) [Field K] [Field L] [Algebra K L] (def_weighted_class : Derivation K L L)
    (ω : Ω[L⁄K]) (hω : ω ∈ kaehler_differential_submodule_heights_valuations_kahler K L) (O : ValuationSubring L)
    (hc : ∀ c : K, algebraMap K L c ∈ O) (hO : ∀ y ∈ O, def_weighted_class y ∈ O) :
    def_weighted_class.liftKaehlerDifferential ω ∈ O := by
  simp only [kaehler_differential_submodule_heights_valuations_kahler, Submodule.mem_iInf] at hω
  have h := hω O hc
  clear hω
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, c_choice, u, h_u_good, rfl⟩ := hx
    rw [LinearMap.map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul]
    exact mul_mem c_choice (hO u h_u_good)
  | zero => rw [map_zero]; exact zero_mem O
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx =>
    rw [← algebraMap_smul L a x, LinearMap.map_smul, smul_eq_mul]
    exact mul_mem (hc a) hx

theorem transcendence_degree_bound_one (K L : Type) [Field K] [Field L] [Algebra K L] (def_weighted_class : Derivation K L L)
    (hinj : ∀ ω : Ω[L⁄K], def_weighted_class.liftKaehlerDifferential ω = 0 → ω = 0)
    (hconst : ∀ x : L, (∀ O : ValuationSubring L, (∀ c : K, algebraMap K L c ∈ O) → (∀ y ∈ O, def_weighted_class y ∈ O) →
      x ∈ O) → ∃ c : K, x = algebraMap K L c) :
    kaehler_differential_rank K L ≤ 1 := by
  classical
  let φ : kaehler_differential_submodule_heights_valuations_kahler K L →ₗ[K] L :=
    (def_weighted_class.liftKaehlerDifferential.restrictScalars K).comp (kaehler_differential_submodule_heights_valuations_kahler K L).subtype
  have hφ : ∀ ω, φ ω ∈ K ∙ (1 : L) := by
    intro ω
    obtain ⟨c, hc⟩ := hconst _ fun O hc hO => derivation_lift_preserves_valuation_subring K L def_weighted_class ω ω.2 O hc hO
    rw [Submodule.mem_span_singleton]
    exact ⟨c, by rw [← Algebra.algebraMap_eq_smul_one]; exact hc.symm⟩
  let ψ := φ.codRestrict (K ∙ (1 : L)) hφ
  have hψ : Function.Injective ψ := by
    intro a b hab
    have hab' : def_weighted_class.liftKaehlerDifferential (a : Ω[L⁄K]) = def_weighted_class.liftKaehlerDifferential b :=
      congrArg Subtype.val hab
    apply Subtype.ext
    have h0 := hinj ((a : Ω[L⁄K]) - b) (by rw [map_sub]; exact sub_eq_zero.2 hab')
    exact sub_eq_zero.1 h0
  unfold kaehler_differential_rank
  calc finrank K (kaehler_differential_submodule_heights_valuations_kahler K L) ≤ finrank K (K ∙ (1 : L)) :=
        LinearMap.finrank_le_finrank_of_injective hψ
    _ ≤ 1 := (finrank_span_singleton one_ne_zero).le

end def_structured_instance

theorem quadratic_adjoin_root : auxiliary_decomposition_data_height_bound_specialization := by
  intro K F _ _ _ _ _ D u v hC hD hu hu0 h_extra_12 boolean_component_weight ht
  obtain ⟨L, _, _, _, _, a, hfin, hgen, ha, hL⟩ := def_structured_instance.exists_eighth_root_extension K F hC u
  obtain ⟨def_weighted_class, hDL⟩ := def_structured_instance.derivation_extension_valuation_extension_theory K F L D
  obtain ⟨t0, height_of_finite_family_nonneg, h_span_finite⟩ := hC.1
  have h_diff_det : def_weighted_class (algebraMap F L t0) ≠ 0 := by
    rw [hDL]
    intro h
    have h' : D t0 = 0 := (algebraMap F L).injective (by rw [h, map_zero])
    obtain ⟨c, hc⟩ := hD.ker t0 h'
    exact height_of_finite_family_nonneg (hc ▸ isAlgebraic_algebraMap c)
  have hinj := def_structured_instance.kaehler_differential_trivial K F L t0 h_span_finite def_weighted_class h_diff_det
  have hK : ∀ (w : Valuation F Γ), theory_with_continuous_lub K w → (∃ t, valuation_int_part (w t) ≠ 0) → ∀ O : ValuationSubring L,
      (∀ g, algebraMap F L g ∈ O ↔ w g ≤ 1) → (∀ y ∈ O, def_weighted_class y ∈ O) ∧ O ∈ upper_range_set K L :=
    fun w hw h_const_apply O hO => def_structured_instance.derivation_preserves_valuation_subring_valuation_extension_theory K F L D def_weighted_class hDL u a hC hD hu hu0 h_extra_12 ha hgen w hw h_const_apply O hO
  refine ⟨L, inferInstance, inferInstance, IsScalarTower.toAlgHom K F L, a, hL, ?_,
    fun i => by simpa using ha i, ?_⟩
  · refine def_structured_instance.transcendence_degree_bound_one K L def_weighted_class hinj fun x hx => ?_
    refine def_structured_instance.integral_element_is_from_base K F L (fun g hg => hD.const g hg) x fun w hw h_const_apply O hO => ?_
    exact hx O (hK w hw h_const_apply O hO).2.1 (hK w hw h_const_apply O hO).1
  · obtain ⟨O, hO⟩ := def_structured_instance.valuation_extends_to_algebraic_extension F L v
    exact ⟨O, (hK v boolean_component_weight ht O hO).2, fun g => by simpa using hO g⟩

end bounded_height_framework.valuation_dichotomy_main.equal_sums_powers_main
