import Proofs.subalgebra_extension_existence

noncomputable section

open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.differential_operator_structure.coprime_polynomial_existence.laurent_negative_part
open integral_covering_and_lifting integral_covering_and_lifting.coefficient_bundle

private theorem coeff_negative_indices_finite {E : Type} [Field E] (y : E⸨X⸩) :
    {l : ℕ | y.coeff (-(l : ℤ)) ≠ 0}.Finite := by
  refine (Set.finite_Iic (-y.order).toNat).subset fun l hl => ?_
  simp only [Set.mem_Iic]
  by_contra h
  exact hl (HahnSeries.coeff_eq_zero_of_lt_order (by omega))

private theorem hahn_series_order_eq_eventual_arithmetic_properties {E : Type} [Field E] {x : E⸨X⸩} {n : ℤ} (h : x.coeff n ≠ 0)
    (hl : ∀ m < n, x.coeff m = 0) : x.order = n := by
  have hx := HahnSeries.ne_zero_of_coeff_ne_zero h
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h) (not_lt.mp fun hlt => ?_)
  have h0 := hl _ hlt
  rw [← HahnSeries.leadingCoeff_eq] at h0
  exact hx (HahnSeries.leadingCoeff_eq_zero.mp h0)

private def bounded_hull {E : Type} [Field E] (u : ℕ → E⸨X⸩) (y : E⸨X⸩) : E⸨X⸩ := ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) • u l

private theorem negative_part_sum_finite_support {E : Type} [Field E] (u : ℕ → E⸨X⸩) (y : E⸨X⸩) :
    (Function.support fun l : ℕ => y.coeff (-(l : ℤ)) • u l).Finite :=
  (coeff_negative_indices_finite y).subset fun l hl h => hl (by simp only [h, zero_smul])

private theorem construction_additive {E : Type} [Field E] (u : ℕ → E⸨X⸩) (y y' : E⸨X⸩) :
    bounded_hull u (y + y') = bounded_hull u y + bounded_hull u y' := by
  unfold bounded_hull
  rw [← finsum_add_distrib (negative_part_sum_finite_support u y) (negative_part_sum_finite_support u y')]
  exact finsum_congr fun l => by rw [HahnSeries.coeff_add, add_smul]

private theorem negative_part_smul {E : Type} [Field E] (u : ℕ → E⸨X⸩) (c : E) (y : E⸨X⸩) :
    bounded_hull u (c • y) = c • bounded_hull u y := by
  unfold bounded_hull
  rw [smul_finsum' c (negative_part_sum_finite_support u y)]
  exact finsum_congr fun l => by rw [HahnSeries.coeff_smul, smul_eq_mul, mul_smul]

private theorem zero_in_span {E : Type} [Field E] (u : ℕ → E⸨X⸩) : bounded_hull u 0 = 0 := by
  simp [bounded_hull]

private theorem tsum_eq_finsum_bounded_support {M : Type} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) (hf : ∀ l, N ≤ l → f l = 0) :
    ∑ᶠ l, f l = ∑ l ∈ Finset.range N, f l :=
  finsum_eq_sum_of_support_subset f fun l hl => by
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra h
    exact hl (hf l (not_lt.mp h))

private theorem coeff_negative_beyond_order_vanishes {E : Type} [Field E] (y : E⸨X⸩) (l : ℕ) (hl : (-y.order).toNat < l) :
    y.coeff (-(l : ℤ)) = 0 :=
  HahnSeries.coeff_eq_zero_of_lt_order (by omega)

private theorem v2_coefficient_product_formula {E : Type} [Field E] (u : ℕ → E⸨X⸩) (hu : ∀ l : ℕ, ∀ n < -(l : ℤ), (u l).coeff n = 0)
    (y : E⸨X⸩) (L : ℕ) (hL : ∀ l, L < l → y.coeff (-(l : ℤ)) = 0) :
    (∀ n < -(L : ℤ), (bounded_hull u y).coeff n = 0) ∧
      (bounded_hull u y).coeff (-(L : ℤ)) = y.coeff (-(L : ℤ)) * (u L).coeff (-(L : ℤ)) := by
  have hsum : bounded_hull u y = ∑ l ∈ Finset.range (L + 1), y.coeff (-(l : ℤ)) • u l :=
    tsum_eq_finsum_bounded_support _ _ fun l hl => by rw [hL l (by omega), zero_smul]
  rw [hsum]
  refine ⟨fun n hn => ?_, ?_⟩
  · rw [HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun l hl => ?_
    rw [Finset.mem_range] at hl
    rw [HahnSeries.coeff_smul, hu l n (by omega), smul_zero]
  · rw [HahnSeries.coeff_sum, Finset.sum_eq_single L]
    · rw [HahnSeries.coeff_smul, smul_eq_mul]
    · intro l hl kernel_nonzero
      rw [Finset.mem_range] at hl
      rw [HahnSeries.coeff_smul, hu l (-(L : ℤ)) (by omega), smul_zero]
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self L)) h

private theorem map_mul_laurent_series {F E : Type} [Field F] [Field E] [Algebra F E] (x y : F⸨X⸩) :
    (x * y).map (algebraMap F E) = x.map (algebraMap F E) * y.map (algebraMap F E) :=
  HahnSeries.map_mul ((algebraMap F E : F →+* E) : F →ₙ+* E)

theorem exists_equiv_extending_embedding (cells : pair_with_step_bound) {F E : Type} [Field F] [Field E] [Algebra F E] {g : ℕ}
    {A : Subalgebra F F⸨X⸩} (hA : order_gap_property g A) (ι : A →ₐ[F] E⸨X⸩) (μ : Eˣ)
    (hι : ∀ f : A, (ι f).order = f.1.order ∧ (ι f).leadingCoeff = (μ : E) ^ f.1.order * algebraMap F E f.1.leadingCoeff) :
    ∃ Φ : E⸨X⸩ ≃ₐ[E] E⸨X⸩, graded_automorphism μ Φ ∧ (∀ a : A, Φ (a.1.map (algebraMap F E)) = ι a) ∧
      ∃ C : step_function_structure_matrix_step_filtration_foundations E g, C.good_hypotheses ∧ C.ring = Algebra.adjoin E (Set.range ι) := by
  classical
  obtain ⟨C, hC, h_eval_sum_2, hCA⟩ := (cells.height_with_iff.h_order_valuation F g A).1 hA.1 hA.2
  have hbl := cells.height_with_iff.ring_span_char F g C hC
  obtain ⟨orbit_separation_bound, -, -, h_algebra_map_2, -⟩ := hbl.2.2.2.2.2.1 E (algebraMap F E)
  have h_normalized_blowup_2 := cells.height_with_iff.ring_span_char E g (C.map (algebraMap F E)) orbit_separation_bound
  have hfA : ∀ l, C.f l ∈ A := fun l => by rw [← hCA]; exact Algebra.subset_adjoin ⟨l, rfl⟩
  set ρ := algebraMap F E with hρ
  set b : ℕ → A := fun l => ⟨C.f l, hfA l⟩ with hb
  set u : ℕ → E⸨X⸩ := fun l => ι (b l) with hu
  have h_coeff_neg_zero : ∀ l : ℕ, ∀ n < -(l : ℤ), (C.f l).coeff n = 0 := fun l n hn => by
    have := h_eval_sum_2 l (n + l) (by omega)
    simpa [step_function_structure_matrix_step_filtration_foundations.c] using this
  have hf_top : ∀ l ∉ C.cardinality_delta_norm_bounds, (C.f l).coeff (-(l : ℤ)) = 1 := fun l hl => by
    simpa using hC.valuation_subring_span_decomposition l hl l hl
  have h_order_eq_neg : ∀ l ∉ C.cardinality_delta_norm_bounds, (C.f l).order = -(l : ℤ) := fun l hl =>
    hahn_series_order_eq_eventual_arithmetic_properties (by rw [hf_top l hl]; exact one_ne_zero) (h_coeff_neg_zero l)
  have h_zero_on_set : ∀ l ∈ C.cardinality_delta_norm_bounds, u l = 0 := fun l hl => by
    have : b l = 0 := Subtype.ext (hC.zero l hl)
    simp only [hu, this, map_zero]
  have h_order_lead : ∀ l ∉ C.cardinality_delta_norm_bounds, (u l).order = -(l : ℤ) ∧ (u l).leadingCoeff = (μ : E) ^ (-(l : ℤ)) := by
    intro l hl
    obtain ⟨h1, h2⟩ := hι (b l)
    rw [show ((b l : A) : F⸨X⸩) = C.f l from rfl] at h1 h2
    have hlead : (C.f l).leadingCoeff = 1 := by rw [HahnSeries.leadingCoeff_eq, h_order_eq_neg l hl, hf_top l hl]
    refine ⟨h1.trans (h_order_eq_neg l hl), ?_⟩
    rw [h2, h_order_eq_neg l hl, hlead, map_one, mul_one]
  have coeff_zero_3 : ∀ l : ℕ, ∀ n < -(l : ℤ), (u l).coeff n = 0 := fun l n hn => by
    by_cases hl : l ∈ C.cardinality_delta_norm_bounds
    · rw [h_zero_on_set l hl, HahnSeries.coeff_zero]
    · exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [(h_order_lead l hl).1]; exact hn)
  have coeff_neg_l : ∀ l ∉ C.cardinality_delta_norm_bounds, (u l).coeff (-(l : ℤ)) = (μ : E) ^ (-(l : ℤ)) := fun l hl => by
    rw [← (h_order_lead l hl).2, HahnSeries.leadingCoeff_eq, (h_order_lead l hl).1]
  have halg : ∀ c : F, algebraMap F E⸨X⸩ c = algebraMap E E⸨X⸩ (ρ c) := fun c => by
    rw [HahnSeries.algebraMap_apply', HahnSeries.algebraMap_apply']
    simp [PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C, hρ]
  have h_multiset_product_eq : ∀ a : A, bounded_hull u (a.1.map ρ) = ι a := by
    intro a
    set N := (-a.1.order).toNat + 1
    have hz : ∀ l, N ≤ l → a.1.coeff (-(l : ℤ)) = 0 := fun l hl => coeff_negative_beyond_order_vanishes _ l (by omega)
    have hrep : a = ∑ l ∈ Finset.range N, a.1.coeff (-(l : ℤ)) • b l := by
      apply Subtype.ext
      have h := (hbl.1 a.1).1 (by rw [hCA]; exact a.2)
      rw [tsum_eq_finsum_bounded_support _ N fun l hl => by rw [hz l hl, zero_smul]] at h
      refine h.trans ?_
      rw [AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [show a.1.coeff (-(l : ℤ)) • b l = algebraMap F A (a.1.coeff (-(l : ℤ))) * b l from Algebra.smul_def _ _,
        Subalgebra.coe_mul, smul_eq_algebraMap_mul]
      rfl
    conv_rhs => rw [hrep]
    rw [map_sum, bounded_hull, tsum_eq_finsum_bounded_support _ N fun l hl => by simp [hz l hl]]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [show a.1.coeff (-(l : ℤ)) • b l = algebraMap F A (a.1.coeff (-(l : ℤ))) * b l from Algebra.smul_def _ _,
      map_mul, AlgHom.commutes, HahnSeries.map_coeff, smul_eq_algebraMap_mul, halg]
  set C' := C.map ρ with hC'
  have witness_a : ∀ l, C'.f l = (C.f l).map ρ := fun l => rfl
  have h_multiset_product_2 : ∀ l, bounded_hull u (C'.f l) = u l := fun l => h_multiset_product_eq (b l)
  have h_deformation : ∀ y ∈ C'.ring, y ∈ Submodule.span E (Set.range C'.f) := by
    intro y hy
    have h := (h_normalized_blowup_2.1 y).1 hy
    rw [tsum_eq_finsum_bounded_support _ ((-y.order).toNat + 1)
      fun l hl => by rw [coeff_negative_beyond_order_vanishes y l (by omega), zero_smul]] at h
    rw [h]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have h_multiset_product_mul : ∀ l m, bounded_hull u (C'.f l * C'.f m) = bounded_hull u (C'.f l) * bounded_hull u (C'.f m) := by
    intro l m
    rw [h_multiset_product_2, h_multiset_product_2, witness_a, witness_a, ← map_mul_laurent_series]
    exact (h_multiset_product_eq (b l * b m)).trans (map_mul ι (b l) (b m))
  have span_pair_prop : ∀ y ∈ Submodule.span E (Set.range C'.f), ∀ y' ∈ Submodule.span E (Set.range C'.f),
      bounded_hull u (y * y') = bounded_hull u y * bounded_hull u y' := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      intro y' hy'
      induction hy' using Submodule.span_induction with
      | mem x' hx' =>
        obtain ⟨m, rfl⟩ := hx'
        exact h_multiset_product_mul l m
      | zero => rw [mul_zero, zero_in_span, mul_zero]
      | add x' y' _ _ h1 h2 => rw [mul_add, construction_additive, construction_additive, h1, h2, mul_add]
      | smul c x' _ h =>
        rw [smul_eq_algebraMap_mul, mul_left_comm, ← smul_eq_algebraMap_mul, ← smul_eq_algebraMap_mul, negative_part_smul,
          negative_part_smul, h, smul_eq_algebraMap_mul, smul_eq_algebraMap_mul, mul_left_comm]
    | zero => intro y' _; rw [zero_mul, zero_in_span, zero_mul]
    | add x x' _ _ h1 h2 =>
      intro y' hy'
      rw [add_mul, construction_additive, construction_additive, h1 y' hy', h2 y' hy', add_mul]
    | smul c x _ h =>
      intro y' hy'
      rw [smul_eq_algebraMap_mul, mul_assoc, ← smul_eq_algebraMap_mul, ← smul_eq_algebraMap_mul, negative_part_smul, negative_part_smul,
        h y' hy', smul_eq_algebraMap_mul, smul_eq_algebraMap_mul, mul_assoc]
  have h_map_one : (1 : F⸨X⸩).map ρ = 1 := by ext n; simp [HahnSeries.coeff_one]
  have h_multiset_product_one : bounded_hull u 1 = 1 := by
    have h1 := h_multiset_product_eq 1
    rw [OneMemClass.coe_one, h_map_one, map_one] at h1
    exact h1
  let ι' : C'.ring →ₐ[E] E⸨X⸩ :=
    { toFun := fun y => bounded_hull u y.1
      map_one' := h_multiset_product_one
      map_mul' := fun y y' => span_pair_prop y.1 (h_deformation y.1 y.2) y'.1 (h_deformation y'.1 y'.2)
      map_zero' := zero_in_span u
      map_add' := fun y y' => construction_additive u y.1 y'.1
      commutes' := fun c => by
        show bounded_hull u (algebraMap E E⸨X⸩ c) = algebraMap E E⸨X⸩ c
        rw [← mul_one (algebraMap E E⸨X⸩ c), ← smul_eq_algebraMap_mul, negative_part_smul, h_multiset_product_one] }
  have coeff_neg_zero_3 : ∀ l : ℕ, ∀ n < -(l : ℤ), (C'.f l).coeff n = 0 := fun l n hn => by
    rw [witness_a, HahnSeries.map_coeff, h_coeff_neg_zero l n hn, map_zero]
  have horder : ∀ y : C'.ring, (ι' y).order = y.1.order ∧
      (ι' y).leadingCoeff = (μ : E) ^ y.1.order * y.1.leadingCoeff := by
    rintro ⟨y, hy⟩
    show (bounded_hull u y).order = y.order ∧ (bounded_hull u y).leadingCoeff = (μ : E) ^ y.order * y.leadingCoeff
    by_cases hy0 : y = 0
    · subst hy0
      simp [zero_in_span]
    have hrep : bounded_hull C'.f y = y := ((h_normalized_blowup_2.1 y).1 hy).symm
    have add_order_eq_n : y.order ≤ 0 := by
      by_contra hpos
      replace hpos := not_le.mp hpos
      apply hy0
      rw [← hrep, bounded_hull]
      refine finsum_eq_zero_of_forall_eq_zero fun l => ?_
      rw [HahnSeries.coeff_eq_zero_of_lt_order (by omega), zero_smul]
    set L := (-y.order).toNat with hessian_def
    have h_covering_condition : y.order = -(L : ℤ) := by omega
    have hL : ∀ l, L < l → y.coeff (-(l : ℤ)) = 0 := fun l hl => coeff_negative_beyond_order_vanishes y l hl
    have hyL : y.coeff (-(L : ℤ)) ≠ 0 := by
      rw [← h_covering_condition, ← HahnSeries.leadingCoeff_eq]
      exact mt HahnSeries.leadingCoeff_eq_zero.mp hy0
    have sieve_nonzero_cond : L ∉ C.cardinality_delta_norm_bounds := by
      intro hg
      obtain ⟨-, hyc⟩ := v2_coefficient_product_formula C'.f coeff_neg_zero_3 y L hL
      rw [hrep, witness_a, hC.zero L hg, HahnSeries.map_coeff, HahnSeries.coeff_zero, map_zero, mul_zero] at hyc
      exact hyL hyc
    obtain ⟨ideal_restriction_norm_bound, htop⟩ := v2_coefficient_product_formula u coeff_zero_3 y L hL
    rw [coeff_neg_l L sieve_nonzero_cond] at htop
    have kernel_nonzero : (bounded_hull u y).coeff (-(L : ℤ)) ≠ 0 := by
      rw [htop]
      exact mul_ne_zero hyL (zpow_ne_zero _ μ.ne_zero)
    have h_is_open_t := hahn_series_order_eq_eventual_arithmetic_properties kernel_nonzero ideal_restriction_norm_bound
    refine ⟨h_is_open_t.trans h_covering_condition.symm, ?_⟩
    rw [HahnSeries.leadingCoeff_eq, h_is_open_t, htop, HahnSeries.leadingCoeff_eq, h_covering_condition, mul_comm]
  obtain ⟨-, h_is_iso_5, cell_result⟩ := cells.automorphism_ext_field E g C' μ orbit_separation_bound
  obtain ⟨Φ, hΦ, ht_second_component⟩ := cell_result ι' horder
  have section_bundle_quotient_2 : ∀ a : A, Φ (a.1.map ρ) = ι a := by
    intro a
    have := ht_second_component ⟨a.1.map ρ, h_algebra_map_2 a.1 (by rw [hCA]; exact a.2)⟩
    rw [← h_multiset_product_eq a]
    exact this.symm
  obtain ⟨C'', h_c_exists_2, -, hiso⟩ := h_is_iso_5 Φ hΦ
  refine ⟨Φ, hΦ, section_bundle_quotient_2, C'', h_c_exists_2, ?_⟩
  rw [← hiso.2]
  apply le_antisymm
  · show (Algebra.adjoin E (Set.range C'.f)).map (Φ : E⸨X⸩ →ₐ[E] E⸨X⸩) ≤ _
    rw [AlgHom.map_adjoin, Algebra.adjoin_le_iff]
    rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
    exact Algebra.subset_adjoin ⟨b l, (section_bundle_quotient_2 (b l)).symm⟩
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    exact Subalgebra.mem_map.mpr ⟨a.1.map ρ, h_algebra_map_2 a.1 (by rw [hCA]; exact a.2), section_bundle_quotient_2 a⟩

end bounded_height_framework.height_bound_conjectures_2.differential_operator_structure.coprime_polynomial_existence.laurent_negative_part
