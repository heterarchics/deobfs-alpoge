import Proofs.valuation_subring_extension_3
import Proofs.valuation_log_finset
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace reduction_valuation_roth
open MvPolynomial IntermediateField E291425 Pointwise Classical
noncomputable section
variable {κ Φ L σ ι : Type} [Field κ] [Field Φ] [Field L] [Algebra κ Φ]

structure relation_system_structure [Fintype σ] [Fintype ι] (j : Φ →+* L) (π : σ → ι) (x : σ → Φ) (lam : σ → L) : Prop where
  rel : ∀ i, ∑ s with π s = i, lam s * j (x s) = 0
  gen : Subfield.closure (Set.range j ∪ Set.range lam) = ⊤
  trdeg : Algebra.trdeg j.fieldRange L + Fintype.card ι = Fintype.card σ

def minimal_rank_of_relation_system (κ : Type) {Φ : Type} [Field κ] [Field Φ] [Algebra κ Φ] (l : List (Finset Φ)) : ℕ :=
  if Algebra.trdeg κ Φ = l.length ∧ ∀ c ∈ l, linear_indep_span c then sSup {N | ∃ (L : Type) (_ : Field L) (_ : Algebra κ L) (j : Φ →ₐ[κ] L)
    (lam : (Σ i : Fin l.length, l.get i) → L), relation_system_structure j.toRingHom Sigma.fst (fun s => (s.2 : Φ)) lam ∧
      Module.finrank (adjoin κ (Set.range lam)) L = N} else 0

def wt (l : List (Finset Φ)) (v : surjective_valuation_structure κ Φ) : ℕ := minimal_rank_of_relation_system κ (l.map (scaled_image_finset v))

theorem sup_val_le_exp_gauge (v : surjective_valuation_structure κ Φ) (a : Finset Φ) : a.sup v.val ≤ WithZero.exp (valuation_log_sup v a) := by
  by_cases h : a.sup v.val = 0
  · rw [h]; exact zero_le
  · rw [valuation_log_sup, WithZero.exp_log h]

theorem exists_max_val_nonzero_elem (v : surjective_valuation_structure κ Φ) {a : Finset Φ} (h : linear_indep_span a) :
    ∃ x ∈ a, x ≠ 0 ∧ a.sup v.val = v.val x := by
  obtain ⟨y, hy, hy0⟩ := h
  obtain ⟨x, hx, hxe⟩ := Finset.exists_mem_eq_sup a ⟨y, hy⟩ v.val
  refine ⟨x, hx, ?_, hxe⟩
  rintro rfl
  have : v.val y ≤ a.sup v.val := Finset.le_sup hy
  rw [hxe, map_zero] at this
  exact hy0 ((Valuation.zero_iff _).1 (le_antisymm this zero_le))

theorem span_val_ge_neg_gauge (v : surjective_valuation_structure κ Φ) {a : Finset Φ} {x : Φ} (h : x ∈ Submodule.span κ (a : Set Φ)) : v.valuation_bound_by_exp x (-valuation_log_sup v a) := by
  induction h using Submodule.span_induction with
  | mem y hy =>
    show v.val y ≤ WithZero.exp (-(-valuation_log_sup v a))
    rw [neg_neg]
    exact le_trans (Finset.le_sup (f := v.val) hy) (sup_val_le_exp_gauge v a)
  | zero => exact v.zero_all _
  | add y z _ _ hy hz => exact hy.add hz
  | smul c y _ hy => exact hy.smul c

theorem exists_elem_val_eq_neg_gauge (v : surjective_valuation_structure κ Φ) {a : Finset Φ} (h : linear_indep_span a) : ∃ x ∈ a, x ≠ 0 ∧ v.to_fin_conversion x = -valuation_log_sup v a := by
  obtain ⟨x, hx, hx0, he⟩ := exists_max_val_nonzero_elem v h
  exact ⟨x, hx, hx0, by rw [surjective_valuation_structure.to_fin_conversion, valuation_log_sup, he]⟩

theorem gauge_mul_additive (v : surjective_valuation_structure κ Φ) {a b : Finset Φ} (ha : linear_indep_span a) (hb : linear_indep_span b) :
    linear_indep_span (a * b) ∧ valuation_log_sup v (a * b) = valuation_log_sup v a + valuation_log_sup v b := by
  obtain ⟨x, hx, hx0, hxe⟩ := exists_max_val_nonzero_elem v ha
  obtain ⟨y, hy, hy0, h_y_decomp⟩ := exists_max_val_nonzero_elem v hb
  refine ⟨⟨x * y, Finset.mul_mem_mul hx hy, mul_ne_zero hx0 hy0⟩, ?_⟩
  have hs : (a * b).sup v.val = a.sup v.val * b.sup v.val := by
    apply le_antisymm
    · apply Finset.sup_le
      intro z hz
      obtain ⟨x', hx', y', hy', rfl⟩ := Finset.mem_mul.1 hz
      rw [map_mul]
      exact mul_le_mul' (Finset.le_sup (f := v.val) hx') (Finset.le_sup (f := v.val) hy')
    · rw [hxe, h_y_decomp, ← map_mul]
      exact Finset.le_sup (f := v.val) (Finset.mul_mem_mul hx hy)
  have hxv : v.val x ≠ 0 := by simpa using hx0
  have hyv : v.val y ≠ 0 := by simpa using hy0
  rw [valuation_log_sup, valuation_log_sup, valuation_log_sup, hs, hxe, h_y_decomp, WithZero.log_mul hxv hyv]

theorem gauge_pow_homogeneous (v : surjective_valuation_structure κ Φ) {a : Finset Φ} (ha : linear_indep_span a) (n : ℕ) : linear_indep_span (a ^ n) ∧ valuation_log_sup v (a ^ n) = n * valuation_log_sup v a := by
  induction n with
  | zero =>
    refine ⟨⟨1, by simp, one_ne_zero⟩, ?_⟩
    simp [valuation_log_sup, ← Finset.singleton_one]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := gauge_mul_additive v ih.1 ha
    rw [pow_succ]
    refine ⟨h1, ?_⟩
    rw [h2, ih.2]; push_cast; ring

theorem gauge_set_nonzero (v : surjective_valuation_structure κ Φ) {a : Finset Φ} (ha : linear_indep_span a) : linear_indep_span (scaled_image_finset v a) := by
  obtain ⟨x, hx, hx0, hxo⟩ := exists_elem_val_eq_neg_gauge v ha
  have hu0 : v.pair_AD_satisfies ^ valuation_log_sup v a ≠ 0 := zpow_ne_zero _ v.preimage_of_exp_neg_one_ne_zero
  have hu : x * v.pair_AD_satisfies ^ valuation_log_sup v a ≠ 0 := mul_ne_zero hx0 hu0
  have add_order_eq_n : v.to_fin_conversion (x * v.pair_AD_satisfies ^ valuation_log_sup v a) = 0 := by
    rw [v.valuation_mul_eq_add_valuation_log_properties hx0 hu0, surjective_valuation_structure.valuation_pow_int_valuation_log_properties, hxo, surjective_valuation_structure.log_valuation_of_preimage_eq_one]; ring
  have complex_sign_to_zmod2 : v.val (x * v.pair_AD_satisfies ^ valuation_log_sup v a) = 1 := by
    rw [v.maps_to_val_eq hu, add_order_eq_n]; rfl
  have hinv : v.val (x * v.pair_AD_satisfies ^ valuation_log_sup v a)⁻¹ = 1 := by rw [map_inv₀, complex_sign_to_zmod2, inv_one]
  have hm : x * v.pair_AD_satisfies ^ valuation_log_sup v a ∈ valuation_subring_of_valuation_reduction_valuation_roth v := (Valuation.mem_valuationSubring_iff _ _).2 complex_sign_to_zmod2.le
  have hmi : (x * v.pair_AD_satisfies ^ valuation_log_sup v a)⁻¹ ∈ valuation_subring_of_valuation_reduction_valuation_roth v := (Valuation.mem_valuationSubring_iff _ _).2 hinv.le
  refine ⟨valuation_reduced_set v (x * v.pair_AD_satisfies ^ valuation_log_sup v a), Finset.mem_image_of_mem _ hx, ?_⟩
  rw [valuation_reduced_set, dif_pos hm]
  intro h0
  rw [IsLocalRing.residue_eq_zero_iff] at h0
  apply (IsLocalRing.mem_maximalIdeal _).1 h0
  exact ⟨⟨⟨_, hm⟩, ⟨_, hmi⟩, Subtype.ext (mul_inv_cancel₀ hu), Subtype.ext (inv_mul_cancel₀ hu)⟩, rfl⟩

theorem closure_element_rational_form (E : Subfield L) (μ : σ → L) (x : L)
    (hx : x ∈ Subfield.closure ((E : Set L) ∪ Set.range μ)) :
    ∃ P Q : MvPolynomial σ E, aeval μ Q ≠ 0 ∧ x * aeval μ Q = aeval μ P := by
  rw [Subfield.mem_closure_iff] at hx
  obtain ⟨y, hy, z, hz, rfl⟩ := hx
  have key : ∀ w ∈ Subring.closure ((E : Set L) ∪ Set.range μ),
      ∃ P : MvPolynomial σ E, aeval μ P = w := by
    intro w hw
    have h1 : Subring.closure ((E : Set L) ∪ Set.range μ) =
        (Algebra.adjoin E (Set.range μ)).toSubring := by
      rw [Algebra.adjoin_eq_ring_closure]
      congr 2
      ext t
      constructor
      · intro ht
        exact ⟨⟨t, ht⟩, rfl⟩
      · rintro ⟨a, rfl⟩
        exact a.2
    rw [h1] at hw
    have hw' : w ∈ Algebra.adjoin E (Set.range μ) := hw
    rw [Algebra.adjoin_range_eq_range_aeval] at hw'
    obtain ⟨P, hP⟩ := hw'
    exact ⟨P, hP⟩
  obtain ⟨P, hP⟩ := key y hy
  obtain ⟨Q, hQ⟩ := key z hz
  by_cases norm_nonneg_z : z = 0
  · exact ⟨0, 1, by simp, by simp [norm_nonneg_z]⟩
  · exact ⟨P, Q, by rw [hQ]; exact norm_nonneg_z, by rw [hQ, hP, div_mul_cancel₀ _ norm_nonneg_z]⟩

theorem common_denominator_finite_set_reduction_valuation_roth (E : Subfield L) (μ : σ → L) (s : Finset ι) (g : ι → L)
    (hg : ∀ i ∈ s, g i ∈ Subfield.closure ((E : Set L) ∪ Set.range μ)) :
    ∃ D : MvPolynomial σ E, aeval μ D ≠ 0 ∧
      ∀ i ∈ s, ∃ P : MvPolynomial σ E, aeval μ D * g i = aeval μ P := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp, fun i hi => by simp at hi⟩
  | insert a s ha ih =>
    obtain ⟨D, hD, hDs⟩ := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    obtain ⟨P, Q, hQ, hPQ⟩ :=
      closure_element_rational_form E μ (g a) (hg a (Finset.mem_insert_self a s))
    refine ⟨D * Q, by rw [map_mul]; exact mul_ne_zero hD hQ, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ⟨D * P, by rw [map_mul, map_mul, ← hPQ]; ring⟩
    · obtain ⟨R, hR⟩ := hDs i hi
      exact ⟨R * Q, by rw [map_mul, map_mul, ← hR]; ring⟩

theorem linear_indep_coefficients_vanish (E F : Subfield L) (h : E ≤ F) (μ : σ → L)
    (hμ : AlgebraicIndependent F μ) (f : ι → L) (hf : ∀ i, f i ∈ F)
    (hli : LinearIndependent E f) (s : Finset ι) (P : ι → MvPolynomial σ E)
    (hsum : ∑ i ∈ s, aeval μ (P i) * f i = 0) : ∀ i ∈ s, P i = 0 := by
  let φ : E →+* F := Subfield.inclusion h
  let Q : MvPolynomial σ F := ∑ i ∈ s, C (⟨f i, hf i⟩ : F) * map φ (P i)
  have hQ : aeval μ Q = 0 := by
    rw [← hsum]
    simp only [Q, map_sum, map_mul, aeval_C]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]
    congr 1
    simp only [aeval_def, eval₂_map]
    rfl
  have h_log_height_nonneg_2 : Q = 0 := hμ (by rw [hQ, map_zero])
  intro i hi
  refine MvPolynomial.ext _ _ fun α => ?_
  have h2 : ∑ j ∈ s, (⟨f j, hf j⟩ : F) * φ ((P j).coeff α) = 0 := by
    have := congrArg (fun q : MvPolynomial σ F => q.coeff α) h_log_height_nonneg_2
    simpa [Q, coeff_sum, coeff_C_mul, coeff_map] using this
  have h3 := congrArg (fun t : F => (t : L)) h2
  simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, ZeroMemClass.coe_zero] at h3
  have hc : ∑ j ∈ s, ((P j).coeff α) • f j = 0 := by
    rw [← h3]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, mul_comm]
    rfl
  have := linearIndependent_iff'.mp hli s (fun j => (P j).coeff α) hc i hi
  simpa using this

theorem linear_indep_preserved_under_closure (E F : Subfield L) (h : E ≤ F) (μ : σ → L)
    (hμ : AlgebraicIndependent F μ) (f : ι → L) (hf : ∀ i, f i ∈ F)
    (hli : LinearIndependent E f) :
    LinearIndependent (Subfield.closure ((E : Set L) ∪ Set.range μ)) f := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  obtain ⟨D, hD, hDs⟩ := common_denominator_finite_set_reduction_valuation_roth E μ s (fun j => (g j : L)) (fun j _ => (g j).2)
  choose! P hP using hDs
  have hg' : ∑ j ∈ s, (g j : L) * f j = 0 := by
    rw [← hg]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def]
    rfl
  have hsum : ∑ j ∈ s, aeval μ (P j) * f j = 0 := by
    have h1 : ∑ j ∈ s, aeval μ D * ((g j : L) * f j) = 0 := by
      rw [← Finset.mul_sum, hg', mul_zero]
    rw [← h1]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← mul_assoc, hP j hj]
  have h0 := linear_indep_coefficients_vanish E F h μ hμ f hf hli s P hsum i hi
  have h4 : aeval μ D * (g i : L) = 0 := by rw [hP i hi, h0, map_zero]
  have h5 : (g i : L) = 0 := (mul_eq_zero.mp h4).resolve_left hD
  exact Subtype.ext h5

theorem closure_in_finite_dim_submodule (K F : Subfield L) (μ : σ → L) (hμK : ∀ s, μ s ∈ K)
    (S : Submodule K L) (hS : FiniteDimensional K S) (formally_smooth_5 : ∀ x ∈ F, x ∈ S) :
    ∀ y ∈ Subfield.closure ((F : Set L) ∪ Set.range μ), y ∈ S := by
  let A := Algebra.adjoin K (F : Set L)
  have analytic_bound : Subalgebra.toSubmodule A ≤ S := by
    rw [Algebra.adjoin_eq_span]
    have hc : (Submonoid.closure (F : Set L) : Set L) = F :=
      congrArg SetLike.coe (Submonoid.closure_eq F.toSubmonoid)
    rw [hc]
    exact Submodule.span_le.mpr formally_smooth_5
  have hA : FiniteDimensional K (Subalgebra.toSubmodule A) := Submodule.finiteDimensional_of_le analytic_bound
  have hA' : FiniteDimensional K A := hA
  have hinv : ∀ x ∈ A, x⁻¹ ∈ A := fun x hx => by
    have h1 : IsAlgebraic K (⟨x, hx⟩ : A) := Algebra.IsAlgebraic.isAlgebraic _
    obtain ⟨p, hp, hpx⟩ := h1
    refine A.inv_mem_of_algebraic (x := ⟨x, hx⟩) ⟨p, hp, ?_⟩
    have h2 := Polynomial.aeval_algHom_apply A.val (⟨x, hx⟩ : A) p
    rw [hpx, map_zero] at h2
    exact h2
  let a_k_r_le_f_r_small_k := A.toIntermediateField hinv
  have hle : Subfield.closure ((F : Set L) ∪ Set.range μ) ≤ a_k_r_le_f_r_small_k.toSubfield := by
    rw [Subfield.closure_le]
    rintro x (hx | ⟨s, rfl⟩)
    · exact Algebra.subset_adjoin hx
    · exact A.algebraMap_mem (⟨μ s, hμK s⟩ : K)
  intro y hy
  exact analytic_bound (hle hy)

theorem relfinrank_preserved_under_adjoining (E F : Subfield L) (h : E ≤ F) (μ : σ → L) (hμ : AlgebraicIndependent F μ) :
    (Subfield.closure (E ∪ Set.range μ)).relfinrank (Subfield.closure (F ∪ Set.range μ)) = E.relfinrank F := by
  have energy_eq : E ≤ Subfield.closure ((E : Set L) ∪ Set.range μ) :=
    fun x hx => Subfield.subset_closure (Or.inl hx)
  have hKM : Subfield.closure ((E : Set L) ∪ Set.range μ) ≤
      Subfield.closure ((F : Set L) ∪ Set.range μ) :=
    Subfield.closure_mono (Set.union_subset_union_left _ (fun x hx => h hx))
  rw [Subfield.relfinrank_eq_finrank_of_le hKM, Subfield.relfinrank_eq_finrank_of_le h]
  let b := Module.Basis.ofVectorSpace E (Subfield.extendScalars h)
  let f : Module.Basis.ofVectorSpaceIndex E (Subfield.extendScalars h) → L :=
    fun i => ((b i : Subfield.extendScalars h) : L)
  have hf : ∀ i, f i ∈ F := fun i => (b i).2
  have hli : LinearIndependent E f :=
    b.linearIndependent.map' (Subfield.extendScalars h).val.toLinearMap
      (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have h_lin_indep := linear_indep_preserved_under_closure E F h μ hμ f hf hli
  let g : Module.Basis.ofVectorSpaceIndex E (Subfield.extendScalars h) →
      Subfield.extendScalars hKM :=
    fun i => ⟨f i, Subfield.subset_closure (Or.inl (hf i))⟩
  have hg : LinearIndependent (Subfield.closure ((E : Set L) ∪ Set.range μ)) g :=
    LinearIndependent.of_comp (Subfield.extendScalars hKM).val.toLinearMap h_lin_indep
  by_cases hfin : Finite (Module.Basis.ofVectorSpaceIndex E (Subfield.extendScalars h))
  · have := Fintype.ofFinite (Module.Basis.ofVectorSpaceIndex E (Subfield.extendScalars h))
    have hS : FiniteDimensional (Subfield.closure ((E : Set L) ∪ Set.range μ))
        (Submodule.span (Subfield.closure ((E : Set L) ∪ Set.range μ)) (Set.range f)) :=
      FiniteDimensional.span_of_finite _ (Set.finite_range f)
    have formally_smooth_5 : ∀ x ∈ F, x ∈ Submodule.span (Subfield.closure ((E : Set L) ∪ Set.range μ))
        (Set.range f) := by
      intro x hx
      have hx' := b.sum_repr ⟨x, hx⟩
      have hx'' := congrArg (fun t : Subfield.extendScalars h => (t : L)) hx'
      simp only [AddSubmonoidClass.coe_finsetSum] at hx''
      rw [← hx'']
      refine Submodule.sum_mem _ fun i _ => ?_
      have hm : (((b.repr ⟨x, hx⟩ i) • b i : Subfield.extendScalars h) : L) =
          (⟨(b.repr ⟨x, hx⟩ i : L), energy_eq (b.repr ⟨x, hx⟩ i).2⟩ :
            Subfield.closure ((E : Set L) ∪ Set.range μ)) • f i := by
        rw [Algebra.smul_def, Algebra.smul_def]
        rfl
      rw [hm]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have h_deformation := closure_in_finite_dim_submodule (Subfield.closure ((E : Set L) ∪ Set.range μ)) F μ
      (fun s => Subfield.subset_closure (Or.inr ⟨s, rfl⟩)) _ hS formally_smooth_5
    have hle : Subalgebra.toSubmodule (Subfield.extendScalars hKM).toSubalgebra ≤
        Submodule.span (Subfield.closure ((E : Set L) ∪ Set.range μ)) (Set.range f) :=
      fun y hy => h_deformation y hy
    have hM : FiniteDimensional (Subfield.closure ((E : Set L) ∪ Set.range μ))
        (Subalgebra.toSubmodule (Subfield.extendScalars hKM).toSubalgebra) :=
      Submodule.finiteDimensional_of_le hle
    have hM' : FiniteDimensional (Subfield.closure ((E : Set L) ∪ Set.range μ))
        (Subfield.extendScalars hKM) := hM
    apply le_antisymm
    · calc Module.finrank _ (Subfield.extendScalars hKM)
          = Module.finrank (Subfield.closure ((E : Set L) ∪ Set.range μ))
              (Subalgebra.toSubmodule (Subfield.extendScalars hKM).toSubalgebra) := rfl
        _ ≤ Module.finrank (Subfield.closure ((E : Set L) ∪ Set.range μ))
              (Submodule.span (Subfield.closure ((E : Set L) ∪ Set.range μ)) (Set.range f)) :=
            Submodule.finrank_mono hle
        _ ≤ Fintype.card (Module.Basis.ofVectorSpaceIndex E (Subfield.extendScalars h)) :=
            finrank_range_le_card f
        _ = Module.finrank E (Subfield.extendScalars h) := (Module.finrank_eq_card_basis b).symm
    · rw [Module.finrank_eq_card_basis b]
      exact hg.fintype_card_le_finrank
  · have h1 : ¬ Module.Finite E (Subfield.extendScalars h) :=
      fun hh => hfin (Module.Finite.finite_basis b)
    have h2 : ¬ Module.Finite (Subfield.closure ((E : Set L) ∪ Set.range μ))
        (Subfield.extendScalars hKM) := fun hh => hfin hg.finite
    rw [Module.finrank_of_not_finite h1, Module.finrank_of_not_finite h2]
theorem equiv_valuations_common_max {F ι Γ Γ' : Type} [Field F] [LinearOrderedCommGroupWithZero Γ]
    [LinearOrderedCommGroupWithZero Γ'] (v : Valuation F Γ) (w : Valuation F Γ') (h : v.IsEquiv w)
    (s : Finset ι) (f : ι → F) : ∃ c : F, (s.sup fun i => v (f i)) = v c ∧ (s.sup fun i => w (f i)) = w c := by
  classical
  rcases s.eq_empty_or_nonempty with hs | hs
  · refine ⟨0, ?_, ?_⟩
    · rw [hs, Finset.sup_empty, map_zero]; exact le_antisymm bot_le zero_le
    · rw [hs, Finset.sup_empty, map_zero]; exact le_antisymm bot_le zero_le
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image s (fun i => v (f i)) hs
  refine ⟨f i, le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f := fun i => v (f i)) hi),
    le_antisymm (Finset.sup_le fun j hj => (h (f j) (f i)).mp (hmax j hj))
      (Finset.le_sup (f := fun i => w (f i)) hi)⟩
theorem valuation_ring_coeff_sup_mul (O : ValuationSubring Φ) (P Q : MvPolynomial σ Φ) :
    ((P * Q).support.sup fun α => O.valuation ((P * Q).coeff α)) =
      (P.support.sup fun α => O.valuation (P.coeff α)) * Q.support.sup fun α => O.valuation (Q.coeff α) := by
  classical
  let L := FractionRing (MvPolynomial σ Φ)
  let x : σ → L := fun s => algebraMap (MvPolynomial σ Φ) L (X s)
  have hx : AlgebraicIndependent Φ x :=
    (MvPolynomial.algebraicIndependent_X _ _ : AlgebraicIndependent Φ (X : σ → MvPolynomial σ Φ)).map'
      (f := IsScalarTower.toAlgHom Φ (MvPolynomial σ Φ) L) (IsFractionRing.injective _ _)
  obtain ⟨O', hcomap, h_comap_bound⟩ := valuation_subring_extension_comap O x hx
  let w : Valuation Φ O'.ValueGroup := O'.valuation.comap (algebraMap Φ L)
  have hw : ∀ a, w a = O'.valuation (algebraMap Φ L a) := fun a => rfl
  have heq : O.valuation.IsEquiv w := by
    apply Valuation.isEquiv_of_val_le_one
    intro a
    rw [O.valuation_le_one_iff, hw, O'.valuation_le_one_iff, ← ValuationSubring.mem_comap, hcomap]
  obtain ⟨c1, h_common_max_2, h_common_max⟩ := equiv_valuations_common_max O.valuation w heq (P * Q).support (P * Q).coeff
  obtain ⟨c2, val_int_zero, w_le_a_w⟩ := equiv_valuations_common_max O.valuation w heq P.support P.coeff
  obtain ⟨matrix_divisibility_implies_subspace_preservation, h_subspace_preserved, h_preserves_subtraction⟩ := equiv_valuations_common_max O.valuation w heq Q.support Q.coeff
  rw [h_common_max_2, val_int_zero, h_subspace_preserved, ← map_mul, heq.eq_iff, map_mul, ← h_common_max, ← w_le_a_w, ← h_preserves_subtraction]
  simp only [hw]
  rw [← h_comap_bound, ← h_comap_bound, ← h_comap_bound, map_mul, map_mul]
theorem unit_valuation_eq_one_reduction_valuation_roth (v : surjective_valuation_structure κ Φ) (x : valuation_subring_of_valuation_reduction_valuation_roth v) (h : IsLocalRing.residue (valuation_subring_of_valuation_reduction_valuation_roth v) x ≠ 0) :
    v.val (x : Φ) = 1 := by
  have hx : v.val (x : Φ) ≤ 1 := x.2
  refine le_antisymm hx (not_lt.1 fun hlt => h ?_)
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rintro ⟨u, rfl⟩
  have h1 : ((u : valuation_subring_of_valuation_reduction_valuation_roth v) : Φ) * ((u⁻¹ : (valuation_subring_of_valuation_reduction_valuation_roth v)ˣ) : valuation_subring_of_valuation_reduction_valuation_roth v) = 1 := by
    rw [← Subring.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]; rfl
  have h2 : v.val (((u⁻¹ : (valuation_subring_of_valuation_reduction_valuation_roth v)ˣ) : valuation_subring_of_valuation_reduction_valuation_roth v) : Φ) ≤ 1 := ((u⁻¹ : (valuation_subring_of_valuation_reduction_valuation_roth v)ˣ) : valuation_subring_of_valuation_reduction_valuation_roth v).2
  have h3 := congrArg v.val h1
  rw [map_mul, map_one] at h3
  have : v.val ((u : valuation_subring_of_valuation_reduction_valuation_roth v) : Φ) * v.val (((u⁻¹ : (valuation_subring_of_valuation_reduction_valuation_roth v)ˣ) : valuation_subring_of_valuation_reduction_valuation_roth v) : Φ) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right' h2) hlt
  rw [h3] at this
  exact lt_irrefl _ this

theorem alg_indep_option_elim (v : surjective_valuation_structure κ Φ) {ι : Type} (x : ι → valuation_subring_of_valuation_reduction_valuation_roth v)
    (hx : AlgebraicIndependent κ fun i => IsLocalRing.residue (valuation_subring_of_valuation_reduction_valuation_roth v) (x i)) :
    AlgebraicIndependent κ fun o : Option ι => o.elim v.pair_AD_satisfies fun i => (x i : Φ) := by
  let φ : MvPolynomial ι κ →+* valuation_subring_of_valuation_reduction_valuation_roth v := eval₂Hom ((algebraMap κ Φ).codRestrict (valuation_subring_of_valuation_reduction_valuation_roth v) (k_in_integral_closure_range v)) x
  have hA : ∀ Q : MvPolynomial ι κ, ((φ Q : valuation_subring_of_valuation_reduction_valuation_roth v) : Φ) = aeval (fun i => (x i : Φ)) Q := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a => simp [φ]
    | add p q hp hq => rw [map_add, map_add, ← hp, ← hq]; rfl
    | mul_X p i hp =>
      rw [map_mul, map_mul, ← hp, aeval_X]
      exact congrArg₂ (· * ·) rfl (by simp [φ])
  have hB : ∀ Q : MvPolynomial ι κ, IsLocalRing.residue (valuation_subring_of_valuation_reduction_valuation_roth v) (φ Q) =
      aeval (fun i => IsLocalRing.residue (valuation_subring_of_valuation_reduction_valuation_roth v) (x i)) Q := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a => simp only [φ, coe_eval₂Hom, eval₂_C, aeval_C]; rfl
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, hp, φ, eval₂Hom_X', aeval_X]
  have hC : ∀ y ∈ Algebra.adjoin κ (Set.range fun i => (x i : Φ)), v.val y ≤ 1 ∧ (y ≠ 0 → v.val y = 1) := by
    intro y hy
    rw [Algebra.adjoin_range_eq_range_aeval] at hy
    obtain ⟨Q, rfl⟩ := hy
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← hA Q]
    refine ⟨(φ Q).2, fun kernel_nonzero => unit_valuation_eq_one_reduction_valuation_roth v _ fun h0 => kernel_nonzero ?_⟩
    rw [hB] at h0
    rw [algebraicIndependent_iff.1 hx Q h0, map_zero]; rfl
  refine AlgebraicIndependent.option_iff.2 ⟨algebraicIndependent_iff.2 fun Q hQ => ?_, ?_⟩
  · apply algebraicIndependent_iff.1 hx Q
    rw [← hB, ← hA] at *
    have : φ Q = 0 := Subtype.ext hQ
    rw [this, map_zero]
  rw [transcendental_iff]
  have hu : v.val v.pair_AD_satisfies < 1 := by
    rw [v.valuation_of_preimage_eq_exp_neg_one, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  have hD : ∀ p : Polynomial (Algebra.adjoin κ (Set.range fun i => (x i : Φ))),
      v.val (Polynomial.aeval v.pair_AD_satisfies p) ≤ 1 := by
    intro p
    rw [Polynomial.aeval_eq_sum_range]
    refine Valuation.map_sum_le _ fun i _ => ?_
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul, map_pow]
    exact mul_le_one' (hC _ (p.coeff i).2).1 (pow_le_one' hu.le _)
  have key : ∀ n, ∀ p : Polynomial (Algebra.adjoin κ (Set.range fun i => (x i : Φ))),
      p.natDegree = n → Polynomial.aeval v.pair_AD_satisfies p = 0 → p = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro p hn hp
    by_contra kernel_nonzero
    have e := Polynomial.divX_mul_X_add p
    have hp' : Polynomial.aeval v.pair_AD_satisfies p =
        Polynomial.aeval v.pair_AD_satisfies p.divX * v.pair_AD_satisfies + ((p.coeff 0 : Algebra.adjoin κ (Set.range fun i => (x i : Φ))) : Φ) := by
      conv_lhs => rw [← e]
      simp
    by_cases hc : p.coeff 0 = 0
    · have h0 : Polynomial.aeval v.pair_AD_satisfies p.divX = 0 := by
        rw [hp', hc] at hp
        simpa [v.preimage_of_exp_neg_one_ne_zero] using hp
      have total_coeff_degree : p.natDegree ≠ 0 := fun h =>
        kernel_nonzero (by rw [Polynomial.eq_C_of_natDegree_eq_zero h, hc, map_zero])
      have h2 := ih (p.natDegree - 1) (by omega) p.divX
        Polynomial.natDegree_divX_eq_natDegree_tsub_one h0
      apply kernel_nonzero
      rw [← e, h2, hc]
      simp
    · have h_measure_bound : ((p.coeff 0 : Algebra.adjoin κ (Set.range fun i => (x i : Φ))) : Φ) ≠ 0 :=
        fun h => hc (by exact_mod_cast h)
      have h1 := (hC _ (p.coeff 0).2).2 h_measure_bound
      have hlt : v.val (Polynomial.aeval v.pair_AD_satisfies p.divX * v.pair_AD_satisfies) <
          v.val ((p.coeff 0 : Algebra.adjoin κ (Set.range fun i => (x i : Φ))) : Φ) := by
        rw [h1, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (hD _)) hu
      have h3 := congrArg v.val hp
      rw [hp', add_comm, v.val.map_add_eq_of_lt_left hlt, h1, map_zero] at h3
      exact one_ne_zero h3
  exact fun p hp => key _ p rfl hp

theorem trdeg_subfield_succ_le (v : surjective_valuation_structure κ Φ) : Algebra.trdeg κ (approximation_data_structure_inner_product_convergence v) + 1 ≤ Algebra.trdeg κ Φ := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis κ (approximation_data_structure_inner_product_convergence v)
  have hsurj : ∀ r : approximation_data_structure_inner_product_convergence v, ∃ y : valuation_subring_of_valuation_reduction_valuation_roth v, IsLocalRing.residue (valuation_subring_of_valuation_reduction_valuation_roth v) y = r :=
    IsLocalRing.residue_surjective
  choose x hx using hsurj
  have hi : AlgebraicIndependent κ fun i : s => IsLocalRing.residue (valuation_subring_of_valuation_reduction_valuation_roth v) (x i) := by
    have e : (fun i : s => IsLocalRing.residue (valuation_subring_of_valuation_reduction_valuation_roth v) (x i)) = ((↑) : s → approximation_data_structure_inner_product_convergence v) := funext fun i => hx i
    rw [e]; exact hs.1
  have h := (alg_indep_option_elim v (fun i : s => x i) hi).cardinalMk_le_trdeg
  rw [Cardinal.mk_option, hs.cardinalMk_eq_trdeg] at h
  exact h

section
variable [Algebra κ L] (j : Φ →ₐ[κ] L)
theorem valuation_additive_image (w : surjective_valuation_structure κ L) (a b : Φ) :
    ∃ c, w.to_fin_conversion (j c) = w.to_fin_conversion (j a) + w.to_fin_conversion (j b) := by
  by_cases ha : a = 0
  · exact ⟨b, by simp [ha]⟩
  by_cases hb : b = 0
  · exact ⟨a, by simp [hb]⟩
  exact ⟨a * b, by rw [map_mul, w.valuation_mul_eq_add_valuation_log_properties ((map_ne_zero j).2 ha) ((map_ne_zero j).2 hb)]⟩

theorem valuation_min_positive_value (w : surjective_valuation_structure κ L) (h : ∃ a, w.to_fin_conversion (j a) ≠ 0) :
    ∃ e : ℕ, 0 < e ∧ (∃ b, w.to_fin_conversion (j b) = e) ∧ ∀ a, (e : ℤ) ∣ w.to_fin_conversion (j a) := by
  have hex : ∃ n : ℕ, 0 < n ∧ ∃ b, w.to_fin_conversion (j b) = n := by
    obtain ⟨a, ha⟩ := h
    refine ⟨(w.to_fin_conversion (j a)).natAbs, Int.natAbs_pos.2 ha, ?_⟩
    rcases Int.natAbs_eq (w.to_fin_conversion (j a)) with h1 | h1
    · exact ⟨a, h1⟩
    · exact ⟨a⁻¹, by rw [map_inv₀, w.valuation_inv_eq_neg]; omega⟩
  classical
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun a => ?_⟩
  obtain ⟨b, hb⟩ := (Nat.find_spec hex).2
  have h_exp_pos : 0 < Nat.find hex := (Nat.find_spec hex).1
  obtain ⟨c, hc⟩ := valuation_additive_image j w a (b ^ (-(w.to_fin_conversion (j a) / (Nat.find hex : ℤ))))
  rw [map_zpow₀, w.valuation_pow_int_valuation_log_properties, hb] at hc
  have hr : w.to_fin_conversion (j c) = w.to_fin_conversion (j a) % (Nat.find hex : ℤ) := by rw [hc, Int.emod_def]; ring
  have h0 : 0 ≤ w.to_fin_conversion (j a) % (Nat.find hex : ℤ) := Int.emod_nonneg _ (by omega)
  have h1 : w.to_fin_conversion (j a) % (Nat.find hex : ℤ) < Nat.find hex := Int.emod_lt_of_pos _ (by omega)
  refine Int.dvd_of_emod_eq_zero ?_
  by_contra kernel_nonzero
  have ht : ((w.to_fin_conversion (j a) % (Nat.find hex : ℤ)).toNat : ℤ) = w.to_fin_conversion (j a) % (Nat.find hex : ℤ) :=
    Int.toNat_of_nonneg h0
  have := Nat.find_min hex (m := (w.to_fin_conversion (j a) % (Nat.find hex : ℤ)).toNat) (by omega)
  exact this ⟨by omega, c, by rw [hr, ht]⟩
theorem exists_valuation_equivalence (w : surjective_valuation_structure κ L) (h : ∃ a, w.to_fin_conversion (j a) ≠ 0) : ∃ v e, ramification_index_def j w v e := by
  obtain ⟨e, he, ⟨b, hb⟩, hdvd⟩ := valuation_min_positive_value j w h
  have coroot_commutes_with_other_e : (0 : ℤ) < e := by exact_mod_cast he
  let f : Φ → WithZero (Multiplicative ℤ) := fun a => if a = 0 then 0 else WithZero.exp (-(w.to_fin_conversion (j a) / e))
  have v_le_bound_expr : ∀ x y : Φ, x ≠ 0 → y ≠ 0 → x + y ≠ 0 →
      min (w.to_fin_conversion (j x)) (w.to_fin_conversion (j y)) ≤ w.to_fin_conversion (j (x + y)) := by
    intro x y hx hy hxy
    have h1 : w.valuation_bound_by_exp (j x) (min (w.to_fin_conversion (j x)) (w.to_fin_conversion (j y))) := (w.at_valuation _).mono (min_le_left _ _)
    have h2 : w.valuation_bound_by_exp (j y) (min (w.to_fin_conversion (j x)) (w.to_fin_conversion (j y))) := (w.at_valuation _).mono (min_le_right _ _)
    have h3 := h1.add h2
    rw [← map_add, w.le_valuation_iff_int ((map_ne_zero j).2 hxy)] at h3
    exact h3
  let V : Valuation Φ (WithZero (Multiplicative ℤ)) :=
    { toFun := f
      map_zero' := by simp [f]
      map_one' := by simp [f]
      map_mul' := by
        intro x y
        by_cases hx : x = 0
        · simp [f, hx]
        by_cases hy : y = 0
        · simp [f, hy]
        simp only [f, mul_eq_zero, hx, hy, or_self, ite_false]
        rw [map_mul, w.valuation_mul_eq_add_valuation_log_properties ((map_ne_zero j).2 hx) ((map_ne_zero j).2 hy),
          Int.add_ediv_of_dvd_left (hdvd x), neg_add, WithZero.exp_add]
      map_add_le_max' := by
        intro x y
        by_cases hxy : x + y = 0
        · simp [f, hxy]
        by_cases hx : x = 0
        · simp [f, hx]
        by_cases hy : y = 0
        · simp [f, hy]
        simp only [f, hx, hy, hxy, ite_false]
        rcases le_total (w.to_fin_conversion (j x)) (w.to_fin_conversion (j y)) with hle | hle
        · have := v_le_bound_expr x y hx hy hxy
          rw [min_eq_left hle] at this
          exact le_max_of_le_left (WithZero.exp_le_exp.2 (neg_le_neg (Int.ediv_le_ediv coroot_commutes_with_other_e this)))
        · have := v_le_bound_expr x y hx hy hxy
          rw [min_eq_right hle] at this
          exact le_max_of_le_right (WithZero.exp_le_exp.2 (neg_le_neg (Int.ediv_le_ediv coroot_commutes_with_other_e this))) }
  have hV : ∀ a, V a = f a := fun a => rfl
  have corollary_Q : b ≠ 0 := by
    rintro rfl
    simp at hb
    omega
  refine ⟨⟨V, ?_, ?_⟩, e, he, fun a => ?_⟩
  · intro n
    by_cases hn : n = 0
    · exact ⟨0, by rw [hV, hn]; simp [f]⟩
    refine ⟨b ^ (-(WithZero.log n)), ?_⟩
    rw [hV]
    simp only [f, zpow_ne_zero _ corollary_Q, ite_false, map_zpow₀, w.valuation_pow_int_valuation_log_properties, hb]
    rw [Int.mul_ediv_cancel _ (by omega), neg_neg, WithZero.exp_log hn]
  · intro c hc
    rw [hV]
    simp [f, hc]
  · by_cases ha : a = 0
    · simp [ha]
    show w.to_fin_conversion (j a) = e * -WithZero.log (V a)
    rw [hV]
    simp only [f, ha, ite_false, WithZero.log_exp, neg_neg]
    rw [Int.mul_ediv_cancel' (hdvd a)]
def height_bound_system (μ : σ → L) (w : surjective_valuation_structure κ L) (v : surjective_valuation_structure κ Φ) (e : ℕ) (ψ : approximation_data_structure_inner_product_convergence v →ₐ[κ] approximation_data_structure_inner_product_convergence w) : Prop :=
  ramification_index_def j w v e ∧ (∀ a, ψ (valuation_reduced_set v a) = valuation_reduced_set w (j a)) ∧ (∀ s, w.valuation_bound_by_exp (μ s) 0) ∧
    AlgebraicIndependent ψ.fieldRange fun s => valuation_reduced_set w (μ s)
variable {j} {μ : σ → L} (hgen : Subfield.closure (Set.range j ∪ Set.range μ) = ⊤)
include hgen
omit hgen in
theorem mem_valuation_ring_iff_reduction_valuation_roth {M : Type} [Field M] [Algebra κ M] (u : surjective_valuation_structure κ M) (x : M) :
    x ∈ valuation_subring_of_valuation_reduction_valuation_roth u ↔ x = 0 ∨ 0 ≤ u.to_fin_conversion x := by
  rw [Valuation.mem_valuationSubring_iff, ← u.zero_iff_val_le_one, u.le_valuation_iff_general]

omit hgen in
theorem valuation_ring_mem_transfer {w : surjective_valuation_structure κ L} {v : surjective_valuation_structure κ Φ} {e : ℕ} (h : ramification_index_def j w v e) (a : Φ) :
    j a ∈ valuation_subring_of_valuation_reduction_valuation_roth w ↔ a ∈ valuation_subring_of_valuation_reduction_valuation_roth v := by
  have he : (0 : ℤ) < e := by exact_mod_cast h.1
  rw [mem_valuation_ring_iff_reduction_valuation_roth, mem_valuation_ring_iff_reduction_valuation_roth, map_eq_zero, h.2 a,
    mul_nonneg_iff_of_pos_left he]

omit hgen in
theorem residue_map_eq_reduction_valuation_roth_2 {M : Type} [Field M] [Algebra κ M] (u : surjective_valuation_structure κ M) (x : valuation_subring_of_valuation_reduction_valuation_roth u) :
    valuation_reduced_set u x = IsLocalRing.residue (valuation_subring_of_valuation_reduction_valuation_roth u) x := by
  simp [valuation_reduced_set, x.2]

omit hgen in
theorem maximal_ideal_iff_val_lt_one_reduction_valuation_roth {M : Type} [Field M] [Algebra κ M] (u : surjective_valuation_structure κ M) (x : valuation_subring_of_valuation_reduction_valuation_roth u) :
    x ∈ IsLocalRing.maximalIdeal (valuation_subring_of_valuation_reduction_valuation_roth u) ↔ u.val x < 1 := by
  have h := (Valuation.isEquiv_valuation_valuationSubring u.val) 1 (x : M)
  rw [map_one, map_one] at h
  rw [ValuationSubring.valuation_lt_one_iff, ← not_le, ← not_le, h]

omit hgen in
theorem exists_Z_valuation_compatible {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (f : Φ →+* L)
    (u : Valuation L Γ) (v0 : Valuation Φ (WithZero (Multiplicative ℤ))) (hle : ∀ a b, v0 a ≤ v0 b ↔ u (f a) ≤ u (f b))
    (h_base_case : ∀ x, ∃ b, u x = u (f b)) :
    ∃ w : Valuation L (WithZero (Multiplicative ℤ)), (∀ a, w (f a) = v0 a) ∧ ∀ x y, w x ≤ w y ↔ u x ≤ u y := by
  choose b hb using h_base_case
  have key : ∀ x y, v0 (b x) ≤ v0 (b y) ↔ u x ≤ u y := fun x y => by rw [hle, ← hb, ← hb]
  have kf : ∀ x a, v0 (b x) = v0 a ↔ u x = u (f a) := fun x a => by
    rw [le_antisymm_iff, le_antisymm_iff, hle, hle, ← hb]
  refine ⟨{ toFun := (fun x => v0 (b x)), map_zero' := ?_, map_one' := ?_, map_mul' := ?_, map_add_le_max' := ?_ },
    ?_, ?_⟩
  · show v0 (b 0) = 0
    rw [← v0.map_zero, kf]
    simp
  · show v0 (b 1) = 1
    rw [← v0.map_one, kf]
    simp
  · intro x y
    show v0 (b (x * y)) = v0 (b x) * v0 (b y)
    rw [← v0.map_mul, kf, map_mul f, map_mul u, map_mul u, ← hb, ← hb]
  · intro x y
    show v0 (b (x + y)) ≤ max (v0 (b x)) (v0 (b y))
    rcases le_total (v0 (b x)) (v0 (b y)) with h | h
    · rw [max_eq_right h, key]
      rw [key] at h
      exact (u.map_add x y).trans (max_le h le_rfl)
    · rw [max_eq_left h, key]
      rw [key] at h
      exact (u.map_add x y).trans (max_le le_rfl h)
  · intro a
    show v0 (b (f a)) = v0 a
    rw [kf]
  · intro x y
    exact key x y

theorem valuation_eval_formula (hμ : AlgebraicIndependent j.fieldRange μ) (v : surjective_valuation_structure κ Φ) :
    ∃ w : Valuation L (WithZero (Multiplicative ℤ)), (∀ a, w (j a) = v.val a) ∧
      ∀ P : MvPolynomial σ Φ, w (eval₂ j.toRingHom μ P) = P.support.sup fun α => v.val (P.coeff α) := by
  let _ : Algebra Φ L := j.toRingHom.toAlgebra
  have hμ' : AlgebraicIndependent Φ μ := by
    rw [algebraicIndependent_iff]
    intro p hp
    let e : Φ →+* j.fieldRange :=
      j.toRingHom.codRestrict j.fieldRange fun a => AlgHom.mem_fieldRange.2 ⟨a, rfl⟩
    apply map_injective e e.injective
    rw [map_zero]
    apply algebraicIndependent_iff.1 hμ
    rw [aeval_def, eval₂_map]
    exact hp
  obtain ⟨O, hO, hg⟩ := valuation_subring_extension_comap (valuation_subring_of_valuation_reduction_valuation_roth v) μ hμ'
  have hg' : ∀ P : MvPolynomial σ Φ, O.valuation (eval₂ j.toRingHom μ P) =
      P.support.sup fun α => O.valuation (j (P.coeff α)) := hg
  have h1 : ∀ a, v.val a ≤ 1 ↔ O.valuation (j a) ≤ 1 := fun a => by
    rw [ValuationSubring.valuation_le_one_iff, ← Valuation.mem_valuationSubring_iff]
    change _ ↔ algebraMap Φ L a ∈ O
    rw [← ValuationSubring.mem_comap, hO]
  have hle : ∀ a b, v.val a ≤ v.val b ↔ O.valuation (j.toRingHom a) ≤ O.valuation (j.toRingHom b) :=
    fun a b => by
    change _ ↔ O.valuation (j a) ≤ O.valuation (j b)
    by_cases hb : b = 0
    · subst hb
      simp
    · have hb1 : v.val b ≠ 0 := by simpa using hb
      have hb2 : O.valuation (j b) ≠ 0 := by simpa using hb
      rw [← div_le_one₀ (zero_lt_iff.2 hb1), ← div_le_one₀ (zero_lt_iff.2 hb2), ← map_div₀ v.val,
        ← map_div₀ O.valuation, ← map_div₀ j, h1]
  have every_mv_polynomial_is_bounded : ∀ P : MvPolynomial σ Φ, ∃ c, O.valuation (eval₂ j.toRingHom μ P) = O.valuation (j c) :=
    fun P => by
    rcases P.support.eq_empty_or_nonempty with h | h
    · exact ⟨0, by rw [hg', h, Finset.sup_empty, map_zero, map_zero, bot_eq_zero]⟩
    · obtain ⟨α, -, hα⟩ := Finset.exists_mem_eq_sup _ h fun α => O.valuation (j (P.coeff α))
      exact ⟨_, by rw [hg', hα]⟩
  have h_base_case : ∀ x, ∃ c, O.valuation x = O.valuation (j.toRingHom c) := fun x => by
    have hx : x ∈ Subfield.closure (Set.range j ∪ Set.range μ) := by rw [hgen]; trivial
    obtain ⟨y, hy, z, hz, rfl⟩ := Subfield.mem_closure_iff.1 hx
    have hR : Subring.closure (Set.range j ∪ Set.range μ) ≤ (eval₂Hom j.toRingHom μ).range := by
      rw [Subring.closure_le]
      rintro _ (⟨a, rfl⟩ | ⟨s, rfl⟩)
      · exact ⟨C a, by simp⟩
      · exact ⟨X s, by simp⟩
    obtain ⟨P, rfl⟩ := hR hy
    obtain ⟨Q, rfl⟩ := hR hz
    obtain ⟨c, hc⟩ := every_mv_polynomial_is_bounded P
    obtain ⟨d, hd⟩ := every_mv_polynomial_is_bounded Q
    refine ⟨c / d, ?_⟩
    change _ = O.valuation (j (c / d))
    rw [map_div₀ O.valuation, map_div₀ j, map_div₀ O.valuation]
    exact congrArg₂ (· / ·) hc hd
  obtain ⟨w, hw1, exists_lift_with_decomposition⟩ := exists_Z_valuation_compatible j.toRingHom O.valuation v.val hle h_base_case
  refine ⟨w, hw1, fun P => ?_⟩
  rcases P.support.eq_empty_or_nonempty with h | h
  · rw [MvPolynomial.support_eq_empty.1 h]
    simp
  · obtain ⟨α, hα, hsup⟩ := Finset.exists_mem_eq_sup _ h fun α => O.valuation (j (P.coeff α))
    have e1 : w (eval₂ j.toRingHom μ P) = w (j.toRingHom (P.coeff α)) := by
      apply le_antisymm <;> rw [exists_lift_with_decomposition, hg', hsup] <;> exact le_rfl
    rw [e1, hw1]
    symm
    apply le_antisymm (Finset.sup_le fun β hβ => ?_) (Finset.le_sup (f := fun α => v.val (P.coeff α)) hα)
    have := Finset.le_sup (f := fun α => O.valuation (j (P.coeff α))) hβ
    rw [hsup] at this
    exact (hle _ _).2 this

theorem exists_valuation_extension_unit (hμ : AlgebraicIndependent j.fieldRange μ) (v : surjective_valuation_structure κ Φ) : ∃ w ψ, height_bound_system j μ w v 1 ψ := by
  obtain ⟨w, hw1, exists_lift_with_decomposition⟩ := valuation_eval_formula hgen hμ v
  have w_j_eq_val : ∀ a, w (j a) = v.val a := hw1
  have hsurj : Function.Surjective w := fun γ => by
    obtain ⟨a, ha⟩ := v.surj γ
    exact ⟨j a, (w_j_eq_val a).trans ha⟩
  have hconst : ∀ c : κ, c ≠ 0 → w (algebraMap κ L c) = 1 := fun c hc => by
    rw [← j.commutes c]
    exact (w_j_eq_val _).trans (v.const c hc)
  obtain ⟨W, aeval_sum_elim_eq⟩ : ∃ W : surjective_valuation_structure κ L, ∀ x, W.val x = w x := ⟨⟨w, hsurj, hconst⟩, fun _ => rfl⟩
  have hL : ramification_index_def j W v 1 := ⟨one_pos, fun a => by simp [surjective_valuation_structure.to_fin_conversion, aeval_sum_elim_eq, w_j_eq_val]⟩
  obtain ⟨ψ, hψ⟩ := exists_residue_field_alg_hom j hL
  have const_fn_bound : ∀ s, W.valuation_bound_by_exp (μ s) 0 := fun s => by
    have := exists_lift_with_decomposition (X s)
    simp [support_X] at this
    rw [surjective_valuation_structure.valuation_bound_by_exp, aeval_sum_elim_eq, this]
    simp
  refine ⟨W, ψ, hL, hψ, const_fn_bound, ?_⟩
  rw [algebraicIndependent_iff]
  intro Q hQ
  by_contra h_log_height_nonneg_2
  have hμs : ∀ s, μ s ∈ valuation_subring_of_valuation_reduction_valuation_roth W := fun s =>
    (Valuation.mem_valuationSubring_iff _ _).2 ((W.zero_iff_val_le_one).1 (const_fn_bound s))
  let alg_hom_rename : valuation_subring_of_valuation_reduction_valuation_roth v →+* valuation_subring_of_valuation_reduction_valuation_roth W :=
    j.toRingHom.restrict (valuation_subring_of_valuation_reduction_valuation_roth v) (valuation_subring_of_valuation_reduction_valuation_roth W) fun a ha => (valuation_ring_mem_transfer hL a).2 ha
  let m : σ → valuation_subring_of_valuation_reduction_valuation_roth W := fun s => ⟨μ s, hμs s⟩
  let hh : valuation_subring_of_valuation_reduction_valuation_roth v →+* ψ.fieldRange := (ψ.toRingHom.comp (IsLocalRing.residue (valuation_subring_of_valuation_reduction_valuation_roth v))).codRestrict
    ψ.fieldRange fun a => AlgHom.mem_fieldRange.2 ⟨_, rfl⟩
  have h_total_degree : Function.Surjective hh := by
    rintro ⟨c, hc⟩
    obtain ⟨r, rfl⟩ := AlgHom.mem_fieldRange.1 hc
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective r
    exact ⟨a, rfl⟩
  obtain ⟨P0, hP0⟩ := map_surjective hh h_total_degree Q
  have hcomp : (IsLocalRing.residue (valuation_subring_of_valuation_reduction_valuation_roth W)).comp alg_hom_rename = (algebraMap ψ.fieldRange (approximation_data_structure_inner_product_convergence W)).comp hh := by
    ext a
    show IsLocalRing.residue (valuation_subring_of_valuation_reduction_valuation_roth W) (alg_hom_rename a) = ψ (IsLocalRing.residue (valuation_subring_of_valuation_reduction_valuation_roth v) a)
    rw [← residue_map_eq_reduction_valuation_roth_2, ← residue_map_eq_reduction_valuation_roth_2, hψ]
    rfl
  have hres : IsLocalRing.residue (valuation_subring_of_valuation_reduction_valuation_roth W) (eval₂Hom alg_hom_rename m P0) = 0 := by
    rw [map_eval₂Hom, hcomp, ← hQ, ← hP0, aeval_def, eval₂_map, coe_eval₂Hom]
    congr 1
    funext s
    exact (residue_map_eq_reduction_valuation_roth_2 W (m s)).symm
  rw [IsLocalRing.residue_eq_zero_iff, maximal_ideal_iff_val_lt_one_reduction_valuation_roth] at hres
  have complex_sign_to_zmod2 : ((eval₂Hom alg_hom_rename m P0 : valuation_subring_of_valuation_reduction_valuation_roth W) : L) = eval₂ j.toRingHom μ (map (valuation_subring_of_valuation_reduction_valuation_roth v).subtype P0) := by
    rw [eval₂_map]
    exact map_eval₂Hom alg_hom_rename m (valuation_subring_of_valuation_reduction_valuation_roth W).subtype P0
  rw [aeval_sum_elim_eq, complex_sign_to_zmod2, exists_lift_with_decomposition] at hres
  obtain ⟨α, hα⟩ := ne_zero_iff.1 h_log_height_nonneg_2
  have hα' : hh (P0.coeff α) = Q.coeff α := by rw [← hP0, coeff_map]
  have hr : IsLocalRing.residue (valuation_subring_of_valuation_reduction_valuation_roth v) (P0.coeff α) ≠ 0 := fun h0 => by
    apply hα
    rw [← hα']
    apply Subtype.ext
    show ψ (IsLocalRing.residue (valuation_subring_of_valuation_reduction_valuation_roth v) (P0.coeff α)) = 0
    rw [h0, map_zero]
  have ha0 : (P0.coeff α : Φ) ≠ 0 := fun h0 => hr (by
    rw [show P0.coeff α = 0 from Subtype.ext h0, map_zero])
  have hv1 : 1 ≤ v.val (P0.coeff α) := by
    rw [Ne, IsLocalRing.residue_eq_zero_iff, maximal_ideal_iff_val_lt_one_reduction_valuation_roth, not_lt] at hr
    exact hr
  have hmem : α ∈ (map (valuation_subring_of_valuation_reduction_valuation_roth v).subtype P0).support := by
    rw [mem_support_iff, coeff_map]
    exact ha0
  have := Finset.le_sup (f := fun α => v.val ((map (valuation_subring_of_valuation_reduction_valuation_roth v).subtype P0).coeff α)) hmem
  simp only [coeff_map] at this
  exact absurd (lt_of_le_of_lt (hv1.trans this) hres) (lt_irrefl 1)
omit hgen in
theorem residue_map_general {K : Type} [Field K] [Algebra κ K] (v : surjective_valuation_structure κ K) (a : K) (ha : a ∈ valuation_subring_of_valuation_reduction_valuation_roth v) :
    valuation_reduced_set v a = IsLocalRing.residue (valuation_subring_of_valuation_reduction_valuation_roth v) ⟨a, ha⟩ := by
  simp [valuation_reduced_set, ha]

omit hgen in
theorem mem_valuation_ring_iff_val_nonneg {K : Type} [Field K] [Algebra κ K] (v : surjective_valuation_structure κ K) (a : K) :
    a ∈ valuation_subring_of_valuation_reduction_valuation_roth v ↔ v.valuation_bound_by_exp a 0 := by
  rw [surjective_valuation_structure.zero_iff_val_le_one]; exact Valuation.mem_valuationSubring_iff _ _

omit hgen in
theorem valuation_scaling_relation {w : surjective_valuation_structure κ L} {v : surjective_valuation_structure κ Φ} {e : ℕ} (h : ramification_index_def j w v e) (a : Φ) (n : ℤ) :
    v.valuation_bound_by_exp a n ↔ w.valuation_bound_by_exp (j a) (e * n) := by
  by_cases ha : a = 0
  · simp [ha]
  have h_val_lt_one_2 : j a ≠ 0 := (map_ne_zero j).2 ha
  rw [v.le_valuation_iff_int ha, w.le_valuation_iff_int h_val_lt_one_2, h.2 a]
  have he : (0 : ℤ) < e := by exact_mod_cast h.1
  constructor
  · intro hn; exact mul_le_mul_of_nonneg_left hn he.le
  · intro hn; exact le_of_mul_le_mul_left hn he

omit hgen in
theorem residue_lift_coefficient {w : surjective_valuation_structure κ L} {v : surjective_valuation_structure κ Φ} {e : ℕ} {ψ : approximation_data_structure_inner_product_convergence v →ₐ[κ] approximation_data_structure_inner_product_convergence w}
    (h : height_bound_system j μ w v e ψ) (Q : MvPolynomial σ Φ) (hQ : ∀ α, v.valuation_bound_by_exp (Q.coeff α) 0) :
    ∃ (algebraic_closure_Q_ideal_saturation_main_theorems : MvPolynomial σ (approximation_data_structure_inner_product_convergence v)) (hm : eval₂ j.toRingHom μ Q ∈ valuation_subring_of_valuation_reduction_valuation_roth w),
      (∀ α, algebraic_closure_Q_ideal_saturation_main_theorems.coeff α = valuation_reduced_set v (Q.coeff α)) ∧
      IsLocalRing.residue (valuation_subring_of_valuation_reduction_valuation_roth w) ⟨_, hm⟩ = eval₂ ψ.toRingHom (fun s => valuation_reduced_set w (μ s)) algebraic_closure_Q_ideal_saturation_main_theorems := by
  obtain ⟨Q', hQ'⟩ : Q ∈ Set.range (MvPolynomial.map (valuation_subring_of_valuation_reduction_valuation_roth v).subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨α, -, rfl⟩ := (MvPolynomial.mem_coeffs_iff).1 hc
    exact ⟨⟨_, (mem_valuation_ring_iff_val_nonneg v _).2 (hQ α)⟩, rfl⟩
  have hj : ∀ a : valuation_subring_of_valuation_reduction_valuation_roth v, j a ∈ valuation_subring_of_valuation_reduction_valuation_roth w := fun a => (mem_valuation_ring_iff_val_nonneg w _).2 (by
    have := (valuation_scaling_relation h.1 a 0).1 ((mem_valuation_ring_iff_val_nonneg v _).1 a.2)
    simpa using this)
  let ring_hom_3 : valuation_subring_of_valuation_reduction_valuation_roth v →+* valuation_subring_of_valuation_reduction_valuation_roth w := (j.toRingHom.comp (valuation_subring_of_valuation_reduction_valuation_roth v).subtype).codRestrict (valuation_subring_of_valuation_reduction_valuation_roth w) hj
  let sigma_to_val_subring : σ → valuation_subring_of_valuation_reduction_valuation_roth w := fun s => ⟨μ s, (mem_valuation_ring_iff_val_nonneg w _).2 (h.2.2.1 s)⟩
  have he : eval₂ j.toRingHom μ Q = (valuation_subring_of_valuation_reduction_valuation_roth w).subtype (eval₂ ring_hom_3 sigma_to_val_subring Q') := by
    rw [MvPolynomial.eval₂_comp_left, ← hQ', MvPolynomial.eval₂_map]; rfl
  have hm : eval₂ j.toRingHom μ Q ∈ valuation_subring_of_valuation_reduction_valuation_roth w := by rw [he]; exact (eval₂ ring_hom_3 sigma_to_val_subring Q').2
  refine ⟨MvPolynomial.map (IsLocalRing.residue (valuation_subring_of_valuation_reduction_valuation_roth v)) Q', hm, ?_, ?_⟩
  · intro α
    rw [MvPolynomial.coeff_map, ← hQ', MvPolynomial.coeff_map]
    exact (residue_map_general v _ (Q'.coeff α).2).symm
  · have h1 : (IsLocalRing.residue (valuation_subring_of_valuation_reduction_valuation_roth w)).comp ring_hom_3 = ψ.toRingHom.comp (IsLocalRing.residue (valuation_subring_of_valuation_reduction_valuation_roth v)) := by
      ext a
      have := h.2.1 a
      rw [residue_map_general v _ a.2, residue_map_general w _ (hj a)] at this
      exact this.symm
    have h2 : (IsLocalRing.residue (valuation_subring_of_valuation_reduction_valuation_roth w)) ∘ sigma_to_val_subring = fun s => valuation_reduced_set w (μ s) := by
      funext s; exact (residue_map_general w _ (sigma_to_val_subring s).2).symm
    rw [MvPolynomial.eval₂_map, ← h1, ← h2, ← MvPolynomial.eval₂_comp_left]
    congr 1
    exact Subtype.ext he

omit hgen in
theorem unit_coefficient_preserves_valuation {w : surjective_valuation_structure κ L} {v : surjective_valuation_structure κ Φ} {e : ℕ} {ψ : approximation_data_structure_inner_product_convergence v →ₐ[κ] approximation_data_structure_inner_product_convergence w}
    (h : height_bound_system j μ w v e ψ) (Q : MvPolynomial σ Φ) (hQ : ∀ α, v.valuation_bound_by_exp (Q.coeff α) 0) (α₀ : σ →₀ ℕ)
    (h1 : Q.coeff α₀ = 1) : w.val (eval₂ j.toRingHom μ Q) = 1 := by
  obtain ⟨algebraic_closure_Q_ideal_saturation_main_theorems, hm, hc, hr⟩ := residue_lift_coefficient h Q hQ
  have hQb : algebraic_closure_Q_ideal_saturation_main_theorems ≠ 0 := by
    intro h0
    have := hc α₀
    rw [h0, h1, residue_map_general v 1 (valuation_subring_of_valuation_reduction_valuation_roth v).one_mem] at this
    change (0 : approximation_data_structure_inner_product_convergence v) = IsLocalRing.residue (valuation_subring_of_valuation_reduction_valuation_roth v) 1 at this
    simp at this
  let f : approximation_data_structure_inner_product_convergence v →+* ψ.fieldRange :=
    (ψ.toRingHom).codRestrict ψ.fieldRange (fun x => AlgHom.mem_fieldRange.2 ⟨x, rfl⟩)
  have kernel_nonzero : eval₂ ψ.toRingHom (fun s => valuation_reduced_set w (μ s)) algebraic_closure_Q_ideal_saturation_main_theorems ≠ 0 := by
    have hfi : Function.Injective (MvPolynomial.map (σ := σ) f) := MvPolynomial.map_injective _ f.injective
    have : eval₂ ψ.toRingHom (fun s => valuation_reduced_set w (μ s)) algebraic_closure_Q_ideal_saturation_main_theorems = aeval (fun s => valuation_reduced_set w (μ s)) (MvPolynomial.map f algebraic_closure_Q_ideal_saturation_main_theorems) := by
      rw [aeval_def, MvPolynomial.eval₂_map]; rfl
    rw [this]
    intro h0
    apply hQb
    apply hfi
    rw [map_zero]
    apply h.2.2.2
    rw [h0, map_zero]
  rw [← hr] at kernel_nonzero
  have hu : IsUnit (⟨_, hm⟩ : valuation_subring_of_valuation_reduction_valuation_roth w) := by
    by_contra norm_sq_eq_4
    exact kernel_nonzero ((IsLocalRing.residue_eq_zero_iff _).2 norm_sq_eq_4)
  obtain ⟨u, hu⟩ := hu
  have a1 : w.val ((u : valuation_subring_of_valuation_reduction_valuation_roth w) : L) ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).1 (u : valuation_subring_of_valuation_reduction_valuation_roth w).2
  have a2 : w.val (((u⁻¹ : (valuation_subring_of_valuation_reduction_valuation_roth w)ˣ) : valuation_subring_of_valuation_reduction_valuation_roth w) : L) ≤ 1 :=
    (Valuation.mem_valuationSubring_iff _ _).1 ((u⁻¹ : (valuation_subring_of_valuation_reduction_valuation_roth w)ˣ) : valuation_subring_of_valuation_reduction_valuation_roth w).2
  have a3 : w.val ((u : valuation_subring_of_valuation_reduction_valuation_roth w) : L) * w.val (((u⁻¹ : (valuation_subring_of_valuation_reduction_valuation_roth w)ˣ) : valuation_subring_of_valuation_reduction_valuation_roth w) : L) = 1 := by
    rw [← map_mul]
    have : ((u : valuation_subring_of_valuation_reduction_valuation_roth w) : L) * (((u⁻¹ : (valuation_subring_of_valuation_reduction_valuation_roth w)ˣ) : valuation_subring_of_valuation_reduction_valuation_roth w) : L) = 1 :=
      congrArg (fun x : valuation_subring_of_valuation_reduction_valuation_roth w => (x : L)) u.mul_inv
    rw [this, map_one]
  have : eval₂ j.toRingHom μ Q = ((u : valuation_subring_of_valuation_reduction_valuation_roth w) : L) := by rw [hu]
  rw [this]
  have a_le_t_minus_invR_times_J_with_Q := mul_le_mul' (le_refl (w.val ((u : valuation_subring_of_valuation_reduction_valuation_roth w) : L))) a2
  rw [a3, mul_one] at a_le_t_minus_invR_times_J_with_Q
  exact le_antisymm a1 a_le_t_minus_invR_times_J_with_Q

omit hgen in
theorem minimal_valuation_coefficient_exists (v : surjective_valuation_structure κ Φ) (P : MvPolynomial σ Φ) (hP : P ≠ 0) :
    ∃ α₀ ∈ P.support, (∀ α ∈ P.support, v.to_fin_conversion (P.coeff α₀) ≤ v.to_fin_conversion (P.coeff α)) ∧
      (∀ α, v.valuation_bound_by_exp ((C (P.coeff α₀)⁻¹ * P).coeff α) 0) ∧ (C (P.coeff α₀)⁻¹ * P).coeff α₀ = 1 := by
  have hs : P.support.Nonempty := Finset.nonempty_iff_ne_empty.2 (by rwa [Ne, MvPolynomial.support_eq_empty])
  obtain ⟨α₀, hα₀, exists_orthogonal_nilpotent_element⟩ := P.support.exists_min_image (fun α => v.to_fin_conversion (P.coeff α)) hs
  have hc0 : P.coeff α₀ ≠ 0 := MvPolynomial.mem_support_iff.1 hα₀
  refine ⟨α₀, hα₀, exists_orthogonal_nilpotent_element, fun α => ?_, ?_⟩
  · rw [MvPolynomial.coeff_C_mul]
    by_cases hα : P.coeff α = 0
    · simp [hα]
    rw [v.le_valuation_iff_int (mul_ne_zero (inv_ne_zero hc0) hα), v.valuation_mul_eq_add_valuation_log_properties (inv_ne_zero hc0) hα, surjective_valuation_structure.valuation_inv_eq_neg]
    have := exists_orthogonal_nilpotent_element α (MvPolynomial.mem_support_iff.2 hα)
    omega
  · rw [MvPolynomial.coeff_C_mul, inv_mul_cancel₀ hc0]

omit hgen in
theorem valuation_of_eval_formula {w : surjective_valuation_structure κ L} {v : surjective_valuation_structure κ Φ} {e : ℕ} {ψ : approximation_data_structure_inner_product_convergence v →ₐ[κ] approximation_data_structure_inner_product_convergence w}
    (h : height_bound_system j μ w v e ψ) (P : MvPolynomial σ Φ) (hP : P ≠ 0) :
    ∃ α₀ ∈ P.support, (∀ α ∈ P.support, v.to_fin_conversion (P.coeff α₀) ≤ v.to_fin_conversion (P.coeff α)) ∧
      eval₂ j.toRingHom μ P ≠ 0 ∧ w.to_fin_conversion (eval₂ j.toRingHom μ P) = e * v.to_fin_conversion (P.coeff α₀) := by
  obtain ⟨α₀, hα₀, exists_orthogonal_nilpotent_element, hQ, h1⟩ := minimal_valuation_coefficient_exists v P hP
  have hc0 : P.coeff α₀ ≠ 0 := MvPolynomial.mem_support_iff.1 hα₀
  have hu := unit_coefficient_preserves_valuation h _ hQ α₀ h1
  have h_adjoin_le_q : eval₂ j.toRingHom μ (C (P.coeff α₀)⁻¹ * P) = j (P.coeff α₀)⁻¹ * eval₂ j.toRingHom μ P := by
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C]; rfl
  rw [h_adjoin_le_q] at hu
  have kernel_nonzero : eval₂ j.toRingHom μ P ≠ 0 := by
    intro h0; rw [h0, mul_zero, map_zero] at hu; exact zero_ne_one hu
  refine ⟨α₀, hα₀, exists_orthogonal_nilpotent_element, kernel_nonzero, ?_⟩
  have hjc : j (P.coeff α₀)⁻¹ ≠ 0 := (map_ne_zero j).2 (inv_ne_zero hc0)
  have h0 : w.to_fin_conversion (j (P.coeff α₀)⁻¹ * eval₂ j.toRingHom μ P) = 0 := by
    unfold surjective_valuation_structure.to_fin_conversion; rw [hu]; simp
  rw [w.valuation_mul_eq_add_valuation_log_properties hjc kernel_nonzero, h.1.2, surjective_valuation_structure.valuation_inv_eq_neg, mul_neg] at h0
  linarith

theorem every_element_is_quotient (x : L) : ∃ P Q : MvPolynomial σ Φ,
    eval₂ j.toRingHom μ P / eval₂ j.toRingHom μ Q = x := by
  have hx : x ∈ Subfield.closure (Set.range j ∪ Set.range μ) := by rw [hgen]; trivial
  obtain ⟨y, hy, z, hz, rfl⟩ := Subfield.mem_closure_iff.1 hx
  have hle : Subring.closure (Set.range j ∪ Set.range μ) ≤ (eval₂Hom j.toRingHom μ).range := by
    rw [Subring.closure_le]
    rintro _ (⟨a, rfl⟩ | ⟨s, rfl⟩)
    · exact ⟨C a, by simp⟩
    · exact ⟨X s, by simp⟩
  obtain ⟨P, rfl⟩ := hle hy
  obtain ⟨Q, rfl⟩ := hle hz
  exact ⟨P, Q, rfl⟩

theorem relation_exponent_is_one {w : surjective_valuation_structure κ L} {v : surjective_valuation_structure κ Φ} {e : ℕ} {ψ : approximation_data_structure_inner_product_convergence v →ₐ[κ] approximation_data_structure_inner_product_convergence w}
    (h : height_bound_system j μ w v e ψ) : e = 1 := by
  have hdvd : ∀ P : MvPolynomial σ Φ, eval₂ j.toRingHom μ P ≠ 0 →
      (e : ℤ) ∣ w.to_fin_conversion (eval₂ j.toRingHom μ P) := by
    intro P hP
    have hP0 : P ≠ 0 := by rintro rfl; simp at hP
    obtain ⟨α₀, -, -, -, h1⟩ := valuation_of_eval_formula h P hP0
    rw [h1]; exact dvd_mul_right _ _
  obtain ⟨P, Q, hPQ⟩ := every_element_is_quotient hgen w.pair_AD_satisfies
  have hu := w.preimage_of_exp_neg_one_ne_zero
  rw [← hPQ] at hu
  obtain ⟨hP, hQ⟩ := div_ne_zero_iff.1 hu
  have h1 : w.to_fin_conversion w.pair_AD_satisfies = 1 := w.log_valuation_of_preimage_eq_one
  rw [← hPQ, w.valuation_div_eq_sub hP hQ] at h1
  have h2 : (e : ℤ) ∣ 1 := h1 ▸ dvd_sub (hdvd P hP) (hdvd Q hQ)
  have h3 := Int.eq_one_of_dvd_one (by positivity) h2
  exact_mod_cast h3

theorem valuation_coefficient_iff {w : surjective_valuation_structure κ L} {v : surjective_valuation_structure κ Φ} {e : ℕ} {ψ : approximation_data_structure_inner_product_convergence v →ₐ[κ] approximation_data_structure_inner_product_convergence w}
    (h : height_bound_system j μ w v e ψ) (P : MvPolynomial σ Φ) (n : ℤ) :
    w.valuation_bound_by_exp (eval₂ j.toRingHom μ P) n ↔ ∀ α, v.valuation_bound_by_exp (P.coeff α) n := by
  have he := relation_exponent_is_one hgen h
  by_cases hP : P = 0
  · subst hP; simp
  obtain ⟨α₀, hα₀, exists_orthogonal_nilpotent_element, kernel_nonzero, add_order_eq_n⟩ := valuation_of_eval_formula h P hP
  rw [he, Nat.cast_one, one_mul] at add_order_eq_n
  rw [w.le_valuation_iff_int kernel_nonzero, add_order_eq_n]
  constructor
  · intro hn α
    by_cases hα : P.coeff α = 0
    · simp [hα]
    rw [v.le_valuation_iff_int hα]
    exact hn.trans (exists_orthogonal_nilpotent_element α (MvPolynomial.mem_support_iff.2 hα))
  · intro cubic_diophantine_bound_for_helper_fn
    exact (v.le_valuation_iff_int (MvPolynomial.mem_support_iff.1 hα₀)).1 (cubic_diophantine_bound_for_helper_fn α₀)

theorem relation_target_unique {w w' : surjective_valuation_structure κ L} {v : surjective_valuation_structure κ Φ} {e e' : ℕ} {ψ : approximation_data_structure_inner_product_convergence v →ₐ[κ] approximation_data_structure_inner_product_convergence w}
    {ψ' : approximation_data_structure_inner_product_convergence v →ₐ[κ] approximation_data_structure_inner_product_convergence w'} (h : height_bound_system j μ w v e ψ) (h' : height_bound_system j μ w' v e' ψ') : w' = w := by
  have hP : ∀ P : MvPolynomial σ Φ, eval₂ j.toRingHom μ P ≠ 0 →
      w'.to_fin_conversion (eval₂ j.toRingHom μ P) = w.to_fin_conversion (eval₂ j.toRingHom μ P) := by
    intro P kernel_nonzero
    have h1 := (valuation_coefficient_iff hgen h' P (w.to_fin_conversion _)).2 ((valuation_coefficient_iff hgen h P _).1 (w.at_valuation _))
    have h2 := (valuation_coefficient_iff hgen h P (w'.to_fin_conversion _)).2 ((valuation_coefficient_iff hgen h' P _).1 (w'.at_valuation _))
    rw [w'.le_valuation_iff_int kernel_nonzero] at h1
    rw [w.le_valuation_iff_int kernel_nonzero] at h2
    omega
  apply surjective_valuation_structure.ext
  apply Valuation.ext
  intro x
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨P, Q, rfl⟩ := every_element_is_quotient hgen x
  obtain ⟨h_find_spec_3, h_intro_42⟩ := div_ne_zero_iff.1 hx
  rw [w'.maps_to_val_eq hx, w.maps_to_val_eq hx, w'.valuation_div_eq_sub h_find_spec_3 h_intro_42, w.valuation_div_eq_sub h_find_spec_3 h_intro_42, hP P h_find_spec_3, hP Q h_intro_42]

theorem relation_subfield_closure_top {w : surjective_valuation_structure κ L} {v : surjective_valuation_structure κ Φ} {e : ℕ} {ψ : approximation_data_structure_inner_product_convergence v →ₐ[κ] approximation_data_structure_inner_product_convergence w}
    (h : height_bound_system j μ w v e ψ) : Subfield.closure (Set.range ψ ∪ Set.range fun s => valuation_reduced_set w (μ s)) = ⊤ := by
  rw [eq_top_iff]
  intro r _
  set F := Subfield.closure (Set.range ψ ∪ Set.range fun s => valuation_reduced_set w (μ s))
  have aeval_height_bound_height_valuation_bounds : ∀ algebraic_closure_Q_ideal_saturation_main_theorems : MvPolynomial σ (approximation_data_structure_inner_product_convergence v), eval₂ ψ.toRingHom (fun s => valuation_reduced_set w (μ s)) algebraic_closure_Q_ideal_saturation_main_theorems ∈ F := by
    intro algebraic_closure_Q_ideal_saturation_main_theorems
    induction algebraic_closure_Q_ideal_saturation_main_theorems using MvPolynomial.induction_on with
    | C a =>
      have ha : ψ a ∈ F := Subfield.subset_closure (Or.inl ⟨a, rfl⟩)
      simpa using ha
    | add p q hp hq => simpa using F.add_mem hp hq
    | mul_X p s hp =>
      have hs : valuation_reduced_set w (μ s) ∈ F := Subfield.subset_closure (Or.inr ⟨s, rfl⟩)
      simpa using F.mul_mem hp hs
  obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective r
  obtain ⟨P, Q, hPQ⟩ := every_element_is_quotient hgen (y : L)
  by_cases hQ : Q = 0
  · have hy : y = 0 := Subtype.ext (by simpa [hQ] using hPQ.symm)
    rw [hy, map_zero]; exact F.zero_mem
  obtain ⟨α₀, -, -, h_intro_42, -⟩ := valuation_of_eval_formula h Q hQ
  obtain ⟨α₁, -, -, hQi, h_q_plus_one_bound⟩ := minimal_valuation_coefficient_exists v Q hQ
  set c := Q.coeff α₁
  have h_zmod2 := unit_coefficient_preserves_valuation h _ hQi α₁ h_q_plus_one_bound
  have h_eval_eq_12 : ∀ R : MvPolynomial σ Φ, eval₂ j.toRingHom μ (C c⁻¹ * R) = j c⁻¹ * eval₂ j.toRingHom μ R := by
    intro R; rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C]; rfl
  have h_deriv_approx : eval₂ j.toRingHom μ (C c⁻¹ * P) = (y : L) * eval₂ j.toRingHom μ (C c⁻¹ * Q) := by
    rw [h_eval_eq_12, h_eval_eq_12, ← hPQ]; field_simp
  have h_aeval_ne_zero_12 : eval₂ j.toRingHom μ (C c⁻¹ * Q) ≠ 0 := by
    intro h0; rw [h0, map_zero] at h_zmod2; exact zero_ne_one h_zmod2
  have hPi : ∀ α, v.valuation_bound_by_exp ((C c⁻¹ * P).coeff α) 0 := by
    rw [← valuation_coefficient_iff hgen h, surjective_valuation_structure.zero_iff_val_le_one, h_deriv_approx, map_mul, h_zmod2, mul_one]
    exact (Valuation.mem_valuationSubring_iff _ _).1 y.2
  obtain ⟨polynomial_growth_closure, mul_le_mul_right_5, -, h_aeval_in_p⟩ := residue_lift_coefficient h _ hPi
  obtain ⟨algebraic_closure_Q_ideal_saturation_main_theorems, h_m_ne_zero_2, -, h_con_seq⟩ := residue_lift_coefficient h _ hQi
  have h_residue_ne_zero : IsLocalRing.residue (valuation_subring_of_valuation_reduction_valuation_roth w) ⟨_, h_m_ne_zero_2⟩ ≠ 0 := by
    have hu : IsUnit (⟨_, h_m_ne_zero_2⟩ : valuation_subring_of_valuation_reduction_valuation_roth w) := by
      have hmi : (eval₂ j.toRingHom μ (C c⁻¹ * Q))⁻¹ ∈ valuation_subring_of_valuation_reduction_valuation_roth w := by
        rw [Valuation.mem_valuationSubring_iff, map_inv₀, h_zmod2, inv_one]
      exact isUnit_iff_exists_inv.2 ⟨⟨_, hmi⟩, Subtype.ext (mul_inv_cancel₀ h_aeval_ne_zero_12)⟩
    exact (hu.map (IsLocalRing.residue (valuation_subring_of_valuation_reduction_valuation_roth w))).ne_zero
  have hy : (⟨_, mul_le_mul_right_5⟩ : valuation_subring_of_valuation_reduction_valuation_roth w) = y * ⟨_, h_m_ne_zero_2⟩ := Subtype.ext h_deriv_approx
  have hres : IsLocalRing.residue (valuation_subring_of_valuation_reduction_valuation_roth w) y =
      IsLocalRing.residue (valuation_subring_of_valuation_reduction_valuation_roth w) ⟨_, mul_le_mul_right_5⟩ / IsLocalRing.residue (valuation_subring_of_valuation_reduction_valuation_roth w) ⟨_, h_m_ne_zero_2⟩ := by
    rw [hy, map_mul, mul_div_cancel_right₀ _ h_residue_ne_zero]
  rw [hres, h_aeval_in_p, h_con_seq]
  exact F.div_mem (aeval_height_bound_height_valuation_bounds _) (aeval_height_bound_height_valuation_bounds _)


theorem height_bound_system.spec {w v e ψ} (h : height_bound_system j μ w v e ψ) : e = 1 ∧
    Subfield.closure (Set.range ψ ∪ Set.range fun s => valuation_reduced_set w (μ s)) = ⊤ ∧
    (∀ (P : MvPolynomial σ Φ) (n : ℤ), w.valuation_bound_by_exp (eval₂ j.toRingHom μ P) n ↔ ∀ α, v.valuation_bound_by_exp (P.coeff α) n) ∧
    ∀ w' e' ψ', height_bound_system j μ w' v e' ψ' → w' = w :=
  ⟨relation_exponent_is_one hgen h, relation_subfield_closure_top hgen h, fun P n => valuation_coefficient_iff hgen h P n,
    fun _ _ _ h' => relation_target_unique hgen h h'⟩
end

section
variable [Fintype σ] [Fintype ι] {j : Φ →+* L} {π : σ → ι} {x : σ → Φ} {lam : σ → L}
theorem card_complement_of_injective (b : ι → σ) (hb : Function.Injective b) :
    Fintype.card {s // s ∉ Set.range b} + Fintype.card ι = Fintype.card σ := by
  have h1 := Fintype.card_subtype_compl (fun s => s ∈ Set.range b)
  have h2 : Fintype.card {s // s ∈ Set.range b} = Fintype.card ι := Set.card_range_of_injective hb
  have h3 := Fintype.card_subtype_le (fun s => s ∈ Set.range b)
  omega

theorem adjoin_is_algebraic_reduction_valuation_roth_2 (K : Subfield L) {C : Type} (μ : C → L)
    (h : Subfield.closure ((K : Set L) ∪ Set.range μ) = ⊤) :
    Algebra.IsAlgebraic (Algebra.adjoin K (Set.range μ)) L := by
  set A := Algebra.adjoin K (Set.range μ)
  let T : Subfield L :=
    { (Subalgebra.algebraicClosure A L).toSubring with
      inv_mem' := fun y hy => (IsAlgebraic.inv_iff (R := A)).mpr hy }
  have hT : Subfield.closure ((K : Set L) ∪ Set.range μ) ≤ T := by
    rw [Subfield.closure_le]
    rintro y (hy | ⟨c, rfl⟩)
    · have : y = algebraMap A L (algebraMap K A ⟨y, hy⟩) := rfl
      rw [this]
      exact isAlgebraic_algebraMap _
    · have hm : μ c ∈ A := Algebra.subset_adjoin ⟨c, rfl⟩
      have : μ c = algebraMap A L ⟨μ c, hm⟩ := rfl
      rw [this]
      exact isAlgebraic_algebraMap _
  rw [h] at hT
  exact ⟨fun y => hT (Subfield.mem_top y)⟩

theorem subfield_closure_reduce_redundant (j : Φ →+* L) (π : σ → ι) (x : σ → Φ) (lam : σ → L) (b : ι → σ)
    (hb : ∀ i, π (b i) = i ∧ x (b i) ≠ 0) (hrel : ∀ i, ∑ s with π s = i, lam s * j (x s) = 0) :
    Subfield.closure (Set.range j ∪ Set.range lam) =
      Subfield.closure (Set.range j ∪ Set.range fun s : {s // s ∉ Set.range b} => lam s) := by
  apply le_antisymm
  · rw [Subfield.closure_le]
    rintro y (hy | ⟨s, rfl⟩)
    · exact Subfield.subset_closure (Or.inl hy)
    · by_cases hs : s ∈ Set.range b
      · obtain ⟨i, rfl⟩ := hs
        have hsum := hrel i
        have hmem : b i ∈ Finset.univ.filter (fun s => π s = i) := by simp [(hb i).1]
        rw [← Finset.add_sum_erase _ _ hmem] at hsum
        have hx : j (x (b i)) ≠ 0 := (map_ne_zero j).mpr (hb i).2
        have heq : lam (b i) = -(∑ s ∈ (Finset.univ.filter fun s => π s = i).erase (b i),
            lam s * j (x s)) * (j (x (b i)))⁻¹ := by
          rw [eq_mul_inv_iff_mul_eq₀ hx]
          linear_combination hsum
        rw [heq]
        refine Subfield.mul_mem _ (Subfield.neg_mem _ (Subfield.sum_mem _ fun s hs => ?_))
          (Subfield.inv_mem _ (Subfield.subset_closure (Or.inl ⟨_, rfl⟩)))
        refine Subfield.mul_mem _ ?_ (Subfield.subset_closure (Or.inl ⟨_, rfl⟩))
        apply Subfield.subset_closure
        right
        refine ⟨⟨s, ?_⟩, rfl⟩
        rintro ⟨k, rfl⟩
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hs
        obtain ⟨kernel_nonzero, hpi⟩ := hs
        rw [(hb k).1] at hpi
        exact kernel_nonzero (hpi ▸ rfl)
      · exact Subfield.subset_closure (Or.inr ⟨⟨s, hs⟩, rfl⟩)
  · apply Subfield.closure_mono
    apply Set.union_subset_union_right
    rintro _ ⟨s, rfl⟩
    exact ⟨s, rfl⟩

theorem relation_equiv_independent_and_generating (b : ι → σ) (hb : ∀ i, π (b i) = i ∧ x (b i) ≠ 0) : relation_system_structure j π x lam ↔
    (∀ i, ∑ s with π s = i, lam s * j (x s) = 0) ∧
    AlgebraicIndependent j.fieldRange (fun s : {s // s ∉ Set.range b} => lam s) ∧
    Subfield.closure (Set.range j ∪ Set.range fun s : {s // s ∉ Set.range b} => lam s) = ⊤ := by
  have main_hypothesis_chain_two_unconditional : Function.Injective b := fun i k h => by rw [← (hb i).1, ← (hb k).1, h]
  have hcard := card_complement_of_injective b main_hypothesis_chain_two_unconditional
  have hK : ((j.fieldRange : Subfield L) : Set L) = Set.range j := RingHom.coe_fieldRange j
  constructor
  · intro h
    have hg := h.gen
    rw [subfield_closure_reduce_redundant j π x lam b hb h.rel] at hg
    have halg := adjoin_is_algebraic_reduction_valuation_roth_2 j.fieldRange (fun s : {s // s ∉ Set.range b} => lam s)
      (by rw [hK]; exact hg)
    have pred_trace := h.trdeg
    obtain ⟨n, hn⟩ : ∃ n : ℕ, Algebra.trdeg j.fieldRange L = n :=
      Cardinal.lt_aleph0.mp ((self_le_add_right _ _).trans_lt (by rw [pred_trace]; exact Cardinal.natCast_lt_aleph0))
    rw [hn] at pred_trace
    have hn' : n + Fintype.card ι = Fintype.card σ := by exact_mod_cast pred_trace
    have hnc : n = Fintype.card {s // s ∉ Set.range b} := by omega
    refine ⟨h.rel, ?_, hg⟩
    exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite j.fieldRange
      (fun s : {s // s ∉ Set.range b} => lam s) (by rw [hn, Cardinal.mk_fintype, hnc])).1
  · rintro ⟨hrel, hind, hg⟩
    refine ⟨hrel, by rw [subfield_closure_reduce_redundant j π x lam b hb hrel]; exact hg, ?_⟩
    have hT := hind.isTranscendenceBasis_iff_isAlgebraic.mpr
      (adjoin_is_algebraic_reduction_valuation_roth_2 j.fieldRange (fun s : {s // s ∉ Set.range b} => lam s) (by rw [hK]; exact hg))
    rw [← hT.cardinalMk_eq_trdeg, Cardinal.mk_fintype]
    exact_mod_cast hcard
theorem variables_algebraically_independent_reduction_valuation_roth (T : Type) :
    AlgebraicIndependent (IsScalarTower.toAlgHom κ Φ (FractionRing (MvPolynomial T Φ))).toRingHom.fieldRange
      (fun t : T => algebraMap (MvPolynomial T Φ) (FractionRing (MvPolynomial T Φ)) (X t)) := by
  have hs : Function.Surjective (IsScalarTower.toAlgHom κ Φ (FractionRing (MvPolynomial T Φ))).toRingHom.rangeRestrictField := by
    rintro ⟨y, hy⟩
    obtain ⟨a, rfl⟩ := RingHom.mem_fieldRange.1 hy
    exact ⟨a, rfl⟩
  exact (MvPolynomial.algebraicIndependent_X T Φ).ringHom_of_comp_eq _ _ hs
    (IsFractionRing.injective (MvPolynomial T Φ) (FractionRing (MvPolynomial T Φ))) (by
      ext a
      exact IsScalarTower.algebraMap_apply Φ (MvPolynomial T Φ) (FractionRing (MvPolynomial T Φ)) a)

theorem variables_and_base_generate_top (T : Type) :
    Subfield.closure (Set.range (IsScalarTower.toAlgHom κ Φ (FractionRing (MvPolynomial T Φ))).toRingHom ∪
      Set.range (fun t : T => algebraMap (MvPolynomial T Φ) (FractionRing (MvPolynomial T Φ)) (X t))) = ⊤ := by
  set S := Subfield.closure (Set.range (IsScalarTower.toAlgHom κ Φ (FractionRing (MvPolynomial T Φ))).toRingHom ∪
      Set.range (fun t : T => algebraMap (MvPolynomial T Φ) (FractionRing (MvPolynomial T Φ)) (X t)))
  have key : ∀ p : MvPolynomial T Φ, algebraMap (MvPolynomial T Φ) (FractionRing (MvPolynomial T Φ)) p ∈ S := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      apply Subfield.subset_closure
      left
      refine ⟨a, ?_⟩
      rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      rfl
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p t hp =>
      rw [map_mul]
      exact mul_mem hp (Subfield.subset_closure (Or.inr ⟨t, rfl⟩))
  rw [eq_top_iff]
  intro z _
  obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial T Φ) z
  exact div_mem (key p) (key q)

theorem existence_of_solution_field_extension (π : σ → ι) (x : σ → Φ) (h : ∀ i, ∃ s, π s = i ∧ x s ≠ 0) : ∃ (L : Type) (_ : Field L) (_ : Algebra κ L)
    (j : Φ →ₐ[κ] L) (lam : σ → L), relation_system_structure j.toRingHom π x lam := by
  choose b hb using h
  let T := {s // s ∉ Set.range b}
  let j := IsScalarTower.toAlgHom κ Φ (FractionRing (MvPolynomial T Φ))
  let Y : σ → FractionRing (MvPolynomial T Φ) := fun t =>
    if ht : t ∈ Set.range b then 0 else algebraMap (MvPolynomial T Φ) _ (X ⟨t, ht⟩)
  let lam : σ → FractionRing (MvPolynomial T Φ) := fun s => Y s +
    if s ∈ Set.range b then -(∑ t with π t = π s, Y t * j (x t)) / j (x s) else 0
  refine ⟨FractionRing (MvPolynomial T Φ), inferInstance, inferInstance, j, lam, ?_⟩
  have hl : (fun s : T => lam s) = fun t => algebraMap (MvPolynomial T Φ) (FractionRing (MvPolynomial T Φ)) (X t) := by
    funext s
    simp only [lam, Y, s.2, dite_false, ite_false, add_zero]
    rfl
  rw [relation_equiv_independent_and_generating b hb, hl]
  refine ⟨?_, variables_algebraically_independent_reduction_valuation_roth T, variables_and_base_generate_top T⟩
  intro i
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have h2 : ∑ s with π s = i, (if s ∈ Set.range b then -(∑ t with π t = π s, Y t * j (x t)) / j (x s) else 0) * j (x s) =
      -(∑ t with π t = i, Y t * j (x t)) := by
    rw [Finset.sum_eq_single_of_mem (b i) (by simp [(hb i).1])]
    · have hx : j (x (b i)) ≠ 0 := (map_ne_zero_iff _ j.toRingHom.injective).2 (hb i).2
      have hm : b i ∈ Set.range b := ⟨i, rfl⟩
      simp only [hm, ite_true, (hb i).1]
      exact div_mul_cancel₀ _ hx
    · intro s hs kernel_nonzero
      have hs' : s ∉ Set.range b := by
        rintro ⟨k, rfl⟩
        simp only [Finset.mem_filter] at hs
        rw [(hb k).1] at hs
        exact kernel_nonzero (by rw [hs.2])
      simp [hs']
  simp only [lam, add_mul, Finset.sum_add_distrib, h2]
  exact add_neg_cancel _
theorem fraction_ring_isomorphism_extension {τ : Type} (j₀ : Φ →+* L) (μ : τ → L)
    (hμ : AlgebraicIndependent j₀.fieldRange μ) (hg : Subfield.closure (Set.range j₀ ∪ Set.range μ) = ⊤) :
    ∃ F : FractionRing (MvPolynomial τ Φ) ≃+* L,
      (∀ a, F (algebraMap _ _ (C a : MvPolynomial τ Φ)) = j₀ a) ∧
        ∀ t, F (algebraMap _ _ (X t : MvPolynomial τ Φ)) = μ t := by
  have hinj : Function.Injective (eval₂Hom j₀ μ) := by
    have h1 : (eval₂Hom j₀ μ : MvPolynomial τ Φ →+* L) =
        (aeval μ : MvPolynomial τ j₀.fieldRange →ₐ[j₀.fieldRange] L).toRingHom.comp
          (MvPolynomial.map j₀.rangeRestrictField) := by
      ext <;> simp
      rfl
    rw [h1, RingHom.coe_comp]
    exact (algebraicIndependent_iff_injective_aeval.mp hμ).comp
      (MvPolynomial.map_injective _ j₀.rangeRestrictField.injective)
  let G := IsFractionRing.lift (K := FractionRing (MvPolynomial τ Φ)) hinj
  have hsurj : Function.Surjective G := by
    rw [← RingHom.fieldRange_eq_top_iff, eq_top_iff, ← hg, Subfield.closure_le]
    rintro _ (⟨a, rfl⟩ | ⟨t, rfl⟩)
    · exact ⟨algebraMap _ _ (C a : MvPolynomial τ Φ), by simp only [G, IsFractionRing.lift_algebraMap]; simp⟩
    · exact ⟨algebraMap _ _ (X t : MvPolynomial τ Φ), by simp only [G, IsFractionRing.lift_algebraMap]; simp⟩
  have hbij : Function.Bijective G := ⟨G.injective, hsurj⟩
  refine ⟨RingEquiv.ofBijective G hbij, ?_, ?_⟩ <;> intro _ <;>
    simp only [RingEquiv.ofBijective_apply, G, IsFractionRing.lift_algebraMap] <;> simp
theorem relation_system_structure.unique_2 {L' : Type} [Field L'] {j' : Φ →+* L'} {h_poly_witness : σ → L'} (hx : ∀ i, ∃ s, π s = i ∧ x s ≠ 0)
    (h : relation_system_structure j π x lam) (h' : relation_system_structure j' π x h_poly_witness) : ∃ e : L ≃+* L', (∀ a, e (j a) = j' a) ∧ ∀ s, e (lam s) = h_poly_witness s := by
  choose b hb using hx
  obtain ⟨hrel, hind, hgen⟩ := (relation_equiv_independent_and_generating b hb).mp h
  obtain ⟨-, aeval_injective, h_ratio_well_def⟩ := (relation_equiv_independent_and_generating b hb).mp h'
  obtain ⟨F, h_total_deg_zero, h_bound_80⟩ := fraction_ring_isomorphism_extension j _ hind hgen
  obtain ⟨F', h_fraction_ring_ext, h_iso_ext⟩ := fraction_ring_isomorphism_extension j' _ aeval_injective h_ratio_well_def
  have h_alg_extension_eq := h'.rel
  let e : L ≃+* L' := F.symm.trans F'
  have he : ∀ a, e (j a) = j' a := by
    intro a
    simp only [e, RingEquiv.trans_apply]
    rw [← h_total_deg_zero a, RingEquiv.symm_apply_apply, h_fraction_ring_ext]
  have h_generic : ∀ s, s ∉ Set.range b → e (lam s) = h_poly_witness s := by
    intro s hs
    simp only [e, RingEquiv.trans_apply]
    rw [← h_bound_80 ⟨s, hs⟩, RingEquiv.symm_apply_apply, h_iso_ext ⟨s, hs⟩]
  refine ⟨e, he, fun s => ?_⟩
  by_cases hs : s ∈ Set.range b
  swap
  · exact h_generic s hs
  obtain ⟨i, rfl⟩ := hs
  have hm : b i ∈ Finset.univ.filter (fun s => π s = i) := by simp [(hb i).1]
  have h1 := congrArg e (hrel i)
  have h2 := h_alg_extension_eq i
  rw [map_sum, map_zero] at h1
  simp only [map_mul, he] at h1
  rw [← Finset.add_sum_erase _ _ hm] at h1 h2
  have hS : ∑ s ∈ (Finset.univ.filter (fun s => π s = i)).erase (b i), e (lam s) * j' (x s) =
      ∑ s ∈ (Finset.univ.filter (fun s => π s = i)).erase (b i), h_poly_witness s * j' (x s) := by
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [h_generic s]
    rintro ⟨i', rfl⟩
    have hs1 := Finset.mem_of_mem_erase hs
    have pfaffian_as_determinant_of_submatrix := Finset.ne_of_mem_erase hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, (hb i').1] at hs1
    exact pfaffian_as_determinant_of_submatrix (by rw [hs1])
  rw [hS] at h1
  have h3 : e (lam (b i)) * j' (x (b i)) = h_poly_witness (b i) * j' (x (b i)) := by
    linear_combination h1 - h2
  exact mul_right_cancel₀ ((map_ne_zero j').mpr (hb i).2) h3
theorem mv_polynomial_endo_mod_ideal {R τ : Type} [CommRing R] (q : MvPolynomial τ R)
    (f : MvPolynomial τ R →ₐ[R] MvPolynomial τ R) (hf : ∀ t, X t - f (X t) ∈ Ideal.span {q})
    (P : MvPolynomial τ R) : P - f P ∈ Ideal.span {q} := by
  have hc : (Ideal.Quotient.mkₐ R (Ideal.span {q})).comp f = Ideal.Quotient.mkₐ R (Ideal.span {q}) := by
    refine MvPolynomial.algHom_ext fun t => ?_
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
    exact (Ideal.Quotient.eq.mpr (hf t)).symm
  have := congrArg (fun g => g P) hc
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at this
  exact Ideal.Quotient.eq.mp this.symm

theorem relation_system_structure.psi_bot_comap [Unique ι] (h : relation_system_structure j π x lam) (hx : ∃ s, x s ≠ 0) (P : MvPolynomial σ Φ) :
    eval₂ j lam P = 0 ↔ (∑ s, X s * C (x s)) ∣ P := by
  obtain ⟨s0, hs0⟩ := hx
  have hr : ∑ s, lam s * j (x s) = 0 := by
    have := h.rel default
    rwa [Finset.filter_true_of_mem (fun s _ => Subsingleton.elim (π s) default)] at this
  have hl : eval₂ j lam (∑ s, X s * C (x s)) = 0 := by
    rw [eval₂_sum]; simpa [eval₂_mul, eval₂_X, eval₂_C] using hr
  constructor
  · intro hP
    set b : ι → σ := fun _ => s0 with b_def_3
    have hb : ∀ i, π (b i) = i ∧ x (b i) ≠ 0 := fun i => ⟨Subsingleton.elim _ _, hs0⟩
    have h_indep_gen := ((relation_equiv_independent_and_generating b hb).1 h).2.1
    have hmem : ∀ s, s ∈ Set.range b ↔ s = s0 := fun s =>
      ⟨fun ⟨_, hi⟩ => hi.symm, fun hs => ⟨default, hs.symm⟩⟩
    have hind : AlgebraicIndependent j.fieldRange (fun t : {s // s ≠ s0} => lam t.1) :=
      h_indep_gen.comp (fun t : {s // s ≠ s0} => (⟨t.1, by rw [hmem]; exact t.2⟩ : {s // s ∉ Set.range b}))
        (fun a c hac => Subtype.ext (by simpa using congrArg Subtype.val hac))
    let r : MvPolynomial {s // s ≠ s0} Φ := -C (x s0)⁻¹ * ∑ t : {s // s ≠ s0}, X t * C (x t.1)
    let g : σ → MvPolynomial {s // s ≠ s0} Φ := fun s => if hs : s = s0 then r else X ⟨s, hs⟩
    let f : MvPolynomial σ Φ →ₐ[Φ] MvPolynomial σ Φ := (rename Subtype.val).comp (aeval g)
    have hsplit : (∑ s, X s * C (x s) : MvPolynomial σ Φ) =
        X s0 * C (x s0) + ∑ t : {s // s ≠ s0}, X t.1 * C (x t.1) :=
      Fintype.sum_eq_add_sum_subtype_ne _ s0
    have hf : ∀ s, X s - f (X s) ∈ Ideal.span {∑ s, X s * C (x s)} := by
      intro s
      by_cases hs : s = s0
      · subst hs
        rw [Ideal.mem_span_singleton']
        refine ⟨C (x s)⁻¹, ?_⟩
        have hc : C (x s)⁻¹ * (X s * C (x s)) = (X s : MvPolynomial σ Φ) := by
          rw [mul_comm, mul_assoc, ← C_mul, mul_inv_cancel₀ hs0, C_1, mul_one]
        simp only [f, g, r, AlgHom.comp_apply, aeval_X, dite_true, map_neg, map_mul, rename_C,
          map_sum, rename_X, hsplit, mul_add, hc]
        ring
      · simp [f, g, hs]
    have h1 := mv_polynomial_endo_mod_ideal _ f hf P
    obtain ⟨Q, hQ⟩ := Ideal.mem_span_singleton'.mp h1
    have hfP : eval₂ j lam (f P) = 0 := by
      have : f P = P - Q * ∑ s, X s * C (x s) := by rw [hQ]; ring
      rw [this, eval₂_sub, eval₂_mul, hP, hl, mul_zero, sub_zero]
    have hg0 : aeval g P = 0 := by
      have e1 : eval₂ j lam (f P) = aeval (fun t : {s // s ≠ s0} => lam t.1)
          (map j.rangeRestrictField (aeval g P)) := by
        simp only [f, AlgHom.comp_apply, eval₂_rename, aeval_def, eval₂_map]
        rfl
      rw [e1] at hfP
      have := algebraicIndependent_iff_injective_aeval.mp hind (hfP.trans (map_zero _).symm)
      exact map_injective _ j.rangeRestrictField.injective (this.trans (map_zero _).symm)
    have h_f_p_zero : f P = 0 := by simp only [f, AlgHom.comp_apply, hg0, map_zero]
    rw [h_f_p_zero, sub_zero] at h1
    exact Ideal.mem_span_singleton.mp h1
  · rintro ⟨Q, rfl⟩
    rw [eval₂_mul, hl, zero_mul]
end

section
variable [Fintype σ] [Fintype ι] [Algebra κ L] {j : Φ →ₐ[κ] L} {π : σ → ι} {x : σ → Φ} {lam : σ → L} {l l' : List (Finset Φ)}
open scoped algebraAdjoinAdjoin in
theorem trans_degree_bound_and_independence_characterization (y : σ → L) :
    Algebra.trdeg κ (adjoin κ (Set.range y)) ≤ Fintype.card σ ∧
      (AlgebraicIndependent κ y ↔ Algebra.trdeg κ (adjoin κ (Set.range y)) = Fintype.card σ) := by
  set A := Algebra.adjoin κ (Set.range y)
  have hK : Algebra.trdeg κ (adjoin κ (Set.range y)) = Algebra.trdeg κ A := by
    rw [← trdeg_add_eq κ A, trdeg_eq_zero (R := A), add_zero]
  let y' : σ → A := fun i => ⟨y i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have hy : (A.val ∘ y') = y := rfl
  have htop : Algebra.adjoin κ (Set.range y') = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨a, ha⟩ -
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Algebra.subset_adjoin ⟨i, rfl⟩
    | algebraMap r => exact Subalgebra.algebraMap_mem _ r
    | add x z hx hz ihx ihz => exact Subalgebra.add_mem _ ihx ihz
    | mul x z hx hz ihx ihz => exact Subalgebra.mul_mem _ ihx ihz
  have : Algebra.IsAlgebraic (Algebra.adjoin κ (Set.range y')) A := ⟨fun a => by
    have h := isAlgebraic_algebraMap (R := Algebra.adjoin κ (Set.range y')) (A := A)
      (⟨a, htop ▸ Algebra.mem_top⟩ : Algebra.adjoin κ (Set.range y'))
    exact h⟩
  have hle : Algebra.trdeg κ A ≤ Fintype.card σ := by
    refine (Algebra.IsAlgebraic.trdeg_le_cardinalMk κ (Set.range y')).trans ?_
    rw [← Cardinal.mk_fintype]
    exact Cardinal.mk_range_le
  rw [hK]
  refine ⟨hle, fun h => le_antisymm hle ?_, fun h => ?_⟩
  · have h' : AlgebraicIndependent κ y' := AlgebraicIndependent.of_comp A.val h
    rw [← Cardinal.mk_fintype]
    exact h'.cardinalMk_le_trdeg
  · have hb := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite κ y'
      (by rw [h, Cardinal.mk_fintype])
    exact hb.1.map' (f := A.val) Subtype.val_injective
theorem relation_system_structure.ess_finite_type_from_trdeg [Algebra.EssFiniteType κ Φ] (h : relation_system_structure j.toRingHom π x lam) :
    Algebra.EssFiniteType (adjoin κ (Set.range lam)) L ∧ Algebra.trdeg κ L + Fintype.card ι = Algebra.trdeg κ Φ + Fintype.card σ ∧
    (AlgebraicIndependent κ lam ↔ Algebra.trdeg (adjoin κ (Set.range lam)) L + Fintype.card ι = Algebra.trdeg κ Φ) := by
  obtain ⟨-, gen, pred_trace⟩ := h
  have hE : Algebra.trdeg κ Φ = Algebra.trdeg κ j.fieldRange :=
    (AlgEquiv.ofInjectiveField j).trdeg_eq.trans (by rw [← AlgHom.fieldRange_toSubalgebra]; rfl)
  have h_trace_eq_rank : Algebra.trdeg j.fieldRange L + Fintype.card ι = Fintype.card σ := pred_trace
  have hL : Algebra.trdeg κ L = Algebra.trdeg κ Φ + Algebra.trdeg j.fieldRange L := by
    rw [hE]; exact (trdeg_add_eq κ j.fieldRange).symm
  have h2 : Algebra.trdeg κ L + Fintype.card ι = Algebra.trdeg κ Φ + Fintype.card σ := by
    rw [hL, add_assoc, h_trace_eq_rank]
  have h_and_x4_coprime : Algebra.EssFiniteType κ L := by
    obtain ⟨s, hs⟩ := fg_top κ Φ
    rw [← fg_top_iff]
    refine fg_def.2 ⟨j '' s ∪ Set.range lam, (s.finite_toSet.image _).union (Set.finite_range _), ?_⟩
    rw [eq_top_iff]
    have h1 : Set.range j ⊆ adjoin κ (j '' s ∪ Set.range lam) := by
      rintro _ ⟨a, rfl⟩
      have ha : j a ∈ (adjoin κ (s : Set Φ)).map j := ⟨a, by rw [hs]; trivial, rfl⟩
      rw [adjoin_map] at ha
      exact adjoin.mono _ _ _ Set.subset_union_left ha
    have h3 : Set.range lam ⊆ adjoin κ (j '' s ∪ Set.range lam) := fun z hz => subset_adjoin _ _ (Or.inr hz)
    intro z _
    have hz : z ∈ Subfield.closure (Set.range j.toRingHom ∪ Set.range lam) := by rw [gen]; trivial
    exact (Subfield.closure_le (t := (adjoin κ (j '' s ∪ Set.range lam)).toSubfield)).2 (Set.union_subset h1 h3) hz
  refine ⟨Algebra.EssFiniteType.of_comp κ (adjoin κ (Set.range lam)) L, h2, ?_⟩
  obtain ⟨hle, hiff⟩ := trans_degree_bound_and_independence_characterization (κ := κ) lam
  rw [hiff]
  have bound_add_diophantine_approximation_bounds_7 := trdeg_add_eq κ (adjoin κ (Set.range lam)) (A := L)
  have hfin : Algebra.trdeg κ L < Cardinal.aleph0 := trdeg_lt_aleph0 κ L
  obtain ⟨d, hd⟩ := Cardinal.lt_aleph0.1 hfin
  obtain ⟨a, ha⟩ := Cardinal.lt_aleph0.1 ((le_self_add).trans_lt (bound_add_diophantine_approximation_bounds_7 ▸ hfin))
  obtain ⟨b, hb⟩ := Cardinal.lt_aleph0.1 ((le_add_self).trans_lt (bound_add_diophantine_approximation_bounds_7 ▸ hfin))
  obtain ⟨c, hc⟩ := Cardinal.lt_aleph0.1 ((le_self_add).trans_lt (hL ▸ hfin))
  rw [ha, hb, hd] at bound_add_diophantine_approximation_bounds_7
  rw [hd, hc] at h2
  rw [ha, hb, hc]
  norm_cast at bound_add_diophantine_approximation_bounds_7 h2 ⊢
  omega
theorem subfield_membership_from_linear_relation (τ K' : Type) [Field K'] (M : Subfield K') (T : Finset τ) (s0 : τ) (hs0 : s0 ∈ T)
    (μ c : τ → K') (hc : c s0 ≠ 0) (hrel : ∑ s ∈ T, μ s * c s = 0)
    (hM : ∀ s ∈ T, s ≠ s0 → μ s ∈ M) (hcM : ∀ s ∈ T, c s ∈ M) : μ s0 ∈ M := by
  have h1 := Finset.add_sum_erase T (fun s => μ s * c s) hs0
  rw [hrel] at h1
  have h2 : μ s0 = -(∑ s ∈ T.erase s0, μ s * c s) / c s0 := by
    rw [eq_div_iff hc]
    linear_combination h1
  rw [h2]
  refine M.div_mem (M.neg_mem (M.sum_mem fun s hs => ?_)) (hcM s0 hs0)
  obtain ⟨kernel_nonzero, h_mul_le_12⟩ := Finset.mem_erase.mp hs
  exact M.mul_mem (hM s h_mul_le_12 kernel_nonzero) (hcM s h_mul_le_12)

theorem algebraic_independence_over_subring (τ R : Type) [CommRing R] [Algebra R L] (F : Subfield L)
    (hF : ∀ y, y ∈ F ↔ ∃ r, algebraMap R L r = y) (μ : τ → L) (h : AlgebraicIndependent R μ) :
    AlgebraicIndependent F μ := by
  have := h.ringHom_of_comp_eq ((algebraMap R L).codRestrict F (fun r => (hF _).2 ⟨r, rfl⟩))
    (RingHom.id L) (fun y => by obtain ⟨r, hr⟩ := (hF y.1).1 y.2; exact ⟨r, Subtype.ext hr⟩)
    (fun a b hab => hab) (RingHom.ext fun r => rfl)
  exact this

theorem relation_system_structure.gray_code_list {σ' : Type} [Fintype σ'] (ρ : σ → σ') (hρ : ρ.Surjective) (π' : σ' → ι) (x' : σ' → Φ)
    (hx : ∀ i, ∃ s, π' s = i ∧ x' s ≠ 0) (h : relation_system_structure j.toRingHom (π' ∘ ρ) (x' ∘ ρ) lam) : ∃ (L' : Type) (_ : Field L')
    (_ : Algebra κ L') (j' : Φ →ₐ[κ] L') (h_poly_witness : σ' → L'), relation_system_structure j'.toRingHom π' x' h_poly_witness ∧
      Module.finrank (adjoin κ (Set.range h_poly_witness)) L' = Module.finrank (adjoin κ (Set.range lam)) L := by
  classical
  set t : σ' → σ := Function.surjInv hρ with h_t_def
  have ht : ∀ s', ρ (t s') = s' := Function.surjInv_eq hρ
  have h_injective_17 : Function.Injective t := fun a b hab => by rw [← ht a, ← ht b, hab]
  choose b' hb' using hx
  have h_injective_b : Function.Injective b' := fun a b hab => by rw [← (hb' a).1, ← (hb' b).1, hab]
  let w_sigma_map : σ' → L := fun s' => ∑ s with ρ s = s', lam s
  have sum_coeff_zero_2 : ∀ i, ∑ s' with π' s' = i, w_sigma_map s' * j (x' s') = 0 := by
    intro i
    have key : ∀ s' ∈ (Finset.univ.filter fun s' => π' s' = i), w_sigma_map s' * j (x' s') =
        ∑ s ∈ (Finset.univ.filter fun s => π' (ρ s) = i) with ρ s = s', lam s * j (x' (ρ s)) := by
      intro s' hs'
      simp only [w_sigma_map]
      rw [Finset.sum_mul, Finset.filter_filter]
      refine Finset.sum_congr ?_ (fun s hs => ?_)
      · ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs' ⊢
        constructor
        · intro e; exact ⟨by rw [e]; exact hs', e⟩
        · exact fun e => e.2
      · rw [(Finset.mem_filter.mp hs).2.2]
    have last_component_3 := Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun s => π' (ρ s) = i)
      (t := Finset.univ.filter fun s' => π' s' = i) (g := ρ) (fun s hs => by simpa using hs)
      (fun s => lam s * j (x' (ρ s)))
    have h2 : ∑ s ∈ Finset.univ.filter (fun s => π' (ρ s) = i), lam s * j (x' (ρ s)) = 0 := by
      simpa using h.rel i
    rw [Finset.sum_congr rfl key]
    refine Eq.trans ?_ h2
    convert last_component_3 using 3
  have h_card_le_injective : Fintype.card σ' ≤ Fintype.card σ := Fintype.card_le_of_injective t h_injective_17
  have triple_sum_card_le : Fintype.card ι ≤ Fintype.card σ' := Fintype.card_le_of_injective b' h_injective_b
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Algebra.trdeg j.toRingHom.fieldRange L = n := by
    have h1 := h.trdeg
    have : Algebra.trdeg j.toRingHom.fieldRange L < Cardinal.aleph0 := by
      calc _ ≤ Algebra.trdeg j.toRingHom.fieldRange L + Fintype.card ι := le_self_add
        _ = Fintype.card σ := h1
        _ < _ := Cardinal.natCast_lt_aleph0
    exact Cardinal.lt_aleph0.mp this
  have hn' : n + Fintype.card ι = Fintype.card σ := by
    have h1 := h.trdeg
    rw [hn] at h1
    exact_mod_cast h1
  have hE : Fintype.card {s : σ // s ∉ Set.range t} = Fintype.card σ - Fintype.card σ' := by
    rw [Fintype.card_subtype_compl]
    congr 1
    convert Fintype.card_congr (Equiv.ofInjective t h_injective_17).symm
  have hD : Fintype.card {s' : σ' // s' ∉ Set.range b'} = Fintype.card σ' - Fintype.card ι := by
    rw [Fintype.card_subtype_compl]
    congr 1
    convert Fintype.card_congr (Equiv.ofInjective b' h_injective_b).symm
  have hle : Cardinal.mk ({s : σ // s ∉ Set.range t} ⊕ {s' : σ' // s' ∉ Set.range b'}) ≤
      Algebra.trdeg j.toRingHom.fieldRange L := by
    rw [hn, Cardinal.mk_fintype, Fintype.card_sum, hE, hD]
    exact_mod_cast (by omega : Fintype.card σ - Fintype.card σ' + (Fintype.card σ' - Fintype.card ι) ≤ n)
  have subfield_contains : ∀ M : Subfield L, (∀ a, j a ∈ M) → (∀ d : {s' : σ' // s' ∉ Set.range b'}, w_sigma_map d.1 ∈ M) →
      ∀ s', w_sigma_map s' ∈ M := by
    intro M hj hd s'
    by_cases hs : s' ∈ Set.range b'
    · obtain ⟨i, rfl⟩ := hs
      refine subfield_membership_from_linear_relation σ' L M (Finset.univ.filter fun s' => π' s' = i) (b' i) (by simp [(hb' i).1])
        w_sigma_map (fun s' => j (x' s')) (by rw [Ne, map_eq_zero]; exact (hb' i).2) (sum_coeff_zero_2 i) (fun s hs kernel_nonzero => ?_)
        (fun s _ => hj _)
      refine hd ⟨s, ?_⟩
      rintro ⟨k, rfl⟩
      have : k = i := by simpa [(hb' k).1] using hs
      exact kernel_nonzero (by rw [this])
    · exact hd ⟨s', hs⟩
  have subfield_contains_2 : ∀ M : Subfield L, (∀ s', w_sigma_map s' ∈ M) → (∀ e : {s : σ // s ∉ Set.range t}, lam e.1 ∈ M) →
      ∀ s, lam s ∈ M := by
    intro M hM he s
    by_cases hs : s ∈ Set.range t
    · obtain ⟨s', rfl⟩ := hs
      have h1 : w_sigma_map s' = lam (t s') + ∑ s ∈ (Finset.univ.filter fun s => ρ s = s').erase (t s'), lam s :=
        (Finset.add_sum_erase _ _ (by simp [ht])).symm
      have h2 : lam (t s') = w_sigma_map s' - ∑ s ∈ (Finset.univ.filter fun s => ρ s = s').erase (t s'), lam s := by
        rw [h1]; ring
      rw [h2]
      refine M.sub_mem (hM s') (M.sum_mem fun s hs => he ⟨s, ?_⟩)
      rintro ⟨s'', rfl⟩
      obtain ⟨kernel_nonzero, hs1⟩ := Finset.mem_erase.mp hs
      have : s'' = s' := by simpa [ht] using hs1
      exact kernel_nonzero (by rw [this])
    · exact he ⟨s, hs⟩
  let g : {s : σ // s ∉ Set.range t} ⊕ {s' : σ' // s' ∉ Set.range b'} → L :=
    Sum.elim (fun e => lam e.1) (fun d => w_sigma_map d.1)
  have hgen : Subfield.closure (Set.range j ∪ Set.range g) = ⊤ := by
    set M := Subfield.closure (Set.range j ∪ Set.range g) with hM
    have hj : ∀ a, j a ∈ M := fun a => Subfield.subset_closure (Or.inl ⟨a, rfl⟩)
    have hl := subfield_contains_2 M (subfield_contains M hj fun d => Subfield.subset_closure (Or.inr ⟨Sum.inr d, rfl⟩))
      fun e => Subfield.subset_closure (Or.inr ⟨Sum.inl e, rfl⟩)
    refine top_unique ?_
    rw [← h.gen, Subfield.closure_le]
    rintro _ (⟨a, rfl⟩ | ⟨s, rfl⟩)
    · exact hj a
    · exact hl s
  have htop : IntermediateField.adjoin j.toRingHom.fieldRange (Set.range g) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have : y ∈ Subfield.closure (Set.range j ∪ Set.range g) := by rw [hgen]; trivial
    refine (Subfield.closure_le (t := (IntermediateField.adjoin j.toRingHom.fieldRange (Set.range g)).toSubfield)).mpr
      ?_ this
    rintro _ (⟨a, rfl⟩ | ⟨k, rfl⟩)
    · exact IntermediateField.algebraMap_mem _ (⟨j a, RingHom.mem_fieldRange.mpr ⟨a, rfl⟩⟩ : j.toRingHom.fieldRange)
    · exact IntermediateField.subset_adjoin _ _ ⟨k, rfl⟩
  have h_algebraic_independence : Algebra.IsAlgebraic (IntermediateField.adjoin j.toRingHom.fieldRange (Set.range g)) L := by
    refine ⟨fun y => ?_⟩
    have hy : y ∈ IntermediateField.adjoin j.toRingHom.fieldRange (Set.range g) := by rw [htop]; trivial
    exact isAlgebraic_algebraMap (⟨y, hy⟩ : IntermediateField.adjoin j.toRingHom.fieldRange (Set.range g))
  have halg : Algebra.IsAlgebraic (Algebra.adjoin j.toRingHom.fieldRange (Set.range g)) L :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp h_algebraic_independence
  have hbasis : IsTranscendenceBasis j.toRingHom.fieldRange g :=
    Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite _ g hle
  have hind := AlgebraicIndependent.sumElim_iff.mp hbasis.1
  let K : IntermediateField κ L := IntermediateField.adjoin κ (Set.range j ∪ Set.range w_sigma_map)
  have j_not_in_k : ∀ a, j a ∈ K := fun a => IntermediateField.subset_adjoin _ _ (Or.inl ⟨a, rfl⟩)
  have h_main_goal : ∀ s', w_sigma_map s' ∈ K := fun s' => IntermediateField.subset_adjoin _ _ (Or.inr ⟨s', rfl⟩)
  let j' : Φ →ₐ[κ] K := j.codRestrict K.toSubalgebra j_not_in_k
  let h_poly_witness : σ' → K := fun s' => ⟨w_sigma_map s', h_main_goal s'⟩
  refine ⟨K, inferInstance, inferInstance, j', h_poly_witness, ?_, ?_⟩
  · rw [relation_equiv_independent_and_generating b' hb']
    refine ⟨fun i => ?_, ?_, ?_⟩
    · apply Subtype.val_injective
      have h_cod_restrict_eq : ∀ a, ((j.codRestrict K.toSubalgebra j_not_in_k a : K) : L) = j a := fun a => rfl
      simpa [h_poly_witness, j', h_cod_restrict_eq] using sum_coeff_zero_2 i
    · refine AlgebraicIndependent.of_ringHom_of_comp_eq
        ((K.val.toRingHom).restrict j'.toRingHom.fieldRange j.toRingHom.fieldRange ?_) K.val hind.1 ?_ ?_
      · intro y hy
        obtain ⟨a, rfl⟩ := RingHom.mem_fieldRange.mp hy
        exact RingHom.mem_fieldRange.mpr ⟨a, rfl⟩
      · intro a b hab
        have h1 := congrArg Subtype.val hab
        apply Subtype.ext
        apply Subtype.ext
        exact h1
      · exact RingHom.ext fun y => rfl
    · set N := Subfield.closure (Set.range j'.toRingHom ∪ Set.range fun d : {s' : σ' // s' ∉ Set.range b'} => h_poly_witness d)
        with hN
      have hj' : ∀ a, j a ∈ N.map K.val.toRingHom :=
        fun a => Subfield.mem_map.mpr ⟨j' a, Subfield.subset_closure (Or.inl ⟨a, rfl⟩), rfl⟩
      have hd' : ∀ d : {s' : σ' // s' ∉ Set.range b'}, w_sigma_map d.1 ∈ N.map K.val.toRingHom :=
        fun d => Subfield.mem_map.mpr ⟨h_poly_witness d, Subfield.subset_closure (Or.inr ⟨d, rfl⟩), rfl⟩
      have cubic_diophantine_bound_for_helper_fn := subfield_contains _ hj' hd'
      have h_val_equiv : K.toSubfield ≤ N.map K.val.toRingHom := by
        show Subfield.closure (Set.range (algebraMap κ L) ∪ (Set.range j ∪ Set.range w_sigma_map)) ≤ _
        rw [Subfield.closure_le]
        rintro _ (⟨c, rfl⟩ | ⟨a, rfl⟩ | ⟨s', rfl⟩)
        · rw [← j.commutes c]; exact hj' _
        · exact hj' a
        · exact cubic_diophantine_bound_for_helper_fn s'
      refine eq_top_iff.mpr fun y _ => ?_
      obtain ⟨z, hz, hzy⟩ := Subfield.mem_map.mp (h_val_equiv y.2)
      have : z = y := Subtype.ext hzy
      rwa [this] at hz
  · have hEF : (IntermediateField.adjoin κ (Set.range w_sigma_map)).toSubfield ≤ K.toSubfield := by
      intro y hy
      exact (IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨s', rfl⟩; exact h_main_goal s') :
        IntermediateField.adjoin κ (Set.range w_sigma_map) ≤ K) hy
    set S := Set.range fun d : {s' : σ' // s' ∉ Set.range b'} => w_sigma_map d.1 with hS
    have k_subset_s : ∀ y, y ∈ K.toSubfield ↔ ∃ r : IntermediateField.adjoin j.toRingHom.fieldRange S,
        algebraMap _ L r = y := by
      intro y
      constructor
      · intro hy
        have hle : K.toSubfield ≤ (IntermediateField.adjoin j.toRingHom.fieldRange S).toSubfield := by
          have hj0 : ∀ a, j a ∈ (IntermediateField.adjoin j.toRingHom.fieldRange S).toSubfield := fun a =>
            IntermediateField.algebraMap_mem _ (⟨j a, RingHom.mem_fieldRange.mpr ⟨a, rfl⟩⟩ : j.toRingHom.fieldRange)
          have cubic_diophantine_bound_for_helper_fn := subfield_contains _ hj0 (fun d => IntermediateField.subset_adjoin _ _ ⟨d, rfl⟩)
          show Subfield.closure (Set.range (algebraMap κ L) ∪ (Set.range j ∪ Set.range w_sigma_map)) ≤ _
          rw [Subfield.closure_le]
          rintro _ (⟨c, rfl⟩ | ⟨a, rfl⟩ | ⟨s', rfl⟩)
          · rw [← j.commutes c]; exact hj0 _
          · exact hj0 a
          · exact cubic_diophantine_bound_for_helper_fn s'
        exact ⟨⟨y, hle hy⟩, rfl⟩
      · rintro ⟨r, rfl⟩
        have hle : (IntermediateField.adjoin j.toRingHom.fieldRange S).toSubfield ≤ K.toSubfield := by
          show Subfield.closure (Set.range (algebraMap j.toRingHom.fieldRange L) ∪ S) ≤ _
          rw [Subfield.closure_le]
          rintro _ (⟨c, rfl⟩ | ⟨d, rfl⟩)
          · obtain ⟨a, ha⟩ := RingHom.mem_fieldRange.mp c.2
            show (c : L) ∈ K
            rw [← ha]; exact j_not_in_k a
          · exact h_main_goal d.1
        exact hle r.2
    have hμ : AlgebraicIndependent K.toSubfield (fun e : {s : σ // s ∉ Set.range t} => lam e.1) :=
      algebraic_independence_over_subring _ _ K.toSubfield k_subset_s _ (IntermediateField.algebraicIndependent_adjoin_iff.mpr hind.2)
    have key := relfinrank_preserved_under_adjoining _ _ hEF _ hμ
    have h_subfield_closure : Subfield.closure ((K.toSubfield : Set L) ∪
        Set.range fun e : {s : σ // s ∉ Set.range t} => lam e.1) = ⊤ := by
      refine top_unique ?_
      rw [← h.gen, Subfield.closure_le]
      have hl := subfield_contains_2 (Subfield.closure ((K.toSubfield : Set L) ∪
          Set.range fun e : {s : σ // s ∉ Set.range t} => lam e.1))
        (fun s' => Subfield.subset_closure (Or.inl (h_main_goal s'))) (fun e => Subfield.subset_closure (Or.inr ⟨e, rfl⟩))
      rintro _ (⟨a, rfl⟩ | ⟨s, rfl⟩)
      · exact Subfield.subset_closure (Or.inl (j_not_in_k a))
      · exact hl s
    have w_subfield_closure : Subfield.closure (((IntermediateField.adjoin κ (Set.range w_sigma_map)).toSubfield : Set L) ∪
        Set.range fun e : {s : σ // s ∉ Set.range t} => lam e.1) = (IntermediateField.adjoin κ (Set.range lam)).toSubfield := by
      apply le_antisymm
      · rw [Subfield.closure_le]
        have hle : IntermediateField.adjoin κ (Set.range w_sigma_map) ≤ IntermediateField.adjoin κ (Set.range lam) := by
          rw [IntermediateField.adjoin_le_iff]
          rintro _ ⟨s', rfl⟩
          exact sum_mem fun s _ => IntermediateField.subset_adjoin _ _ ⟨s, rfl⟩
        rintro _ (hy | ⟨e, rfl⟩)
        · exact hle hy
        · exact IntermediateField.subset_adjoin _ _ ⟨e.1, rfl⟩
      · show Subfield.closure (Set.range (algebraMap κ L) ∪ Set.range lam) ≤ _
        rw [Subfield.closure_le]
        have hl := subfield_contains_2 (Subfield.closure (((IntermediateField.adjoin κ (Set.range w_sigma_map)).toSubfield : Set L) ∪
            Set.range fun e : {s : σ // s ∉ Set.range t} => lam e.1))
          (fun s' => Subfield.subset_closure (Or.inl (IntermediateField.subset_adjoin _ _ ⟨s', rfl⟩)))
          (fun e => Subfield.subset_closure (Or.inr ⟨e, rfl⟩))
        rintro _ (⟨c, rfl⟩ | ⟨s, rfl⟩)
        · exact Subfield.subset_closure (Or.inl (IntermediateField.algebraMap_mem _ c))
        · exact hl s
    rw [h_subfield_closure, w_subfield_closure] at key
    have e1 : Module.finrank (IntermediateField.adjoin κ (Set.range lam)) L =
        IntermediateField.relfinrank (IntermediateField.adjoin κ (Set.range w_sigma_map)) K := by
      rw [← IntermediateField.relfinrank_top_right]
      unfold IntermediateField.relfinrank
      rw [IntermediateField.top_toSubfield]
      exact key
    have eval_rename_sum_inr_eq_aeval_map : (IntermediateField.adjoin κ (Set.range w_sigma_map)).comap K.val =
        IntermediateField.adjoin κ (Set.range h_poly_witness) := by
      have : Set.range w_sigma_map = K.val '' Set.range h_poly_witness := by rw [← Set.range_comp]; rfl
      rw [this, ← IntermediateField.adjoin_map, IntermediateField.comap_map]
    rw [e1, ← eval_rename_sum_inr_eq_aeval_map, IntermediateField.finrank_comap, IntermediateField.fieldRange_val]
def fiber_partition_property (l : List (Finset Φ)) (π : σ → Fin l.length) (x : σ → Φ) : Prop := ∀ i, x '' {s | π s = i} = l.get i
theorem finrank_preserved_under_ring_iso {L1 L2 τ : Type} [Field L1] [Field L2] [Algebra κ L1] [Algebra κ L2]
    (aeval_ring_hom_transcendence_composite_result : Φ →ₐ[κ] L1) (j_cusp_form_discriminant_decay : Φ →ₐ[κ] L2) (lam_fst_eq_sum_smul : τ → L1) (lam_upper_bound : τ → L2) (e : L1 ≃+* L2)
    (hj : ∀ a, e (aeval_ring_hom_transcendence_composite_result a) = j_cusp_form_discriminant_decay a) (hl : ∀ s, e (lam_fst_eq_sum_smul s) = lam_upper_bound s) :
    Module.finrank (adjoin κ (Set.range lam_fst_eq_sum_smul)) L1 = Module.finrank (adjoin κ (Set.range lam_upper_bound)) L2 := by
  have hc : ∀ c : κ, e (algebraMap κ L1 c) = algebraMap κ L2 c := fun c => by
    rw [← aeval_ring_hom_transcendence_composite_result.commutes c, hj, j_cusp_form_discriminant_decay.commutes]
  let E : L1 ≃ₐ[κ] L2 := AlgEquiv.ofRingEquiv (f := e) hc
  have hm : (adjoin κ (Set.range lam_fst_eq_sum_smul)).map (E : L1 →ₐ[κ] L2) = adjoin κ (Set.range lam_upper_bound) := by
    rw [IntermediateField.adjoin_map]
    congr 1
    rw [← Set.range_comp]
    congr 1
    funext s
    exact hl s
  let i := (IntermediateField.intermediateFieldMap E (adjoin κ (Set.range lam_fst_eq_sum_smul))).trans
    (IntermediateField.equivOfEq hm)
  exact Algebra.finrank_eq_of_equiv_equiv i.toRingEquiv E.toRingEquiv (by ext y; rfl)

theorem finrank_equals_combinatorial_count {π : σ → Fin l.length} (hl : ∀ c ∈ l, linear_indep_span c) (ht : Algebra.trdeg κ Φ = l.length) (hx : fiber_partition_property l π x)
    (h : relation_system_structure j.toRingHom π x lam) : minimal_rank_of_relation_system κ l = Module.finrank (adjoin κ (Set.range lam)) L := by
  have hmem : ∀ s, x s ∈ l.get (π s) := fun s => by
    have := hx (π s)
    have h2 : x s ∈ x '' {t | π t = π s} := ⟨s, rfl, rfl⟩
    rw [this] at h2
    exact h2
  let ρ : σ → (Σ i : Fin l.length, l.get i) := fun s => ⟨π s, ⟨x s, hmem s⟩⟩
  have hρ : ρ.Surjective := by
    rintro ⟨i, ⟨y, hy⟩⟩
    have hy' : y ∈ x '' {t | π t = i} := by rw [hx i]; exact hy
    obtain ⟨s, hs, rfl⟩ := hy'
    subst hs
    exact ⟨s, rfl⟩
  have hnz : ∀ i : Fin l.length, ∃ s : (Σ i : Fin l.length, l.get i), s.1 = i ∧ (s.2 : Φ) ≠ 0 := by
    intro i
    obtain ⟨y, hy, hy0⟩ := hl (l.get i) (List.get_mem l i)
    exact ⟨⟨i, ⟨y, hy⟩⟩, rfl, hy0⟩
  obtain ⟨L', _, _, j', h_poly_witness, hs', hf'⟩ := relation_system_structure.gray_code_list (j := j) ρ hρ Sigma.fst (fun s => (s.2 : Φ)) hnz h
  have hS : {N | ∃ (L2 : Type) (_ : Field L2) (_ : Algebra κ L2) (j_cusp_form_discriminant_decay : Φ →ₐ[κ] L2)
      (lam_upper_bound : (Σ i : Fin l.length, l.get i) → L2), relation_system_structure j_cusp_form_discriminant_decay.toRingHom Sigma.fst (fun s => (s.2 : Φ)) lam_upper_bound ∧
        Module.finrank (adjoin κ (Set.range lam_upper_bound)) L2 = N} = {Module.finrank (adjoin κ (Set.range lam)) L} := by
    ext N
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨L2, _, _, j_cusp_form_discriminant_decay, lam_upper_bound, pfaffian_as_determinant_of_submatrix, rfl⟩
      obtain ⟨e, he1, e2_intertwining⟩ := relation_system_structure.unique_2 hnz hs' pfaffian_as_determinant_of_submatrix
      rw [← hf']
      exact (finrank_preserved_under_ring_iso j' j_cusp_form_discriminant_decay h_poly_witness lam_upper_bound e he1 e2_intertwining).symm
    · rintro rfl
      exact ⟨L', inferInstance, inferInstance, j', h_poly_witness, hs', hf'⟩
  unfold minimal_rank_of_relation_system
  split_ifs with hc
  · rw [hS, csSup_singleton]
  · exact absurd ⟨ht, hl⟩ hc
theorem scaling_preserves_property_reduction_valuation_roth (g : Φ) (hg : g ≠ 0) (a : Finset Φ) : linear_indep_span (a.image (g * ·)) ↔ linear_indep_span a := by
  constructor
  · rintro ⟨y, hy, hy0⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨x, hx, fun h0 => hy0 (by rw [h0, mul_zero])⟩
  · rintro ⟨x, hx, hx0⟩
    exact ⟨g * x, Finset.mem_image_of_mem _ hx, mul_ne_zero hg hx0⟩

theorem proportional_lists_preserve_property (l₁ l₂ : List (Finset Φ))
    (h : List.Forall₂ (fun a b => ∃ g : Φ, g ≠ 0 ∧ b = a.image (g * ·)) l₁ l₂) :
    (∀ c ∈ l₁, linear_indep_span c) ↔ ∀ c ∈ l₂, linear_indep_span c := by
  induction h with
  | nil => simp
  | cons hab _ ih =>
    obtain ⟨g, hg, rfl⟩ := hab
    simp only [List.forall_mem_cons]
    rw [ih, scaling_preserves_property_reduction_valuation_roth g hg]

theorem combinatorial_count_invariant_under_scaling (h : List.Forall₂ (fun a b => ∃ g : Φ, g ≠ 0 ∧ b = a.image (g * ·)) l l') : minimal_rank_of_relation_system κ l = minimal_rank_of_relation_system κ l' := by
  have hlen : l.length = l'.length := h.length_eq
  have linear_indep_image := proportional_lists_preserve_property l l' h
  by_cases hc : Algebra.trdeg κ Φ = l.length ∧ ∀ c ∈ l, linear_indep_span c
  swap
  · have hc' : ¬ (Algebra.trdeg κ Φ = l'.length ∧ ∀ c ∈ l', linear_indep_span c) := by rwa [← hlen, ← linear_indep_image]
    unfold minimal_rank_of_relation_system
    rw [ite_cond_eq_false _ _ (eq_false hc), ite_cond_eq_false _ _ (eq_false  hc')]
  obtain ⟨ht, hl⟩ := hc
  have hl' : ∀ c ∈ l', linear_indep_span c := linear_indep_image.1 hl
  have ht' : Algebra.trdeg κ Φ = l'.length := by rw [ht, hlen]
  have hg : ∀ i : Fin l.length, ∃ g : Φ, g ≠ 0 ∧ l'.get (Fin.cast hlen i) = (l.get i).image (g * ·) := by
    intro i
    rw [List.forall₂_iff_get] at h
    exact h.2 i.1 i.2 (hlen ▸ i.2)
  choose g hg0 hgl using hg
  let x : (Σ i : Fin l.length, (l.get i)) → Φ := fun s => (s.2 : Φ)
  have kernel_nonzero : ∀ i, ∃ s : (Σ i : Fin l.length, (l.get i)), s.1 = i ∧ x s ≠ 0 := by
    intro i
    obtain ⟨y, hy, hy0⟩ := hl _ (List.get_mem l i)
    exact ⟨⟨i, y, hy⟩, rfl, hy0⟩
  obtain ⟨L, _, _, j, lam, hs⟩ := existence_of_solution_field_extension (κ := κ) Sigma.fst x kernel_nonzero
  have hL : fiber_partition_property l Sigma.fst x := by
    intro i
    ext y
    constructor
    · rintro ⟨⟨i₁, y₁, hy₁⟩, hi, rfl⟩
      have hi' : i₁ = i := hi
      subst hi'
      exact hy₁
    · intro hy
      exact ⟨⟨i, y, hy⟩, rfl, rfl⟩
  rw [finrank_equals_combinatorial_count hl ht hL hs]
  let π' : (Σ i : Fin l.length, (l.get i)) → Fin l'.length := fun s => Fin.cast hlen s.1
  let x' : (Σ i : Fin l.length, (l.get i)) → Φ := fun s => g s.1 * s.2
  have hcast : ∀ (i₁ i : Fin l.length), Fin.cast hlen i₁ = Fin.cast hlen i → i₁ = i := by
    intro i₁ i e
    exact Fin.ext (by simpa using congrArg Fin.val e)
  have hsurj : ∀ i' : Fin l'.length, ∃ i : Fin l.length, Fin.cast hlen i = i' :=
    fun i' => ⟨Fin.cast hlen.symm i', by ext; simp⟩
  have hL' : fiber_partition_property l' π' x' := by
    intro i'
    obtain ⟨i, rfl⟩ := hsurj i'
    rw [hgl i, Finset.coe_image]
    ext y
    constructor
    · rintro ⟨⟨i₁, y₁, hy₁⟩, hi, rfl⟩
      have hi' : i₁ = i := hcast i₁ i hi
      subst hi'
      exact ⟨y₁, hy₁, rfl⟩
    · rintro ⟨y₁, hy₁, rfl⟩
      exact ⟨⟨i, y₁, hy₁⟩, rfl, rfl⟩
  have hs' : relation_system_structure j.toRingHom π' x' lam := by
    refine ⟨fun i' => ?_, hs.gen, ?_⟩
    · obtain ⟨i, rfl⟩ := hsurj i'
      have h0 := congrArg (j.toRingHom (g i) * ·) (hs.rel i)
      simp only [mul_zero, Finset.mul_sum] at h0
      rw [← h0]
      apply Finset.sum_congr
      · ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hcast s.1 i, fun e => by simp only [π', e]⟩
      · intro s hs1
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs1
        have pfaffian_as_determinant_of_submatrix : s.1 = i := hs1
        simp only [x', x, pfaffian_as_determinant_of_submatrix, map_mul]
        ring
    · have hc : Fintype.card (Fin l'.length) = Fintype.card (Fin l.length) := by simp [hlen]
      rw [hc]
      exact hs.trdeg
  rw [finrank_equals_combinatorial_count hl' ht' hL' hs']
variable [CharZero κ] [Algebra.EssFiniteType κ Φ]
theorem trdeg_le_of_ring_equiv {R R' A A' : Type} [Field R] [Field R'] [Field A] [Field A']
    [Algebra R A] [Algebra R' A'] (f : R ≃+* R') (e : A ≃+* A')
    (h : (algebraMap R' A').comp f.toRingHom = e.toRingHom.comp (algebraMap R A)) :
    Algebra.trdeg R A ≤ Algebra.trdeg R' A' := by
  rw [Algebra.trdeg]
  refine ciSup_le' fun i => ?_
  have hi : AlgebraicIndependent R' (e ∘ ((↑) : i.1 → A)) :=
    (algebraicIndependent_ringHom_iff_of_comp_eq f e e.injective h).2 i.2
  exact hi.cardinalMk_le_trdeg

theorem trdeg_eq_of_ring_equiv {R R' A A' : Type} [Field R] [Field R'] [Field A] [Field A']
    [Algebra R A] [Algebra R' A'] (f : R ≃+* R') (e : A ≃+* A')
    (h : (algebraMap R' A').comp f.toRingHom = e.toRingHom.comp (algebraMap R A)) :
    Algebra.trdeg R A = Algebra.trdeg R' A' := by
  refine le_antisymm (trdeg_le_of_ring_equiv f e h) (trdeg_le_of_ring_equiv f.symm e.symm ?_)
  ext r
  apply e.injective
  have := congrArg (fun φ => φ (f.symm r)) h
  simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingEquiv.apply_symm_apply] at this
  simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingEquiv.apply_symm_apply]
  exact this.symm

theorem trdeg_additive_subfield_map {M M2 : Type} [Field M] [Field M2] (g : M →+* M2) (E : Subfield M) :
    Algebra.trdeg (E.map g) M2 = Algebra.trdeg E M + Algebra.trdeg g.fieldRange M2 := by
  have hle : E.map g ≤ g.fieldRange := by
    rintro _ ⟨a, -, rfl⟩
    exact ⟨a, rfl⟩
  let _ : Algebra (E.map g) g.fieldRange := (Subfield.inclusion hle).toAlgebra
  have : IsScalarTower (E.map g) g.fieldRange M2 := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [← trdeg_add_eq (E.map g) g.fieldRange (A := M2)]
  congr 1
  symm
  let e : M ≃+* g.fieldRange := RingEquiv.ofBijective g.rangeRestrictField
    ⟨fun a b hab => g.injective (congrArg Subtype.val hab), fun ⟨_, a, rfl⟩ => ⟨a, rfl⟩⟩
  let f : E ≃+* E.map g := RingEquiv.ofBijective ((g.comp E.subtype).codRestrict (E.map g).toSubring
      (fun a => ⟨a, a.2, rfl⟩))
    ⟨fun a b hab => Subtype.ext (g.injective (congrArg Subtype.val hab)),
      fun ⟨_, a, ha, rfl⟩ => ⟨⟨a, ha⟩, rfl⟩⟩
  exact trdeg_eq_of_ring_equiv f e (by ext; rfl)

theorem finrank_eq_of_same_subfield {A B M : Type} [Field A] [Field B] [Field M] [Algebra A M] [Algebra B M]
    (weighted_summable_submodule : IntermediateField A M) (zmod_two : IntermediateField B M) (h : weighted_summable_submodule.toSubfield = zmod_two.toSubfield) :
    Module.finrank weighted_summable_submodule M = Module.finrank zmod_two M := by
  have e1 : Module.finrank weighted_summable_submodule M = Module.finrank weighted_summable_submodule.toSubfield M := rfl
  have e2 : Module.finrank zmod_two M = Module.finrank zmod_two.toSubfield M := rfl
  rw [e1, e2, h]

theorem append_2 {σ₁ σ₂ : Type} (l₁ l₂ : List (Finset Φ)) (π₁ : σ₁ → Fin l₁.length) (x₁ : σ₁ → Φ)
    (π₂ : σ₂ → Fin l₂.length) (x₂ : σ₂ → Φ) (h₁ : fiber_partition_property l₁ π₁ x₁) (h₂ : fiber_partition_property l₂ π₂ x₂) :
    fiber_partition_property (l₁ ++ l₂) (Sum.elim (fun s => Fin.cast (List.length_append).symm (Fin.castAdd l₂.length (π₁ s)))
      (fun s => Fin.cast (List.length_append).symm (Fin.natAdd l₁.length (π₂ s)))) (Sum.elim x₁ x₂) := by
  intro i
  obtain ⟨k, rfl⟩ : ∃ k : Fin (l₁.length + l₂.length), i = Fin.cast (List.length_append).symm k :=
    ⟨Fin.cast List.length_append i, by ext; simp⟩
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · rw [show (l₁ ++ l₂).get (Fin.cast List.length_append.symm (Fin.castAdd l₂.length k)) = l₁.get k by
      simp [List.getElem_append_left], ← h₁ k]
    ext a
    simp only [Set.mem_image, Set.mem_ofPred_eq, Sum.exists, Sum.elim_inl, Sum.elim_inr, Fin.ext_iff,
      Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
    constructor
    · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
      · exact ⟨s, hs, rfl⟩
      · omega
    · rintro ⟨s, hs, rfl⟩
      exact Or.inl ⟨s, hs, rfl⟩
  · rw [show (l₁ ++ l₂).get (Fin.cast List.length_append.symm (Fin.natAdd l₁.length k)) = l₂.get k by
      simp [List.getElem_append_right], ← h₂ k]
    ext a
    simp only [Set.mem_image, Set.mem_ofPred_eq, Sum.exists, Sum.elim_inl, Sum.elim_inr, Fin.ext_iff,
      Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
    constructor
    · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
      · omega
      · exact ⟨s, by omega, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact Or.inr ⟨s, by omega, rfl⟩

theorem image_list {M : Type} [Field M] (f : Φ →+* M) (l : List (Finset Φ)) :
    fiber_partition_property l (fun s : (Σ i : Fin (l.map (Finset.image f)).length, (l.map (Finset.image f)).get i) => Fin.cast (List.length_map _) s.1)
      (fun s => Function.invFun f (s.2 : M)) := by
  intro i
  ext a
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨k, y, hy⟩, hk, rfl⟩
    subst hk
    simp only [List.get_eq_getElem, List.getElem_map, Fin.val_cast, Finset.mem_image] at hy ⊢
    obtain ⟨b, hb, rfl⟩ := hy
    rw [Function.leftInverse_invFun f.injective b]
    exact hb
  · intro ha
    refine ⟨⟨Fin.cast (List.length_map _).symm i, f a, ?_⟩, ?_, ?_⟩
    · simp only [List.get_eq_getElem, List.getElem_map, Fin.val_cast, Finset.mem_image]
      exact ⟨a, ha, rfl⟩
    · ext; simp
    · exact Function.leftInverse_invFun f.injective a

theorem eq_adjoin_image {π : σ → Fin l.length} (hl : ∀ c ∈ l, linear_indep_span c) (hl' : ∀ c ∈ l', linear_indep_span c) (hx : fiber_partition_property l π x)
    (ht : Algebra.trdeg κ Φ = (l'.length + l.length : ℕ)) (h : relation_system_structure j.toRingHom π x lam) :
    minimal_rank_of_relation_system κ (l' ++ l) = minimal_rank_of_relation_system (adjoin κ (Set.range lam)) (l'.map (Finset.image j)) := by
  set K := adjoin κ (Set.range lam) with h_k_def_2
  set l'' : List (Finset L) := l'.map (Finset.image j) with l_double_prime_def
  have hlen : l''.length = l'.length := List.length_map _
  have linear_indep : ∀ c ∈ l'', linear_indep_span c := by
    intro c hc
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
    obtain ⟨y, hy, hy0⟩ := hl' a ha
    exact ⟨j y, Finset.mem_image_of_mem _ hy, (map_ne_zero j).2 hy0⟩
  have hex : ∀ i : Fin l''.length, ∃ s : (Σ i : Fin l''.length, l''.get i), s.1 = i ∧ (s.2 : L) ≠ 0 := by
    intro i
    obtain ⟨y, hy, hy0⟩ := linear_indep _ (List.get_mem _ _)
    exact ⟨⟨i, ⟨y, hy⟩⟩, rfl, hy0⟩
  obtain ⟨L2, _, _, j_cusp_form_discriminant_decay, h_poly_witness, h'⟩ := existence_of_solution_field_extension (κ := K) (Φ := L) (σ := Σ i : Fin l''.length, l''.get i)
      (Sigma.fst) (fun s => (s.2 : L)) hex
  letI : Algebra κ L2 := ((algebraMap K L2).comp (algebraMap κ K)).toAlgebra
  haveI : IsScalarTower κ K L2 := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  set J : Φ →ₐ[κ] L2 := (j_cusp_form_discriminant_decay.restrictScalars κ).comp j with def_j_eq
  have left_kernel_of_one_minus_eps : ∀ a, J a = j_cusp_form_discriminant_decay (j a) := fun _ => rfl
  set sieve_param : (Σ i : Fin l''.length, l''.get i) ⊕ σ → Fin (l' ++ l).length :=
    Sum.elim (fun s => Fin.cast (List.length_append).symm (Fin.castAdd l.length (Fin.cast hlen s.1)))
      (fun s => Fin.cast (List.length_append).symm (Fin.natAdd l'.length (π s))) with fin_cast_proof
  set x'' : (Σ i : Fin l''.length, l''.get i) ⊕ σ → Φ :=
    Sum.elim (fun s => Function.invFun j (s.2 : L)) x with hx''
  set def_cusp_discriminant : (Σ i : Fin l''.length, l''.get i) ⊕ σ → L2 := Sum.elim h_poly_witness (fun s => j_cusp_form_discriminant_decay (lam s)) with cusp_form_decay
  have h_solution_complete_2 : fiber_partition_property (l' ++ l) sieve_param x'' :=
    append_2 l' l _ _ π x (image_list j.toRingHom l') hx
  have hinv : ∀ s : (Σ i : Fin l''.length, l''.get i), j (Function.invFun j (s.2 : L)) = s.2 := by
    intro s
    apply Function.invFun_eq
    have hy := s.2.2
    simp only [l'', List.get_eq_getElem, List.getElem_map, Finset.mem_image] at hy
    obtain ⟨b, -, hb⟩ := hy
    exact ⟨b, hb⟩
  have cubic_diophantine_bound_for_helper_fn : ∀ c ∈ l' ++ l, linear_indep_span c := by
    intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · exact hl' c hc
    · exact hl c hc
  have sub_equiv_inductive : relation_system_structure J.toRingHom sieve_param x'' def_cusp_discriminant := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      obtain ⟨k, rfl⟩ : ∃ k : Fin (l'.length + l.length), i = Fin.cast (List.length_append).symm k :=
        ⟨Fin.cast List.length_append i, by ext; simp⟩
      rw [Finset.sum_filter, Fintype.sum_sum_type]
      refine Fin.addCases (fun k => ?_) (fun k => ?_) k
      · have e := h'.rel (Fin.cast hlen.symm k)
        rw [Finset.sum_filter] at e
        rw [Finset.sum_eq_zero (fun (s : σ) _ => ?_), add_zero]
        · refine Eq.trans ?_ e
          refine Finset.sum_congr rfl (fun s _ => ?_)
          have hc : (sieve_param (Sum.inl s) = Fin.cast List.length_append.symm (Fin.castAdd l.length k)) ↔
              s.1 = Fin.cast hlen.symm k := by
            simp [fin_cast_proof, Fin.ext_iff]
          by_cases hs : s.1 = Fin.cast hlen.symm k
          · rw [if_pos (hc.2 hs), if_pos hs]
            simp [cusp_form_decay, hx'', left_kernel_of_one_minus_eps, hinv]
          · rw [if_neg (fun h => hs (hc.1 h)), if_neg hs]
        · rw [if_neg]
          intro hs
          simp [fin_cast_proof, Fin.ext_iff] at hs
          omega
      · have e := h.rel k
        rw [Finset.sum_filter] at e
        rw [Finset.sum_eq_zero (fun (s : (Σ i : Fin l''.length, l''.get i)) _ => ?_), zero_add]
        · have e2 := congrArg j_cusp_form_discriminant_decay e
          rw [map_zero, map_sum] at e2
          refine Eq.trans ?_ e2
          refine Finset.sum_congr rfl (fun s _ => ?_)
          have hc : (sieve_param (Sum.inr s) = Fin.cast List.length_append.symm (Fin.natAdd l'.length k)) ↔
              π s = k := by
            simp [fin_cast_proof, Fin.ext_iff]
          by_cases hs : π s = k
          · rw [if_pos (hc.2 hs), if_pos hs]
            simp [cusp_form_decay, hx'', left_kernel_of_one_minus_eps]
          · rw [if_neg (fun h => hs (hc.1 h)), if_neg hs, map_zero]
        · rw [if_neg]
          intro hs
          simp [fin_cast_proof, Fin.ext_iff] at hs
          omega
    · have hT : ∀ y : L, j_cusp_form_discriminant_decay y ∈ Subfield.closure (Set.range J.toRingHom ∪ Set.range def_cusp_discriminant) := by
        have htop : Subfield.closure (Set.range j.toRingHom ∪ Set.range lam) ≤
            (Subfield.closure (Set.range J.toRingHom ∪ Set.range def_cusp_discriminant)).comap j_cusp_form_discriminant_decay.toRingHom := by
          rw [Subfield.closure_le]
          rintro _ (⟨a, rfl⟩ | ⟨s, rfl⟩)
          · exact Subfield.subset_closure (Or.inl ⟨a, rfl⟩)
          · exact Subfield.subset_closure (Or.inr ⟨Sum.inr s, rfl⟩)
        rw [h.gen] at htop
        intro y
        exact htop (Subfield.mem_top y)
      rw [eq_top_iff, ← h'.gen, Subfield.closure_le]
      rintro _ (⟨y, rfl⟩ | ⟨s, rfl⟩)
      · exact hT y
      · exact Subfield.subset_closure (Or.inr ⟨Sum.inl s, rfl⟩)
    · have hF0 : J.toRingHom.fieldRange = (j.toRingHom.fieldRange).map j_cusp_form_discriminant_decay.toRingHom := by
        rw [RingHom.map_fieldRange]
        rfl
      rw [hF0, trdeg_additive_subfield_map, Fintype.card_sum, Nat.cast_add, ← h.trdeg, ← h'.trdeg]
      simp only [Fintype.card_fin, List.length_append, hlen, Nat.cast_add]
      ring
  have hL := finrank_equals_combinatorial_count (κ := κ) (L := L2) (j := J) (l := l' ++ l) (π := sieve_param) (x := x'') (lam := def_cusp_discriminant) cubic_diophantine_bound_for_helper_fn
    (by rw [ht, List.length_append, Nat.cast_add]) h_solution_complete_2 sub_equiv_inductive
  have hF : (adjoin κ (Set.range def_cusp_discriminant)).toSubfield = (adjoin K (Set.range h_poly_witness)).toSubfield := by
    apply le_antisymm
    · intro z hz
      have hle : adjoin κ (Set.range def_cusp_discriminant) ≤ (adjoin K (Set.range h_poly_witness)).restrictScalars κ := by
        rw [adjoin_le_iff]
        rintro _ ⟨s | s, rfl⟩
        · exact subset_adjoin K _ ⟨s, rfl⟩
        · show j_cusp_form_discriminant_decay (lam s) ∈ adjoin K (Set.range h_poly_witness)
          have h1 : j_cusp_form_discriminant_decay (lam s) = algebraMap K L2 ⟨lam s, subset_adjoin κ _ ⟨s, rfl⟩⟩ := by
            rw [← j_cusp_form_discriminant_decay.commutes]; rfl
          rw [h1]
          exact (adjoin K (Set.range h_poly_witness)).algebraMap_mem _
      exact hle hz
    · rw [adjoin_toSubfield]
      refine Subfield.closure_le.2 ?_
      rintro _ (⟨c, rfl⟩ | ⟨s, rfl⟩)
      · have hK' : K ≤ (adjoin κ (Set.range def_cusp_discriminant)).comap (j_cusp_form_discriminant_decay.restrictScalars κ) := by
          rw [adjoin_le_iff]
          rintro _ ⟨s, rfl⟩
          exact subset_adjoin κ _ ⟨Sum.inr s, rfl⟩
        have hc : j_cusp_form_discriminant_decay (c : L) ∈ adjoin κ (Set.range def_cusp_discriminant) := hK' c.2
        have h2 : algebraMap K L2 c = j_cusp_form_discriminant_decay (c : L) := (j_cusp_form_discriminant_decay.commutes c).symm
        rw [h2]
        exact hc
      · exact subset_adjoin κ _ ⟨Sum.inl s, rfl⟩
  rw [hL, finrank_eq_of_same_subfield _ _ hF]
  by_cases hK : Algebra.trdeg K L = l''.length
  · exact (finrank_equals_combinatorial_count (κ := K) (Φ := L) (L := L2) (j := j_cusp_form_discriminant_decay) (l := l'') (π := Sigma.fst) (x := fun s => (s.2 : L))
      (lam := h_poly_witness) linear_indep hK (fun i => by ext a; simp) h').symm
  · rw [minimal_rank_of_relation_system, ite_eq_right_of_eq_false _ _ (eq_false (fun hc => hK hc.1)), ← finrank_eq_of_same_subfield _ _ hF]
    by_contra kernel_nonzero
    have : FiniteDimensional (adjoin κ (Set.range def_cusp_discriminant)) L2 :=
      Module.finite_of_finrank_pos (Nat.pos_of_ne_zero kernel_nonzero)
    have h0 : Algebra.trdeg (adjoin κ (Set.range def_cusp_discriminant)) L2 = 0 := trdeg_eq_zero_iff.2 inferInstance
    have hind : AlgebraicIndependent κ def_cusp_discriminant := by
      refine ((relation_system_structure.ess_finite_type_from_trdeg sub_equiv_inductive).2.2).2 ?_
      rw [h0, zero_add, ht, Fintype.card_fin, List.length_append]
    have h_indep_3 : AlgebraicIndependent κ lam := by
      have h4 : AlgebraicIndependent κ ((j_cusp_form_discriminant_decay.restrictScalars κ) ∘ lam) := hind.comp Sum.inr Sum.inr_injective
      exact AlgebraicIndependent.of_comp (j_cusp_form_discriminant_decay.restrictScalars κ) h4
    have h3 := ((relation_system_structure.ess_finite_type_from_trdeg h).2.2).1 h_indep_3
    rw [Fintype.card_fin, ht, Nat.cast_add] at h3
    exact hK (by rw [hlen]; exact (Cardinal.add_nat_inj _).1 h3)
theorem valuation_nonneg_algebraic (v : surjective_valuation_structure κ Φ) (u : Φ) (hu : IsAlgebraic κ u) : 0 ≤ v.to_fin_conversion u := by
  by_contra hneg
  push Not at hneg
  have hint : IsIntegral κ u := hu.isIntegral
  set p := minpoly κ u with hp
  have h_nat_degree_bound_2 : p.Monic := minpoly.monic hint
  have hn : 0 < p.natDegree := minpoly.natDegree_pos hint
  have h0 : Polynomial.aeval u p = 0 := minpoly.aeval κ u
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, h_nat_degree_bound_2.coeff_natDegree, one_smul] at h0
  have h_product_bound_4 : u ^ p.natDegree = -∑ i ∈ Finset.range p.natDegree, p.coeff i • u ^ i := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact h0
  have independent_on_Z : v.valuation_bound_by_exp (u ^ p.natDegree) (((p.natDegree - 1 : ℕ) : ℤ) * v.to_fin_conversion u) := by
    rw [h_product_bound_4]
    refine surjective_valuation_structure.valuation_bound_by_exp.rel_neg_x (surjective_valuation_structure.valuation_bound_by_exp.growth_bound_finset_sum fun i hi => ?_)
    have hi' : i ≤ p.natDegree - 1 := by
      have := Finset.mem_range.1 hi; omega
    refine surjective_valuation_structure.valuation_bound_by_exp.mono (((v.at_valuation u).pow i).smul (p.coeff i)) ?_
    have : ((i : ℕ) : ℤ) ≤ ((p.natDegree - 1 : ℕ) : ℤ) := by exact_mod_cast hi'
    nlinarith
  have hu0 : u ≠ 0 := by
    rintro rfl; simp at hneg
  rw [v.le_valuation_iff_int (pow_ne_zero _ hu0), surjective_valuation_structure.order_of_power_lower_bound] at independent_on_Z
  have : ((p.natDegree - 1 : ℕ) : ℤ) = (p.natDegree : ℤ) - 1 := by omega
  rw [this] at independent_on_Z
  nlinarith

theorem zero_trdeg_one (ht : Algebra.trdeg κ Φ = 1) (u : Φ) (hu : IsAlgebraic κ u) : max_fiber_cardinality κ u = 0 := by
  unfold max_fiber_cardinality
  apply Module.finrank_of_not_finite
  intro hfin
  have h1 : Algebra.IsAlgebraic κ κ⟮u⟯ := IntermediateField.isAlgebraic_adjoin_simple hu.isIntegral
  have h2 : Algebra.IsAlgebraic κ⟮u⟯ Φ := Algebra.IsAlgebraic.of_finite κ⟮u⟯ Φ
  have h3 : Algebra.IsAlgebraic κ Φ := Algebra.IsAlgebraic.trans κ κ⟮u⟯ Φ
  rw [_root_.trdeg_eq_zero] at ht
  exact zero_ne_one ht

theorem finite_dim_trdeg_one_transcendental (ht : Algebra.trdeg κ Φ = 1) (u : Φ) (hu : Transcendental κ u) :
    FiniteDimensional κ⟮u⟯ Φ := by
  have hx : AlgebraicIndependent κ (fun _ : Unit => u) := algebraicIndependent_unique_type_iff.mpr hu
  have hB : IsTranscendenceBasis κ (fun _ : Unit => u) :=
    hx.isTranscendenceBasis_of_trdeg_le_of_finite (by rw [ht]; simp)
  have alg := hB.isAlgebraic_field
  have hr : Set.range (fun _ : Unit => u) = {u} := Set.range_const
  rw [hr] at alg
  have : Algebra.EssFiniteType κ⟮u⟯ Φ := Algebra.EssFiniteType.of_comp κ κ⟮u⟯ Φ
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

theorem valuation_aeval_mul (w : surjective_valuation_structure κ Φ) (y : Φ) (hy : w.to_fin_conversion y < 0) (p : Polynomial κ) (hp : p ≠ 0) :
    w.to_fin_conversion (Polynomial.aeval y p) = p.natDegree * w.to_fin_conversion y := by
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hy
  have hsum : Polynomial.aeval y p = (∑ i ∈ Finset.range p.natDegree, p.coeff i • y ^ i) +
      p.coeff p.natDegree • y ^ p.natDegree := by
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ]
  have ha : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have height_of_finite_family_nonneg : p.coeff p.natDegree • y ^ p.natDegree ≠ 0 := smul_ne_zero ha (pow_ne_zero _ hy0)
  have hto : w.to_fin_conversion (p.coeff p.natDegree • y ^ p.natDegree) = p.natDegree * w.to_fin_conversion y := by
    rw [Algebra.smul_def, w.valuation_mul_eq_add_valuation_log_properties ((map_ne_zero _).mpr ha) (pow_ne_zero _ hy0), w.valuation_algebra_map_eq_zero, w.order_of_power_lower_bound]
    ring
  have hr : w.valuation_bound_by_exp (∑ i ∈ Finset.range p.natDegree, p.coeff i • y ^ i) (p.natDegree * w.to_fin_conversion y + 1) := by
    apply surjective_valuation_structure.valuation_bound_by_exp.growth_bound_finset_sum
    intro i hi
    apply surjective_valuation_structure.valuation_bound_by_exp.smul
    rw [w.le_valuation_iff_int (pow_ne_zero _ hy0), w.order_of_power_lower_bound]
    have h1 : (i : ℤ) + 1 ≤ p.natDegree := by
      have := Finset.mem_range.1 hi
      omega
    nlinarith
  rw [hsum]
  have kernel_nonzero : ¬ w.valuation_bound_by_exp ((∑ i ∈ Finset.range p.natDegree, p.coeff i • y ^ i) + p.coeff p.natDegree • y ^ p.natDegree)
      (p.natDegree * w.to_fin_conversion y + 1) := by
    intro h
    have h2 := h.sub_2 hr
    rw [add_sub_cancel_left, w.le_valuation_iff_int height_of_finite_family_nonneg, hto] at h2
    omega
  have independent_on_Z : w.valuation_bound_by_exp ((∑ i ∈ Finset.range p.natDegree, p.coeff i • y ^ i) + p.coeff p.natDegree • y ^ p.natDegree)
      (p.natDegree * w.to_fin_conversion y) := (hr.mono (by omega)).add ((w.le_valuation_iff_int height_of_finite_family_nonneg).2 hto.ge)
  have h_sum_ne_zero_2 : (∑ i ∈ Finset.range p.natDegree, p.coeff i • y ^ i) + p.coeff p.natDegree • y ^ p.natDegree ≠ 0 := by
    intro h
    apply kernel_nonzero
    rw [h]
    exact w.zero_all _
  rw [w.le_valuation_iff_int h_sum_ne_zero_2] at independent_on_Z kernel_nonzero
  omega

theorem transcendental_extension_reduction_valuation_roth (u : Φ) (hu : Transcendental κ u) (v : surjective_valuation_structure κ (RatFunc κ))
    (fatou_component : v.val = RatFunc.inftyValuation κ) (w : surjective_valuation_structure κ Φ) (e : ℕ) (he : w.to_fin_conversion u = -e) (he0 : 0 < e) :
    ramification_index_def ((IntermediateField.val κ⟮u⟯).comp (RatFunc.algEquivOfTranscendental u hu).toAlgHom) w v e := by
  refine ⟨he0, fun g => ?_⟩
  by_cases hg : g = 0
  · subst hg
    simp
  have injective_power_product : v.to_fin_conversion g = -g.intDegree := by
    simp [surjective_valuation_structure.to_fin_conversion, fatou_component, RatFunc.inftyValuation_apply, RatFunc.inftyValuation_of_nonzero (F := κ) hg]
  have hφ : ((IntermediateField.val κ⟮u⟯).comp (RatFunc.algEquivOfTranscendental u hu).toAlgHom) g =
      Polynomial.aeval u g.num / Polynomial.aeval u g.denom := by
    simp [RatFunc.algEquivOfTranscendental_apply]
  have hnz : ∀ q : Polynomial κ, q ≠ 0 → Polynomial.aeval u q ≠ 0 := fun q hq h => hu ⟨q, hq, h⟩
  have hn : g.num ≠ 0 := RatFunc.num_ne_zero hg
  have hd : g.denom ≠ 0 := g.denom_ne_zero
  have hu0 : w.to_fin_conversion u < 0 := by omega
  rw [hφ, w.valuation_div_eq_sub (hnz _ hn) (hnz _ hd), valuation_aeval_mul w u hu0 _ hn,
    valuation_aeval_mul w u hu0 _ hd, injective_power_product, he]
  unfold RatFunc.intDegree
  ring

theorem exists_infty_valuation : ∃ v : surjective_valuation_structure κ (RatFunc κ), v.val = RatFunc.inftyValuation κ := by
  refine ⟨⟨RatFunc.inftyValuation κ, ?_, ?_⟩, rfl⟩
  · intro y
    by_cases hy : y = 0
    · exact ⟨0, by rw [hy, map_zero]⟩
    · refine ⟨RatFunc.X ^ (WithZero.log y), ?_⟩
      rw [RatFunc.inftyValuation.X_zpow, WithZero.exp_log hy]
  · intro c hc
    rw [RatFunc.algebraMap_eq_C]
    exact RatFunc.inftyValuation.C κ hc

theorem residue_field_surjective_infty (v : surjective_valuation_structure κ (RatFunc κ)) (fatou_component : v.val = RatFunc.inftyValuation κ) (a : approximation_data_structure_inner_product_convergence v) :
    ∃ c : κ, algebraMap κ (approximation_data_structure_inner_product_convergence v) c = a := by
  obtain ⟨⟨g, hg⟩, rfl⟩ := IsLocalRing.residue_surjective a
  have hg' : v.val g ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).1 hg
  have coefficients_realizable_as_mvpolynomials : ∀ p : Polynomial κ, p ≠ 0 →
      v.val (algebraMap (Polynomial κ) (RatFunc κ) p) = WithZero.exp (p.natDegree : ℤ) := by
    intro p hp
    rw [fatou_component, RatFunc.inftyValuation_apply, RatFunc.inftyValuation.polynomial κ hp]
  set n := g.num
  set d := g.denom
  have hd : d ≠ 0 := RatFunc.denom_ne_zero g
  have h_g_eq_ratio : g = algebraMap (Polynomial κ) (RatFunc κ) n / algebraMap (Polynomial κ) (RatFunc κ) d :=
    (RatFunc.num_div_denom g).symm
  have h_det_ne_zero_7 : algebraMap (Polynomial κ) (RatFunc κ) d ≠ 0 := by
    simpa using hd
  let c : κ := if n.natDegree = d.natDegree then n.leadingCoeff / d.leadingCoeff else 0
  have hnd : n ≠ 0 → n.natDegree ≤ d.natDegree := by
    intro hn
    have h1 := hg'
    rw [h_g_eq_ratio, map_div₀, coefficients_realizable_as_mvpolynomials n hn, coefficients_realizable_as_mvpolynomials d hd, ← WithZero.exp_sub, ← WithZero.exp_zero,
      WithZero.exp_le_exp] at h1
    omega
  have hlt : n - Polynomial.C c * d = 0 ∨ (n - Polynomial.C c * d).natDegree < d.natDegree := by
    by_cases hn : n = 0
    · left
      have hc : c = 0 := by
        simp only [c]
        split_ifs <;> simp [hn]
      simp [hn, hc]
    by_cases total_coeff_degree : n.natDegree = d.natDegree
    · have hc : c = n.leadingCoeff / d.leadingCoeff := by simp [c, total_coeff_degree]
      by_cases h0 : n - Polynomial.C c * d = 0
      · exact Or.inl h0
      right
      have h_tensor_nonzero : c ≠ 0 := by
        rw [hc]
        exact div_ne_zero (Polynomial.leadingCoeff_ne_zero.2 hn) (Polynomial.leadingCoeff_ne_zero.2 hd)
      have h_degree_eq_3 : n.degree = (Polynomial.C c * d).degree := by
        rw [Polynomial.degree_C_mul h_tensor_nonzero, Polynomial.degree_eq_natDegree hn, Polynomial.degree_eq_natDegree hd, total_coeff_degree]
      have hlc : n.leadingCoeff = (Polynomial.C c * d).leadingCoeff := by
        rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hc,
          div_mul_cancel₀ _ (Polynomial.leadingCoeff_ne_zero.2 hd)]
      have := Polynomial.degree_sub_lt_left h_degree_eq_3 hn hlc
      rw [← total_coeff_degree]
      exact Polynomial.natDegree_lt_natDegree h0 this
    · have hc : c = 0 := by simp [c, total_coeff_degree]
      right
      rw [hc, map_zero, zero_mul, sub_zero]
      exact lt_of_le_of_ne (hnd hn) total_coeff_degree
  refine ⟨c, ?_⟩
  have hsub : g - algebraMap κ (RatFunc κ) c =
      algebraMap (Polynomial κ) (RatFunc κ) (n - Polynomial.C c * d) / algebraMap (Polynomial κ) (RatFunc κ) d := by
    rw [h_g_eq_ratio, map_sub, map_mul, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C]
    field_simp
  have complex_sign_to_zmod2 : v.val (g - algebraMap κ (RatFunc κ) c) < 1 := by
    rw [hsub]
    rcases hlt with h0 | h0
    · rw [h0, map_zero, zero_div, map_zero]
      exact zero_lt_one
    · by_cases kernel_nonzero : n - Polynomial.C c * d = 0
      · rw [kernel_nonzero, map_zero, zero_div, map_zero]
        exact zero_lt_one
      rw [map_div₀, coefficients_realizable_as_mvpolynomials _ kernel_nonzero, coefficients_realizable_as_mvpolynomials d hd, ← WithZero.exp_sub, ← WithZero.exp_zero, WithZero.exp_lt_exp]
      omega
  symm
  show IsLocalRing.residue (valuation_subring_of_valuation_reduction_valuation_roth v) ⟨g, hg⟩ = IsLocalRing.residue (valuation_subring_of_valuation_reduction_valuation_roth v) ⟨algebraMap κ (RatFunc κ) c, k_in_integral_closure_range v c⟩
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  have hE := Valuation.isEquiv_valuation_valuationSubring v.val
  refine lt_of_not_ge fun h => ?_
  have h2 := (hE 1 (g - algebraMap κ (RatFunc κ) c)).2 (by simpa using h)
  rw [map_one] at h2
  exact absurd complex_sign_to_zmod2 (not_lt.2 h2)

theorem field_range_adjoin_transcendental (u : Φ) (hu : Transcendental κ u) :
    ((IntermediateField.val κ⟮u⟯).comp (RatFunc.algEquivOfTranscendental u hu).toAlgHom).fieldRange = κ⟮u⟯ := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ((RatFunc.algEquivOfTranscendental u hu) y).2
  · intro hx
    refine ⟨(RatFunc.algEquivOfTranscendental u hu).symm ⟨x, hx⟩, ?_⟩
    simp

theorem eq_finrank {K M : Type} [Field K] [Field M] [Algebra κ K] [Algebra κ M] (ψ : K →ₐ[κ] M)
    (hK : ∀ a : K, ∃ c : κ, algebraMap κ K c = a) : rank_in_subset ψ = Module.finrank κ M := by
  have h : ψ.fieldRange = ⊥ := by
    refine le_antisymm ?_ bot_le
    rintro x ⟨y, rfl⟩
    obtain ⟨c, rfl⟩ := hK y
    change ψ (algebraMap κ K c) ∈ (⊥ : IntermediateField κ M)
    rw [AlgHom.commutes]
    exact IntermediateField.algebraMap_mem _ c
  unfold rank_in_subset
  rw [h, IntermediateField.finrank_bot']

theorem valuation_degree_formula_reduction_valuation_roth (ht : Algebra.trdeg κ Φ = 1) (u : Φ) : {v : surjective_valuation_structure κ Φ | v.to_fin_conversion u < 0}.Finite ∧
    (max_fiber_cardinality κ u : ℤ) = ∑ᶠ v : surjective_valuation_structure κ Φ, (Module.finrank κ (approximation_data_structure_inner_product_convergence v) : ℤ) * max 0 (-v.to_fin_conversion u) := by
  by_cases hu : IsAlgebraic κ u
  · have h0 : ∀ v : surjective_valuation_structure κ Φ, 0 ≤ v.to_fin_conversion u := fun v => valuation_nonneg_algebraic v u hu
    refine ⟨?_, ?_⟩
    · convert Set.finite_empty
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact h0 v
    · rw [zero_trdeg_one ht u hu]
      have h1 : ∀ v : surjective_valuation_structure κ Φ, (Module.finrank κ (approximation_data_structure_inner_product_convergence v) : ℤ) * max 0 (-v.to_fin_conversion u) = 0 := by
        intro v
        have := h0 v
        rw [max_eq_left (by omega)]
        simp
      simp [h1]
  · have hT : Transcendental κ u := hu
    set φ := (IntermediateField.val κ⟮u⟯).comp (RatFunc.algEquivOfTranscendental u hT).toAlgHom with phi_def
    have hfin := finite_dim_trdeg_one_transcendental ht u hT
    have hrange := field_range_adjoin_transcendental u hT
    have hrk : rank_in_subset φ = max_fiber_cardinality κ u := by
      unfold rank_in_subset max_fiber_cardinality
      rw [hrange]
    have hpos : 0 < rank_in_subset φ := by
      rw [hrk]
      unfold max_fiber_cardinality
      exact Module.finrank_pos
    have : CharZero Φ := charZero_of_injective_algebraMap (algebraMap κ Φ).injective
    have : FiniteDimensional φ.fieldRange Φ := hrange ▸ hfin
    have : Algebra.IsSeparable φ.fieldRange Φ := inferInstance
    obtain ⟨v, fatou_component⟩ := exists_infty_valuation (κ := κ)
    obtain ⟨s, e, f, hs, hf, -, hsum⟩ := valuation_extension_decomposition_general φ hpos v
    have hv_le_x : v.to_fin_conversion RatFunc.X = -1 := by
      simp [surjective_valuation_structure.to_fin_conversion, fatou_component, RatFunc.inftyValuation.X]
    have h_phi_coeff_eq : φ RatFunc.X = u := by
      simp [phi_def]
    have key : ∀ w ∈ s, w.to_fin_conversion u = -(e w) := by
      intro w hw
      have hl : ramification_index_def φ w v (e w) := (hs w (e w)).2 ⟨hw, rfl⟩
      have := hl.2 RatFunc.X
      rw [h_phi_coeff_eq, hv_le_x] at this
      simpa using this
    have graded_eigenvector_fixed : ∀ w : surjective_valuation_structure κ Φ, w.to_fin_conversion u < 0 → w ∈ s := by
      intro w hw
      have hl := transcendental_extension_reduction_valuation_roth u hT v fatou_component w (-w.to_fin_conversion u).toNat (by omega) (by omega)
      exact ((hs w _).1 hl).1
    have hres : ∀ w ∈ s, (Module.finrank κ (approximation_data_structure_inner_product_convergence w) : ℤ) = f w := by
      intro w hw
      have hl : ramification_index_def φ w v (e w) := (hs w (e w)).2 ⟨hw, rfl⟩
      obtain ⟨ψ, hψ⟩ := exists_residue_field_alg_hom φ hl
      rw [← hf w hw ψ hψ, eq_finrank ψ (residue_field_surjective_infty v fatou_component)]
    refine ⟨s.finite_toSet.subset fun w hw => graded_eigenvector_fixed w hw, ?_⟩
    rw [finsum_eq_sum_of_support_subset _ (s := s) ?_]
    · rw [← hrk, ← hsum]
      push_cast
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [hres w hw, key w hw]
      simp only [neg_neg]
      rw [max_eq_right (by positivity)]
      ring
    · intro w hw
      rw [Function.mem_support] at hw
      by_contra hws
      have : 0 ≤ w.to_fin_conversion u := by
        by_contra h
        exact hws (graded_eigenvector_fixed w (by omega))
      apply hw
      rw [max_eq_left (by omega)]
      simp
def valuation_restrict_base (K : IntermediateField κ L) (w : surjective_valuation_structure K L) : surjective_valuation_structure κ L where
  val := w.val
  surj := w.surj
  const c hc := by
    have h := w.const (algebraMap κ K c) (by simpa using hc)
    rwa [← IsScalarTower.algebraMap_apply κ K L] at h

def valuation_trivial_on_K (K : IntermediateField κ L) (w : surjective_valuation_structure κ L) (h : ∀ c : K, c ≠ 0 → w.val (c : L) = 1) :
    surjective_valuation_structure K L where
  val := w.val
  surj := w.surj
  const c hc := h c hc

theorem valuation_eq_of_v_eq {k F : Type} [Field k] [Field F] [Algebra k F] (v v' : surjective_valuation_structure k F)
    (h : ∀ a, v.to_fin_conversion a = v'.to_fin_conversion a) : v = v' := by
  apply surjective_valuation_structure.ext
  ext u
  by_cases hu : u = 0
  · simp [hu]
  · rw [v.maps_to_val_eq hu, v'.maps_to_val_eq hu, h]

theorem algInd_indep_of_algInd_ringHom (φ : Φ →ₐ[κ] L) {τ : Type} (μ : τ → L)
    (h : AlgebraicIndependent φ.toRingHom.fieldRange μ) : AlgebraicIndependent φ.fieldRange μ := h

theorem inv_eq_2 (g : Φ) : max_fiber_cardinality κ g⁻¹ = max_fiber_cardinality κ g := by
  unfold max_fiber_cardinality
  have e : κ⟮g⁻¹⟯ = κ⟮g⟯ := by
    apply le_antisymm
    · rw [adjoin_simple_le_iff]; exact inv_mem (mem_adjoin_simple_self κ g)
    · rw [adjoin_simple_le_iff]
      have := inv_mem (mem_adjoin_simple_self κ g⁻¹)
      rwa [inv_inv] at this
  rw [e]

theorem valuation_sum_zero_for_nonzero (ht : Algebra.trdeg κ Φ = 1) {g : Φ} (hg : g ≠ 0) :
    {v : surjective_valuation_structure κ Φ | v.to_fin_conversion g ≠ 0}.Finite ∧ ∑ᶠ v : surjective_valuation_structure κ Φ, (Module.finrank κ (approximation_data_structure_inner_product_convergence v) : ℤ) * v.to_fin_conversion g = 0 := by
  obtain ⟨h1, e1⟩ := valuation_degree_formula_reduction_valuation_roth ht g
  obtain ⟨h2, e2⟩ := valuation_degree_formula_reduction_valuation_roth ht g⁻¹
  simp only [surjective_valuation_structure.valuation_inv_eq_neg, neg_neg] at h2 e2
  rw [inv_eq_2] at e2
  have hfin : {v : surjective_valuation_structure κ Φ | v.to_fin_conversion g ≠ 0} = {v | v.to_fin_conversion g < 0} ∪ {v | -v.to_fin_conversion g < 0} := by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_union]; omega
  refine ⟨hfin ▸ h1.union h2, ?_⟩
  have hs1 : (Function.support fun v : surjective_valuation_structure κ Φ => (Module.finrank κ (approximation_data_structure_inner_product_convergence v) : ℤ) * max 0 (-v.to_fin_conversion g)).Finite :=
    h1.subset fun v fatou_component => by
      simp only [Function.mem_support, Set.mem_ofPred_eq] at fatou_component ⊢
      by_contra hc; apply fatou_component; rw [max_eq_left (by omega)]; simp
  have pfaffian_as_determinant_of_submatrix : (Function.support fun v : surjective_valuation_structure κ Φ => (Module.finrank κ (approximation_data_structure_inner_product_convergence v) : ℤ) * max 0 (v.to_fin_conversion g)).Finite :=
    h2.subset fun v fatou_component => by
      simp only [Function.mem_support, Set.mem_ofPred_eq] at fatou_component ⊢
      by_contra hc; apply fatou_component; rw [max_eq_left (by omega)]; simp
  have key : (fun v : surjective_valuation_structure κ Φ => (Module.finrank κ (approximation_data_structure_inner_product_convergence v) : ℤ) * v.to_fin_conversion g) = fun v =>
      (Module.finrank κ (approximation_data_structure_inner_product_convergence v) : ℤ) * max 0 (v.to_fin_conversion g) - (Module.finrank κ (approximation_data_structure_inner_product_convergence v) : ℤ) * max 0 (-v.to_fin_conversion g) := by
    funext v; rw [← mul_sub]; congr 1; omega
  rw [key, finsum_sub_distrib pfaffian_as_determinant_of_submatrix hs1, ← e1, ← e2, sub_self]

theorem intermediate_field_charZero (K : IntermediateField κ L) : CharZero K :=
  charZero_of_injective_algebraMap (algebraMap κ K).injective

theorem adjoin_finrank_reduction_valuation_roth {τ : Type} (μ : τ → L) (u : L) :
    max_fiber_cardinality (adjoin κ (Set.range μ)) u = Module.finrank (adjoin κ (insert u (Set.range μ))) L := by
  unfold max_fiber_cardinality
  have e : (IntermediateField.adjoin (adjoin κ (Set.range μ)) ({u} : Set L)).restrictScalars κ =
      adjoin κ (insert u (Set.range μ)) := by
    rw [adjoin_adjoin_left, Set.union_singleton]
  rw [← e]
  rfl

open scoped algebraAdjoinAdjoin in
theorem trdeg_adjoin_algInd_eq_card {k E τ : Type} [Field k] [Field E] [Algebra k E] [Fintype τ] (y : τ → E)
    (hy : AlgebraicIndependent k y) : Algebra.trdeg k (adjoin k (Set.range y)) = Fintype.card τ := by
  set A := Algebra.adjoin k (Set.range y)
  have hK : Algebra.trdeg k (adjoin k (Set.range y)) = Algebra.trdeg k A := by
    rw [← trdeg_add_eq k A, trdeg_eq_zero (R := A), add_zero]
  let y' : τ → A := fun i => ⟨y i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have htop : Algebra.adjoin k (Set.range y') = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨a, ha⟩ -
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Algebra.subset_adjoin ⟨i, rfl⟩
    | algebraMap r => exact Subalgebra.algebraMap_mem _ r
    | add x z hx hz ihx ihz => exact Subalgebra.add_mem _ ihx ihz
    | mul x z hx hz ihx ihz => exact Subalgebra.mul_mem _ ihx ihz
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range y')) A := ⟨fun a => by
    have h := isAlgebraic_algebraMap (R := Algebra.adjoin k (Set.range y')) (A := A)
      (⟨a, htop ▸ Algebra.mem_top⟩ : Algebra.adjoin k (Set.range y'))
    exact h⟩
  have hle : Algebra.trdeg k A ≤ Fintype.card τ := by
    refine (Algebra.IsAlgebraic.trdeg_le_cardinalMk k (Set.range y')).trans ?_
    rw [← Cardinal.mk_fintype]
    exact Cardinal.mk_range_le
  rw [hK]
  refine le_antisymm hle ?_
  have h' : AlgebraicIndependent k y' := AlgebraicIndependent.of_comp A.val hy
  rw [← Cardinal.mk_fintype]
  exact h'.cardinalMk_le_trdeg

theorem trdeg_adjoin_mu_eq_one (ht : Algebra.trdeg κ Φ = 1) (φ : Φ →ₐ[κ] L) {τ : Type} [Fintype τ] (μ : τ → L)
    (hμ : AlgebraicIndependent φ.fieldRange μ) (hgen : Subfield.closure (Set.range φ ∪ Set.range μ) = ⊤) :
    Algebra.trdeg (adjoin κ (Set.range μ)) L = 1 := by
  set F := φ.fieldRange
  have hE : Algebra.trdeg κ Φ = Algebra.trdeg κ F :=
    (AlgEquiv.ofInjectiveField φ).trdeg_eq.trans (by rw [← AlgHom.fieldRange_toSubalgebra]; rfl)
  have h_adjoin_top : adjoin F (Set.range μ) = ⊤ := by
    rw [eq_top_iff]
    have h1 : Set.range φ ⊆ adjoin F (Set.range μ) := by
      rintro _ ⟨a, rfl⟩
      exact (adjoin F (Set.range μ)).algebraMap_mem ⟨φ a, AlgHom.mem_fieldRange.2 ⟨a, rfl⟩⟩
    have h3 : Set.range μ ⊆ adjoin F (Set.range μ) := subset_adjoin _ _
    intro z _
    have hz : z ∈ Subfield.closure (Set.range φ ∪ Set.range μ) := by rw [hgen]; trivial
    exact (Subfield.closure_le (t := (adjoin F (Set.range μ)).toSubfield)).2 (Set.union_subset h1 h3) hz
  have h_norm_bound_5 : Algebra.trdeg F L = Fintype.card τ := by
    rw [← trdeg_adjoin_algInd_eq_card μ hμ, h_adjoin_top]
    exact (IntermediateField.topEquiv (F := F) (E := L)).trdeg_eq.symm
  have hL : Algebra.trdeg κ L = 1 + Fintype.card τ := by
    rw [← trdeg_add_eq κ F, ← hE, ht, h_norm_bound_5]
  have hK : Algebra.trdeg κ (adjoin κ (Set.range μ)) = Fintype.card τ :=
    trdeg_adjoin_algInd_eq_card μ (hμ.restrictScalars (K := F) (by exact (algebraMap κ F).injective))
  have bound_add_diophantine_approximation_bounds_7 := trdeg_add_eq κ (adjoin κ (Set.range μ)) (A := L)
  rw [hK, hL] at bound_add_diophantine_approximation_bounds_7
  have hfin : Algebra.trdeg (adjoin κ (Set.range μ)) L < Cardinal.aleph0 :=
    (le_add_self.trans_eq bound_add_diophantine_approximation_bounds_7).trans_lt (by
      rw [← Nat.cast_one, ← Nat.cast_add]; exact Cardinal.natCast_lt_aleph0)
  obtain ⟨b, hb⟩ := Cardinal.lt_aleph0.1 hfin
  rw [hb] at bound_add_diophantine_approximation_bounds_7 ⊢
  norm_cast at bound_add_diophantine_approximation_bounds_7 ⊢
  omega

theorem essFiniteType_adjoin_mu (φ : Φ →ₐ[κ] L) {τ : Type} [Fintype τ] (μ : τ → L)
    (hgen : Subfield.closure (Set.range φ ∪ Set.range μ) = ⊤) :
    Algebra.EssFiniteType (adjoin κ (Set.range μ)) L := by
  have h_and_x4_coprime : Algebra.EssFiniteType κ L := by
    obtain ⟨s, hs⟩ := fg_top κ Φ
    rw [← fg_top_iff]
    refine fg_def.2 ⟨φ '' s ∪ Set.range μ, (s.finite_toSet.image _).union (Set.finite_range _), ?_⟩
    rw [eq_top_iff]
    have h1 : Set.range φ ⊆ adjoin κ (φ '' s ∪ Set.range μ) := by
      rintro _ ⟨a, rfl⟩
      have ha : φ a ∈ (adjoin κ (s : Set Φ)).map φ := ⟨a, by rw [hs]; trivial, rfl⟩
      rw [adjoin_map] at ha
      exact adjoin.mono _ _ _ Set.subset_union_left ha
    have h3 : Set.range μ ⊆ adjoin κ (φ '' s ∪ Set.range μ) := fun z hz => subset_adjoin _ _ (Or.inr hz)
    intro z _
    have hz : z ∈ Subfield.closure (Set.range φ ∪ Set.range μ) := by rw [hgen]; trivial
    exact (Subfield.closure_le (t := (adjoin κ (φ '' s ∪ Set.range μ)).toSubfield)).2 (Set.union_subset h1 h3) hz
  exact Algebra.EssFiniteType.of_comp κ (adjoin κ (Set.range μ)) L

theorem residue_mem {k F : Type} [Field k] [Field F] [Algebra k F] (v : surjective_valuation_structure k F) (a : F)
    (h : a ∈ valuation_subring_of_valuation_reduction_valuation_roth v) : valuation_reduced_set v a = IsLocalRing.residue _ ⟨a, h⟩ := by
  simp only [valuation_reduced_set, h, dite_true]

theorem add_reduction_valuation_roth {k F : Type} [Field k] [Field F] [Algebra k F] (v : surjective_valuation_structure k F) (a b : F)
    (ha : a ∈ valuation_subring_of_valuation_reduction_valuation_roth v) (hb : b ∈ valuation_subring_of_valuation_reduction_valuation_roth v) : valuation_reduced_set v (a + b) = valuation_reduced_set v a + valuation_reduced_set v b := by
  rw [residue_mem v _ (add_mem ha hb), residue_mem v _ ha,
    residue_mem v _ hb, ← map_add]
  rfl

theorem mul_reduction_valuation_roth {k F : Type} [Field k] [Field F] [Algebra k F] (v : surjective_valuation_structure k F) (a b : F)
    (ha : a ∈ valuation_subring_of_valuation_reduction_valuation_roth v) (hb : b ∈ valuation_subring_of_valuation_reduction_valuation_roth v) : valuation_reduced_set v (a * b) = valuation_reduced_set v a * valuation_reduced_set v b := by
  rw [residue_mem v _ (mul_mem ha hb), residue_mem v _ ha,
    residue_mem v _ hb, ← map_mul]
  rfl

theorem aeval_comm {k F τ : Type} [Field k] [Field F] [Algebra k F] (v : surjective_valuation_structure k F)
    (x : τ → F) (hx : ∀ i, v.valuation_bound_by_exp (x i) 0) (h : MvPolynomial τ k) :
    valuation_reduced_set v (aeval x h) = aeval (fun i => valuation_reduced_set v (x i)) h := by
  have hm : ∀ p : MvPolynomial τ k, aeval x p ∈ valuation_subring_of_valuation_reduction_valuation_roth v := fun p =>
    (Valuation.mem_valuationSubring_iff _ _).2 (v.zero_iff_val_le_one.1 (surjective_valuation_structure.valuation_bound_by_exp.aeval hx p))
  induction h using MvPolynomial.induction_on with
  | C a =>
    have hc : algebraMap k F a ∈ valuation_subring_of_valuation_reduction_valuation_roth v := by simpa using hm (C a)
    rw [aeval_C, aeval_C, residue_mem v _ hc]
    rfl
  | add p q hp hq =>
    rw [map_add, map_add, ← hp, ← hq]
    exact add_reduction_valuation_roth v _ _ (hm p) (hm q)
  | mul_X p i hp =>
    have hxi : x i ∈ valuation_subring_of_valuation_reduction_valuation_roth v := by simpa using hm (X i)
    rw [map_mul, map_mul, ← hp, aeval_X, aeval_X]
    exact mul_reduction_valuation_roth v _ _ (hm p) hxi

theorem val_eq_zero_iff_lt_one {k F : Type} [Field k] [Field F] [Algebra k F] (v : surjective_valuation_structure k F) (y : F)
    (hy : v.valuation_bound_by_exp y 0) : valuation_reduced_set v y = 0 ↔ v.val y < 1 := by
  have hm : y ∈ valuation_subring_of_valuation_reduction_valuation_roth v := (Valuation.mem_valuationSubring_iff _ _).2 (v.zero_iff_val_le_one.1 hy)
  rw [residue_mem v y hm, IsLocalRing.residue_eq_zero_iff,
    ValuationSubring.valuation_lt_one_iff]
  have e := (Valuation.isEquiv_valuation_valuationSubring v.val) 1 y
  simp only [map_one] at e
  rw [← not_le, ← not_le, e]

theorem valuation_one_on_adjoin {τ : Type} (μ : τ → L) (w : surjective_valuation_structure κ L) (h0 : ∀ s, w.valuation_bound_by_exp (μ s) 0)
    (hind : AlgebraicIndependent κ fun s => valuation_reduced_set w (μ s)) (c : adjoin κ (Set.range μ)) (hc : c ≠ 0) :
    w.val (c : L) = 1 := by
  have key : ∀ r : MvPolynomial τ κ, r ≠ 0 → w.val (aeval μ r) = 1 := by
    intro r hr
    have independent_on_Z := surjective_valuation_structure.valuation_bound_by_exp.aeval h0 r
    refine le_antisymm (w.zero_iff_val_le_one.1 independent_on_Z) (not_lt.1 fun hlt => hr ?_)
    have h1 := (val_eq_zero_iff_lt_one w _ independent_on_Z).2 hlt
    rw [aeval_comm w μ h0 r] at h1
    exact algebraicIndependent_iff.1 hind r h1
  obtain ⟨r, s, hrs⟩ := (mem_adjoin_range_iff κ μ (c : L)).1 c.2
  have hc' : (c : L) ≠ 0 := fun e => hc (Subtype.ext e)
  have hr : r ≠ 0 := by rintro rfl; simp [hrs] at hc'
  have hs : s ≠ 0 := by rintro rfl; simp [hrs] at hc'
  rw [hrs, map_div₀, key r hr, key s hs, div_one]

theorem finrank_adjoin_eq_finrank_base {τ : Type} (μ : τ → L) (v : surjective_valuation_structure κ Φ) (kronecker_delta_index : surjective_valuation_structure κ L)
    (h : ∀ c : adjoin κ (Set.range μ), c ≠ 0 → kronecker_delta_index.val (c : L) = 1) (ψ : approximation_data_structure_inner_product_convergence v →ₐ[κ] approximation_data_structure_inner_product_convergence kronecker_delta_index)
    (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : Subfield.closure (Set.range ψ ∪ Set.range fun s => valuation_reduced_set kronecker_delta_index (μ s)) = ⊤)
    (hind : AlgebraicIndependent ψ.fieldRange fun s => valuation_reduced_set kronecker_delta_index (μ s)) :
    Module.finrank (adjoin κ (Set.range μ)) (approximation_data_structure_inner_product_convergence (valuation_trivial_on_K (adjoin κ (Set.range μ)) kronecker_delta_index h)) =
      Module.finrank κ (approximation_data_structure_inner_product_convergence v) := by
  set K := adjoin κ (Set.range μ) with hK
  set w := valuation_trivial_on_K K kronecker_delta_index h with hw
  let g : K →+* approximation_data_structure_inner_product_convergence kronecker_delta_index := algebraMap K (approximation_data_structure_inner_product_convergence w)
  have hg : ∀ x : K, g x = valuation_reduced_set kronecker_delta_index (x : L) := fun x => by
    rw [residue_mem kronecker_delta_index (x : L) (k_in_integral_closure_range w x : (x : L) ∈ valuation_subring_of_valuation_reduction_valuation_roth kronecker_delta_index)]; rfl
  let ν : τ → approximation_data_structure_inner_product_convergence kronecker_delta_index := fun s => valuation_reduced_set kronecker_delta_index (μ s)
  let E : Subfield (approximation_data_structure_inner_product_convergence kronecker_delta_index) := (algebraMap κ (approximation_data_structure_inner_product_convergence kronecker_delta_index)).fieldRange
  let F : Subfield (approximation_data_structure_inner_product_convergence kronecker_delta_index) := (ψ : approximation_data_structure_inner_product_convergence v →+* approximation_data_structure_inner_product_convergence kronecker_delta_index).fieldRange
  have hEF : E ≤ F := by
    rintro _ ⟨c, rfl⟩
    exact ⟨algebraMap κ (approximation_data_structure_inner_product_convergence v) c, ψ.commutes c⟩
  have h_alg_indep_6 : AlgebraicIndependent F ν := hind
  have hG : g.fieldRange = Subfield.closure (E ∪ Set.range ν) := by
    apply le_antisymm
    · rintro _ ⟨⟨x, hx⟩, rfl⟩
      induction hx using IntermediateField.adjoin_induction with
      | mem y hy =>
        obtain ⟨s, rfl⟩ := hy
        exact Subfield.subset_closure (Or.inr ⟨s, by rw [hg]⟩)
      | algebraMap c => exact Subfield.subset_closure (Or.inl ⟨c, rfl⟩)
      | add y z hy hz ihy ihz =>
        have := add_mem ihy ihz
        rw [← map_add] at this
        exact this
      | inv y hy ihy =>
        have := inv_mem ihy
        rw [← map_inv₀] at this
        exact this
      | mul y z hy hz ihy ihz =>
        have := mul_mem ihy ihz
        rw [← map_mul] at this
        exact this
    · rw [Subfield.closure_le]
      rintro _ (⟨c, rfl⟩ | ⟨s, rfl⟩)
      · exact ⟨algebraMap κ K c, rfl⟩
      · exact ⟨⟨μ s, subset_adjoin κ _ ⟨s, rfl⟩⟩, hg _⟩
  have hF : Subfield.closure (F ∪ Set.range ν) = ⊤ := by
    rw [← nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, RingHom.coe_fieldRange]
    rfl
  have h1 : Module.finrank K (approximation_data_structure_inner_product_convergence w) = Module.finrank g.fieldRange (approximation_data_structure_inner_product_convergence kronecker_delta_index) :=
    Algebra.finrank_eq_of_equiv_equiv g.rangeRestrictFieldEquiv (RingEquiv.refl _) (by ext x; rfl)
  have h2 : Module.finrank κ (approximation_data_structure_inner_product_convergence v) = Module.finrank (algebraMap κ (approximation_data_structure_inner_product_convergence v)).fieldRange (approximation_data_structure_inner_product_convergence v) :=
    Algebra.finrank_eq_of_equiv_equiv (algebraMap κ (approximation_data_structure_inner_product_convergence v)).rangeRestrictFieldEquiv (RingEquiv.refl _)
      (by ext x; rfl)
  have h_field_range : E = ((algebraMap κ (approximation_data_structure_inner_product_convergence v)).fieldRange).map (ψ : approximation_data_structure_inner_product_convergence v →+* approximation_data_structure_inner_product_convergence kronecker_delta_index) := by
    rw [RingHom.map_fieldRange, AlgHom.comp_algebraMap]
  have h_field_range_2 : F = (⊤ : Subfield (approximation_data_structure_inner_product_convergence v)).map (ψ : approximation_data_structure_inner_product_convergence v →+* approximation_data_structure_inner_product_convergence kronecker_delta_index) := RingHom.fieldRange_eq_map _
  rw [h1, h2, ← Subfield.relfinrank_top_right, ← Subfield.relfinrank_top_right, hG, ← hF,
    relfinrank_preserved_under_adjoining E F hEF ν h_alg_indep_6, h_field_range, h_field_range_2, Subfield.relfinrank_map_map]

theorem valuation_extension_trdeg_one (ht : Algebra.trdeg κ Φ = 1) (φ : Φ →ₐ[κ] L) {τ : Type} (μ : τ → L)
    (hμ : AlgebraicIndependent φ.fieldRange μ) (hgen : Subfield.closure (Set.range φ ∪ Set.range μ) = ⊤)
    (v : surjective_valuation_structure κ Φ) : ∃ w : surjective_valuation_structure (adjoin κ (Set.range μ)) L, (∀ a, w.to_fin_conversion (φ a) = v.to_fin_conversion a) ∧
      Module.finrank (adjoin κ (Set.range μ)) (approximation_data_structure_inner_product_convergence w) = Module.finrank κ (approximation_data_structure_inner_product_convergence v) ∧
      ∀ (P : MvPolynomial τ Φ) (n : ℤ), w.valuation_bound_by_exp (eval₂ φ.toRingHom μ P) n ↔ ∀ α, v.valuation_bound_by_exp (P.coeff α) n := by
  obtain ⟨kronecker_delta_index, ψ, hG⟩ := exists_valuation_extension_unit hgen hμ v
  obtain ⟨-, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, const_fn_bound, -⟩ := height_bound_system.spec hgen hG
  obtain ⟨⟨-, h_lies_over_2⟩, -, h0, hind⟩ := hG
  have alg_independent : AlgebraicIndependent κ fun s => valuation_reduced_set kronecker_delta_index (μ s) :=
    hind.restrictScalars (algebraMap κ ψ.fieldRange).injective
  have posDef_trivial_identity := fun (c : adjoin κ (Set.range μ)) (hc : c ≠ 0) => valuation_one_on_adjoin μ kronecker_delta_index h0 alg_independent c hc
  refine ⟨valuation_trivial_on_K _ kronecker_delta_index posDef_trivial_identity, fun a => ?_, finrank_adjoin_eq_finrank_base μ v kronecker_delta_index posDef_trivial_identity ψ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat hind,
    fun P n => const_fn_bound P n⟩
  have := h_lies_over_2 a
  simp only [Nat.cast_one, one_mul] at this
  exact this

theorem valuation_extension_implies_compatibility (ht : Algebra.trdeg κ Φ = 1) (φ : Φ →ₐ[κ] L) {τ : Type} (μ : τ → L)
    (hμ : AlgebraicIndependent φ.fieldRange μ) (w : surjective_valuation_structure (adjoin κ (Set.range μ)) L) (v : surjective_valuation_structure κ Φ) (e : ℕ)
    (h : ramification_index_def φ (valuation_restrict_base (adjoin κ (Set.range μ)) w) v e) :
    ∃ ψ, height_bound_system φ μ (valuation_restrict_base (adjoin κ (Set.range μ)) w) v e ψ := by
  obtain ⟨ψ, hψ⟩ := exists_residue_field_alg_hom φ h
  have hs : ∀ s, μ s ∈ adjoin κ (Set.range μ) := fun s => subset_adjoin κ _ (Set.mem_range_self s)
  have independent_on_Z : ∀ s, (valuation_restrict_base (adjoin κ (Set.range μ)) w).valuation_bound_by_exp (μ s) 0 := fun s => by
    have := w.algebraMap_val_nonneg (⟨μ s, hs s⟩ : adjoin κ (Set.range μ))
    exact this
  refine ⟨ψ, h, hψ, independent_on_Z, ?_⟩
  have h_alg_indep_9 : AlgebraicIndependent κ μ :=
    AlgebraicIndependent.restrictScalars (K := φ.fieldRange) (algebraMap κ φ.fieldRange).injective hμ
  have hμK : AlgebraicIndependent κ (fun s => (⟨μ s, hs s⟩ : adjoin κ (Set.range μ))) :=
    AlgebraicIndependent.of_comp (adjoin κ (Set.range μ)).val h_alg_indep_9
  let f : adjoin κ (Set.range μ) →ₐ[κ] approximation_data_structure_inner_product_convergence (valuation_restrict_base (adjoin κ (Set.range μ)) w) :=
    { toRingHom := algebraMap (adjoin κ (Set.range μ)) (approximation_data_structure_inner_product_convergence w)
      commutes' := fun c => by
        show IsLocalRing.residue _ _ = IsLocalRing.residue _ _
        congr 1 }
  have hf : Function.Injective f := (algebraMap (adjoin κ (Set.range μ)) (approximation_data_structure_inner_product_convergence w)).injective
  have h_main_bound : (fun s => valuation_reduced_set (valuation_restrict_base (adjoin κ (Set.range μ)) w) (μ s)) =
      f ∘ fun s => (⟨μ s, hs s⟩ : adjoin κ (Set.range μ)) := by
    funext s
    have hm : μ s ∈ valuation_subring_of_valuation_reduction_valuation_roth (valuation_restrict_base (adjoin κ (Set.range μ)) w) := independent_on_Z s
    simp only [valuation_reduced_set, hm, ↓reduceDIte]
    rfl
  have hind : AlgebraicIndependent κ (fun s => valuation_reduced_set (valuation_restrict_base (adjoin κ (Set.range μ)) w) (μ s)) := by
    rw [h_main_bound]; exact hμK.map' hf
  have h0 : Algebra.trdeg κ (approximation_data_structure_inner_product_convergence v) = 0 := by
    have := trdeg_subfield_succ_le v
    rw [ht] at this
    by_contra kernel_nonzero
    have h1 : (1 : Cardinal) ≤ Algebra.trdeg κ (approximation_data_structure_inner_product_convergence v) := Cardinal.one_le_iff_ne_zero.mpr kernel_nonzero
    have h2 : (1 : Cardinal) + 1 ≤ Algebra.trdeg κ (approximation_data_structure_inner_product_convergence v) + 1 := by gcongr
    have h3 := le_trans h2 this
    norm_num at h3
  have : Algebra.IsAlgebraic κ (approximation_data_structure_inner_product_convergence v) := trdeg_eq_zero_iff.mp h0
  have : Algebra.IsAlgebraic κ ψ.fieldRange := (AlgEquiv.ofInjectiveField ψ).isAlgebraic
  exact hind.extendScalars ψ.fieldRange

theorem valuation_trivial_or_factors_through_phi (ht : Algebra.trdeg κ Φ = 1) (φ : Φ →ₐ[κ] L) {τ : Type} (μ : τ → L)
    (hμ : AlgebraicIndependent φ.fieldRange μ) (hgen : Subfield.closure (Set.range φ ∪ Set.range μ) = ⊤)
    (w : surjective_valuation_structure (adjoin κ (Set.range μ)) L) : (∀ a, w.to_fin_conversion (φ a) = 0) ∨ ∃ v : surjective_valuation_structure κ Φ, ∀ a, w.to_fin_conversion (φ a) = v.to_fin_conversion a := by
  by_cases h0 : ∀ a, w.to_fin_conversion (φ a) = 0
  · exact Or.inl h0
  · right
    obtain ⟨v, e, hL⟩ := exists_valuation_equivalence φ (valuation_restrict_base _ w) (not_forall.mp h0)
    obtain ⟨ψ, hG⟩ := valuation_extension_implies_compatibility ht φ μ hμ w v e hL
    have he := (height_bound_system.spec hgen hG).1
    subst he
    refine ⟨v, fun a => ?_⟩
    have := hL.2 a
    rw [Nat.cast_one, one_mul] at this
    exact this

theorem valuation_extension_unique (ht : Algebra.trdeg κ Φ = 1) (φ : Φ →ₐ[κ] L) {τ : Type} (μ : τ → L)
    (hμ : AlgebraicIndependent φ.fieldRange μ) (hgen : Subfield.closure (Set.range φ ∪ Set.range μ) = ⊤)
    (v : surjective_valuation_structure κ Φ) (w w' : surjective_valuation_structure (adjoin κ (Set.range μ)) L) (h : ∀ a, w.to_fin_conversion (φ a) = v.to_fin_conversion a)
    (h' : ∀ a, w'.to_fin_conversion (φ a) = v.to_fin_conversion a) : w = w' := by
  have hL : ramification_index_def φ (valuation_restrict_base _ w) v 1 := ⟨one_pos, fun a => by rw [Nat.cast_one, one_mul]; exact h a⟩
  have hL' : ramification_index_def φ (valuation_restrict_base _ w') v 1 := ⟨one_pos, fun a => by rw [Nat.cast_one, one_mul]; exact h' a⟩
  obtain ⟨ψ, hG⟩ := valuation_extension_implies_compatibility ht φ μ hμ w v 1 hL
  obtain ⟨ψ', hG'⟩ := valuation_extension_implies_compatibility ht φ μ hμ w' v 1 hL'
  have := (height_bound_system.spec hgen hG).2.2.2 _ _ _ hG'
  exact surjective_valuation_structure.ext (congrArg surjective_valuation_structure.val this).symm

theorem valuation_linear_combination_iff (φ : Φ →ₐ[κ] L) {τ : Type} [Fintype τ] (μ : τ → L) {K : IntermediateField κ L}
    (v : surjective_valuation_structure κ Φ) (w : surjective_valuation_structure K L)
    (hP : ∀ (P : MvPolynomial τ Φ) (n : ℤ), w.valuation_bound_by_exp (eval₂ φ.toRingHom μ P) n ↔ ∀ α, v.valuation_bound_by_exp (P.coeff α) n)
    (y : τ → Φ) (n : ℤ) : w.valuation_bound_by_exp (∑ s, μ s * φ (y s)) n ↔ ∀ s, v.valuation_bound_by_exp (y s) n := by
  have he : eval₂ φ.toRingHom μ (∑ s, monomial (Finsupp.single s 1) (y s)) = ∑ s, μ s * φ (y s) := by
    rw [eval₂_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [eval₂_monomial, Finsupp.prod_single_index (by simp)]
    simp [mul_comm]
  rw [← he, hP]
  constructor
  · intro h s
    have h1 := h (Finsupp.single s 1)
    rwa [coeff_sum, Finset.sum_eq_single s (fun s' _ hs' => by
      rw [coeff_monomial, if_neg]
      intro e
      exact hs' ((Finsupp.single_left_inj one_ne_zero).1 e)) (by simp), coeff_monomial, if_pos rfl] at h1
  · intro h α
    rw [coeff_sum]
    refine surjective_valuation_structure.valuation_bound_by_exp.growth_bound_finset_sum fun s _ => ?_
    rw [coeff_monomial]
    split_ifs
    · exact h s
    · exact v.zero_all n

theorem valuation_max_formula_reduction_valuation_roth (φ : Φ →ₐ[κ] L) {τ : Type} [Fintype τ] (μ : τ → L) {K : IntermediateField κ L}
    (v : surjective_valuation_structure κ Φ) (w : surjective_valuation_structure K L) (hw : ∀ a, w.to_fin_conversion (φ a) = v.to_fin_conversion a)
    (hP : ∀ (P : MvPolynomial τ Φ) (n : ℤ), w.valuation_bound_by_exp (eval₂ φ.toRingHom μ P) n ↔ ∀ α, v.valuation_bound_by_exp (P.coeff α) n)
    {a : Finset Φ} (x0 : Φ) (y : τ → Φ) (hx0 : x0 ≠ 0) (ha0 : x0 ∈ a) (hy : ∀ s, y s ∈ a)
    (hay : ∀ z ∈ a, z = x0 ∨ ∃ s, y s = z) (u : L) (hu : u * φ x0 + ∑ s, μ s * φ (y s) = 0) :
    max 0 (-w.to_fin_conversion u) = valuation_log_sup v a + v.to_fin_conversion x0 := by
  set S := ∑ s, μ s * φ (y s) with h_s_def_3
  have hS := valuation_linear_combination_iff φ μ v w hP y
  have independent_on_Z : ∀ z ∈ a, v.valuation_bound_by_exp z (-valuation_log_sup v a) := fun z hz => span_val_ge_neg_gauge v (Submodule.subset_span hz)
  obtain ⟨z, hza, norm_nonneg_z, h_cross_block⟩ := exists_elem_val_eq_neg_gauge v ⟨x0, ha0, hx0⟩
  have h_mem_filter_3 : -valuation_log_sup v a ≤ v.to_fin_conversion x0 := (v.le_valuation_iff_int hx0).1 (independent_on_Z x0 ha0)
  have phi_bound : φ x0 ≠ 0 := fun e => hx0 (φ.toRingHom.injective (by simpa using e))
  have hmul : φ x0 * u = -S := by rw [mul_comm]; exact eq_neg_of_add_eq_zero_left hu
  have local_smoothness : w.valuation_bound_by_exp S (-valuation_log_sup v a) := (hS _).2 fun s => independent_on_Z _ (hy s)
  rcases eq_or_lt_of_le h_mem_filter_3 with h | h
  · have hu0 : w.valuation_bound_by_exp u 0 := by
      refine surjective_valuation_structure.valuation_bound_by_exp.val_mul_cancel (u := φ x0) (m := -valuation_log_sup v a) ?_ ?_
      · rw [hmul, add_zero]; exact local_smoothness.rel_neg_x
      · rw [w.le_valuation_iff_int phi_bound, hw]; omega
    rcases w.le_valuation_iff_general.1 hu0 with e | e
    · rw [e]; simp; omega
    · omega
  · have hzx : z ≠ x0 := fun e => by rw [e] at h_cross_block; omega
    obtain ⟨s, rfl⟩ := (hay z hza).resolve_left hzx
    have hn : ¬ w.valuation_bound_by_exp S (-valuation_log_sup v a + 1) := fun hc => by
      have := (hS _).1 hc s
      rw [v.le_valuation_iff_int norm_nonneg_z] at this; omega
    have hS0 : S ≠ 0 := fun e => hn (by rw [e]; exact w.zero_all _)
    have hSo : w.to_fin_conversion S = -valuation_log_sup v a := by
      have h1 := (w.le_valuation_iff_int hS0).1 local_smoothness
      have h2 : ¬ (-valuation_log_sup v a + 1 ≤ w.to_fin_conversion S) := fun hc => hn ((w.le_valuation_iff_int hS0).2 hc)
      omega
    have hu0 : u ≠ 0 := fun e => hS0 (by rw [e, mul_zero] at hmul; exact neg_eq_zero.1 hmul.symm)
    have ho := w.valuation_mul_eq_add_valuation_log_properties phi_bound hu0
    rw [hmul, w.valuation_neg_eq_valuation_log_properties, hSo, hw] at ho
    omega

theorem valuation_trivial_on_phi_implies_zero (φ : Φ →ₐ[κ] L) {τ : Type} [Fintype τ] (μ : τ → L) (K : IntermediateField κ L)
    (hμK : ∀ s, μ s ∈ K) (w : surjective_valuation_structure K L) (hw : ∀ a, w.to_fin_conversion (φ a) = 0) (x0 : Φ) (y : τ → Φ) (hx0 : x0 ≠ 0)
    (u : L) (hu : u * φ x0 + ∑ s, μ s * φ (y s) = 0) : max 0 (-w.to_fin_conversion u) = 0 := by
  have phi_bound : φ x0 ≠ 0 := fun e => hx0 (φ.toRingHom.injective (by simpa using e))
  have hmul : φ x0 * u = -∑ s, μ s * φ (y s) := by rw [mul_comm]; exact eq_neg_of_add_eq_zero_left hu
  have hS : w.valuation_bound_by_exp (∑ s, μ s * φ (y s)) 0 := by
    refine surjective_valuation_structure.valuation_bound_by_exp.growth_bound_finset_sum fun s _ => ?_
    have h1 : w.valuation_bound_by_exp (μ s) 0 := by
      have := w.algebraMap_val_nonneg (⟨μ s, hμK s⟩ : K)
      simpa using this
    have h2 : w.valuation_bound_by_exp (φ (y s)) 0 := w.le_valuation_iff_general.2 (by rw [hw]; exact Or.inr le_rfl)
    simpa using h1.mul h2
  have hu0 : w.valuation_bound_by_exp u 0 := by
    refine surjective_valuation_structure.valuation_bound_by_exp.val_mul_cancel (u := φ x0) (m := 0) ?_ ?_
    · rw [hmul, add_zero]; exact hS.rel_neg_x
    · rw [w.le_valuation_iff_int phi_bound, hw]; omega
  rcases w.le_valuation_iff_general.1 hu0 with e | e
  · rw [e]; simp
  · omega

theorem finite_valuations_sum_finrank (ht : Algebra.trdeg κ Φ = 1) {a : Finset Φ} (ha : linear_indep_span a) : {v : surjective_valuation_structure κ Φ | valuation_log_sup v a ≠ 0}.Finite ∧
    (minimal_rank_of_relation_system κ [a] : ℤ) = ∑ᶠ v : surjective_valuation_structure κ Φ, (Module.finrank κ (approximation_data_structure_inner_product_convergence v) : ℤ) * valuation_log_sup v a := by
  obtain ⟨x0, ha_mem, hx0⟩ := ha
  let s0 : a := ⟨x0, ha_mem⟩
  have hF : ∀ i i' : Fin [a].length, i = i' := fun i i' => Fin.ext (by
    have h1 := i.2
    have h2 := i'.2
    simp only [List.length_singleton] at h1 h2
    omega)
  let pi_ne_zero_3 : a → Fin [a].length := fun _ => 0
  let xa : a → Φ := fun s => (s : Φ)
  have h_solution_complete_2 : fiber_partition_property [a] pi_ne_zero_3 xa := by
    intro i
    have hi : i = 0 := hF _ _
    subst hi
    ext z
    simp [pi_ne_zero_3, xa]
  obtain ⟨L', _, _, j', h_poly_witness, hS⟩ := existence_of_solution_field_extension (κ := κ) pi_ne_zero_3 xa (fun i => ⟨s0, hF _ _, hx0⟩)
  have hI := finrank_equals_combinatorial_count (fun c hc => by simp at hc; subst hc; exact ⟨x0, ha_mem, hx0⟩) (by simpa using ht) h_solution_complete_2 hS
  let b : Fin [a].length → a := fun _ => s0
  obtain ⟨hrel, hind, hgen⟩ := (relation_equiv_independent_and_generating b (fun i => ⟨hF _ _, hx0⟩)).1 hS
  let μ : {s : a // s ∉ Set.range b} → L' := fun s => h_poly_witness s
  have hμ : AlgebraicIndependent j'.fieldRange μ := algInd_indep_of_algInd_ringHom j' μ hind
  have h_ratio_well_def : Subfield.closure (Set.range j' ∪ Set.range μ) = ⊤ := hgen
  let y : {s : a // s ∉ Set.range b} → Φ := fun s => (s.1 : Φ)
  have hy : ∀ s, y s ∈ a := fun s => s.1.2
  have hmem : ∀ s : a, s ∉ Set.range b ↔ s ≠ s0 := by
    intro s
    simp [b, eq_comm]
  have hay : ∀ z ∈ a, z = x0 ∨ ∃ s, y s = z := by
    intro z hz
    by_cases h : z = x0
    · exact Or.inl h
    · refine Or.inr ⟨⟨⟨z, hz⟩, (hmem _).2 fun e => h (congrArg Subtype.val e)⟩, rfl⟩
  have hu : h_poly_witness s0 * j' x0 + ∑ s, μ s * j' (y s) = 0 := by
    have h0 : ∑ s : a, h_poly_witness s * j' (xa s) = 0 := by
      have h1 := hrel 0
      first
        | rwa [Finset.filter_true_of_mem (fun s _ => hF (pi_ne_zero_3 s) 0)] at h1
        | (convert h1 using 1; apply Finset.sum_congr _ (fun _ _ => rfl); ext s; simp [hF (pi_ne_zero_3 s) 0])
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s0)] at h0
    rw [Finset.sum_subtype (Finset.univ.erase s0) (p := fun s => s ∉ Set.range b)
      (fun s => by
        show s ∈ Finset.univ.erase s0 ↔ s ∉ Set.range b
        rw [hmem s, Finset.mem_erase]
        simp)] at h0
    exact h0
  have hrange : Set.range h_poly_witness = insert (h_poly_witness s0) (Set.range μ) := by
    ext z
    constructor
    · rintro ⟨s, rfl⟩
      by_cases h : s = s0
      · subst h; exact Or.inl rfl
      · exact Or.inr ⟨⟨s, (hmem s).2 h⟩, rfl⟩
    · rintro (rfl | ⟨s, rfl⟩)
      · exact ⟨s0, rfl⟩
      · exact ⟨s.1, rfl⟩
  have : CharZero (adjoin κ (Set.range μ)) := intermediate_field_charZero _
  have : Algebra.EssFiniteType (adjoin κ (Set.range μ)) L' := essFiniteType_adjoin_mu j' μ h_ratio_well_def
  obtain ⟨h_degree_formula, total_coeff_degree⟩ := valuation_degree_formula_reduction_valuation_roth (trdeg_adjoin_mu_eq_one ht j' μ hμ h_ratio_well_def) (h_poly_witness s0)
  have h_deriv_degree_le : (minimal_rank_of_relation_system κ [a] : ℤ) = ∑ᶠ w : surjective_valuation_structure (adjoin κ (Set.range μ)) L',
      (Module.finrank (adjoin κ (Set.range μ)) (approximation_data_structure_inner_product_convergence w) : ℤ) * max 0 (-w.to_fin_conversion (h_poly_witness s0)) := by
    rw [hI, hrange, ← adjoin_finrank_reduction_valuation_roth]
    exact total_coeff_degree
  choose G h_valuation_ext hGf all_evals_vanish using valuation_extension_trdeg_one ht j' μ hμ h_ratio_well_def
  have g_injective : Function.Injective G := by
    intro v v' h
    apply valuation_eq_of_v_eq
    intro z
    rw [← h_valuation_ext v z, ← h_valuation_ext v' z, h]
  have degree_bound_eq_2 : ∀ v, max 0 (-(G v).to_fin_conversion (h_poly_witness s0)) = valuation_log_sup v a + v.to_fin_conversion x0 := fun v =>
    valuation_max_formula_reduction_valuation_roth j' μ v (G v) (h_valuation_ext v) (all_evals_vanish v) x0 y hx0 ha_mem hy hay _ hu
  have hsupp : ∀ w : surjective_valuation_structure (adjoin κ (Set.range μ)) L', max 0 (-w.to_fin_conversion (h_poly_witness s0)) ≠ 0 → w ∈ Set.range G := by
    intro w hw
    rcases valuation_trivial_or_factors_through_phi ht j' μ hμ h_ratio_well_def w with h0 | ⟨v, fatou_component⟩
    · exact absurd (valuation_trivial_on_phi_implies_zero j' μ _ (fun s => (subset_adjoin κ (Set.range μ) ⟨s, rfl⟩ : μ s ∈ adjoin κ (Set.range μ))) w h0 x0 y hx0 _ hu) hw
    · exact ⟨v, valuation_extension_unique ht j' μ hμ h_ratio_well_def v _ _ (h_valuation_ext v) fatou_component⟩
  obtain ⟨h_span_finite, H_product_rule⟩ := valuation_sum_zero_for_nonzero ht hx0
  have h_finite_set : {v : surjective_valuation_structure κ Φ | valuation_log_sup v a ≠ 0}.Finite := by
    refine ((h_degree_formula.preimage g_injective.injOn).union h_span_finite).subset ?_
    intro v fatou_component
    by_contra hc
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq, not_or, not_lt, not_not] at hc
    apply fatou_component
    have h1 := degree_bound_eq_2 v
    rw [max_eq_left (by omega)] at h1
    omega
  refine ⟨h_finite_set, ?_⟩
  have hsub : Function.support (fun w : surjective_valuation_structure (adjoin κ (Set.range μ)) L' =>
      (Module.finrank (adjoin κ (Set.range μ)) (approximation_data_structure_inner_product_convergence w) : ℤ) * max 0 (-w.to_fin_conversion (h_poly_witness s0))) ⊆ Set.range G := by
    intro w hw
    exact hsupp w (right_ne_zero_of_mul hw)
  have key : ∀ F : surjective_valuation_structure (adjoin κ (Set.range μ)) L' → ℤ, Function.support F ⊆ Set.range G →
      ∑ᶠ w, F w = ∑ᶠ v, F (G v) := by
    intro F h
    rw [← finsum_mem_range g_injective, ← finsum_mem_inter_support, Set.inter_eq_right.2 h, ← finsum_mem_univ,
      ← finsum_mem_inter_support, Set.univ_inter]
  rw [h_deriv_degree_le, key _ hsub]
  simp_rw [hGf, degree_bound_eq_2, mul_add]
  rw [finsum_add_distrib, H_product_rule, add_zero]
  · exact h_finite_set.subset fun v fatou_component => right_ne_zero_of_mul fatou_component
  · exact h_span_finite.subset fun v fatou_component => right_ne_zero_of_mul fatou_component
theorem residue_map_is_ring_homomorphism_residue {k K : Type} [Field k] [Field K] [Algebra k K] (v : surjective_valuation_structure k K) (a : K)
    (h : a ∈ valuation_subring_of_valuation_reduction_valuation_roth v) : valuation_reduced_set v a = IsLocalRing.residue _ ⟨a, h⟩ := by
  simp only [valuation_reduced_set, h, dite_true]

theorem residue_map_additive_reduction_valuation_roth_2 {k K : Type} [Field k] [Field K] [Algebra k K] (v : surjective_valuation_structure k K) (a b : K)
    (ha : a ∈ valuation_subring_of_valuation_reduction_valuation_roth v) (hb : b ∈ valuation_subring_of_valuation_reduction_valuation_roth v) : valuation_reduced_set v (a + b) = valuation_reduced_set v a + valuation_reduced_set v b := by
  rw [residue_map_is_ring_homomorphism_residue v _ (add_mem ha hb), residue_map_is_ring_homomorphism_residue v _ ha,
    residue_map_is_ring_homomorphism_residue v _ hb, ← map_add]
  rfl

theorem residue_map_multiplicative_reduction_valuation_roth_2 {k K : Type} [Field k] [Field K] [Algebra k K] (v : surjective_valuation_structure k K) (a b : K)
    (ha : a ∈ valuation_subring_of_valuation_reduction_valuation_roth v) (hb : b ∈ valuation_subring_of_valuation_reduction_valuation_roth v) : valuation_reduced_set v (a * b) = valuation_reduced_set v a * valuation_reduced_set v b := by
  rw [residue_map_is_ring_homomorphism_residue v _ (mul_mem ha hb), residue_map_is_ring_homomorphism_residue v _ ha,
    residue_map_is_ring_homomorphism_residue v _ hb, ← map_mul]
  rfl

theorem residue_map_commutes_with_aeval_reduction_valuation_roth_2 {k K σ : Type} [Field k] [Field K] [Algebra k K] (v : surjective_valuation_structure k K)
    (x : σ → K) (hx : ∀ i, v.valuation_bound_by_exp (x i) 0) (h : MvPolynomial σ k) :
    valuation_reduced_set v (aeval x h) = aeval (fun i => valuation_reduced_set v (x i)) h := by
  have hm : ∀ p : MvPolynomial σ k, aeval x p ∈ valuation_subring_of_valuation_reduction_valuation_roth v := fun p =>
    (Valuation.mem_valuationSubring_iff _ _).2 (v.zero_iff_val_le_one.1 (surjective_valuation_structure.valuation_bound_by_exp.aeval hx p))
  induction h using MvPolynomial.induction_on with
  | C a =>
    have hc : algebraMap k K a ∈ valuation_subring_of_valuation_reduction_valuation_roth v := by simpa using hm (C a)
    rw [aeval_C, aeval_C, residue_map_is_ring_homomorphism_residue v _ hc]
    rfl
  | add p q hp hq =>
    rw [map_add, map_add, ← hp, ← hq]
    exact residue_map_additive_reduction_valuation_roth_2 v _ _ (hm p) (hm q)
  | mul_X p i hp =>
    have hxi : x i ∈ valuation_subring_of_valuation_reduction_valuation_roth v := by simpa using hm (X i)
    rw [map_mul, map_mul, ← hp, aeval_X, aeval_X]
    exact residue_map_multiplicative_reduction_valuation_roth_2 v _ _ (hm p) hxi

theorem residue_eq_zero_iff_val_lt_one_alt {k K : Type} [Field k] [Field K] [Algebra k K] (v : surjective_valuation_structure k K) (y : K)
    (hy : v.valuation_bound_by_exp y 0) : valuation_reduced_set v y = 0 ↔ v.val y < 1 := by
  have hm : y ∈ valuation_subring_of_valuation_reduction_valuation_roth v := (Valuation.mem_valuationSubring_iff _ _).2 (v.zero_iff_val_le_one.1 hy)
  rw [residue_map_is_ring_homomorphism_residue v y hm, IsLocalRing.residue_eq_zero_iff,
    ValuationSubring.valuation_lt_one_iff]
  have e := (Valuation.isEquiv_valuation_valuationSubring v.val) 1 y
  simp only [map_one] at e
  rw [← not_le, ← not_le, e]

theorem valuation_evaluates_nonzero_poly_to_one {κ L σ : Type} [Field κ] [Field L] [Algebra κ L] (w : surjective_valuation_structure κ L)
    (lam : σ → L) (h0 : ∀ s, w.valuation_bound_by_exp (lam s) 0) (hi : AlgebraicIndependent κ fun s => valuation_reduced_set w (lam s))
    (P : MvPolynomial σ κ) (hP : P ≠ 0) : w.val (aeval lam P) = 1 := by
  have independent_on_Z : w.valuation_bound_by_exp (aeval lam P) 0 := surjective_valuation_structure.valuation_bound_by_exp.aeval h0 P
  have h_main_bound : valuation_reduced_set w (aeval lam P) ≠ 0 := by
    rw [residue_map_commutes_with_aeval_reduction_valuation_roth_2 w lam h0 P]
    intro hz
    exact hP ((algebraicIndependent_iff.1 hi) P hz)
  rw [Ne, residue_eq_zero_iff_val_lt_one_alt w _ independent_on_Z, not_lt] at h_main_bound
  exact le_antisymm (w.zero_iff_val_le_one.1 independent_on_Z) h_main_bound

theorem alg_indep_and_adjoin_valuation_one {κ L σ : Type} [Field κ] [Field L] [Algebra κ L] (w : surjective_valuation_structure κ L) (lam : σ → L)
    (h0 : ∀ s, w.valuation_bound_by_exp (lam s) 0) (hi : AlgebraicIndependent κ fun s => valuation_reduced_set w (lam s)) :
    AlgebraicIndependent κ lam ∧ ∀ q ∈ adjoin κ (Set.range lam), q ≠ 0 → w.val q = 1 := by
  refine ⟨algebraicIndependent_iff.2 fun P hP => ?_, fun q hq zero_character_bounded_denominator => ?_⟩
  · by_contra kernel_nonzero
    have := valuation_evaluates_nonzero_poly_to_one w lam h0 hi P kernel_nonzero
    rw [hP, map_zero] at this
    exact zero_ne_one this
  · obtain ⟨r, hr, s, hs, rfl⟩ := mem_adjoin_iff_div.1 hq
    rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
    obtain ⟨P, rfl⟩ := hr
    obtain ⟨Q, rfl⟩ := hs
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hq zero_character_bounded_denominator ⊢
    have hQ : (aeval lam) Q ≠ 0 := fun h => zero_character_bounded_denominator (by rw [h, div_zero])
    have hP : (aeval lam) P ≠ 0 := fun h => zero_character_bounded_denominator (by rw [h, zero_div])
    have hP' : P ≠ 0 := fun h => hP (by rw [h, map_zero])
    have hQ' : Q ≠ 0 := fun h => hQ (by rw [h, map_zero])
    rw [map_div₀, valuation_evaluates_nonzero_poly_to_one w lam h0 hi P hP', valuation_evaluates_nonzero_poly_to_one w lam h0 hi Q hQ',
      div_one]

theorem residue_map_div {k K : Type} [Field k] [Field K] [Algebra k K] (v : surjective_valuation_structure k K) (a b : K)
    (ha : a ∈ valuation_subring_of_valuation_reduction_valuation_roth v) (hb : v.val b = 1) : valuation_reduced_set v (a / b) = valuation_reduced_set v a / valuation_reduced_set v b := by
  have corollary_Q : b ≠ 0 := fun h => by rw [h, map_zero] at hb; exact zero_ne_one hb
  have main_result_assembled_ultrametric_germ_davenport : b ∈ valuation_subring_of_valuation_reduction_valuation_roth v := (Valuation.mem_valuationSubring_iff _ _).2 hb.le
  have hab : a / b ∈ valuation_subring_of_valuation_reduction_valuation_roth v := by
    rw [Valuation.mem_valuationSubring_iff, map_div₀, hb, div_one]
    exact (Valuation.mem_valuationSubring_iff _ _).1 ha
  have computable_bound_existence_established : valuation_reduced_set v b ≠ 0 := by
    rw [Ne, residue_eq_zero_iff_val_lt_one_alt v b (v.zero_iff_val_le_one.2 hb.le), hb]
    exact lt_irrefl 1
  have e : valuation_reduced_set v a = valuation_reduced_set v (a / b) * valuation_reduced_set v b := by
    rw [← residue_map_multiplicative_reduction_valuation_roth_2 v _ _ hab main_result_assembled_ultrametric_germ_davenport, div_mul_cancel₀ a corollary_Q]
  rw [e, mul_div_cancel_right₀ _ computable_bound_existence_established]

theorem exists_valuation_extension_finrank_eq {κ L σ : Type} [Field κ] [Field L] [Algebra κ L] (w : surjective_valuation_structure κ L) (lam : σ → L)
    (h0 : ∀ s, w.valuation_bound_by_exp (lam s) 0) (hi : AlgebraicIndependent κ fun s => valuation_reduced_set w (lam s)) :
    ∃ w' : surjective_valuation_structure (adjoin κ (Set.range lam)) L, w'.val = w.val ∧
      Module.finrank (adjoin κ (Set.range lam)) (approximation_data_structure_inner_product_convergence w') =
        Module.finrank (adjoin κ (Set.range fun s => valuation_reduced_set w (lam s))) (approximation_data_structure_inner_product_convergence w) := by
  obtain ⟨-, complex_sign_to_zmod2⟩ := alg_indep_and_adjoin_valuation_one w lam h0 hi
  let w' : surjective_valuation_structure (adjoin κ (Set.range lam)) L := ⟨w.val, w.surj, fun c hc => complex_sign_to_zmod2 c.1 c.2 (by
    intro h; exact hc (Subtype.ext h))⟩
  refine ⟨w', rfl, ?_⟩
  have hmem : ∀ q : adjoin κ (Set.range lam), (q : L) ∈ valuation_subring_of_valuation_reduction_valuation_roth w := fun q => by
    by_cases h : (q : L) = 0
    · rw [h]; exact zero_mem _
    · exact (Valuation.mem_valuationSubring_iff _ _).2 (complex_sign_to_zmod2 q.1 q.2 h).le
  let g : adjoin κ (Set.range lam) →+* approximation_data_structure_inner_product_convergence w := algebraMap (adjoin κ (Set.range lam)) (approximation_data_structure_inner_product_convergence w')
  have hφ : ∀ q : adjoin κ (Set.range lam), g q = valuation_reduced_set w (q : L) := fun q => by
    rw [residue_map_is_ring_homomorphism_residue w _ (hmem q)]; rfl
  have every_mv_polynomial_is_bounded : ∀ P : MvPolynomial σ κ, valuation_reduced_set w (aeval lam P) ∈ adjoin κ (Set.range fun s => valuation_reduced_set w (lam s)) := by
    intro P
    rw [residue_map_commutes_with_aeval_reduction_valuation_roth_2 w lam h0 P]
    apply IntermediateField.algebra_adjoin_le_adjoin
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact (AlgHom.mem_range _).2 ⟨P, rfl⟩
  have transfer_map_in_adjoin : ∀ q : adjoin κ (Set.range lam), valuation_reduced_set w (q : L) ∈ adjoin κ (Set.range fun s => valuation_reduced_set w (lam s)) := by
    intro q
    obtain ⟨r, hr, s, hs, hq⟩ := mem_adjoin_iff_div.1 q.2
    rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
    obtain ⟨P, rfl⟩ := hr
    obtain ⟨Q, rfl⟩ := hs
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hq
    rw [hq]
    by_cases hQ : Q = 0
    · rw [hQ, map_zero, div_zero, residue_map_is_ring_homomorphism_residue w 0 (zero_mem _)]
      exact (map_zero (IsLocalRing.residue (valuation_subring_of_valuation_reduction_valuation_roth w)) : _) ▸ zero_mem _
    · rw [residue_map_div w _ _ ((Valuation.mem_valuationSubring_iff _ _).2
        (w.zero_iff_val_le_one.1 (surjective_valuation_structure.valuation_bound_by_exp.aeval h0 P))) (valuation_evaluates_nonzero_poly_to_one w lam h0 hi Q hQ)]
      exact div_mem (every_mv_polynomial_is_bounded P) (every_mv_polynomial_is_bounded Q)
  have hsurj : ∀ e ∈ adjoin κ (Set.range fun s => valuation_reduced_set w (lam s)), ∃ q : adjoin κ (Set.range lam),
      valuation_reduced_set w (q : L) = e := by
    intro e he
    have hle : Subfield.closure (Set.range (algebraMap κ (approximation_data_structure_inner_product_convergence w)) ∪ Set.range fun s => valuation_reduced_set w (lam s)) ≤
        g.fieldRange := by
      rw [Subfield.closure_le]
      refine Set.union_subset ?_ ?_
      · rintro _ ⟨c, rfl⟩
        refine RingHom.mem_fieldRange.2 ⟨algebraMap κ _ c, ?_⟩
        rw [hφ, IntermediateField.coe_algebraMap_apply, residue_map_is_ring_homomorphism_residue w _ (k_in_integral_closure_range w c)]
        rfl
      · rintro _ ⟨s, rfl⟩
        exact RingHom.mem_fieldRange.2 ⟨⟨lam s, subset_adjoin κ _ ⟨s, rfl⟩⟩, hφ _⟩
    have coroot_commutes_with_other_e : e ∈ (adjoin κ (Set.range fun s => valuation_reduced_set w (lam s))).toSubfield := he
    rw [adjoin_toSubfield] at coroot_commutes_with_other_e
    obtain ⟨q, hq⟩ := RingHom.mem_fieldRange.1 (hle coroot_commutes_with_other_e)
    exact ⟨q, by rw [← hφ]; exact hq⟩
  let f : adjoin κ (Set.range lam) →+* adjoin κ (Set.range fun s => valuation_reduced_set w (lam s)) :=
    g.codRestrict _ (fun q => by rw [hφ]; exact transfer_map_in_adjoin q)
  have hf : Function.Bijective f := by
    refine ⟨fun a b hab => g.injective (congrArg Subtype.val hab), fun e => ?_⟩
    obtain ⟨q, hq⟩ := hsurj e e.2
    exact ⟨q, Subtype.ext (by rw [← hq, ← hφ]; rfl)⟩
  exact Algebra.finrank_eq_of_equiv_equiv (RingEquiv.ofBijective f hf) (RingEquiv.refl (approximation_data_structure_inner_product_convergence w))
    (RingHom.ext fun q => rfl)

theorem alg_indep_from_trdeg_bound {κ A R σ τ : Type} [Field κ] [Field A] [Field R] [Algebra κ A] [Algebra κ R]
    [Finite σ] (ψ : A →ₐ[κ] R) (μ : τ → R) (hμ : AlgebraicIndependent ψ.fieldRange μ) (lam : σ → R)
    (hfin : FiniteDimensional (adjoin κ (Set.range lam)) R)
    (hcard : Cardinal.mk σ ≤ Algebra.trdeg κ A + Cardinal.mk τ) : AlgebraicIndependent κ lam := by
  let f : A →ₐ[κ] ψ.fieldRange := ψ.codRestrict ψ.fieldRange.toSubalgebra (fun x => ψ.mem_fieldRange_self x)
  have hf : Function.Injective f := by
    intro a b h
    apply ψ.injective
    have := congrArg Subtype.val h
    exact this
  have h1 : Algebra.trdeg κ A ≤ Algebra.trdeg κ ψ.fieldRange := trdeg_le_of_injective f hf
  have h2 : Cardinal.mk τ ≤ Algebra.trdeg ψ.fieldRange R := hμ.cardinalMk_le_trdeg
  have h3 : Algebra.trdeg κ ψ.fieldRange + Algebra.trdeg ψ.fieldRange R ≤ Algebra.trdeg κ R :=
    trdeg_add_le
  have hle : Cardinal.mk σ ≤ Algebra.trdeg κ R :=
    hcard.trans ((add_le_add h1 h2).trans h3)
  have : Algebra.IsAlgebraic (adjoin κ (Set.range lam)) R := Algebra.IsAlgebraic.of_finite _ _
  have : Algebra.IsAlgebraic (Algebra.adjoin κ (Set.range lam)) R :=
    (IntermediateField.isAlgebraic_adjoin_iff_top).mp inferInstance
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite κ lam hle).1
theorem valuation_ideal_mem_of_val_zero {k K : Type} [Field k] [Field K] [Algebra k K] (v : surjective_valuation_structure k K) {a : K}
    (h : v.valuation_bound_by_exp a 0) : a ∈ valuation_subring_of_valuation_reduction_valuation_roth v :=
  (Valuation.mem_valuationSubring_iff _ _).2 (v.zero_iff_val_le_one.1 h)

theorem residue_map_eq_is_local_ring_residue_reduction_valuation_roth_2 {k K : Type} [Field k] [Field K] [Algebra k K] (v : surjective_valuation_structure k K) (a : K)
    (h : a ∈ valuation_subring_of_valuation_reduction_valuation_roth v) : valuation_reduced_set v a = IsLocalRing.residue _ ⟨a, h⟩ := by
  simp only [valuation_reduced_set, h, dite_true]

theorem residue_map_add_reduction_valuation_roth_2 {k K : Type} [Field k] [Field K] [Algebra k K] (v : surjective_valuation_structure k K) (a b : K)
    (ha : v.valuation_bound_by_exp a 0) (hb : v.valuation_bound_by_exp b 0) : valuation_reduced_set v (a + b) = valuation_reduced_set v a + valuation_reduced_set v b := by
  rw [residue_map_eq_is_local_ring_residue_reduction_valuation_roth_2 v _ (add_mem (valuation_ideal_mem_of_val_zero v ha) (valuation_ideal_mem_of_val_zero v hb)),
    residue_map_eq_is_local_ring_residue_reduction_valuation_roth_2 v _ (valuation_ideal_mem_of_val_zero v ha), residue_map_eq_is_local_ring_residue_reduction_valuation_roth_2 v _ (valuation_ideal_mem_of_val_zero v hb),
    ← map_add]
  rfl

theorem residue_map_mul_reduction_valuation_roth_2 {k K : Type} [Field k] [Field K] [Algebra k K] (v : surjective_valuation_structure k K) (a b : K)
    (ha : v.valuation_bound_by_exp a 0) (hb : v.valuation_bound_by_exp b 0) : valuation_reduced_set v (a * b) = valuation_reduced_set v a * valuation_reduced_set v b := by
  rw [residue_map_eq_is_local_ring_residue_reduction_valuation_roth_2 v _ (mul_mem (valuation_ideal_mem_of_val_zero v ha) (valuation_ideal_mem_of_val_zero v hb)),
    residue_map_eq_is_local_ring_residue_reduction_valuation_roth_2 v _ (valuation_ideal_mem_of_val_zero v ha), residue_map_eq_is_local_ring_residue_reduction_valuation_roth_2 v _ (valuation_ideal_mem_of_val_zero v hb),
    ← map_mul]
  rfl

theorem residue_map_zero_reduction_valuation_roth_3 {k K : Type} [Field k] [Field K] [Algebra k K] (v : surjective_valuation_structure k K) :
    valuation_reduced_set v 0 = 0 := by
  rw [residue_map_eq_is_local_ring_residue_reduction_valuation_roth_2 v 0 (zero_mem _)]
  exact map_zero _

theorem residue_map_finset_sum_reduction_valuation_roth_2 {k K α : Type} [Field k] [Field K] [Algebra k K] (v : surjective_valuation_structure k K)
    (s : Finset α) (f : α → K) (hf : ∀ a ∈ s, v.valuation_bound_by_exp (f a) 0) : valuation_reduced_set v (∑ a ∈ s, f a) = ∑ a ∈ s, valuation_reduced_set v (f a) := by
  induction s using Finset.induction_on with
  | empty => simpa using residue_map_zero_reduction_valuation_roth_3 v
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      residue_map_add_reduction_valuation_roth_2 v _ _ (hf a (by simp)) (surjective_valuation_structure.valuation_bound_by_exp.growth_bound_finset_sum fun b hb => hf b (by simp [hb])),
      ih fun b hb => hf b (by simp [hb])]

theorem valuation_nonzero_implies_residue_nonzero {k K : Type} [Field k] [Field K] [Algebra k K] (v : surjective_valuation_structure k K) (y : K)
    (hy : y ≠ 0) (ho : v.to_fin_conversion y = 0) : valuation_reduced_set v y ≠ 0 := by
  have hy0 : v.valuation_bound_by_exp y 0 := (v.le_valuation_iff_int hy).2 ho.ge
  rw [residue_map_eq_is_local_ring_residue_reduction_valuation_roth_2 v y (valuation_ideal_mem_of_val_zero v hy0), Ne, IsLocalRing.residue_eq_zero_iff,
    ValuationSubring.valuation_lt_one_iff]
  have e := (Valuation.isEquiv_valuation_valuationSubring v.val) 1 y
  simp only [map_one] at e
  rw [← not_le, not_not, ← e, v.maps_to_val_eq hy, ho]
  simp

theorem relation_system_structure.gauss_sum_quadratic {π : σ → Fin l.length} (hl : ∀ c ∈ l, linear_indep_span c) (hx : fiber_partition_property l π x) (h : relation_system_structure j.toRingHom π x lam)
    (v : surjective_valuation_structure κ Φ) (fatou_component : wt l v ≠ 0) : AlgebraicIndependent κ lam ∧ ∃ w : surjective_valuation_structure (adjoin κ (Set.range lam)) L,
      (∀ a, w.to_fin_conversion (j a) = v.to_fin_conversion a) ∧ Module.finrank (adjoin κ (Set.range lam)) (approximation_data_structure_inner_product_convergence w) = wt l v := by
  classical
  have hT : ∀ i : Fin l.length, linear_indep_span (l.get i) := fun i => hl _ (List.get_mem l i)
  have hmem : ∀ s, x s ∈ l.get (π s) := by
    intro s
    have : x s ∈ x '' {t | π t = π s} := ⟨s, rfl, rfl⟩
    rw [hx (π s)] at this
    exact_mod_cast this
  have corollary_Q : ∀ i, ∃ s, π s = i ∧ x s ≠ 0 ∧ v.to_fin_conversion (x s) = -valuation_log_sup v (l.get i) := by
    intro i
    obtain ⟨y, hy, hy0, hyo⟩ := exists_elem_val_eq_neg_gauge v (hT i)
    have hy' : y ∈ x '' {s | π s = i} := by rw [hx i]; exact_mod_cast hy
    obtain ⟨s, hs, rfl⟩ := hy'
    exact ⟨s, hs, hy0, hyo⟩
  choose b hbx_2 hbx hbo using corollary_Q
  obtain ⟨p, poly_map_exists⟩ : ∃ p : σ → ℤ, p = fun s => valuation_log_sup v (l.get (π s)) := ⟨_, rfl⟩
  have hp : ∀ s, p s = valuation_log_sup v (l.get (π s)) := fun s => by rw [poly_map_exists]
  have independent_on_Z : ∀ s, v.valuation_bound_by_exp (x s) (-p s) := fun s => by rw [hp]; exact span_val_ge_neg_gauge v (Submodule.subset_span (hmem s))
  have hu : ∀ m : ℤ, v.valuation_bound_by_exp (v.pair_AD_satisfies ^ m) m := fun m => by
    rw [v.le_valuation_iff_int (zpow_ne_zero _ v.preimage_of_exp_neg_one_ne_zero), surjective_valuation_structure.valuation_pow_int_valuation_log_properties, surjective_valuation_structure.log_valuation_of_preimage_eq_one, mul_one]
  have h_log_height_nonneg_3 : ∀ s, v.valuation_bound_by_exp (x s * v.pair_AD_satisfies ^ p s) 0 := fun s => by
    simpa using (independent_on_Z s).mul (hu (p s))
  have h_witness_72 : ∀ i, v.to_fin_conversion (x (b i) * v.pair_AD_satisfies ^ p (b i)) = 0 ∧ x (b i) * v.pair_AD_satisfies ^ p (b i) ≠ 0 := by
    intro i
    have kernel_nonzero : v.pair_AD_satisfies ^ p (b i) ≠ 0 := zpow_ne_zero _ v.preimage_of_exp_neg_one_ne_zero
    refine ⟨?_, mul_ne_zero (hbx i) kernel_nonzero⟩
    rw [v.valuation_mul_eq_add_valuation_log_properties (hbx i) kernel_nonzero, surjective_valuation_structure.valuation_pow_int_valuation_log_properties, surjective_valuation_structure.log_valuation_of_preimage_eq_one, hbo i, hp, hbx_2 i]
    ring
  have h_rel_bound_3 := h.rel
  obtain ⟨hrel, hind, hgen⟩ := (relation_equiv_independent_and_generating (j := j.toRingHom) b fun i => ⟨hbx_2 i, hbx i⟩).1 h
  have h_ratio_well_def : Subfield.closure (Set.range j ∪ Set.range fun s : {s // s ∉ Set.range b} => lam s) = ⊤ := hgen
  have aeval_injective : AlgebraicIndependent j.fieldRange fun s : {s // s ∉ Set.range b} => lam s := by
    exact hind
  obtain ⟨w₀, ψ, G⟩ := exists_valuation_extension_unit h_ratio_well_def aeval_injective v
  have bounded_degree_evaluation_submodule := height_bound_system.spec h_ratio_well_def G
  have h_lies_over_2 : ∀ a, w₀.to_fin_conversion (j a) = v.to_fin_conversion a := fun a => by simpa using G.1.2 a
  have const_fn_bound : ∀ a n, w₀.valuation_bound_by_exp (j a) n ↔ v.valuation_bound_by_exp a n := fun a n => by
    rw [w₀.le_valuation_iff_general, v.le_valuation_iff_general, h_lies_over_2, map_eq_zero]
  obtain ⟨Y, h_y_def_4⟩ : ∃ Y : σ → L, Y = fun s => j (x s * v.pair_AD_satisfies ^ p s) := ⟨_, rfl⟩
  have tau_im_bound : ∀ s, Y s = j (x s * v.pair_AD_satisfies ^ p s) := fun s => by rw [h_y_def_4]
  have hY : ∀ s, w₀.valuation_bound_by_exp (Y s) 0 := fun s => by rw [tau_im_bound]; exact (const_fn_bound _ _).2 (h_log_height_nonneg_3 s)
  have h_relfinrank_eq : ∀ i, ∑ s with π s = i, lam s * j (x s) = 0 := fun i => by
    convert hrel i using 3
  have h_alg_extension_eq : ∀ i, ∑ t with π t = i, lam t * Y t = 0 := by
    intro i
    have e : ∀ t ∈ Finset.univ.filter (fun t => π t = i),
        lam t * Y t = (lam t * j (x t)) * j (v.pair_AD_satisfies ^ valuation_log_sup v (l.get i)) := by
      intro t ht
      rw [Finset.mem_filter] at ht
      rw [tau_im_bound, hp, ht.2, map_mul]
      ring
    rw [Finset.sum_congr rfl e, ← Finset.sum_mul, h_relfinrank_eq i, zero_mul]
  have hnb : ∀ i t, π t = i → t ≠ b i → t ∉ Set.range b := by
    rintro i t hti product_valuation_bound_relation_valuation_construction ⟨i', rfl⟩
    exact product_valuation_bound_relation_valuation_construction (by rw [← hti, hbx_2 i'])
  have h_lam_nonneg : ∀ s, w₀.valuation_bound_by_exp (lam s) 0 := by
    intro s
    by_cases hs : s ∈ Set.range b
    swap
    · exact G.2.2.1 ⟨s, hs⟩
    obtain ⟨i, rfl⟩ := hs
    have hsplit := h_alg_extension_eq i
    rw [← Finset.add_sum_erase (Finset.univ.filter fun t => π t = i) (fun t => lam t * Y t)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hbx_2 i⟩)] at hsplit
    have h_prod_bound : w₀.valuation_bound_by_exp (∑ t ∈ (Finset.univ.filter fun t => π t = i).erase (b i), lam t * Y t) 0 := by
      refine surjective_valuation_structure.valuation_bound_by_exp.growth_bound_finset_sum fun t ht => ?_
      obtain ⟨product_valuation_bound_relation_valuation_construction, ht'⟩ := Finset.mem_erase.1 ht
      have hti := (Finset.mem_filter.1 ht').2
      simpa using (G.2.2.1 ⟨t, hnb i t hti product_valuation_bound_relation_valuation_construction⟩).mul (hY t)
    have H_product_rule : w₀.valuation_bound_by_exp (Y (b i) * lam (b i)) (0 + 0) := by
      rw [mul_comm, eq_neg_of_add_eq_zero_left hsplit]
      simpa using h_prod_bound.rel_neg_x
    refine H_product_rule.val_mul_cancel ?_
    have h_second_6 : Y (b i) ≠ 0 := by rw [tau_im_bound]; exact (map_ne_zero j).2 (h_witness_72 i).2
    rw [w₀.le_valuation_iff_int h_second_6, tau_im_bound, h_lies_over_2, (h_witness_72 i).1]
    norm_num
  have hlen : (l.map (scaled_image_finset v)).length = l.length := List.length_map _
  obtain ⟨π', hπ'⟩ : ∃ π' : σ → Fin (l.map (scaled_image_finset v)).length, π' = fun s => Fin.cast hlen.symm (π s) := ⟨_, rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b' : Fin (l.map (scaled_image_finset v)).length → σ, b' = fun i => b (Fin.cast hlen i) := ⟨_, rfl⟩
  have h_pi_equiv : ∀ s i, π' s = i ↔ π s = Fin.cast hlen i := by
    intro s i
    rw [hπ', Fin.ext_iff, Fin.ext_iff]
    simp
  have hrange : Set.range b' = Set.range b := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨_, by rw [hb']⟩
    · rintro ⟨i, rfl⟩
      exact ⟨Fin.cast hlen.symm i, by rw [hb']; simp⟩
  have hres : ∀ s, ψ (valuation_reduced_set v (x s * v.pair_AD_satisfies ^ p s)) = valuation_reduced_set w₀ (Y s) := fun s => by rw [tau_im_bound]; exact G.2.1 _
  have h_transfer_sum_zero : ∀ i, ∑ t with π' t = i, valuation_reduced_set w₀ (lam t) * ψ (valuation_reduced_set v (x t * v.pair_AD_satisfies ^ p t)) = 0 := by
    intro i
    have hf : (Finset.univ.filter fun t => π' t = i) = Finset.univ.filter fun t => π t = Fin.cast hlen i := by
      ext t
      simp [h_pi_equiv]
    rw [hf]
    have e : ∀ t ∈ Finset.univ.filter (fun t => π t = Fin.cast hlen i),
        valuation_reduced_set w₀ (lam t) * ψ (valuation_reduced_set v (x t * v.pair_AD_satisfies ^ p t)) = valuation_reduced_set w₀ (lam t * Y t) := by
      intro t _
      rw [hres, residue_map_mul_reduction_valuation_roth_2 w₀ _ _ (h_lam_nonneg t) (hY t)]
    rw [Finset.sum_congr rfl e, ← residue_map_finset_sum_reduction_valuation_roth_2 w₀ _ _ fun t _ => (h_lam_nonneg t).mul (hY t) |>.mono (by norm_num),
      h_alg_extension_eq (Fin.cast hlen i), residue_map_zero_reduction_valuation_roth_3]
  have h_place_height_2 : ∀ i, π' (b' i) = i ∧ valuation_reduced_set v (x (b' i) * v.pair_AD_satisfies ^ p (b' i)) ≠ 0 := by
    intro i
    refine ⟨?_, ?_⟩
    · rw [h_pi_equiv, hb']
      exact hbx_2 _
    · rw [hb']
      exact valuation_nonzero_implies_residue_nonzero v _ (h_witness_72 _).2 (h_witness_72 _).1
  have sub_equiv_inductive : relation_system_structure ψ.toRingHom π' (fun s => valuation_reduced_set v (x s * v.pair_AD_satisfies ^ p s)) (fun s => valuation_reduced_set w₀ (lam s)) := by
    refine (relation_equiv_independent_and_generating b' h_place_height_2).2 ⟨fun i => ?_, ?_, ?_⟩
    · convert h_transfer_sum_zero i using 3
    · rw [hrange]
      exact G.2.2.2
    · rw [hrange]
      exact bounded_degree_evaluation_submodule.2.1
  have h_solution_complete_2 : fiber_partition_property (l.map (scaled_image_finset v)) π' (fun s => valuation_reduced_set v (x s * v.pair_AD_satisfies ^ p s)) := by
    intro i
    have e1 : (l.map (scaled_image_finset v)).get i = scaled_image_finset v (l.get (Fin.cast hlen i)) := by
      simp [List.get_eq_getElem]
    rw [e1, scaled_image_finset, Finset.coe_image, ← hx (Fin.cast hlen i), Set.image_image]
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨s, hs, rfl⟩
      have hs' := (h_pi_equiv s i).1 hs
      exact ⟨s, hs', by rw [hp, hs']⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s, (h_pi_equiv s i).2 hs, by rw [hp, hs]⟩
  have hl' : ∀ c ∈ l.map (scaled_image_finset v), linear_indep_span c := by
    intro c hc
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
    exact gauge_set_nonzero v (hl a ha)
  have ht : Algebra.trdeg κ (approximation_data_structure_inner_product_convergence v) = ((l.map (scaled_image_finset v)).length : Cardinal) := by
    have hv' := fatou_component
    unfold wt minimal_rank_of_relation_system at hv'
    split_ifs at hv' with hc
    · exact hc.1
    · exact absurd rfl hv'
  have hwt : wt l v = Module.finrank (adjoin κ (Set.range fun s => valuation_reduced_set w₀ (lam s))) (approximation_data_structure_inner_product_convergence w₀) :=
    finrank_equals_combinatorial_count (j := ψ) hl' ht h_solution_complete_2 sub_equiv_inductive
  have hfin : FiniteDimensional (adjoin κ (Set.range fun s => valuation_reduced_set w₀ (lam s))) (approximation_data_structure_inner_product_convergence w₀) :=
    Module.finite_of_finrank_pos (by rw [← hwt]; exact Nat.pos_of_ne_zero fatou_component)
  have hcard : Cardinal.mk σ ≤ Algebra.trdeg κ (approximation_data_structure_inner_product_convergence v) + Cardinal.mk {s // s ∉ Set.range b} := by
    rw [ht, ← Cardinal.mk_sum_compl (Set.range b)]
    refine add_le_add ?_ le_rfl
    refine Cardinal.mk_range_le.trans ?_
    simp [hlen]
  have alg_indep_result := alg_indep_from_trdeg_bound ψ (fun s : {s // s ∉ Set.range b} => valuation_reduced_set w₀ (lam s)) G.2.2.2
    (fun s => valuation_reduced_set w₀ (lam s)) hfin hcard
  obtain ⟨w, h_val_ext, valuation_extension⟩ := exists_valuation_extension_finrank_eq w₀ lam h_lam_nonneg alg_indep_result
  refine ⟨(alg_indep_and_adjoin_valuation_one w₀ lam h_lam_nonneg alg_indep_result).1, w, fun a => ?_, ?_⟩
  · have := h_lies_over_2 a
    simp only [surjective_valuation_structure.to_fin_conversion] at this ⊢
    rw [h_val_ext]
    exact this
  · rw [valuation_extension, hwt]
def valuation_restrict_scalars {E : IntermediateField κ L} (w : surjective_valuation_structure E L) : surjective_valuation_structure κ L :=
  ⟨w.val, w.surj, fun c hc => by
    have h1 : algebraMap κ E c ≠ 0 := by simpa using hc
    simpa using w.const (algebraMap κ E c) h1⟩

theorem valuation_ideal_iff_val_zero {E M : Type} [Field E] [Field M] [Algebra E M] (v : surjective_valuation_structure E M) (a : M) :
    a ∈ valuation_subring_of_valuation_reduction_valuation_roth v ↔ v.valuation_bound_by_exp a 0 := by
  rw [v.zero_iff_val_le_one]; exact Iff.rfl

theorem residue_map_eq_local_ring_residue_ideal {E M : Type} [Field E] [Field M] [Algebra E M] (v : surjective_valuation_structure E M) {a : M}
    (h : v.valuation_bound_by_exp a 0) : valuation_reduced_set v a = IsLocalRing.residue (valuation_subring_of_valuation_reduction_valuation_roth v) ⟨a, (valuation_ideal_iff_val_zero v a).2 h⟩ := by
  simp [valuation_reduced_set, (valuation_ideal_iff_val_zero v a).2 h]

theorem place_map_add {E M : Type} [Field E] [Field M] [Algebra E M] (v : surjective_valuation_structure E M) {a b : M}
    (ha : v.valuation_bound_by_exp a 0) (hb : v.valuation_bound_by_exp b 0) : valuation_reduced_set v (a + b) = valuation_reduced_set v a + valuation_reduced_set v b := by
  rw [residue_map_eq_local_ring_residue_ideal v ha, residue_map_eq_local_ring_residue_ideal v hb, residue_map_eq_local_ring_residue_ideal v (ha.add hb), ← map_add]
  rfl

theorem place_map_mul {E M : Type} [Field E] [Field M] [Algebra E M] (v : surjective_valuation_structure E M) {a b : M}
    (ha : v.valuation_bound_by_exp a 0) (hb : v.valuation_bound_by_exp b 0) : valuation_reduced_set v (a * b) = valuation_reduced_set v a * valuation_reduced_set v b := by
  have hab : v.valuation_bound_by_exp (a * b) 0 := by simpa using ha.mul hb
  rw [residue_map_eq_local_ring_residue_ideal v ha, residue_map_eq_local_ring_residue_ideal v hb, residue_map_eq_local_ring_residue_ideal v hab, ← map_mul]
  rfl

theorem place_map_zero {E M : Type} [Field E] [Field M] [Algebra E M] (v : surjective_valuation_structure E M) :
    valuation_reduced_set v (0 : M) = 0 := by
  rw [residue_map_eq_local_ring_residue_ideal v (v.zero_all 0)]; exact map_zero _

theorem place_map_one {E M : Type} [Field E] [Field M] [Algebra E M] (v : surjective_valuation_structure E M) :
    valuation_reduced_set v (1 : M) = 1 := by
  rw [residue_map_eq_local_ring_residue_ideal v v.one_val_nonneg]; exact map_one _

theorem place_map_finset_sum {E M τ : Type} [Field E] [Field M] [Algebra E M] (v : surjective_valuation_structure E M) (s : Finset τ)
    (f : τ → M) (hf : ∀ i ∈ s, v.valuation_bound_by_exp (f i) 0) : valuation_reduced_set v (∑ i ∈ s, f i) = ∑ i ∈ s, valuation_reduced_set v (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using place_map_zero v
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, place_map_add v (hf i (by simp))
      (surjective_valuation_structure.valuation_bound_by_exp.growth_bound_finset_sum fun k hk => hf k (by simp [hk])), ih fun k hk => hf k (by simp [hk])]

theorem place_map_algebra_map {E M : Type} [Field E] [Field M] [Algebra E M] (v : surjective_valuation_structure E M) (c : E) :
    valuation_reduced_set v (algebraMap E M c) = algebraMap E (approximation_data_structure_inner_product_convergence v) c := by
  rw [residue_map_eq_local_ring_residue_ideal v (v.algebraMap_val_nonneg c)]; rfl

theorem place_eq_zero_iff {E M : Type} [Field E] [Field M] [Algebra E M] (v : surjective_valuation_structure E M) {a : M}
    (ha : v.valuation_bound_by_exp a 0) : valuation_reduced_set v a = 0 ↔ v.valuation_bound_by_exp a 1 := by
  rw [residue_map_eq_local_ring_residue_ideal v ha, IsLocalRing.residue_eq_zero_iff, v.val_lt_one_iff_val_pos, IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff]
  constructor
  · intro hu
    by_contra hlt
    have h1 : v.val a = 1 := le_antisymm ((v.zero_iff_val_le_one).1 ha) (not_lt.1 hlt)
    have ha0 : a ≠ 0 := fun e => by simp [e] at h1
    apply hu
    refine ⟨⟨⟨a, (valuation_ideal_iff_val_zero v a).2 ha⟩, ⟨a⁻¹, ?_⟩, ?_, ?_⟩, rfl⟩
    · change v.val a⁻¹ ≤ 1
      rw [map_inv₀, h1, inv_one]
    · exact Subtype.ext (mul_inv_cancel₀ ha0)
    · exact Subtype.ext (inv_mul_cancel₀ ha0)
  · intro hlt hu
    obtain ⟨u, hu'⟩ := hu
    have h2 : ((u⁻¹ : (valuation_subring_of_valuation_reduction_valuation_roth v)ˣ) : valuation_subring_of_valuation_reduction_valuation_roth v).1 * a = 1 := by
      have e1 : a = ((u : valuation_subring_of_valuation_reduction_valuation_roth v)).1 := by rw [hu']
      rw [e1]; exact congrArg Subtype.val u.inv_mul
    have h3 : v.val (((u⁻¹ : (valuation_subring_of_valuation_reduction_valuation_roth v)ˣ) : valuation_subring_of_valuation_reduction_valuation_roth v).1) ≤ 1 := (((u⁻¹ : (valuation_subring_of_valuation_reduction_valuation_roth v)ˣ) : valuation_subring_of_valuation_reduction_valuation_roth v)).2
    have h4 := congrArg v.val h2
    rw [map_mul, map_one] at h4
    have : v.val (((u⁻¹ : (valuation_subring_of_valuation_reduction_valuation_roth v)ˣ) : valuation_subring_of_valuation_reduction_valuation_roth v).1) * v.val a < 1 := by
      calc _ ≤ v.val a := mul_le_of_le_one_left' h3
        _ < 1 := hlt
    exact absurd h4 (ne_of_lt this)

theorem place_restrict_valued_on_base {E : IntermediateField κ L} (w : surjective_valuation_structure E L) {k : L} (hk : k ∈ E) :
    (valuation_restrict_scalars w).valuation_bound_by_exp k 0 := by
  by_cases h0 : k = 0
  · simp [h0]
  rw [surjective_valuation_structure.zero_iff_val_le_one]
  exact le_of_eq (w.const ⟨k, hk⟩ fun e => h0 (congrArg Subtype.val e))

theorem place_restrict_valued_on_base_nonzero {E : IntermediateField κ L} (w : surjective_valuation_structure E L) {k : L} (hk : k ∈ E) (h0 : k ≠ 0) :
    (valuation_restrict_scalars w).val k = 1 :=
  w.const ⟨k, hk⟩ fun e => h0 (congrArg Subtype.val e)

def place_restrict_alg_hom {E : IntermediateField κ L} (w : surjective_valuation_structure E L) : E →ₐ[κ] approximation_data_structure_inner_product_convergence (valuation_restrict_scalars w) where
  toFun k := valuation_reduced_set (valuation_restrict_scalars w) k
  map_one' := place_map_one _
  map_mul' a b := place_map_mul _ (place_restrict_valued_on_base w a.2) (place_restrict_valued_on_base w b.2)
  map_zero' := place_map_zero _
  map_add' a b := place_map_add _ (place_restrict_valued_on_base w a.2) (place_restrict_valued_on_base w b.2)
  commutes' c := place_map_algebra_map _ c

theorem place_restrict_alg_hom_apply {E : IntermediateField κ L} (w : surjective_valuation_structure E L) (k : E) :
    place_restrict_alg_hom w k = valuation_reduced_set (valuation_restrict_scalars w) k := rfl

theorem alg_indep_preserved_under_place (lam : σ → L) (w : surjective_valuation_structure (adjoin κ (Set.range lam)) L)
    (hi : AlgebraicIndependent κ lam) : AlgebraicIndependent κ fun s => valuation_reduced_set (valuation_restrict_scalars w) (lam s) := by
  have h1 : AlgebraicIndependent κ
      (fun s => (⟨lam s, subset_adjoin _ _ ⟨s, rfl⟩⟩ : adjoin κ (Set.range lam))) := by
    apply AlgebraicIndependent.of_comp (adjoin κ (Set.range lam)).val
    exact hi
  have h2 := h1.map' (f := place_restrict_alg_hom w) (RingHom.injective _)
  have e : (⇑(place_restrict_alg_hom w) ∘ fun s => (⟨lam s, subset_adjoin _ _ ⟨s, rfl⟩⟩ : adjoin κ (Set.range lam))) =
      fun s => valuation_reduced_set (valuation_restrict_scalars w) (lam s) := by
    funext s
    exact place_restrict_alg_hom_apply w _
  rw [e] at h2
  exact h2

theorem place_adjoin_subset_adjoin_image (lam : σ → L) (w : surjective_valuation_structure (adjoin κ (Set.range lam)) L) {k : L}
    (hk : k ∈ adjoin κ (Set.range lam)) :
    valuation_reduced_set (valuation_restrict_scalars w) k ∈ adjoin κ (Set.range fun s => valuation_reduced_set (valuation_restrict_scalars w) (lam s)) := by
  induction hk using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨s, rfl⟩ := hx
    exact subset_adjoin _ _ ⟨s, rfl⟩
  | algebraMap c =>
    rw [place_map_algebra_map]
    exact IntermediateField.algebraMap_mem _ _
  | add x y hx hy ihx ihy =>
    rw [place_map_add _ (place_restrict_valued_on_base w hx) (place_restrict_valued_on_base w hy)]
    exact add_mem ihx ihy
  | inv x hx ih =>
    by_cases h0 : x = 0
    · rw [h0, inv_zero, place_map_zero]
      exact zero_mem _
    have hxi : x⁻¹ ∈ adjoin κ (Set.range lam) := inv_mem hx
    have e1 := place_map_mul (valuation_restrict_scalars w) (place_restrict_valued_on_base w hx)
      (place_restrict_valued_on_base w hxi)
    rw [mul_inv_cancel₀ h0, place_map_one] at e1
    rw [eq_inv_of_mul_eq_one_right e1.symm]
    exact inv_mem ih
  | mul x y hx hy ihx ihy =>
    rw [place_map_mul _ (place_restrict_valued_on_base w hx) (place_restrict_valued_on_base w hy)]
    exact mul_mem ihx ihy

theorem finite_dim_preserved_under_place (lam : σ → L) (w : surjective_valuation_structure (adjoin κ (Set.range lam)) L)
    (hfin : Module.Finite (adjoin κ (Set.range lam)) (approximation_data_structure_inner_product_convergence w)) :
    FiniteDimensional (adjoin κ (Set.range fun s => valuation_reduced_set (valuation_restrict_scalars w) (lam s)))
      (approximation_data_structure_inner_product_convergence (valuation_restrict_scalars w)) := by
  set S := adjoin κ (Set.range fun s => valuation_reduced_set (valuation_restrict_scalars w) (lam s))
  have hmem : ∀ k : adjoin κ (Set.range lam),
      (algebraMap (adjoin κ (Set.range lam)) (approximation_data_structure_inner_product_convergence w) k : approximation_data_structure_inner_product_convergence (valuation_restrict_scalars w)) ∈ S := by
    intro k
    have e1 : (algebraMap (adjoin κ (Set.range lam)) (approximation_data_structure_inner_product_convergence w) k : approximation_data_structure_inner_product_convergence (valuation_restrict_scalars w)) =
        valuation_reduced_set (valuation_restrict_scalars w) (k : L) := (place_map_algebra_map w k).symm
    rw [e1]
    exact place_adjoin_subset_adjoin_image lam w k.2
  obtain ⟨s, hs⟩ := hfin.fg_top
  refine ⟨⟨s, ?_⟩⟩
  rw [eq_top_iff]
  rintro m -
  have hm : m ∈ Submodule.span (adjoin κ (Set.range lam)) (s : Set (approximation_data_structure_inner_product_convergence w)) := by rw [hs]; trivial
  induction hm using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul k x _ hx =>
    convert Submodule.smul_mem _ (⟨_, hmem k⟩ : S) hx using 1
    exact Algebra.smul_def (A := approximation_data_structure_inner_product_convergence w) k x

theorem adjoin_is_algebraic_reduction_valuation_roth_3 {F M τ : Type} [Field F] [Field M] [Algebra F M] (μ : τ → M) :
    Algebra.IsAlgebraic (Algebra.adjoin F (Set.range fun i => (⟨μ i, subset_adjoin F _ ⟨i, rfl⟩⟩ :
      IntermediateField.adjoin F (Set.range μ)))) (IntermediateField.adjoin F (Set.range μ)) := by
  set E := IntermediateField.adjoin F (Set.range μ)
  set μ' : τ → E := fun i => ⟨μ i, subset_adjoin F _ ⟨i, rfl⟩⟩
  have htop : IntermediateField.adjoin F (Set.range μ') = ⊤ := by
    rw [eq_top_iff]
    intro e _
    have h1 : (e : M) ∈ (IntermediateField.adjoin F (Set.range μ')).map E.val := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]
      exact e.2
    obtain ⟨e', coroot_commutes_with_other_e, hee⟩ := h1
    have : e' = e := Subtype.ext hee
    rw [← this]; exact coroot_commutes_with_other_e
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
  refine ⟨fun e => ?_⟩
  have he : e ∈ IntermediateField.adjoin F (Set.range μ') := by rw [htop]; trivial
  exact (isAlgebraic_algebraMap (⟨e, he⟩ : IntermediateField.adjoin F (Set.range μ')))

theorem transcendence_degree_equality_reduction_valuation_roth {M τ ρ : Type} [Field M] [Algebra κ M] [Finite τ] [Finite ρ]
    (F : IntermediateField κ M) (μ : τ → M) (lm : ρ → M) (hlm : AlgebraicIndependent κ lm)
    (hmem : ∀ s, lm s ∈ IntermediateField.adjoin F (Set.range μ))
    (hcard : Algebra.trdeg κ F + Cardinal.mk τ ≤ Cardinal.mk ρ) :
    AlgebraicIndependent F μ ∧ Algebra.trdeg κ F + Cardinal.mk τ = Cardinal.mk ρ := by
  set E := IntermediateField.adjoin F (Set.range μ)
  set μ' : τ → E := fun i => ⟨μ i, subset_adjoin F _ ⟨i, rfl⟩⟩
  have := adjoin_is_algebraic_reduction_valuation_roth_3 (F := F) μ
  have : FaithfulSMul F E := (faithfulSMul_iff_algebraMap_injective F E).2 (algebraMap F E).injective
  have h1 : Algebra.trdeg F E ≤ Cardinal.mk τ :=
    (Algebra.IsAlgebraic.trdeg_le_cardinalMk F (Set.range μ')).trans Cardinal.mk_range_le
  set rho_to_e_map : ρ → E := fun s => ⟨lm s, hmem s⟩
  have h_alg_indep : AlgebraicIndependent κ rho_to_e_map := by
    have : lm = (E.val.restrictScalars κ) ∘ rho_to_e_map := rfl
    rw [this] at hlm
    exact hlm.of_comp
  have h2 : Cardinal.mk ρ ≤ Algebra.trdeg κ E := h_alg_indep.cardinalMk_le_trdeg
  have h3 : Algebra.trdeg κ F + Algebra.trdeg F E = Algebra.trdeg κ E := by
    have : FaithfulSMul κ F := (faithfulSMul_iff_algebraMap_injective κ F).2 (algebraMap κ F).injective
    have : FaithfulSMul F E := (faithfulSMul_iff_algebraMap_injective F E).2 (algebraMap F E).injective
    exact trdeg_add_eq κ F (A := E)
  obtain ⟨r, hr⟩ := Cardinal.lt_aleph0.1 (Cardinal.mk_lt_aleph0 (α := ρ))
  obtain ⟨t, ht⟩ := Cardinal.lt_aleph0.1 (Cardinal.mk_lt_aleph0 (α := τ))
  have hF : Algebra.trdeg κ F < Cardinal.aleph0 :=
    lt_of_le_of_lt (le_self_add.trans hcard) (Cardinal.mk_lt_aleph0)
  have hE : Algebra.trdeg F E < Cardinal.aleph0 := lt_of_le_of_lt h1 Cardinal.mk_lt_aleph0
  obtain ⟨f, hf⟩ := Cardinal.lt_aleph0.1 hF
  obtain ⟨e, he⟩ := Cardinal.lt_aleph0.1 hE
  rw [hr, ht, hf] at hcard
  rw [he, ht] at h1
  rw [hr, ← h3, hf, he] at h2
  norm_cast at hcard h1 h2
  have het : e = t := by omega
  refine ⟨?_, by rw [hr, ht, hf]; norm_cast; omega⟩
  have hle : Cardinal.mk τ ≤ Algebra.trdeg F E := by rw [ht, he, het]
  have hB := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite F μ' hle
  have : FaithfulSMul F E := (faithfulSMul_iff_algebraMap_injective F E).2 (algebraMap F E).injective
  exact hB.1.map' (f := E.val) Subtype.val_injective

theorem trdeg_eq_cardinal_of_alg_indep_gen {A M τ : Type} [Field A] [Field M] [Finite τ] (f : A →+* M) (μ : τ → M)
    (hμ : AlgebraicIndependent f.fieldRange μ) (hgen : Subfield.closure (Set.range f ∪ Set.range μ) = ⊤) :
    Algebra.trdeg f.fieldRange M = Cardinal.mk τ := by
  set F := f.fieldRange
  have htop : IntermediateField.adjoin F (Set.range μ) = ⊤ := by
    rw [eq_top_iff]
    intro e _
    have h : Subfield.closure (Set.range f ∪ Set.range μ) ≤ (IntermediateField.adjoin F (Set.range μ)).toSubfield := by
      rw [Subfield.closure_le]
      rintro y (⟨a, rfl⟩ | ⟨i, rfl⟩)
      · exact (IntermediateField.adjoin F (Set.range μ)).algebraMap_mem ⟨f a, ⟨a, rfl⟩⟩
      · exact IntermediateField.subset_adjoin F _ ⟨i, rfl⟩
    exact h (by rw [hgen]; trivial)
  have halg : Algebra.IsAlgebraic (Algebra.adjoin F (Set.range μ)) M := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    refine ⟨fun e => ?_⟩
    have he : e ∈ IntermediateField.adjoin F (Set.range μ) := by rw [htop]; trivial
    exact (isAlgebraic_algebraMap (⟨e, he⟩ : IntermediateField.adjoin F (Set.range μ)))
  have hB := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite F μ hμ.cardinalMk_le_trdeg
  exact hB.cardinalMk_eq_trdeg.symm

theorem alg_indep_ring_hom_equiv_alg_hom {A M τ : Type} [Field A] [Field M] [Algebra κ A] [Algebra κ M] (f : A →ₐ[κ] M)
    (μ : τ → M) : AlgebraicIndependent f.fieldRange μ ↔ AlgebraicIndependent f.toRingHom.fieldRange μ := Iff.rfl

theorem riemann_roots_alg_indep_trdeg {π : σ → Fin l.length} (hx : fiber_partition_property l π x) (h : relation_system_structure j.toRingHom π x lam)
    (ht : Algebra.trdeg κ Φ = (l.length + 1 : ℕ)) (hi : AlgebraicIndependent κ lam)
    (w : surjective_valuation_structure (adjoin κ (Set.range lam)) L) (v : surjective_valuation_structure κ Φ) (e : ℕ) (hL : ramification_index_def j (valuation_restrict_scalars w) v e)
    (ψ : approximation_data_structure_inner_product_convergence v →ₐ[κ] approximation_data_structure_inner_product_convergence (valuation_restrict_scalars w))
    (hψ : ∀ a, ψ (valuation_reduced_set v a) = valuation_reduced_set (valuation_restrict_scalars w) (j a)) (b : Fin l.length → σ)
    (hb : ∀ i, π (b i) = i ∧ x (b i) ≠ 0 ∧ v.to_fin_conversion (x (b i)) = -valuation_log_sup v (l.get i)) :
    (∀ i, ∑ s with π s = i, valuation_reduced_set (valuation_restrict_scalars w) (lam s) *
      ψ (valuation_reduced_set v (x s * v.pair_AD_satisfies ^ valuation_log_sup v (l.get i))) = 0) ∧
    AlgebraicIndependent ψ.fieldRange (fun s : {s // s ∉ Set.range b} => valuation_reduced_set (valuation_restrict_scalars w) (lam s)) ∧
    Algebra.trdeg κ ψ.fieldRange + Cardinal.mk {s // s ∉ Set.range b} = Fintype.card σ := by
  have h_valuation_bound_11 : ∀ s, (valuation_restrict_scalars w).valuation_bound_by_exp (lam s) 0 := fun s => place_restrict_valued_on_base w (subset_adjoin _ _ ⟨s, rfl⟩)
  have h_mem_list : ∀ s, x s ∈ l.get (π s) := by
    intro s
    have h' : x s ∈ x '' {s' | π s' = π s} := ⟨s, rfl, rfl⟩
    rw [hx (π s)] at h'
    exact h'
  have hyv : ∀ s, v.valuation_bound_by_exp (x s * v.pair_AD_satisfies ^ valuation_log_sup v (l.get (π s))) 0 := by
    intro s
    have h1 := span_val_ge_neg_gauge v (Submodule.subset_span (h_mem_list s))
    have h2 : v.valuation_bound_by_exp (v.pair_AD_satisfies ^ valuation_log_sup v (l.get (π s))) (valuation_log_sup v (l.get (π s))) := by
      rw [v.le_valuation_iff_int (zpow_ne_zero _ v.preimage_of_exp_neg_one_ne_zero), v.valuation_pow_int_valuation_log_properties, v.log_valuation_of_preimage_eq_one, mul_one]
    simpa using h1.mul h2
  have hyw : ∀ a, v.valuation_bound_by_exp a 0 → (valuation_restrict_scalars w).valuation_bound_by_exp (j a) 0 := by
    intro a ha
    by_cases a0 : a = 0
    · simp [a0]
    rw [(valuation_restrict_scalars w).le_valuation_iff_int ((map_ne_zero j).2 a0), hL.2 a]
    rw [v.le_valuation_iff_int a0] at ha
    exact mul_nonneg (by positivity) ha
  have hrel : ∀ i, ∑ s with π s = i, valuation_reduced_set (valuation_restrict_scalars w) (lam s) * ψ (valuation_reduced_set v (x s * v.pair_AD_satisfies ^ valuation_log_sup v (l.get i))) = 0 := by
    intro i
    have h0 := h.rel i
    have h1 : ∑ s with π s = i, lam s * j (x s * v.pair_AD_satisfies ^ valuation_log_sup v (l.get i)) = 0 := by
      have k_nonneg : ∑ s with π s = i, lam s * j (x s) = 0 := by
        rw [← h0]
        exact Finset.sum_congr (by ext; simp) (fun _ _ => rfl)
      simp_rw [map_mul, ← mul_assoc]
      rw [← Finset.sum_mul, k_nonneg, zero_mul]
    have const_fn_bound : ∀ s ∈ Finset.univ.filter (fun s => π s = i), v.valuation_bound_by_exp (x s * v.pair_AD_satisfies ^ valuation_log_sup v (l.get i)) 0 := by
      intro s hs
      have hs' : π s = i := (Finset.mem_filter.1 hs).2
      have := hyv s
      rwa [hs'] at this
    have h2 := congrArg (valuation_reduced_set (valuation_restrict_scalars w)) h1
    rw [place_map_finset_sum _ _ _ (fun s hs => by simpa using (h_valuation_bound_11 s).mul (hyw _ (const_fn_bound s hs))),
      place_map_zero] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [place_map_mul _ (h_valuation_bound_11 s) (hyw _ (const_fn_bound s hs)), hψ]
  have hyb : ∀ i, ψ (valuation_reduced_set v (x (b i) * v.pair_AD_satisfies ^ valuation_log_sup v (l.get i))) ≠ 0 := by
    intro i
    have hy0 : v.valuation_bound_by_exp (x (b i) * v.pair_AD_satisfies ^ valuation_log_sup v (l.get i)) 0 := by
      have := hyv (b i)
      rwa [(hb i).1] at this
    rw [map_ne_zero, Ne, place_eq_zero_iff v hy0,
      v.le_valuation_iff_int (mul_ne_zero (hb i).2.1 (zpow_ne_zero _ v.preimage_of_exp_neg_one_ne_zero)),
      v.valuation_mul_eq_add_valuation_log_properties (hb i).2.1 (zpow_ne_zero _ v.preimage_of_exp_neg_one_ne_zero), v.valuation_pow_int_valuation_log_properties, v.log_valuation_of_preimage_eq_one, (hb i).2.2]
    omega
  have b_injective : Function.Injective b := fun i i' e' => by
    rw [← (hb i).1, ← (hb i').1, e']
  have hmem : ∀ s, valuation_reduced_set (valuation_restrict_scalars w) (lam s) ∈ IntermediateField.adjoin ψ.fieldRange
      (Set.range fun s : {s // s ∉ Set.range b} => valuation_reduced_set (valuation_restrict_scalars w) (lam s)) := by
    intro s
    by_cases hs : s ∈ Set.range b
    · obtain ⟨i, rfl⟩ := hs
      have hr := hrel i
      have main_hypothesis_chain_two_unconditional : b i ∈ Finset.univ.filter (fun s => π s = i) := by simp [(hb i).1]
      rw [← Finset.add_sum_erase _ _ main_hypothesis_chain_two_unconditional] at hr
      have hc := hyb i
      have e1 : valuation_reduced_set (valuation_restrict_scalars w) (lam (b i)) = -(∑ s ∈ (Finset.univ.filter fun s => π s = i).erase (b i),
          valuation_reduced_set (valuation_restrict_scalars w) (lam s) * ψ (valuation_reduced_set v (x s * v.pair_AD_satisfies ^ valuation_log_sup v (l.get i)))) /
          ψ (valuation_reduced_set v (x (b i) * v.pair_AD_satisfies ^ valuation_log_sup v (l.get i))) := by
        rw [eq_div_iff hc]
        linear_combination hr
      rw [e1]
      have h_measurable_2 : ∀ z, ψ z ∈ IntermediateField.adjoin ψ.fieldRange
          (Set.range fun s : {s // s ∉ Set.range b} => valuation_reduced_set (valuation_restrict_scalars w) (lam s)) := fun z =>
        (IntermediateField.adjoin ψ.fieldRange _).algebraMap_mem ⟨ψ z, AlgHom.mem_fieldRange.2 ⟨z, rfl⟩⟩
      refine div_mem (neg_mem (sum_mem fun s hs' => mul_mem ?_ (h_measurable_2 _))) (h_measurable_2 _)
      have hs1 := Finset.mem_erase.1 hs'
      have pfaffian_as_determinant_of_submatrix : π s = i := (Finset.mem_filter.1 hs1.2).2
      have h_unit_valuation_2 : s ∉ Set.range b := by
        rintro ⟨i', rfl⟩
        rw [(hb i').1] at pfaffian_as_determinant_of_submatrix
        exact hs1.1 (by rw [pfaffian_as_determinant_of_submatrix])
      exact IntermediateField.subset_adjoin _ _ ⟨⟨s, h_unit_valuation_2⟩, rfl⟩
    · exact IntermediateField.subset_adjoin _ _ ⟨⟨s, hs⟩, rfl⟩
  have witness_3 : Cardinal.mk {s // s ∉ Set.range b} + l.length = Fintype.card σ := by
    rw [Cardinal.mk_fintype, Fintype.card_subtype_compl, Set.card_range_of_injective b_injective, Fintype.card_fin]
    have : l.length ≤ Fintype.card σ := by
      simpa using Fintype.card_le_of_injective b b_injective
    norm_cast
    omega
  have spectrum_map_composition_2 : Algebra.trdeg κ ψ.fieldRange ≤ Algebra.trdeg κ (approximation_data_structure_inner_product_convergence v) :=
    trdeg_le_of_surjective ψ.rangeRestrict ψ.rangeRestrict_surjective
  have zmod_two_2 : Algebra.trdeg κ (approximation_data_structure_inner_product_convergence v) ≤ l.length := by
    have := trdeg_subfield_succ_le v
    rw [ht] at this
    push_cast at this
    exact Cardinal.add_one_le_add_one_iff.1 this
  have hcard : Algebra.trdeg κ ψ.fieldRange + Cardinal.mk {s // s ∉ Set.range b} ≤ Cardinal.mk σ := by
    rw [Cardinal.mk_fintype σ, ← witness_3, add_comm (Cardinal.mk _)]
    gcongr
    exact spectrum_map_composition_2.trans zmod_two_2
  obtain ⟨hind, heq⟩ := transcendence_degree_equality_reduction_valuation_roth ψ.fieldRange _ _ (alg_indep_preserved_under_place lam w hi) hmem hcard
  exact ⟨hrel, hind, by rw [heq, Cardinal.mk_fintype]⟩

theorem mem_maximal_ideal_iff_val_zero {E M : Type} [Field E] [Field M] [Algebra E M] (w : surjective_valuation_structure E M) (a : M) :
    a ∈ valuation_subring_of_valuation_reduction_valuation_roth w ↔ w.valuation_bound_by_exp a 0 := by
  rw [w.zero_iff_val_le_one]; exact Valuation.mem_valuationSubring_iff _ _

theorem residue_map_eq_reduction_valuation_roth_3 {E M : Type} [Field E] [Field M] [Algebra E M] (w : surjective_valuation_structure E M) (a : valuation_subring_of_valuation_reduction_valuation_roth w) :
    valuation_reduced_set w (a : M) = IsLocalRing.residue (valuation_subring_of_valuation_reduction_valuation_roth w) a := by
  simp [valuation_reduced_set, a.2]

theorem residue_map_add_reduction_valuation_roth_3 {E M : Type} [Field E] [Field M] [Algebra E M] (w : surjective_valuation_structure E M) {a b : M}
    (ha : w.valuation_bound_by_exp a 0) (hb : w.valuation_bound_by_exp b 0) : valuation_reduced_set w (a + b) = valuation_reduced_set w a + valuation_reduced_set w b := by
  have ha' := (mem_maximal_ideal_iff_val_zero w a).2 ha
  have hb' := (mem_maximal_ideal_iff_val_zero w b).2 hb
  have := residue_map_eq_reduction_valuation_roth_3 w (⟨a, ha'⟩ + ⟨b, hb'⟩)
  rw [map_add, ← residue_map_eq_reduction_valuation_roth_3 w ⟨a, ha'⟩, ← residue_map_eq_reduction_valuation_roth_3 w ⟨b, hb'⟩] at this
  simpa using this

theorem residue_map_mul_reduction_valuation_roth_3 {E M : Type} [Field E] [Field M] [Algebra E M] (w : surjective_valuation_structure E M) {a b : M}
    (ha : w.valuation_bound_by_exp a 0) (hb : w.valuation_bound_by_exp b 0) : valuation_reduced_set w (a * b) = valuation_reduced_set w a * valuation_reduced_set w b := by
  have ha' := (mem_maximal_ideal_iff_val_zero w a).2 ha
  have hb' := (mem_maximal_ideal_iff_val_zero w b).2 hb
  have := residue_map_eq_reduction_valuation_roth_3 w (⟨a, ha'⟩ * ⟨b, hb'⟩)
  rw [map_mul, ← residue_map_eq_reduction_valuation_roth_3 w ⟨a, ha'⟩, ← residue_map_eq_reduction_valuation_roth_3 w ⟨b, hb'⟩] at this
  simpa using this

theorem residue_map_algebra_map {E M : Type} [Field E] [Field M] [Algebra E M] (w : surjective_valuation_structure E M) (c : E) :
    valuation_reduced_set w (algebraMap E M c) = algebraMap E (approximation_data_structure_inner_product_convergence w) c := by
  rw [residue_map_eq_reduction_valuation_roth_3 w ⟨algebraMap E M c, k_in_integral_closure_range w c⟩]; rfl

theorem residue_zero_iff_unit {E M : Type} [Field E] [Field M] [Algebra E M] (w : surjective_valuation_structure E M) {a : M}
    (ha : w.valuation_bound_by_exp a 0) : valuation_reduced_set w a = 0 ↔ w.valuation_bound_by_exp a 1 := by
  have ha' := (mem_maximal_ideal_iff_val_zero w a).2 ha
  rw [residue_map_eq_reduction_valuation_roth_3 w ⟨a, ha'⟩, IsLocalRing.residue_eq_zero_iff, w.val_lt_one_iff_val_pos]
  exact Valuation.mem_maximalIdeal_iff (v := w.val)

theorem residue_map_finset_sum_reduction_valuation_roth_3 {E M τ : Type} [Field E] [Field M] [Algebra E M] (w : surjective_valuation_structure E M) (s : Finset τ)
    (f : τ → M) (hf : ∀ i ∈ s, w.valuation_bound_by_exp (f i) 0) : valuation_reduced_set w (∑ i ∈ s, f i) = ∑ i ∈ s, valuation_reduced_set w (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using residue_map_eq_reduction_valuation_roth_3 w 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, residue_map_add_reduction_valuation_roth_3 w (hf i (by simp))
      (surjective_valuation_structure.valuation_bound_by_exp.growth_bound_finset_sum fun j hj => hf j (by simp [hj])), ih fun j hj => hf j (by simp [hj])]

theorem aeval_in_maximal_ideal {E M : Type} [Field E] [Field M] [Algebra E M] (w : surjective_valuation_structure E M) {t : M}
    (ht : w.valuation_bound_by_exp t 0) (p : Polynomial E) : w.valuation_bound_by_exp (Polynomial.aeval t p) 0 := by
  induction p using Polynomial.induction_on with
  | C a => simpa using w.algebraMap_val_nonneg a
  | add p q hp hq => simpa using hp.add hq
  | monomial n a h =>
    have := h.mul ht
    simpa [pow_succ, mul_assoc] using this

theorem aeval_unit_residue_eq_coeff_zero {E M : Type} [Field E] [Field M] [Algebra E M] (w : surjective_valuation_structure E M) {t : M}
    (ht : w.valuation_bound_by_exp t 1) (p : Polynomial E) : valuation_reduced_set w (Polynomial.aeval t p) = algebraMap E (approximation_data_structure_inner_product_convergence w) (p.coeff 0) := by
  have height_of_finite_family_nonneg : w.valuation_bound_by_exp t 0 := ht.mono (by norm_num)
  have hp : Polynomial.aeval t p = t * Polynomial.aeval t p.divX + algebraMap E M (p.coeff 0) := by
    calc Polynomial.aeval t p = Polynomial.aeval t (Polynomial.X * p.divX + Polynomial.C (p.coeff 0)) := by
          rw [Polynomial.X_mul_divX_add]
      _ = _ := by rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
  have h1 : w.valuation_bound_by_exp (t * Polynomial.aeval t p.divX) 1 := by
    simpa using ht.mul (aeval_in_maximal_ideal w height_of_finite_family_nonneg p.divX)
  rw [hp, residue_map_add_reduction_valuation_roth_3 w (h1.mono (by norm_num)) (w.algebraMap_val_nonneg _),
    (residue_zero_iff_unit w (h1.mono (by norm_num))).2 h1, zero_add, residue_map_algebra_map]

theorem uniformizer_transcendental_reduction_valuation_roth {E M : Type} [Field E] [Field M] [Algebra E M] (w : surjective_valuation_structure E M) :
    Transcendental E w.pair_AD_satisfies := by
  intro halg
  have tau_maps_into_o : w.pair_AD_satisfies⁻¹ ∈ IntermediateField.adjoin E {w.pair_AD_satisfies} :=
    inv_mem (IntermediateField.mem_adjoin_simple_self E w.pair_AD_satisfies)
  have hmem : w.pair_AD_satisfies⁻¹ ∈ (IntermediateField.adjoin E {w.pair_AD_satisfies}).toSubalgebra := tau_maps_into_o
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg,
    Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨p, hp⟩ := hmem
  have h0 : w.valuation_bound_by_exp w.pair_AD_satisfies 0 := (w.le_valuation_iff_int w.preimage_of_exp_neg_one_ne_zero).2 (by simp)
  have := aeval_in_maximal_ideal w h0 p
  rw [show Polynomial.aeval w.pair_AD_satisfies p = w.pair_AD_satisfies⁻¹ from hp, w.le_valuation_iff_int (inv_ne_zero w.preimage_of_exp_neg_one_ne_zero)] at this
  simp at this

theorem poly_factor_X_pow {E : Type} [Field E] (p : Polynomial E) (hp : p ≠ 0) :
    ∃ (n : ℕ) (q : Polynomial E), p = Polynomial.X ^ n * q ∧ q.coeff 0 ≠ 0 := by
  obtain ⟨q, hq, hnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  refine ⟨_, q, by simpa using hq, ?_⟩
  intro h
  exact hnd (by simpa using Polynomial.X_dvd_iff.2 h)

theorem aeval_uniformizer_nonzero_val_zero {E M : Type} [Field E] [Field M] [Algebra E M] (w : surjective_valuation_structure E M) (q : Polynomial E)
    (hq : q.coeff 0 ≠ 0) : Polynomial.aeval w.pair_AD_satisfies q ≠ 0 ∧ w.to_fin_conversion (Polynomial.aeval w.pair_AD_satisfies q) = 0 ∧
      valuation_reduced_set w (Polynomial.aeval w.pair_AD_satisfies q) = algebraMap E (approximation_data_structure_inner_product_convergence w) (q.coeff 0) := by
  have ht : w.valuation_bound_by_exp w.pair_AD_satisfies 1 := (w.le_valuation_iff_int w.preimage_of_exp_neg_one_ne_zero).2 (by simp)
  have hr := aeval_unit_residue_eq_coeff_zero w ht q
  have kernel_nonzero : algebraMap E (approximation_data_structure_inner_product_convergence w) (q.coeff 0) ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ (algebraMap E (approximation_data_structure_inner_product_convergence w)).injective]; exact hq
  have h0 := aeval_in_maximal_ideal w (ht.mono (by norm_num)) q
  have h1 : ¬ w.valuation_bound_by_exp (Polynomial.aeval w.pair_AD_satisfies q) 1 := by
    rw [← residue_zero_iff_unit w h0, hr]; exact kernel_nonzero
  have hz : Polynomial.aeval w.pair_AD_satisfies q ≠ 0 := fun e => h1 (by rw [e]; exact w.zero_all 1)
  refine ⟨hz, ?_, hr⟩
  rw [w.le_valuation_iff_int hz] at h0 h1
  omega

theorem adjoin_uniformizer_residue_in_base {E M : Type} [Field E] [Field M] [Algebra E M] (w : surjective_valuation_structure E M) {z : M}
    (hz : z ∈ IntermediateField.adjoin E {w.pair_AD_satisfies}) (h0 : w.valuation_bound_by_exp z 0) : ∃ c : E, valuation_reduced_set w z = algebraMap E (approximation_data_structure_inner_product_convergence w) c := by
  have h_transfer_zero : valuation_reduced_set w 0 = 0 := by simpa using residue_map_eq_reduction_valuation_roth_3 w 0
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff E _).1 hz
  by_cases hs : s = 0
  · exact ⟨0, by simp [hs, h_transfer_zero]⟩
  by_cases hr : r = 0
  · exact ⟨0, by simp [hr, h_transfer_zero]⟩
  obtain ⟨a, r1, rfl, hr1⟩ := poly_factor_X_pow r hr
  obtain ⟨b, s1, rfl, hs1⟩ := poly_factor_X_pow s hs
  simp only [map_mul, map_pow, Polynomial.aeval_X] at h0 ⊢
  obtain ⟨hR, h_val_zero, h_size_bound_4⟩ := aeval_uniformizer_nonzero_val_zero w r1 hr1
  obtain ⟨hS, hSo, map_r_eq_s⟩ := aeval_uniformizer_nonzero_val_zero w s1 hs1
  set t := w.pair_AD_satisfies
  set R := Polynomial.aeval t r1
  set S := Polynomial.aeval t s1
  have ht : t ≠ 0 := w.preimage_of_exp_neg_one_ne_zero
  have hto : w.to_fin_conversion t = 1 := w.log_valuation_of_preimage_eq_one
  have hnum : t ^ a * R ≠ 0 := mul_ne_zero (pow_ne_zero _ ht) hR
  have hden : t ^ b * S ≠ 0 := mul_ne_zero (pow_ne_zero _ ht) hS
  have add_order_eq_n : w.to_fin_conversion (t ^ a * R / (t ^ b * S)) = (a : ℤ) - b := by
    rw [w.valuation_div_eq_sub hnum hden, w.valuation_mul_eq_add_valuation_log_properties (pow_ne_zero _ ht) hR, w.valuation_mul_eq_add_valuation_log_properties (pow_ne_zero _ ht) hS, w.order_of_power_lower_bound,
      w.order_of_power_lower_bound, hto, h_val_zero, hSo]; ring
  have norm_nonneg_z : t ^ a * R / (t ^ b * S) ≠ 0 := div_ne_zero hnum hden
  have independent_on_Z := (w.le_valuation_iff_int norm_nonneg_z).1 h0
  rw [add_order_eq_n] at independent_on_Z
  rcases Nat.lt_or_ge b a with hab | hab
  · refine ⟨0, ?_⟩
    rw [map_zero, residue_zero_iff_unit w h0, w.le_valuation_iff_int norm_nonneg_z, add_order_eq_n]
    omega
  · have hab' : a = b := by omega
    subst hab'
    have hq : t ^ a * R / (t ^ a * S) = R / S := by
      rw [mul_div_mul_left _ _ (pow_ne_zero _ ht)]
    rw [hq] at h0 ⊢
    refine ⟨r1.coeff 0 / s1.coeff 0, ?_⟩
    have hS0 : w.valuation_bound_by_exp S 0 := (w.le_valuation_iff_int hS).2 (by omega)
    have hmul := residue_map_mul_reduction_valuation_roth_3     w h0 hS0
    rw [div_mul_cancel₀ _ hS, h_size_bound_4, map_r_eq_s] at hmul
    have kernel_nonzero : algebraMap E (approximation_data_structure_inner_product_convergence w) (s1.coeff 0) ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (algebraMap E (approximation_data_structure_inner_product_convergence w)).injective]; exact hs1
    rw [map_div₀, hmul, mul_div_cancel_right₀ _ kernel_nonzero]

theorem linear_independent_adjoin_of_val_zero {E M τ : Type} [Field E] [Field M] [Algebra E M] [Fintype τ] (w : surjective_valuation_structure E M)
    (u : τ → M) (hu : ∀ i, w.valuation_bound_by_exp (u i) 0) (hli : LinearIndependent E fun i => valuation_reduced_set w (u i)) :
    LinearIndependent (IntermediateField.adjoin E {w.pair_AD_satisfies}) u := by
  have h_transfer_zero : valuation_reduced_set w 0 = 0 := by simpa using residue_map_eq_reduction_valuation_roth_3 w 0
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra kernel_nonzero
  push Not at kernel_nonzero
  obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ := kernel_nonzero
  set S := Finset.univ.filter fun i => g i ≠ 0
  have nonempty_set : S.Nonempty := ⟨i0, by simp [S, kernel_preservation_bounded_height_polynomials_and_eigenform_exi]⟩
  obtain ⟨choice_I2_lower_bound, h_min_image_3, exists_orthogonal_nilpotent_element⟩ := S.exists_min_image (fun i => w.to_fin_conversion (g i : M)) nonempty_set
  have hg1 : (g choice_I2_lower_bound : M) ≠ 0 := by
    have := (Finset.mem_filter.1 h_min_image_3).2
    exact fun e => this (Subtype.ext e)
  set d : τ → M := fun i => (g i : M) / (g choice_I2_lower_bound : M)
  have hd_mem : ∀ i, d i ∈ IntermediateField.adjoin E {w.pair_AD_satisfies} := fun i => div_mem (g i).2 (g choice_I2_lower_bound).2
  have moller_character_formula : ∀ i, w.valuation_bound_by_exp (d i) 0 := by
    intro i
    by_cases hgi : (g i : M) = 0
    · simp [d, hgi]
    · have inv_mul_cancel_5 : g i ≠ 0 := fun e => hgi (by simp [e])
      rw [w.le_valuation_iff_int (div_ne_zero hgi hg1), w.valuation_div_eq_sub hgi hg1]
      have := exists_orthogonal_nilpotent_element i (by simp [S, inv_mul_cancel_5])
      omega
  have hg' : ∑ i, (g i : M) * u i = 0 := by
    simpa [Algebra.smul_def] using hg
  have hsum : ∑ i, d i * u i = 0 := by
    calc ∑ i, d i * u i = (∑ i, (g i : M) * u i) / (g choice_I2_lower_bound : M) := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun i _ => by simp only [d]; ring
      _ = 0 := by rw [hg', zero_div]
  choose c hc using fun i => adjoin_uniformizer_residue_in_base w (hd_mem i) (moller_character_formula i)
  have hr := residue_map_finset_sum_reduction_valuation_roth_3 w Finset.univ (fun i => d i * u i) (fun i _ => by
    simpa using (moller_character_formula i).mul (hu i))
  rw [hsum, h_transfer_zero] at hr
  have h_main_bound : ∑ i, c i • valuation_reduced_set w (u i) = 0 := by
    rw [hr]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, ← hc i, residue_map_mul_reduction_valuation_roth_3 w (moller_character_formula i) (hu i)]
  have hc1 := Fintype.linearIndependent_iff.1 hli c h_main_bound choice_I2_lower_bound
  have moller_column_decomposition : d choice_I2_lower_bound = algebraMap E M 1 := by simp [d, div_self hg1]
  have := hc choice_I2_lower_bound
  rw [moller_column_decomposition, residue_map_algebra_map, hc1, map_one, map_zero] at this
  exact one_ne_zero this

theorem module_finite_trdeg_one {E M : Type} [Field E] [Field M] [Algebra E M] [Algebra.EssFiniteType E M]
    (pred_trace : Algebra.trdeg E M = 1) (w : surjective_valuation_structure E M) : Module.Finite E (approximation_data_structure_inner_product_convergence w) := by
  have product_valuation_bound_relation_valuation_construction : IsTranscendenceBasis E (fun _ : Unit => w.pair_AD_satisfies) := by
    apply AlgebraicIndependent.isTranscendenceBasis_of_trdeg_le_of_finite
    · exact algebraicIndependent_unique_type_iff.2 (uniformizer_transcendental_reduction_valuation_roth w)
    · rw [pred_trace]; simp
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin E {w.pair_AD_satisfies}) M := by
    have := product_valuation_bound_relation_valuation_construction.isAlgebraic_field
    rwa [Set.range_const] at this
  have : Algebra.EssFiniteType (IntermediateField.adjoin E {w.pair_AD_satisfies}) M :=
    Algebra.EssFiniteType.of_comp E _ M
  have : Module.Finite (IntermediateField.adjoin E {w.pair_AD_satisfies}) M := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have hle : Module.rank E (approximation_data_structure_inner_product_convergence w) ≤ Module.finrank (IntermediateField.adjoin E {w.pair_AD_satisfies}) M := by
    apply rank_le
    intro s hs
    have hsurj : ∀ r : approximation_data_structure_inner_product_convergence w, ∃ a : valuation_subring_of_valuation_reduction_valuation_roth w, IsLocalRing.residue (valuation_subring_of_valuation_reduction_valuation_roth w) a = r := fun r =>
      IsLocalRing.residue_surjective r
    choose lift hlift using hsurj
    have hu : ∀ i : s, w.valuation_bound_by_exp (lift i : M) 0 := fun i => (mem_maximal_ideal_iff_val_zero w _).1 (lift i).2
    have h_main_bound : (fun i : s => valuation_reduced_set w (lift i : M)) = fun i : s => (i : approximation_data_structure_inner_product_convergence w) := by
      ext i; rw [residue_map_eq_reduction_valuation_roth_3, hlift]
    have hli := linear_independent_adjoin_of_val_zero w (fun i : s => (lift i : M)) hu (by rw [h_main_bound]; exact hs)
    have := hli.fintype_card_le_finrank
    simpa using this
  exact Module.rank_lt_aleph0_iff.1 (hle.trans_lt Cardinal.natCast_lt_aleph0)

theorem wt_equals_finrank {π : σ → Fin l.length} (hl : ∀ c ∈ l, linear_indep_span c) (hx : fiber_partition_property l π x) (v : surjective_valuation_structure κ Φ)
    (M : Type) [Field M] [Algebra κ M] (ψ : approximation_data_structure_inner_product_convergence v →ₐ[κ] M) (lm : σ → M)
    (hrel : ∀ i, ∑ s with π s = i, lm s * ψ (valuation_reduced_set v (x s * v.pair_AD_satisfies ^ valuation_log_sup v (l.get i))) = 0)
    (hgen : Subfield.closure (Set.range ψ ∪ Set.range lm) = ⊤)
    (trdeg_card_eq : Algebra.trdeg ψ.toRingHom.fieldRange M + l.length = Fintype.card σ)
    (pred_trace : Algebra.trdeg κ (approximation_data_structure_inner_product_convergence v) = l.length) :
    wt l v = Module.finrank (adjoin κ (Set.range lm)) M := by
  have hlen : (l.map (scaled_image_finset v)).length = l.length := List.length_map _
  let π' : σ → Fin (l.map (scaled_image_finset v)).length := fun s => Fin.cast hlen.symm (π s)
  let x' : σ → approximation_data_structure_inner_product_convergence v := fun s => valuation_reduced_set v (x s * v.pair_AD_satisfies ^ valuation_log_sup v (l.get (π s)))
  have hπ' : ∀ s i, π' s = i ↔ π s = Fin.cast hlen i := by
    intro s i
    constructor
    · rintro rfl; ext; simp [π']
    · intro h; ext; simp [π', h]
  have hL : fiber_partition_property (l.map (scaled_image_finset v)) π' x' := by
    intro i
    have exists_index_x : (l.map (scaled_image_finset v)).get i = scaled_image_finset v (l.get (Fin.cast hlen i)) := by
      simp [List.get_eq_getElem]
    rw [exists_index_x, scaled_image_finset, Finset.coe_image, ← hx (Fin.cast hlen i), Set.image_image]
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨s, hs, rfl⟩
      have hs' := (hπ' s i).1 hs
      exact ⟨s, hs', by simp [x', hs']⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s, (hπ' s i).2 hs, by simp [x', hs]⟩
  have hS : relation_system_structure ψ.toRingHom π' x' lm := by
    refine ⟨fun i => ?_, ?_, ?_⟩
    · rw [← hrel (Fin.cast hlen i)]
      refine Finset.sum_congr (by ext s; simp [hπ' s i]) fun s hs => ?_
      have hs' : π s = Fin.cast hlen i := by simpa using hs
      simp [x', hs']
    · simpa using hgen
    · simpa [hlen] using trdeg_card_eq
  have hl' : ∀ c ∈ l.map (scaled_image_finset v), linear_indep_span c := by
    intro c hc
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
    exact gauge_set_nonzero v (hl a ha)
  have ht' : Algebra.trdeg κ (approximation_data_structure_inner_product_convergence v) = (l.map (scaled_image_finset v)).length := by rw [hlen]; exact pred_trace
  exact finrank_equals_combinatorial_count (j := ψ) hl' ht' hL hS

theorem relation_system_structure.choose_witness {π : σ → Fin l.length} (hl : ∀ c ∈ l, linear_indep_span c) (hx : fiber_partition_property l π x) (h : relation_system_structure j.toRingHom π x lam)
    (ht : Algebra.trdeg κ Φ = (l.length + 1 : ℕ)) (hi : AlgebraicIndependent κ lam) (w : surjective_valuation_structure (adjoin κ (Set.range lam)) L)
    (hw : ∃ a, w.to_fin_conversion (j a) ≠ 0) : ∃ v : surjective_valuation_structure κ Φ, wt l v ≠ 0 ∧ (∀ a, w.to_fin_conversion (j a) = v.to_fin_conversion a) ∧
      ∀ w' : surjective_valuation_structure (adjoin κ (Set.range lam)) L, (∀ a, w'.to_fin_conversion (j a) = v.to_fin_conversion a) → w' = w := by
  classical
  obtain ⟨h_and_x4_coprime, -, h_finite_type_8⟩ := h.ess_finite_type_from_trdeg
  have transpose_bound : Algebra.trdeg (adjoin κ (Set.range lam)) L = 1 := by
    have h1 := h_finite_type_8.1 hi
    rw [ht, Fintype.card_fin] at h1
    push_cast at h1
    have h2 : Algebra.trdeg (adjoin κ (Set.range lam)) L + l.length = 1 + l.length := by rw [h1, add_comm]
    exact (Cardinal.add_nat_inj _).1 h2
  have := h_and_x4_coprime
  have hfin := module_finite_trdeg_one transpose_bound w
  have hfd := finite_dim_preserved_under_place lam w hfin
  obtain ⟨v, e, hL⟩ := exists_valuation_equivalence j (valuation_restrict_scalars w) hw
  obtain ⟨ψ, hψ⟩ := exists_residue_field_alg_hom j hL
  have corollary_Q : ∀ i : Fin l.length, ∃ s, π s = i ∧ x s ≠ 0 ∧ v.to_fin_conversion (x s) = -valuation_log_sup v (l.get i) := by
    intro i
    obtain ⟨y, hy, hy0, hyo⟩ := exists_elem_val_eq_neg_gauge v (hl _ (List.get_mem l i))
    have hy' : y ∈ x '' {s | π s = i} := by rw [hx i]; exact hy
    obtain ⟨s, hs, rfl⟩ := hy'
    exact ⟨s, hs, hy0, hyo⟩
  choose b hb using corollary_Q
  obtain ⟨-, -, hμg⟩ := (relation_equiv_independent_and_generating b fun i => ⟨(hb i).1, (hb i).2.1⟩).1 h
  obtain ⟨hrel, hind, fiber_count_indexed⟩ := riemann_roots_alg_indep_trdeg hx h ht hi w v e hL ψ hψ b hb
  have hG : height_bound_system j (fun s : {s // s ∉ Set.range b} => lam s) (valuation_restrict_scalars w) v e ψ :=
    ⟨hL, hψ, fun s => place_restrict_valued_on_base w (subset_adjoin _ _ ⟨s, rfl⟩), hind⟩
  obtain ⟨he, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, -, huniq⟩ := height_bound_system.spec hμg hG
  subst he
  have hτ : Cardinal.mk {s // s ∉ Set.range b} = (Fintype.card {s // s ∉ Set.range b} : ℕ) := Cardinal.mk_fintype _
  have padic_val_bound : Algebra.trdeg κ ψ.fieldRange ≤ Algebra.trdeg κ (approximation_data_structure_inner_product_convergence v) :=
    trdeg_le_of_surjective ψ.rangeRestrict ψ.rangeRestrict_surjective
  have h_card_sum : Algebra.trdeg κ (approximation_data_structure_inner_product_convergence v) ≤ Algebra.trdeg κ ψ.fieldRange :=
    trdeg_le_of_injective ψ.rangeRestrict (RingHom.injective ψ.rangeRestrict.toRingHom)
  have hF : Algebra.trdeg κ ψ.fieldRange = l.length := by
    have h3 := trdeg_subfield_succ_le v
    rw [ht] at h3
    push_cast at h3
    have h4 := Cardinal.add_one_le_add_one_iff.1 h3
    have witness_3 : Cardinal.mk {s // s ∉ Set.range b} + l.length = Fintype.card σ := by
      have b_injective : Function.Injective b := fun i i' e' => by rw [← (hb i).1, ← (hb i').1, e']
      rw [Cardinal.mk_fintype, Fintype.card_subtype_compl, Set.card_range_of_injective b_injective, Fintype.card_fin]
      have : l.length ≤ Fintype.card σ := by simpa using Fintype.card_le_of_injective b b_injective
      norm_cast
      omega
    have h5 : Algebra.trdeg κ ψ.fieldRange + (Fintype.card {s // s ∉ Set.range b} : ℕ) =
        (l.length : Cardinal) + (Fintype.card {s // s ∉ Set.range b} : ℕ) := by
      rw [← hτ, fiber_count_indexed, ← witness_3, add_comm]
    exact (Cardinal.add_nat_inj _).1 h5
  have h_trdeg_eq_2 : Algebra.trdeg κ (approximation_data_structure_inner_product_convergence v) = l.length := le_antisymm (h_card_sum.trans hF.le) (hF ▸ padic_val_bound)
  have h_ratio_well_def : Subfield.closure (Set.range ψ ∪ Set.range fun s => valuation_reduced_set (valuation_restrict_scalars w) (lam s)) = ⊤ := by
    rw [eq_top_iff, ← nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat]
    apply Subfield.closure_mono
    apply Set.union_subset_union_right
    rintro _ ⟨s, rfl⟩
    exact ⟨s, rfl⟩
  have trdeg_card_eq : Algebra.trdeg ψ.toRingHom.fieldRange (approximation_data_structure_inner_product_convergence (valuation_restrict_scalars w)) + l.length = Fintype.card σ := by
    rw [trdeg_eq_cardinal_of_alg_indep_gen ψ.toRingHom (fun s : {s // s ∉ Set.range b} => valuation_reduced_set (valuation_restrict_scalars w) (lam s))
      ((alg_indep_ring_hom_equiv_alg_hom ψ _).1 hind) nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, ← fiber_count_indexed, hF, add_comm]
  have hwt := wt_equals_finrank hl hx v (approximation_data_structure_inner_product_convergence (valuation_restrict_scalars w)) ψ
    (fun s => valuation_reduced_set (valuation_restrict_scalars w) (lam s)) hrel h_ratio_well_def trdeg_card_eq h_trdeg_eq_2
  refine ⟨v, ?_, fun a => ?_, fun w' hw' => ?_⟩
  · rw [hwt]
    exact (Module.finrank_pos).ne'
  · have reduction_coordinate_height_dichotomy := hL.2 a
    rw [Nat.cast_one, one_mul] at reduction_coordinate_height_dichotomy
    exact reduction_coordinate_height_dichotomy
  · have hL' : ramification_index_def j (valuation_restrict_scalars w') v 1 := ⟨one_pos, fun a => by rw [Nat.cast_one, one_mul]; exact hw' a⟩
    obtain ⟨ψ', hψ'⟩ := exists_residue_field_alg_hom j hL'
    obtain ⟨-, aeval_injective, -⟩ := riemann_roots_alg_indep_trdeg hx h ht hi w' v 1 hL' ψ' hψ' b hb
    have hG' : height_bound_system j (fun s : {s // s ∉ Set.range b} => lam s) (valuation_restrict_scalars w') v 1 ψ' :=
      ⟨hL', hψ', fun s => place_restrict_valued_on_base w' (subset_adjoin _ _ ⟨s, rfl⟩), aeval_injective⟩
    have h7 := huniq _ _ _ hG'
    have z_sub_x_ne_zero : (valuation_restrict_scalars w').val = (valuation_restrict_scalars w).val := congrArg surjective_valuation_structure.val h7
    exact surjective_valuation_structure.ext z_sub_x_ne_zero
theorem ring_hom_commutes_aeval_reduction_valuation_roth (A B τ' : Type) [CommRing A] [CommRing B] [Algebra κ A] [Algebra κ B] (φ : A →+* B)
    (hφ : ∀ r : κ, φ (algebraMap κ A r) = algebraMap κ B r) (f : τ' → A) (P : MvPolynomial τ' κ) :
    φ (aeval f P) = aeval (fun s => φ (f s)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [hφ]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp]

theorem eval2_zero_implies_poly_zero (τ' : Type) (j' : Φ →+* L) (μ : τ' → L) (hμ : AlgebraicIndependent j'.fieldRange μ)
    (p : MvPolynomial τ' Φ) (hp : eval₂ j' μ p = 0) : p = 0 := by
  have h1 : eval₂ j' μ p = aeval μ (map j'.rangeRestrictField p) := by
    rw [aeval_def, eval₂_map]; rfl
  apply map_injective _ j'.rangeRestrictField.injective
  rw [map_zero]
  exact hμ.eq_zero_of_aeval_eq_zero _ (h1 ▸ hp)

theorem rat_dependence_vandermonde_zero (y : σ → Φ) (hy : ∀ s t, IsAlgebraic κ (y s / y t)) : trace_and_rank_formula κ (quotient_set_of_family y) = 0 := by
  unfold trace_and_rank_formula
  rw [trdeg_eq_zero_iff]
  apply IntermediateField.isAlgebraic_adjoin
  rintro _ ⟨s, t, rfl⟩
  exact (hy s t).isIntegral

theorem coefficients_algebraic_from_aeval (index_three : σ) (c : {s // s ≠ index_three} → Φ) (P : MvPolynomial σ κ) (hP : P ≠ 0)
    (h : ∀ a : σ → κ, aeval (fun s => if s = index_three then ∑ t, c t * algebraMap κ Φ (a t) else algebraMap κ Φ (a s)) P = 0)
    (t : {s // s ≠ index_three}) : IsAlgebraic κ (c t) := by
  set e : σ → κ := fun s => if s = t.1 then 1 else 0 with he
  have aeval_height_bound_height_valuation_bounds : ∀ (w : σ → κ) (Q : MvPolynomial σ κ), eval w Q = aeval w Q := fun w Q => by
    rw [aeval_eq_eval₂Hom]; rfl
  have hS : ∀ w : σ → κ, eval w (aeval (fun s => X s + C (e s)) P) = eval (w + e) P := by
    intro w
    rw [ring_hom_commutes_aeval_reduction_valuation_roth _ _ _ (eval w) (by intro r; simp) _ P, aeval_height_bound_height_valuation_bounds]
    have h_sum_elim_eq : (fun s => eval w (X s + C (e s))) = w + e := by
      funext s
      simp
    rw [h_sum_elim_eq]
  have hw : ∃ w : σ → κ, eval w P ≠ 0 ∧ eval (w + e) P ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h0 : P * aeval (fun s => X s + C (e s)) P = 0 := by
      apply MvPolynomial.funext
      intro w
      rw [map_mul, hS, map_zero]
      by_cases h1 : eval w P = 0
      · rw [h1, zero_mul]
      · rw [hcon w h1, mul_zero]
    rcases mul_eq_zero.1 h0 with h1 | h1
    · exact hP h1
    · apply hP
      apply MvPolynomial.funext
      intro w
      have := hS (w - e)
      rw [h1, map_zero, sub_add_cancel] at this
      rw [← this, map_zero]
  obtain ⟨w, hw1, exists_lift_with_decomposition⟩ := hw
  have key : ∀ a : σ → κ, eval a P ≠ 0 → IsAlgebraic κ (∑ t, c t * algebraMap κ Φ (a t)) := by
    intro a ha
    refine ⟨aeval (fun s => if s = index_three then Polynomial.X else Polynomial.C (a s)) P, ?_, ?_⟩
    · intro hg
      apply ha
      have := congrArg (Polynomial.eval (a index_three)) hg
      rw [Polynomial.eval_zero] at this
      rw [← this, aeval_height_bound_height_valuation_bounds]
      rw [show Polynomial.eval (a index_three) = (Polynomial.evalRingHom (a index_three) : Polynomial κ → κ) from rfl,
        ring_hom_commutes_aeval_reduction_valuation_roth _ _ _ (Polynomial.evalRingHom (a index_three)) (by intro r; simp) _ P]
      refine congrArg (fun f : σ → _ => aeval f P) ?_
      funext s
      by_cases hs : s = index_three
      · subst hs; simp
      · simp [hs]
    · rw [← h a]
      have hc := ring_hom_commutes_aeval_reduction_valuation_roth _ _ _ (Polynomial.aeval (∑ t, c t * algebraMap κ Φ (a t))).toRingHom
        (by intro r; simp) (fun s => if s = index_three then Polynomial.X else Polynomial.C (a s)) P
      refine hc.trans ?_
      refine congrArg (fun f : σ → _ => aeval f P) ?_
      funext s
      by_cases hs : s = index_three
      · simp [hs]
      · simp [hs]
  have h1 := key w hw1
  have h2 := key (w + e) exists_lift_with_decomposition
  have sieve_exists : ∑ s : {s // s ≠ index_three}, c s * algebraMap κ Φ (e s) = c t := by
    rw [Finset.sum_eq_single t]
    · simp [he]
    · intro b _ hb
      have hbt : b.1 ≠ t.1 := fun hh => hb (Subtype.ext hh)
      simp [he, hbt]
    · simp
  have hsum : ∑ s : {s // s ≠ index_three}, c s * algebraMap κ Φ ((w + e) s) =
      ∑ s : {s // s ≠ index_three}, c s * algebraMap κ Φ (w s) + c t := by
    simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib, sieve_exists]
  have hm := sub_mem (mem_algebraicClosure_iff.2 h2) (mem_algebraicClosure_iff.2 h1)
  rw [hsum, add_sub_cancel_left] at hm
  exact mem_algebraicClosure_iff.1 hm

theorem relation_system_structure.algebraic_independent_cons [Unique ι] (h : relation_system_structure j.toRingHom π x lam) (hx : trace_and_rank_formula κ (quotient_set_of_family x) ≠ 0) : AlgebraicIndependent κ lam := by
  by_cases hx0 : ∃ index_three, x index_three ≠ 0
  swap
  · push Not at hx0
    exfalso
    apply hx
    apply rat_dependence_vandermonde_zero
    intro s t
    rw [hx0 s, zero_div]
    exact isAlgebraic_zero
  obtain ⟨index_three, corollary_Q⟩ := hx0
  obtain ⟨hrel, hind, -⟩ := (relation_equiv_independent_and_generating (j := j.toRingHom) (lam := lam) (fun _ : ι => index_three)
    (fun i => ⟨Subsingleton.elim _ _, corollary_Q⟩)).1 h
  let f : {s // s ≠ index_three} → {s // s ∉ Set.range (fun _ : ι => index_three)} :=
    fun s => ⟨s.1, by rintro ⟨i, hi⟩; exact s.2 hi.symm⟩
  have hμ : AlgebraicIndependent j.toRingHom.fieldRange (fun s : {s // s ≠ index_three} => lam s) :=
    hind.comp f (by
      intro a b hab
      have fatou_component := congrArg Subtype.val hab
      exact Subtype.ext fatou_component)
  let c : {s // s ≠ index_three} → Φ := fun s => -x s / x index_three
  have h_j_eq_comp : j (x index_three) ≠ 0 := (map_ne_zero j).2 corollary_Q
  have h_alg_extension_eq : lam index_three = ∑ t : {s // s ≠ index_three}, lam t * j (c t) := by
    have h0 := hrel default
    rw [Finset.filter_true_of_mem (fun s _ => Subsingleton.elim _ _),
      Fintype.sum_eq_add_sum_subtype_ne _ index_three] at h0
    apply mul_right_cancel₀ h_j_eq_comp
    rw [Finset.sum_mul]
    have log_height_bound : ∀ t : {s // s ≠ index_three}, lam t * j (c t) * j (x index_three) = -(lam t * j (x t)) := by
      intro t
      rw [mul_assoc, ← map_mul]
      simp only [c, div_mul_cancel₀ _ corollary_Q, map_neg, mul_neg]
    simp only [log_height_bound, Finset.sum_neg_distrib]
    exact eq_neg_of_add_eq_zero_left h0
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra hP0
  let ρ : σ → MvPolynomial {s // s ≠ index_three} Φ := fun s => if hs : s = index_three then ∑ t, C (c t) * X t else X ⟨s, hs⟩
  have house_zero_eq_zero_house_function_and_theta_polynomials : aeval ρ P = 0 := by
    apply eval2_zero_implies_poly_zero _ j.toRingHom (fun s : {s // s ≠ index_three} => lam s) hμ
    have hc := ring_hom_commutes_aeval_reduction_valuation_roth _ _ _ (eval₂Hom j.toRingHom (fun s : {s // s ≠ index_three} => lam s))
      (by intro r; simp) ρ P
    have h_sum_elim_eq : (fun s => eval₂Hom j.toRingHom (fun s : {s // s ≠ index_three} => lam s) (ρ s)) = lam := by
      funext s
      by_cases hs : s = index_three
      · subst hs
        rw [h_alg_extension_eq]
        simp [ρ, mul_comm]
      · simp [ρ, hs]
    rw [h_sum_elim_eq] at hc
    change eval₂Hom j.toRingHom (fun s : {s // s ≠ index_three} => lam s) (aeval ρ P) = 0
    rw [hc]
    exact hP
  have halg : ∀ t, IsAlgebraic κ (c t) := fun t => coefficients_algebraic_from_aeval index_three c P hP0 (fun a => by
      have h2 := congrArg (eval (fun t : {s // s ≠ index_three} => algebraMap κ Φ (a t))) house_zero_eq_zero_house_function_and_theta_polynomials
      rw [map_zero, ring_hom_commutes_aeval_reduction_valuation_roth _ _ _ (eval (fun t : {s // s ≠ index_three} => algebraMap κ Φ (a t)))
        (by intro r; simp) ρ P] at h2
      have h_fun_eq_sum : (fun s => if s = index_three then ∑ t, c t * algebraMap κ Φ (a t) else algebraMap κ Φ (a s)) =
          (fun s => eval (fun t : {s // s ≠ index_three} => algebraMap κ Φ (a t)) (ρ s)) := by
        funext s
        by_cases hs : s = index_three
        · simp [ρ, hs]
        · simp [ρ, hs]
      rw [h_fun_eq_sum]
      exact h2) t
  apply hx
  apply rat_dependence_vandermonde_zero
  have hr : ∀ s, x s / x index_three ∈ algebraicClosure κ Φ := by
    intro s
    by_cases hs : s = index_three
    · rw [hs, div_self corollary_Q]
      exact one_mem _
    · have hm := neg_mem (mem_algebraicClosure_iff.2 (halg ⟨s, hs⟩))
      simpa [c, neg_div] using hm
  intro s t
  rw [← mem_algebraicClosure_iff]
  have hm := div_mem (hr s) (hr t)
  rwa [div_div_div_cancel_right₀ corollary_Q] at hm
theorem relation_system_structure.trdeg_preserved_under_j (h : relation_system_structure j.toRingHom π x lam) (hx : ∀ i, ∃ s, π s = i ∧ x s ≠ 0) {a : Finset Φ}
    (ha : trace_and_rank_formula κ (finset_coe_to_set a) = Algebra.trdeg κ Φ) :
    trace_and_rank_formula (adjoin κ (Set.range lam)) (finset_coe_to_set (a.image j)) = Algebra.trdeg (adjoin κ (Set.range lam)) L := by
  set F : IntermediateField κ Φ := adjoin κ (finset_coe_to_set a) with hF
  have hfin : (finset_coe_to_set a).Finite := by
    have : finset_coe_to_set a = (fun p : a × a => (p.1 : Φ) / p.2) '' Set.univ := by
      ext q; simp [finset_coe_to_set, quotient_set_of_family, eq_comm]
    rw [this]; exact Set.toFinite _
  have : Algebra.EssFiniteType κ F := IntermediateField.essFiniteType_iff.mpr ⟨hfin.toFinset, by simp [hF]⟩
  have hlt : Algebra.trdeg κ F < Cardinal.aleph0 := trdeg_lt_aleph0 κ F
  have bound_add_diophantine_approximation_bounds_7 := trdeg_add_eq κ F (A := Φ)
  have ha' : Algebra.trdeg κ F = Algebra.trdeg κ Φ := ha
  have h0 : Algebra.trdeg F Φ = 0 := by
    rw [ha'] at bound_add_diophantine_approximation_bounds_7 hlt
    exact Cardinal.eq_of_add_eq_add_left (by rw [add_zero]; exact bound_add_diophantine_approximation_bounds_7) hlt
  have is_algebraic_instance : Algebra.IsAlgebraic F Φ := trdeg_eq_zero_iff.mp h0
  set K := adjoin κ (Set.range lam) with hK
  set M : IntermediateField K L := adjoin K (finset_coe_to_set (a.image j)) with hM
  have hsub : j '' finset_coe_to_set a ⊆ (M.restrictScalars κ : Set L) := by
    rintro _ ⟨q, ⟨u, v, rfl⟩, rfl⟩
    rw [IntermediateField.coe_restrictScalars]
    apply subset_adjoin
    refine ⟨⟨j u, Finset.mem_image_of_mem _ u.2⟩, ⟨j v, Finset.mem_image_of_mem _ v.2⟩, ?_⟩
    simp
  have h_remaining_5 : ∀ y : F, j y ∈ M := by
    intro y
    have hle : F.map j ≤ M.restrictScalars κ := by
      rw [hF, IntermediateField.adjoin_map]; exact IntermediateField.adjoin_le_iff.mpr hsub
    have h1 : j y ∈ F.map j := ⟨y, y.2, rfl⟩
    exact (IntermediateField.mem_restrictScalars _).mp (hle h1)
  let g : F →+* M := ((j : Φ →+* L).comp (algebraMap F Φ)).codRestrict M h_remaining_5
  have hg : (algebraMap M L).comp g = (j : Φ →+* L).comp (algebraMap F Φ) := by ext; rfl
  have h_is_algebraic_5 : Algebra.IsAlgebraic M L := by
    have key : Subfield.closure (Set.range j ∪ Set.range lam) ≤ (algebraicClosure M L).toSubfield := by
      rw [Subfield.closure_le]
      rintro z (⟨φ, rfl⟩ | ⟨s, rfl⟩)
      · obtain ⟨p, hp0, hp⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := F) φ)
        show j φ ∈ algebraicClosure M L
        rw [mem_algebraicClosure_iff]
        refine ⟨p.map g, (Polynomial.map_ne_zero_iff g.injective).mpr hp0, ?_⟩
        rw [Polynomial.aeval_def, Polynomial.eval₂_map, hg]
        show Polynomial.eval₂ ((j : Φ →+* L).comp (algebraMap F Φ)) ((j : Φ →+* L) φ) p = 0
        rw [← Polynomial.hom_eval₂, ← Polynomial.aeval_def, hp, map_zero]
      · show lam s ∈ algebraicClosure M L
        have hs : lam s ∈ M := by
          have : (lam s) = algebraMap K L ⟨lam s, subset_adjoin κ _ ⟨s, rfl⟩⟩ := rfl
          rw [this]; exact M.algebraMap_mem _
        rw [mem_algebraicClosure_iff]
        exact isAlgebraic_algebraMap (⟨lam s, hs⟩ : M)
    have hgen : Subfield.closure (Set.range j ∪ Set.range lam) = ⊤ := h.gen
    rw [hgen] at key
    exact ⟨fun z => by
      have := key (Subfield.mem_top z)
      exact mem_algebraicClosure_iff.mp this⟩
  have : FaithfulSMul K M := (faithfulSMul_iff_algebraMap_injective K M).mpr (algebraMap K M).injective
  have : FaithfulSMul M L := (faithfulSMul_iff_algebraMap_injective M L).mpr (algebraMap M L).injective
  have h_trdeg_eq := trdeg_add_eq K M (A := L)
  rw [trdeg_eq_zero_iff.mpr h_is_algebraic_5, add_zero] at h_trdeg_eq
  exact h_trdeg_eq
theorem sup_nat_attained (S : Set ℕ) (h : sSup S ≠ 0) : sSup S ∈ S := by
  by_cases hb : BddAbove S
  · rcases S.eq_empty_or_nonempty with rfl | hS
    · simp at h
    · exact Nat.sSup_mem hS hb
  · exact absurd (Nat.sSup_of_not_bddAbove hb) h

theorem alg_closure_finite_dim_bound (hl : ∀ c ∈ l, linear_indep_span c) (h : minimal_rank_of_relation_system κ l ≠ 0) :
    FiniteDimensional κ (algebraicClosure κ Φ) ∧ Module.finrank κ (algebraicClosure κ Φ) ≤ minimal_rank_of_relation_system κ l := by
  unfold minimal_rank_of_relation_system at h ⊢
  split_ifs at h ⊢ with hc
  swap
  · exact absurd rfl h
  obtain ⟨ht, -⟩ := hc
  obtain ⟨L, _, _, j, lam, hs, hN⟩ := sup_nat_attained _ h
  rw [← hN] at h ⊢
  have hK : Module.Finite (adjoin κ (Set.range lam)) L := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero h)
  have hi : AlgebraicIndependent κ lam := by
    refine (relation_system_structure.ess_finite_type_from_trdeg hs).2.2.2 ?_
    rw [trdeg_eq_zero_iff.2 inferInstance, zero_add, ht]
    simp
  have hi' : AlgebraicIndependent (algebraicClosure κ L) lam := hi.algebraicClosure
  have key := relfinrank_preserved_under_adjoining (⊥ : IntermediateField κ L).toSubfield (algebraicClosure κ L).toSubfield
    (fun x hx => (bot_le : (⊥ : IntermediateField κ L) ≤ algebraicClosure κ L) hx) lam hi'
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : Subfield.closure (((⊥ : IntermediateField κ L).toSubfield : Set L) ∪ Set.range lam) =
      (adjoin κ (Set.range lam)).toSubfield := by
    rw [IntermediateField.adjoin_toSubfield]; rfl
  have hle : (adjoin κ (Set.range lam)).toSubfield ≤
      Subfield.closure (((algebraicClosure κ L).toSubfield : Set L) ∪ Set.range lam) := by
    rw [← nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat]
    exact Subfield.closure_mono (Set.union_subset_union_left _
      (fun x hx => (bot_le : (⊥ : IntermediateField κ L) ≤ algebraicClosure κ L) hx))
  rw [nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat] at key
  have hdvd := Subfield.relfinrank_dvd_finrank_top_of_le hle
  rw [key] at hdvd
  have hbot : (⊥ : IntermediateField κ L).toSubfield.relfinrank (algebraicClosure κ L).toSubfield =
      Module.finrank κ (algebraicClosure κ L) := IntermediateField.relfinrank_bot_left _
  rw [hbot] at hdvd
  change Module.finrank κ (algebraicClosure κ L) ∣ Module.finrank (adjoin κ (Set.range lam)) L at hdvd
  have quadratic_form_real_part_nonnegativity : Module.finrank κ (algebraicClosure κ L) ≠ 0 := fun h0 => h (Nat.eq_zero_of_zero_dvd (h0 ▸ hdvd))
  have : FiniteDimensional κ (algebraicClosure κ L) := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero quadratic_form_real_part_nonnegativity)
  let f : algebraicClosure κ Φ →ₐ[κ] (algebraicClosure κ L).toSubalgebra :=
    (j.comp (algebraicClosure κ Φ).val).codRestrict (algebraicClosure κ L).toSubalgebra fun x =>
      mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 x.2).algHom j)
  have hf : Function.Injective f.toLinearMap := fun a b hab => RingHom.injective f.toRingHom hab
  have : FiniteDimensional κ (algebraicClosure κ L).toSubalgebra := this
  exact ⟨Module.Finite.of_injective f.toLinearMap hf,
    (LinearMap.finrank_le_finrank_of_injective hf).trans (Nat.le_of_dvd (Nat.pos_of_ne_zero h) hdvd)⟩
theorem is_integral_transfer_reduction_valuation_roth (A B : Type) [CommRing A] [CommRing B] [Algebra A Φ] [Algebra B Φ]
    (f : A →+* B) (hf : ∀ a, algebraMap B Φ (f a) = algebraMap A Φ a) (g : Φ) (hg : IsIntegral A g) :
    IsIntegral B g := by
  have := IsIntegral.map_of_comp_eq f (RingHom.id Φ) (RingHom.ext fun a => by simp [hf]) hg
  simpa using this

theorem mem_alg_closure_of_val_subrings (g : Φ) (hg : ∀ O : ValuationSubring Φ, Over κ O → g ∈ O) :
    g ∈ algebraicClosure κ Φ := by
  rw [mem_algebraicClosure_iff']
  have hmem : g ∈ (integralClosure (Subring.closure (Set.range (algebraMap κ Φ))) Φ).toSubring := by
    rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
    intro V
    exact hg V.1 (fun c => V.2 ⟨c, rfl⟩)
  have hI : IsIntegral (Subring.closure (Set.range (algebraMap κ Φ))) g := hmem
  have hsub : ∀ y ∈ Subring.closure (Set.range (algebraMap κ Φ)), y ∈ Algebra.adjoin κ (∅ : Set Φ) := by
    intro y hy
    exact (Subring.closure_le (t := (Algebra.adjoin κ (∅ : Set Φ)).toSubring)).mpr
      (by rintro _ ⟨c, rfl⟩; exact Subalgebra.algebraMap_mem _ c) hy
  let f : Subring.closure (Set.range (algebraMap κ Φ)) →+* Algebra.adjoin κ (∅ : Set Φ) :=
    { toFun := fun a => ⟨a.1, hsub a.1 a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have left_kernel_of_one_minus_eps := is_integral_transfer_reduction_valuation_roth _ _ f (fun _ => rfl) g hI
  haveI : Algebra.IsIntegral κ (Algebra.adjoin κ (∅ : Set Φ)) := Algebra.IsIntegral.adjoin (by simp)
  exact isIntegral_trans _ left_kernel_of_one_minus_eps

theorem quotient_coeff_in_alg_closure (x : σ → Φ) (hx : ∃ s, x s ≠ 0) (P Q : MvPolynomial σ Φ)
    (hPQ : P = (∑ s, X s * C (x s)) * Q) (hP : ∀ α, P.coeff α ∈ Submodule.span κ (Set.range x))
    (α : σ →₀ ℕ) : Q.coeff α ∈ algebraicClosure κ Φ := by
  classical
  apply mem_alg_closure_of_val_subrings
  intro O hO
  set ℓ : MvPolynomial σ Φ := ∑ s, X s * C (x s) with hℓ
  have hc : ∀ s, ℓ.coeff (Finsupp.single s 1) = x s := by
    intro s
    rw [hℓ, coeff_sum, Finset.sum_eq_single s]
    · rw [mul_comm, coeff_C_mul]; simp
    · intro t _ height_one_spectrum_of_maximal
      rw [mul_comm, coeff_C_mul, coeff_X', if_neg, mul_zero]
      intro h; exact height_one_spectrum_of_maximal ((Finsupp.single_left_inj one_ne_zero).mp h)
    · intro h; exact absurd (Finset.mem_univ s) h
  set M := ℓ.support.sup fun β => O.valuation (ℓ.coeff β) with hM
  have h_extra_51 : ∀ s, O.valuation (x s) ≤ M := by
    intro s
    by_cases h0 : x s = 0
    · rw [h0, map_zero]; exact zero_le'
    · rw [← hc s]
      exact Finset.le_sup (f := fun β => O.valuation (ℓ.coeff β)) (mem_support_iff.mpr (by rw [hc s]; exact h0))
  have omega1_relation : M ≠ 0 := by
    obtain ⟨s, hs⟩ := hx
    intro h
    have := h_extra_51 s
    rw [h, le_zero_iff, Valuation.zero_iff] at this
    exact hs this
  have h_deformation : ∀ y ∈ Submodule.span κ (Set.range x), O.valuation y ≤ M := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨s, rfl⟩ := hy; exact h_extra_51 s
    | zero => rw [map_zero]; exact zero_le'
    | add y z _ _ hy hz => exact O.valuation.map_add_le hy hz
    | smul c y _ hy =>
      rw [Algebra.smul_def, map_mul]
      calc O.valuation (algebraMap κ Φ c) * O.valuation y ≤ 1 * M :=
            mul_le_mul' ((O.valuation_le_one_iff _).mpr (hO c)) hy
        _ = M := one_mul M
  have eq_inv_right : (P.support.sup fun β => O.valuation (P.coeff β)) ≤ M :=
    Finset.sup_le fun β _ => h_deformation _ (hP β)
  have hg := valuation_ring_coeff_sup_mul O ℓ Q
  rw [← hPQ] at hg
  rw [hg] at eq_inv_right
  have h_q_plus_one_bound : (Q.support.sup fun β => O.valuation (Q.coeff β)) ≤ 1 := by
    have : M * (Q.support.sup fun β => O.valuation (Q.coeff β)) ≤ M * 1 := by rw [mul_one]; exact eq_inv_right
    calc (Q.support.sup fun β => O.valuation (Q.coeff β))
          = M⁻¹ * (M * Q.support.sup fun β => O.valuation (Q.coeff β)) := (inv_mul_cancel_left₀ omega1_relation _).symm
      _ ≤ M⁻¹ * (M * 1) := by gcongr
      _ = 1 := inv_mul_cancel_left₀ omega1_relation 1
  rw [← O.valuation_le_one_iff]
  by_cases hα : α ∈ Q.support
  · exact (Finset.le_sup (f := fun β => O.valuation (Q.coeff β)) hα).trans h_q_plus_one_bound
  · rw [show Q.coeff α = 0 from by simpa [mem_support_iff] using hα, map_zero]; exact zero_le'

theorem alg_hom_preserves_span (j : Φ →ₐ[κ] L) (x : σ → Φ) (lam : σ → L) (y : Φ)
    (hy : y ∈ Submodule.span κ (Set.range x)) :
    j y ∈ Submodule.span (adjoin κ (Set.range lam)) (Set.range (j ∘ x)) := by
  induction hy using Submodule.span_induction with
  | mem y hy => obtain ⟨s, rfl⟩ := hy; exact Submodule.subset_span ⟨s, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul c y _ hy =>
    rw [map_smul, ← algebraMap_smul (adjoin κ (Set.range lam)) c (j y)]
    exact Submodule.smul_mem _ _ hy

theorem lin_indep_mvPolynomial_map_eq_zero {n : ℕ} (b : Fin n → Φ) (hb : LinearIndependent κ b)
    (r : Fin n → MvPolynomial σ κ) (h : ∑ i, C (b i) * map (algebraMap κ Φ) (r i) = 0) (i : Fin n) :
    r i = 0 := by
  refine MvPolynomial.ext _ _ fun α => ?_
  have h1 := congrArg (fun P => P.coeff α) h
  simp only [coeff_sum, coeff_C_mul, coeff_map] at h1
  have h_coeff_eq_10 : ∑ x, b x * algebraMap κ Φ ((r x).coeff α) = 0 := by rw [h1]; simp
  have h2 : ∑ i, (r i).coeff α • b i = 0 := by
    rw [← h_coeff_eq_10]
    exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, mul_comm]
  simpa using Fintype.linearIndependent_iff.mp hb _ h2 i

theorem aeval_coe_adjoin_eq (lam : σ → L) (μ : σ → adjoin κ (Set.range lam))
    (hμ : ∀ s, (μ s : L) = lam s) (p : MvPolynomial σ κ) :
    ((aeval μ p : adjoin κ (Set.range lam)) : L) = aeval lam p := by
  have h1 := congrArg (fun φ : MvPolynomial σ κ →ₐ[κ] L => φ p) (comp_aeval μ (adjoin κ (Set.range lam)).val)
  simp only [AlgHom.comp_apply] at h1
  rw [show (fun i => (adjoin κ (Set.range lam)).val (μ i)) = lam from funext hμ] at h1
  exact h1

theorem common_denominator_adjoin_reduction_valuation_roth (lam : σ → L) {n : ℕ} (c : Fin n → adjoin κ (Set.range lam)) :
    ∃ β : adjoin κ (Set.range lam), β ≠ 0 ∧ ∃ p : Fin n → MvPolynomial σ κ,
      ∀ i, ((β * c i : adjoin κ (Set.range lam)) : L) = aeval lam (p i) := by
  classical
  have h1 : ∀ i, ∃ r s : MvPolynomial σ κ, aeval lam s ≠ 0 ∧ (c i : L) * aeval lam s = aeval lam r := by
    intro i
    obtain ⟨r, s, hrs⟩ := (mem_adjoin_range_iff κ lam (c i : L)).mp (c i).2
    by_cases hs : aeval lam s = 0
    · refine ⟨0, 1, by simp, ?_⟩
      rw [hrs, hs, div_zero, zero_mul, map_zero]
    · exact ⟨r, s, hs, by rw [hrs, div_mul_cancel₀ _ hs]⟩
  choose r s hs hrs using h1
  let adjoin_map_2 : σ → adjoin κ (Set.range lam) := fun t => ⟨lam t, subset_adjoin κ _ ⟨t, rfl⟩⟩
  have e1 : ∀ p, ((aeval adjoin_map_2 p : adjoin κ (Set.range lam)) : L) = aeval lam p :=
    aeval_coe_adjoin_eq lam adjoin_map_2 (fun _ => rfl)
  refine ⟨∏ i, aeval adjoin_map_2 (s i), ?_, fun i => r i * ∏ i' ∈ Finset.univ.erase i, s i', ?_⟩
  · rw [Finset.prod_ne_zero_iff]
    intro i _ h
    apply hs i
    rw [← e1, h]; rfl
  · intro i
    simp only [IntermediateField.coe_mul, IntermediateField.coe_prod, e1, map_mul, map_prod]
    rw [← Finset.mul_prod_erase Finset.univ (fun i' => aeval lam (s i')) (Finset.mem_univ i), ← hrs i]
    ring

theorem card_bound_via_poly_relations [Unique ι] (h : relation_system_structure j.toRingHom π x lam) (hx : ∃ s, x s ≠ 0)
    [FiniteDimensional κ (algebraicClosure κ Φ)] {n : ℕ} (b : Fin n → Φ) (hb : LinearIndependent κ b)
    (hbx : ∀ i, b i ∈ Submodule.span κ (Set.range x)) {m : ℕ} (p : Fin m → Fin n → MvPolynomial σ κ)
    (hc : ∀ g : Fin m → MvPolynomial σ κ, (∀ i, ∑ k, g k * p k i = 0) → ∀ k, g k = 0)
    (hf : ∀ k, ∑ i, aeval lam (p k i) * j (b i) = 0) : m ≤ Module.finrank κ (algebraicClosure κ Φ) := by
  classical
  by_contra hm
  push_neg at hm
  set d := Module.finrank κ (algebraicClosure κ Φ) with hd
  let e := Module.finBasis κ (algebraicClosure κ Φ)
  set ℓ : MvPolynomial σ Φ := ∑ s, X s * C (x s) with hℓ
  let P : Fin m → MvPolynomial σ Φ := fun k => ∑ i, C (b i) * map (algebraMap κ Φ) (p k i)
  have hPe : ∀ k, eval₂ j.toRingHom lam (P k) = 0 := by
    intro k
    simp only [P, eval₂_sum, eval₂_mul, eval₂_C, eval₂_map]
    have hj : j.toRingHom.comp (algebraMap κ Φ) = algebraMap κ L := j.comp_algebraMap
    rw [hj]
    simp only [← aeval_def]
    rw [← hf k]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have log_height_division_bound : ∀ k, ℓ ∣ P k := fun k => (h.psi_bot_comap hx (P k)).mp (hPe k)
  choose Q hQ using log_height_division_bound
  have h_coeff_in_span : ∀ k α, (P k).coeff α ∈ Submodule.span κ (Set.range x) := by
    intro k α
    simp only [P, coeff_sum, coeff_C_mul, coeff_map]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [mul_comm, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (hbx i)
  have h_coeff_in_closure : ∀ k α, (Q k).coeff α ∈ algebraicClosure κ Φ := fun k α =>
    quotient_coeff_in_alg_closure x hx (P k) (Q k) (hQ k) (h_coeff_in_span k) α
  let q : Fin m → Fin d → MvPolynomial σ κ := fun k t =>
    ∑ α ∈ (Q k).support, monomial α (e.repr ⟨(Q k).coeff α, h_coeff_in_closure k α⟩ t)
  have h_q_eq_sum : ∀ k, Q k = ∑ t, C ((e t : Φ)) * map (algebraMap κ Φ) (q k t) := by
    intro k
    conv_lhs => rw [(Q k).as_sum]
    simp only [q, map_sum, map_monomial, Finset.mul_sum, C_mul_monomial]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← map_sum (monomial α)]
    congr 1
    have h1 := congrArg (fun y : algebraicClosure κ Φ => (y : Φ)) (e.sum_repr ⟨(Q k).coeff α, h_coeff_in_closure k α⟩)
    simp only [IntermediateField.coe_sum, IntermediateField.coe_smul, Algebra.smul_def] at h1
    exact h1.symm.trans (Finset.sum_congr rfl fun t _ => mul_comm _ _)
  have hnot : ¬ LinearIndependent (MvPolynomial σ κ) (fun k => (q k : Fin d → MvPolynomial σ κ)) := by
    intro hl
    have := hl.fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_fin_fun] at this
    omega
  obtain ⟨g, hg, drop_first_var_aeval, transition_matrix_existence⟩ := Fintype.not_linearIndependent_iff.mp hnot
  have hgt : ∀ t, ∑ k, g k * q k t = 0 := by
    intro t
    have := congrFun hg t
    simpa [Finset.sum_apply] using this
  have h_last_hyp : ∑ k, map (algebraMap κ Φ) (g k) * Q k = 0 := by
    have h1 : ∑ k, map (algebraMap κ Φ) (g k) * Q k =
        ∑ t, C ((e t : Φ)) * map (algebraMap κ Φ) (∑ k, g k * q k t) := by
      simp only [h_q_eq_sum, Finset.mul_sum, map_sum, map_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun k _ => by ring
    rw [h1]
    simp [hgt]
  have integer_primitive : ∑ i, C (b i) * map (algebraMap κ Φ) (∑ k, g k * p k i) = 0 := by
    have h1 : ∑ i, C (b i) * map (algebraMap κ Φ) (∑ k, g k * p k i) =
        ∑ k, map (algebraMap κ Φ) (g k) * P k := by
      simp only [P, Finset.mul_sum, map_sum, map_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
    rw [h1]
    have h2 : ∀ k, map (algebraMap κ Φ) (g k) * P k = ℓ * (map (algebraMap κ Φ) (g k) * Q k) := by
      intro k; rw [hQ k]; ring
    simp only [h2, ← Finset.mul_sum, h_last_hyp, mul_zero]
  exact transition_matrix_existence (hc g (fun i => lin_indep_mvPolynomial_map_eq_zero b hb _ integer_primitive i) drop_first_var_aeval)

theorem card_bound_via_adjoin_relations [Unique ι] (h : relation_system_structure j.toRingHom π x lam) (hi : AlgebraicIndependent κ lam)
    (hx : ∃ s, x s ≠ 0) [FiniteDimensional κ (algebraicClosure κ Φ)] {n : ℕ} (b : Fin n → Φ)
    (hb : LinearIndependent κ b) (hbx : ∀ i, b i ∈ Submodule.span κ (Set.range x)) {m : ℕ}
    (c : Fin m → Fin n → adjoin κ (Set.range lam)) (hc : LinearIndependent (adjoin κ (Set.range lam)) c)
    (hf : ∀ k, ∑ i, (c k i : L) * j (b i) = 0) : m ≤ Module.finrank κ (algebraicClosure κ Φ) := by
  classical
  have hden := fun k => common_denominator_adjoin_reduction_valuation_roth lam (c k)
  choose β hβ p hp using hden
  let adjoin_map_2 : σ → adjoin κ (Set.range lam) := fun t => ⟨lam t, subset_adjoin κ _ ⟨t, rfl⟩⟩
  have e1 : ∀ r, ((aeval adjoin_map_2 r : adjoin κ (Set.range lam)) : L) = aeval lam r :=
    aeval_coe_adjoin_eq lam adjoin_map_2 (fun _ => rfl)
  have hc' : LinearIndependent (adjoin κ (Set.range lam)) (fun k i => β k * c k i) := by
    have := hc.units_smul (fun k => Units.mk0 (β k) (hβ k))
    convert this using 1
    funext k i
    simp [Units.smul_def]
  refine card_bound_via_poly_relations h hx b hb hbx p ?_ ?_
  · intro g hg k
    have hsum : ∑ k, aeval adjoin_map_2 (g k) • (fun i => β k * c k i) = 0 := by
      funext i
      apply Subtype.val_injective
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      simp only [IntermediateField.coe_sum, IntermediateField.coe_mul, IntermediateField.coe_zero]
      have h3 : ∀ k, ((aeval adjoin_map_2 (g k) : adjoin κ (Set.range lam)) : L) * (β k * c k i : adjoin κ (Set.range lam)) =
          aeval lam (g k * p k i) := by
        intro k; rw [e1, map_mul, ← hp k i]
      simp only [IntermediateField.coe_mul] at h3
      simp only [h3, ← map_sum, hg i, map_zero]
    have h4 := Fintype.linearIndependent_iff.mp hc' _ hsum k
    have h5 : (aeval lam : MvPolynomial σ κ →ₐ[κ] L) (g k) = aeval lam (0 : MvPolynomial σ κ) := by rw [map_zero, ← e1, h4]; rfl
    exact hi h5
  · intro k
    have hk : ∑ i, ((β k * c k i : adjoin κ (Set.range lam)) : L) * j (b i) = 0 := by
      simp only [IntermediateField.coe_mul, mul_assoc, ← Finset.mul_sum, hf k, mul_zero]
    simpa [hp] using hk

theorem relation_system_structure.single_adjoin_degree_bound [Unique ι] [FiniteDimensional κ (algebraicClosure κ Φ)] (h : relation_system_structure j.toRingHom π x lam)
    (hi : AlgebraicIndependent κ lam) (hx : ∃ s, x s ≠ 0) : Module.finrank κ (Submodule.span κ (Set.range x)) ≤
      Module.finrank (adjoin κ (Set.range lam)) (Submodule.span (adjoin κ (Set.range lam)) (Set.range (j ∘ x))) +
        Module.finrank κ (algebraicClosure κ Φ) := by
  classical
  haveI : FiniteDimensional κ (Submodule.span κ (Set.range x)) :=
    FiniteDimensional.span_of_finite κ (Set.finite_range x)
  set n := Module.finrank κ (Submodule.span κ (Set.range x)) with hn
  let bV := Module.finBasis κ (Submodule.span κ (Set.range x))
  let b : Fin n → Φ := fun i => (bV i : Φ)
  have hb : LinearIndependent κ b :=
    bV.linearIndependent.map' (Submodule.span κ (Set.range x)).subtype (Submodule.ker_subtype _)
  let f : (Fin n → adjoin κ (Set.range lam)) →ₗ[adjoin κ (Set.range lam)] L :=
    Fintype.linearCombination (adjoin κ (Set.range lam)) (fun i => j (b i))
  have hrange : LinearMap.range f ≤ Submodule.span (adjoin κ (Set.range lam)) (Set.range (j ∘ x)) := by
    rw [Fintype.range_linearCombination, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact alg_hom_preserves_span j x lam _ (bV i).2
  have existence_of_differentiable_determinant_function : Module.finrank (adjoin κ (Set.range lam)) (LinearMap.ker f) ≤
      Module.finrank κ (algebraicClosure κ Φ) := by
    let B := Module.finBasis (adjoin κ (Set.range lam)) (LinearMap.ker f)
    have hB : LinearIndependent (adjoin κ (Set.range lam)) (fun k => (B k : Fin n → adjoin κ (Set.range lam))) :=
      B.linearIndependent.map' (LinearMap.ker f).subtype (Submodule.ker_subtype _)
    have hbx : ∀ i, b i ∈ Submodule.span κ (Set.range x) := fun i => (bV i).2
    have hf : ∀ k, ∑ i, ((B k : Fin n → adjoin κ (Set.range lam)) i : L) * j (b i) = 0 := by
      intro k
      have h1 := (B k).2
      rw [LinearMap.mem_ker, Fintype.linearCombination_apply] at h1
      rw [← h1]
      exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def]; rfl
    exact card_bound_via_adjoin_relations h hi hx b hb hbx (fun k => (B k : Fin n → adjoin κ (Set.range lam))) hB hf
  haveI : FiniteDimensional (adjoin κ (Set.range lam))
      (Submodule.span (adjoin κ (Set.range lam)) (Set.range (j ∘ x))) :=
    FiniteDimensional.span_of_finite _ (Set.finite_range _)
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  have h2 := Submodule.finrank_mono hrange
  rw [Module.finrank_fin_fun] at h1
  omega

open IntermediateField.algebraAdjoinAdjoin in
theorem lin_indep_card_le_finrank {ι' : Type} [Fintype ι'] (U : Submodule (adjoin κ (Set.range lam)) L)
    [FiniteDimensional (adjoin κ (Set.range lam)) U] (v : ι' → L)
    (fatou_component : LinearIndependent (Algebra.adjoin κ (Set.range lam)) v) (hU : ∀ i, v i ∈ U) :
    Fintype.card ι' ≤ Module.finrank (adjoin κ (Set.range lam)) U := by
  have hK : LinearIndependent (adjoin κ (Set.range lam)) v :=
    (LinearIndependent.iff_fractionRing (Algebra.adjoin κ (Set.range lam)) (adjoin κ (Set.range lam))).mp fatou_component
  rw [← finrank_span_eq_card hK]
  exact Submodule.finrank_mono (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hU i))

theorem eval2_span_membership (hrel : ∑ s, lam s * j (x s) = 0) (V : Finset Φ) (b : σ) (o : ℕ)
    (R : MvPolynomial σ Φ) (hR : ∀ α, ((∑ s, X s * C (x s)) ^ o * R).coeff α ∈ Submodule.span κ (V : Set Φ)) :
    j (x b) ^ o * eval₂ j.toRingHom lam R ∈ Submodule.span (adjoin κ (Set.range lam)) (V.image j : Set L) := by
  set K := adjoin κ (Set.range lam)
  set U := Submodule.span K (V.image j : Set L)
  let θ : MvPolynomial σ Φ →+* Polynomial L :=
    eval₂Hom (Polynomial.C.comp j.toRingHom) (fun s => Polynomial.C (lam s) + if s = b then Polynomial.X else 0)
  have e1 : ∀ s, (Polynomial.C (lam s) + (if s = b then Polynomial.X else 0)) * Polynomial.C (j (x s)) =
      Polynomial.C (lam s * j (x s)) + if s = b then Polynomial.C (j (x b)) * Polynomial.X else 0 := by
    intro s
    split_ifs with hs
    · subst hs; rw [Polynomial.C_mul]; ring
    · simp [Polynomial.C_mul]
  have theta_sum_eq_c_times_x : θ (∑ s, X s * C (x s)) = Polynomial.C (j (x b)) * Polynomial.X := by
    simp only [θ, map_sum, map_mul, eval₂Hom_X', eval₂Hom_C, RingHom.coe_comp, Function.comp_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [Finset.sum_congr rfl (fun s _ => e1 s), Finset.sum_add_distrib, Finset.sum_ite_eq',
      ← map_sum, hrel, map_zero, zero_add]
    simp only [Finset.mem_univ, ↓reduceIte]
  have h_siegel_exists : ∀ R, (θ R).coeff 0 = eval₂ j.toRingHom lam R := by
    intro R
    rw [Polynomial.coeff_zero_eq_eval_zero]
    show (Polynomial.evalRingHom 0).comp θ R = eval₂Hom j.toRingHom lam R
    congr 1
    apply MvPolynomial.ringHom_ext
    · intro a; simp [θ]
    · intro s; simp [θ]; split_ifs <;> simp
  have h_deg : ∀ P : MvPolynomial σ Φ, (∀ α, P.coeff α ∈ Submodule.span κ (V : Set Φ)) → ∀ n, (θ P).coeff n ∈ U := by
    intro P hP n
    rw [P.as_sum]
    rw [map_sum, Polynomial.finsetSum_coeff]
    refine Submodule.sum_mem _ fun α _ => ?_
    have hm : θ (monomial α (P.coeff α)) = Polynomial.C (j (P.coeff α)) * θ (monomial α 1) := by
      simp only [θ, coe_eval₂Hom, eval₂_monomial, RingHom.coe_comp, Function.comp_apply, map_one, one_mul,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [hm, Polynomial.coeff_C_mul]
    have hl : θ (monomial α 1) ∈ Polynomial.lifts (algebraMap K L) := by
      simp only [θ, coe_eval₂Hom, eval₂_monomial, map_one, one_mul, RingHom.coe_comp, Function.comp_apply]
      refine Subsemiring.prod_mem _ fun s _ => pow_mem (add_mem ?_ ?_) _
      · exact Polynomial.C_mem_lifts (algebraMap K L) ⟨lam s, subset_adjoin _ _ ⟨s, rfl⟩⟩
      · split_ifs
        · exact Polynomial.X_mem_lifts _
        · exact zero_mem _
    obtain ⟨k, hk⟩ := (Polynomial.lifts_iff_coeff_lifts _).mp hl n
    rw [← hk, mul_comm, ← Algebra.smul_def]
    have h1 : j (P.coeff α) ∈ Submodule.span κ (V.image j : Set L) := by
      rw [Finset.coe_image]
      exact Submodule.apply_mem_span_image_of_mem_span j.toLinearMap (hP α)
    exact U.smul_mem k (Submodule.span_le_restrictScalars κ K _ h1)
  have hP := h_deg _ hR o
  rw [map_mul, map_pow, theta_sum_eq_c_times_x, mul_pow, ← Polynomial.C_pow, mul_assoc, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow_mul'] at hP
  simpa only [le_refl, ↓reduceIte, Nat.sub_self, h_siegel_exists] using hP

theorem relation_system_structure.exists_nonzero_poly_coefficient_span [Unique ι] (h : relation_system_structure j.toRingHom π x lam) (hi : AlgebraicIndependent κ lam) (hx : ∃ s, x s ≠ 0)
    (V : Finset Φ) (m : ℕ) (hm : m * Module.finrank (adjoin κ (Set.range lam))
      (Submodule.span (adjoin κ (Set.range lam)) (V.image j : Set L)) < Module.finrank κ (Submodule.span κ (V : Set Φ))) :
    ∃ P : MvPolynomial σ Φ, P ≠ 0 ∧ ∀ α, ((∑ s, X s * C (x s)) ^ m * P).coeff α ∈ Submodule.span κ (V : Set Φ) := by
  obtain ⟨b, hb⟩ := hx
  have hx' : ∃ s, x s ≠ 0 := ⟨b, hb⟩
  have hrel : ∑ s, lam s * j (x s) = 0 := by
    have := h.rel default
    rw [Finset.filter_true_of_mem (fun s _ => Subsingleton.elim (π s) default)] at this
    simpa using this
  set ℓ : MvPolynomial σ Φ := ∑ s, X s * C (x s) with hℓ
  set W := Submodule.span κ (V : Set Φ) with hW
  set K := adjoin κ (Set.range lam) with hK
  set U := Submodule.span K (V.image j : Set L) with hU
  set r := Module.finrank K U with hr
  set A' := Algebra.adjoin κ (Set.range lam) with hA'
  set e := hi.aevalEquiv with he
  let φ : A' →+* MvPolynomial σ Φ := (MvPolynomial.map (algebraMap κ Φ)).comp (e.symm : A' →+* MvPolynomial σ κ)
  let _ : Module A' (MvPolynomial σ Φ) := Module.compHom _ φ
  have aeval_scaling_homogeneous_norm_and_integral_dependence : ∀ (a : A') (R : MvPolynomial σ Φ), a • R = φ a * R := fun _ _ => rfl
  have heval : ∀ a : A', eval₂ j.toRingHom lam (φ a) = (a : L) := by
    intro a
    simp only [φ, RingHom.coe_comp, Function.comp_apply, eval₂_map]
    have : j.toRingHom.comp (algebraMap κ Φ) = algebraMap κ L := by
      ext c; simp
    rw [this, ← aeval_def, ← AlgebraicIndependent.algebraMap_aevalEquiv hi]
    simp [e]
  let finsupp_degree_m : ℕ → Submodule A' (MvPolynomial σ Φ) := fun o =>
    { carrier := {R | ∀ α, (ℓ ^ o * R).coeff α ∈ W}
      add_mem' := by
        intro a c ha hc α
        simpa [mul_add] using add_mem (ha α) (hc α)
      zero_mem' := by intro α; simp
      smul_mem' := by
        intro a R hR α
        rw [aeval_scaling_homogeneous_norm_and_integral_dependence, mul_left_comm, coeff_mul]
        refine Submodule.sum_mem _ fun p _ => ?_
        simp only [φ, RingHom.coe_comp, Function.comp_apply, coeff_map]
        rw [← Algebra.smul_def]
        exact W.smul_mem _ (hR p.2) }
  have finite_prod_swap : ∀ o R, R ∈ finsupp_degree_m o ↔ ∀ α, (ℓ ^ o * R).coeff α ∈ W := fun _ _ => Iff.rfl
  let ev : MvPolynomial σ Φ →ₗ[A'] L :=
    { toFun := fun R => eval₂ j.toRingHom lam R
      map_add' := fun _ _ => eval₂_add _ _
      map_smul' := fun a R => by
        simp only [RingHom.id_apply]
        rw [aeval_scaling_homogeneous_norm_and_integral_dependence, eval₂_mul, heval]
        rfl }
  have step : ∀ o, Module.rank A' (finsupp_degree_m o) ≤ Module.rank A' (finsupp_degree_m (o + 1)) + r := by
    intro o
    let f := ev ∘ₗ (finsupp_degree_m o).subtype
    let g : finsupp_degree_m (o + 1) →ₗ[A'] finsupp_degree_m o :=
      { toFun := fun R => ⟨ℓ * R.1, by
          rw [finite_prod_swap]; intro α; rw [← mul_assoc, ← pow_succ]; exact (finite_prod_swap _ _).mp R.2 α⟩
        map_add' := fun R S => by ext1; simp [mul_add]
        map_smul' := fun a R => by ext1; simp only [SetLike.val_smul, RingHom.id_apply, aeval_scaling_homogeneous_norm_and_integral_dependence]; ring }
    have existence_of_differentiable_determinant_function : LinearMap.ker f ≤ LinearMap.range g := by
      intro R hR
      have h0 : eval₂ j.toRingHom lam R.1 = 0 := hR
      obtain ⟨R', hR'⟩ := (h.psi_bot_comap hx' R.1).mp h0
      have hm : R' ∈ finsupp_degree_m (o + 1) := by
        rw [finite_prod_swap]; intro α; rw [pow_succ, mul_assoc, ← hR']; exact (finite_prod_swap _ _).mp R.2 α
      exact ⟨⟨R', hm⟩, Subtype.ext hR'.symm⟩
    have hrange : Module.rank A' (LinearMap.range f) ≤ r := by
      apply rank_le
      intro s hs
      have hc : j (x b) ^ o ≠ 0 := pow_ne_zero _ ((map_ne_zero j).mpr hb)
      have hinj : LinearMap.ker (LinearMap.mulLeft A' (j (x b) ^ o) ∘ₗ (LinearMap.range f).subtype) = ⊥ := by
        rw [LinearMap.ker_eq_bot]
        exact (mul_right_injective₀ hc).comp Subtype.val_injective
      have fatou_component := hs.map' _ hinj
      rw [← Fintype.card_coe]
      refine lin_indep_card_le_finrank U _ fatou_component ?_
      intro i
      obtain ⟨R, h_mem_span_9⟩ := (i : LinearMap.range f).2
      simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype, LinearMap.mulLeft_apply]
      rw [← h_mem_span_9]
      exact eval2_span_membership hrel V b o R.1 ((finite_prod_swap _ _).mp R.2)
    rw [← LinearMap.rank_range_add_rank_ker f, add_comm]
    exact add_le_add ((Submodule.rank_mono existence_of_differentiable_determinant_function).trans (rank_range_le g)) hrange
  have chain : ∀ n : ℕ, Module.rank A' (finsupp_degree_m 0) ≤ Module.rank A' (finsupp_degree_m n) + ((n * r : ℕ) : Cardinal) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc _ ≤ Module.rank A' (finsupp_degree_m n) + ((n * r : ℕ) : Cardinal) := ih
        _ ≤ (Module.rank A' (finsupp_degree_m (n + 1)) + r) + ((n * r : ℕ) : Cardinal) := add_le_add (step n) le_rfl
        _ = _ := by push_cast; ring
  have ideal_restriction_norm_bound : ((Module.finrank κ W : ℕ) : Cardinal) ≤ Module.rank A' (finsupp_degree_m 0) := by
    let exponent_bound_approximation_framework := Module.finBasis κ W
    have lin_indep_witness : LinearIndependent κ (fun i => (exponent_bound_approximation_framework i : Φ)) :=
      exponent_bound_approximation_framework.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
    let v : Fin (Module.finrank κ W) → finsupp_degree_m 0 := fun i => ⟨C (exponent_bound_approximation_framework i : Φ), by
      rw [finite_prod_swap]; intro α; rw [pow_zero, one_mul, coeff_C]; split_ifs
      · exact (exponent_bound_approximation_framework i).2
      · exact zero_mem _⟩
    have fatou_component : LinearIndependent A' v := by
      rw [linearIndependent_iff']
      intro s g hg i hi'
      have hg' : ∑ i ∈ s, φ (g i) * C (exponent_bound_approximation_framework i : Φ) = 0 := by
        have := congrArg Subtype.val hg
        simpa only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero, v, aeval_scaling_homogeneous_norm_and_integral_dependence] using this
      have co_intertwining : ∀ α, ∀ i ∈ s, (e.symm (g i)).coeff α = 0 := by
        intro α
        have h3 : ∑ i ∈ s, (e.symm (g i)).coeff α • (exponent_bound_approximation_framework i : Φ) = 0 := by
          have h2 := congrArg (fun p => p.coeff α) hg'
          simp only [coeff_sum] at h2
          rw [show (0 : MvPolynomial σ Φ).coeff α = 0 from rfl] at h2
          rw [← h2]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_comm, coeff_C_mul, Algebra.smul_def, mul_comm]
          simp [φ, coeff_map]
        exact linearIndependent_iff'.mp lin_indep_witness s (fun i => (e.symm (g i)).coeff α) h3
      have : e.symm (g i) = 0 := by ext α; exact co_intertwining α i hi'
      simpa using this
    simpa using fatou_component.cardinal_le_rank
  have hbot : finsupp_degree_m m ≠ ⊥ := by
    intro corollary_Q
    have h1 := ideal_restriction_norm_bound.trans (chain m)
    rw [corollary_Q, rank_bot, zero_add, Nat.cast_le] at h1
    omega
  obtain ⟨R, hR, r_nonneg⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  exact ⟨R, r_nonneg, hR⟩
end

end
end reduction_valuation_roth
