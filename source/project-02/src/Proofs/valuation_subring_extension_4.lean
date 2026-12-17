import Proofs.valuation_cluster_pairs

noncomputable section

namespace bounded_height_framework.valuation_algebraic_dependence_2

def artin_property_statement : Prop := ∀ (k L Λ : Type) [Field k] [Algebra k ℂ] [Field L] [Algebra k L] [Fintype Λ] (τ : Λ → Ω[L⁄k]) (m : ℕ)
  (s : L) (y : Option Λ → L), (⊤ : IntermediateField k L).FG → LinearIndependent L τ → 1 ≤ m → s ≠ 0 →
  (∀ V : ValuationSubring L, (∀ a, algebraMap k L a ∈ V) → ∃ c : Λ → L, (∀ i, c i ≠ 0 ∧ (c i)⁻¹ • τ i ∈ option_bool_fin_pair_type k V) ∧
    s * ∏ i, c i ^ m ∈ V ∧ ∀ j, (s * ∏ i, c i ^ m) * y j ∈ V) → ¬ AlgebraicIndependent k y

end bounded_height_framework.valuation_algebraic_dependence_2

namespace bounded_height_framework.valuation_algebraic_dependence_2.dual_extension_main_theorem

section

theorem finite_index_subgroup_has_bounded_transversal {k L : Type} [Field k] [Field L] [Algebra k L] (T : ValuationSubring L → Finset L)
    (hT : ∀ V : ValuationSubring L, (∀ a, algebraMap k L a ∈ V) → ∀ t ∈ T V, t ∈ V) :
    ∃ F : Finset (ValuationSubring L), (∀ W ∈ F, ∀ a, algebraMap k L a ∈ W) ∧
      ∀ V : ValuationSubring L, (∀ a, algebraMap k L a ∈ V) → ∃ W ∈ F, ∀ t ∈ T W, t ∈ V := by
  classical
  by_contra kernel_nonzero
  push_neg at kernel_nonzero
  let S := {V : ValuationSubring L // ∀ a, algebraMap k L a ∈ V}
  let emb : S ↪ ValuationSubring L := Function.Embedding.subtype _
  have hP : ∀ F : Finset S, ∀ W ∈ F.map emb, ∀ a, algebraMap k L a ∈ W := by
    intro F W hW a
    obtain ⟨w, -, rfl⟩ := Finset.mem_map.mp hW
    exact w.2 a
  choose V h_k_upper hVn using fun F : Finset S => kernel_nonzero (F.map emb) (hP F)
  let U : Ultrafilter (Finset S) := Ultrafilter.of Filter.atTop
  let W : ValuationSubring L :=
    { carrier := {a | ∀ᶠ F in (U : Filter (Finset S)), a ∈ V F}
      mul_mem' := fun ha hb => (ha.and hb).mono fun F h => mul_mem h.1 h.2
      one_mem' := Filter.Eventually.of_forall fun F => one_mem _
      add_mem' := fun ha hb => (ha.and hb).mono fun F h => add_mem h.1 h.2
      zero_mem' := Filter.Eventually.of_forall fun F => zero_mem _
      neg_mem' := fun ha => ha.mono fun F h => neg_mem h
      mem_or_inv_mem' := fun a => by
        by_cases h : ∀ᶠ F in (U : Filter (Finset S)), a ∈ V F
        · exact Or.inl h
        · right
          exact (Ultrafilter.eventually_not.mpr h).mono fun F hF => ((V F).mem_or_inv_mem a).resolve_left hF }
  have monic_mapped : ∀ a, algebraMap k L a ∈ W := fun a => Filter.Eventually.of_forall fun F => h_k_upper F a
  let w : S := ⟨W, monic_mapped⟩
  have h1 : ∀ᶠ F in (U : Filter (Finset S)), ({w} : Finset S) ≤ F :=
    Ultrafilter.of_le (Filter.atTop : Filter (Finset S)) (Filter.eventually_ge_atTop ({w} : Finset S))
  have h2 : ∀ᶠ F in (U : Filter (Finset S)), ∀ t ∈ T W, t ∈ V F :=
    (Filter.eventually_all_finset _).mpr fun t ht => hT W monic_mapped t ht
  obtain ⟨F, spectrum_map_composition_2, zmod_two_2⟩ := (h1.and h2).exists
  obtain ⟨t, ht, alternative_bound_from_bundle_holds⟩ := hVn F W (Finset.mem_map_of_mem emb (spectrum_map_composition_2 (Finset.mem_singleton_self w)))
  exact alternative_bound_from_bundle_holds (zmod_two_2 t ht)

end

section

open TensorProduct MvPolynomial

theorem tensor_product_injective_and_dense {drop_first_var_aeval k L : Type} [Field drop_first_var_aeval] [Field k] [Field L] [Algebra drop_first_var_aeval k] [Algebra k L] [Algebra drop_first_var_aeval L]
    [IsScalarTower drop_first_var_aeval k L] {σ : Type} (x : σ → L) (G : Set (MvPolynomial σ drop_first_var_aeval))
    (hG : Ideal.span (MvPolynomial.map (algebraMap drop_first_var_aeval k) '' G) = RingHom.ker (aeval x : MvPolynomial σ k →ₐ[k] L)) :
    Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom drop_first_var_aeval k L)
      (IsScalarTower.toAlgHom drop_first_var_aeval (IntermediateField.adjoin drop_first_var_aeval (Set.range x)) L)) ∧
    (IntermediateField.adjoin k (Set.range x) = ⊤ → ∀ z : L, ∃ a b : k ⊗[drop_first_var_aeval] IntermediateField.adjoin drop_first_var_aeval (Set.range x),
      z = Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom drop_first_var_aeval k L)
      (IsScalarTower.toAlgHom drop_first_var_aeval (IntermediateField.adjoin drop_first_var_aeval (Set.range x)) L) a /
      Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom drop_first_var_aeval k L)
      (IsScalarTower.toAlgHom drop_first_var_aeval (IntermediateField.adjoin drop_first_var_aeval (Set.range x)) L) b) := by
  classical
  set K0 := IntermediateField.adjoin drop_first_var_aeval (Set.range x)
  set μ := Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom drop_first_var_aeval k L) (IsScalarTower.toAlgHom drop_first_var_aeval K0 L)
  let x0 : σ → K0 := fun i => ⟨x i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  let phi_is_nonzero : MvPolynomial σ drop_first_var_aeval →ₐ[drop_first_var_aeval] K0 := aeval x0
  have phi_bound : ∀ p, (phi_is_nonzero p : L) = aeval x p := fun p => by
    show algebraMap K0 L (aeval x0 p) = aeval x p
    rw [← MvPolynomial.aeval_algebraMap_apply]
    rfl
  let Φ := Algebra.TensorProduct.map (AlgHom.id k k) phi_is_nonzero
  let e := MvPolynomial.algebraTensorAlgEquiv (σ := σ) drop_first_var_aeval k
  have key : ∀ F : MvPolynomial σ k, μ (Φ (e.symm F)) = aeval x F := by
    intro F
    induction F using MvPolynomial.induction_on with
    | C a =>
      rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, AlgHom.commutes, AlgHom.commutes,
        Algebra.TensorProduct.algebraMap_apply]
      simp [μ]
    | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, map_mul, map_mul, hp, algebraTensorAlgEquiv_symm_X]
      simp [μ, Φ, phi_is_nonzero, x0]
  have ker : ∀ F ∈ RingHom.ker (aeval x : MvPolynomial σ k →ₐ[k] L), Φ (e.symm F) = 0 := by
    rw [← hG]
    intro F hF
    have : Ideal.span (MvPolynomial.map (algebraMap drop_first_var_aeval k) '' G) ≤ RingHom.ker (Φ.toRingHom.comp e.symm.toRingHom) := by
      rw [Ideal.span_le]
      rintro _ ⟨g, hg, rfl⟩
      have h1 : e.symm (MvPolynomial.map (algebraMap drop_first_var_aeval k) g) = 1 ⊗ₜ g := by
        rw [AlgEquiv.symm_apply_eq, algebraTensorAlgEquiv_tmul, one_smul]
      have h2 : phi_is_nonzero g = 0 := by
        apply Subtype.ext
        rw [phi_bound, ZeroMemClass.coe_zero, ← MvPolynomial.aeval_map_algebraMap k]
        exact (RingHom.mem_ker).mp (hG ▸ Ideal.subset_span ⟨g, hg, rfl⟩)
      change Φ (e.symm _) = 0
      rw [h1]
      simp [Φ, h2]
    exact this hF
  have fraction_ring_representation : ∀ w : k ⊗[drop_first_var_aeval] K0, ∃ (u : k ⊗[drop_first_var_aeval] MvPolynomial σ drop_first_var_aeval) (q : MvPolynomial σ drop_first_var_aeval), phi_is_nonzero q ≠ 0 ∧
      (1 ⊗ₜ phi_is_nonzero q) * w = Φ u := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => exact ⟨0, 1, by simp, by simp⟩
    | tmul κ z =>
      obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_range_iff (F := drop_first_var_aeval) (i := x) (x := (z : L))).mp z.2
      by_cases hs : phi_is_nonzero s = 0
      · have hz : z = 0 := by
          apply Subtype.ext
          rw [hrs, ← phi_bound s, hs]
          simp
        exact ⟨0, 1, by simp, by simp [hz]⟩
      · refine ⟨κ ⊗ₜ r, s, hs, ?_⟩
        have hz : phi_is_nonzero s * z = phi_is_nonzero r := by
          apply Subtype.ext
          rw [MulMemClass.coe_mul, hrs, phi_bound, phi_bound, mul_div_cancel₀]
          rwa [← phi_bound, ne_eq, ZeroMemClass.coe_eq_zero]
        simp [Φ, hz]
    | add w w' h h' =>
      obtain ⟨u, q, hq, hu⟩ := h
      obtain ⟨u', q', hq', hu'⟩ := h'
      refine ⟨(1 ⊗ₜ q') * u + (1 ⊗ₜ q) * u', q * q', by simpa using And.intro hq hq', ?_⟩
      simp only [map_add, map_mul]
      rw [← hu, ← hu']
      simp only [Φ, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      have : (1 : k) ⊗ₜ[drop_first_var_aeval] (phi_is_nonzero q * phi_is_nonzero q') = (1 ⊗ₜ phi_is_nonzero q) * (1 ⊗ₜ phi_is_nonzero q') := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rw [this]
      ring
  refine ⟨(injective_iff_map_eq_zero μ).mpr fun w hw => ?_, fun hx z => ?_⟩
  · obtain ⟨u, q, hq, hu⟩ := fraction_ring_representation w
    have h1 : Φ u = 0 := by
      have := key (e u)
      rw [AlgEquiv.symm_apply_apply] at this
      have h0 : aeval x (e u) = 0 := by rw [← this, ← hu, map_mul, hw, mul_zero]
      have := ker (e u) (RingHom.mem_ker.mpr h0)
      rwa [AlgEquiv.symm_apply_apply] at this
    have : (1 ⊗ₜ (phi_is_nonzero q)⁻¹ : k ⊗[drop_first_var_aeval] K0) * ((1 ⊗ₜ phi_is_nonzero q) * w) = w := by
      rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul, inv_mul_cancel₀ hq,
        ← Algebra.TensorProduct.one_def, one_mul]
    rw [← this, hu, h1, mul_zero]
  · have hz : z ∈ IntermediateField.adjoin k (Set.range x) := hx ▸ IntermediateField.mem_top
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_range_iff (F := k) (i := x) (x := z)).mp hz
    exact ⟨Φ (e.symm r), Φ (e.symm s), by rw [key, key, hrs]⟩

end

section

open KaehlerDifferential TensorProduct

theorem kaehler_map_injective_pushout (drop_first_var_aeval k K0 B L : Type) [Field drop_first_var_aeval] [Field k] [Field K0] [CommRing B] [Field L]
    [Algebra drop_first_var_aeval k] [Algebra drop_first_var_aeval K0] [Algebra drop_first_var_aeval B] [Algebra k B] [Algebra K0 B]
    [IsScalarTower drop_first_var_aeval k B] [IsScalarTower drop_first_var_aeval K0 B] [Algebra.IsPushout drop_first_var_aeval k K0 B]
    [Algebra B L] [IsFractionRing B L] [Algebra k L] [Algebra K0 L] [Algebra drop_first_var_aeval L]
    [IsScalarTower k B L] [IsScalarTower K0 B L] [IsScalarTower drop_first_var_aeval K0 L] [IsScalarTower drop_first_var_aeval k L] :
    Function.Injective (KaehlerDifferential.map drop_first_var_aeval k K0 L) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  by_contra hx0
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero K0 hx0
  let e := tensorKaehlerEquiv drop_first_var_aeval k K0 B
  let ψ : Ω[B⁄k] →ₗ[B] B :=
    (AlgebraTensorModule.rid K0 B B).toLinearMap ∘ₗ LinearMap.baseChange B φ ∘ₗ e.symm.toLinearMap
  have h1 : (e.toLinearMap.restrictScalars K0) ∘ₗ TensorProduct.mk K0 B Ω[K0⁄drop_first_var_aeval] 1 = map drop_first_var_aeval k K0 B :=
    Derivation.liftKaehlerDifferential_unique _ _ (Derivation.ext fun a => by
      simp [e])
  have h2 : ψ (map drop_first_var_aeval k K0 B x) = algebraMap K0 B (φ x) := by
    rw [← h1]
    simp [ψ, Algebra.algebraMap_eq_smul_one]
  have h3 : map k k B L (map drop_first_var_aeval k K0 B x) = 0 := by
    have : (map k k B L).restrictScalars K0 ∘ₗ map drop_first_var_aeval k K0 B = map drop_first_var_aeval k K0 L :=
      Derivation.liftKaehlerDifferential_unique _ _ (Derivation.ext fun a => by
        simp [map_D, ← IsScalarTower.algebraMap_apply])
    rw [← hx, ← this]
    rfl
  obtain ⟨c, hc⟩ := IsLocalizedModule.exists_of_eq (S := nonZeroDivisors B) (f := map k k B L)
    (h3.trans (map_zero _).symm)
  have h4 := congrArg ψ hc
  rw [smul_zero, map_zero, Submonoid.smul_def, map_smul, h2, smul_eq_mul] at h4
  have h5 : algebraMap K0 B (φ x) = 0 := (mem_nonZeroDivisors_iff.mp c.2).1 _ h4
  apply hφ
  apply (algebraMap K0 L).injective
  rw [IsScalarTower.algebraMap_apply K0 B L, h5, map_zero, map_zero]

end

section

open TensorProduct

theorem valuation_sum_lt_one_valuation_subring_extension_3 {K : Type} [Field K] (V : ValuationSubring K) {ι : Type} (s : Finset ι) (a : ι → K)
    (h : ∀ i ∈ s, V.valuation (a i) < 1) : V.valuation (∑ i ∈ s, a i) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact Valuation.map_add_lt _ (h j (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem extend_valuation_subring_valuation_subring_extension_3 {drop_first_var_aeval k K0 L : Type} [Field drop_first_var_aeval] [Field k] [Field K0] [Field L]
    [Algebra drop_first_var_aeval k] [Algebra drop_first_var_aeval K0] [Algebra k L] [Algebra K0 L] [Algebra drop_first_var_aeval L]
    [IsScalarTower drop_first_var_aeval k L] [IsScalarTower drop_first_var_aeval K0 L]
    (hμ : Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom drop_first_var_aeval k L)
      (IsScalarTower.toAlgHom drop_first_var_aeval K0 L)))
    (kernel_vanishes_on_range_complement : ValuationSubring K0) (hV0 : ∀ a : drop_first_var_aeval, algebraMap drop_first_var_aeval K0 a ∈ kernel_vanishes_on_range_complement) :
    ∃ V : ValuationSubring L, (∀ a : k, algebraMap k L a ∈ V) ∧ V.comap (algebraMap K0 L) = kernel_vanishes_on_range_complement := by
  classical
  set μ := Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom drop_first_var_aeval k L) (IsScalarTower.toAlgHom drop_first_var_aeval K0 L)
  let e_two_arg_function : Subalgebra drop_first_var_aeval K0 := { kernel_vanishes_on_range_complement.toSubring with algebraMap_mem' := hV0 }
  let ι := Algebra.TensorProduct.map (AlgHom.id drop_first_var_aeval k) e_two_arg_function.val
  let A : Subring L := (μ.comp ι).range.toSubring
  have hmem : ∀ z ∈ kernel_vanishes_on_range_complement, algebraMap K0 L z ∈ A := fun z hz => ⟨1 ⊗ₜ ⟨z, hz⟩, by simp [μ, ι]⟩
  have hk : ∀ a : k, algebraMap k L a ∈ A := fun a => ⟨a ⊗ₜ 1, by simp [μ, ι]⟩
  let I : Ideal A := Ideal.span {a | ∃ m ∈ kernel_vanishes_on_range_complement.nonunits, (a : L) = algebraMap K0 L m}
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero drop_first_var_aeval (one_ne_zero : (1 : k) ≠ 0)
  let R : k ⊗[drop_first_var_aeval] K0 →ₗ[drop_first_var_aeval] K0 := TensorProduct.lift ((LinearMap.lsmul drop_first_var_aeval K0).comp ((φ 1)⁻¹ • φ))
  have hR1 : R 1 = 1 := by simp [R, Algebra.TensorProduct.one_def, hφ]
  have quadratic_fourier_bound : ∀ t m, m ∈ kernel_vanishes_on_range_complement.nonunits → kernel_vanishes_on_range_complement.valuation (R (ι t * 1 ⊗ₜ m)) < 1 := by
    intro t m hm
    rw [ValuationSubring.mem_nonunits_iff] at hm
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul κ w =>
      simp only [ι, R, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul, lift.tmul,
        LinearMap.comp_apply, LinearMap.lsmul_apply, mul_one, AlgHom.coe_id, id_eq, Subalgebra.coe_val]
      rw [Algebra.smul_def, map_mul, map_mul]
      have h1 : kernel_vanishes_on_range_complement.valuation (algebraMap drop_first_var_aeval K0 (((φ 1)⁻¹ • φ) κ)) ≤ 1 := (kernel_vanishes_on_range_complement.valuation_le_one_iff _).mpr (hV0 _)
      have h2 : kernel_vanishes_on_range_complement.valuation (w : K0) ≤ 1 := (kernel_vanishes_on_range_complement.valuation_le_one_iff _).mpr w.2
      calc _ ≤ kernel_vanishes_on_range_complement.valuation m := by
            rw [← mul_assoc]
            exact mul_le_of_le_one_left' (mul_le_one' h1 h2)
        _ < 1 := hm
    | add t t' h h' =>
      rw [map_add, add_mul, map_add]
      exact Valuation.map_add_lt _ h h'
  have hI : I ≠ ⊤ := by
    intro htop
    have h1 : (1 : A) ∈ I := htop ▸ Submodule.mem_top
    obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.mp h1
    choose t ht using fun i => (f i).2
    choose m hm hgm using fun i => (g i).2
    have e : μ (∑ i, ι (t i) * 1 ⊗ₜ m i) = μ 1 := by
      rw [map_sum, map_one]
      have := congrArg Subtype.val hfg
      rw [AddSubmonoidClass.coe_finset_sum, OneMemClass.coe_one] at this
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_eq_mul, MulMemClass.coe_mul, map_mul]
      congr 1
      · exact ht i
      · rw [hgm i]
        simp [μ]
    have := congrArg R (hμ e)
    rw [hR1, map_sum] at this
    have := valuation_sum_lt_one_valuation_subring_extension_3 kernel_vanishes_on_range_complement Finset.univ _ fun i _ => quadratic_fourier_bound (t i) (m i) (hm i)
    simp_all
  obtain ⟨V, mem_v_all, h_deriv_integrable_2⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  refine ⟨V, fun a => mem_v_all (hk a), ?_⟩
  ext z
  refine ⟨fun hz => ?_, fun hz => mem_v_all (hmem z hz)⟩
  by_contra norm_nonneg_z
  have frame_derivative_formula : 1 < kernel_vanishes_on_range_complement.valuation z := by
    rw [← not_le, ValuationSubring.valuation_le_one_iff]
    exact norm_nonneg_z
  have hinv : z⁻¹ ∈ kernel_vanishes_on_range_complement.nonunits := by
    rw [ValuationSubring.mem_nonunits_iff, map_inv₀]
    exact inv_lt_one_of_one_lt₀ frame_derivative_formula
  have coordinate_satisfies_H : z ≠ 0 := by rintro rfl; simp at frame_derivative_formula
  have h_mem_iff_mul_eq_zero : (⟨algebraMap K0 L z⁻¹, hmem _ (kernel_vanishes_on_range_complement.nonunits_subset hinv)⟩ : A) ∈ I :=
    Ideal.subset_span ⟨z⁻¹, hinv, rfl⟩
  have := h_deriv_integrable_2 ⟨_, h_mem_iff_mul_eq_zero, rfl⟩
  change algebraMap K0 L z⁻¹ ∈ V.nonunits at this
  rw [ValuationSubring.mem_nonunits_iff] at this
  have hz' : V.valuation (algebraMap K0 L z) ≤ 1 := (V.valuation_le_one_iff _).mpr hz
  have : V.valuation (algebraMap K0 L z * algebraMap K0 L z⁻¹) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hz') this
  rw [← map_mul, mul_inv_cancel₀ coordinate_satisfies_H, map_one, map_one] at this
  exact lt_irrefl _ this

end

section

open TensorProduct

theorem embedding_into_complex_of_small_cardinality (E : Type) [Field E] [CharZero E]
    (hE : Cardinal.mk E ≤ Cardinal.continuum) : Nonempty (E →+* ℂ) := by
  let P := MvPolynomial ℂ E
  let F := FractionRing P
  let Ω := AlgebraicClosure F
  let i : E →+* Ω := (algebraMap F Ω).comp ((algebraMap P F).comp (algebraMap E P))
  have hi : Function.Injective i := i.injective
  have : CharZero Ω := charZero_of_injective_ringHom hi
  have hP : Cardinal.mk P = Cardinal.continuum := by
    rw [MvPolynomial.cardinalMk_eq_max, Cardinal.mk_complex]
    exact le_antisymm (max_le (max_le hE le_rfl) Cardinal.aleph0_le_continuum)
      ((le_max_right _ _).trans (le_max_left _ _))
  have sym_implies : Cardinal.mk Ω = Cardinal.continuum := by
    apply le_antisymm
    · have h := Algebra.IsAlgebraic.cardinalMk_le_max F Ω
      rw [Cardinal.mk_fractionRing, hP] at h
      exact h.trans (max_le le_rfl Cardinal.aleph0_le_continuum)
    · rw [← hP]
      exact Cardinal.mk_le_of_injective
        ((algebraMap F Ω).injective.comp (IsFractionRing.injective P F))
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero (K := Ω) (L := ℂ)
    (by rw [sym_implies]; exact Cardinal.aleph0_lt_continuum)
    (Cardinal.eq.1 (sym_implies.trans Cardinal.mk_complex.symm))
  exact ⟨e.toRingHom.comp i⟩

theorem kaehler_map_injective_tensor_dense {drop_first_var_aeval k K0 L : Type} [Field drop_first_var_aeval] [Field k] [Field K0] [Field L]
    [Algebra drop_first_var_aeval k] [Algebra drop_first_var_aeval K0] [Algebra k L] [Algebra K0 L] [Algebra drop_first_var_aeval L]
    [IsScalarTower drop_first_var_aeval k L] [IsScalarTower drop_first_var_aeval K0 L]
    (hμ : Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom drop_first_var_aeval k L)
      (IsScalarTower.toAlgHom drop_first_var_aeval K0 L)))
    (fraction_surj : ∀ z : L, ∃ a b : k ⊗[drop_first_var_aeval] K0,
      z = Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom drop_first_var_aeval k L) (IsScalarTower.toAlgHom drop_first_var_aeval K0 L) a /
        Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom drop_first_var_aeval k L) (IsScalarTower.toAlgHom drop_first_var_aeval K0 L) b) :
    Function.Injective (KaehlerDifferential.map drop_first_var_aeval k K0 L) := by
  set μ := Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom drop_first_var_aeval k L) (IsScalarTower.toAlgHom drop_first_var_aeval K0 L)
  letI := Algebra.TensorProduct.rightAlgebra (R := drop_first_var_aeval) (A := k) (B := K0)
  letI : Algebra (k ⊗[drop_first_var_aeval] K0) L := μ.toRingHom.toAlgebra
  haveI : IsScalarTower k (k ⊗[drop_first_var_aeval] K0) L := IsScalarTower.of_algebraMap_eq fun a => by
    simp [RingHom.algebraMap_toAlgebra, μ, Algebra.TensorProduct.algebraMap_apply]
  haveI : IsScalarTower K0 (k ⊗[drop_first_var_aeval] K0) L := IsScalarTower.of_algebraMap_eq fun a => by
    simp [RingHom.algebraMap_toAlgebra, μ, Algebra.TensorProduct.right_algebraMap_apply]
  haveI : FaithfulSMul (k ⊗[drop_first_var_aeval] K0) L := (faithfulSMul_iff_algebraMap_injective _ _).mpr hμ
  haveI : IsFractionRing (k ⊗[drop_first_var_aeval] K0) L := IsFractionRing.of_field _ _ fraction_surj
  exact kaehler_map_injective_pushout drop_first_var_aeval k K0 (k ⊗[drop_first_var_aeval] K0) L

end

end bounded_height_framework.valuation_algebraic_dependence_2.dual_extension_main_theorem

namespace bounded_height_framework.valuation_algebraic_dependence_2

open TensorProduct bounded_height_framework.valuation_algebraic_dependence_2.dual_extension_main_theorem

theorem artin_property_implies_algebraic_dependence (h : artin_property_statement) : algebraic_dependence_criterion_valuation_algebraic_dependence_2 := by
  intro k L Λ _ _ _ _ _ τ m s y hK hτ hm s0 H hy
  classical
  have h_sequence_prop : ∀ V : ValuationSubring L, ∃ (c : Λ → L) (A : Finset L) (b : Λ → L → L),
      (∀ a, algebraMap k L a ∈ V) → (∀ i, c i ≠ 0 ∧
        (c i)⁻¹ • τ i = ∑ a ∈ A, b i a • (a⁻¹ • KaehlerDifferential.D k L a)) ∧
      (∀ i, ∀ a ∈ A, b i a ∈ V) ∧ s * ∏ i, c i ^ m ∈ V ∧ ∀ j, (s * ∏ i, c i ^ m) * y j ∈ V := by
    intro V
    by_cases hV : ∀ a, algebraMap k L a ∈ V
    · obtain ⟨c, hc, h2, h3⟩ := H V hV
      choose f hf using fun i => Finsupp.mem_span_range_iff_exists_finsupp.mp (hc i).2
      refine ⟨c, Finset.univ.biUnion fun i => (f i).support, fun i a => (f i a : L),
        fun _ => ⟨fun i => ⟨(hc i).1, ?_⟩, fun i a _ => (f i a).2, h2, h3⟩⟩
      rw [← hf i, Finsupp.sum_of_support_subset (f i) (Finset.subset_biUnion_of_mem (fun i => (f i).support) (Finset.mem_univ i))]
      · rfl
      · intro a _
        exact zero_smul _ _
    · exact ⟨1, ∅, 0, fun h => absurd h hV⟩
  choose c A b hd using h_sequence_prop
  let T : ValuationSubring L → Finset L := fun V => (Finset.univ ×ˢ A V).image (fun p => b V p.1 p.2) ∪
    {s * ∏ i, c V i ^ m} ∪ Finset.univ.image (fun j => (s * ∏ i, c V i ^ m) * y j)
  have hT : ∀ V : ValuationSubring L, (∀ a, algebraMap k L a ∈ V) → ∀ t ∈ T V, t ∈ V := by
    intro V hV t ht
    obtain ⟨-, h2, h3, h4⟩ := hd V hV
    simp only [T, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_singleton] at ht
    rcases ht with (⟨p, hp, rfl⟩ | rfl) | ⟨j, rfl⟩
    exacts [h2 _ _ hp, h3, h4 j]
  obtain ⟨F, h_diophantine_result, h_bounded_transversal⟩ := finite_index_subgroup_has_bounded_transversal T hT
  obtain ⟨product_triple_family, implies_sum_bounds, -⟩ := h_bounded_transversal ⊤ fun _ => trivial
  obtain ⟨S0, hS0⟩ := hK
  let X : Finset L := S0 ∪ {s} ∪ Finset.univ.image y ∪ F.biUnion fun W =>
    Finset.univ.image (c W) ∪ A W ∪ (Finset.univ ×ˢ A W).image fun p => b W p.1 p.2
  have hXs : s ∈ X := by simp [X]
  have h_x_eq_four_y_sq : ∀ j, y j ∈ X := fun j => by simp [X]
  have h_analytic_at_3 : ∀ W ∈ F, ∀ i, c W i ∈ X := fun W hW i => by
    simp only [X, Finset.mem_union, Finset.mem_biUnion]
    exact Or.inr ⟨W, hW, by simp⟩
  have h_analytic_at : ∀ W ∈ F, ∀ a ∈ A W, a ∈ X := fun W hW a ha => by
    simp only [X, Finset.mem_union, Finset.mem_biUnion]
    exact Or.inr ⟨W, hW, by simp [ha]⟩
  have h_witness_114 : ∀ W ∈ F, ∀ i, ∀ a ∈ A W, b W i a ∈ X := fun W hW i a ha => by
    simp only [X, Finset.mem_union, Finset.mem_biUnion]
    refine Or.inr ⟨W, hW, Or.inr (Finset.mem_image.mpr ⟨(i, a), by simp [ha], rfl⟩)⟩
  let x : X → L := Subtype.val
  have h_in_closure : IntermediateField.adjoin k (Set.range x) = ⊤ := by
    rw [Subtype.range_coe_subtype, Finset.setOf_mem, eq_top_iff, ← hS0]
    exact IntermediateField.adjoin.mono _ _ _ (by intro z hz; simp [X, hz])
  obtain ⟨G', hG'⟩ := (IsNoetherian.noetherian (RingHom.ker (MvPolynomial.aeval x : MvPolynomial X k →ₐ[k] L)))
  let drop_first_var_aeval : Subfield k := Subfield.closure (G'.biUnion fun g => g.coeffs : Set k)
  obtain ⟨ι⟩ := embedding_into_complex_of_small_cardinality drop_first_var_aeval ((Subfield.cardinalMk_closure_le_max _).trans
    (max_le ((Finset.finite_toSet _).lt_aleph0.le.trans Cardinal.aleph0_le_continuum) Cardinal.aleph0_le_continuum))
  letI : Algebra drop_first_var_aeval ℂ := ι.toAlgebra
  let G : Set (MvPolynomial X drop_first_var_aeval) := {g | MvPolynomial.map (algebraMap drop_first_var_aeval k) g ∈ G'}
  have hG : Ideal.span (MvPolynomial.map (algebraMap drop_first_var_aeval k) '' G) =
      RingHom.ker (MvPolynomial.aeval x : MvPolynomial X k →ₐ[k] L) := by
    rw [← hG']
    congr 1
    ext g
    refine ⟨fun ⟨g_at_base, hg0, e⟩ => e ▸ hg0, fun hg => ?_⟩
    obtain ⟨g_at_base, rfl⟩ := (MvPolynomial.mem_range_map_iff_coeffs_subset (f := algebraMap drop_first_var_aeval k) (x := g)).mpr fun a ha =>
      ⟨⟨a, Subfield.subset_closure (by simp only [Finset.coe_biUnion]; exact Set.mem_biUnion hg ha)⟩, rfl⟩
    exact ⟨g_at_base, hg, rfl⟩
  obtain ⟨hμ, fraction_surj⟩ := tensor_product_injective_and_dense x G hG
  set K0 := IntermediateField.adjoin drop_first_var_aeval (Set.range x)
  have sym_implies := kaehler_map_injective_tensor_dense hμ (fraction_surj h_in_closure)
  have hX : ∀ z ∈ X, z ∈ K0 := fun z hz => IntermediateField.subset_adjoin _ _ ⟨⟨z, hz⟩, rfl⟩
  let lift_submodule_to_quotient : L → K0 := fun z => if hz : z ∈ K0 then ⟨z, hz⟩ else 0
  have hl' : ∀ z ∈ X, algebraMap K0 L (lift_submodule_to_quotient z) = z := fun z hz => by simp [lift_submodule_to_quotient, hX z hz]
  have aeval_homogeneous_scaling_span_integrality_transcendence : ∀ (l : K0) (ω : Ω[L⁄k]), l • ω = algebraMap K0 L l • ω := fun l ω => (algebraMap_smul L l ω).symm
  let rho_decomposition_exists : ValuationSubring L → Λ → Ω[K0⁄drop_first_var_aeval] := fun W i =>
    ∑ a ∈ A W, lift_submodule_to_quotient (b W i a) • ((lift_submodule_to_quotient a)⁻¹ • KaehlerDifferential.D drop_first_var_aeval K0 (lift_submodule_to_quotient a))
  have group_convolution_form : ∀ W ∈ F, ∀ i, KaehlerDifferential.map drop_first_var_aeval k K0 L (rho_decomposition_exists W i) = (c W i)⁻¹ • τ i := by
    intro W hW i
    rw [((hd W (h_diophantine_result W hW)).1 i).2, map_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [map_smul, map_smul, KaehlerDifferential.map_D, aeval_homogeneous_scaling_span_integrality_transcendence, aeval_homogeneous_scaling_span_integrality_transcendence, map_inv₀, hl' _ (h_witness_114 W hW i a ha),
      hl' _ (h_analytic_at W hW a ha)]
  let h_intro_64 : Λ → Ω[K0⁄drop_first_var_aeval] := fun i => lift_submodule_to_quotient (c product_triple_family i) • rho_decomposition_exists product_triple_family i
  have map_drop_eq_tau : ∀ i, KaehlerDifferential.map drop_first_var_aeval k K0 L (h_intro_64 i) = τ i := fun i => by
    rw [map_smul, aeval_homogeneous_scaling_span_integrality_transcendence, group_convolution_form product_triple_family implies_sum_bounds, hl' _ (h_analytic_at_3 product_triple_family implies_sum_bounds i), smul_smul,
      mul_inv_cancel₀ ((hd product_triple_family (h_diophantine_result product_triple_family implies_sum_bounds)).1 i).1, one_smul]
  have g_nonzero_tau : LinearIndependent K0 h_intro_64 := by
    have : LinearIndependent K0 (KaehlerDifferential.map drop_first_var_aeval k K0 L ∘ h_intro_64) := by
      rw [show (KaehlerDifferential.map drop_first_var_aeval k K0 L ∘ h_intro_64) = τ from funext map_drop_eq_tau]
      exact hτ.restrict_scalars' K0
    exact this.of_comp _
  have hFG : (⊤ : IntermediateField drop_first_var_aeval K0).FG := by
    refine ⟨X.image lift_submodule_to_quotient, ?_⟩
    apply IntermediateField.map_injective K0.val
    rw [IntermediateField.adjoin_map, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val]
    congr 1
    ext z
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, IntermediateField.coe_val]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨⟨w, hw⟩, (hl' w hw).symm⟩
    · rintro ⟨⟨w, hw⟩, rfl⟩
      exact ⟨lift_submodule_to_quotient w, ⟨w, hw, rfl⟩, hl' w hw⟩
  have H0 : ∀ kernel_vanishes_on_range_complement : ValuationSubring K0, (∀ a, algebraMap drop_first_var_aeval K0 a ∈ kernel_vanishes_on_range_complement) → ∃ c0 : Λ → K0,
      (∀ i, c0 i ≠ 0 ∧ (c0 i)⁻¹ • h_intro_64 i ∈ option_bool_fin_pair_type drop_first_var_aeval kernel_vanishes_on_range_complement) ∧ lift_submodule_to_quotient s * ∏ i, c0 i ^ m ∈ kernel_vanishes_on_range_complement ∧
        ∀ j, (lift_submodule_to_quotient s * ∏ i, c0 i ^ m) * lift_submodule_to_quotient (y j) ∈ kernel_vanishes_on_range_complement := by
    intro kernel_vanishes_on_range_complement hV0
    obtain ⟨V, h_k_upper, hVc⟩ := extend_valuation_subring_valuation_subring_extension_3 hμ kernel_vanishes_on_range_complement hV0
    obtain ⟨W, hW, h_witness_153⟩ := h_bounded_transversal V h_k_upper
    have kernel_vanishes_range : ∀ z : K0, algebraMap K0 L z ∈ V → z ∈ kernel_vanishes_on_range_complement := fun z hz =>
      hVc ▸ (ValuationSubring.mem_comap.mpr hz)
    obtain ⟨hc, -, -, -⟩ := hd W (h_diophantine_result W hW)
    have p_eq_maximal_ideal : algebraMap K0 L (lift_submodule_to_quotient s * ∏ i, lift_submodule_to_quotient (c W i) ^ m) = s * ∏ i, c W i ^ m := by
      rw [map_mul, map_prod]
      simp only [map_pow, hl' _ hXs, hl' _ (h_analytic_at_3 W hW _)]
    refine ⟨fun i => lift_submodule_to_quotient (c W i), fun i => ⟨?_, ?_⟩, kernel_vanishes_range _ ?_, fun j => kernel_vanishes_range _ ?_⟩
    · intro h0
      have k_nonneg : lift_submodule_to_quotient (c W i) = 0 := h0
      apply (hc i).1
      rw [← hl' _ (h_analytic_at_3 W hW i), k_nonneg, map_zero]
    · have : (lift_submodule_to_quotient (c W i))⁻¹ • h_intro_64 i = rho_decomposition_exists W i := by
        apply sym_implies
        rw [map_smul, aeval_homogeneous_scaling_span_integrality_transcendence, map_drop_eq_tau, group_convolution_form W hW, map_inv₀, hl' _ (h_analytic_at_3 W hW i)]
      rw [this]
      refine Submodule.sum_mem _ fun a ha => ?_
      have le_valuation_subring : lift_submodule_to_quotient (b W i a) ∈ kernel_vanishes_on_range_complement := kernel_vanishes_range _ (by
        rw [hl' _ (h_witness_114 W hW i a ha)]
        exact h_witness_153 _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨(i, a), Finset.mem_product.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩))))
      exact Submodule.smul_mem _ (⟨_, le_valuation_subring⟩ : kernel_vanishes_on_range_complement) (Submodule.subset_span ⟨lift_submodule_to_quotient a, rfl⟩)
    · rw [p_eq_maximal_ideal]
      exact h_witness_153 _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)))
    · rw [map_mul, p_eq_maximal_ideal, hl' _ (h_x_eq_four_y_sq j)]
      exact h_witness_153 _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))
  have hy0 : AlgebraicIndependent drop_first_var_aeval (fun j => lift_submodule_to_quotient (y j)) := by
    refine AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom drop_first_var_aeval K0 L) ?_
    have : (IsScalarTower.toAlgHom drop_first_var_aeval K0 L) ∘ (fun j => lift_submodule_to_quotient (y j)) = y := funext fun j => hl' _ (h_x_eq_four_y_sq j)
    rw [this]
    exact hy.restrictScalars (algebraMap drop_first_var_aeval k).injective
  have hs0 : lift_submodule_to_quotient s ≠ 0 := by
    intro h0
    apply s0
    rw [← hl' _ hXs, h0, map_zero]
  exact h drop_first_var_aeval K0 Λ h_intro_64 m (lift_submodule_to_quotient s) (fun j => lift_submodule_to_quotient (y j)) hFG g_nonzero_tau hm hs0 H0 hy0

end bounded_height_framework.valuation_algebraic_dependence_2
