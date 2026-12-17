import Proofs.symmetry_defect_polynomials
set_option maxSynthPendingDepth 3

set_option autoImplicit false

namespace reduction_valuation_roth.algebraic_closure_transfer
open MvPolynomial IntermediateField E291425
noncomputable section
variable {k Ω K ι σ τ : Type} [Field k] [Field Ω] [Field K] [Algebra k Ω] [Algebra k K]

variable (k) in
def algebraic_closure_restricted (s : Set Ω) : IntermediateField k Ω := (algebraicClosure (adjoin k s) Ω).restrictScalars k
theorem mem_algebraic_closure_iff_is_algebraic_algebraic_closure_transfer {s : Set Ω} {a : Ω} : a ∈ algebraic_closure_restricted k s ↔ IsAlgebraic (adjoin k s) a := mem_algebraicClosure_iff
instance algebraic_closure_is_alg_closed_algebraic_closure_transfer [IsAlgClosed Ω] (s : Set Ω) : IsAlgClosed (algebraic_closure_restricted k s) :=
  (algebraicClosure.isAlgClosure (adjoin k s) Ω).isAlgClosed
theorem algebraic_closure_monotone_algebraic_closure_transfer_3 {s s' : Set Ω} (h : s ⊆ algebraic_closure_restricted k s') : algebraic_closure_restricted k s ≤ algebraic_closure_restricted k s' := by
  intro a ha
  rw [mem_algebraic_closure_iff_is_algebraic_algebraic_closure_transfer] at ha ⊢
  have hle : adjoin k s ≤ algebraic_closure_restricted k s' := adjoin_le_iff.mpr h
  have h1 : IsAlgebraic (algebraic_closure_restricted k s') a :=
    IsAlgebraic.tower_top_of_subalgebra_le (A := (adjoin k s).toSubalgebra) (B := (algebraic_closure_restricted k s').toSubalgebra) hle ha
  have h2 : IsAlgebraic (algebraicClosure (adjoin k s') Ω) a := h1
  exact h2.restrictScalars (adjoin k s')
theorem algebraic_closure_equiv_under_algebra_map (j : Ω →ₐ[k] K) (s : Set Ω) (a : Ω) : j a ∈ algebraic_closure_restricted k (j '' s) ↔ a ∈ algebraic_closure_restricted k s := by
  rw [mem_algebraic_closure_iff_is_algebraic_algebraic_closure_transfer, mem_algebraic_closure_iff_is_algebraic_algebraic_closure_transfer, ← adjoin_map]
  exact isAlgebraic_ringHom_iff_of_comp_eq (equivMap (adjoin k s) j) j j.injective (by ext; rfl)
theorem theta_transform_phase_under_lattice_shift (j : Ω →ₐ[k] K) (s : Set Ω) : sqrt_eight_lambda_eta k (j '' s) = sqrt_eight_lambda_eta k s := by
  rw [sqrt_eight_lambda_eta, sqrt_eight_lambda_eta, ← adjoin_map]
  exact ((adjoin k s).equivMap j).trdeg_eq.symm
theorem finite_set_transcendence_degree_is_natural {s : Set Ω} (hs : s.Finite) : ∃ n : ℕ, sqrt_eight_lambda_eta k s = n := by
  have : Algebra.EssFiniteType k (adjoin k s) := essFiniteType_iff.mpr (fg_adjoin_of_finite hs)
  exact Cardinal.lt_aleph0.mp (trdeg_lt_aleph0 k (adjoin k s))
theorem transcendence_degree_union_formula (s s' : Set Ω) : sqrt_eight_lambda_eta k (s ∪ s') = sqrt_eight_lambda_eta k s + sqrt_eight_lambda_eta (adjoin k s) s' := by
  have : FaithfulSMul (adjoin k s) (adjoin (adjoin k s) s') :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingHom.injective _)
  unfold sqrt_eight_lambda_eta
  rw [trdeg_add_eq k (adjoin k s) (A := adjoin (adjoin k s) s'), ← adjoin_adjoin_left]
  rfl
theorem transcendence_degree_monotone_algebraic_closure_transfer {s s' : Set Ω} (h : s ⊆ algebraic_closure_restricted k s') : sqrt_eight_lambda_eta k s ≤ sqrt_eight_lambda_eta k s' := by
  let E := adjoin k s'
  let L := algebraicClosure E Ω
  have hle : ∀ x ∈ adjoin k s, x ∈ L := fun _ hx => (adjoin_le_iff.mpr h : adjoin k s ≤ algebraic_closure_restricted k s') hx
  let f : adjoin k s →ₐ[k] L :=
    { toFun := fun x => ⟨x.1, hle x.1 x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have hf : Function.Injective f := fun x y hxy => Subtype.ext (congrArg Subtype.val hxy :)
  have h1 : sqrt_eight_lambda_eta k s ≤ Algebra.trdeg k L := trdeg_le_of_injective f hf
  have : FaithfulSMul k E := (faithfulSMul_iff_algebraMap_injective k E).mpr (algebraMap k E).injective
  have : FaithfulSMul E L := (faithfulSMul_iff_algebraMap_injective E L).mpr (algebraMap E L).injective
  have h2 : Algebra.trdeg k E + Algebra.trdeg E L = Algebra.trdeg k L := trdeg_add_eq k E
  rw [trdeg_eq_zero (R := E) (A := L), add_zero] at h2
  exact h1.trans h2.ge
theorem transcendence_degree_anti_mono_in_field {E E' : IntermediateField k Ω} (h : E ≤ E') (s : Set Ω) : sqrt_eight_lambda_eta E' s ≤ sqrt_eight_lambda_eta E s := by
  set A := adjoin E' s
  let t : Set A := Subtype.val ⁻¹' s
  have htop : adjoin E' t = ⊤ := by
    apply lift_injective
    rw [lift_adjoin, lift_top, Set.image_preimage_eq_inter_range, Subtype.range_coe_subtype]
    exact le_antisymm (adjoin_le_iff.mpr fun x hx => subset_adjoin E' s hx.1)
      (adjoin_le_iff.mpr fun x hx => subset_adjoin E' _ ⟨hx, subset_adjoin E' s hx⟩)
  have : Algebra.IsAlgebraic (Algebra.adjoin E' t) A := by
    rw [← isAlgebraic_adjoin_iff_top]
    constructor
    intro x
    have hx : x ∈ adjoin E' t := htop ▸ IntermediateField.mem_top
    exact isAlgebraic_algebraMap (⟨x, hx⟩ : adjoin E' t)
  have : FaithfulSMul E' A := (faithfulSMul_iff_algebraMap_injective E' A).mpr (algebraMap E' A).injective
  obtain ⟨b, hbt, hb⟩ := exists_isTranscendenceBasis_subset (R := E') t
  let : Algebra E E' := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower E E' Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have sym_implies : AlgebraicIndependent E (fun x : b => ((x : A) : Ω)) :=
    (hb.1.map' (f := A.val) Subtype.val_injective).restrictScalars (RingHom.injective _)
  let f : b → adjoin E s := fun x => ⟨((x : A) : Ω), subset_adjoin E s (hbt x.2)⟩
  have hf : AlgebraicIndependent E f := AlgebraicIndependent.of_comp (adjoin E s).val sym_implies
  rw [sqrt_eight_lambda_eta, sqrt_eight_lambda_eta, ← hb.cardinalMk_eq_trdeg]
  exact hf.cardinalMk_le_trdeg
theorem trdeg_invariant_under_algebraic_extension (R S A : Type) [Field R] [Field S] [Field A] [Algebra R S]
    [Algebra S A] [Algebra R A] [IsScalarTower R S A] [Algebra.IsAlgebraic R S] :
    Algebra.trdeg S A = Algebra.trdeg R A := by
  rw [← trdeg_add_eq R S (A := A), trdeg_eq_zero (R := R) (A := S), zero_add]

theorem trdeg_invariant_under_algebraic_extension_right (R S A : Type) [Field R] [Field S] [Field A] [Algebra R S]
    [Algebra S A] [Algebra R A] [IsScalarTower R S A] [Algebra.IsAlgebraic S A] :
    Algebra.trdeg R S = Algebra.trdeg R A := by
  rw [← trdeg_add_eq R S (A := A), trdeg_eq_zero (R := S) (A := A), add_zero]

theorem transcendence_degree_over_algebraic_closure_eq_adjoin (s₀ s : Set Ω) : sqrt_eight_lambda_eta (algebraic_closure_restricted k s₀) s = sqrt_eight_lambda_eta (adjoin k s₀) s := by
  set E := adjoin k s₀
  set L := algebraic_closure_restricted k s₀
  have h_etale_field : E ≤ L := fun x hx => mem_algebraic_closure_iff_is_algebraic_algebraic_closure_transfer.2 (isAlgebraic_algebraMap (⟨x, hx⟩ : E))
  let _ : Algebra E L := (IntermediateField.inclusion h_etale_field).toRingHom.toAlgebra
  have : IsScalarTower E L Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic E L := ⟨fun x =>
    (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom E L Ω) Subtype.val_injective).1 (mem_algebraic_closure_iff_is_algebraic_algebraic_closure_transfer.1 x.2)⟩
  set F := IntermediateField.adjoin L s
  set F' := IntermediateField.adjoin E s
  have hle : F' ≤ F.restrictScalars E :=
    IntermediateField.adjoin_le_iff.2 fun x hx => IntermediateField.subset_adjoin L s hx
  let _ : Algebra F' F := ((IntermediateField.inclusion hle).toRingHom : F' →+* F).toAlgebra
  have : IsScalarTower E F' F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower F' F Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hF : F.toSubfield ≤ (algebraicClosure F' Ω).toSubfield := by
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
    rintro x (⟨y, rfl⟩ | hx)
    · exact mem_algebraicClosure_iff.2 ((mem_algebraic_closure_iff_is_algebraic_algebraic_closure_transfer.1 y.2).tower_top F')
    · exact mem_algebraicClosure_iff.2
        (isAlgebraic_algebraMap (⟨x, IntermediateField.subset_adjoin E s hx⟩ : F'))
  have : Algebra.IsAlgebraic F' F := ⟨fun z =>
    (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom F' F Ω) Subtype.val_injective).1
      (mem_algebraicClosure_iff.1 (hF z.2))⟩
  unfold sqrt_eight_lambda_eta
  rw [trdeg_invariant_under_algebraic_extension E L F, ← trdeg_invariant_under_algebraic_extension_right E F' F]
theorem subset_algebraic_closure_algebraic_closure_transfer (s : Set Ω) : s ⊆ algebraic_closure_restricted k s := fun a ha =>
  mem_algebraic_closure_iff_is_algebraic_algebraic_closure_transfer.2 (isAlgebraic_algebraMap (⟨a, subset_adjoin k s ha⟩ : adjoin k s))

theorem cardinal_nat_add_le_implies_zero {n : ℕ} {x : Cardinal} (h : (n : Cardinal) + x ≤ n) : x = 0 := by
  have hx : x < Cardinal.aleph0 := (le_add_self.trans h).trans_lt Cardinal.natCast_lt_aleph0
  obtain ⟨m, rfl⟩ := Cardinal.lt_aleph0.1 hx
  have : n + m ≤ n := by exact_mod_cast h
  have : m = 0 := by omega
  simp [this]

theorem valuation_eq_on_subsets {s s' : Set Ω} (hs' : s'.Finite) (h : s ⊆ algebraic_closure_restricted k s') (ht : sqrt_eight_lambda_eta k s' ≤ sqrt_eight_lambda_eta k s) : algebraic_closure_restricted k s = algebraic_closure_restricted k s' := by
  refine le_antisymm (algebraic_closure_monotone_algebraic_closure_transfer_3 h) (algebraic_closure_monotone_algebraic_closure_transfer_3 ?_)
  obtain ⟨n, hn⟩ := finite_set_transcendence_degree_is_natural (k := k) hs'
  have hss : sqrt_eight_lambda_eta k s = n := le_antisymm (hn ▸ transcendence_degree_monotone_algebraic_closure_transfer h) (hn ▸ ht)
  have hu : sqrt_eight_lambda_eta k (s ∪ s') ≤ sqrt_eight_lambda_eta k s' :=
    transcendence_degree_monotone_algebraic_closure_transfer (Set.union_subset h (subset_algebraic_closure_algebraic_closure_transfer s'))
  rw [transcendence_degree_union_formula, hss, hn] at hu
  have h0 : sqrt_eight_lambda_eta (adjoin k s) s' = 0 := cardinal_nat_add_le_implies_zero hu
  have halg : Algebra.IsAlgebraic (adjoin k s) (adjoin (adjoin k s) s') :=
    trdeg_eq_zero_iff.1 h0
  intro a ha
  exact mem_algebraic_closure_iff_is_algebraic_algebraic_closure_transfer.2 ((IntermediateField.isAlgebraic_adjoin_iff_isAlgebraic _ _).1 halg a ha)
theorem fixed_point_in_subfield [CharZero k] [IsAlgClosed Ω] (E : IntermediateField k Ω) {a : Ω} (ha : IsAlgebraic E a)
    (h : ∀ φ : Ω ≃ₐ[k] Ω, (∀ x ∈ E, φ x = x) → φ a = a) : a ∈ E := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have hsep : IsSeparable E a := (minpoly.irreducible ha.isIntegral).separable
  have hc := reduction_valuation_roth.D.orbit_cardinality_eq_finrank (k := E) (Ω := Ω) (fun _ : Unit => a) (fun _ => hsep)
  have h_set_eq_singleton : {y' : Unit → Ω | ∃ τ : Ω ≃ₐ[E] Ω, y' = τ ∘ fun _ => a} = {fun _ => a} := by
    ext y'
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨τ, rfl⟩
      funext u
      exact h (τ.restrictScalars k) fun x hx => τ.commutes ⟨x, hx⟩
    · rintro rfl
      exact ⟨AlgEquiv.refl, rfl⟩
  rw [h_set_eq_singleton, Set.ncard_singleton, Set.range_const] at hc
  have hbot : adjoin E {a} = ⊥ := IntermediateField.finrank_eq_one_iff.mp hc.symm
  have ha' : a ∈ (⊥ : IntermediateField E Ω) := hbot ▸ mem_adjoin_simple_self E a
  obtain ⟨x, rfl⟩ := IntermediateField.mem_bot.mp ha'
  exact x.2
theorem galois_extension_root [IsAlgClosed Ω] (E : IntermediateField k Ω) {g r : Ω} (hg : IsAlgebraic E g)
    (hr : Polynomial.aeval r (minpoly E g) = 0) : ∃ φ : Ω ≃ₐ[k] Ω, (∀ x ∈ E, φ x = x) ∧ φ g = r := by
  let L := algebraicClosure E Ω
  have : Module.IsTorsionFree E L := DivisionSemiring.to_moduleIsTorsionFree
  have : IsAlgClosed L := (algebraicClosure.isAlgClosure E Ω).isAlgClosed
  have g_in_closure : g ∈ L := mem_algebraicClosure_iff.2 hg
  have h_r_in_l : r ∈ L :=
    mem_algebraicClosure_iff.2 ⟨minpoly E g, minpoly.ne_zero hg.isIntegral, hr⟩
  have exists_orthogonal_nilpotent_element : minpoly E (⟨g, g_in_closure⟩ : L) = minpoly E g :=
    (minpoly.algebraMap_eq (algebraMap L Ω).injective _).symm
  have h_minpoly_aeval : Polynomial.aeval (⟨r, h_r_in_l⟩ : L) (minpoly E (⟨g, g_in_closure⟩ : L)) = 0 := by
    rw [exists_orthogonal_nilpotent_element]
    apply (algebraMap L Ω).injective
    rw [← Polynomial.aeval_algebraMap_apply, map_zero]
    exact hr
  obtain ⟨ψ, hψ⟩ := IntermediateField.exists_algHom_of_splits_of_aeval (F := E) (E := L) (K := L)
    (fun x => ⟨Algebra.IsIntegral.isIntegral x, IsAlgClosed.splits _⟩) h_minpoly_aeval
  let τ : L ≃ₐ[E] L := AlgEquiv.ofBijective ψ (Algebra.IsAlgebraic.algHom_bijective ψ)
  obtain ⟨τ', hτ'⟩ := D.extend_alg_equiv_alg_closed L τ
  refine ⟨τ'.restrictScalars k, fun x hx => ?_, ?_⟩
  · simpa using τ'.commutes ⟨x, hx⟩
  · have := hτ' ⟨g, g_in_closure⟩
    simp only [τ, AlgEquiv.ofBijective_apply, hψ] at this
    simpa using this
theorem valuation_power_of_galois_invariant [IsAlgClosed Ω] (E : IntermediateField k Ω) {g : Ω} (hg : IsAlgebraic E g) (h0 : g ≠ 0) :
    ∃ (n : ℕ) (g' : Ω), 0 < n ∧ g' ∈ E ∧ g' ≠ 0 ∧ ∀ O : ValuationSubring Ω,
      (∀ φ : Ω ≃ₐ[k] Ω, (∀ x ∈ E, φ x = x) → O.valuation (φ g) = O.valuation g) → O.valuation g' = O.valuation g ^ n := by
  classical
  have hi : IsIntegral E g := hg.isIntegral
  set p := (minpoly E g).map (algebraMap E Ω) with hp
  have homogeneous_submodule_as_span : p.Splits := IsAlgClosed.splits p
  refine ⟨(minpoly E g).natDegree, algebraMap E Ω ((minpoly E g).coeff 0), minpoly.natDegree_pos hi,
    SetLike.coe_mem _, ?_, ?_⟩
  · exact (map_ne_zero_iff _ (algebraMap E Ω).injective).2 (minpoly.coeff_zero_ne_zero hi h0)
  intro O hO
  have bounded_integral_power_and_root : ∀ r ∈ p.roots, O.valuation r = O.valuation g := by
    intro r hr
    have hr' : Polynomial.aeval r (minpoly E g) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      exact (Polynomial.mem_roots'.1 hr).2
    obtain ⟨φ, galois_root, hφ⟩ := galois_extension_root E hg hr'
    rw [← hφ]
    exact hO φ galois_root
  have hc : algebraMap E Ω ((minpoly E g).coeff 0) = (-1) ^ p.natDegree * p.roots.prod := by
    rw [← Polynomial.coeff_map]
    exact homogeneous_submodule_as_span.coeff_zero_eq_prod_roots_of_monic ((minpoly.monic hi).map _)
  have hcard : Multiset.card p.roots = (minpoly E g).natDegree := by
    rw [← homogeneous_submodule_as_span.natDegree_eq_card_roots, hp, Polynomial.natDegree_map]
  rw [hc, map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul, map_multiset_prod,
    Multiset.map_congr rfl bounded_integral_power_and_root, Multiset.map_const', Multiset.prod_replicate, hcard]

theorem span_finite_index_finite [Finite ι] (y : ι → Ω) : (ratio_in_field y).Finite :=
  (Set.finite_range fun p : ι × ι => y p.1 / y p.2).subset fun _ ⟨i, j, h⟩ => ⟨(i, j), h.symm⟩
theorem is_rat_int_smul (y : ι → Ω) {c : Ω} (hc : c ≠ 0) : ratio_in_field (c • y) = ratio_in_field y := by
  ext a
  simp only [ratio_in_field, Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]
theorem span_algebraic_map_image (j : Ω →ₐ[k] K) (y : ι → Ω) : ratio_in_field (j ∘ y) = j '' ratio_in_field y := by
  ext a
  simp only [ratio_in_field, Set.mem_ofPred_eq, Set.mem_image, Function.comp_apply]
  constructor
  · rintro ⟨i, i', rfl⟩
    exact ⟨y i / y i', ⟨i, i', rfl⟩, map_div₀ j _ _⟩
  · rintro ⟨b, ⟨i, i', rfl⟩, rfl⟩
    exact ⟨i, i', map_div₀ j _ _⟩
theorem galois_fixed_span_scalar (φ : Ω →ₐ[k] Ω) (y : ι → Ω) (h : ∀ a ∈ ratio_in_field y, φ a = a) :
    ∃ t : Ω, t ≠ 0 ∧ φ ∘ y = t • y := by
  by_cases hy : ∃ j, y j ≠ 0
  · obtain ⟨j, hj⟩ := hy
    have h_ne_zero_14 : φ (y j) ≠ 0 := (map_ne_zero φ).mpr hj
    refine ⟨φ (y j) / y j, div_ne_zero h_ne_zero_14 hj, ?_⟩
    funext i
    have hi : φ (y i / y j) = y i / y j := h _ ⟨i, j, rfl⟩
    rw [map_div₀] at hi
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
    rw [div_eq_div_iff h_ne_zero_14 hj] at hi
    field_simp
    linear_combination hi
  · push Not at hy
    refine ⟨1, one_ne_zero, ?_⟩
    funext i
    simp [hy i]
theorem kernel_ideal_vanishes {L : Type} [Field L] [Algebra k L] {y : σ → L}
    {a : MvPolynomial σ k} (ha : a ∈ witt_ideal k y) : aeval y a = 0 :=
  RingHom.mem_ker.mp ha

theorem quotient_lift_injective_algebraic_closure_transfer {L : Type} [Field L] [Algebra k L] (y : σ → L) :
    Function.Injective
      (Ideal.Quotient.liftₐ (witt_ideal k y) (aeval y) fun _ => kernel_ideal_vanishes) := by
  refine (injective_iff_map_eq_zero _).mpr fun q hq => ?_
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (RingHom.mem_ker.mpr hq)

theorem quotient_lift_maps_X_to_y {L : Type} [Field L] [Algebra k L] (y : σ → L) (s : σ) :
    Ideal.Quotient.liftₐ (witt_ideal k y) (aeval y) (fun _ => kernel_ideal_vanishes)
      (Ideal.Quotient.mk _ (X s)) = y s :=
  aeval_X y s

theorem field_pushout_exists {x : σ → Ω} {x' : σ → K} (h : witt_ideal k x = witt_ideal k x') : ∃ (K₀ : Type) (_ : Field K₀) (_ : Algebra k K₀)
    (x₀ : σ → K₀) (j : K₀ →ₐ[k] Ω) (j' : K₀ →ₐ[k] K), j ∘ x₀ = x ∧ j' ∘ x₀ = x' := by
  have : (witt_ideal k x).IsPrime := RingHom.ker_isPrime _
  let e := Ideal.quotientEquivAlgOfEq k h
  let g := (Ideal.Quotient.liftₐ (witt_ideal k x') (aeval x')
    fun _ => kernel_ideal_vanishes).comp e.toAlgHom
  have hg : Function.Injective g := by
    rw [AlgHom.coe_comp]
    exact (quotient_lift_injective_algebraic_closure_transfer x').comp e.injective
  refine ⟨FractionRing (MvPolynomial σ k ⧸ witt_ideal k x), inferInstance, inferInstance,
    fun s => algebraMap (MvPolynomial σ k ⧸ witt_ideal k x) (FractionRing (MvPolynomial σ k ⧸ witt_ideal k x))
      (Ideal.Quotient.mk (witt_ideal k x) (X s)),
    IsFractionRing.liftAlgHom (quotient_lift_injective_algebraic_closure_transfer x), IsFractionRing.liftAlgHom hg, ?_, ?_⟩
  · funext s
    rw [Function.comp_apply, IsFractionRing.coe_liftAlgHom, IsFractionRing.lift_algebraMap]
    exact quotient_lift_maps_X_to_y x s
  · funext s
    rw [Function.comp_apply, IsFractionRing.coe_liftAlgHom, IsFractionRing.lift_algebraMap]
    change g (Ideal.Quotient.mk (witt_ideal k x) (X s)) = x' s
    simp only [g, e, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Ideal.quotientEquivAlgOfEq_mk]
    exact quotient_lift_maps_X_to_y x' s

theorem var_selector [IsAlgClosed K] {x : σ → Ω} {x' : σ → K} (h : witt_ideal k x ≤ witt_ideal k x') : ∃ (O : ValuationSubring Ω) (hO : Over k O)
    (hx : ∀ s, x s ∈ O) (ξ : O →+* K), (∀ c, ξ ⟨_, hO c⟩ = algebraMap k K c) ∧ (∀ s, ξ ⟨x s, hx s⟩ = x' s) ∧
      ∀ a : O, ξ a = 0 ↔ O.valuation a < 1 := by
  let f : MvPolynomial σ k →+* Ω := (aeval x : MvPolynomial σ k →ₐ[k] Ω).toRingHom
  have existence_of_differentiable_determinant_function : RingHom.ker f ≤ RingHom.ker (aeval x' : MvPolynomial σ k →ₐ[k] K).toRingHom := h
  let g : MvPolynomial σ k ⧸ RingHom.ker f →+* K := Ideal.Quotient.lift _ (aeval x').toRingHom existence_of_differentiable_determinant_function
  let poly_family : f.range →+* K := g.comp (RingHom.quotientKerEquivRange f).symm.toRingHom
  have h_aeval_eq_6 : ∀ P, poly_family ⟨f P, f.mem_range_self P⟩ = aeval x' P := by
    intro P
    have hP : (RingHom.quotientKerEquivRange f).symm ⟨f P, f.mem_range_self P⟩ = Ideal.Quotient.mk _ P := by
      rw [RingEquiv.symm_apply_eq]; rfl
    change g ((RingHom.quotientKerEquivRange f).symm ⟨f P, f.mem_range_self P⟩) = _
    rw [hP]
    rfl
  obtain ⟨O, hR, ξ, hξ, hmax⟩ := valuation_subring_extension_alg_closed f.range poly_family
  have hO : Over k O := fun c => by
    have := hR (f.mem_range_self (C c))
    simpa [f] using this
  have hx : ∀ s, x s ∈ O := fun s => by
    have := hR (f.mem_range_self (X s))
    simpa [f] using this
  refine ⟨O, hO, hx, ξ, fun c => ?_, fun s => ?_, hmax⟩
  · have := hξ ⟨f (C c), f.mem_range_self (C c)⟩
    rw [h_aeval_eq_6] at this
    simpa [f] using this
  · have := hξ ⟨f (X s), f.mem_range_self (X s)⟩
    rw [h_aeval_eq_6] at this
    simpa [f] using this
theorem valuation_ring_hom_commutes_aeval {O : ValuationSubring Ω} (hO : Over k O) (ξ : O →+* K) (hξ : ∀ c, ξ ⟨_, hO c⟩ = algebraMap k K c)
    {x : σ → Ω} (hx : ∀ s, x s ∈ O) (P : MvPolynomial σ k) :
    ∃ h : aeval x P ∈ O, ξ ⟨_, h⟩ = aeval (fun s => ξ ⟨x s, hx s⟩) P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have hc : aeval x (C c : MvPolynomial σ k) ∈ O := by rw [aeval_C]; exact hO c
    refine ⟨hc, ?_⟩
    have e : (⟨aeval x (C c : MvPolynomial σ k), hc⟩ : O) = ⟨_, hO c⟩ := Subtype.ext (aeval_C _ _)
    rw [e, hξ, aeval_C]
  | add p q ihp ihq =>
    obtain ⟨hp, poly_range_in_domain⟩ := ihp
    obtain ⟨hq, eq⟩ := ihq
    have hpq : aeval x (p + q) ∈ O := by rw [map_add]; exact add_mem hp hq
    refine ⟨hpq, ?_⟩
    have e : (⟨aeval x (p + q), hpq⟩ : O) = ⟨_, hp⟩ + ⟨_, hq⟩ := Subtype.ext (map_add _ _ _)
    rw [e, map_add, poly_range_in_domain, eq, map_add]
  | mul_X p n ihp =>
    obtain ⟨hp, poly_range_in_domain⟩ := ihp
    have hpn : aeval x (p * X n) ∈ O := by rw [map_mul, aeval_X]; exact mul_mem hp (hx n)
    refine ⟨hpn, ?_⟩
    have e : (⟨aeval x (p * X n), hpn⟩ : O) = ⟨_, hp⟩ * ⟨x n, hx n⟩ := by
      apply Subtype.ext; simp only [map_mul, aeval_X]; rfl
    rw [e, map_mul, poly_range_in_domain, map_mul, aeval_X]
theorem existence_bounded_section (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] : ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : Algebra Ω K)
    (_ : IsScalarTower k Ω K) (_ : IsAlgClosed K) (t : Fin 2 → K), AlgebraicIndependent Ω t := by
  let R := MvPolynomial (Fin 2) Ω
  let L := FractionRing R
  refine ⟨AlgebraicClosure L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    IsScalarTower.toAlgHom Ω R (AlgebraicClosure L) ∘ X, ?_⟩
  refine (MvPolynomial.algebraicIndependent_X (R := Ω) (σ := Fin 2)).map' ?_
  have h : (algebraMap R (AlgebraicClosure L) : R → AlgebraicClosure L) =
      algebraMap L (AlgebraicClosure L) ∘ algebraMap R L := by
    rw [IsScalarTower.algebraMap_eq R L (AlgebraicClosure L), RingHom.coe_comp]
  rw [IsScalarTower.coe_toAlgHom', h]
  exact (algebraMap L (AlgebraicClosure L)).injective.comp (IsFractionRing.injective R L)

section val
variable [Fintype ι] [Fintype σ]
theorem valuation_sup_scalar_mul (O : ValuationSubring Ω) (c : Ω) (y : ι → Ω) : value_group_of_family O (c • y) = O.valuation c * value_group_of_family O y := by
  have hmono : Monotone fun x : O.ValueGroup => O.valuation c * x := fun _ _ h => by
    simp only
    gcongr
  simp only [value_group_of_family, Pi.smul_apply, smul_eq_mul, map_mul]
  exact (Finset.apply_sup_eq_sup_comp (fun x : O.ValueGroup => O.valuation c * x)
    (fun _ _ => hmono.map_max) (mul_zero _)).symm
theorem valuation_sup_attained (O : ValuationSubring Ω) {y : ι → Ω} (hy : y ≠ 0) : ∃ j, y j ≠ 0 ∧ value_group_of_family O y = O.valuation (y j) := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, y i ≠ 0 := by
    by_contra h
    push Not at h
    exact hy (funext h)
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i₀, Finset.mem_univ _⟩
    (fun i => O.valuation (y i))
  refine ⟨j, fun h0 => hi₀ ?_, hj⟩
  have hle : O.valuation (y i₀) ≤ O.valuation (y j) :=
    hj ▸ Finset.le_sup (f := fun i => O.valuation (y i)) (Finset.mem_univ i₀)
  rw [h0, map_zero] at hle
  exact (Valuation.zero_iff _).mp (le_antisymm hle zero_le)
theorem valuation_order_equiv_induced_monotone_map {Γ Γ' : Type*} [LinearOrderedCommGroupWithZero Γ]
    [LinearOrderedCommGroupWithZero Γ'] (v : Valuation K Γ) (w : Valuation K Γ')
    (ratio_le_sum_cross : Function.Surjective v) (h : ∀ a b, v a ≤ v b ↔ w a ≤ w b) :
    ∃ f : Γ →*₀ Γ', StrictMono f ∧ ∀ a, f (v a) = w a := by
  choose s hs using ratio_le_sum_cross
  have hf : ∀ a, w (s (v a)) = w a := fun a =>
    le_antisymm ((h _ _).1 (hs (v a)).le) ((h _ _).1 (hs (v a)).ge)
  refine ⟨{ toFun := fun x => w (s x), map_zero' := ?_, map_one' := ?_, map_mul' := ?_ }, ?_, hf⟩
  · simpa using hf 0
  · simpa using hf 1
  · intro x y
    obtain ⟨a, rfl⟩ : ∃ a, v a = x := ⟨s x, hs x⟩
    obtain ⟨b, rfl⟩ : ∃ b, v b = y := ⟨s y, hs y⟩
    show w (s (v a * v b)) = w (s (v a)) * w (s (v b))
    rw [← map_mul, hf, hf, hf, map_mul]
  · intro x y hxy
    obtain ⟨a, rfl⟩ : ∃ a, v a = x := ⟨s x, hs x⟩
    obtain ⟨b, rfl⟩ : ∃ b, v b = y := ⟨s y, hs y⟩
    show w (s (v a)) < w (s (v b))
    rw [hf, hf]
    exact not_le.1 fun hle => not_le.2 hxy ((h b a).2 hle)

theorem comap_valuation_order_iff_algebraic_closure_transfer (j : K →+* Ω) (O : ValuationSubring Ω) (a b : K) :
    (O.comap j).valuation a ≤ (O.comap j).valuation b ↔ O.valuation (j a) ≤ O.valuation (j b) := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · have h_j_eq_comp : j b ≠ 0 := (map_ne_zero j).2 hb
    rw [← div_le_one₀ (((O.comap j).valuation.pos_iff).2 hb), ← div_le_one₀ ((O.valuation.pos_iff).2 h_j_eq_comp),
      ← map_div₀, ← map_div₀, ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff,
      ValuationSubring.mem_comap, map_div₀]

theorem pi_T_nonzero_implies_sigma (j : K →+* Ω) (O : ValuationSubring Ω) : ∃ f : (O.comap j).ValueGroup →*₀ O.ValueGroup, StrictMono f ∧
    ∀ a, f ((O.comap j).valuation a) = O.valuation (j a) :=
  valuation_order_equiv_induced_monotone_map _ (O.valuation.comap j) (O.comap j).valuation_surjective
    (comap_valuation_order_iff_algebraic_closure_transfer j O)
theorem comap_valuation_sup_commutes_with_mono_map (j : K →+* Ω) (O : ValuationSubring Ω) (f : (O.comap j).ValueGroup →*₀ O.ValueGroup)
    (hf : StrictMono f) (ratio_le_sum_cross : ∀ a, f ((O.comap j).valuation a) = O.valuation (j a)) {ν : Type} [Fintype ν] (a : ν → K) :
    f (value_group_of_family (O.comap j) a) = value_group_of_family O (j ∘ a) := by
  have hbot : f ⊥ = ⊥ := by
    have h0 : (⊥ : (O.comap j).ValueGroup) = 0 := le_antisymm bot_le zero_le
    have h1 : (⊥ : O.ValueGroup) = 0 := le_antisymm bot_le zero_le
    rw [h0, h1, map_zero]
  unfold value_group_of_family
  rw [Finset.apply_sup_eq_sup_comp f (fun x y => hf.monotone.map_sup x y) hbot]
  exact Finset.sup_congr rfl fun i _ => ratio_le_sum_cross (a i)

theorem comap_valuation_sup_power_iff (j : K →+* Ω) (O : ValuationSubring Ω) (a : ι → K) (a' : σ → K) (p p' : ℕ) (g : K) :
    value_group_of_family (O.comap j) a' ^ p' = value_group_of_family (O.comap j) a ^ p * (O.comap j).valuation g ↔
      value_group_of_family O (j ∘ a') ^ p' = value_group_of_family O (j ∘ a) ^ p * O.valuation (j g) := by
  obtain ⟨f, hf, ratio_le_sum_cross⟩ := pi_T_nonzero_implies_sigma j O
  rw [← comap_valuation_sup_commutes_with_mono_map j O f hf ratio_le_sum_cross a, ← comap_valuation_sup_commutes_with_mono_map j O f hf ratio_le_sum_cross a', ← ratio_le_sum_cross g, ← map_pow, ← map_pow, ← map_mul]
  exact hf.injective.eq_iff.symm
theorem valuation_sup_bound_linear_combination (O : ValuationSubring Ω) (hO : Over k O) (c : ι → k) (t : ι → Ω) :
    O.valuation (∑ i, c i • t i) ≤ value_group_of_family O t := by
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [Algebra.smul_def, map_mul]
  calc O.valuation (algebraMap k Ω (c i)) * O.valuation (t i) ≤ 1 * O.valuation (t i) :=
        mul_le_mul_left ((O.valuation_le_one_iff _).2 (hO (c i))) _
    _ = O.valuation (t i) := one_mul _
    _ ≤ value_group_of_family O t := Finset.le_sup (f := fun i => O.valuation (t i)) (Finset.mem_univ i)

theorem valuation_sup_le_one_iff_mem (O : ValuationSubring Ω) (y : ι → Ω) : value_group_of_family O y ≤ 1 ↔ ∀ i, y i ∈ O := by
  simp [value_group_of_family, Finset.sup_le_iff, ValuationSubring.valuation_le_one_iff]

theorem valuation_sup_power_max_one (O : ValuationSubring Ω) (y : ι → Ω) {d : ℕ} (hd : 0 < d) :
    max 1 (value_group_of_family O fun i => y i ^ d) = max 1 (value_group_of_family O y) ^ d := by
  have hmono : Monotone fun x : O.ValueGroup => x ^ d := fun a b h => pow_le_pow_left' h d
  have hsup : value_group_of_family O (fun i => y i ^ d) = value_group_of_family O y ^ d := by
    unfold value_group_of_family
    simp only [map_pow]
    exact (Finset.apply_sup_eq_sup_comp_of_linearOrder (fun x : O.ValueGroup => x ^ d) hmono
      (by simp [bot_eq_zero, zero_pow hd.ne'])).symm
  rw [hsup, hmono.map_max, one_pow]

theorem comap_valuation_sup_le_max_one_iff (j : K →+* Ω) (O : ValuationSubring Ω) (a : ι → K) (b : σ → K) :
    value_group_of_family (O.comap j) a ≤ max 1 (value_group_of_family (O.comap j) b) ↔ value_group_of_family O (j ∘ a) ≤ max 1 (value_group_of_family O (j ∘ b)) := by
  obtain ⟨f, hf, hfv⟩ := pi_T_nonzero_implies_sigma j O
  have key : ∀ {τ : Type} [Fintype τ] (y : τ → K), f (value_group_of_family (O.comap j) y) = value_group_of_family O (j ∘ y) := by
    intro τ _ y
    unfold value_group_of_family
    rw [Finset.apply_sup_eq_sup_comp_of_linearOrder f hf.monotone (by simp [bot_eq_zero])]
    simp [Function.comp_def, hfv]
  rw [← hf.le_iff_le, hf.monotone.map_max, map_one, key, key]

theorem integral_criterion_via_valuation_sup {v : σ → Ω} {t : ι → Ω} (h : ∀ O : ValuationSubring Ω, Over k O → value_group_of_family O v ≤ 1 →
    value_group_of_family O t ≤ 1) (i : ι) : IsIntegral (Algebra.adjoin k (Set.range v)) (t i) := by
  refine (D.integral_iff_valuation_subring _ _).2 fun O hO => ?_
  have hk : Over k O := fun c => hO _ (Subalgebra.algebraMap_mem _ c)
  have ratio_le_sum_cross : value_group_of_family O v ≤ 1 := (valuation_sup_le_one_iff_mem O v).2 fun a => hO _ (Algebra.subset_adjoin ⟨a, rfl⟩)
  exact (valuation_sup_le_one_iff_mem O t).1 (h O hk ratio_le_sum_cross) i

theorem transcendence_degree_full_implies_independent {m : ℕ} (v : Fin m → Ω) (h : sqrt_eight_lambda_eta k (Set.range v) = m) :
    AlgebraicIndependent k v := by
  rw [D.eq_trdeg_quotient] at h
  let f := Ideal.kerLiftAlg (aeval v : MvPolynomial (Fin m) k →ₐ[k] Ω)
  have hf : Function.Injective f := Ideal.kerLiftAlg_injective _
  let A := MvPolynomial (Fin m) k ⧸ RingHom.ker (aeval v : MvPolynomial (Fin m) k →ₐ[k] Ω)
  have : Nontrivial A := ⟨⟨0, 1, fun h0 => by simpa using congrArg f h0⟩⟩
  have : NoZeroDivisors A := hf.noZeroDivisors f (map_zero f) (map_mul f)
  have : FaithfulSMul k A := (faithfulSMul_iff_algebraMap_injective k A).2 (algebraMap k A).injective
  let x : Fin m → A := fun a => Ideal.Quotient.mk _ (X a)
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) A := by
    refine ⟨fun a => ?_⟩
    have ha : a ∈ Algebra.adjoin k (Set.range x) := by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
      rw [Algebra.adjoin_range_eq_range_aeval]
      refine ⟨p, ?_⟩
      have := MvPolynomial.aeval_unique (Ideal.Quotient.mkₐ k (RingHom.ker (aeval v : MvPolynomial (Fin m) k →ₐ[k] Ω)))
      exact (congrArg (fun g : MvPolynomial (Fin m) k →ₐ[k] A => g p) this).symm
    exact isAlgebraic_algebraMap (⟨a, ha⟩ : Algebra.adjoin k (Set.range x))
  have hb := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k x
    (by rw [show Algebra.trdeg k A = m from h]; simp)
  have ratio_le_sum_cross : f ∘ x = v := by
    funext a
    simp [f, x]
  rw [← ratio_le_sum_cross]
  exact hb.1.map' hf

theorem mutual_integrality_equal_degree_and_positive_relrank {m : ℕ} {v : Fin m → Ω} {t : ι → Ω}
    (ratio_le_sum_cross : ∀ a, v a ∈ adjoin k (Set.range t)) (ht : ∀ i, IsIntegral (Algebra.adjoin k (Set.range v)) (t i)) :
    sqrt_eight_lambda_eta k (Set.range v) = sqrt_eight_lambda_eta k (Set.range t) ∧ 0 < (adjoin k (Set.range v)).relfinrank (adjoin k (Set.range t)) := by
  have hle : adjoin k (Set.range v) ≤ adjoin k (Set.range t) := adjoin_le_iff.2 (Set.range_subset_iff.2 ratio_le_sum_cross)
  have hsub : Algebra.adjoin k (Set.range v) ≤ (adjoin k (Set.range v)).toSubalgebra :=
    algebra_adjoin_le_adjoin k _
  let : Algebra (Algebra.adjoin k (Set.range v)) (adjoin k (Set.range v)) :=
    (Subalgebra.inclusion hsub).toRingHom.toAlgebra
  have : IsScalarTower (Algebra.adjoin k (Set.range v)) (adjoin k (Set.range v)) Ω :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hint : ∀ i, IsIntegral (adjoin k (Set.range v)) (t i) := fun i => (ht i).tower_top
  refine ⟨le_antisymm (transcendence_degree_monotone_algebraic_closure_transfer ?_) (transcendence_degree_monotone_algebraic_closure_transfer ?_), ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact mem_algebraic_closure_iff_is_algebraic_algebraic_closure_transfer.2 (isAlgebraic_algebraMap (⟨v a, ratio_le_sum_cross a⟩ : adjoin k (Set.range t)))
  · rintro _ ⟨i, rfl⟩
    exact mem_algebraic_closure_iff_is_algebraic_algebraic_closure_transfer.2 (hint i).isAlgebraic
  · rw [relfinrank_eq_finrank_of_le hle, extendScalars_adjoin hle]
    have : FiniteDimensional (adjoin k (Set.range v)) (adjoin (adjoin k (Set.range v)) (Set.range t)) :=
      finiteDimensional_adjoin (by rintro _ ⟨i, rfl⟩; exact hint i)
    exact Module.finrank_pos

theorem relfinrank_power_of_valuation_sup_ratio [Infinite k] (t t' : ι → Ω) (h : witt_ideal k t' = witt_ideal k t) (ht : ∀ i, t' i ∈ adjoin k (Set.range t)) {d M : ℕ}
    (hd : 0 < d) (hM : sqrt_eight_lambda_eta k (Set.range t) = M)
    (ratio_le_sum_cross : ∀ O : ValuationSubring Ω, Over k O → max 1 (value_group_of_family O t') = max 1 (value_group_of_family O t) ^ d) :
    (adjoin k (Set.range t')).relfinrank (adjoin k (Set.range t)) = d ^ M := by
  classical
  set E := adjoin k (Set.range t) with hE
  have omega1_relation : sqrt_eight_lambda_eta (⊥ : IntermediateField k Ω) (Set.range t) = M := by
    have h0 : sqrt_eight_lambda_eta k (∅ : Set Ω) = 0 := by
      unfold sqrt_eight_lambda_eta
      rw [adjoin_empty]
      exact trdeg_eq_zero
    have := transcendence_degree_union_formula (k := k) (∅ : Set Ω) (Set.range t)
    rwa [Set.empty_union, h0, zero_add, adjoin_empty, hM, eq_comm] at this
  obtain ⟨u, h_valuation_bound, h_valuation_bound_15⟩ := D.valuation_bound_by ⊥ t omega1_relation
  have hu : ∀ O : ValuationSubring Ω, Over k O → value_group_of_family O t ≤ max 1 (value_group_of_family O u) := fun O hO =>
    h_valuation_bound_15 O fun c => by
      obtain ⟨x, hx⟩ := IntermediateField.mem_bot.1 c.2
      change (c : Ω) ∈ O
      rw [← hx]
      exact hO x
  choose c hc using fun a => (Submodule.mem_span_range_iff_exists_fun k).1 (h_valuation_bound a)
  let u' : Fin M → Ω := fun a => ∑ i, c a i • t' i
  obtain ⟨K₀, _, _, x₀, j, j', hj, hj'⟩ := field_pushout_exists h.symm
  let u₀ : Fin M → K₀ := fun a => ∑ i, c a i • x₀ i
  have h_j_comp_u : ⇑j ∘ u₀ = u := by
    funext a
    simp only [Function.comp_apply, u₀, map_sum, map_smul, ← hc a]
    exact Finset.sum_congr rfl fun i _ => by rw [← hj, Function.comp_apply]
  have j_comp_u_eq_u_prime : ⇑j' ∘ u₀ = u' := by
    funext a
    simp only [Function.comp_apply, u₀, u', map_sum, map_smul]
    exact Finset.sum_congr rfl fun i _ => by rw [← hj', Function.comp_apply]
  have hu' : ∀ O : ValuationSubring Ω, Over k O → value_group_of_family O t' ≤ max 1 (value_group_of_family O u') := by
    intro O hO
    let : Algebra K₀ Ω := j.toRingHom.toAlgebra
    obtain ⟨O₁, h_gaussian_2, -⟩ := valuation_subring_extension_comap (O.comap j'.toRingHom) (Empty.elim : Empty → Ω)
      algebraicIndependent_empty_type
    have hk : Over k O₁ := fun c => by
      have hc₀ : algebraMap k K₀ c ∈ O.comap j'.toRingHom := by
        change j' (algebraMap k K₀ c) ∈ O
        rw [AlgHom.commutes]
        exact hO c
      rw [← h_gaussian_2] at hc₀
      change j (algebraMap k K₀ c) ∈ O₁ at hc₀
      rwa [AlgHom.commutes] at hc₀
    have h1 := hu O₁ hk
    rw [← hj, ← h_j_comp_u] at h1
    have h2 := (comap_valuation_sup_le_max_one_iff (algebraMap K₀ Ω) O₁ x₀ u₀).2 h1
    rw [h_gaussian_2] at h2
    rw [← hj', ← j_comp_u_eq_u_prime]
    exact (comap_valuation_sup_le_max_one_iff j'.toRingHom O x₀ u₀).1 h2
  have t_in_e : ∀ i, t i ∈ E := fun i => subset_adjoin k _ ⟨i, rfl⟩
  have u_exists_x : ∀ a, u a ∈ E := fun a => hc a ▸ sum_mem fun i _ => E.toSubalgebra.smul_mem (t_in_e i) _
  have hut : ∀ O : ValuationSubring Ω, Over k O → value_group_of_family O u ≤ 1 → value_group_of_family O t ≤ 1 := fun O hO h1 =>
    (hu O hO).trans (max_le le_rfl h1)
  obtain ⟨h_integrality_6, obtain_second⟩ := mutual_integrality_equal_degree_and_positive_relrank u_exists_x (integral_criterion_via_valuation_sup hut)
  have hui : AlgebraicIndependent k u := transcendence_degree_full_implies_independent u (h_integrality_6.trans hM)
  let w : Fin M → Ω := fun a => u a ^ d
  have pow_in_set : ∀ a, w a ∈ E := fun a => pow_mem (u_exists_x a) d
  have hwt : ∀ O : ValuationSubring Ω, Over k O → value_group_of_family O w ≤ 1 → value_group_of_family O t ≤ 1 := fun O hO h1 => by
    refine hut O hO ((valuation_sup_le_one_iff_mem O u).2 fun a => ?_)
    have h2 := (valuation_sup_le_one_iff_mem O w).1 h1 a
    rw [← O.valuation_le_one_iff] at h2 ⊢
    simp only [w, map_pow] at h2
    exact (pow_le_one_iff hd.ne').1 h2
  obtain ⟨h_integrality_8, pos_relrank_result⟩ := mutual_integrality_equal_degree_and_positive_relrank pow_in_set (integral_criterion_via_valuation_sup hwt)
  have hwi : AlgebraicIndependent k w := transcendence_degree_full_implies_independent w (h_integrality_8.trans hM)
  have h_u_prime_mem : ∀ a, u' a ∈ E := fun a => sum_mem fun i _ => E.toSubalgebra.smul_mem (ht i) _
  have h_value_group_bound : ∀ O : ValuationSubring Ω, Over k O → value_group_of_family O u' ≤ 1 → value_group_of_family O t ≤ 1 := fun O hO h1 => by
    have h2 : max 1 (value_group_of_family O t) ^ d ≤ 1 := by
      rw [← ratio_le_sum_cross O hO]
      exact max_le le_rfl ((hu' O hO).trans (max_le le_rfl h1))
    exact (le_max_right _ _).trans ((pow_le_one_iff hd.ne').1 h2)
  obtain ⟨h_mutual_integrality, integrality_result⟩ := mutual_integrality_equal_degree_and_positive_relrank h_u_prime_mem (integral_criterion_via_valuation_sup h_value_group_bound)
  have h_alg_indep_10 : AlgebraicIndependent k u' := transcendence_degree_full_implies_independent u' (h_mutual_integrality.trans hM)
  have h_value_group_le : ∀ O : ValuationSubring Ω, Over k O → value_group_of_family O u ≤ value_group_of_family O t := fun O hO =>
    Finset.sup_le fun a _ => hc a ▸ valuation_sup_bound_linear_combination O hO (c a) t
  have value_group_le : ∀ O : ValuationSubring Ω, Over k O → value_group_of_family O u' ≤ value_group_of_family O t' := fun O hO =>
    Finset.sup_le fun a _ => valuation_sup_bound_linear_combination O hO (c a) t'
  have hmono : ∀ O : ValuationSubring Ω, Monotone fun x : O.ValueGroup => x ^ d :=
    fun O a b hab => pow_le_pow_left' hab d
  have h1 := D.defect_le_self_pairing w u' hwi E pow_in_set h_u_prime_mem pos_relrank_result fun O hO => calc
      value_group_of_family O u' ≤ max 1 (value_group_of_family O t') := (value_group_le O hO).trans (le_max_right _ _)
      _ = max 1 (value_group_of_family O t) ^ d := ratio_le_sum_cross O hO
      _ ≤ max 1 (value_group_of_family O u) ^ d := hmono O (max_le (le_max_left _ _) (hu O hO))
      _ = max 1 (value_group_of_family O w) := (valuation_sup_power_max_one O u hd).symm
  have h2 := D.defect_le_self_pairing u' w h_alg_indep_10 E h_u_prime_mem pow_in_set integrality_result fun O hO => calc
      value_group_of_family O w ≤ max 1 (value_group_of_family O w) := le_max_right _ _
      _ = max 1 (value_group_of_family O u) ^ d := valuation_sup_power_max_one O u hd
      _ ≤ max 1 (value_group_of_family O t) ^ d := hmono O (max_le_max le_rfl (h_value_group_le O hO))
      _ = max 1 (value_group_of_family O t') := (ratio_le_sum_cross O hO).symm
      _ ≤ max 1 (value_group_of_family O u') := max_le (le_max_left _ _) (hu' O hO)
  have hwu : adjoin k (Set.range w) ≤ adjoin k (Set.range u) :=
    adjoin_le_iff.2 (Set.range_subset_iff.2 fun a => pow_mem (subset_adjoin k (Set.range u) ⟨a, rfl⟩) d)
  have h_adjoin_le_2 : adjoin k (Set.range u) ≤ E := adjoin_le_iff.2 (Set.range_subset_iff.2 u_exists_x)
  have h_adjoin_range_le : adjoin k (Set.range u') ≤ adjoin k (Set.range t') :=
    adjoin_le_iff.2 (Set.range_subset_iff.2 fun a => sum_mem fun i _ =>
      (adjoin k (Set.range t')).toSubalgebra.smul_mem (subset_adjoin k (Set.range t') ⟨i, rfl⟩) _)
  have h_adjoin_le_e : adjoin k (Set.range t') ≤ E := adjoin_le_iff.2 (Set.range_subset_iff.2 ht)
  have shifted_poly_with_E := relfinrank_mul_relfinrank hwu h_adjoin_le_2
  have commutator_map_identity := relfinrank_mul_relfinrank h_adjoin_range_le h_adjoin_le_e
  have hiso : (adjoin k (Set.range u')).relfinrank (adjoin k (Set.range t')) =
      (adjoin k (Set.range u)).relfinrank E := by
    have e1 := relfinrank_map_map (adjoin k (Set.range u₀)) (adjoin k (Set.range x₀)) j
    have e2 := relfinrank_map_map (adjoin k (Set.range u₀)) (adjoin k (Set.range x₀)) j'
    simp only [adjoin_map, ← Set.range_comp, hj, h_j_comp_u, hj', j_comp_u_eq_u_prime] at e1 e2
    rw [e1, e2]
  rw [D.adjoin_powers_degree u hui hd] at shifted_poly_with_E
  rw [hiso] at commutator_map_identity
  apply Nat.eq_of_mul_eq_mul_left obtain_second
  rw [commutator_map_identity, ← le_antisymm h2 h1, ← shifted_poly_with_E, mul_comm]
end val

theorem transcendence_degree_sum_elim_formula [Algebra Ω K] [IsScalarTower k Ω K] {t : Fin 2 → K} (ht : AlgebraicIndependent Ω t) (y : σ → Ω) (q : τ → Ω) :
    witt_ideal k (Sum.elim (t 0 • (algebraMap Ω K ∘ y)) (t 1 • (algebraMap Ω K ∘ q))) = weighted_homogeneous_ideal k y q := by
  ext P
  let φ : MvPolynomial (Fin 2) Ω →ₐ[k] K := (MvPolynomial.aeval t).restrictScalars k
  have hφ : ∀ x, φ x = MvPolynomial.aeval t x := fun _ => rfl
  have hcomp : aeval (Sum.elim (t 0 • (algebraMap Ω K ∘ y)) (t 1 • (algebraMap Ω K ∘ q))) P =
      φ (aeval (Sum.elim (fun i => C (y i) * X 0) (fun j => C (q j) * X 1)) P) := by
    rw [MvPolynomial.comp_aeval_apply]
    refine congrArg (fun g => aeval g P) (funext fun s => ?_)
    rcases s with i | j
    · simp [hφ, mul_comm]
    · simp [hφ, mul_comm]
  simp only [witt_ideal, weighted_homogeneous_ideal, RingHom.mem_ker, hcomp, hφ]
  exact map_eq_zero_iff _ ht
theorem ideal_scaling_invariance (y : σ → Ω) (q : τ → Ω) {a b : Ω} (ha : a ≠ 0) (hb : b ≠ 0) : weighted_homogeneous_ideal k (a • y) (b • q) = weighted_homogeneous_ideal k y q := by
  set c : Fin 2 → Ω := ![a, b] with hc
  have hc0 : ∀ i, c i ≠ 0 := fun i => by fin_cases i <;> simp [hc, ha, hb]
  let ψ : MvPolynomial (Fin 2) Ω →ₐ[Ω] MvPolynomial (Fin 2) Ω := aeval fun i => C (c i) * X i
  let ψ' : MvPolynomial (Fin 2) Ω →ₐ[Ω] MvPolynomial (Fin 2) Ω := aeval fun i => C (c i)⁻¹ * X i
  have hinv : ψ'.comp ψ = AlgHom.id Ω _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [ψ, ψ', AlgHom.comp_apply, aeval_X, map_mul, aeval_C, MvPolynomial.algebraMap_eq, AlgHom.id_apply]
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ (hc0 i), C_1, one_mul]
  have hinj : Function.Injective ψ := by
    intro P P' h
    have := congrArg ψ' h
    simpa [← AlgHom.comp_apply, hinv] using this
  have hcomp : ∀ P : MvPolynomial (σ ⊕ τ) k,
      aeval (Sum.elim (fun i => C ((a • y) i) * X 0) (fun j => C ((b • q) j) * X 1)) P =
        ψ (aeval (Sum.elim (fun i => C (y i) * X 0) (fun j => C (q j) * X 1)) P) := by
    intro P
    have : (aeval (Sum.elim (fun i => C ((a • y) i) * X 0) (fun j => C ((b • q) j) * X 1)) :
          MvPolynomial (σ ⊕ τ) k →ₐ[k] MvPolynomial (Fin 2) Ω) =
        (ψ.restrictScalars k).comp (aeval (Sum.elim (fun i => C (y i) * X 0) (fun j => C (q j) * X 1))) := by
      apply MvPolynomial.algHom_ext
      rintro (i | j) <;>
        simp [ψ, hc, Pi.smul_apply, smul_eq_mul, C_mul, mul_comm, mul_left_comm]
    exact congrArg (fun f => f P) this
  ext P
  simp only [weighted_homogeneous_ideal, RingHom.mem_ker, hcomp]
  exact map_eq_zero_iff ψ hinj
theorem aeval_map_commute_algebraic_closure_transfer (j : Ω →ₐ[k] K) (y : σ → Ω) (q : τ → Ω) (P : MvPolynomial (σ ⊕ τ) k) :
    aeval (Sum.elim (fun i => MvPolynomial.C ((j ∘ y) i) * X 0) (fun l => MvPolynomial.C ((j ∘ q) l) * X 1) :
        σ ⊕ τ → MvPolynomial (Fin 2) K) P =
      MvPolynomial.map (j : Ω →+* K)
        (aeval (Sum.elim (fun i => MvPolynomial.C (y i) * X 0) (fun l => MvPolynomial.C (q l) * X 1) :
          σ ⊕ τ → MvPolynomial (Fin 2) Ω) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p p' hp hp' => rw [map_add, map_add, hp, hp', map_add]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, map_mul, aeval_X, aeval_X]
    cases i <;> simp

theorem ideal_composition_invariance (j : Ω →ₐ[k] K) (y : σ → Ω) (q : τ → Ω) : weighted_homogeneous_ideal k (j ∘ y) (j ∘ q) = weighted_homogeneous_ideal k y q := by
  ext P
  simp only [weighted_homogeneous_ideal, RingHom.mem_ker]
  rw [aeval_map_commute_algebraic_closure_transfer j y q P]
  exact map_eq_zero_iff _ (MvPolynomial.map_injective _ (j : Ω →+* K).injective)
theorem alg_indep_restrict_to_intermediate {L υ : Type} [Field L] [Algebra k L] [Algebra Ω L]
    [IsScalarTower k Ω L] {u : υ → L} (hu : AlgebraicIndependent Ω u) (E : IntermediateField k L)
    (hE : E.toSubalgebra ≤ (IsScalarTower.toAlgHom k Ω L).range) : AlgebraicIndependent E u := by
  let e := AlgEquiv.ofInjective (IsScalarTower.toAlgHom k Ω L) (algebraMap Ω L).injective
  let ψ : E →+* Ω := e.symm.toRingHom.comp (Subalgebra.inclusion hE).toRingHom
  let _ : Algebra E Ω := ψ.toAlgebra
  have _ : IsScalarTower E Ω L := IsScalarTower.of_algebraMap_eq fun x => by
    have h : (e (e.symm (Subalgebra.inclusion hE x)) : L) =
        algebraMap Ω L (e.symm (Subalgebra.inclusion hE x)) := AlgEquiv.ofInjective_apply _ _ _
    rw [AlgEquiv.apply_symm_apply] at h
    exact h
  exact hu.restrictScalars ψ.injective

theorem alg_indep_transcendence_degree {F L υ : Type} [Field F] [Field L] [Algebra F L] {u : υ → L}
    (hu : AlgebraicIndependent F u) : sqrt_eight_lambda_eta F (Set.range u) = Cardinal.mk υ := by
  rw [D.eq_trdeg_quotient, show witt_ideal F u = ⊥ from (RingHom.injective_iff_ker_eq_bot _).mp hu,
    (AlgEquiv.quotientBot F (MvPolynomial υ F)).trdeg_eq, MvPolynomial.trdeg_of_isDomain,
    Cardinal.lift_id]

theorem trdeg_ideal_with_unit_values {y : σ → Ω} {q : τ → Ω} {i₀ : σ} {j₀ : τ} (hy : y i₀ = 1)
    (hq : q j₀ = 1) :
    Algebra.trdeg k (MvPolynomial (σ ⊕ τ) k ⧸ weighted_homogeneous_ideal k y q) = sqrt_eight_lambda_eta k (ratio_in_field y ∪ ratio_in_field q) + 2 := by
  obtain ⟨L, _, _, _, _, _, t, ht⟩ := existence_bounded_section k Ω
  rw [← transcendence_degree_sum_elim_formula ht y q, ← D.eq_trdeg_quotient]
  set f := IsScalarTower.toAlgHom k Ω L with hf
  set z := Sum.elim (t 0 • (algebraMap Ω L ∘ y)) (t 1 • (algebraMap Ω L ∘ q)) with hz
  set A := f '' (ratio_in_field y ∪ ratio_in_field q) with hA
  have h0 : t 0 ≠ 0 := ht.ne_zero 0
  have h1 : t 1 ≠ 0 := ht.ne_zero 1
  have hgen : adjoin k (Set.range z) = adjoin k (A ∪ Set.range t) := by
    apply le_antisymm
    · rw [adjoin_le_iff]
      rintro _ ⟨i | j, rfl⟩
      · have hA' : f (y i) ∈ A := ⟨y i, Or.inl ⟨i, i₀, by rw [hy, div_one]⟩, rfl⟩
        simp only [z, Sum.elim_inl, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
        exact mul_mem (subset_adjoin _ _ (Or.inr ⟨0, rfl⟩)) (subset_adjoin _ _ (Or.inl hA'))
      · have hA' : f (q j) ∈ A := ⟨q j, Or.inr ⟨j, j₀, by rw [hq, div_one]⟩, rfl⟩
        simp only [z, Sum.elim_inr, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
        exact mul_mem (subset_adjoin _ _ (Or.inr ⟨1, rfl⟩)) (subset_adjoin _ _ (Or.inl hA'))
    · rw [adjoin_le_iff]
      rintro _ (⟨a, ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩, rfl⟩ | ⟨m, rfl⟩)
      · have he : f (y i / y j) = z (Sum.inl i) / z (Sum.inl j) := by
          simp [z, f, mul_div_mul_left _ _ h0]
        rw [he]
        exact div_mem (subset_adjoin _ _ ⟨_, rfl⟩) (subset_adjoin _ _ ⟨_, rfl⟩)
      · have he : f (q i / q j) = z (Sum.inr i) / z (Sum.inr j) := by
          simp [z, f, mul_div_mul_left _ _ h1]
        rw [he]
        exact div_mem (subset_adjoin _ _ ⟨_, rfl⟩) (subset_adjoin _ _ ⟨_, rfl⟩)
      · fin_cases m
        · exact subset_adjoin _ _ ⟨Sum.inl i₀, by simp [z, hy]⟩
        · exact subset_adjoin _ _ ⟨Sum.inr j₀, by simp [z, hq]⟩
  have hE : (adjoin k A).toSubalgebra ≤ f.range := by
    rw [← AlgHom.fieldRange_toSubalgebra, toSubalgebra_le_toSubalgebra, adjoin_le_iff]
    rintro _ ⟨a, -, rfl⟩
    exact ⟨a, rfl⟩
  calc sqrt_eight_lambda_eta k (Set.range z) = sqrt_eight_lambda_eta k (A ∪ Set.range t) := by rw [sqrt_eight_lambda_eta, sqrt_eight_lambda_eta, hgen]
    _ = sqrt_eight_lambda_eta k A + sqrt_eight_lambda_eta (adjoin k A) (Set.range t) := transcendence_degree_union_formula _ _
    _ = sqrt_eight_lambda_eta k (ratio_in_field y ∪ ratio_in_field q) + 2 := by
      rw [hA, theta_transform_phase_under_lattice_shift, alg_indep_transcendence_degree (alg_indep_restrict_to_intermediate                             ht _ hE)]
      simp

theorem trdeg_ideal_nonzero_families {y : σ → Ω} {q : τ → Ω} (hy : y ≠ 0) (hq : q ≠ 0) :
    Algebra.trdeg k (MvPolynomial (σ ⊕ τ) k ⧸ weighted_homogeneous_ideal k y q) = sqrt_eight_lambda_eta k (ratio_in_field y ∪ ratio_in_field q) + 2 := by
  obtain ⟨i₀, hi⟩ := Function.ne_iff.mp hy
  obtain ⟨j₀, hj⟩ := Function.ne_iff.mp hq
  have hi' : y i₀ ≠ 0 := hi
  have hj' : q j₀ ≠ 0 := hj
  have ha : (y i₀)⁻¹ ≠ 0 := inv_ne_zero hi'
  have hb : (q j₀)⁻¹ ≠ 0 := inv_ne_zero hj'
  rw [← ideal_scaling_invariance y q ha hb, ← is_rat_int_smul y ha, ← is_rat_int_smul q hb]
  exact trdeg_ideal_with_unit_values (i₀ := i₀) (j₀ := j₀) (by simp [inv_mul_cancel₀ hi'])
    (by simp [inv_mul_cancel₀ hj'])

def graded_ideal_realized_by_evaluation (S : graded_system k) (y : S.ι → Ω) : Prop := ∀ (m : ℕ) (P : S.R), P.IsHomogeneous m → (P ∈ S.I ↔ aeval y P = 0)
theorem ideal_swap_symmetry (y : σ → Ω) (q : τ → Ω) :
    (weighted_homogeneous_ideal k y q).comap (rename Sum.swap) = weighted_homogeneous_ideal k q y := by
  set e : MvPolynomial (Fin 2) Ω →ₐ[k] MvPolynomial (Fin 2) Ω :=
    (rename (Equiv.swap (0 : Fin 2) 1)).restrictScalars k with he
  have hinj : Function.Injective e := rename_injective _ (Equiv.injective _)
  ext P
  simp only [Ideal.mem_comap, weighted_homogeneous_ideal, RingHom.mem_ker]
  rw [aeval_rename]
  have hcomp : aeval ((Sum.elim (fun i => MvPolynomial.C (y i) * X 0)
      (fun j => MvPolynomial.C (q j) * X 1)) ∘ Sum.swap) P =
      e (aeval (Sum.elim (fun j => MvPolynomial.C (q j) * X 0)
        (fun i => MvPolynomial.C (y i) * X 1)) P) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    congr 2
    funext s
    rcases s with j | i <;> simp [he]
  rw [hcomp, map_eq_zero_iff _ hinj]

theorem ideal_comap_inl_graded (S : graded_system k) {y : S.ι → Ω} (hy : graded_ideal_realized_by_evaluation S y) (q : τ → Ω) : (weighted_homogeneous_ideal k y q).comap (rename Sum.inl) = S.I := by
  rw [← comap_rename_inr_eq_I S hy q, ← ideal_swap_symmetry y q]
  ext P
  simp only [Ideal.mem_comap, rename_rename]
  rfl
theorem graded_ideal_transfer (S : graded_system k) {y : S.ι → Ω} (hy : graded_ideal_realized_by_evaluation S y) {z : S.ι → K} (h : algebraic_relation_preserved k y z) : S.is_pull_family z := by
  intro P hP
  rw [witt_ideal, RingHom.mem_ker]
  rw [← MvPolynomial.sum_homogeneousComponent P, map_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  have hm : homogeneousComponent m P ∈ S.I := S.hom P hP m
  exact h m _ (homogeneousComponent_isHomogeneous m P) ((hy m _ (homogeneousComponent_isHomogeneous m P)).1 hm)
theorem aeval_homogeneous_scaling_algebraic_closure_transfer {P : MvPolynomial σ k} {d : ℕ} (hP : P.IsHomogeneous d) (c : Ω) (y : σ → Ω) :
    aeval (c • y) P = c ^ d * aeval y P := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' : ∑ i ∈ m.support, m i = d := by
    have h := hP (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum] using h
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hm']
  ring

theorem lin_map_smul (S : graded_system k) (c : Ω) (y : S.ι → Ω) : S.primrec_fst_of_tuple (c • y) = c ^ S.d • S.primrec_fst_of_tuple y := by
  funext i
  simp only [geometric_setup_reduction_valuation_roth.primrec_fst_of_tuple, Pi.smul_apply, smul_eq_mul]
  exact aeval_homogeneous_scaling_algebraic_closure_transfer (S.map_field_element i) c y
theorem graded_component_homomorphism_compat (S : graded_system k) (j : Ω →ₐ[k] K) (y : S.ι → Ω) : S.primrec_fst_of_tuple (j ∘ y) = j ∘ S.primrec_fst_of_tuple y := by
  funext i
  change aeval (fun s => j (y s)) (S.F i) = j (aeval y (S.F i))
  rw [← AlgHom.comp_apply, comp_aeval]
theorem aeval_homogeneous_scaling_finite {R L υ : Type} [CommRing R] [CommRing L] [Algebra R L] [Fintype υ]
    {P : MvPolynomial υ R} {m : ℕ} (hP : P.IsHomogeneous m) (c : L) (y : υ → L) :
    aeval (c • y) P = c ^ m * aeval y P := by
  rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hw := hP (mem_support_iff.mp hα)
  have hs : ∑ i, α i = m := by
    rw [← hw]
    simp [Finsupp.weight_apply, Finsupp.sum_fintype]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hs]
  ring

theorem graded_ideal_scalar_multiple (S : graded_system k) {y : S.ι → K} (hy : S.is_pull_family y) (c : K) : S.is_pull_family (c • y) := by
  intro P hP
  rw [witt_ideal, RingHom.mem_ker, ← sum_homogeneousComponent P, map_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [aeval_homogeneous_scaling_finite (homogeneousComponent_isHomogeneous m P),
    RingHom.mem_ker.mp (hy (S.hom P hP m)), mul_zero]

theorem max_valuation_power_and_inl [IsAlgClosed k] (S : graded_system k) {z : S.ι → Ω} (hz : S.is_pull_family z) (O : ValuationSubring Ω) (hO : Over k O) :
    value_group_of_family O (S.primrec_fst_of_tuple z) = value_group_of_family O z ^ S.d := by
  classical
  have moller_character_formula : S.d ≠ 0 := by have := S.two_le; omega
  by_cases norm_nonneg_z : z = 0
  · subst norm_nonneg_z
    have h0 : S.primrec_fst_of_tuple (0 : S.ι → Ω) = 0 := by simpa [zero_pow moller_character_formula] using lin_map_smul S 0 (0 : S.ι → Ω)
    have ratio_le_sum_cross : value_group_of_family O (0 : S.ι → Ω) = 0 := by simpa using valuation_sup_scalar_mul O 0 (0 : S.ι → Ω)
    rw [h0, ratio_le_sum_cross, zero_pow moller_character_formula]
  obtain ⟨j, hj0, hj⟩ := valuation_sup_attained O norm_nonneg_z
  set z' : S.ι → Ω := (z j)⁻¹ • z with hz'
  have h_xj_in_o : ∀ i, z' i ∈ O := by
    intro i
    rw [← O.valuation_le_one_iff]
    have hle : O.valuation (z i) ≤ O.valuation (z j) := by
      rw [← hj]
      exact Finset.le_sup (f := fun i => O.valuation (z i)) (Finset.mem_univ i)
    have hpos : 0 < O.valuation (z j) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hj0)
    simp only [z', Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀]
    rw [← div_eq_inv_mul]
    exact (div_le_one₀ hpos).mpr hle
  obtain ⟨K', iK, iA, ρ, -, h_witte_coeff, h_delta_bound_7, -⟩ := reduction_valuation_roth.D.witte_vector_constant_coeff (k := k) O hO
  have canonical_choice_in_o : ∀ i, S.primrec_fst_of_tuple z' i ∈ O := fun i => (valuation_ring_hom_commutes_aeval hO ρ h_witte_coeff h_xj_in_o (S.F i)).1
  have h1 : value_group_of_family O (S.primrec_fst_of_tuple z') = 1 := by
    refine le_antisymm (Finset.sup_le fun i _ => (O.valuation_le_one_iff _).mpr (canonical_choice_in_o i)) ?_
    by_contra hlt
    replace hlt := not_le.mp hlt
    let integral_root_selector : S.ι → K' := fun i => ρ ⟨z' i, h_xj_in_o i⟩
    have happ : S.primrec_fst_of_tuple integral_root_selector = 0 := by
      funext i
      obtain ⟨h, he⟩ := valuation_ring_hom_commutes_aeval hO ρ h_witte_coeff h_xj_in_o (S.F i)
      change aeval integral_root_selector (S.F i) = 0
      rw [← he, h_delta_bound_7]
      exact lt_of_le_of_lt (Finset.le_sup (f := fun i => O.valuation (S.primrec_fst_of_tuple z' i)) (Finset.mem_univ i)) hlt
    have hon : S.is_pull_family integral_root_selector := by
      intro P hP
      obtain ⟨h, he⟩ := valuation_ring_hom_commutes_aeval hO ρ h_witte_coeff h_xj_in_o P
      rw [witt_ideal, RingHom.mem_ker, ← he]
      have h0 : (⟨aeval z' P, h⟩ : O) = 0 := Subtype.ext (RingHom.mem_ker.mp (graded_ideal_scalar_multiple S hz (z j)⁻¹ hP))
      rw [h0, map_zero]
    have hzb : integral_root_selector j = 1 := by
      have h_coeff_eq_13 : (⟨z' j, h_xj_in_o j⟩ : O) = 1 := Subtype.ext (by simp [z', inv_mul_cancel₀ hj0])
      simp only [integral_root_selector, h_coeff_eq_13, map_one]
    have hinj : Function.Injective fun c : k => algebraMap k K' c • integral_root_selector := by
      intro c c' h
      have := congrFun h j
      simpa [hzb] using this
    refine (Set.infinite_range_of_injective hinj).mono ?_ (geometric_setup_reduction_valuation_roth.fiber_of_relation_finite S.togeometric_setup_reduction_valuation_roth 1 (0 : S.ι → K'))
    rintro _ ⟨c, rfl⟩
    refine ⟨graded_ideal_scalar_multiple S hon _, ?_⟩
    rw [Function.iterate_one]
    change S.primrec_fst_of_tuple (algebraMap k K' c • integral_root_selector) = 0
    rw [lin_map_smul, happ, smul_zero]
  have z_decomposition : z = z j • z' := by
    funext i
    simp only [z', Pi.smul_apply, smul_eq_mul]
    rw [mul_inv_cancel_left₀ hj0]
  calc value_group_of_family O (S.primrec_fst_of_tuple z) = value_group_of_family O (S.primrec_fst_of_tuple (z j • z')) := by rw [← z_decomposition]
    _ = O.valuation (z j) ^ S.d := by rw [lin_map_smul, valuation_sup_scalar_mul,              h1, mul_one, map_pow]
    _ = value_group_of_family O z ^ S.d := by rw [hj]

section pair
variable [IsAlgClosed k] [CharZero k] (S T : graded_system k) (hd : T.d = S.d)
include hd
omit hd in
theorem relfinrank_join_le {F L : Type} [Field F] [Field L] [Algebra F L] {A B : IntermediateField F L}
    (h : A ≤ B) (E : IntermediateField F L) (hB : A.relfinrank B ≠ 0) :
    (A ⊔ E).relfinrank (B ⊔ E) ≤ A.relfinrank B := by
  have h_le_sup_left : A ≤ A ⊔ E := le_sup_left
  have h_sup_le_sup : A ⊔ E ≤ B ⊔ E := sup_le_sup_right h E
  let _ : Algebra A (A ⊔ E : IntermediateField F L) := (inclusion h_le_sup_left).toRingHom.toAlgebra
  have : IsScalarTower A (A ⊔ E : IntermediateField F L) L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional A (extendScalars h) := by
    rw [relfinrank_eq_finrank_of_le h] at hB
    exact Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hB)
  have key := adjoin_rank_le_of_isAlgebraic_right (A ⊔ E : IntermediateField F L) (extendScalars h)
  have hadj : adjoin (A ⊔ E : IntermediateField F L) ((extendScalars h : IntermediateField A L) : Set L) =
      extendScalars h_sup_le_sup := by
    apply restrictScalars_injective F
    rw [restrictScalars_adjoin_eq_sup, coe_extendScalars, adjoin_self, extendScalars_restrictScalars,
      sup_comm B E]
    exact le_antisymm (sup_le (sup_le (le_sup_of_le_right h) le_sup_left) le_sup_right)
      (sup_le (le_sup_of_le_left le_sup_right) le_sup_right)
  rw [hadj] at key
  rw [relfinrank_eq_finrank_of_le h, relfinrank_eq_finrank_of_le h_sup_le_sup]
  exact Cardinal.toNat_le_toNat key (Module.rank_lt_aleph0 _ _)

omit hd in
theorem valuation_of_sum_elim_eq_max {L α β : Type} [Field L] [Fintype α] [Fintype β] (O : ValuationSubring L)
    (a : α → L) (b : β → L) : value_group_of_family O (Sum.elim a b) = max (value_group_of_family O a) (value_group_of_family O b) := by
  unfold value_group_of_family
  rw [← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

omit hd in
theorem aeval_mem_intermediate_field_algebraic_closure_transfer {F L α : Type} [Field F] [Field L] [Algebra F L] (E : IntermediateField F L) {x : α → L}
    (hx : ∀ i, x i ∈ E) (P : MvPolynomial α F) : aeval x P ∈ E := by
  have hP : aeval x P ∈ Algebra.adjoin F (Set.range x) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨P, rfl⟩
  exact (Algebra.adjoin_le (S := E.toSubalgebra) (by rintro _ ⟨i, rfl⟩; exact hx i)) hP

theorem rank_and_degree_bound {Y : S.ι → K} {Q : T.ι → K} (hY : S.field_data Y) (hQ : T.is_pull_family Q) (h0 : Q ≠ 0)
    (hs : witt_ideal k (Sum.elim (S.primrec_fst_of_tuple Y) (T.primrec_fst_of_tuple Q)) = witt_ideal k (Sum.elim Y Q)) (hr : ratio_in_field Q ⊆ adjoin k (ratio_in_field Y ∪ ratio_in_field (T.primrec_fst_of_tuple Q)))
    (hn : (S.n : Cardinal) + 1 ≤ sqrt_eight_lambda_eta k (Set.range (Sum.elim Y Q))) : sqrt_eight_lambda_eta k (Set.range (Sum.elim Y Q)) = S.n + 1 ∧
      (S.subfield_gen (S.primrec_fst_of_tuple Y) ⊔ T.subfield_gen (T.primrec_fst_of_tuple Q)).relfinrank (S.subfield_gen Y ⊔ T.subfield_gen (T.primrec_fst_of_tuple Q)) = S.d ^ S.n := by
  classical
  have moller_character_formula : 0 < S.d := by have := S.two_le; omega
  have is_pull_family_5 : S.is_pull_family Y := hY.ge
  obtain ⟨M, hM⟩ := finite_set_transcendence_degree_is_natural (k := k) (Set.finite_range (Sum.elim Y Q))
  have ratio_le_sum_cross : ∀ O : ValuationSubring K, Over k O →
      max 1 (value_group_of_family O (Sum.elim (S.primrec_fst_of_tuple Y) (T.primrec_fst_of_tuple Q))) = max 1 (value_group_of_family O (Sum.elim Y Q)) ^ S.d := by
    intro O hO
    rw [valuation_of_sum_elim_eq_max, valuation_of_sum_elim_eq_max, max_valuation_power_and_inl S is_pull_family_5 O hO, max_valuation_power_and_inl T hQ O hO, hd]
    have hmono : Monotone (fun x : O.ValueGroup => x ^ S.d) := fun a b h => pow_le_pow_left' h _
    generalize value_group_of_family O Y = a
    generalize value_group_of_family O Q = b
    rw [show max 1 (max a b) ^ S.d = max (1 ^ S.d) (max a b ^ S.d) from hmono.map_max,
      show max a b ^ S.d = max (a ^ S.d) (b ^ S.d) from hmono.map_max, one_pow]
  have ht : ∀ i, Sum.elim (S.primrec_fst_of_tuple Y) (T.primrec_fst_of_tuple Q) i ∈ adjoin k (Set.range (Sum.elim Y Q)) := by
    rintro (i | i)
    · exact aeval_mem_intermediate_field_algebraic_closure_transfer _ (fun l => subset_adjoin k (Set.range (Sum.elim Y Q)) ⟨Sum.inl l, rfl⟩) _
    · exact aeval_mem_intermediate_field_algebraic_closure_transfer _ (fun l => subset_adjoin k (Set.range (Sum.elim Y Q)) ⟨Sum.inr l, rfl⟩) _
  have total_coeff_degree := relfinrank_power_of_valuation_sup_ratio (Sum.elim Y Q) (Sum.elim (S.primrec_fst_of_tuple Y) (T.primrec_fst_of_tuple Q)) hs ht moller_character_formula hM ratio_le_sum_cross
  rw [Set.Sum.elim_range, adjoin_union] at total_coeff_degree
  set A := S.subfield_gen (S.primrec_fst_of_tuple Y) ⊔ T.subfield_gen (T.primrec_fst_of_tuple Q)
  set E := S.subfield_gen Y ⊔ T.subfield_gen (T.primrec_fst_of_tuple Q)
  set C := adjoin k (Set.range (Sum.elim Y Q))
  have subfield_gen_le : S.subfield_gen (S.primrec_fst_of_tuple Y) ≤ S.subfield_gen Y :=
    adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact aeval_mem_intermediate_field_algebraic_closure_transfer _ (fun l => subset_adjoin k (Set.range Y) ⟨l, rfl⟩) _)
  have h_le_sup_left : A ≤ E := sup_le_sup_right subfield_gen_le _
  have e_le_c : E ≤ C := by
    refine sup_le (adjoin_le_iff.mpr ?_) (adjoin_le_iff.mpr ?_)
    · rintro _ ⟨i, rfl⟩
      exact subset_adjoin k _ ⟨Sum.inl i, rfl⟩
    · rintro _ ⟨i, rfl⟩
      exact aeval_mem_intermediate_field_algebraic_closure_transfer _ (fun l => subset_adjoin k (Set.range (Sum.elim Y Q)) ⟨Sum.inr l, rfl⟩) _
  have hmul := relfinrank_mul_relfinrank h_le_sup_left e_le_c
  change A.relfinrank C = S.d ^ M at total_coeff_degree
  have happ := S.relfinrank_eq_d_pow_n hY
  have hb : A.relfinrank E ≤ S.d ^ S.n :=
    (relfinrank_join_le subfield_gen_le _ (by rw [happ]; positivity)).trans_eq happ
  obtain ⟨j, hj⟩ : ∃ j, Q j ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h0 (funext hc)
  obtain ⟨i, hi⟩ : ∃ i, T.primrec_fst_of_tuple Q i ≠ 0 := by
    by_contra hc
    push Not at hc
    have hX : (X (Sum.inr j) : MvPolynomial (S.ι ⊕ T.ι) k) ∈ witt_ideal k (Sum.elim (S.primrec_fst_of_tuple Y) (T.primrec_fst_of_tuple Q)) := by
      simp [witt_ideal, RingHom.mem_ker, hc]
    rw [hs] at hX
    exact hj (by simpa [witt_ideal, RingHom.mem_ker] using hX)
  have hsub : ratio_in_field Y ∪ ratio_in_field (T.primrec_fst_of_tuple Q) ⊆ (E : Set K) := by
    rintro _ (⟨a, b, rfl⟩ | ⟨a, b, rfl⟩)
    · exact div_mem (le_sup_left (b := T.subfield_gen (T.primrec_fst_of_tuple Q)) (subset_adjoin k _ ⟨a, rfl⟩))
        (le_sup_left (b := T.subfield_gen (T.primrec_fst_of_tuple Q)) (subset_adjoin k _ ⟨b, rfl⟩))
    · exact div_mem (le_sup_right (a := S.subfield_gen Y) (subset_adjoin k _ ⟨a, rfl⟩))
        (le_sup_right (a := S.subfield_gen Y) (subset_adjoin k _ ⟨b, rfl⟩))
  have log_height_rational_bound : ∀ a ∈ ratio_in_field Q, a ∈ E := fun a ha => adjoin_le_iff.mpr hsub (hr ha)
  have hu : ∀ l, ((Q j)⁻¹ • Q) l ∈ E := fun l => log_height_rational_bound _ ⟨l, j, by simp [div_eq_mul_inv, mul_comm]⟩
  have q_rewrite : Q = Q j • ((Q j)⁻¹ • Q) := by rw [smul_smul, mul_inv_cancel₀ hj, one_smul]
  have canonical_choice_eq : T.primrec_fst_of_tuple Q i = Q j ^ S.d * T.primrec_fst_of_tuple ((Q j)⁻¹ • Q) i := by
    conv_lhs => rw [q_rewrite, lin_map_smul]
    rw [hd]
    rfl
  have house_pow_le_pow_house : Q j ^ S.d ∈ E := by
    have kernel_nonzero : T.primrec_fst_of_tuple ((Q j)⁻¹ • Q) i ≠ 0 := fun h => hi (by rw [canonical_choice_eq, h, mul_zero])
    rw [show Q j ^ S.d = T.primrec_fst_of_tuple Q i / T.primrec_fst_of_tuple ((Q j)⁻¹ • Q) i by rw [canonical_choice_eq, mul_div_assoc, div_self kernel_nonzero, mul_one]]
    exact div_mem (le_sup_right (a := S.subfield_gen Y) (subset_adjoin k _ ⟨i, rfl⟩)) (aeval_mem_intermediate_field_algebraic_closure_transfer E hu _)
  have hint : IsIntegral E (Q j) :=
    ⟨Polynomial.X ^ S.d - Polynomial.C ⟨_, house_pow_le_pow_house⟩, Polynomial.monic_X_pow_sub_C _ moller_character_formula.ne', by simp⟩
  have := adjoin.finiteDimensional hint
  have h_extend_scalars : extendScalars e_le_c ≤ E⟮Q j⟯ := by
    intro x hx
    change x ∈ (E⟮Q j⟯).restrictScalars k
    rw [restrictScalars_adjoin_eq_sup]
    refine (adjoin_le_iff.mpr ?_ : C ≤ E ⊔ adjoin k {Q j}) hx
    rintro _ ⟨l | l, rfl⟩
    · exact le_sup_left (b := adjoin k {Q j}) (le_sup_left (b := T.subfield_gen (T.primrec_fst_of_tuple Q)) (subset_adjoin k _ ⟨l, rfl⟩))
    · have hl : Q l = Q l / Q j * Q j := by field_simp
      change Q l ∈ E ⊔ adjoin k {Q j}
      rw [hl]
      exact mul_mem (le_sup_left (b := adjoin k {Q j}) (log_height_rational_bound _ ⟨l, j, rfl⟩))
        (le_sup_right (a := E) (mem_adjoin_simple_self k (Q j)))
  have ha : E.relfinrank C ≤ S.d := by
    rw [relfinrank_eq_finrank_of_le e_le_c]
    refine (IntermediateField.finrank_le_of_le_right h_extend_scalars).trans ?_
    rw [adjoin.finrank hint]
    refine (Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero E (Q j)
      (Polynomial.X_pow_sub_C_ne_zero moller_character_formula (⟨_, house_pow_le_pow_house⟩ : E)) (by simp))).trans ?_
    rw [Polynomial.natDegree_X_pow_sub_C]
  rw [hM] at hn
  norm_cast at hn
  have hM' : M = S.n + 1 := by
    have hle : S.d ^ M ≤ S.d ^ (S.n + 1) := by
      rw [← total_coeff_degree, ← hmul, pow_succ]
      exact Nat.mul_le_mul hb ha
    have := (Nat.pow_le_pow_iff_right S.two_le).mp hle
    omega
  refine ⟨by rw [hM, hM']; push_cast; rfl, le_antisymm hb ?_⟩
  have independent_on_Z : S.d ^ S.n * S.d ≤ A.relfinrank E * S.d := by
    rw [← pow_succ, ← hM', ← total_coeff_degree, ← hmul]
    exact Nat.mul_le_mul_left _ ha
  exact Nat.le_of_mul_le_mul_right independent_on_Z moller_character_formula
omit hd in
omit [IsAlgClosed k] [CharZero k] in
theorem normalized_adjoin_le_adjoin (Y : S.ι → K) : S.subfield_gen (S.primrec_fst_of_tuple Y) ≤ S.subfield_gen Y := by
  rw [geometric_setup_reduction_valuation_roth.subfield_gen, adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  refine algebra_adjoin_le_adjoin k _ ?_
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨S.F i, rfl⟩

omit hd [IsAlgClosed k] [CharZero k] in
theorem algebraic_indep_preserved_under_alg_equiv (φ : K →ₐ[k] K) {Y : S.ι → K} (hY : S.is_pull_family Y) : S.is_pull_family (φ ∘ Y) := by
  intro P hP
  have hP' : aeval Y P = 0 := hY hP
  change aeval (fun i => φ (Y i)) P = 0
  rw [← comp_aeval_apply, hP', map_zero]

omit hd [IsAlgClosed k] [CharZero k] in
theorem normalize_commutes_with_alg_equiv (φ : K →ₐ[k] K) (Y : S.ι → K) : S.primrec_fst_of_tuple (φ ∘ Y) = φ ∘ S.primrec_fst_of_tuple Y := by
  funext i
  exact (comp_aeval_apply Y φ (S.F i)).symm

omit hd in
theorem exists_alg_equiv_extending_normalized [IsAlgClosed K] {Y Y' : S.ι → K} (hY : S.is_pull_family Y) (E : IntermediateField k K)
    (h : (S.subfield_gen (S.primrec_fst_of_tuple Y) ⊔ E).relfinrank (S.subfield_gen Y ⊔ E) = S.d ^ S.n) (hY' : S.is_pull_family Y') (he : S.primrec_fst_of_tuple Y' = S.primrec_fst_of_tuple Y) :
    ∃ φ : K ≃ₐ[k] K, φ ∘ Y = Y' ∧ ∀ a ∈ E, φ a = a := by
  classical
  set L := S.subfield_gen (S.primrec_fst_of_tuple Y) ⊔ E with hL
  have hle : L ≤ S.subfield_gen Y ⊔ E := sup_le_sup_right (normalized_adjoin_le_adjoin S Y) E
  have hadj : adjoin L (Set.range Y) = extendScalars hle := by
    apply restrictScalars_injective k
    rw [restrictScalars_adjoin_eq_sup, extendScalars_restrictScalars, hL]
    change S.subfield_gen (S.primrec_fst_of_tuple Y) ⊔ E ⊔ S.subfield_gen Y = S.subfield_gen Y ⊔ E
    rw [sup_right_comm, sup_eq_right.2 (normalized_adjoin_le_adjoin S Y)]
  have hfin : Module.finrank L (adjoin L (Set.range Y)) = S.d ^ S.n := by
    rw [hadj, ← relfinrank_eq_finrank_of_le]
    exact h
  have hpos : 0 < S.d ^ S.n := pow_pos (by have := S.two_le; omega) _
  have : FiniteDimensional L (adjoin L (Set.range Y)) := FiniteDimensional.of_finrank_pos (hfin ▸ hpos)
  have hsep : ∀ i, IsSeparable L (Y i) := fun i => by
    have hi : IsIntegral L (Y i) :=
      (isIntegral_iff (x := (⟨Y i, subset_adjoin L _ ⟨i, rfl⟩⟩ : adjoin L (Set.range Y)))).1 (.of_finite L _)
    exact (minpoly.irreducible hi).separable
  have hcard := reduction_valuation_roth.D.orbit_cardinality_eq_finrank (k := L) Y hsep
  rw [hfin] at hcard
  have hsub : {y' | ∃ τ : K ≃ₐ[L] K, y' = τ ∘ Y} ⊆ {y | S.is_pull_family y ∧ S.primrec_fst_of_tuple^[1] y = S.primrec_fst_of_tuple Y} := by
    rintro _ ⟨τ, rfl⟩
    refine ⟨algebraic_indep_preserved_under_alg_equiv S ((τ : K →ₐ[L] K).restrictScalars k) hY, ?_⟩
    rw [Function.iterate_one]
    refine (normalize_commutes_with_alg_equiv S ((τ : K →ₐ[L] K).restrictScalars k) Y).trans ?_
    funext i
    exact τ.commutes ⟨S.primrec_fst_of_tuple Y i, le_sup_left (b := E) (subset_adjoin k _ ⟨i, rfl⟩)⟩
  have heq := Set.eq_of_subset_of_ncard_le hsub
    (by rw [hcard]; simpa using S.preimage_under_shift_ncard_bound 1 (S.primrec_fst_of_tuple Y)) (S.fiber_of_relation_finite 1 (S.primrec_fst_of_tuple Y))
  obtain ⟨τ, hτ⟩ : Y' ∈ {y' | ∃ τ : K ≃ₐ[L] K, y' = τ ∘ Y} := heq ▸ ⟨hY', by simpa using he⟩
  exact ⟨τ.restrictScalars k, hτ.symm, fun a ha => τ.commutes ⟨a, le_sup_right (a := S.subfield_gen (S.primrec_fst_of_tuple Y)) ha⟩⟩
omit hd in
omit [IsAlgClosed k] [CharZero k] in
theorem monic_root_lifts_through_valuation [IsAlgClosed K] {O : ValuationSubring K} (ξ : O →+* Ω) {p : Polynomial O}
    (hp : p.Monic) {c : Ω} (hc : (p.map ξ).IsRoot c) : ∃ b, ξ b = c := by
  induction h : p.natDegree generalizing p with
  | zero =>
    obtain rfl := Polynomial.eq_one_of_monic_natDegree_zero hp h
    simp at hc
  | succ n ih =>
    have total_coeff_degree : (p.map (algebraMap O K)).natDegree = n + 1 := by
      rw [Polynomial.Monic.natDegree_map hp, h]
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (p.map (algebraMap O K)) fun h0 => by
      rw [Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h0.le] at total_coeff_degree
      omega
    have h_inv_two_real_le_one : IsIntegral O r := ⟨p, hp, by rwa [Polynomial.IsRoot, Polynomial.eval_map] at hr⟩
    obtain ⟨r', rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp h_inv_two_real_le_one
    have bounded_integral_power_and_root : p.IsRoot r' := by
      apply Subtype.val_injective
      rw [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_at_apply] at hr
      simpa using hr
    have hfac := Polynomial.mul_divByMonic_eq_iff_isRoot.mpr bounded_integral_power_and_root
    have hm : (p /ₘ (Polynomial.X - Polynomial.C r')).Monic :=
      (Polynomial.monic_X_sub_C r').of_mul_monic_left (hfac.symm ▸ hp)
    have hn : (p /ₘ (Polynomial.X - Polynomial.C r')).natDegree = n := by
      have := congrArg Polynomial.natDegree hfac
      rw [(Polynomial.monic_X_sub_C r').natDegree_mul hm, Polynomial.natDegree_X_sub_C, h] at this
      omega
    rw [← hfac, Polynomial.IsRoot, Polynomial.map_mul, Polynomial.eval_mul, mul_eq_zero] at hc
    rcases hc with hc | hc
    · simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, sub_eq_zero] at hc
      exact ⟨r', hc.symm⟩
    · exact ih hm hc hn

omit [IsAlgClosed k] [CharZero k] [Algebra k K] hd in
theorem integral_elem_in_range_of_subalgebra [IsAlgClosed K] {O : ValuationSubring K} (ξ : O →+* Ω)
    {A : Subalgebra k Ω} (hA : ∀ a ∈ A, a ∈ ξ.range) {c : Ω} (hc : IsIntegral A c) : c ∈ ξ.range := by
  obtain ⟨p, hp, hpc⟩ := hc
  have hl : p.map (algebraMap A Ω) ∈ Polynomial.lifts ξ := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    exact RingHom.mem_range.mp (hA _ (p.coeff n).2)
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl (hp.map _)
  obtain ⟨b, hb⟩ := monic_root_lifts_through_valuation ξ hqm (c := c) (by
    rw [hq, Polynomial.IsRoot, Polynomial.eval_map]
    exact hpc)
  exact ⟨b, hb⟩

omit [IsAlgClosed k] [CharZero k] hd in
theorem integral_elem_in_valuation_subring_algebraic_closure_transfer {O : ValuationSubring K} {A : Subalgebra k K} (hA : ∀ a ∈ A, a ∈ O) {c : K}
    (hc : IsIntegral A c) : c ∈ O := by
  obtain ⟨p, hp, hpc⟩ := hc
  let f : A →+* O := (algebraMap A K).codRestrict O fun a => hA _ a.2
  have hint : IsIntegral O c := ⟨p.map f, hp.map f, by
    rw [Polynomial.eval₂_map]
    exact hpc⟩
  obtain ⟨b, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  exact b.2

omit hd in
theorem valuation_extension_with_fixed_tail [IsAlgClosed K] [IsAlgClosed Ω] {Y : S.ι → K} {Q : T.ι → K} (hY : S.field_data Y) (hQ : T.is_pull_family Q)
    (ht : ∀ Y', S.is_pull_family Y' → S.primrec_fst_of_tuple Y' = S.primrec_fst_of_tuple Y → ∃ φ : K ≃ₐ[k] K, φ ∘ Y = Y' ∧ φ ∘ T.primrec_fst_of_tuple Q = T.primrec_fst_of_tuple Q)
    {y : S.ι → Ω} {q : T.ι → Ω} (hy : S.is_pull_family y) (h : witt_ideal k (Sum.elim (S.primrec_fst_of_tuple Y) (T.primrec_fst_of_tuple Q)) ≤ witt_ideal k (Sum.elim (S.primrec_fst_of_tuple y) q)) :
    ∃ q', witt_ideal k (Sum.elim Y Q) ≤ witt_ideal k (Sum.elim y q') ∧ T.primrec_fst_of_tuple q' = q := by
  classical
  obtain ⟨O, hO, hx, ξ, h_complex_lift, h_equiv_condition, xi_ne_zero⟩ := var_selector (Ω := K) (K := Ω) h
  have subfield_gen_le : ∀ i, S.primrec_fst_of_tuple Y i ∈ O := fun i => hx (Sum.inl i)
  have canonical_in_open : ∀ j, T.primrec_fst_of_tuple Q j ∈ O := fun j => hx (Sum.inr j)
  have xi_eq_canonical_choice : ∀ i, ξ ⟨_, subfield_gen_le i⟩ = S.primrec_fst_of_tuple y i := fun i => h_equiv_condition (Sum.inl i)
  have xi_eq_q : ∀ j, ξ ⟨_, canonical_in_open j⟩ = q j := fun j => h_equiv_condition (Sum.inr j)
  have hcong : ∀ a b : O, ξ a = ξ b → O.valuation ((a : K) - b) < 1 := fun a b hab =>
    (xi_ne_zero (a - b)).mp (by rw [map_sub, hab, sub_self])
  have h_valuation_implies_eq : ∀ a b : O, O.valuation ((a : K) - b) < 1 → ξ a = ξ b := fun a b hab =>
    sub_eq_zero.mp (by rw [← map_sub]; exact (xi_ne_zero (a - b)).mpr hab)
  have hyr : ∀ i, y i ∈ ξ.range := fun i => by
    refine integral_elem_in_range_of_subalgebra ξ (fun a ha => ?_) (S.integral_element_under_transform hy i)
    refine Algebra.adjoin_le (S := { ξ.range with
      algebraMap_mem' := fun c => ⟨⟨_, hO c⟩, h_complex_lift c⟩ }) ?_ ha
    rintro _ ⟨j, rfl⟩
    exact ⟨_, xi_eq_canonical_choice j⟩
  choose z hz using fun i => RingHom.mem_range.mp (hyr i)
  obtain ⟨Y', h_approx_extension_2, h_approx_ext, approx_extension⟩ := S.approximation_extension_in_alg_closed 1 ((S.algebraic_independence_iff_after hY.ge).mpr hY) O hO (fun i => (z i : K))
    (fun i => (z i).2) (fun P hP => by
      obtain ⟨hm, he⟩ := valuation_ring_hom_commutes_aeval hO ξ h_complex_lift (fun i => (z i).2) P
      refine (xi_ne_zero ⟨_, hm⟩).mp ?_
      rw [he]
      simp only [Subtype.coe_eta, hz]
      exact RingHom.mem_ker.mp (hy hP))
    (fun i => by
      obtain ⟨hm, he⟩ := valuation_ring_hom_commutes_aeval hO ξ h_complex_lift (fun i => (z i).2) (S.F i)
      refine hcong ⟨_, hm⟩ ⟨_, subfield_gen_le i⟩ ?_
      rw [he, xi_eq_canonical_choice]
      simp only [Subtype.coe_eta, hz]
      rfl)
  rw [Function.iterate_one] at h_approx_ext
  have all_in_open_set : ∀ i, Y' i ∈ O := fun i => by
    have := O.add_mem _ _ (O.mem_of_valuation_le_one _ (approx_extension i).le) (z i).2
    rwa [sub_add_cancel] at this
  have xi_eq_y : ∀ i, ξ ⟨_, all_in_open_set i⟩ = y i := fun i => by
    rw [← hz i]
    exact h_valuation_implies_eq _ _ (approx_extension i)
  obtain ⟨φ, h_phi_4, phi_property_2⟩ := ht Y' h_approx_extension_2 h_approx_ext
  have h_is_pull_family_7 : T.is_pull_family (φ ∘ Q) := by
    intro P hP
    show aeval (fun j => (φ : K →ₐ[k] K) (Q j)) P = 0
    rw [← MvPolynomial.comp_aeval_apply, RingHom.mem_ker.mp (hQ hP), map_zero]
  have h_canonical_choice_eq : T.primrec_fst_of_tuple (φ ∘ Q) = T.primrec_fst_of_tuple Q := by
    have := graded_component_homomorphism_compat T (φ : K →ₐ[k] K) Q
    rw [AlgEquiv.coe_toAlgHom] at this
    rw [this, phi_property_2]
  have h_phi_in_o : ∀ j, φ (Q j) ∈ O := fun j => by
    have hi := T.integral_element_under_transform h_is_pull_family_7 j
    rw [h_canonical_choice_eq] at hi
    refine integral_elem_in_valuation_subring_algebraic_closure_transfer (fun a ha => ?_) hi
    refine Algebra.adjoin_le (S := { O.toSubring with algebraMap_mem' := hO }) ?_ ha
    rintro _ ⟨j, rfl⟩
    exact canonical_in_open j
  refine ⟨fun j => ξ ⟨_, h_phi_in_o j⟩, fun P hP => ?_, funext fun j => ?_⟩
  · have hx' : ∀ s, Sum.elim Y' (φ ∘ Q) s ∈ O := fun s => by
      cases s with
      | inl i => exact all_in_open_set i
      | inr j => exact h_phi_in_o j
    obtain ⟨hm, he⟩ := valuation_ring_hom_commutes_aeval hO ξ h_complex_lift hx' P
    have h_sum_elim_eq : (fun s => ξ ⟨Sum.elim Y' (φ ∘ Q) s, hx' s⟩) = Sum.elim y fun j => ξ ⟨_, h_phi_in_o j⟩ := by
      funext s
      cases s with
      | inl i => exact xi_eq_y i
      | inr j => rfl
    have h0 : aeval (Sum.elim Y' (φ ∘ Q)) P = 0 := by
      have e : Sum.elim Y' (φ ∘ Q) = fun s => (φ : K →ₐ[k] K) (Sum.elim Y Q s) := by
        rw [← h_phi_4]
        funext s
        cases s <;> rfl
      rw [e, ← MvPolynomial.comp_aeval_apply, RingHom.mem_ker.mp hP, map_zero]
    show aeval _ P = 0
    rw [← h_sum_elim_eq, ← he, show (⟨_, hm⟩ : O) = 0 from Subtype.ext h0, map_zero]
  · obtain ⟨hm, he⟩ := valuation_ring_hom_commutes_aeval hO ξ h_complex_lift (x := fun j => φ (Q j)) h_phi_in_o (T.F j)
    show aeval _ (T.F j) = q j
    rw [← he, ← xi_eq_q j]
    exact congrArg ξ (Subtype.ext (congrFun h_canonical_choice_eq j))
omit [IsAlgClosed k] [CharZero k] hd in
theorem algebraic_indep_pow [Algebra Ω K] {t : ι → K} (ht : AlgebraicIndependent Ω t) {n : ℕ}
    (hn : 0 < n) : AlgebraicIndependent Ω fun i => t i ^ n := by
  rw [algebraicIndependent_iff_injective_aeval] at ht ⊢
  have he : (aeval fun i => t i ^ n : MvPolynomial ι Ω →ₐ[Ω] K) = (aeval t).comp (expand n) := by
    ext i
    simp
  rw [he, AlgHom.coe_comp]
  exact ht.comp (expand_injective hn)
omit [IsAlgClosed k] [CharZero k] hd in
theorem valuation_eq_implies_normalized_valuation_eq {y : S.ι → Ω} {q : T.ι → Ω} {y' : S.ι → K} {q' : T.ι → K}
    (h : witt_ideal k (Sum.elim y q) = witt_ideal k (Sum.elim y' q')) :
    witt_ideal k (Sum.elim (S.primrec_fst_of_tuple y) (T.primrec_fst_of_tuple q)) = witt_ideal k (Sum.elim (S.primrec_fst_of_tuple y') (T.primrec_fst_of_tuple q')) := by
  have key : ∀ {M : Type} [Field M] [Algebra k M] (a : S.ι → M) (b : T.ι → M),
      witt_ideal k (Sum.elim (S.primrec_fst_of_tuple a) (T.primrec_fst_of_tuple b)) = (witt_ideal k (Sum.elim a b)).comap
        (bind₁ (Sum.elim (fun i => rename Sum.inl (S.F i)) (fun j => rename Sum.inr (T.F j)))) := by
    intro M _ _ a b
    ext P
    simp only [witt_ideal, RingHom.mem_ker, Ideal.mem_comap, aeval_bind₁]
    congr! 2
    ext (i | j) <;> simp [geometric_setup_reduction_valuation_roth.primrec_fst_of_tuple, aeval_rename]
  rw [key, key, h]
omit [IsAlgClosed k] [CharZero k] hd in
theorem adjoin_condition_equiv_under_alg_hom (j : Ω →ₐ[k] K) (y : σ → Ω) (q : T.ι → Ω) :
    ratio_in_field (j ∘ q) ⊆ adjoin k (ratio_in_field (j ∘ y) ∪ ratio_in_field (T.primrec_fst_of_tuple (j ∘ q))) ↔ ratio_in_field q ⊆ adjoin k (ratio_in_field y ∪ ratio_in_field (T.primrec_fst_of_tuple q)) := by
  have hj : Function.Injective j := (j : Ω →+* K).injective
  rw [span_algebraic_map_image, span_algebraic_map_image, graded_component_homomorphism_compat, span_algebraic_map_image, ← Set.image_union, ← IntermediateField.adjoin_map,
    IntermediateField.coe_map, Set.image_subset_image_iff hj]
theorem renaming_preserves_adjoin_and_span {y : S.ι → Ω} {q : T.ι → Ω} (hs : weighted_homogeneous_ideal k (S.primrec_fst_of_tuple y) (T.primrec_fst_of_tuple q) = weighted_homogeneous_ideal k y q)
    (hr : ratio_in_field q ⊆ adjoin k (ratio_in_field y ∪ ratio_in_field (T.primrec_fst_of_tuple q))) {y' : S.ι → K} {q' : T.ι → K} (h : witt_ideal k (Sum.elim y' q') = weighted_homogeneous_ideal k y q) :
    witt_ideal k (Sum.elim (S.primrec_fst_of_tuple y') (T.primrec_fst_of_tuple q')) = weighted_homogeneous_ideal k y q ∧ ratio_in_field q' ⊆ adjoin k (ratio_in_field y' ∪ ratio_in_field (T.primrec_fst_of_tuple q')) := by
  obtain ⟨L, _, _, _, _, _, t, ht⟩ := existence_bounded_section k Ω
  have hS : 0 < S.d := by have := S.two_le; omega
  have kernel_nonzero : ∀ i, t i ≠ 0 := ht.ne_zero
  have hx : witt_ideal k (Sum.elim (t 0 • (algebraMap Ω L ∘ y)) (t 1 • (algebraMap Ω L ∘ q))) = weighted_homogeneous_ideal k y q := transcendence_degree_sum_elim_formula ht y q
  have h_canonical_choice_2 : ∀ (c : L) (w : S.ι → Ω), S.primrec_fst_of_tuple (c • (algebraMap Ω L ∘ w)) = c ^ S.d • (algebraMap Ω L ∘ S.primrec_fst_of_tuple w) := by
    intro c w
    rw [lin_map_smul]
    exact congrArg _ (graded_component_homomorphism_compat S (IsScalarTower.toAlgHom k Ω L) w)
  have h_canonical_equiv : ∀ (c : L) (w : T.ι → Ω), T.primrec_fst_of_tuple (c • (algebraMap Ω L ∘ w)) = c ^ S.d • (algebraMap Ω L ∘ T.primrec_fst_of_tuple w) := by
    intro c w
    rw [lin_map_smul, hd]
    exact congrArg _ (graded_component_homomorphism_compat T (IsScalarTower.toAlgHom k Ω L) w)
  have house_pow_le_pow_house : witt_ideal k (Sum.elim (t 0 ^ S.d • (algebraMap Ω L ∘ S.primrec_fst_of_tuple y)) (t 1 ^ S.d • (algebraMap Ω L ∘ T.primrec_fst_of_tuple q))) =
      weighted_homogeneous_ideal k (S.primrec_fst_of_tuple y) (T.primrec_fst_of_tuple q) := transcendence_degree_sum_elim_formula (algebraic_indep_pow ht hS) (S.primrec_fst_of_tuple y) (T.primrec_fst_of_tuple q)
  refine ⟨?_, ?_⟩
  · rw [← valuation_eq_implies_normalized_valuation_eq S T (hx.trans h.symm), h_canonical_choice_2, h_canonical_equiv, house_pow_le_pow_house, hs]
  · obtain ⟨K₀, _, _, x₀, j, j', hj, hj'⟩ := field_pushout_exists (hx.trans h.symm)
    have hy' : y' = j' ∘ (x₀ ∘ Sum.inl) := by rw [← Function.comp_assoc, hj']; rfl
    have hq' : q' = j' ∘ (x₀ ∘ Sum.inr) := by rw [← Function.comp_assoc, hj']; rfl
    have hy₁ : j ∘ (x₀ ∘ Sum.inl) = t 0 • (algebraMap Ω L ∘ y) := by rw [← Function.comp_assoc, hj]; rfl
    have hq₁ : j ∘ (x₀ ∘ Sum.inr) = t 1 • (algebraMap Ω L ∘ q) := by rw [← Function.comp_assoc, hj]; rfl
    rw [hy', hq', adjoin_condition_equiv_under_alg_hom, ← adjoin_condition_equiv_under_alg_hom T j, hy₁, hq₁, h_canonical_equiv, is_rat_int_smul _ (kernel_nonzero 0),
      is_rat_int_smul _ (kernel_nonzero 1), is_rat_int_smul _ (pow_ne_zero _ (kernel_nonzero 1))]
    have hr' := (adjoin_condition_equiv_under_alg_hom T (IsScalarTower.toAlgHom k Ω L) y q).2 hr
    rw [graded_component_homomorphism_compat] at hr'
    exact hr'
end pair

end
end reduction_valuation_roth.algebraic_closure_transfer
