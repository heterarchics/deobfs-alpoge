module
public import Proofs.jacobian_krull_dimension
import Mathlib

@[expose] public section

noncomputable section

namespace bounded_height_framework.V.extended_scheme_height_properties

open MvPolynomial IsLocalRing KaehlerDifferential TensorProduct

private theorem linear_independent_det_nonzero {F : Type} [Field F] {N r : ℕ}
    (u : Fin r → Fin N → F) (hu : LinearIndependent F u) :
    ∃ e : Fin r ↪ Fin N, (Matrix.of fun i j ↦ u i (e j)).det ≠ 0 := by
  classical
  let M : Matrix (Fin r) (Fin N) F := Matrix.of u
  have hrank : Module.finrank F (Submodule.span F (Set.range M.col)) = r := by
    rw [← Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_row]
    convert finrank_span_eq_card hu using 1
    · rfl
    · simp
  have htop : Submodule.span F (Set.range M.col) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hrank, Module.finrank_fin_fun])
  obtain ⟨κ, c, hc, h_deformation, hli⟩ := exists_linearIndependent' F M.col
  have : Finite κ := Finite.of_injective c hc
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = r := by
    rw [← finrank_span_eq_card hli, h_deformation, htop, finrank_top, Module.finrank_fin_fun]
  let σ : Fin r ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨⟨c ∘ σ, hc.comp σ.injective⟩, fun h ↦ ?_⟩
  have h_ring_extension : LinearIndependent F (Matrix.transpose (Matrix.of fun i j ↦ u i (c (σ j)))).row := by
    have : (Matrix.transpose (Matrix.of fun i j ↦ u i (c (σ j)))).row = (M.col ∘ c) ∘ σ := by
      funext j i
      rfl
    rw [this]
    exact hli.comp σ σ.injective
  have hunit :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp h_ring_extension)
  rw [Matrix.det_transpose] at hunit
  exact hunit.ne_zero h

section h_section_5

variable {k K : Type} [Field k] [Field K] [Algebra k K] {A : Subalgebra k K} {N : ℕ}
  (a : Fin N → A) (m : Ideal A) [m.IsMaximal]

private abbrev residue_alg_hom : MvPolynomial (Fin N) k →ₐ[k] m.ResidueField :=
  (IsScalarTower.toAlgHom k A m.ResidueField).comp (aeval a)

private def residue_jacobian_map (f : MvPolynomial (Fin N) k) : Fin N → m.ResidueField :=
  fun i ↦ residue_alg_hom a m (pderiv i f)

private theorem residue_map_eq_zero_iff_mem {f : MvPolynomial (Fin N) k} :
    residue_alg_hom a m f = 0 ↔ aeval a f ∈ m :=
  Ideal.algebraMap_residueField_eq_zero

private theorem aeval_surjective_of_adjoin_top (ha : Algebra.adjoin k (Set.range a) = ⊤) :
    Function.Surjective (aeval a : MvPolynomial (Fin N) k →ₐ[k] A) := by
  rw [← AlgHom.range_eq_top, ← Algebra.adjoin_range_eq_range_aeval, ha]

private theorem residue_map_surjective_of_adjoin_top (ha : Algebra.adjoin k (Set.range a) = ⊤) :
    Function.Surjective (residue_alg_hom a m) :=
  m.algebraMap_residueField_surjective.comp (aeval_surjective_of_adjoin_top a ha)

private theorem derivative_add_kahler_differential_scheme_theory (f g : MvPolynomial (Fin N) k) :
    residue_jacobian_map a m (f + g) = residue_jacobian_map a m f + residue_jacobian_map a m g := by
  funext i
  simp [residue_jacobian_map]

private theorem derivative_sub_kahler_differential_scheme_theory (f g : MvPolynomial (Fin N) k) :
    residue_jacobian_map a m (f - g) = residue_jacobian_map a m f - residue_jacobian_map a m g := by
  funext i
  simp [residue_jacobian_map]

private theorem derivative_finset_sum_kahler_differential_scheme_theory {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin N) k) :
    residue_jacobian_map a m (∑ x ∈ s, f x) = ∑ x ∈ s, residue_jacobian_map a m (f x) := by
  funext i
  simp [residue_jacobian_map, map_sum, Finset.sum_apply]

private theorem derivative_mul_levibniz (f g : MvPolynomial (Fin N) k) :
    residue_jacobian_map a m (f * g) =
      residue_alg_hom a m f • residue_jacobian_map a m g + residue_alg_hom a m g • residue_jacobian_map a m f := by
  funext i
  simp only [residue_jacobian_map, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Pi.add_apply,
    Pi.smul_apply]

private theorem derivative_mul_vanishing_linear {f : MvPolynomial (Fin N) k} (hf : residue_alg_hom a m f = 0)
    (g : MvPolynomial (Fin N) k) :
    residue_jacobian_map a m (g * f) = residue_alg_hom a m g • residue_jacobian_map a m f := by
  rw [derivative_mul_levibniz, hf, zero_smul, add_zero]

private theorem derivative_vanishes_on_square {h : MvPolynomial (Fin N) k}
    (hh : h ∈ Ideal.comap (aeval a) m ^ 2) : residue_jacobian_map a m h = 0 := by
  rw [pow_two] at hh
  refine Submodule.mul_induction_on hh (fun x hx y hy ↦ ?_) (fun x y hx hy ↦ ?_)
  · rw [derivative_mul_levibniz, (residue_map_eq_zero_iff_mem a m).mpr hx, (residue_map_eq_zero_iff_mem a m).mpr hy,
      zero_smul, zero_smul, add_zero]
  · rw [derivative_add_kahler_differential_scheme_theory, hx, hy, add_zero]

private theorem derivative_image_in_span_ker (ha : Algebra.adjoin k (Set.range a) = ⊤)
    {f : MvPolynomial (Fin N) k} (rational_in_zmultiples_implies_zero : residue_alg_hom a m f = 0)
    (h2 : algebraMap A (Localization.AtPrime m) (aeval a f) ∈
      maximalIdeal (Localization.AtPrime m) ^ 2) :
    residue_jacobian_map a m f ∈ Submodule.span m.ResidueField
      (residue_jacobian_map a m '' (RingHom.ker (aeval a : MvPolynomial (Fin N) k →ₐ[k] A) : Set _)) := by
  have hsurj := aeval_surjective_of_adjoin_top a ha
  rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow] at h2
  obtain ⟨⟨⟨y, hy⟩, ⟨s, hs⟩⟩, unique_derivation_implies_homogeneous_irreducibility⟩ :=
    (IsLocalization.mem_map_algebraMap_iff m.primeCompl (Localization.AtPrime m)).mp h2
  simp only at unique_derivation_implies_homogeneous_irreducibility
  rw [← map_mul] at unique_derivation_implies_homogeneous_irreducibility
  have h_sum_component_rat := IsLocalization.injective (Localization.AtPrime m)
    (Ideal.primeCompl_le_nonZeroDivisors m) unique_derivation_implies_homogeneous_irreducibility
  obtain ⟨S, rfl⟩ := hsurj s
  have is_unit_preserved_under_ring_map : m ^ 2 = (Ideal.comap (aeval a : MvPolynomial (Fin N) k →ₐ[k] A) m ^ 2).map
      (aeval a : MvPolynomial (Fin N) k →ₐ[k] A) := by
    rw [Ideal.map_pow, Ideal.map_comap_of_surjective _ hsurj]
  rw [is_unit_preserved_under_ring_map] at hy
  obtain ⟨h, hh, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).mp hy
  have hI : f * S - h ∈ RingHom.ker (aeval a : MvPolynomial (Fin N) k →ₐ[k] A) := by
    rw [RingHom.mem_ker, map_sub, map_mul, h_sum_component_rat, sub_self]
  have hmem : residue_jacobian_map a m (f * S - h) ∈ Submodule.span m.ResidueField
      (residue_jacobian_map a m '' (RingHom.ker (aeval a : MvPolynomial (Fin N) k →ₐ[k] A) : Set _)) :=
    Submodule.subset_span ⟨_, hI, rfl⟩
  rw [derivative_sub_kahler_differential_scheme_theory, derivative_mul_levibniz, derivative_vanishes_on_square a m hh, rational_in_zmultiples_implies_zero, zero_smul,
    zero_add, sub_zero] at hmem
  have hS : residue_alg_hom a m S ≠ 0 := fun e ↦ hs ((residue_map_eq_zero_iff_mem a m).mp e)
  exact (Submodule.smul_mem_iff _ hS).mp hmem

variable [CharZero k]

private theorem derivative_surjective_mod_kernel (ha : Algebra.adjoin k (Set.range a) = ⊤)
    (v : Fin N → m.ResidueField) :
    ∃ f, residue_alg_hom a m f = 0 ∧ residue_jacobian_map a m f = v := by
  have hsurj := residue_map_surjective_of_adjoin_top a m ha
  let _ : Algebra (MvPolynomial (Fin N) k) m.ResidueField := (residue_alg_hom a m).toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin N) k) m.ResidueField :=
    IsScalarTower.of_algebraMap_eq fun r ↦ ((residue_alg_hom a m).commutes r).symm
  have : Algebra.FiniteType k m.ResidueField :=
    Algebra.FiniteType.of_surjective (residue_alg_hom a m) hsurj
  have : Module.Finite k m.ResidueField := finite_of_finite_type_of_isJacobsonRing k _
  have : Algebra.IsSeparable k m.ResidueField := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.FormallyUnramified k m.ResidueField :=
    Algebra.FormallyUnramified.of_isSeparable k _
  have hex := exact_kerCotangentToTensor_mapBaseChange k (MvPolynomial (Fin N) k)
    m.ResidueField hsurj
  obtain ⟨c, hc⟩ := (hex (∑ j, v j • ((1 : m.ResidueField) ⊗ₜ D k _ (X j)))).mp
    (Subsingleton.elim _ _)
  obtain ⟨⟨f, hf⟩, rfl⟩ := Ideal.toCotangent_surjective _ c
  rw [kerCotangentToTensor_toCotangent] at hc
  refine ⟨f, hf, funext fun i ↦ ?_⟩
  let δ : Derivation k (MvPolynomial (Fin N) k) m.ResidueField :=
    (Algebra.linearMap (MvPolynomial (Fin N) k) m.ResidueField).compDer (pderiv i)
  have h := congrArg (δ.liftKaehlerDifferential.liftBaseChange m.ResidueField) hc
  simp only [LinearMap.liftBaseChange_tmul, Derivation.liftKaehlerDifferential_comp_D,
    Derivation.coe_comp, LinearMap.coe_comp, LinearMap.coe_restrictScalars, Derivation.coeFn_coe,
    Function.comp_apply, Algebra.linearMap_apply, smul_eq_mul, one_mul, map_sum, map_smul,
    pderiv_X, Pi.single_apply, MonoidWithZeroHom.map_ite_one_zero, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, δ] at h
  exact h


set_option maxHeartbeats 1600000 in
private theorem dimension_bound_via_derivative (ha : Algebra.adjoin k (Set.range a) = ⊤)
    [IsNoetherianRing (Localization.AtPrime m)] :
    N ≤ Module.finrank m.ResidueField (Submodule.span m.ResidueField
      (residue_jacobian_map a m '' (RingHom.ker (aeval a : MvPolynomial (Fin N) k →ₐ[k] A) : Set _))) +
      Module.finrank m.ResidueField (CotangentSpace (Localization.AtPrime m)) := by
  classical
  generalize hD : Submodule.span m.ResidueField
    (residue_jacobian_map a m '' (RingHom.ker (aeval a : MvPolynomial (Fin N) k →ₐ[k] A) : Set _)) = D
  obtain ⟨E, hE⟩ := Submodule.exists_isCompl D
  have hdim : Module.finrank m.ResidueField D + Module.finrank m.ResidueField E = N := by
    rw [Submodule.finrank_add_eq_of_isCompl hE, Module.finrank_fin_fun]
  generalize hr : Module.finrank m.ResidueField E = r at hdim
  let b : Module.Basis (Fin r) m.ResidueField E :=
    (Module.finBasis m.ResidueField E).reindex (finCongr hr)
  choose f rational_in_zmultiples_implies_zero hf using fun i ↦ derivative_surjective_mod_kernel a m ha (b i : Fin N → m.ResidueField)
  have hmax : ∀ g : MvPolynomial (Fin N) k, residue_alg_hom a m g = 0 →
      algebraMap A (Localization.AtPrime m) (aeval a g) ∈ maximalIdeal (Localization.AtPrime m) :=
    fun g hg ↦ (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime m) m _).mpr
      ((residue_map_eq_zero_iff_mem a m).mp hg)
  let w : _ → CotangentSpace (Localization.AtPrime m) := fun i ↦
    (maximalIdeal (Localization.AtPrime m)).toCotangent ⟨_, hmax (f i) (rational_in_zmultiples_implies_zero i)⟩
  have hinj : Function.Injective (Fintype.linearCombination m.ResidueField w) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    rw [Fintype.linearCombination_apply] at hc
    choose C hC using fun i ↦ residue_map_surjective_of_adjoin_top a m ha (c i)
    obtain ⟨g, hg⟩ : ∃ g, g = ∑ i, C i * f i := ⟨_, rfl⟩
    have hg0 : residue_alg_hom a m g = 0 := by
      rw [hg, map_sum]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [map_mul, rational_in_zmultiples_implies_zero, mul_zero]
    have hw : (maximalIdeal (Localization.AtPrime m)).toCotangent ⟨_, hmax g hg0⟩ =
        ∑ i, c i • w i := by
      have : (⟨_, hmax g hg0⟩ : maximalIdeal (Localization.AtPrime m)) =
          ∑ i, algebraMap A (Localization.AtPrime m) (aeval a (C i)) • ⟨_, hmax (f i) (rational_in_zmultiples_implies_zero i)⟩ := by
        ext
        simp [hg, map_sum, map_mul]
      rw [this, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, ← hC i, ← algebraMap_smul m.ResidueField]
      congr 1
    have hsq : algebraMap A (Localization.AtPrime m) (aeval a g) ∈
        maximalIdeal (Localization.AtPrime m) ^ 2 :=
      (Ideal.toCotangent_eq_zero (maximalIdeal _) ⟨_, hmax g hg0⟩).mp (by rw [hw]; exact hc)
    have h_valuation_bound_3 := derivative_image_in_span_ker a m ha hg0 hsq
    have hsum : residue_jacobian_map a m g = ((∑ i, c i • b i : E) : Fin N → m.ResidueField) := by
      rw [hg, derivative_finset_sum_kahler_differential_scheme_theory, Submodule.coe_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Submodule.coe_smul, ← hf i, ← hC i]
      exact derivative_mul_vanishing_linear a m (rational_in_zmultiples_implies_zero i) (C i)
    have h0 : (∑ i, c i • b i : E) = 0 := by
      have shift_deriv_mem_2 : ((∑ i, c i • b i : E) : Fin N → m.ResidueField) ∈ D := by
        rw [← hsum, ← hD]
        exact h_valuation_bound_3
      exact Subtype.ext (Submodule.disjoint_def.mp hE.disjoint _ shift_deriv_mem_2 (∑ i, c i • b i : E).2)
    funext i
    exact Fintype.linearIndependent_iff.mp b.linearIndependent c h0 i
  have := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fin_fun] at this
  omega

end h_section_5

private theorem cotangent_dim_le_krull_dim {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}
    {A : Subalgebra k K} (hK : ringKrullDim A ≤ n) (m : Ideal A) [m.IsMaximal]
    (hreg : IsRegularLocalRing (Localization.AtPrime m)) :
    Module.finrank m.ResidueField (CotangentSpace (Localization.AtPrime m)) ≤ n := by
  have h1 := (IsRegularLocalRing.iff_finrank_cotangentSpace _).mp hreg
  have h2 : ringKrullDim (Localization.AtPrime m) ≤ ringKrullDim A := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height m (Localization.AtPrime m)]
    exact Ideal.height_le_ringKrullDim_of_ne_top (Ideal.IsMaximal.ne_top inferInstance)
  have h3 : ((Module.finrank m.ResidueField (CotangentSpace (Localization.AtPrime m)) : ℕ) :
      WithBot ℕ∞) ≤ (n : WithBot ℕ∞) := h1 ▸ h2.trans hK
  exact_mod_cast h3

private theorem fg_of_adjoin_finite {k K : Type} [Field k] [Field K] [Algebra k K] {N : ℕ}
    {A : Subalgebra k K} (a : Fin N → A) (ha : Algebra.adjoin k (Set.range a) = ⊤) : A.FG := by
  classical
  have : Algebra.FiniteType k A := ⟨⟨Finset.univ.image a, by simpa using ha⟩⟩
  exact Subalgebra.fg_iff_finiteType A |>.mpr this

theorem jacobian_criterion_from_ring_krull_dim : implies_jacobian_criterion := by
  intro hK k K _ _ _ _ n N A a ha pred_trace _ m _ hreg
  classical
  have hdim := cotangent_dim_le_krull_dim (hK k K n A (fg_of_adjoin_finite a ha) pred_trace) m hreg
  have : IsNoetherianRing (Localization.AtPrime m) := hreg.toIsNoetherian
  have hQ := dimension_bound_via_derivative a m ha
  set D := Submodule.span m.ResidueField
    (residue_jacobian_map a m '' (RingHom.ker (aeval a : MvPolynomial (Fin N) k →ₐ[k] A) : Set _)) with hD
  obtain ⟨T, sub_mem_span, h_linear_indep_2, h_indep_10⟩ := exists_linearIndependent m.ResidueField
    (residue_jacobian_map a m '' (RingHom.ker (aeval a : MvPolynomial (Fin N) k →ₐ[k] A) : Set _))
  have : Fintype T := h_indep_10.setFinite.fintype
  have hcard : Module.finrank m.ResidueField D = Fintype.card T := by
    rw [hD, ← h_linear_indep_2, finrank_span_set_eq_card h_indep_10, Set.toFinset_card]
  let ι : Fin (N - n) ↪ T :=
    (Fin.castLEEmb (by omega : N - n ≤ Fintype.card T)).trans (Fintype.equivFin T).symm.toEmbedding
  have height_bound_bilinear : ∀ i, ∃ g ∈ RingHom.ker (aeval a : MvPolynomial (Fin N) k →ₐ[k] A),
      residue_jacobian_map a m g = (ι i : Fin N → m.ResidueField) := fun i ↦ sub_mem_span (ι i).2
  choose g h_sum_bound_5 hg using height_bound_bilinear
  obtain ⟨e, he⟩ := linear_independent_det_nonzero
    (fun i ↦ ((ι i : T) : Fin N → m.ResidueField)) (h_indep_10.comp ι ι.injective)
  refine ⟨g, e, fun i ↦ h_sum_bound_5 i, fun det_bound_divisibility ↦ he ?_⟩
  have h0 := (residue_map_eq_zero_iff_mem a m).mpr det_bound_divisibility
  rw [AlgHom.map_det] at h0
  convert h0 using 2
  ext i j
  simp [← hg i, residue_jacobian_map]

end bounded_height_framework.V.extended_scheme_height_properties
