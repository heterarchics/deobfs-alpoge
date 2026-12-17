module
public import Proofs.integral_presentation_trace

@[expose] public section

noncomputable section
namespace bounded_height_framework.bounded_integral_presentation.Order
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

section extended_scheme_height_properties
variable (E : alg_indep_data_algebraic_independence_bounding)

def tospan_relation_weighted_sum_generators : (MvPolynomial E.τ ℚ) →ₐ[ℚ] gen E.y :=
  aeval fun i => ⟨E.y i, IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self i)⟩

theorem alg_hom_to_gen_coeq (a : (MvPolynomial E.τ ℚ)) : (tospan_relation_weighted_sum_generators E a : E.K) = aeval E.y a := by
  change (gen E.y).val (tospan_relation_weighted_sum_generators E a) = _
  rw [← AlgHom.comp_apply]
  congr 1
  ext i
  simp [tospan_relation_weighted_sum_generators]

theorem alg_hom_to_gen_injective : Function.Injective (tospan_relation_weighted_sum_generators E) := fun a b h =>
  algebraicIndependent_iff_injective_aeval.mp E.indep (by rw [← alg_hom_to_gen_coeq, ← alg_hom_to_gen_coeq, h])

def frac_ring_lift_to_gen : FractionRing (MvPolynomial E.τ ℚ) →+* gen E.y :=
  IsFractionRing.lift (g := (tospan_relation_weighted_sum_generators E).toRingHom) (alg_hom_to_gen_injective E)

theorem frac_ring_lift_compat (a : (MvPolynomial E.τ ℚ)) :
    frac_ring_lift_to_gen E (algebraMap _ (FractionRing (MvPolynomial E.τ ℚ)) a) = tospan_relation_weighted_sum_generators E a :=
  IsFractionRing.lift_algebraMap _ _

theorem frac_ring_lift_surjective : Function.Surjective (frac_ring_lift_to_gen E) := by
  intro f
  let S : Subfield E.K := ((gen E.y).val.toRingHom.comp (frac_ring_lift_to_gen E)).fieldRange
  let M : IntermediateField ℚ E.K := S.toIntermediateField fun q => by
    rw [eq_ratCast]; exact SubfieldClass.ratCast_mem S q
  have hle : gen E.y ≤ M := IntermediateField.adjoin_le_iff.mpr (by
    rintro _ ⟨i, rfl⟩
    refine ⟨algebraMap (MvPolynomial E.τ ℚ) (FractionRing (MvPolynomial E.τ ℚ)) (X i), ?_⟩
    simp [frac_ring_lift_compat, alg_hom_to_gen_coeq])
  obtain ⟨a, ha⟩ := RingHom.mem_fieldRange.mp (hle f.2)
  exact ⟨a, Subtype.ext ha⟩

def frac_ring_equiv_gen : FractionRing (MvPolynomial E.τ ℚ) ≃+* gen E.y :=
  RingEquiv.ofBijective (frac_ring_lift_to_gen E) ⟨(frac_ring_lift_to_gen E).injective, frac_ring_lift_surjective E⟩

theorem frac_ring_equiv_coeq (q : FractionRing (MvPolynomial E.τ ℚ)) : frac_ring_equiv_gen E q = frac_ring_lift_to_gen E q := rfl

theorem noetherian_denominator_criterion (hTR : trace_divisibility_criterion_bounded_integral_presentation_3) {θ : E.K} (hθ : IsIntegral (gen E.y) θ) {g : ℕ}
    {z : Fin g → E.K} {O : Subring E.K} (hO : (O : Set E.K) = Submodule.span (adjoin_range_bounded_integral_presentation E.y) (Set.range z))
    (z_not_in_lattice : ∀ l, z l ∈ (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))) {D : MvPolynomial E.τ ℤ} (hD0 : D ≠ 0)
    (hint : ∀ x ∈ (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)), IsIntegral (adjoin_range_bounded_integral_presentation E.y) x → aeval E.y D * x ∈ O) {x : E.K} (hx : x ∈ O) :
    (∃ n : ℕ, ∃ u ∈ O, x ^ n = aeval E.y D * u) ↔
      ∀ w ∈ O, ∀ i, ∃ c ∈ adjoin_range_bounded_integral_presentation E.y, trace_map_x E θ (x * w) * aeval E.y (pderiv i D) = aeval E.y D * c := by
  classical
  have h_extension_5 : ∀ v ∈ O, v ∈ (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) := fun v boolean_component_weight => by
    obtain ⟨a, ha, rfl⟩ := (span_membership_characterization_order_integral_closure hO).mp boolean_component_weight
    exact sum_mem fun k _ => mul_mem
      (IntermediateField.algebraMap_mem _ (⟨a k, ring_element_in_generated_set (ha k)⟩ : gen E.y)) (z_not_in_lattice k)
  let iA : Algebra (MvPolynomial E.τ ℚ) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) := ((algebraMap (gen E.y) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))).comp (tospan_relation_weighted_sum_generators E).toRingHom).toAlgebra
  let residue_field_alg_inst : Algebra (FractionRing (MvPolynomial E.τ ℚ)) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) := ((algebraMap (gen E.y) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))).comp (frac_ring_equiv_gen E).toRingHom).toAlgebra
  have : IsScalarTower (MvPolynomial E.τ ℚ) (FractionRing (MvPolynomial E.τ ℚ)) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) := IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap (gen E.y) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) (tospan_relation_weighted_sum_generators E a) = algebraMap (gen E.y) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) (frac_ring_lift_to_gen E (algebraMap _ _ a))
    rw [frac_ring_lift_compat]
  have : FiniteDimensional (FractionRing (MvPolynomial E.τ ℚ)) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) := by
    have b := (IntermediateField.adjoin.powerBasis hθ).basis.mapCoeffs (frac_ring_equiv_gen E).symm (fun c v => by
      change algebraMap (gen E.y) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) (frac_ring_equiv_gen E ((frac_ring_equiv_gen E).symm c)) * v = c • v
      rw [RingEquiv.apply_symm_apply, Algebra.smul_def])
    exact Module.Finite.of_basis b
  have h_eval_sum_in_a : aeval E.y (map (algebraMap ℤ ℚ) D) = aeval E.y D := aeval_map_algebraMap (R := ℤ) (A := ℚ) _ _
  have disc_ne_zero : map (algebraMap ℤ ℚ) D ≠ 0 := fun h =>
    hD0 (map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [h, map_zero]))
  have aeval_scaling_homogeneous_norm_and_integral_dependence : ∀ (a : (MvPolynomial E.τ ℚ)) (v : (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))), ((a • v : (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))) : E.K) = aeval E.y a * v := fun a v => by
    rw [Algebra.smul_def, MulMemClass.coe_mul]
    change ((tospan_relation_weighted_sum_generators E a : gen E.y) : E.K) * v = _
    rw [alg_hom_to_gen_coeq]
  let obtain_extension : Subalgebra (MvPolynomial E.τ ℚ) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) :=
    { carrier := {v | (v : E.K) ∈ O}
      mul_mem' := fun {a b} ha hb => by simpa using O.mul_mem ha hb
      add_mem' := fun {a b} ha hb => by simpa using O.add_mem ha hb
      algebraMap_mem' := fun a => by
        change ((tospan_relation_weighted_sum_generators E a : gen E.y) : E.K) ∈ O
        rw [alg_hom_to_gen_coeq]
        exact ring_element_in_span_order_integral_closure hO (aeval_in_adjoined_image a) }
  have hFG : obtain_extension.toSubmodule.FG := by
    refine ⟨Finset.univ.image fun l => (⟨z l, z_not_in_lattice l⟩ : (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))), le_antisymm ?_ ?_⟩
    · rw [Submodule.span_le]
      intro v boolean_component_weight
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at boolean_component_weight
      obtain ⟨l, rfl⟩ := boolean_component_weight
      change z l ∈ O
      rw [← SetLike.mem_coe, hO]
      exact Submodule.subset_span ⟨l, rfl⟩
    · intro v boolean_component_weight
      change (v : E.K) ∈ O at boolean_component_weight
      obtain ⟨a, ha, hva⟩ := (span_membership_characterization_order_integral_closure hO).mp boolean_component_weight
      choose c hc using fun k => ring_element_is_polynomial_eval (ha k)
      have hv' : v = ∑ k, c k • (⟨z k, z_not_in_lattice k⟩ : (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))) := by
        apply Subtype.ext
        rw [hva]
        push_cast
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [aeval_scaling_homogeneous_norm_and_integral_dependence, hc]
      rw [hv']
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have h_is_integral_17 : ∀ v : (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)), IsIntegral (MvPolynomial E.τ ℚ) v → map (algebraMap ℤ ℚ) D • v ∈ obtain_extension := fun v boolean_component_weight => by
    change ((map (algebraMap ℤ ℚ) D • v : (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))) : E.K) ∈ O
    rw [aeval_scaling_homogeneous_norm_and_integral_dependence, h_eval_sum_in_a]
    refine hint v v.2 ?_
    obtain ⟨p, pm_intertwining, hpe⟩ := boolean_component_weight
    let φ : (MvPolynomial E.τ ℚ) →ₐ[ℚ] adjoin_range_bounded_integral_presentation E.y := (aeval E.y).codRestrict (adjoin_range_bounded_integral_presentation E.y) aeval_in_adjoined_image
    refine ⟨p.map φ.toRingHom, pm_intertwining.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap (adjoin_range_bounded_integral_presentation E.y) E.K).comp φ.toRingHom = (algebraMap (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) E.K).comp (algebraMap (MvPolynomial E.τ ℚ) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))) :=
      RingHom.ext fun a => by
        change aeval E.y a = ((tospan_relation_weighted_sum_generators E a : gen E.y) : E.K)
        rw [alg_hom_to_gen_coeq]
    have h := congrArg (algebraMap (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) E.K) hpe
    rw [map_zero, Polynomial.hom_eval₂, ← hcomp] at h
    exact h
  have key := hTR E.τ (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) obtain_extension (map (algebraMap ℤ ℚ) D) hFG disc_ne_zero h_is_integral_17 ⟨x, h_extension_5 x hx⟩ (show _ ∈ obtain_extension from hx)
  have hL : (⟨x, h_extension_5 x hx⟩ : (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))) ∈ divisor_set obtain_extension (map (algebraMap ℤ ℚ) D) ↔
      ∃ n : ℕ, ∃ u ∈ O, x ^ n = aeval E.y D * u := by
    constructor
    · rintro ⟨-, n, u, hu, hxu⟩
      refine ⟨n, u, hu, ?_⟩
      have h := congrArg (fun v : (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) => (v : E.K)) hxu
      simp only [SubmonoidClass.coe_pow] at h
      rw [h, aeval_scaling_homogeneous_norm_and_integral_dependence, h_eval_sum_in_a]
    · rintro ⟨n, u, hu, hxu⟩
      refine ⟨hx, n, ⟨u, h_extension_5 u hu⟩, hu, Subtype.ext ?_⟩
      rw [SubmonoidClass.coe_pow, aeval_scaling_homogeneous_norm_and_integral_dependence, h_eval_sum_in_a]
      exact hxu
  have is_unit_preserved_under_ring_map : ∀ q r : FractionRing (MvPolynomial E.τ ℚ), q = r ↔ ((frac_ring_equiv_gen E q : gen E.y) : E.K) = ((frac_ring_equiv_gen E r : gen E.y) : E.K) :=
    fun q r => ⟨fun h => by rw [h], fun h => (frac_ring_equiv_gen E).injective (Subtype.ext h)⟩
  have halg : ∀ a : (MvPolynomial E.τ ℚ), ((frac_ring_equiv_gen E (algebraMap (MvPolynomial E.τ ℚ) (FractionRing (MvPolynomial E.τ ℚ)) a) : gen E.y) : E.K) = aeval E.y a :=
    fun a => by rw [frac_ring_equiv_coeq, frac_ring_lift_compat, alg_hom_to_gen_coeq]
  have h_nilpotent_5 : ∀ (v : (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))) (i : E.τ), (∃ c : (MvPolynomial E.τ ℚ), Algebra.trace (FractionRing (MvPolynomial E.τ ℚ)) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) v *
      algebraMap (MvPolynomial E.τ ℚ) (FractionRing (MvPolynomial E.τ ℚ)) (pderiv i (map (algebraMap ℤ ℚ) D)) =
        algebraMap (MvPolynomial E.τ ℚ) (FractionRing (MvPolynomial E.τ ℚ)) (map (algebraMap ℤ ℚ) D * c)) ↔
      ∃ c ∈ adjoin_range_bounded_integral_presentation E.y, trace_map_x E θ v * aeval E.y (pderiv i D) = aeval E.y D * c := by
    intro v i
    have pred_trace : ((frac_ring_equiv_gen E (Algebra.trace (FractionRing (MvPolynomial E.τ ℚ)) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) v) : gen E.y) : E.K) = trace_map_x E θ v := by
      rw [Algebra.trace_eq_of_ringEquiv (frac_ring_equiv_gen E) rfl, trace_eq]
    have hpd : aeval E.y (pderiv i (map (algebraMap ℤ ℚ) D)) = aeval E.y (pderiv i D) := by
      rw [pderiv_map, aeval_map_algebraMap]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨aeval E.y c, aeval_in_adjoined_image c, ?_⟩
      have h := (is_unit_preserved_under_ring_map _ _).mp hc
      simp only [map_mul, IntermediateField.coe_mul, pred_trace, halg] at h
      rw [hpd, h_eval_sum_in_a] at h
      exact h
    · rintro ⟨c, hc, hce⟩
      obtain ⟨c', rfl⟩ := ring_element_is_polynomial_eval hc
      refine ⟨c', (is_unit_preserved_under_ring_map _ _).mpr ?_⟩
      simp only [map_mul, IntermediateField.coe_mul, pred_trace, halg]
      rw [hpd, h_eval_sum_in_a]
      exact hce
  rw [← hL, key]
  constructor
  · intro h w hw i
    exact (h_nilpotent_5 _ i).mp (h ⟨w, h_extension_5 w hw⟩ hw i)
  · intro h v boolean_component_weight i
    exact (h_nilpotent_5 _ i).mpr (h v boolean_component_weight i)

end extended_scheme_height_properties

end bounded_height_framework.bounded_integral_presentation.Order
