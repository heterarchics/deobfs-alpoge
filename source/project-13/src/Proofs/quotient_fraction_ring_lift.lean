import Proofs.cramer_rule_extension

section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.algebraic_independence_transfer_2
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.height_bound_framework_2

namespace quotient_ring_hom_construction

theorem localization_lift_formula {R L E : Type*} [CommRing R] [CommRing L] [Field E] {M : Submonoid R}
    [Algebra R L]
    [IsLocalization M L] {f : R →+* E} (hf : ∀ s : M, IsUnit (f s)) (a : R) (s : M) :
    IsLocalization.lift hf (IsLocalization.mk' L a s) = f a / f s := by
  rw [IsLocalization.lift_mk', div_eq_mul_inv]
  congr 1
  simp [Units.val_inv_eq_inv_val, IsUnit.coe_liftRight]

variable {K F ι : Type} [Field K] [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F) (x : ι → F)
  (q : Ideal (MvPolynomial ι z.A))

def mvPolynomial_quotient_to_fraction_ring : MvPolynomial ι z.A →+* FractionRing (MvPolynomial ι z.A ⧸ q) :=
  (algebraMap _ _).comp (Ideal.Quotient.mk q)

theorem mvPolynomial_quotient_to_fraction_ring_ker (r : MvPolynomial ι z.A) : mvPolynomial_quotient_to_fraction_ring z q r = 0 ↔ r ∈ q := by
  simp [mvPolynomial_quotient_to_fraction_ring, Ideal.Quotient.eq_zero_iff_mem]

theorem subfield_closure_is_fraction_ring (hK : Subfield.closure (z.A : Set K) = ⊤) : IsFractionRing z.A K := by
  refine IsFractionRing.of_field z.A K fun k => ?_
  have hk : k ∈ Subfield.closure (z.A : Set K) := hK ▸ Subfield.mem_top k
  obtain ⟨a, ha, b, hb, rfl⟩ := Subfield.mem_closure_iff.mp hk
  rw [Subring.closure_eq] at ha hb
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩

variable {z q} in
theorem injectivity_of_composed_map {T : Finset ι}
    (hT : ∀ f : MvPolynomial T z.A, rename Subtype.val f ∈ q → f = 0) :
    Function.Injective ((mvPolynomial_quotient_to_fraction_ring z q).comp C) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have h := hT (C a) (by rw [rename_C]; exact (mvPolynomial_quotient_to_fraction_ring_ker z q _).mp ha)
  exact C_eq_zero.mp h

variable [q.IsPrime]

section Field

variable [IsFractionRing z.A K] (hC : Function.Injective ((mvPolynomial_quotient_to_fraction_ring z q).comp C))

def fraction_ring_lift_to_quotient : K →+* FractionRing (MvPolynomial ι z.A ⧸ q) := IsFractionRing.lift hC

theorem lift_agrees_with_quotient_map_on_constants (a : z.A) : fraction_ring_lift_to_quotient z q hC a = mvPolynomial_quotient_to_fraction_ring z q (C a) :=
  IsFractionRing.lift_algebraMap hC a

theorem eval2_composition_equals_quotient_map (r : MvPolynomial ι z.A) :
    eval₂ ((fraction_ring_lift_to_quotient z q hC).comp z.A.subtype) (fun i => mvPolynomial_quotient_to_fraction_ring z q (X i)) r = mvPolynomial_quotient_to_fraction_ring z q r := by
  rw [← coe_eval₂Hom]
  exact RingHom.congr_fun (ringHom_ext (fun a => by simp [lift_agrees_with_quotient_map_on_constants]) fun i => by simp) r

end Field

abbrev ideal_as_kernel_of_eval2 : Ideal (MvPolynomial ι z.A) := RingHom.ker (eval₂Hom z.φ x)

instance : (ideal_as_kernel_of_eval2 z x).IsPrime := RingHom.ker_isPrime _

variable {x q}

theorem unit_in_prime_compl (hq : q ≤ ideal_as_kernel_of_eval2 z x) (s : (ideal_as_kernel_of_eval2 z x).primeCompl) :
    IsUnit (mvPolynomial_quotient_to_fraction_ring z q s) :=
  isUnit_iff_ne_zero.mpr fun h => s.2 (hq ((mvPolynomial_quotient_to_fraction_ring_ker z q _).mp h))

variable (x) in
theorem eval2hom_is_unit (s : (ideal_as_kernel_of_eval2 z x).primeCompl) : IsUnit (eval₂Hom z.φ x s) :=
  isUnit_iff_ne_zero.mpr fun h => s.2 (RingHom.mem_ker.mpr h)

def localization_to_fraction_ring (hq : q ≤ ideal_as_kernel_of_eval2 z x) : Localization.AtPrime (ideal_as_kernel_of_eval2 z x) →+* FractionRing
    (MvPolynomial ι z.A ⧸ q) :=
  IsLocalization.lift (unit_in_prime_compl z hq)

variable (x) in
def localization_lift_to_F : Localization.AtPrime (ideal_as_kernel_of_eval2 z x) →+* F :=
  IsLocalization.lift (eval2hom_is_unit z x)

theorem kernel_inclusion (hq : q ≤ ideal_as_kernel_of_eval2 z x) : RingHom.ker (localization_to_fraction_ring z hq) ≤
    RingHom.ker (localization_lift_to_F z x) := by
  intro l hl
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (ideal_as_kernel_of_eval2 z x).primeCompl l
  rw [RingHom.mem_ker, localization_to_fraction_ring, localization_lift_formula, div_eq_zero_iff] at hl
  have ha : eval₂Hom z.φ x a = 0 := by
    rcases hl with h | h
    · exact RingHom.mem_ker.mp (hq ((mvPolynomial_quotient_to_fraction_ring_ker z q a).mp h))
    · exact absurd h (unit_in_prime_compl z hq s).ne_zero
  rw [RingHom.mem_ker, localization_lift_to_F, localization_lift_formula, ha, zero_div]

def quotient_ring_hom_construction_2 (hq : q ≤ ideal_as_kernel_of_eval2 z x) : valuation_data_diophantine_approximation_framework_2 (FractionRing (MvPolynomial ι z.A ⧸ q)) F where
  A := (localization_to_fraction_ring z hq).range
  φ := (Ideal.Quotient.lift _ (localization_lift_to_F z x) fun _ h =>
      RingHom.mem_ker.mp (kernel_inclusion z hq h)).comp
    (RingHom.quotientKerEquivRange (localization_to_fraction_ring z hq)).symm.toRingHom

theorem localization_element_in_range (hq : q ≤ ideal_as_kernel_of_eval2 z x) (l : Localization.AtPrime (ideal_as_kernel_of_eval2 z x)) :
    localization_to_fraction_ring z hq l ∈ (quotient_ring_hom_construction_2 z hq).A :=
  ⟨l, rfl⟩

theorem quotient_ring_hom_commutes_quotient_ring_hom_construction (hq : q ≤ ideal_as_kernel_of_eval2 z x) (l : Localization.AtPrime (ideal_as_kernel_of_eval2 z x)) :
    (quotient_ring_hom_construction_2 z hq).val (localization_to_fraction_ring z hq l) = localization_lift_to_F z x l := by
  simp only [valuation_data_diophantine_approximation_framework_2.val, localization_element_in_range z hq l, ↓reduceDIte]
  have h : (RingHom.quotientKerEquivRange (localization_to_fraction_ring z hq)).symm
      ⟨localization_to_fraction_ring z hq l, localization_element_in_range z hq l⟩ =
      Ideal.Quotient.mk _ l := by
    rw [RingEquiv.symm_apply_eq]
    rfl
  change Ideal.Quotient.lift _ (localization_lift_to_F z x)
      (fun _ h => RingHom.mem_ker.mp (kernel_inclusion z hq h))
    ((RingHom.quotientKerEquivRange (localization_to_fraction_ring z hq)).symm ⟨localization_to_fraction_ring z hq l, _⟩) = _
  rw [h]
  exact Ideal.Quotient.lift_mk _ _ _

theorem factor_satisfies_property (hq : q ≤ ideal_as_kernel_of_eval2 z x) : valuation_ring_closed_under_inverses (quotient_ring_hom_construction_2 z hq) := by
  rintro _ ⟨l, rfl⟩ boolean_component_weight
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (ideal_as_kernel_of_eval2 z x).primeCompl l
  rw [quotient_ring_hom_commutes_quotient_ring_hom_construction, localization_lift_to_F, localization_lift_formula, div_ne_zero_iff] at boolean_component_weight
  have ha : a ∈ (ideal_as_kernel_of_eval2 z x).primeCompl := fun h => boolean_component_weight.1 (RingHom.mem_ker.mp h)
  refine ⟨IsLocalization.mk' _ (s : MvPolynomial ι z.A) ⟨a, ha⟩, ?_⟩
  simp only [localization_to_fraction_ring, localization_lift_formula, inv_div]

end quotient_ring_hom_construction

open quotient_ring_hom_construction in
theorem main_result_34 : quotient_ring_hom_construction := by
  intro K F ι _ _ _ _ _ z T x q hq hK neg_j_tau_product hT
  have := hq
  have := subfield_closure_is_fraction_ring z hK
  have hC := injectivity_of_composed_map hT
  let _ : Algebra K (FractionRing (MvPolynomial ι z.A ⧸ q)) := (fraction_ring_lift_to_quotient z q hC).toAlgebra
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ r, eval₂ ((algebraMap K (FractionRing (MvPolynomial ι z.A ⧸ q))).comp z.A.subtype)
      (fun i => mvPolynomial_quotient_to_fraction_ring z q (X i)) r = mvPolynomial_quotient_to_fraction_ring z q r := eval2_composition_equals_quotient_map z q hC
  refine ⟨FractionRing (MvPolynomial ι z.A ⧸ q), inferInstance, (fraction_ring_lift_to_quotient z q hC).toAlgebra,
    fun i => mvPolynomial_quotient_to_fraction_ring z q (X i), quotient_ring_hom_construction_2 z neg_j_tau_product, factor_satisfies_property z neg_j_tau_product, fun f hf => ?_,
        fun i => ?_,
    fun r hr => by rw [homogeneous_form_eval_diophantine_approximation_main_2, mvPolynomial_quotient_to_fraction_ring_ker]; exact hr, ?_, ?_⟩
  · have e : algebraMap K _ f = localization_to_fraction_ring z neg_j_tau_product
        (algebraMap (MvPolynomial ι z.A) (Localization.AtPrime (ideal_as_kernel_of_eval2 z x)) (C ⟨f, hf⟩)) := by
      rw [localization_to_fraction_ring, IsLocalization.lift_eq]
      exact lift_agrees_with_quotient_map_on_constants z q hC ⟨f, hf⟩
    rw [e]
    refine ⟨localization_element_in_range z neg_j_tau_product _, ?_⟩
    rw [quotient_ring_hom_commutes_quotient_ring_hom_construction, localization_lift_to_F, IsLocalization.lift_eq]
    simp [valuation_data_diophantine_approximation_framework_2.val, hf]
  · have e : mvPolynomial_quotient_to_fraction_ring z q (X i) = localization_to_fraction_ring z neg_j_tau_product
        (algebraMap (MvPolynomial ι z.A) (Localization.AtPrime (ideal_as_kernel_of_eval2 z x)) (X i)) := by
      rw [localization_to_fraction_ring, IsLocalization.lift_eq]
    change mvPolynomial_quotient_to_fraction_ring z q (X i) ∈ (quotient_ring_hom_construction_2 z neg_j_tau_product).A ∧ (quotient_ring_hom_construction_2 z neg_j_tau_product).val (mvPolynomial_quotient_to_fraction_ring z q (X i)) = x i
    rw [e]
    refine ⟨localization_element_in_range z neg_j_tau_product _, ?_⟩
    rw [quotient_ring_hom_commutes_quotient_ring_hom_construction, localization_lift_to_F, IsLocalization.lift_eq]
    simp
  · have dense_subring_structure_construction : IsScalarTower z.A K (FractionRing (MvPolynomial ι z.A ⧸ q)) :=
      IsScalarTower.of_algebraMap_eq fun a => by
        rw [RingHom.algebraMap_toAlgebra, show algebraMap z.A K a = a from rfl, lift_agrees_with_quotient_map_on_constants,
          IsScalarTower.algebraMap_apply z.A (MvPolynomial ι z.A ⧸ q)]
        rfl
    have halg : algebraMap z.A (FractionRing (MvPolynomial ι z.A ⧸ q)) =
        (algebraMap K (FractionRing (MvPolynomial ι z.A ⧸ q))).comp z.A.subtype :=
      IsScalarTower.algebraMap_eq z.A K _
    have : Algebra.IsAlgebraic z.A K :=
      (IsFractionRing.comap_isAlgebraic_iff (A := z.A) (K := K) (C := K)).mpr inferInstance
    refine AlgebraicIndependent.extendScalars (R := z.A) K ?_
    rw [algebraicIndependent_iff]
    intro p hp
    refine hT p ((mvPolynomial_quotient_to_fraction_ring_ker z q _).mp ?_)
    rw [← hp, ← homogeneous_form_eval_diophantine_approximation_main_2, show (fun t : T => mvPolynomial_quotient_to_fraction_ring z q (X (t : ι))) =
        (fun i => mvPolynomial_quotient_to_fraction_ring z q (X i)) ∘ Subtype.val
      from rfl, ← aeval_rename, aeval_def, halg]
  · have hmem : ∀ r, mvPolynomial_quotient_to_fraction_ring z q r ∈ IntermediateField.adjoin K
        (Set.range fun i => mvPolynomial_quotient_to_fraction_ring z q (X i)) := by
      intro r
      rw [← homogeneous_form_eval_diophantine_approximation_main_2]
      induction r using MvPolynomial.induction_on with
      | C a => simp
      | add p p' h h' => rw [eval₂_add]; exact add_mem h h'
      | mul_X p i h =>
        rw [eval₂_mul, eval₂_X]
        exact mul_mem h (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
    rw [eq_top_iff]
    intro y _
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial ι z.A ⧸ q) y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact div_mem (hmem a) (hmem b)

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.algebraic_independence_transfer_2
