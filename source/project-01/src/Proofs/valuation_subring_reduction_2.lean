module

public import Proofs.valuation_automorphism_quotient
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main.valuation_subring_reduction
open Polynomial
open scoped NNReal

variable {N : Type*} [Field N] (w : Valuation N ℝ≥0)

abbrev short_element_data := IsLocalRing.ResidueField ↥w.valuationSubring

def reduce (x : N) : short_element_data w :=
  if h : w x ≤ 1 then IsLocalRing.residue _ ⟨x, (w.mem_valuationSubring_iff x).2 h⟩ else 0

variable {w}

theorem reduce_add_valuation_subring_reduction {x y : N} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    reduce w (x + y) = reduce w x + reduce w y := by
  unfold reduce
  rw [dite_eq_left (w.map_add_le hx hy), dite_eq_left hx, dite_eq_left hy, ← map_add]
  rfl

theorem box_mul_degree_sum {x y : N} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    reduce w (x * y) = reduce w x * reduce w y := by
  have hxy : w (x * y) ≤ 1 := by rw [map_mul]; exact mul_le_one' hx hy
  unfold reduce
  rw [dite_eq_left hxy, dite_eq_left hx, dite_eq_left hy, ← map_mul]
  rfl

theorem reduce_preserves_one : reduce w (1 : N) = 1 := by
  unfold reduce
  rw [dite_eq_left (by simp), ← map_one (IsLocalRing.residue w.valuationSubring)]
  rfl

theorem reduce_finset_sum_valuation_subring_reduction {ι : Type*} (s : Finset ι) (f : ι → N) (h : ∀ i ∈ s, w (f i) ≤ 1) :
    reduce w (∑ i ∈ s, f i) = ∑ i ∈ s, reduce w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    unfold reduce
    rw [Finset.sum_empty, Finset.sum_empty, dite_eq_left (by simp)]
    exact map_zero (IsLocalRing.residue w.valuationSubring)
  | insert a s map_4 ih =>
    have hs : ∀ i ∈ s, w (f i) ≤ 1 := fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert map_4, Finset.sum_insert map_4,
      reduce_add_valuation_subring_reduction (h a (Finset.mem_insert_self a s)) (w.map_sum_le hs), ih hs]

theorem reduce_eq_zero_iff_lt_one {x : N} (hx : w x ≤ 1) : reduce w x = 0 ↔ w x < 1 := by
  unfold reduce
  rw [dite_eq_left hx, IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]

private theorem reduce_sub_valuation_subring_reduction {x y : N} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    reduce w (x - y) = reduce w x - reduce w y := by
  rw [eq_sub_iff_add_eq, ← reduce_add_valuation_subring_reduction (w.map_sub_le hx hy) hy, sub_add_cancel]

theorem reduce_eq_iff_lt_one {x y : N} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    reduce w x = reduce w y ↔ w (x - y) < 1 := by
  rw [← sub_eq_zero, ← reduce_sub_valuation_subring_reduction hx hy, reduce_eq_zero_iff_lt_one (w.map_sub_le hx hy)]

variable {E : Type*} [Field E] [Algebra E N]

variable (E w) in
private def submonoid_valuation_fixed : Submonoid N where
  carrier := {x | w x ≤ 1 ∧ ∀ ι ∈ valuation_trivial_on_small_subgroup E w, ι x = x}
  one_mem' := ⟨by simp, fun ι _ => map_one ι⟩
  mul_mem' {x y} hx hy := by
    refine ⟨?_, fun ι hι => ?_⟩
    · rw [map_mul]; exact mul_le_one' hx.1 hy.1
    · rw [map_mul, hx.2 ι hι, hy.2 ι hι]

private def reduce_map_hom (q : quotient_automorphism_group E w) : submonoid_valuation_fixed (E := E) (w := w) →* short_element_data w where
  toFun x := reduce w (representative_of_quotient_class E w q x)
  map_one' := by simp only [OneMemClass.coe_one, map_one]; exact reduce_preserves_one
  map_mul' x y := by
    simp only [Submonoid.coe_mul, map_mul]
    rw [box_mul_degree_sum] <;> rw [representative_in_preserving_subgroup q]
    exacts [x.2.1, y.2.1]

variable [FiniteDimensional E N]

private theorem reduce_map_injective :
    Function.Injective (reduce_map_hom (E := E) (w := w)) := by
  intro q q' h_eq_q
  set σ := representative_of_quotient_class E w q
  set σ' := representative_of_quotient_class E w q'
  have hσ : σ ∈ graded_decompose_map E w := representative_in_preserving_subgroup q
  have hσ' : σ' ∈ graded_decompose_map E w := representative_in_preserving_subgroup q'
  have hτ : σ⁻¹ * σ' ∈ valuation_trivial_on_small_subgroup E w := by
    refine galois_membership_criterion (mul_mem (inv_mem hσ) hσ') fun x hx hxI => ?_
    have h_main_bound_3 : reduce w (σ x) = reduce w (σ' x) :=
      DFunLike.congr_fun h_eq_q ⟨x, hx, hxI⟩
    rw [reduce_eq_iff_lt_one (by rw [hσ]; exact hx) (by rw [hσ']; exact hx)] at h_main_bound_3
    have hx' : x = σ⁻¹ (σ x) := (AlgEquiv.symm_apply_apply σ x).symm
    calc w ((σ⁻¹ * σ') x - x) = w (σ⁻¹ (σ' x - σ x)) := by
          congr 1
          rw [map_sub σ⁻¹, AlgEquiv.mul_apply, ← hx']
      _ = w (σ x - σ' x) := by rw [inv_mem hσ, Valuation.map_sub_swap]
      _ < 1 := h_main_bound_3
  rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q', QuotientGroup.eq,
    Subgroup.mem_subgroupOf]
  exact hτ


theorem exists_nonvanishing_sum (t : quotient_automorphism_group E w → short_element_data w) (ht : t ≠ 0) :
    ∃ x, w x ≤ 1 ∧ (∀ ι ∈ valuation_trivial_on_small_subgroup E w, ι x = x) ∧
      ∑ q, t q * reduce w (representative_of_quotient_class E w q x) ≠ 0 := by
  by_contra kernel_nonzero
  push Not at kernel_nonzero
  have hind := (linearIndependent_monoidHom (submonoid_valuation_fixed (E := E) (w := w)) (short_element_data w)).comp _
    reduce_map_injective
  refine ht (funext fun q => Fintype.linearIndependent_iff.1 hind t (funext fun x => ?_) q)
  simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  exact kernel_nonzero x.1 x.2.1 x.2.2

theorem exists_fixed_point_same_weight {y : N} (hy : ∀ ι ∈ valuation_trivial_on_small_subgroup E w, ι y = y) :
    ∃ z, (∀ ρ ∈ graded_decompose_map E w, ρ z = z) ∧ w z = w y := by
  rcases eq_or_ne y 0 with rfl | hy0
  · exact ⟨0, fun ρ _ => map_zero ρ, rfl⟩
  have hwy : w y ≠ 0 := (Valuation.ne_zero_iff w).2 hy0
  have complex_sign_to_zmod2 : ∀ q, w (representative_of_quotient_class E w q y / y) = 1 := fun q => by
    rw [map_div₀, representative_in_preserving_subgroup q, div_self hwy]
  set t : quotient_automorphism_group E w → short_element_data w := fun q => reduce w (representative_of_quotient_class E w q y / y)
  have ht : t ≠ 0 := fun h => by
    have h1 := congr_fun h (QuotientGroup.mk 1)
    simp only [t, Pi.zero_apply] at h1
    rw [reduce_eq_zero_iff_lt_one (complex_sign_to_zmod2 _).le, complex_sign_to_zmod2 _] at h1
    exact lt_irrefl _ h1
  obtain ⟨x, hx, hxI, hsum⟩ := exists_nonvanishing_sum t ht
  have hyx : ∀ ι ∈ valuation_trivial_on_small_subgroup E w, ι (y * x) = y * x := fun ι hι => by
    rw [map_mul, hy ι hι, hxI ι hι]
  refine ⟨trace E w (y * x), fun ρ hρ => trace_fixed_by_galois hyx hρ, ?_⟩
  have log_height_bound_2 : ∀ q ∈ (Finset.univ : Finset (quotient_automorphism_group E w)),
      w (representative_of_quotient_class E w q y / y * representative_of_quotient_class E w q x) ≤ 1 := fun q _ => by
    rw [map_mul, complex_sign_to_zmod2 q, one_mul, representative_in_preserving_subgroup q]; exact hx
  have log_height_division_bound : trace E w (y * x) / y = ∑ q, representative_of_quotient_class E w q y / y * representative_of_quotient_class E w q x := by
    simp only [trace, map_mul, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  have hle : w (trace E w (y * x) / y) ≤ 1 := by rw [log_height_division_bound]; exact w.map_sum_le log_height_bound_2
  have h_main_bound_3 : reduce w (trace E w (y * x) / y) ≠ 0 := by
    rw [log_height_division_bound, reduce_finset_sum_valuation_subring_reduction _ _ log_height_bound_2]
    refine fun h => hsum ?_
    rw [← h]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [box_mul_degree_sum (complex_sign_to_zmod2 q).le (by rw [representative_in_preserving_subgroup q]; exact hx)]
  have house_one_le_one_house_function_and_theta_polynomials : w (trace E w (y * x) / y) = 1 :=
    le_antisymm hle (not_lt.1 fun h => h_main_bound_3 ((reduce_eq_zero_iff_lt_one hle).2 h))
  rwa [map_div₀, div_eq_one_iff_eq hwy] at house_one_le_one_house_function_and_theta_polynomials

theorem partial_fixed_point_bound {c : N} (h_is_integral_29 : ∀ ι ∈ valuation_trivial_on_small_subgroup E w, ι c = c)
    (h_entropy_bound_8 : ∀ ρ ∈ graded_decompose_map E w, w (ρ c - c) < 1) :
    ∃ z, (∀ ρ ∈ graded_decompose_map E w, ρ z = z) ∧ w (z - c) < 1 := by
  have ht : (fun _ => 1 : quotient_automorphism_group E w → short_element_data w) ≠ 0 := fun h => by
    simpa using congr_fun h (QuotientGroup.mk 1)
  obtain ⟨u, hu, h_u, hsum⟩ := exists_nonvanishing_sum _ ht
  have log_height_bound_2 : ∀ q ∈ (Finset.univ : Finset (quotient_automorphism_group E w)), w (representative_of_quotient_class E w q u) ≤ 1 :=
    fun q _ => by rw [representative_in_preserving_subgroup q]; exact hu
  have hle : w (trace E w u) ≤ 1 := w.map_sum_le log_height_bound_2
  have h_main_bound_3 : reduce w (trace E w u) ≠ 0 := by
    rw [trace, reduce_finset_sum_valuation_subring_reduction _ _ log_height_bound_2]
    simpa only [one_mul] using hsum
  have house_one_le_one_house_function_and_theta_polynomials : w (trace E w u) = 1 :=
    le_antisymm hle (not_lt.1 fun h => h_main_bound_3 ((reduce_eq_zero_iff_lt_one hle).2 h))
  have hT : trace E w u ≠ 0 := (Valuation.ne_zero_iff w).1 (by rw [house_one_le_one_house_function_and_theta_polynomials]; exact one_ne_zero)
  have hcu : ∀ ι ∈ valuation_trivial_on_small_subgroup E w, ι (c * u) = c * u := fun ι hι => by
    rw [map_mul, h_is_integral_29 ι hι, h_u ι hι]
  refine ⟨trace E w (c * u) / trace E w u, fun ρ hρ => ?_, ?_⟩
  · rw [map_div₀, trace_fixed_by_galois hcu hρ, trace_fixed_by_galois h_u hρ]
  have hdiff : trace E w (c * u) / trace E w u - c =
      (∑ q, (representative_of_quotient_class E w q c - c) * representative_of_quotient_class E w q u) / trace E w u := by
    have hsum' : ∑ q, (representative_of_quotient_class E w q c - c) * representative_of_quotient_class E w q u =
        trace E w (c * u) - c * trace E w u := by
      simp only [trace, map_mul, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [hsum', sub_div, mul_div_assoc, div_self hT, mul_one]
  rw [hdiff, map_div₀, house_one_le_one_house_function_and_theta_polynomials, div_one]
  refine w.map_sum_lt one_ne_zero fun q _ => ?_
  rw [map_mul]
  exact (mul_le_of_le_one_right' (by rw [representative_in_preserving_subgroup q]; exact hu)).trans_lt
    (h_entropy_bound_8 _ (representative_in_preserving_subgroup q))

end bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main.valuation_subring_reduction
