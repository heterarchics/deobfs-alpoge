module

public import Mathlib.FieldTheory.Fixed
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.Basic.NNReal.Basic

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main.valuation_subring_reduction
open Polynomial
open scoped NNReal

variable (E : Type*) {N : Type*} [Field E] [Field N] [Algebra E N] (w : Valuation N ℝ≥0)

private theorem alg_equiv_apply_inv_apply (σ : N ≃ₐ[E] N) (z : N) : σ (σ⁻¹ z) = z := by
  rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

private theorem alg_equiv_inv_apply_apply (σ : N ≃ₐ[E] N) (z : N) : σ⁻¹ (σ z) = z := by
  rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]

def graded_decompose_map : Subgroup (N ≃ₐ[E] N) where
  carrier := {τ | ∀ z, w (τ z) = w z}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    intro z
    rw [AlgEquiv.mul_apply, ha, hb]
  one_mem' := fun _ => rfl
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    intro z
    rw [← ha, alg_equiv_apply_inv_apply]

def valuation_trivial_on_small_subgroup : Subgroup (N ≃ₐ[E] N) where
  carrier := {τ | (∀ z, w (τ z) = w z) ∧ ∀ z, w z ≤ 1 → w (τ z - z) < 1}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    refine ⟨fun z => by rw [AlgEquiv.mul_apply, ha.1, hb.1], fun z hz => ?_⟩
    have hsum := w.map_add_lt (ha.2 (b z) ((hb.1 z).trans_le hz)) (hb.2 z hz)
    rwa [sub_add_sub_cancel] at hsum
  one_mem' := ⟨fun _ => rfl, fun _ _ => by simp⟩
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    refine ⟨fun z => by rw [← ha.1, alg_equiv_apply_inv_apply], fun z hz => ?_⟩
    rw [← ha.1 (a⁻¹ z - z), map_sub a, alg_equiv_apply_inv_apply, Valuation.map_sub_swap]
    exact ha.2 z hz

variable {E w}

theorem small_subgroup_le_preserving : valuation_trivial_on_small_subgroup E w ≤ graded_decompose_map E w := fun _ h => h.1

theorem conjugate_small_subgroup_stable {σ ι : N ≃ₐ[E] N} (hσ : σ ∈ graded_decompose_map E w) (hι : ι ∈ valuation_trivial_on_small_subgroup E w) :
    σ⁻¹ * ι * σ ∈ valuation_trivial_on_small_subgroup E w := by
  have hD : σ⁻¹ * ι * σ ∈ graded_decompose_map E w :=
    (graded_decompose_map E w).mul_mem ((graded_decompose_map E w).mul_mem ((graded_decompose_map E w).inv_mem hσ) (small_subgroup_le_preserving hι)) hσ
  have hinv : ∀ y, w (σ⁻¹ y) = w y := (graded_decompose_map E w).inv_mem hσ
  refine ⟨hD, fun z hz => ?_⟩
  calc w ((σ⁻¹ * ι * σ) z - z) = w (σ⁻¹ (ι (σ z) - σ z)) := by
        rw [map_sub σ⁻¹, alg_equiv_inv_apply_apply]; rfl
    _ = w (ι (σ z) - σ z) := hinv _
    _ < 1 := hι.2 _ ((hσ z).trans_le hz)

theorem fixed_point_preserved_by_valuation_automorphism {x : N} (hx : ∀ ι ∈ valuation_trivial_on_small_subgroup E w, ι x = x) {σ : N ≃ₐ[E] N}
    (hσ : σ ∈ graded_decompose_map E w) : ∀ ι ∈ valuation_trivial_on_small_subgroup E w, ι (σ x) = σ x := by
  intro ι hι
  calc ι (σ x) = σ ((σ⁻¹ * ι * σ) x) := by
        rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, alg_equiv_apply_inv_apply]
    _ = σ x := by rw [hx _ (conjugate_small_subgroup_stable hσ hι)]

variable (E w)

abbrev quotient_automorphism_group := ↥(graded_decompose_map E w) ⧸ (valuation_trivial_on_small_subgroup E w).subgroupOf (graded_decompose_map E w)

def representative_of_quotient_class (q : quotient_automorphism_group E w) : N ≃ₐ[E] N := (Quotient.out q : graded_decompose_map E w)

variable {E w}

theorem representative_in_preserving_subgroup (q : quotient_automorphism_group E w) : representative_of_quotient_class E w q ∈ graded_decompose_map E w := (Quotient.out q).2

theorem representative_agrees_on_fixed_points {σ : N ≃ₐ[E] N} (hσ : σ ∈ graded_decompose_map E w) {x : N}
    (hx : ∀ ι ∈ valuation_trivial_on_small_subgroup E w, ι x = x) : representative_of_quotient_class E w (QuotientGroup.mk ⟨σ, hσ⟩) x = σ x := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul ((valuation_trivial_on_small_subgroup E w).subgroupOf (graded_decompose_map E w))
    (⟨σ, hσ⟩ : graded_decompose_map E w)
  rw [representative_of_quotient_class, hh, Subgroup.coe_mul, AlgEquiv.mul_apply, hx _ (Subgroup.mem_subgroupOf.1 h.2)]

theorem equivariant_map_commutes_with_galois_action {ρ : N ≃ₐ[E] N} (hρ : ρ ∈ graded_decompose_map E w) (q : quotient_automorphism_group E w) {x : N}
    (hx : ∀ ι ∈ valuation_trivial_on_small_subgroup E w, ι x = x) :
    ρ (representative_of_quotient_class E w q x) = representative_of_quotient_class E w ((⟨ρ, hρ⟩ : graded_decompose_map E w) • q) x := by
  have key : ∀ g : graded_decompose_map E w, representative_of_quotient_class E w (QuotientGroup.mk g) x = (g : N ≃ₐ[E] N) x :=
    fun g => representative_agrees_on_fixed_points g.2 hx
  conv_rhs => rw [← QuotientGroup.out_eq' q, MulAction.Quotient.smul_mk, key]
  rfl

variable [FiniteDimensional E N]

theorem galois_membership_criterion {τ : N ≃ₐ[E] N} (hτ : τ ∈ graded_decompose_map E w)
    (h : ∀ x, w x ≤ 1 → (∀ ι ∈ valuation_trivial_on_small_subgroup E w, ι x = x) → w (τ x - x) < 1) : τ ∈ valuation_trivial_on_small_subgroup E w := by
  classical
  refine ⟨hτ, fun x hx => ?_⟩
  let root : valuation_trivial_on_small_subgroup E w → w.valuationSubring := fun ι =>
    ⟨(ι : N ≃ₐ[E] N) x, (w.mem_valuationSubring_iff _).2 ((ι.2.1 x).trans_le hx)⟩
  let P : N[X] := (∏ ι : valuation_trivial_on_small_subgroup E w, (X - C (root ι))).map w.valuationSubring.subtype
  have hP : P = ∏ ι : valuation_trivial_on_small_subgroup E w, (X - C ((ι : N ≃ₐ[E] N) x)) := by
    simp [P, root, Polynomial.map_prod]
  have hbound : ∀ k, w (P.coeff k) ≤ 1 := fun k => by
    rw [Polynomial.coeff_map]
    exact (w.mem_valuationSubring_iff _).1 (Subtype.prop _)
  have hfix : ∀ k, ∀ ι ∈ valuation_trivial_on_small_subgroup E w, ι (P.coeff k) = P.coeff k := by
    intro k ι hι
    have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : P.map (ι : N →+* N) = P := by
      rw [hP, Polynomial.map_prod]
      simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, RingHom.coe_coe]
      exact Fintype.prod_equiv (Equiv.mulLeft (⟨ι, hι⟩ : valuation_trivial_on_small_subgroup E w)) _ _ (fun _ => rfl)
    simpa [Polynomial.coeff_map] using congrArg (fun p => p.coeff k) map_commutes_homogeneous_component_linear_forms_and_integrality_conditions
  have house_zero_eq_zero_house_function_and_theta_polynomials : P.eval x = 0 := by
    rw [hP, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ 1) (by simp)
  have h_sum_elim : w (τ x) ≤ 1 := (hτ x).trans_le hx
  have h_map_ne_bot : (P.map (τ : N →+* N)).eval (τ x) = 0 := by
    rw [Polynomial.eval_map, show τ x = (τ : N →+* N) x from rfl, Polynomial.eval₂_at_apply,
      house_zero_eq_zero_house_function_and_theta_polynomials, map_zero]
  have h_j_bound_4 : w (P.eval (τ x)) < 1 := by
    have e1 := Polynomial.eval_eq_sum_range' (p := P) (n := P.natDegree + 1) (by omega) (τ x)
    have e2 := Polynomial.eval_eq_sum_range' (p := P.map (τ : N →+* N)) (n := P.natDegree + 1)
      (Nat.lt_succ_of_le Polynomial.natDegree_map_le) (τ x)
    have hdiff : P.eval (τ x) = ∑ i ∈ Finset.range (P.natDegree + 1),
        (P.coeff i - τ (P.coeff i)) * τ x ^ i := by
      calc P.eval (τ x) = P.eval (τ x) - (P.map (τ : N →+* N)).eval (τ x) := by
            rw [h_map_ne_bot, sub_zero]
        _ = _ := by
            rw [e1, e2, ← Finset.sum_sub_distrib]
            simp only [Polynomial.coeff_map, RingHom.coe_coe, sub_mul]
    rw [hdiff]
    refine w.map_sum_lt one_ne_zero fun i _ => ?_
    rw [map_mul, map_pow, Valuation.map_sub_swap]
    exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le h_sum_elim)).trans_lt
      (h _ (hbound i) (hfix i))
  have H_product_rule : P.eval (τ x) = ∏ ι : valuation_trivial_on_small_subgroup E w, (τ x - (ι : N ≃ₐ[E] N) x) := by
    rw [hP, Polynomial.eval_prod]
    simp
  obtain ⟨ι, hι⟩ : ∃ ι : valuation_trivial_on_small_subgroup E w, w (τ x - (ι : N ≃ₐ[E] N) x) < 1 := by
    by_contra cubic_diophantine_bound_for_helper_fn
    push Not at cubic_diophantine_bound_for_helper_fn
    rw [H_product_rule, map_prod] at h_j_bound_4
    exact (Finset.one_le_prod fun i _ => cubic_diophantine_bound_for_helper_fn i).not_gt h_j_bound_4
  have hsum := w.map_add_lt hι (ι.2.2 x hx)
  rwa [sub_add_sub_cancel] at hsum

instance : Fintype (quotient_automorphism_group E w) := Fintype.ofFinite _

variable (E w) in
def trace (x : N) : N := ∑ q : quotient_automorphism_group E w, representative_of_quotient_class E w q x

theorem trace_fixed_by_galois {x : N} (hx : ∀ ι ∈ valuation_trivial_on_small_subgroup E w, ι x = x) {ρ : N ≃ₐ[E] N}
    (hρ : ρ ∈ graded_decompose_map E w) : ρ (trace E w x) = trace E w x := by
  rw [trace, map_sum]
  simp_rw [equivariant_map_commutes_with_galois_action hρ _ hx]
  exact Fintype.sum_bijective _ (MulAction.bijective (⟨ρ, hρ⟩ : graded_decompose_map E w)) _ _ (fun _ => rfl)

end bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main.valuation_subring_reduction
