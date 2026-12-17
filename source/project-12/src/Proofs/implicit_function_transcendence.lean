module
public import Proofs.field_extension_transfer

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.Field
open MvPolynomial Module

namespace field_jacobian_from_base

theorem derivation_chain_rule_derivation_wronskian_growth {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] [CharZero K]
    (D : Derivation ℚ K K) (x : ι → K) (p : MvPolynomial ι ℤ) :
    D (aeval x p) = ∑ l, aeval x (pderiv l p) * D (x l) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, pderiv_X, map_add, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum, Pi.single_apply]
    simp [mul_comm, mul_left_comm]

theorem implicit_function_derivative_vanishing_implicit_function_transcendence {σ ν K : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field K]
    [CharZero K] {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → K} (hρ : ∀ i, aeval x (ρ i) = 0)
    (D : Derivation ℚ K K) (i : ν) : ∑ l, D (x l) * aeval x (pderiv l (ρ i)) = 0 := by
  have h := derivation_chain_rule_derivation_wronskian_growth D x (ρ i)
  rw [hρ i, map_zero] at h
  simpa only [mul_comm] using h.symm

theorem implicit_function_derivative_zero {σ ν K : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field K]
    [CharZero K] {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → K} (hρ : ∀ i, aeval x (ρ i) = 0)
    (det_bound_divisibility : (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0) (D : Derivation ℚ K K)
    (hD : ∀ t, D (x (.inl t)) = 0) (j : ν) : D (x (.inr j)) = 0 := by
  have boolean_component_weight : (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).mulVec (fun j => D (x (.inr j))) = 0 := by
    funext i
    have h := implicit_function_derivative_vanishing_implicit_function_transcendence hρ D i
    rw [Fintype.sum_sum_type] at h
    simp only [hD, zero_mul, Finset.sum_const_zero, zero_add] at h
    simpa [Matrix.mulVec, dotProduct, mul_comm] using h
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero det_bound_divisibility boolean_component_weight) j

theorem transcendence_basis_bottom_intermediate_field {K ι : Type} [Field K] [CharZero K] {v : ι → K}
    (boolean_component_weight : IsTranscendenceBasis ℚ v) : IsTranscendenceBasis (⊥ : IntermediateField ℚ K) v :=
  (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ K)).mp boolean_component_weight

theorem transcendence_basis_from_jacobian_condition_implicit_function_transcendence (h_dual_derivations : dual_derivations_exist_diophantine_approximation_framework_2) {σ ν K : Type} [Fintype σ] [DecidableEq σ] [Fintype ν]
    [DecidableEq ν] [Field K] [CharZero K] {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → K} (hgen : gen x = ⊤)
    (hρ : ∀ i, aeval x (ρ i) = 0) (det_bound_divisibility : (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0)
    (hind : AlgebraicIndependent ℚ (x ∘ .inl)) : IsTranscendenceBasis ℚ (x ∘ .inl) := by
  have halg : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range x)) K := by
    refine IntermediateField.isAlgebraic_adjoin_iff_top.mp ⟨fun z => ?_⟩
    have hz : z ∈ IntermediateField.adjoin ℚ (Set.range x) := by
      rw [show IntermediateField.adjoin ℚ (Set.range x) = ⊤ from hgen]
      exact IntermediateField.mem_top
    exact isAlgebraic_algebraMap (⟨z, hz⟩ : IntermediateField.adjoin ℚ (Set.range x))
  obtain ⟨u, transcendence_basis_implies_intermediate_field_generation, hut, hu⟩ := exists_isTranscendenceBasis_between (R := ℚ) (Set.range (x ∘ .inl))
    (Set.range x) (Set.range_comp_subset_range _ _) hind.to_subtype_range
  have : Fintype u := ((Set.finite_range x).subset hut).fintype
  let e := (Fintype.equivFin u).symm
  obtain ⟨D, -, h_d_in_adjoin⟩ := h_dual_derivations K ⊥ _ _ (transcendence_basis_bottom_intermediate_field (hu.comp_equiv e))
  have hus : u ⊆ Set.range (x ∘ .inl) := by
    intro z hz
    by_contra hzs
    set i := e.symm ⟨z, hz⟩
    have h0 : ∀ t, D i (x (.inl t)) = 0 := by
      intro t
      have hm : x (.inl t) ∈ u := transcendence_basis_implies_intermediate_field_generation ⟨t, rfl⟩
      have h := h_d_in_adjoin i (e.symm ⟨_, hm⟩)
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at h
      rw [h, ite_eq_right_iff]
      intro hij
      exact (hzs ⟨t, by simpa [i] using congrArg Subtype.val (e.symm.injective hij).symm⟩).elim
    obtain ⟨l, rfl⟩ := hut hz
    have hl : D i (x l) = 0 := by
      cases l with
      | inl t => exact h0 t
      | inr j => exact implicit_function_derivative_zero hρ det_bound_divisibility (D i) h0 j
    have h1 := h_d_in_adjoin i i
    simp only [Function.comp_apply, i, Equiv.apply_symm_apply, ite_true] at h1
    exact zero_ne_one (hl.symm.trans h1)
  have hb := hu.isAlgebraic
  rw [Subtype.range_coe, Set.Subset.antisymm hus transcendence_basis_implies_intermediate_field_generation] at hb
  exact isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr ⟨hind, hb⟩

end field_jacobian_from_base

open field_jacobian_from_base in
theorem field_module_instance_field_extension_transfer_2 : field_jacobian_from_base := by
  intro h_dual_derivations h_intro_10 σ ν K _ _ _ _ _ _ ρ x hgen hρ det_bound_divisibility hind
  have product_valuation_bound_relation_valuation_construction := transcendence_basis_bottom_intermediate_field (transcendence_basis_from_jacobian_condition_implicit_function_transcendence h_dual_derivations hgen hρ det_bound_divisibility hind)
  let e := (Fintype.equivFin σ).symm
  obtain ⟨D, -, h_d_in_adjoin⟩ := h_dual_derivations K ⊥ _ _ (product_valuation_bound_relation_valuation_construction.comp_equiv e)
  let φ : Derivation ℚ K K →ₗ[K] σ → K :=
    { toFun := fun d t => d (x (.inl t))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).mpr fun d hd => h_intro_10 K ⊥ K _ _ product_valuation_bound_relation_valuation_construction d ?_ fun t => congrFun hd t
    intro z hz
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.mp hz
    exact d.map_algebraMap q
  have hsurj : Function.Surjective φ := by
    intro f
    refine ⟨∑ t, f t • D (e.symm t), funext fun s => ?_⟩
    have h := fun t => h_d_in_adjoin (e.symm t) (e.symm s)
    simp only [Function.comp_apply, Equiv.apply_symm_apply, e.symm.injective.eq_iff] at h
    simp [φ, h]
  let b := Basis.ofEquivFun (LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩)
  have hb : ∀ s, φ (b s) = Pi.single s 1 := fun s => by
    simp only [b, Basis.coe_ofEquivFun]
    exact (LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩).apply_symm_apply _
  refine ⟨b, hρ, det_bound_divisibility, fun s t => ?_, fun s i => implicit_function_derivative_vanishing_implicit_function_transcendence hρ (b s) i⟩
  have h := congrFun (hb s) t
  simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply] at h
  simpa only [eq_comm] using h

end bounded_height_framework.V.algebraic_independence_bounding.Field
