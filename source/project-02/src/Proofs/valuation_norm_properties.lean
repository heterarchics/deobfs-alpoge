import Proofs.valuation_subring_finset
import Proofs.valuation_ring_hom_props_3
import Proofs.frame_derivative_root

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.integral_element_structure

open Module reduced_basis_valuation IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

section Norm

variable {Ω Y : Type} [Field Ω] [AddCommGroup Y] [Module Ω Y] {b : Valuation Ω ℝ≥0} {ν : Y → ℝ≥0}
  {U : Submodule Ω Y}

theorem nu_vanishes_at_zero (h : has_orthogonal_basis b ν U) : ν 0 = 0 := let ⟨_, _, _, h⟩ := h; h.witt_map_zero

theorem nu_is_homogeneous (h : has_orthogonal_basis b ν U) (c : Ω) {φ : Y} (hφ : φ ∈ U) : ν (c • φ) = b c * ν φ := by
  obtain ⟨_, e, rfl, h⟩ := h
  exact h.smul c hφ

theorem nu_subadditive_on_bound (h : has_orthogonal_basis b ν U) {φ ψ : Y} (hφ : φ ∈ U) (hψ : ψ ∈ U) {r : ℝ≥0} (h1 : ν φ ≤ r) (h2 : ν ψ ≤ r) :
    ν (φ + ψ) ≤ r := by
  obtain ⟨_, e, rfl, h⟩ := h
  exact (h.c_plus_8_le_C hφ hψ).trans (sup_le h1 h2)

theorem norm_sum_le_bound (h : has_orthogonal_basis b ν U) {ι : Type} (s : Finset ι) {φ : ι → Y} {r : ℝ≥0} (hφ : ∀ i ∈ s, φ i ∈ U ∧ ν (φ i) ≤ r) :
    ν (∑ i ∈ s, φ i) ≤ r :=
  (Finset.sum_induction φ (fun z => z ∈ U ∧ ν z ≤ r) (fun _ _ a c => ⟨add_mem a.1 c.1, nu_subadditive_on_bound h a.1 c.1 a.2 c.2⟩)
    ⟨zero_mem _, by simp [nu_vanishes_at_zero h]⟩ hφ).2

theorem exists_nonzero_elem_with_given_valuation (h : has_orthogonal_basis b ν U) {φ : Y} (hφ : φ ∈ U) (h0 : φ ≠ 0) : ∃ c : Ω, c ≠ 0 ∧ b c = ν φ := by
  obtain ⟨r, e, rfl, h⟩ := h
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hφ
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra hn
    push Not at hn
    exact h0 (by simp [hn])
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i, Finset.mem_univ i⟩ fun i => b (a i)
  refine ⟨a j, fun e0 => hi ?_, by rw [h, hj]⟩
  have := Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ i)
  rw [hj, e0] at this
  simpa using this

theorem seminorm_map_le_original {Y' : Type} [AddCommGroup Y'] [Module Ω Y'] (f : Y →ₗ[Ω] Y') {φ : Y} (hφ : φ ∈ U) :
    derivation_quotient_rule_derivation_quotient_extension ν f U (f φ) ≤ ν φ :=
  csInf_le' ⟨φ, hφ, rfl, rfl⟩

end Norm

variable {L Ω K W σ : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] [AddCommGroup W] [Module K W]

theorem monomial_order_lt_single.order_relation_irreflexive (o : monomial_order_type σ) (i : σ) : ¬monomial_order_lt_single o i i := lt_irrefl _

theorem monomial_order_lt_single.trans {o : monomial_order_type σ} {i j k : σ} (h : monomial_order_lt_single o i j) (h' : monomial_order_lt_single o j k) : monomial_order_lt_single o i k := lt_trans h h'

theorem monomial_order_lt_single.sum_phi (o : monomial_order_type σ) {i j : σ} (h : i ≠ j) : monomial_order_lt_single o i j ∨ monomial_order_lt_single o j i :=
  lt_or_gt_of_ne fun e => h (Finsupp.single_left_injective one_ne_zero (o.toSyn.injective e))

theorem basis_construction_alg_closed [IsAlgClosed K] [Fintype σ] (o : monomial_order_type σ) (e : Basis σ K W) (S : σ → Finset K) (h : ∀ i, finset_nontrivial (S i)) :
    chain_of_boxes L Ω o (Finset.univ.biUnion fun i => (S i).image (· • e i)) e fun i => norm_of_finset K (S i) := fun i => by
  have k : ∀ z ∈ Submodule.span K (e '' {j | monomial_order_lt_single o j i}), e.coord i z = 0 := fun z hz => by
    have := (e.mem_span_image).mp hz
    by_contra hn
    exact monomial_order_lt_single.order_relation_irreflexive o i (this (Finsupp.mem_support_iff.mpr hn))
  refine ⟨fun hi => by simpa using k _ hi, fun V _ a => ⟨fun ⟨z, hz, hm⟩ => ?_, fun ha => ⟨0, zero_mem _, ?_⟩⟩⟩
  · have := valuation_coefficient_bound_valuation_module_main_theorems (γ' := weight_function_sieve_bilinear_intersection_axioms (norm_of_finset K (S i)) V) ?_ (mem_sub_map (e.coord i) hm)
    · rw [map_add, k z hz] at this
      simpa using this
    · rintro _ ⟨g, hg, rfl⟩
      obtain ⟨j, s, hs, rfl⟩ : ∃ j, ∃ s ∈ S j, s • e j = g := by simpa using hg
      by_cases hj : j = i
      · subst hj; simpa using valuation_of_element_le_integral_closure (h j) V hs
      · simp [hj]
  · obtain ⟨s, hs, e_image_finset⟩ := valuation_of_integral_closure_attained (K := K) (h i) V
    have es' : V.valuation s = weight_function_sieve_bilinear_intersection_axioms (norm_of_finset K (S i)) V := e_image_finset
    have s0 : s ≠ 0 := fun e0 => divisor_valuation_ne_zero _ V (by rw [← es', e0, map_zero])
    have : a • e i + 0 = (a / s) • s • e i := by rw [smul_smul, div_mul_cancel₀ _ s0, add_zero]
    rw [this]
    refine scaled_element_in_module_chart (by simpa using ⟨i, s, hs, rfl⟩) ?_
    rwa [map_div₀, es', div_le_one₀ (divisor_valuation_pos _ V)]

end bounded_height_framework.scheme_height_bounds.integral_element_structure
