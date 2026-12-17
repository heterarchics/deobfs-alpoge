module
public import Proofs.frame_integrality_submodule

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {Φ : Type} {η : Frame F K}
  {k m n D : ℕ} {g : Fin m → K}

namespace Frame

omit [NumberField F] in
theorem frame_map_linear_in_sum (hg : ∀ a, η.is_integral_over_adjoin (η.triv k (g a))) {ι : Type*} [Fintype ι] {u : ι → K}
    (hu : ∀ b, η.is_integral_over_adjoin (η.triv k (u b))) (x : ι → F) (γ : Fin m → ℕ) (i : ℕ) :
    η.frame_coefficient_extraction_linear_recurrence_and_polynomial_bounds k g γ i (∑ b, x b • u b) = ∑ b, x b * η.frame_coefficient_extraction_linear_recurrence_and_polynomial_bounds k g γ i (u b) := by
  have hP : η.is_integral_over_adjoin (∏ a, η.triv k (g a) ^ γ a) := IsIntegral.prod _ fun a _ => IsIntegral.pow (hg a) _
  simp only [frame_coefficient_extraction_linear_recurrence_and_polynomial_bounds, map_sum, map_smul, Finset.sum_mul, smul_mul_assoc]
  rw [poly_map_finite_sum _ _ fun b _ => IsIntegral.mul (hu b) hP, finsetSum_coeff]
  simp only [coeff_smul, smul_eq_mul]

omit [NumberField F] in
theorem frame_map_vanishes_beyond_degree (hg : ∀ a, η.frame_condition_D D (η.triv k (g a))) {s : K}
    (hs : η.frame_condition_D D (η.triv k s)) {γ : Fin m → ℕ} (hγ : ∑ a, γ a < n) {i : ℕ} (hi : n * D < i) :
    η.frame_coefficient_extraction_linear_recurrence_and_polynomial_bounds k g γ i s = 0 := by
  have hb := (hs.mul (valuation_fintype_prod_pow hg γ)).poly_degree_bound_Frame
  refine coeff_eq_zero_of_natDegree_lt (hb.trans_lt (lt_of_le_of_lt ?_ hi))
  calc D + (∑ a, γ a) * D = (∑ a, γ a + 1) * D := by ring
    _ ≤ n * D := by gcongr; exact hγ

omit [NumberField F] in
theorem frame_coeff_expansion (hg : ∀ a, η.is_integral_over_adjoin (η.triv k (g a))) {s : K}
    (hs : η.is_integral_over_adjoin (η.triv k s)) (x : Fin m → F) (j i : ℕ) :
    ∃ γ : (Fin j → Fin m) → Fin m → ℕ, (∀ τ, ∑ a, γ τ a = j) ∧
      (η.trace_polynomial (η.triv k s * η.triv k (∑ a, x a • g a) ^ j)).coeff i =
        ∑ τ : Fin j → Fin m, (∏ r, x (τ r)) * η.frame_coefficient_extraction_linear_recurrence_and_polynomial_bounds k g (γ τ) i s := by
  refine ⟨fun τ a => (Finset.univ.filter fun r => τ r = a).card, fun τ => ?_, ?_⟩
  · rw [← Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  · simp only [map_sum, map_smul]
    rw [poly_map_power_expansion x hg hs j, finsetSum_coeff]
    simp only [coeff_smul, smul_eq_mul, frame_coefficient_extraction_linear_recurrence_and_polynomial_bounds]

theorem frame_spans_zero_criterion (hn : η.intermediate_bound ≤ n) (hg : ∀ a, η.frame_condition_D D (η.triv k (g a))) {s : K}
    (hs : s ∈ Submodule.span F (Set.range g))
    (h : ∀ γ : Fin m → ℕ, ∑ a, γ a < n → ∀ i ≤ n * D, η.frame_coefficient_extraction_linear_recurrence_and_polynomial_bounds k g γ i s = 0) : s = 0 := by
  have hb : η.frame_condition_D D (η.triv k s) := valuation_span_triv hg hs
  obtain ⟨x, hx⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hs
  refine η.triv_injective k ((is_integral_over_adjoin.vanishing_powers_implies_zero hb.1 fun j hj => ?_).trans (map_zero _).symm)
  ext i
  obtain ⟨γ, hγ, he⟩ := frame_coeff_expansion (fun a => (hg a).1) hb.1 x j i
  rw [hx] at he
  rw [pow_succ', he, coeff_zero]
  refine Finset.sum_eq_zero fun τ _ => ?_
  have hτ : ∑ a, γ τ a < n := by rw [hγ τ]; exact hj.trans_le hn
  rcases le_or_gt i (n * D) with hi | hi
  · rw [h _ hτ i hi, mul_zero]
  · rw [frame_map_vanishes_beyond_degree hg hb hτ hi, mul_zero]

def frame_index_type_Frame (m n D : ℕ) : Type := {p : (Fin m → ℕ) × ℕ // ∑ a, p.1 a < n ∧ p.2 ≤ n * D}

instance : Finite (frame_index_type_Frame m n D) := by
  refine Finite.of_injective (β := (Fin m → Fin n) × Fin (n * D + 1))
    (fun p => (fun a => ⟨p.1.1 a, lt_of_le_of_lt
      (Finset.single_le_sum (fun b _ => Nat.zero_le (p.1.1 b)) (Finset.mem_univ a)) p.2.1⟩,
      ⟨p.1.2, Nat.lt_succ_of_le p.2.2⟩)) ?_
  intro p q hpq
  simp only [Prod.mk.injEq, funext_iff, Fin.mk.injEq] at hpq
  exact Subtype.ext (Prod.ext (funext hpq.1) hpq.2)

theorem frame_linear_independence_preservation (hn : η.intermediate_bound ≤ n) (hg : ∀ a, η.frame_condition_D D (η.triv k (g a)))
    {f : Fin m → K} (hf : LinearIndependent F f) (hfg : ∀ b, f b ∈ Submodule.span F (Set.range g)) :
    LinearIndependent F
      (Matrix.of fun (p : frame_index_type_Frame m n D) b => η.frame_coefficient_extraction_linear_recurrence_and_polynomial_bounds k g p.1.1 p.1.2 (f b)).col := by
  have hu : ∀ b, η.is_integral_over_adjoin (η.triv k (f b)) := fun b => (valuation_span_triv hg (hfg b)).1
  rw [Fintype.linearIndependent_iff]
  intro c hc
  refine Fintype.linearIndependent_iff.1 hf c (frame_spans_zero_criterion hn hg
    (Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (hfg b)) fun γ hγ i hi => ?_)
  have h := congr_arg (LinearMap.proj (R := F) (φ := fun _ : frame_index_type_Frame m n D => F) ⟨(γ, i), hγ, hi⟩) hc
  rw [map_sum, map_zero] at h
  rw [frame_map_linear_in_sum (fun a => (hg a).1) hu]
  exact h

end Frame

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
