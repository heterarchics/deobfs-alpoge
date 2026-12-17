import Mathlib
import Proofs.hecke_character_lseries
import Proofs.poisson_summation_zeta
import Proofs.ep_zeta_functional_eq
import Proofs.zeta_functional_equation_2
import Proofs.analytic_continuation

namespace invariant_function_structure

namespace mellin_transform_zeta

open NumberField NumberField.InfinitePlace Complex

variable {K : Type*} [Field K] [NumberField K]

private lemma zeta_factor_simplification (a D c : ℝ) (ha : 0 < a) (hD : 0 < D) (hc : 0 < c) (s : ℂ) :
    (D : ℂ) ^ ((1 - s) / 2) * (a : ℂ) ^ (1 - s) * (1 / ((a : ℂ) * ((Real.sqrt D : ℝ) : ℂ))) *
      ((a * D * c : ℝ) : ℂ) ^ s = (D : ℂ) ^ (s / 2) * (c : ℂ) ^ s := by
  have e : ∀ x : ℝ, 0 < x → ∀ y : ℂ, (x : ℂ) ^ y = exp ((Real.log x : ℂ) * y) := fun x hx y => by
    rw [cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), Complex.ofReal_log hx.le]
  have idempotent_commutes_with_a : (a : ℂ) = exp (Real.log a : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log ha]
  have def_adjoint_commutator : ((Real.sqrt D : ℝ) : ℂ) = exp ((Real.log D : ℂ) * (1 / 2)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hD, Complex.ofReal_exp]
    push_cast
    ring_nf
  have log_product_split : Real.log (a * D * c) = Real.log a + Real.log D + Real.log c := by
    rw [Real.log_mul (by positivity) hc.ne', Real.log_mul ha.ne' hD.ne']
  rw [e (a * D * c) (by positivity), log_product_split, e D hD, e D hD, e c hc, e a ha, def_adjoint_commutator, idempotent_commutes_with_a]
  simp only [one_div, mul_inv, ← Complex.exp_neg, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma trace_form_trivial_value (L : AddSubgroup K) (b : K)
    (hb : ∀ a ∈ (L : Set K), ∃ z : ℤ, Algebra.trace ℚ K (a * b) = z) :
    poisson_sum_transform L L (fun _ ↦ (1 : ℂ)) b = 1 := by
  unfold poisson_sum_transform
  have hsub : Subsingleton (L ⧸ L.addSubgroupOf L) := by
    rw [AddSubgroup.addSubgroupOf_self]
    exact QuotientAddGroup.subsingleton_quotient_top
  let _ : Unique (L ⧸ L.addSubgroupOf L) := uniqueOfSubsingleton 0
  rw [finsum_unique, Nat.card_unique]
  obtain ⟨z, hz⟩ := hb _ (Quotient.out (default : L ⧸ L.addSubgroupOf L)).2
  rw [hz]
  have : exp (2 * Real.pi * I * (((z : ℚ) : ℂ))) = 1 := by
    rw [← Complex.exp_int_mul_two_pi_mul_I z]
    congr 1
    push_cast
    ring
  rw [this]
  simp

theorem completed_zeta_functional_equation (K : Type) [Field K] [NumberField K] : ∃ ξ : ℂ → ℂ, Differentiable ℂ ξ ∧
    (∀ s : ℂ, ξ (1 - s) = ξ s) ∧
    ∀ s : ℂ, 1 < s.re → ξ s = s * (s - 1) * ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (s / 2) *
      Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K * dedekindZeta K s := by
  classical
  obtain ⟨n, J, σ, left_kernel_of_one_minus_eps, hζ, h_matrix_identity_3⟩ := dedekind_zeta_functional_equation_mellin_transform_zeta K
  obtain ⟨ρ, ρ', hP⟩ := ep_zeta_functional_equation K
  have key := fun i => hP (J i) (J i) ∅ (fun _ ↦ (1 : ℂ)) 1 (left_kernel_of_one_minus_eps i) (left_kernel_of_one_minus_eps i) le_rfl (by simp)
    (by simp) (by simp [real_place_product])
  choose E Ê hE h_box_reduction h_eq_to_matrix h_witness_80 h_prod_bound using key
  clear hP
  have hD : 0 < |(discr K : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero K)
  have h_pos_n : ∀ i, 0 < ((FractionalIdeal.absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) := by
    intro i
    have h0 := FractionalIdeal.absNorm_nonneg (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)
    have h1 : FractionalIdeal.absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 := by
      rw [Ne, FractionalIdeal.absNorm_eq_zero_iff]
      exact left_kernel_of_one_minus_eps i
    exact_mod_cast lt_of_le_of_ne h0 (Ne.symm h1)
  have n_ne_zero_2 : ∀ i, ((FractionalIdeal.absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℂ) ≠ 0 := by
    intro i
    rw [← Complex.ofReal_ratCast]
    exact_mod_cast (h_pos_n i).ne'
  have h_d_nonempty : ((|(discr K : ℝ)| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have partial_gamma_eq : ∀ i s, 1 < s.re → E i s = s * (s - 1) * partial_gamma_factor (∅ : Finset {v : InfinitePlace K // v.IsReal}) s *
      zeta_integral_sum (J i : Set K) (fun _ ↦ 1) s := by
    intro i s hs
    rw [h_eq_to_matrix i s hs]
    simp only [real_place_product, Finset.prod_empty, mul_one]
  have partial_gamma_formula : ∀ i s, 1 < s.re → Ê i s = s * (s - 1) * partial_gamma_factor (∅ : Finset {v : InfinitePlace K // v.IsReal}) s *
      zeta_integral_sum (dual_set_trace_integer (J i : Set K)) (fun _ ↦ 1) s := by
    intro i s hs
    rw [h_witness_80 i s hs]
    congr 1
    unfold zeta_integral_sum
    refine tsum_congr fun x => ?_
    congr 1
    simp only [real_place_product, Finset.prod_empty, mul_one]
    exact trace_form_trivial_value _ _ x.2.1
  have hrel : ∀ i s, E i s = 1 / (((FractionalIdeal.absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℂ) *
      ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ)) * Ê i (1 - s) := by
    intro i s
    obtain ⟨u, -, hu1, hus⟩ := (h_prod_bound i).1
    rw [hus s, hu1 rfl]
  have hβ : ∀ i, (((FractionalIdeal.absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) *
      |(discr K : ℚ)| * FractionalIdeal.absNorm (J (σ i) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℂ)) =
      ((((FractionalIdeal.absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) * |(discr K : ℝ)| *
        ((FractionalIdeal.absNorm (J (σ i) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) : ℝ) : ℂ) := by
    intro i
    rw [← Complex.ofReal_ratCast]
    congr 1
    push_cast
    ring
  have abs_norm_formula : ∀ i s, Ê i s = (((FractionalIdeal.absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) *
      |(discr K : ℝ)| * ((FractionalIdeal.absNorm (J (σ i) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) : ℝ) ^ s *
      E (σ i) s := by
    intro i s
    have kernel_nonzero : ((((FractionalIdeal.absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) *
        |(discr K : ℝ)| * ((FractionalIdeal.absNorm (J (σ i) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) :
        ℝ) : ℂ) ≠ 0 := by
      have := mul_pos (mul_pos (h_pos_n i) hD) (h_pos_n (σ i))
      exact_mod_cast this.ne'
    have h := analytic_continuation_agreement (h_box_reduction i)
      ((differentiable_id.const_cpow (Or.inl kernel_nonzero)).mul (hE (σ i))) (fun s hs => by
        dsimp only [Pi.mul_apply, id_eq]
        rw [partial_gamma_formula i s hs, h_matrix_identity_3 i s hs, partial_gamma_eq (σ i) s hs, hβ i]
        ring)
    exact congrFun h s
  refine ⟨fun s => ((Units.torsionOrder K : ℕ) : ℂ)⁻¹ * ∑ i, ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (s / 2) *
    ((FractionalIdeal.absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℂ) ^ s * E i s, ?_, ?_, ?_⟩
  · refine Differentiable.const_mul (Differentiable.fun_sum fun i _ => ?_) _
    exact (((differentiable_id.div_const 2).const_cpow (Or.inl h_d_nonempty)).mul
      (differentiable_id.const_cpow (Or.inl (n_ne_zero_2 i)))).mul (hE i)
  · intro s
    simp only
    congr 1
    rw [← Equiv.sum_comp σ (fun i => ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (s / 2) *
      ((FractionalIdeal.absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℂ) ^ s * E i s)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hrel i (1 - s), sub_sub_cancel, abs_norm_formula i s]
    have hc := zeta_factor_simplification _ _ _ (h_pos_n i) hD (h_pos_n (σ i)) s
    rw [Complex.ofReal_ratCast, Complex.ofReal_ratCast] at hc
    calc _ = ((|(discr K : ℝ)| : ℝ) : ℂ) ^ ((1 - s) / 2) *
          ((FractionalIdeal.absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℂ) ^ (1 - s) *
          (1 / (((FractionalIdeal.absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℂ) *
            ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ))) *
          ((((FractionalIdeal.absNorm (J i : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) * |(discr K : ℝ)| *
            ((FractionalIdeal.absNorm (J (σ i) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℚ) : ℝ) : ℝ) : ℂ) ^ s *
          E (σ i) s := by ring
      _ = _ := by rw [hc]
  · intro s hs
    simp only
    have hg : partial_gamma_factor (∅ : Finset {v : InfinitePlace K // v.IsReal}) s =
        Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K := by
      simp [partial_gamma_factor]
    rw [hζ s hs]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [partial_gamma_eq i s hs, hg]
    ring

end mellin_transform_zeta

end invariant_function_structure
