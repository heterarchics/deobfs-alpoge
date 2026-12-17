import Mathlib
import Proofs.hecke_character_lseries
import Proofs.poisson_summation_zeta
import Proofs.zeta_ideal_expansion
import Proofs.dedekind_zeta_coefficients
import Proofs.fractional_ideal_dual_norm
import Proofs.dedekind_zeta_scaling
import Proofs.class_group_dual_pairing

namespace invariant_function_structure

namespace mellin_transform_zeta

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private lemma epstein_zeta_congruence (S : Set K) (W W' : K → ℂ) (h : ∀ x ∈ S, W x = W' x)
    (s : ℂ) : zeta_integral_sum S W s = zeta_integral_sum S W' s := by
  unfold zeta_integral_sum
  congr 1
  funext x
  rw [h x x.2.1]

theorem dedekind_zeta_functional_equation_mellin_transform_zeta (K : Type*) [Field K] [NumberField K] :
    ∃ (n : ℕ) (J : Fin n → FractionalIdeal (𝓞 K)⁰ K) (σ : Equiv.Perm (Fin n)),
      (∀ i, J i ≠ 0) ∧
      (∀ s : ℂ, 1 < s.re → dedekindZeta K s = ((Units.torsionOrder K : ℕ) : ℂ)⁻¹ *
        ∑ i, ((FractionalIdeal.absNorm (J i : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) ^ s *
          zeta_integral_sum (J i : Set K) (fun _ ↦ 1) s) ∧
      (∀ i, ∀ s : ℂ, 1 < s.re → zeta_integral_sum (dual_set_trace_integer (J i : Set K)) (fun _ ↦ 1) s =
        (((FractionalIdeal.absNorm (J i : FractionalIdeal (𝓞 K)⁰ K) *
          |(discr K : ℚ)| * FractionalIdeal.absNorm (J (σ i) : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ)) ^ s *
          zeta_integral_sum (J (σ i) : Set K) (fun _ ↦ 1) s) := by
  classical
  have hsurj : ∀ C : ClassGroup (𝓞 K), ∃ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = C :=
    fun C ↦ ClassGroup.mk0_surjective C
  choose R hR using hsurj
  set e := Fintype.equivFin (ClassGroup (𝓞 K)) with he
  set J : Fin (Fintype.card (ClassGroup (𝓞 K))) → (Ideal (𝓞 K))⁰ := fun i ↦ R (e.symm i) with def_j_eq
  have h_det_product_inverse : Function.Bijective fun i ↦ ClassGroup.mk0 (J i) := by
    have : (fun i ↦ ClassGroup.mk0 (J i)) = e.symm := funext fun i ↦ hR _
    rw [this]
    exact e.symm.bijective
  have j_nonzero : ∀ i, (J i : Ideal (𝓞 K)) ≠ ⊥ := fun i ↦ by
    simpa using nonZeroDivisors.coe_ne_zero (J i)
  have hN : ∀ i, (Ideal.absNorm (J i : Ideal (𝓞 K)) : ℚ) ≠ 0 := fun i h ↦
    j_nonzero i (Ideal.absNorm_eq_zero_iff.mp (by exact_mod_cast h))
  obtain ⟨σ, hσ⟩ := class_group_dual_pairing J h_det_product_inverse
  refine ⟨Fintype.card (ClassGroup (𝓞 K)), fun i ↦ ((J i : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K),
    σ, fun i ↦ FractionalIdeal.coeIdeal_ne_zero.mpr (j_nonzero i), ?_, ?_⟩
  · intro s hs
    have hcop : ∀ i, IsCoprime (J i : Ideal (𝓞 K)) (HeckeCharacter.stab_one K).modulus := fun i ↦ by
      have h1 : (HeckeCharacter.stab_one K).modulus = ⊤ := rfl
      rw [h1, ← Ideal.one_eq_top]
      exact isCoprime_one_right
    rw [← HeckeCharacter.dirichlet_series_eq_dedekind_zeta (K := K) s, dedicated_zeta_function_expansion (HeckeCharacter.stab_one K) J h_det_product_inverse hcop hs]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [FractionalIdeal.coeIdeal_absNorm]
    push_cast
    congr 1
    refine epstein_zeta_congruence _ _ _ (fun x hx ↦ ?_) s
    obtain ⟨a, -, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hx
    rw [show algebraMap (𝓞 K) K a = (a : K) from rfl, normalized_valuation_of_integral_element]
    show gauss_sum_component (HeckeCharacter.stab_one K) a / 1 * real_place_product ∅ (a : K) = 1
    rw [real_place_product_empty_eq_one, div_one, mul_one, gauss_sum_component]
    by_cases ha : a = 0
    · simp [ha, HeckeCharacter.stab_one]
    · simp [ha, HeckeCharacter.stab_one, real_place_product_empty_eq_one]
  · intro i s hs
    obtain ⟨α, hα, h_matrix_identity_2⟩ := hσ i
    have kernel_nonzero_2 : ((J i : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
      FractionalIdeal.coeIdeal_ne_zero.mpr (j_nonzero i)
    have habs := abs_norm_dual _ kernel_nonzero_2
    rw [h_matrix_identity_2, map_mul, FractionalIdeal.absNorm_span_singleton, FractionalIdeal.coeIdeal_absNorm,
      FractionalIdeal.coeIdeal_absNorm] at habs
    rw [dual_eq _ kernel_nonzero_2, h_matrix_identity_2, dedekind_zeta_scaling_by_norm α hα (J (σ i)) s,
      FractionalIdeal.coeIdeal_absNorm, FractionalIdeal.coeIdeal_absNorm]
    congr 1
    set q : ℚ := (Ideal.absNorm (J i : Ideal (𝓞 K)) : ℚ) * |(discr K : ℚ)| *
      (Ideal.absNorm (J (σ i) : Ideal (𝓞 K)) : ℚ) with hq
    have hdisc : (|(discr K : ℚ)|) ≠ 0 := by
      have := discr_ne_zero K
      positivity
    have v_le_bound_expr : |Algebra.norm ℚ α| = q⁻¹ := by
      rw [hq]
      have h2 := hN (σ i)
      field_simp at habs ⊢
      linarith [habs]
    have hcast : ((|(Algebra.norm ℚ α : ℝ)| : ℝ) : ℂ) = ((q⁻¹ : ℚ) : ℂ) := by
      rw [← v_le_bound_expr, ← Complex.ofReal_ratCast, Rat.cast_abs]
    rw [hcast, Rat.cast_inv, Complex.inv_cpow, Complex.cpow_neg, inv_inv]
    have zero_character_bounded_denominator : (0 : ℝ) ≤ (q : ℝ) := by rw [hq]; positivity
    rw [show ((q : ℚ) : ℂ) = ((q : ℝ) : ℂ) by push_cast; rfl, Complex.arg_ofReal_of_nonneg zero_character_bounded_denominator]
    exact Real.pi_pos.ne

end mellin_transform_zeta

end invariant_function_structure
