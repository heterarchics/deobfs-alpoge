import Mathlib
import Proofs.hecke_character_lseries
import Proofs.poisson_summation_zeta
import Proofs.zeta_ideal_expansion
import Proofs.ideal_coprime_class_group
import Proofs.sum_inverse_congruence
import Proofs.steanhardt_factorization
import Proofs.gauss_sum_vanishing_2

namespace invariant_function_structure

namespace mellin_transform_zeta

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

theorem hecke_decomposition (c : HeckeCharacter K) :
    ∃ (n : ℕ) (Λ M : Fin n → FractionalIdeal (𝓞 K)⁰ K) (w : Fin n → K → ℂ) (a : Fin n → ℂ)
      (β : Fin n → ℝ) (B : ℝ),
      (∀ i, Λ i ≠ 0 ∧ M i ≠ 0 ∧ M i ≤ Λ i ∧ (∀ x ∈ Λ i, ∀ m ∈ M i, w i (x + m) = w i x) ∧
        (∀ x, ‖w i x‖ ≤ B) ∧
        (∀ (ε : (𝓞 K)ˣ) (x : K), w i ((ε : K) * x) * real_place_product c.real_infinite_places ((ε : 𝓞 K) : K) = w i x) ∧
        0 < β i) ∧
      (∀ s : ℂ, 1 < s.re → c.LSeries_2 s =
        ∑ i, a i * (β i : ℂ) ^ s * zeta_integral_sum (Λ i : Set K) (fun x ↦ w i x * real_place_product c.real_infinite_places x) s) ∧
      (c.real_infinite_places = ∅ → ¬ c.is_trivial → ∑ i, a i * w i 0 = 0) ∧
      (c.real_infinite_places = ∅ → ¬ c.is_trivial → ∑ i, a i * (β i : ℂ) *
        poisson_sum_transform (Λ i : Submodule (𝓞 K) K).toAddSubgroup (M i : Submodule (𝓞 K) K).toAddSubgroup
          (w i) 0 / ((FractionalIdeal.absNorm (Λ i : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) = 0) := by
  classical
  have hrep : ∀ C : ClassGroup (𝓞 K), ∃ J : (Ideal (𝓞 K))⁰,
      ClassGroup.mk0 J = C ∧ IsCoprime (J : Ideal (𝓞 K)) c.modulus :=
    fun C ↦ ideal_coprime_class_group_rep c.modulus c.modulus_ne_bot C
  choose R hR using hrep
  set e := Fintype.equivFin (ClassGroup (𝓞 K)) with he
  set J : Fin (Fintype.card (ClassGroup (𝓞 K))) → (Ideal (𝓞 K))⁰ := fun i ↦ R (e.symm i) with def_j_eq
  have h_det_product_inverse : Function.Bijective fun i ↦ ClassGroup.mk0 (J i) := by
    have : (fun i ↦ ClassGroup.mk0 (J i)) = e.symm := funext fun i ↦ (hR _).1
    rw [this]
    exact e.symm.bijective
  have hcop : ∀ i, IsCoprime (J i : Ideal (𝓞 K)) c.modulus := fun i ↦ (hR _).2
  have j_nonzero : ∀ i, (J i : Ideal (𝓞 K)) ≠ ⊥ := fun i ↦ by
    simpa using nonZeroDivisors.coe_ne_zero (J i)
  have h_extra_7 : ∀ i, c.toFun (J i) ≠ 0 := fun i h ↦
    ((c.eq_zero_iff _ (j_nonzero i)).mp h) (hcop i)
  have hN : ∀ i, Ideal.absNorm (J i : Ideal (𝓞 K)) ≠ 0 := fun i h ↦
    j_nonzero i (Ideal.absNorm_eq_zero_iff.mp h)
  refine ⟨Fintype.card (ClassGroup (𝓞 K)),
    fun i ↦ ((J i : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K),
    fun i ↦ ((c.modulus * J i : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K),
    fun i ↦ normalized_valuation_at_ideal c (J i), fun _ ↦ ((Units.torsionOrder K : ℕ) : ℂ)⁻¹,
    fun i ↦ (Ideal.absNorm (J i : Ideal (𝓞 K)) : ℝ), ∑ i, ‖c.toFun (J i)‖⁻¹,
    fun i ↦ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact FractionalIdeal.coeIdeal_ne_zero.mpr (j_nonzero i)
  · exact FractionalIdeal.coeIdeal_ne_zero.mpr (mul_ne_zero c.modulus_ne_bot (j_nonzero i))
  · exact (FractionalIdeal.coeIdeal_le_coeIdeal K).mpr Ideal.mul_le_right
  · exact fun x hx m hm ↦ normalized_valuation_mod_ideal_invariance c (J i) hx hm
  · intro x
    refine (normalized_valuation_bounded c (J i) x).trans ?_
    exact Finset.single_le_sum (f := fun j ↦ ‖c.toFun (J j)‖⁻¹)
      (fun j _ ↦ inv_nonneg.mpr (norm_nonneg _)) (Finset.mem_univ i)
  · exact fun ε x ↦ normalized_valuation_unit_invariance c (J i) ε x
  · show (0 : ℝ) < (Ideal.absNorm (J i : Ideal (𝓞 K)) : ℝ)
    exact_mod_cast Nat.pos_of_ne_zero (hN i)
  · intro s hs
    rw [dedicated_zeta_function_expansion c J h_det_product_inverse hcop hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast
    ring
  · intro hA hnp
    have h0 : ∀ i, normalized_valuation_at_ideal c (J i) 0 = gauss_sum_component c 0 / c.toFun (J i) := fun i ↦ by
      simpa using normalized_valuation_of_integral_element c (J i) 0
    have k_nonneg : ∀ i, normalized_valuation_at_ideal c (J i) 0 = (if c.modulus = ⊤ then 1 else 0) / c.toFun (J i) :=
      fun i ↦ by rw [h0]; simp [gauss_sum_component]
    simp only [k_nonneg]
    by_cases htop : c.modulus = ⊤
    · simp only [htop, ↓reduceIte, one_div]
      rw [← Finset.mul_sum]
      have hc : ∀ a : 𝓞 K, a ≠ 0 → IsCoprime (Ideal.span {a}) c.modulus →
          c.toFun (Ideal.span {a}) = 1 := fun a ha _ ↦ by
        rw [c.map_span a ha (by rw [htop]; exact Submodule.mem_top), hA, Finset.prod_empty]
      rw [sum_inverse_congruent_moduli_zero c hc hnp J h_det_product_inverse hcop, mul_zero]
    · simp [htop]
  · intro hA hnp
    have log_height_bound_2 : ∀ i, ((Units.torsionOrder K : ℕ) : ℂ)⁻¹ *
        (((Ideal.absNorm (J i : Ideal (𝓞 K)) : ℝ)) : ℂ) *
        poisson_sum_transform (((J i : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) :
            Submodule (𝓞 K) K).toAddSubgroup
          (((c.modulus * J i : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) :
            Submodule (𝓞 K) K).toAddSubgroup (normalized_valuation_at_ideal c (J i)) 0 /
        ((FractionalIdeal.absNorm ((J i : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) =
        ((Units.torsionOrder K : ℕ) : ℂ)⁻¹ * gauss_sum c * (c.toFun (J i))⁻¹ := fun i ↦ by
      rw [steanhardt_factorization_formula c (J i) (hcop i), FractionalIdeal.coeIdeal_absNorm]
      have : ((Ideal.absNorm (J i : Ideal (𝓞 K)) : ℚ) : ℂ) ≠ 0 := by exact_mod_cast hN i
      push_cast at this ⊢
      field_simp
    simp_rw [log_height_bound_2]
    rw [← Finset.mul_sum]
    by_cases hκ : gauss_sum c = 0
    · rw [hκ, mul_zero, zero_mul]
    · have hc : ∀ a : 𝓞 K, a ≠ 0 → IsCoprime (Ideal.span {a}) c.modulus →
          c.toFun (Ideal.span {a}) = 1 := by
        intro a ha hypothesis_a
        by_contra h1
        apply hκ
        refine coprime_modulus_vanishing c ha hypothesis_a ?_
        rw [gauss_sum_component, hA, real_place_product_empty_eq_one, mul_one]
        simp only [ha, ↓reduceIte]
        exact h1
      rw [sum_inverse_congruent_moduli_zero c hc hnp J h_det_product_inverse hcop, mul_zero]

end mellin_transform_zeta

end invariant_function_structure
