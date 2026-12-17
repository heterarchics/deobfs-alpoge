import Mathlib
import Proofs.hecke_character_lseries
import Proofs.poisson_summation_zeta
import Proofs.normalized_valuation_ideal

namespace invariant_function_structure

namespace mellin_transform_zeta

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

theorem steanhardt_factorization_formula (c : HeckeCharacter K) (J : (Ideal (𝓞 K))⁰)
    (left_kernel_of_one_minus_eps : IsCoprime (J : Ideal (𝓞 K)) c.modulus) :
    poisson_sum_transform (((J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K).toAddSubgroup
        (((c.modulus * J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) :
          Submodule (𝓞 K) K).toAddSubgroup (normalized_valuation_at_ideal c J) 0 =
      (c.toFun J)⁻¹ * gauss_sum c := by
  classical
  set Λ : AddSubgroup K := (((J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) :
    Submodule (𝓞 K) K).toAddSubgroup with hΛ
  set M : AddSubgroup K := (((c.modulus * J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) :
    Submodule (𝓞 K) K).toAddSubgroup with hM
  have hinj : Function.Injective (algebraMap (𝓞 K) K) := IsFractionRing.injective (𝓞 K) K
  have floor_mem_Icc_of_abs_le : ∀ (I : Ideal (𝓞 K)) (x : K), x ∈ (((I : FractionalIdeal (𝓞 K)⁰ K) :
      Submodule (𝓞 K) K).toAddSubgroup) ↔ ∃ a ∈ I, algebraMap (𝓞 K) K a = x := by
    intro I x
    rw [Submodule.mem_toAddSubgroup, FractionalIdeal.mem_coe, FractionalIdeal.mem_coeIdeal]
  have hex : ∀ x : Λ, ∃ a ∈ (J : Ideal (𝓞 K)), algebraMap (𝓞 K) K a = x := fun x =>
    (floor_mem_Icc_of_abs_le _ _).1 x.2
  let pre : Λ → 𝓞 K := fun x => (hex x).choose
  have h_pre_mem : ∀ x : Λ, pre x ∈ (J : Ideal (𝓞 K)) := fun x => (hex x).choose_spec.1
  have h_algebra_map_pre : ∀ x : Λ, algebraMap (𝓞 K) K (pre x) = x := fun x => (hex x).choose_spec.2
  have pre_eq : ∀ (x : Λ) (a : 𝓞 K), algebraMap (𝓞 K) K a = x → pre x = a := fun x a h =>
    hinj (by rw [h_algebra_map_pre, h])
  have h_pre_additive : ∀ x y : Λ, pre (x + y) = pre x + pre y := fun x y =>
    pre_eq _ _ (by rw [map_add, h_algebra_map_pre, h_algebra_map_pre]; rfl)
  let ψ : Λ →+ 𝓞 K ⧸ c.modulus :=
    AddMonoidHom.mk' (fun x => Ideal.Quotient.mk c.modulus (pre x))
      (fun x y => by simp only [h_pre_additive, map_add])
  have hψ : ∀ x : Λ, ψ x = Ideal.Quotient.mk c.modulus (pre x) := fun _ => rfl
  have hinf : c.modulus ⊓ (J : Ideal (𝓞 K)) = c.modulus * J :=
    (Ideal.mul_eq_inf_of_isCoprime left_kernel_of_one_minus_eps.symm).symm
  have existence_of_differentiable_determinant_function : M.addSubgroupOf Λ = ψ.ker := by
    ext x
    rw [AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_ker, hψ, Ideal.Quotient.eq_zero_iff_mem,
      floor_mem_Icc_of_abs_le]
    constructor
    · rintro ⟨a, ha, hax⟩
      rw [pre_eq x a hax]
      exact (Ideal.mul_le_inf.trans inf_le_left) ha
    · intro h
      refine ⟨pre x, ?_, h_algebra_map_pre x⟩
      rw [← hinf]
      exact ⟨h, h_pre_mem x⟩
  have hsurj : Function.Surjective ψ := by
    intro y
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    have h1 : (1 : 𝓞 K) ∈ (J : Ideal (𝓞 K)) ⊔ c.modulus := by
      rw [(Ideal.isCoprime_iff_sup_eq).1 left_kernel_of_one_minus_eps]; exact Submodule.mem_top
    obtain ⟨j, hj, m, hm, hjm⟩ := Submodule.mem_sup.1 h1
    have h_val_cj_eq_cprime : z * j ∈ (J : Ideal (𝓞 K)) := Ideal.mul_mem_left _ z hj
    refine ⟨⟨algebraMap (𝓞 K) K (z * j), (floor_mem_Icc_of_abs_le _ _).2 ⟨z * j, h_val_cj_eq_cprime, rfl⟩⟩, ?_⟩
    rw [hψ, pre_eq _ (z * j) rfl, Ideal.Quotient.eq]
    have : z * j - z = -(z * m) := by
      have : z = z * j + z * m := by rw [← mul_add, hjm, mul_one]
      nth_rewrite 2 [this]; ring
    rw [this]
    exact (Ideal.neg_mem_iff _).2 (Ideal.mul_mem_left _ z hm)
  let e : (Λ ⧸ M.addSubgroupOf Λ) ≃+ (𝓞 K ⧸ c.modulus) :=
    (QuotientAddGroup.quotientAddEquivOfEq existence_of_differentiable_determinant_function).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective ψ hsurj)
  have he : ∀ x : Λ, e (x : Λ ⧸ M.addSubgroupOf Λ) = ψ x := fun _ => rfl
  have hcard : Nat.card (Λ ⧸ M.addSubgroupOf Λ) = Nat.card (𝓞 K ⧸ c.modulus) :=
    Nat.card_congr e.toEquiv
  have existence_special_eigenvector : ∀ r : Λ ⧸ M.addSubgroupOf Λ,
      normalized_valuation_at_ideal c J ((Quotient.out r : Λ) : K) *
          exp (2 * Real.pi * I * ((Algebra.trace ℚ K ((Quotient.out r : Λ) * 0) : ℚ) : ℂ)) =
        (fun y : 𝓞 K ⧸ c.modulus => (c.toFun J)⁻¹ * gauss_sum_component c (Quotient.out y)) (e.toEquiv r) := by
    intro r
    simp only [mul_zero, map_zero, Rat.cast_zero, Complex.exp_zero, mul_one]
    have hr : e r = Ideal.Quotient.mk c.modulus (pre (Quotient.out r)) := by
      rw [← hψ, ← he, QuotientAddGroup.out_eq']
    have hx : ((Quotient.out r : Λ) : K) = ((pre (Quotient.out r) : 𝓞 K) : K) :=
      (h_algebra_map_pre _).symm
    rw [hx, normalized_valuation_of_integral_element, div_eq_inv_mul]
    congr 1
    apply character_value_respects_modulus_congruence
    rw [← Ideal.Quotient.eq, Ideal.Quotient.mk_out]
    exact hr.symm
  unfold poisson_sum_transform gauss_sum
  rw [finsum_congr existence_special_eigenvector, finsum_comp_equiv e.toEquiv (f := fun y : 𝓞 K ⧸ c.modulus =>
      (c.toFun J)⁻¹ * gauss_sum_component c (Quotient.out y)), ← mul_finsum, hcard]
  ring

end mellin_transform_zeta

end invariant_function_structure
