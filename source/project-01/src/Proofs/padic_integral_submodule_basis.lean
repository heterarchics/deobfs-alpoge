module
public import Proofs.derivation_approximation_main

@[expose] public section

noncomputable section
open Matrix Module

namespace bounded_height_framework_2.V.adelic_transcendence_setup.modular_forms_eisenstein_galois.padic_integrality

theorem rational_times_integer_when_denominator_divides {x : ℚ} {m : ℕ} (h : x.den ∣ m) : ∃ z : ℤ, x * m = z := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨x.num * k, by push_cast; rw [← mul_assoc, Rat.mul_den_eq_num]⟩

theorem padic_norm_bounded_when_denominator_divides (p : ℕ) [Fact p.Prime] {x : ℚ} {m : ℕ} (h : x.den ∣ m) :
    padicNorm p (x * m) ≤ 1 := by
  obtain ⟨z, hz⟩ := rational_times_integer_when_denominator_divides h
  rw [hz]
  exact padicNorm.of_int z

theorem padic_norm_multiplicative_bound (p : ℕ) [Fact p.Prime] {x y : ℚ} (hx : padicNorm p x ≤ 1) (hy : padicNorm p y ≤ 1) :
    padicNorm p (x * y) ≤ 1 := by
  rw [padicNorm.mul]
  exact (mul_le_mul hx hy (padicNorm.nonneg y) zero_le_one).trans_eq (one_mul 1)

theorem den_divides_product_of_denominators {ι κ : Type} [Fintype κ] (s : Finset ι) (f : ι → Matrix κ κ ℚ) {i : ι} (hi : i ∈ s)
    (a b : κ) : (f i a b).den ∣ ∏ i ∈ s, ∏ a, ∏ b, (f i a b).den :=
  ((Finset.dvd_prod_of_mem (fun b => (f i a b).den) (Finset.mem_univ b)).trans
    (Finset.dvd_prod_of_mem (fun a => ∏ b, (f i a b).den) (Finset.mem_univ a))).trans
    (Finset.dvd_prod_of_mem (fun i => ∏ a, ∏ b, (f i a b).den) hi)

theorem product_of_denominators_ne_zero {ι κ : Type} [Fintype κ] (s : Finset ι) (f : ι → Matrix κ κ ℚ) :
    ∏ i ∈ s, ∏ a, ∏ b, (f i a b).den ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ _ => Finset.prod_ne_zero_iff.2 fun _ _ =>
    Finset.prod_ne_zero_iff.2 fun _ _ => Rat.den_ne_zero _

def p_adic_integral_submodule {κ : Type} [Fintype κ] (M : Nat.Primes → Matrix κ κ ℚ) (D : ℕ) : Submodule ℤ (κ → ℤ) where
  carrier := {y | ∀ (q : Nat.Primes) a, padicNorm q ((M q *ᵥ fun c => (y c : ℚ) / D) a) ≤ 1}
  add_mem' := by
    intro y z hy hz
    simp only [Set.mem_ofPred_eq] at hy hz ⊢
    intro q a
    have : Fact (q : ℕ).Prime := ⟨q.2⟩
    have h : (fun c => (((y + z) c : ℤ) : ℚ) / D) = (fun c => (y c : ℚ) / D) + fun c => (z c : ℚ) / D := by
      funext c
      simp [add_div]
    rw [h, mulVec_add, Pi.add_apply]
    exact padicNorm.nonarchimedean.trans (max_le (hy q a) (hz q a))
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    intro q a
    simp [mulVec, dotProduct]
  smul_mem' := by
    intro m y hy
    simp only [Set.mem_ofPred_eq] at hy ⊢
    intro q a
    have h : (fun c => (((m • y) c : ℤ) : ℚ) / D) = (m : ℚ) • fun c => (y c : ℚ) / D := by
      funext c
      simp [mul_div_assoc]
    rw [h, mulVec_smul, Pi.smul_apply, smul_eq_mul]
    have : Fact (q : ℕ).Prime := ⟨q.2⟩
    exact padic_norm_multiplicative_bound q (padicNorm.of_int m) (hy q a)

theorem p_adic_integral_submodule_iff {κ : Type} [Fintype κ] {M : Nat.Primes → Matrix κ κ ℚ} {D : ℕ} {y : κ → ℤ} :
    y ∈ p_adic_integral_submodule M D ↔ ∀ (q : Nat.Primes) a, padicNorm q ((M q *ᵥ fun c => (y c : ℚ) / D) a) ≤ 1 :=
  Iff.rfl

end bounded_height_framework_2.V.adelic_transcendence_setup.modular_forms_eisenstein_galois.padic_integrality

namespace bounded_height_framework_2.V.adelic_transcendence_setup.modular_forms_eisenstein_galois
open bounded_height_framework_2.V.adelic_transcendence_setup.modular_forms_eisenstein_galois.padic_integrality

theorem integral_basis_property_derivation_approximation_main : integral_basis_property_adelic_transcendence_setup := by
  intro κ _ _ M hfin det_bound_divisibility
  classical
  have hF : ∀ q : Nat.Primes, Fact (q : ℕ).Prime := fun q => ⟨q.2⟩
  have hS : ∀ q, M q ∈ hfin.toFinset := fun q => hfin.mem_toFinset.2 ⟨q, rfl⟩
  obtain ⟨N, hN, valuation_bound_submodule⟩ : ∃ N : ℕ, (∀ q a b, (M q a b).den ∣ N) ∧ N ≠ 0 :=
    ⟨_, fun q a b => den_divides_product_of_denominators _ id (hS q) a b, product_of_denominators_ne_zero _ id⟩
  obtain ⟨D, hD, hD0⟩ : ∃ D : ℕ, (∀ q a b, ((M q)⁻¹ a b).den ∣ D) ∧ D ≠ 0 :=
    ⟨_, fun q a b => den_divides_product_of_denominators _ (·⁻¹) (hS q) a b, product_of_denominators_ne_zero _ (·⁻¹)⟩
  obtain ⟨E, hE, h_e_eq_zero⟩ : ∃ E : ℕ, (∀ p q a b, ((M p * (M q)⁻¹) a b).den ∣ E) ∧ E ≠ 0 :=
    ⟨_, fun p q a b => den_divides_product_of_denominators (i := (M p, M q)) (hfin.toFinset ×ˢ hfin.toFinset)
      (fun A : Matrix κ κ ℚ × Matrix κ κ ℚ => A.1 * A.2⁻¹) (Finset.mem_product.2 ⟨hS p, hS q⟩) a b,
      product_of_denominators_ne_zero (hfin.toFinset ×ˢ hfin.toFinset) (fun A : Matrix κ κ ℚ × Matrix κ κ ℚ => A.1 * A.2⁻¹)⟩
  have h_bound_27 : (D : ℚ) ≠ 0 := by exact_mod_cast hD0
  have h_intro_28 : ∀ y : κ → ℤ, ((D * N : ℕ) : ℤ) • y ∈ p_adic_integral_submodule M D := by
    intro y
    rw [p_adic_integral_submodule_iff]
    intro q a
    have := hF q
    simp only [mulVec, dotProduct]
    refine padicNorm.sum_le' (fun c _ => ?_) zero_le_one
    have h : M q a c * ((((((D * N : ℕ) : ℤ) • y) c : ℤ) : ℚ) / D) = M q a c * N * y c := by
      simp only [Pi.smul_apply, smul_eq_mul]
      push_cast
      field_simp
    rw [h]
    exact padic_norm_multiplicative_bound q (padic_norm_bounded_when_denominator_divides q (hN q a c)) (padicNorm.of_int _)
  have hrank : finrank ℤ (p_adic_integral_submodule M D) = Fintype.card κ := by
    refine le_antisymm ((Submodule.finrank_le _).trans (by simp)) ?_
    let f : (κ → ℤ) →ₗ[ℤ] p_adic_integral_submodule M D :=
      LinearMap.codRestrict _ (((D * N : ℕ) : ℤ) • LinearMap.id) fun y => by
        rw [LinearMap.smul_apply, LinearMap.id_apply]
        exact h_intro_28 y
    have hf : Function.Injective f := by
      intro y z h
      funext c
      simpa [f, hD0, valuation_bound_submodule] using congrFun (congrArg Subtype.val h) c
    simpa using LinearMap.finrank_le_finrank_of_injective hf
  let b := (finBasisOfFinrankEq ℤ (p_adic_integral_submodule M D) hrank).reindex (Fintype.equivFin κ).symm
  let B : Matrix κ κ ℚ := Matrix.of fun c j => ((b j : κ → ℤ) c : ℚ) / D
  have h_divisibility_7 : ∀ (y : κ → ℤ) (hy : y ∈ p_adic_integral_submodule M D),
      B *ᵥ (fun j => (b.repr ⟨y, hy⟩ j : ℚ)) = fun c => (y c : ℚ) / D := by
    intro y hy
    funext c
    have h := congrArg (fun z : p_adic_integral_submodule M D => ((z : κ → ℤ) c : ℚ)) (b.sum_repr ⟨y, hy⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Int.cast_sum, Int.cast_mul] at h
    rw [← h]
    simp only [B, mulVec, dotProduct, of_apply, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hB : IsUnit B.det := by
    let C : Matrix κ κ ℚ := Matrix.of fun j m => (b.repr ⟨_, h_intro_28 (Pi.single m 1)⟩ j : ℚ)
    refine isUnit_det_of_right_inverse (B := (N : ℚ)⁻¹ • C) ?_
    ext c m
    have h := congrFun (h_divisibility_7 _ (h_intro_28 (Pi.single m 1))) c
    simp only [mulVec, dotProduct] at h
    rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, mul_apply]
    simp only [C, of_apply]
    rw [h, one_apply]
    have h_log_le_transfer : (N : ℚ) ≠ 0 := by exact_mod_cast valuation_bound_submodule
    split_ifs with homogeneous_component_mul_of_homogeneous
    · subst homogeneous_component_mul_of_homogeneous
      simp
      field_simp
    · simp [homogeneous_component_mul_of_homogeneous]
  refine ⟨B, hB.ne_zero, fun q a a' => ⟨?_, ?_⟩⟩
  · have h := (b a').2
    rw [p_adic_integral_submodule_iff] at h
    simpa [B, mul_apply, mulVec, dotProduct] using h q a
  · have := hF q
    obtain ⟨z, hz⟩ : ∃ z : κ → ℤ, ∀ c, (M q)⁻¹ c a' * D = z c :=
      ⟨fun c => (rational_times_integer_when_denominator_divides (hD q c a')).choose,
        fun c => (rational_times_integer_when_denominator_divides (hD q c a')).choose_spec⟩
    obtain ⟨s, e, hs0, hsq, h_witness_3⟩ : ∃ s e : ℕ, 0 < s ∧ ¬ (q : ℕ) ∣ s ∧ (q : ℕ) ^ e * s = E :=
      ⟨_, _, Nat.ordCompl_pos _ h_e_eq_zero, Nat.not_dvd_ordCompl q.2 h_e_eq_zero, Nat.ordProj_mul_ordCompl_eq_self E q⟩
    have hs' : (s : ℚ) ≠ 0 := by exact_mod_cast hs0.ne'
    let y : κ → ℤ := fun c => (s : ℤ) * z c
    have hyx : (fun c => (y c : ℚ) / D) = (s : ℚ) • fun c => (M q)⁻¹ c a' := by
      funext c
      simp only [y, Pi.smul_apply, smul_eq_mul]
      push_cast
      rw [← hz c]
      field_simp
    have hy : y ∈ p_adic_integral_submodule M D := by
      rw [p_adic_integral_submodule_iff]
      intro p a''
      have := hF p
      rw [hyx, mulVec_smul, Pi.smul_apply, smul_eq_mul]
      have hcol : (M p *ᵥ fun c => (M q)⁻¹ c a') a'' = (M p * (M q)⁻¹) a'' a' := by
        simp [mulVec, dotProduct, mul_apply]
      rw [hcol]
      by_cases hpq : p = q
      · subst hpq
        rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (det_bound_divisibility p)), one_apply]
        split_ifs <;> simp [padicNorm.of_nat]
      · have hP : padicNorm p (((q : ℕ) ^ e : ℕ) : ℚ) = 1 := by
          rw [padicNorm.nat_eq_one_iff]
          intro h
          exact hpq (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.2 q.2).1 (p.2.dvd_of_dvd_pow h)))
        have zero_character_bounded_denominator : ((q : ℕ) : ℚ) ≠ 0 := by exact_mod_cast q.2.ne_zero
        have h : (s : ℚ) * (M p * (M q)⁻¹) a'' a' = (M p * (M q)⁻¹) a'' a' * E / (((q : ℕ) ^ e : ℕ) : ℚ) := by
          rw [← h_witness_3]
          push_cast
          field_simp
        rw [h, padicNorm.div, hP, div_one]
        exact padic_norm_bounded_when_denominator_divides p (hE p q a'' a')
    have hc := h_divisibility_7 y hy
    rw [hyx] at hc
    have hinv : (s : ℚ) • (B⁻¹ *ᵥ fun c => (M q)⁻¹ c a') = fun j => (b.repr ⟨y, hy⟩ j : ℚ) := by
      rw [← mulVec_smul, ← hc, mulVec_mulVec, nonsing_inv_mul _ hB, one_mulVec]
    have hk : (B⁻¹ *ᵥ fun c => (M q)⁻¹ c a') a = (b.repr ⟨y, hy⟩ a : ℚ) / s := by
      rw [eq_div_iff hs', mul_comm]
      simpa using congrFun hinv a
    have hentry : (B⁻¹ * (M q)⁻¹) a a' = (B⁻¹ *ᵥ fun c => (M q)⁻¹ c a') a := by
      simp [mulVec, dotProduct, mul_apply]
    rw [Matrix.mul_inv_rev, hentry, hk, padicNorm.div, (padicNorm.nat_eq_one_iff s).2 hsq, div_one]
    exact padicNorm.of_int _

end bounded_height_framework_2.V.adelic_transcendence_setup.modular_forms_eisenstein_galois
