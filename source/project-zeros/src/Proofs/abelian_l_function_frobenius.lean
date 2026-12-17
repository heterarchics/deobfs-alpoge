import Mathlib
import Proofs.hecke_character_lseries
import Proofs.height_one_rh_property
import Proofs.hecke_frobenius_ideals
import Proofs.artin_l_function_characters
import Proofs.hecke_artin_equivalence

namespace invariant_function_structure.hecke_characters_and_lseries.covering_map_topology

open NumberField

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

omit [NumberField K] [NumberField L] [IsGalois K L] in
private lemma maximal_ideal_lies_over (p : Ideal (𝓞 K)) (hp : p.IsMaximal) :
    ∃ Q : Ideal (𝓞 L), Q.IsMaximal ∧ Q.under (𝓞 K) = p := by
  have := hp
  obtain ⟨Q, h_witness_exists_2, hQ⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) p
  exact ⟨Q, h_witness_exists_2, hQ.over.symm⟩

private lemma frobenius_character_value (χ : Gal(L/K) →* ℂˣ) (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    (σ : Gal(L/K)) (hσ : IsArithFrobAt (𝓞 K) σ Q)
    (h : (smooth_sum_bound_property.choose_artin_l_function target_structure_instance_3 χ).toFun (Q.under (𝓞 K)) ≠ 0 ∨ Q.inertia Gal(L/K) = ⊥) :
    (smooth_sum_bound_property.choose_artin_l_function target_structure_instance_3 χ).toFun (Q.under (𝓞 K)) = (χ σ : ℂ) := by
  have hs := (target_structure_instance_3 K L χ).choose_spec.1 Q σ hσ
  change (smooth_sum_bound_property.choose_artin_l_function target_structure_instance_3 χ).toFun _ = _ at hs
  split_ifs at hs with hc
  · exact hs
  · exfalso
    rcases h with h | h
    · exact h hs
    · apply hc
      intro g hg
      rw [h, Subgroup.mem_bot] at hg
      simp [hg]

theorem abelian_l_function_frobenius (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (χ : Gal(L/K) →* ℂˣ) (p : Ideal (𝓞 K)) (hp : p.IsMaximal)
    (h_diff_det_hyp : ¬ artin_l_frobenius.has_ramification_above K L p) :
    (smooth_sum_bound_property.choose_artin_l_function target_structure_instance_3 χ).toFun p = (χ (artin_l_frobenius.up_one_order_equiv K L p) : ℂ) := by
  obtain ⟨Q, h_witness_exists_2, hQ⟩ := maximal_ideal_lies_over (L := L) p hp
  have := h_witness_exists_2
  have opaque_X_property_from_group_data := artin_l_frobenius.inertia_trivial_unramified_artin_l_frobenius h_diff_det_hyp Q hQ
  have hfr := artin_l_frobenius.unramified_frobenius_is_arith_frob hab hp h_diff_det_hyp Q hQ
  have h := frobenius_character_value χ Q _ hfr (Or.inr opaque_X_property_from_group_data)
  rw [hQ] at h
  exact h

theorem abelian_galois_char_modulus_bound (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (χ : Gal(L/K) →* ℂˣ) (p : Ideal (𝓞 K)) (hp : p.IsMaximal)
    (hle : (smooth_sum_bound_property.choose_artin_l_function target_structure_instance_3 χ).modulus ≤ p) : artin_l_frobenius.has_ramification_above K L p := by
  by_contra h_diff_det_hyp
  have kernel_nonzero_2 : p ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hp (RingOfIntegers.not_isField K)
  have h1 := abelian_l_function_frobenius hab χ p hp h_diff_det_hyp
  have h0 : (smooth_sum_bound_property.choose_artin_l_function target_structure_instance_3 χ).toFun p ≠ 0 := by
    rw [h1]
    exact Units.ne_zero _
  have hcop : IsCoprime p (smooth_sum_bound_property.choose_artin_l_function target_structure_instance_3 χ).modulus := by
    by_contra h
    exact h0 (((smooth_sum_bound_property.choose_artin_l_function target_structure_instance_3 χ).eq_zero_iff p kernel_nonzero_2).2 h)
  rw [Ideal.isCoprime_iff_sup_eq, sup_eq_left.2 hle] at hcop
  exact hp.ne_top hcop

theorem character_value_order_divides_n {n : ℕ} (hn : ∀ σ : Gal(L/K), σ ^ n = 1) (χ : Gal(L/K) →* ℂˣ)
    (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) (hcop : IsCoprime I (smooth_sum_bound_property.choose_artin_l_function target_structure_instance_3 χ).modulus) :
    (smooth_sum_bound_property.choose_artin_l_function target_structure_instance_3 χ).toFun I ^ n = 1 := by
  set c := smooth_sum_bound_property.choose_artin_l_function (K := K) (L := L) target_structure_instance_3 χ
  have hprime : ∀ p : Ideal (𝓞 K), p.IsMaximal → c.toFun p ≠ 0 → c.toFun p ^ n = 1 := by
    intro p hp hp0
    obtain ⟨Q, h_witness_exists_2, hQ⟩ := maximal_ideal_lies_over (L := L) p hp
    have := h_witness_exists_2
    obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(L/K) Q
    have h := frobenius_character_value χ Q σ hσ (Or.inl (by rw [hQ]; exact hp0))
    rw [hQ] at h
    rw [h, ← Units.val_pow_eq_pow_val, ← map_pow, hn, map_one, Units.val_one]
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hI
  | h₂ x hx =>
    rw [Ideal.isUnit_iff] at hx
    rw [hx, c.map_top, one_pow]
  | h₃ a p ha hp ih =>
    have hpa : IsCoprime p c.modulus := IsCoprime.of_mul_left_left hcop
    have h_idempotent_9 : IsCoprime a c.modulus := IsCoprime.of_mul_left_right hcop
    have hp0 : p ≠ ⊥ := hp.ne_zero
    have pm_intertwining : p.IsMaximal :=
      Ideal.IsPrime.isMaximal ((Ideal.prime_iff_isPrime hp0).1 hp) hp0
    have hcp : c.toFun p ≠ 0 := fun h => ((c.eq_zero_iff p hp0).1 h) hpa
    rw [c.map_mul, mul_pow, hprime p pm_intertwining hcp, ih ha h_idempotent_9, one_mul]

end

end invariant_function_structure.hecke_characters_and_lseries.covering_map_topology
