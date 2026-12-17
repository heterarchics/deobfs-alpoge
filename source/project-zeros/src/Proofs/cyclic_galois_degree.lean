import Mathlib
import Proofs.hecke_character_lseries
import Proofs.height_one_rh_property
import Proofs.hecke_frobenius_ideals
import Proofs.congruence_norm_subgroups
import Proofs.kummer_subgroup_structure
import Proofs.conductor_degree_bound
import Proofs.galois_ideal_splitting

namespace invariant_function_structure.hecke_characters_and_lseries.covering_map_topology

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]


private theorem ideal_norm_surjection_cyclic_galois [IsGalois K L] (hcyc : IsCyclic Gal(L/K))
    (h_diff_det_hyp : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ artin_l_frobenius.has_ramification_above K L p)
    (S : Finset (Ideal (𝓞 K)))
    (h_coeff_product : ∀ p ∈ S, artin_l_frobenius.up_one_order_equiv K L p = 1) (J : Ideal (𝓞 K)) :
    J ≠ ⊥ → (∀ Q : Ideal (𝓞 K), Q.IsMaximal → J ≤ Q → Q ∈ S) →
      ∃ B : Ideal (𝓞 L), B ≠ ⊥ ∧ Ideal.relNorm (𝓞 K) B = J := by
  have hab : ∀ a b : Gal(L/K), a * b = b * a := by
    intro a b
    have := hcyc
    exact (IsCyclic.commGroup (α := Gal(L/K))).mul_comm a b
  induction J using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro h; exact absurd rfl h
  | h₂ x hx =>
    intro _ _
    refine ⟨⊤, top_ne_bot, ?_⟩
    rw [Ideal.relNorm_top, Ideal.isUnit_iff.mp hx]
  | h₃ a p ha hp ih =>
    intro hpa hsupp
    have hp0 : p ≠ ⊥ := hp.ne_zero
    have p_is_maximal : p.IsMaximal :=
      ((Ideal.prime_iff_isPrime hp0).mp hp).isMaximal hp0
    have hpS : p ∈ S := hsupp p p_is_maximal Ideal.mul_le_left
    obtain ⟨P, _, _, hP⟩ := artin_l_frobenius.maximal_ideal_splitting_galois hab p_is_maximal (h_diff_det_hyp p p_is_maximal)
      (h_coeff_product p hpS)
    obtain ⟨galois_orbit_integer_forms, h_second_component_7, h_sq_eq⟩ := ih ha (fun Q hQ hle => hsupp Q hQ (le_trans Ideal.mul_le_right hle))
    have hP0 : P ≠ ⊥ := by
      rintro rfl
      rw [Ideal.relNorm_bot] at hP
      exact hp0 hP.symm
    refine ⟨P * galois_orbit_integer_forms, mul_ne_zero hP0 h_second_component_7, ?_⟩
    rw [map_mul, hP, h_sq_eq]

theorem scalar_irreducible_dim_one [IsGalois K L] (hcyc : IsCyclic Gal(L/K))
    (hK : ∀ v : InfinitePlace K, v.IsComplex)
    (h_diff_det_hyp : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ artin_l_frobenius.has_ramification_above K L p)
    (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : artin_l_frobenius.congruence_subgroups_units.ideal_divisibility_property K (· ∈ S)) (h_coeff_product : ∀ p ∈ S, artin_l_frobenius.up_one_order_equiv K L p = 1) :
    Module.finrank K L = 1 := by
  obtain ⟨m₀, hm₀, log_height_division_bound, hle⟩ := artin_l_frobenius.conductor_degree_bound_base_case K L hcyc
  have m_zero_is_top : m₀ = ⊤ := by
    by_contra h
    obtain ⟨p, hp, hle'⟩ := Ideal.exists_le_maximal m₀ h
    exact h_diff_det_hyp p hp ((log_height_division_bound p hp).mp hle')
  have h1 := hle ⊤ top_ne_bot (le_of_eq m_zero_is_top.symm)
  have ball_bounded_prop : ∀ a : 𝓞 K, a ≠ 0 → artin_l_frobenius.totally_positive_mod_m K L ⊤ a := by
    intro a ha
    refine ⟨ha, Submodule.mem_top, ?_⟩
    intro v _
    exact absurd v.2 (not_isReal_iff_isComplex.mpr (hK v.1))
  have hcop : ∀ B : Ideal (𝓞 L), IsCoprime B ((⊤ : Ideal (𝓞 K)).map (algebraMap (𝓞 K) (𝓞 L))) := by
    intro B
    rw [Ideal.map_top, ← Ideal.one_eq_top]
    exact isCoprime_one_right
  have htop : (⊤ : Ideal (𝓞 K)) ≠ ⊥ ∧ IsCoprime (⊤ : Ideal (𝓞 K)) ⊤ := by
    refine ⟨top_ne_bot, ?_⟩
    rw [← Ideal.one_eq_top]
    exact isCoprime_one_right
  have h2 : artin_l_frobenius.equiv_class_count K L ⊤ ≤ 1 := by
    unfold artin_l_frobenius.equiv_class_count
    have key : ∀ I : artin_l_frobenius.nonzero_coprime_ideals K ⊤, artin_l_frobenius.equiv_ideal_relation K L ⊤ I.1 ⊤ := by
      intro I
      obtain ⟨J, a, b, ha, hb, left_kernel_of_one_minus_eps, heq, hsupp⟩ := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat I.1 I.2.1
      obtain ⟨B, hB0, hB⟩ := ideal_norm_surjection_cyclic_galois hcyc h_diff_det_hyp S h_coeff_product J left_kernel_of_one_minus_eps hsupp
      refine ⟨a, b, ⊤, B, ball_bounded_prop a ha, ball_bounded_prop b hb, top_ne_bot, hB0, hcop ⊤, hcop B, ?_⟩
      rw [Ideal.relNorm_top, hB, Ideal.mul_top (Ideal.span {a}), Ideal.mul_top (Ideal.span {b} * J), heq]
    have hsub : Subsingleton
        (Quot fun I J : artin_l_frobenius.nonzero_coprime_ideals K ⊤ => artin_l_frobenius.equiv_ideal_relation K L ⊤ I.1 J.1) := by
      constructor
      intro x y
      induction x using Quot.ind with
      | mk I =>
        induction y using Quot.ind with
        | mk J =>
          have e1 : Quot.mk _ I = Quot.mk (fun I J : artin_l_frobenius.nonzero_coprime_ideals K ⊤ => artin_l_frobenius.equiv_ideal_relation K L ⊤ I.1 J.1)
              ⟨⊤, htop⟩ := Quot.sound (key I)
          have e2 : Quot.mk _ J = Quot.mk (fun I J : artin_l_frobenius.nonzero_coprime_ideals K ⊤ => artin_l_frobenius.equiv_ideal_relation K L ⊤ I.1 J.1)
              ⟨⊤, htop⟩ := Quot.sound (key J)
          rw [e1, e2]
    have : Finite
        (Quot fun I J : artin_l_frobenius.nonzero_coprime_ideals K ⊤ => artin_l_frobenius.equiv_ideal_relation K L ⊤ I.1 J.1) :=
      Finite.of_subsingleton
    exact Finite.card_le_one_iff_subsingleton.mpr hsub
  have h3 := Module.finrank_pos (R := K) (M := L)
  omega

end

end invariant_function_structure.hecke_characters_and_lseries.covering_map_topology
