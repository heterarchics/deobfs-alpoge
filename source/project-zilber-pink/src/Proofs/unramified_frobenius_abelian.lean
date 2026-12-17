import Mathlib
import Proofs.hecke_character_lseries
import Proofs.hecke_frobenius_ideals

namespace invariant_function_structure

namespace artin_l_frobenius

open NumberField NumberField.InfinitePlace

noncomputable section

theorem arith_frob_eq_frobenius {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (hab : ∀ a b : Gal(L/K), a * b = b * a) (Q : Ideal (𝓞 L))
    [Q.IsMaximal] (opaque_X_property_from_group_data : Q.inertia Gal(L/K) = ⊥) (σ : Gal(L/K)) (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    main_conclusion_under_induction K L (Q.under (𝓞 K)) = σ := by
  classical
  have hex : ∃ σ : Gal(L/K), ∃ Q' : Ideal (𝓞 L), Q'.IsMaximal ∧ Q'.under (𝓞 K) = Q.under (𝓞 K) ∧
      IsArithFrobAt (𝓞 K) σ Q' := ⟨σ, Q, inferInstance, rfl, hσ⟩
  rw [main_conclusion_under_induction, dite_cond_eq_true (eq_true hex)]
  obtain ⟨Q', h_q_exists_5, q_prime_prop, hσ'⟩ := hex.choose_spec
  have hQp : Q.IsPrime := Ideal.IsMaximal.isPrime inferInstance
  have q_prime : Q'.IsPrime := h_q_exists_5.isPrime
  open scoped Pointwise in
  obtain ⟨τ, hτ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 K) (𝓞 L) Gal(L/K) Q Q'
    q_prime_prop.symm
  open scoped Pointwise in
  have hc : IsArithFrobAt (𝓞 K) (τ * σ * τ⁻¹) (τ • Q) := hσ.conj τ
  have hcs : τ * σ * τ⁻¹ = σ := by rw [hab τ σ, mul_inv_cancel_right]
  rw [hcs, ← hτ] at hc
  have hmem := hσ'.mul_inv_mem_inertia hc
  open scoped Pointwise in
  have torsion_pow_bound : Q'.inertia Gal(L/K) = ⊥ := by
    rw [hτ, Ideal.inertia_smul, opaque_X_property_from_group_data, Subgroup.map_bot]
  rw [torsion_pow_bound, Subgroup.mem_bot, mul_inv_eq_one] at hmem
  exact hmem

theorem inertia_trivial_unramified_artin_l_frobenius {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] {p : Ideal (𝓞 K)} (hp : ¬ has_ramification_above K L p)
    (Q : Ideal (𝓞 L)) [Q.IsMaximal] (hQ : Q.under (𝓞 K) = p) : Q.inertia Gal(L/K) = ⊥ := by
  by_contra h
  exact hp ⟨Q, inferInstance, hQ, h⟩

theorem unramified_frobenius_is_arith_frob {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (hab : ∀ a b : Gal(L/K), a * b = b * a) {p : Ideal (𝓞 K)}
    (hp : p.IsMaximal) (h_diff_det_hyp : ¬ has_ramification_above K L p) (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    (hQ : Q.under (𝓞 K) = p) : IsArithFrobAt (𝓞 K) (main_conclusion_under_induction K L p) Q := by
  have hQp : Q.IsPrime := Ideal.IsMaximal.isPrime inferInstance
  have : Finite ((𝓞 L) ⧸ Q) := inferInstance
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(L/K) Q
  have opaque_X_property_from_group_data := inertia_trivial_unramified_artin_l_frobenius h_diff_det_hyp Q hQ
  subst hQ
  rw [arith_frob_eq_frobenius hab Q opaque_X_property_from_group_data σ hσ]
  exact hσ

end

end artin_l_frobenius

end invariant_function_structure
