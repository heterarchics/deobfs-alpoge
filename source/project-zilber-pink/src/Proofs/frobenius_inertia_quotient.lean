import Mathlib
import Proofs.hecke_character_lseries
import Proofs.height_one_rh_property
import Proofs.artin_l_function_characters
import Proofs.character_sum_group

namespace invariant_function_structure
namespace artin_l_function_frobenius

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

private theorem arith_frob_quotient_power {σ : Gal(L/K)} {Q : Ideal (𝓞 L)}
    (hσ : IsArithFrobAt (𝓞 K) σ Q) (j : ℕ) (x : 𝓞 L) :
    Ideal.Quotient.mk Q ((σ ^ j) • x) =
      Ideal.Quotient.mk Q x ^ (Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) ^ j) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_smul, pow_succ, pow_mul, ← ih]
    exact hσ.mk_apply _

private theorem frob_power_in_inertia_iff {σ : Gal(L/K)} {Q : Ideal (𝓞 L)}
    [Q.IsMaximal] (hσ : IsArithFrobAt (𝓞 K) σ Q) (j : ℕ) :
    σ ^ j ∈ Q.inertia Gal(L/K) ↔ Q.inertiaDeg (𝓞 K) ∣ j := by
  have pm_intertwining : (Q.under (𝓞 K)).IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal Q
  let : Field (𝓞 K ⧸ Q.under (𝓞 K)) := Ideal.Quotient.field _
  let : Field (𝓞 L ⧸ Q) := Ideal.Quotient.field Q
  let : Fintype (𝓞 K ⧸ Q.under (𝓞 K)) := Fintype.ofFinite _
  have : Q.LiesOver (Q.under (𝓞 K)) := ⟨rfl⟩
  rw [Ideal.inertiaDeg_eq_of_isMaximal (Q.under (𝓞 K)) Q,
    ← FiniteField.orderOf_frobeniusAlgHom (𝓞 K ⧸ Q.under (𝓞 K)) (𝓞 L ⧸ Q),
    orderOf_dvd_iff_pow_eq_one, Ideal.mem_inertia]
  constructor
  · intro h
    refine AlgHom.ext fun y => ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, AlgHom.one_apply,
      ← Nat.card_eq_fintype_card]
    beta_reduce
    rw [← arith_frob_quotient_power hσ]
    exact Ideal.Quotient.eq.2 (h x)
  · intro h x
    rw [← Ideal.Quotient.eq, arith_frob_quotient_power hσ, Nat.card_eq_fintype_card]
    have := DFunLike.congr_fun h (Ideal.Quotient.mk Q x)
    rwa [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, AlgHom.one_apply] at this

open scoped Classical in
theorem frobenius_sum_formula (hr : Artin_from_Hecke) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (v : HeightOneSpectrum (𝓞 K)) {j : ℕ} (hj : 1 ≤ j) :
    ∑ ψ ∈ all_characters_finset K L, (choose_artin_l_function hr ψ).toFun v.asIdeal ^ j =
      if v.asIdeal.inertiaDegIn (𝓞 L) ∣ j then
        (((v.asIdeal.primesOver (𝓞 L)).ncard * v.asIdeal.inertiaDegIn (𝓞 L) : ℕ) : ℂ) else 0 := by
  set p := v.asIdeal
  have : p.IsMaximal := v.isPrime.isMaximal v.ne_bot
  obtain ⟨Q, h_q_maximal, hQp⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) p
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(L/K) Q
  have under_eq_p'' : Q.under (𝓞 K) = p := (Ideal.LiesOver.over (P := Q) (p := p)).symm
  have complex_sign_to_zmod2 : ∀ ψ : Gal(L/K) →* ℂˣ, (choose_artin_l_function hr ψ).toFun p =
      if ∀ g ∈ Q.inertia Gal(L/K), ψ g = 1 then ((ψ σ : ℂˣ) : ℂ) else 0 := by
    intro ψ
    rw [← under_eq_p'']
    exact (hr K L ψ).choose_spec.1 Q σ hσ
  have hsum : ∑ ψ ∈ all_characters_finset K L, (choose_artin_l_function hr ψ).toFun p ^ j =
      ∑ ψ ∈ all_characters_finset K L, (if ∀ g ∈ Q.inertia Gal(L/K), ψ g = 1 then
        ((ψ (σ ^ j) : ℂˣ) : ℂ) else 0) := by
    refine Finset.sum_congr rfl fun ψ _ => ?_
    rw [complex_sign_to_zmod2]
    split_ifs
    · simp [map_pow]
    · exact zero_pow (by omega)
  rw [hsum]
  have h_trace_zero := sum_trivial_characters_on_subgroup hab (Q.inertia Gal(L/K)) (σ ^ j)
  trans (if σ ^ j ∈ Q.inertia Gal(L/K) then
    ((Nat.card Gal(L/K) / Nat.card (Q.inertia Gal(L/K)) : ℕ) : ℂ) else 0)
  · convert h_trace_zero
    ext ψ
    simp [all_characters_finset]
  have total_coeff_degree : p.inertiaDegIn (𝓞 L) = Q.inertiaDeg (𝓞 K) :=
    Ideal.inertiaDegIn_eq_inertiaDeg p Q Gal(L/K)
  by_cases hf : p.inertiaDegIn (𝓞 L) ∣ j
  · rw [ite_eq_left ((frob_power_in_inertia_iff hσ j).2 (total_coeff_degree ▸ hf)), ite_eq_left hf]
    congr 1
    have key := Ideal.ncard_primesOver_mul_card_inertia_mul_finrank (G := Gal(L/K)) p Q
    rw [← total_coeff_degree] at key
    have hI : 0 < Nat.card (Q.inertia Gal(L/K)) := Nat.card_pos
    rw [← key, mul_right_comm, Nat.mul_div_cancel _ hI]
  · rw [ite_eq_right (fun h => hf (total_coeff_degree ▸ (frob_power_in_inertia_iff hσ j).1 h)), ite_eq_right hf]

end

end artin_l_function_frobenius
end invariant_function_structure
