import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik
import Proofs.dedekind_zeta_functional_eq
import Proofs.artin_l_function_characters
import Proofs.inertia_galois_sum
import Proofs.character_orthogonality

namespace invariant_function_structure
namespace artin_l_function_frobenius

open NumberField IsDedekindDomain

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

omit [NumberField L] [IsGalois K L] in
private theorem exists_lies_over_height_one (v : HeightOneSpectrum (𝓞 K)) :
    ∃ Q : Ideal (𝓞 L), Q.IsMaximal ∧ Q.under (𝓞 K) = v.asIdeal := by
  have : v.asIdeal.IsMaximal := v.isMaximal
  obtain ⟨Q, hQ, hl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) v.asIdeal
  exact ⟨Q, hQ, (Ideal.over_def Q v.asIdeal).symm⟩

private theorem arithmetic_frobenius_exists (Q : Ideal (𝓞 L)) (hQ : Q.IsMaximal) :
    ∃ σ' : Gal(L/K), IsArithFrobAt (𝓞 K) σ' Q := by
  have := hQ
  exact IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(L/K) Q

open scoped Classical in
private theorem frobenius_trace_formula_inert (hr : Artin_from_Hecke) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (v : HeightOneSpectrum (𝓞 K)) (k : ℕ) (hk : 1 ≤ k) (Q : Ideal (𝓞 L))
    (h_witness_exists_2 : Q.IsMaximal) (hQ : Q.under (𝓞 K) = v.asIdeal) (σ' : Gal(L/K))
    (hσ' : IsArithFrobAt (𝓞 K) σ' Q) :
    inertia_galois_sum hr σ v k = if σ⁻¹ * σ' ^ k ∈ Q.inertia Gal(L/K) then
      (Nat.card (Gal(L/K) ⧸ Q.inertia Gal(L/K)) : ℂ) else 0 := by
  have := h_witness_exists_2
  have hc : ∀ ψ : Gal(L/K) →* ℂˣ, (choose_artin_l_function hr ψ).toFun v.asIdeal =
      if ∀ g ∈ Q.inertia Gal(L/K), ψ g = 1 then ((ψ σ' : ℂˣ) : ℂ) else 0 := by
    intro ψ
    rw [← hQ]
    exact (hr K L ψ).choose_spec.1 Q σ' hσ'
  unfold inertia_galois_sum all_characters_finset
  rw [← orthogonality_relation_characters hab (Q.inertia Gal(L/K)) (σ⁻¹ * σ' ^ k)]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  rw [hc ψ, character_conjugate_is_inverse]
  split_ifs with h
  · simp [map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val]
  · rw [zero_pow (by omega), mul_zero]

theorem ramified_not_fixed_by_frobenius {v : HeightOneSpectrum (𝓞 K)} (boolean_component_weight : v ∈ ramified_primes_set K L)
    (τ : Gal(L/K)) : v ∉ arith_frob_set τ := by
  rintro ⟨Q, h_witness_exists_2, hQ, hI, -⟩
  exact boolean_component_weight Q h_witness_exists_2 hQ hI

open scoped Classical in
theorem frobenius_trace_formula_unramified (hr : Artin_from_Hecke) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (v : HeightOneSpectrum (𝓞 K)) {k : ℕ} (hk : 1 ≤ k) (boolean_component_weight : v ∉ ramified_primes_set K L) :
    inertia_galois_sum hr σ v k =
      if ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ arith_frob_set τ then (Nat.card Gal(L/K) : ℂ) else 0 := by
  obtain ⟨Q, h_witness_exists_2, hQ, hI⟩ : ∃ Q : Ideal (𝓞 L), Q.IsMaximal ∧ Q.under (𝓞 K) = v.asIdeal ∧
      Q.inertia Gal(L/K) = ⊥ := by
    by_contra kernel_nonzero
    push Not at kernel_nonzero
    exact boolean_component_weight fun Q hm hu => kernel_nonzero Q hm hu
  obtain ⟨σ', hσ'⟩ := arithmetic_frobenius_exists (K := K) Q h_witness_exists_2
  rw [frobenius_trace_formula_inert hr hab σ v k hk Q h_witness_exists_2 hQ σ' hσ', hI]
  have hcard : Nat.card (Gal(L/K) ⧸ (⊥ : Subgroup Gal(L/K))) = Nat.card Gal(L/K) := by
    rw [← Subgroup.index_eq_card, Subgroup.index_bot]
  rw [hcard]
  have key : σ⁻¹ * σ' ^ k ∈ (⊥ : Subgroup Gal(L/K)) ↔
      ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ arith_frob_set τ := by
    rw [Subgroup.mem_bot, inv_mul_eq_one]
    constructor
    · intro h
      exact ⟨σ', h.symm, Q, h_witness_exists_2, hQ, hI, hσ'⟩
    · rintro ⟨τ, hτ, Q', h_nat_degree_2, hQ', hI', h_tau_6⟩
      have := h_witness_exists_2
      have := h_nat_degree_2
      have : v.asIdeal.IsMaximal := v.isMaximal
      have : Q.LiesOver v.asIdeal := ⟨hQ.symm⟩
      have : Q'.LiesOver v.asIdeal := ⟨hQ'.symm⟩
      obtain ⟨g, hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal Q Q' Gal(L/K)
      have h1 := hσ'.conj g
      rw [hg, hab g σ', mul_assoc, mul_inv_cancel, mul_one] at h1
      have h2 := h_tau_6.mul_inv_mem_inertia h1
      rw [hI', Subgroup.mem_bot, mul_inv_eq_one] at h2
      subst h2
      exact hτ.symm
  simp only [key]

theorem frobenius_trace_bounds (hr : Artin_from_Hecke) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (v : HeightOneSpectrum (𝓞 K)) {k : ℕ} (hk : 1 ≤ k) (boolean_component_weight : v ∈ ramified_primes_set K L) :
    (inertia_galois_sum hr σ v k).im = 0 ∧ 0 ≤ (inertia_galois_sum hr σ v k).re ∧
      (inertia_galois_sum hr σ v k).re ≤ (Nat.card Gal(L/K) : ℝ) / 2 := by
  obtain ⟨Q, h_witness_exists_2, hQ⟩ := exists_lies_over_height_one (L := L) v
  obtain ⟨σ', hσ'⟩ := arithmetic_frobenius_exists (K := K) Q h_witness_exists_2
  have kernel_nonzero := boolean_component_weight Q h_witness_exists_2 hQ
  rw [frobenius_trace_formula_inert hr hab σ v k hk Q h_witness_exists_2 hQ σ' hσ']
  have hmul : Nat.card (Q.inertia Gal(L/K)) * Nat.card (Gal(L/K) ⧸ Q.inertia Gal(L/K)) =
      Nat.card Gal(L/K) := by
    rw [← Subgroup.index_eq_card]
    exact Subgroup.card_mul_index _
  have h2 : 2 ≤ Nat.card (Q.inertia Gal(L/K)) := (Subgroup.one_lt_card_iff_ne_bot _).mpr kernel_nonzero
  split_ifs
  · refine ⟨Complex.natCast_im _, by simp, ?_⟩
    rw [Complex.natCast_re, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have : Nat.card (Gal(L/K) ⧸ Q.inertia Gal(L/K)) * 2 ≤ Nat.card Gal(L/K) := by
      rw [← hmul]
      nlinarith [h2]
    exact_mod_cast this
  · simp
    positivity

end

end artin_l_function_frobenius
end invariant_function_structure
