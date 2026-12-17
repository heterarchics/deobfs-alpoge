import Mathlib
import Proofs.weierstrass_elliptic_functions

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.weierstrass_p_lattice_differentiation

open elliptic_torsion_conjecture.weierstrass_period_bounds elliptic_torsion_conjecture.weierstrass_period_bounds.Z

theorem ring_krull_dim_eq_eight : ringKrullDim hermitian_complex_structure = 8 := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  simp

theorem minimal_prime_element_existence {R : Type} [CommRing R] [IsNoetherianRing R] (I p : Ideal R)
    (hp : p ∈ I.minimalPrimes) : ∃ e : R, e ∉ p ∧ ∃ c : ℕ, Ideal.span {e} * p ^ c ≤ I := by
  classical
  have hpP : p.IsPrime := hp.1.1
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing R I
  let S := hfin.toFinset.erase p
  let A : Ideal R := S.inf id
  have hA : ¬ A ≤ p := by
    intro h
    obtain ⟨q, hq, hqp⟩ := (Ideal.IsPrime.inf_le' hpP).1 h
    have hq' := Finset.mem_erase.1 hq
    have hqm : q ∈ I.minimalPrimes := hfin.mem_toFinset.1 hq'.2
    exact hq'.1 (le_antisymm hqp (hp.2 hqm.1 hqp))
  obtain ⟨e, h_result_16, hep⟩ := SetLike.not_le_iff_exists.1 hA
  obtain ⟨c, hc⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (le_refl I.radical)
    (IsNoetherian.noetherian I.radical)
  refine ⟨e ^ c, fun h => hep (hpP.mem_of_pow_mem _ h), c, ?_⟩
  rw [← Ideal.span_singleton_pow, ← mul_pow]
  refine le_trans (Ideal.pow_right_mono ?_ c) hc
  rw [← Ideal.sInf_minimalPrimes]
  refine le_sInf fun q hq => ?_
  by_cases hqp : q = p
  · subst hqp
    exact Ideal.mul_le_right
  · have q_in_set : q ∈ S := Finset.mem_erase.2 ⟨hqp, hfin.mem_toFinset.2 hq⟩
    refine le_trans (Ideal.mul_le_left (I := Ideal.span {e}) (J := p)) ?_
    rw [Ideal.span_singleton_le_iff_mem]
    exact (Finset.inf_le q_in_set : A ≤ id q) h_result_16

theorem error_bound_for_injective_evaluation (I : ℕ → Ideal hermitian_complex_structure) (q : Ideal hermitian_complex_structure) (hmono : ∀ r < 9, I r ≤ I (r + 1))
    (ht_result : ∀ r < 9, ¬ ∃ p : Ideal hermitian_complex_structure, p ∈ (I r).minimalPrimes ∧ I (r + 1) ≤ p ∧ p ≤ q) :
    ∀ n ≤ 9, ∀ P ∈ (I n).minimalPrimes, P ≤ q →
      ∃ s : LTSeries (PrimeSpectrum hermitian_complex_structure), s.length = n ∧ s.last.asIdeal = P := by
  intro n
  induction n with
  | zero =>
    intro _ P hP _
    exact ⟨RelSeries.singleton _ ⟨P, hP.1.1⟩, rfl, rfl⟩
  | succ n ih =>
    intro hn P hP h_pow_bound_3
    have : P.IsPrime := hP.1.1
    obtain ⟨P', hP', h_witness_52⟩ :=
      Ideal.exists_minimalPrimes_le ((hmono n (by omega)).trans hP.1.2)
    by_cases heq : P' = P
    · exact absurd ⟨P', hP', heq ▸ hP.1.2, h_witness_52.trans h_pow_bound_3⟩ (ht_result n (by omega))
    · obtain ⟨s, hs, group_action_jet_smoothness⟩ := ih (by omega) P' hP' (h_witness_52.trans h_pow_bound_3)
      have hlt : s.last < ⟨P, hP.1.1⟩ := by
        change s.last.asIdeal < P
        rw [group_action_jet_smoothness]
        exact lt_of_le_of_ne h_witness_52 heq
      exact ⟨s.snoc ⟨P, hP.1.1⟩ hlt, by simp [hs], by simp⟩

end elliptic_torsion_conjecture.weierstrass_period_bounds.weierstrass_p_lattice_differentiation

namespace elliptic_torsion_conjecture.weierstrass_period_bounds

open elliptic_torsion_conjecture.weierstrass_period_bounds.weierstrass_p_lattice_differentiation

theorem approximable_class_axioms_instance : elliptic_torsion_conjecture.weierstrass_period_bounds.Z.ideal_chain_property := by
  intro I q hq hmono h_sub_ne_zero
  by_contra hno
  have ht_result : ∀ r < 9, ¬ ∃ p : Ideal hermitian_complex_structure, p ∈ (I r).minimalPrimes ∧ I (r + 1) ≤ p ∧ p ≤ q := by
    rintro r hr ⟨p, hp, h1, h2⟩
    obtain ⟨e, he, c, hc⟩ := minimal_prime_element_existence (I r) p hp
    exact hno ⟨r, hr, p, hp.1.1, h1, h2, e, he, c, hc⟩
  obtain ⟨P, hP, h_pow_bound_3⟩ := Ideal.exists_minimalPrimes_le h_sub_ne_zero
  obtain ⟨s, hs, -⟩ := error_bound_for_injective_evaluation I q hmono ht_result 9 le_rfl P hP h_pow_bound_3
  have h := Order.LTSeries.length_le_krullDim s
  rw [hs] at h
  have z_sub_x_ne_zero : Order.krullDim (PrimeSpectrum hermitian_complex_structure) = 8 := ring_krull_dim_eq_eight
  rw [z_sub_x_ne_zero] at h
  exact absurd h (by decide)

end elliptic_torsion_conjecture.weierstrass_period_bounds
