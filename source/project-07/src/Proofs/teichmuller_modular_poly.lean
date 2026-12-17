module
public import Proofs.frobenius_polynomial_vanishing
public import Proofs.modular_permutation
public import Proofs.complex_automorphism_extension
public import Proofs.qseries_summability

@[expose] public section
namespace valuation_height_bounds_4

open UpperHalfPlane

private lemma teichmuller_power_equals_std_add_char (p : ℕ) [NeZero p] (n : ℕ) :
    std_add_char_zmod p ^ n = ZMod.stdAddChar (n : ZMod p) := by
  rw [std_add_char_zmod, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]

private lemma l_neq_p_implies_nonzero_in_zmod {p l : ℕ} [Fact p.Prime] (hl : l.Prime) (ring_equiv_mul_div_identity : l ≠ p) :
    (l : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => ring_equiv_mul_div_identity ((Nat.prime_dvd_prime_iff_eq Fact.out hl).mp h).symm

private lemma scaled_nonzero_vector_nonzero {p : ℕ} [Fact p.Prime] {u : ZMod p} (hu : u ≠ 0)
    {a : Fin 2 → ZMod p} (ha : a ≠ 0) : ![a 0, u * a 1] ≠ 0 := by
  intro h
  apply ha
  have h0 : a 0 = 0 := by simpa using congrFun h 0
  have h1 : a 1 = 0 := by simpa [hu] using congrFun h 1
  funext i
  fin_cases i <;> simp [h0, h1]

theorem modular_polynomial_construction (hW : theta_modular_covariance) (hE : existence_of_beta_sequence_valuation_height_bounds_5)
    (hG : galois_compatibility_of_beta_valuation_height_bounds_5) (k : Fin 3) (p l : ℕ) [Fact p.Prime] (hl : l.Prime) (ring_equiv_mul_div_identity : l ≠ p) :
    all_coeffs_qexp_in_subgroup p (scalar_mul_add_subgroup (cyclotomic_subring p) l) fun τ =>
      ∏ b : Fin l, (MvPolynomial.X none -
        ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0),
          MvPolynomial.X (some a) * MvPolynomial.C (scaled_eisenstein_series_component k p
            (((congruence_matrix_family l (some b)).map ((↑) : ℤ → ZMod p)).mulVec a) (farey_transform l (some b) τ))) -
        (MvPolynomial.X none ^ l - ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0),
          MvPolynomial.X (some a) ^ l * MvPolynomial.C (scaled_eisenstein_series_component k p ((l : ZMod p) • a) τ)) := by
  classical
  have hu : (l : ZMod p) ≠ 0 := l_neq_p_implies_nonzero_in_zmod hl ring_equiv_mul_div_identity
  obtain ⟨e, he⟩ := modular_transformation_permutation hW k p l hl ring_equiv_mul_div_identity
  obtain ⟨σ, hσ⟩ := exists_automorphism_powering_root_of_unity p l
    ((Nat.coprime_primes hl Fact.out).mpr ring_equiv_mul_div_identity)
  have hσ' : σ (std_add_char_zmod p) = std_add_char_zmod p ^ (l : ZMod p).val := by
    rw [hσ, teichmuller_power_equals_std_add_char, teichmuller_power_equals_std_add_char, ZMod.natCast_zmod_val]
  have hex : ∀ a : Fin 2 → ZMod p, ∃ β : ℕ → ℂ, a ≠ 0 → (∀ n, β n ∈ cyclotomic_subring p) ∧
      qparam_expansion_property p p (scaled_eisenstein_series_component k p ![a 0, (l : ZMod p) * a 1]) β := by
    intro a
    by_cases ha : a = 0
    · exact ⟨0, fun h => (h ha).elim⟩
    · obtain ⟨β, hβ, h_final_2⟩ := hE k p _ (scaled_nonzero_vector_nonzero hu ha)
      exact ⟨β, fun _ => ⟨hβ, h_final_2⟩⟩
  choose c hc using hex
  have l_ne_one : 1 ≤ l := hl.one_lt.le
  have hA : p + (l - 1) * p = l * p := by
    have hl' : l = l - 1 + 1 := by omega
    conv_rhs => rw [hl']
    ring
  let c' : (Fin 2 → ZMod p) → ℕ → ℂ := fun a n =>
    if (l - 1) * p ≤ n then c a (n - (l - 1) * p) else 0
  have hc' : ∀ a ∈ (Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0)),
      ∀ n, c' a n ∈ cyclotomic_subring p := by
    intro a ha n
    have ha' : a ≠ 0 := (Finset.mem_filter.mp ha).2
    simp only [c']
    split_ifs
    · exact (hc a ha').1 _
    · exact (cyclotomic_subring p).zero_mem
  have hF : ∀ a ∈ (Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0)),
      qparam_expansion_property p (l * p) (scaled_eisenstein_series_component k p ![a 0, (l : ZMod p) * a 1]) (c' a) := by
    intro a ha
    have h := ((hc a (Finset.mem_filter.mp ha).2).2).shift_beta_preserves_modular_form ((l - 1) * p)
    rwa [hA] at h
  have hH : ∀ a ∈ (Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0)),
      qparam_expansion_property p (l * p) (scaled_eisenstein_series_component k p ((l : ZMod p) • a))
      fun n => σ (c' a n) := by
    intro a ha
    have ha' : a ≠ 0 := (Finset.mem_filter.mp ha).2
    obtain ⟨β, -, h_final_2⟩ := hE k p ((l : ZMod p) • a) (smul_ne_zero hu ha')
    have discrete_gaussian_lattice : ![(l : ZMod p) * ![a 0, (l : ZMod p) * a 1] 0, ![a 0, (l : ZMod p) * a 1] 1] =
        (l : ZMod p) • a := by
      funext i
      fin_cases i <;> simp
    have h_extra_37 := hG k p ![a 0, (l : ZMod p) * a 1] (l : ZMod p) σ (c a) β
      (scaled_nonzero_vector_nonzero hu ha') hu hσ' (hc a ha').2 (by rw [discrete_gaussian_lattice]; exact h_final_2)
    have h0 : qparam_expansion_property p p (scaled_eisenstein_series_component k p ((l : ZMod p) • a)) fun n => σ (c a n) := by
      simp only [h_extra_37]
      exact h_final_2
    have h := h0.shift_beta_preserves_modular_form ((l - 1) * p)
    rw [hA] at h
    convert h using 2 with n
    simp only [c']
    split_ifs <;> simp
  have key := frobenius_polynomial_vanishing p l hl hσ _ hc' hF hH
  convert key using 3 with τ
  refine Fintype.prod_equiv e _ _ fun b => ?_
  refine congrArg (HSub.hSub _) (Finset.sum_congr rfl fun a _ => ?_)
  simp only [scaled_eisenstein_series_component, he]

end valuation_height_bounds_4
