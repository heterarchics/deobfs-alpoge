module
public import Proofs.frobenius_growth_bounds
public import Proofs.integral_growth_closure
public import Proofs.complex_automorphism_extension

@[expose] public section
namespace valuation_height_bounds_3

open UpperHalfPlane

theorem multivariate_polynomial_identity_mod_p (hE : existence_of_beta_sequence_valuation_height_bounds_5) (hG : galois_compatibility_of_beta_valuation_height_bounds_5) (k : Fin 3)
    (p l : ℕ) [Fact p.Prime] (hl : l.Prime) (ring_equiv_mul_div_identity : l ≠ p) :
    all_coeffs_qexp_in_subgroup p (scalar_mul_add_subgroup (teichmuller_ring p) l) fun τ =>
      (MvPolynomial.X none - ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0),
          MvPolynomial.X (some a) * MvPolynomial.C (scaled_eisenstein_series_component k p
            (((congruence_matrix_family l none).map ((↑) : ℤ → ZMod p)).mulVec a) (farey_transform l none τ))) -
        (MvPolynomial.X none - ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0),
          MvPolynomial.X (some a) * MvPolynomial.C (scaled_eisenstein_series_component k p a τ ^ l)) := by
  have h_p_pos : 0 < p := (Fact.out : p.Prime).pos
  have h_l_ne_zero : ((l : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact ring_equiv_mul_div_identity ((Nat.prime_dvd_prime_iff_eq Fact.out hl).mp h).symm
  obtain ⟨σ, hσ⟩ := exists_automorphism_powering_root_of_unity p l ((Nat.coprime_primes hl Fact.out).mpr ring_equiv_mul_div_identity)
  have hσ' : σ (std_add_char_zmod p) = std_add_char_zmod p ^ ((l : ZMod p)).val := by
    rw [hσ, ZMod.val_natCast]
    refine pow_eq_pow_mod l ?_
    rw [std_add_char_zmod, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  have hmul : ∀ a : Fin 2 → ZMod p,
      ((congruence_matrix_family l none).map ((↑) : ℤ → ZMod p)).mulVec a = ![(l : ZMod p) * a 0, a 1] := by
    intro a
    funext i
    fin_cases i <;> simp [congruence_matrix_family, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have key : ∀ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0),
      growth_with_coefficients_in_subgroup p (scalar_mul_add_subgroup (teichmuller_ring p) l) fun τ =>
        scaled_eisenstein_series_component k p a τ ^ l -
          scaled_eisenstein_series_component k p ![(l : ZMod p) * a 0, a 1] (farey_transform l none τ) := by
    intro a ha
    have ha : a ≠ 0 := (Finset.mem_filter.mp ha).2
    have ha' : ![(l : ZMod p) * a 0, a 1] ≠ 0 := by
      intro h
      apply ha
      funext i
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h0 h1
      fin_cases i
      · exact (mul_eq_zero.mp h0).resolve_left h_l_ne_zero
      · exact h1
    obtain ⟨β, hβ, hf⟩ := hE k p a ha
    obtain ⟨β', -, hf'⟩ := hE k p _ ha'
    have hββ' : (fun n => σ (β n)) = β' :=
      funext (hG k p a (l : ZMod p) σ β β' ha h_l_ne_zero hσ' hf hf')
    exact growth_with_coefficients_in_subgroup.frobenius_twist_difference_bound p l hl hσ hβ hf (hββ' ▸ hf')
  have H : all_coeffs_qexp_in_subgroup p (scalar_mul_add_subgroup (teichmuller_ring p) l) fun τ =>
      ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0),
        MvPolynomial.X (some a) * MvPolynomial.C (scaled_eisenstein_series_component k p a τ ^ l -
          scaled_eisenstein_series_component k p ![(l : ZMod p) * a 0, a 1] (farey_transform l none τ)) :=
    all_coeffs_qexp_in_subgroup.eval_finset_sum_valuation_height_bounds_5 _ fun a ha => all_coeffs_qexp_in_subgroup.mul h_p_pos
      (fun _ hx _ hy => mul_mem_l_th_power_set hx hy) (variable_polynomial_has_qexp_in_subgroup _)
      (constant_polynomial_preserves_qexp_subgroup (key a ha))
  convert H using 1
  funext τ
  simp only [hmul, map_sub, mul_sub, Finset.sum_sub_distrib]
  ring

end valuation_height_bounds_3
