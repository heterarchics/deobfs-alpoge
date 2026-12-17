module
public import Proofs.modular_polynomial_factorization
public import Proofs.circulant_matrix_frobenius
public import Proofs.charpoly_matrix_poly_construction
public import Proofs.frobenius_multinomial
public import Proofs.frobenius_modular_congruence
public import Proofs.integral_growth_closure

@[expose] public section
namespace valuation_height_bounds_4

open UpperHalfPlane MvPolynomial

private theorem option_equiv_symm_C_eq_rename_valuation_height_bounds_5 {ι : Type*} (a : MvPolynomial ι ℂ) :
    (MvPolynomial.optionEquivLeft ℂ ι).symm (Polynomial.C a) = MvPolynomial.rename some a := by
  induction a using MvPolynomial.induction_on with
  | C x => simp [MvPolynomial.optionEquivLeft_symm_C_C]
  | add a b ha hb => rw [Polynomial.C_add, map_add, map_add, ha, hb]
  | mul_X a i ha =>
    rw [Polynomial.C_mul, map_mul, map_mul, ha, MvPolynomial.optionEquivLeft_symm_C_X,
      MvPolynomial.rename_X]

private theorem option_equiv_symm_map_expansion {ι κ : Type*} (Q : Polynomial (MvPolynomial κ ℤ))
    (φ : MvPolynomial κ ℤ →+* MvPolynomial ι ℂ) :
    (MvPolynomial.optionEquivLeft ℂ ι).symm (Q.map φ) =
      ∑ n ∈ Q.support, MvPolynomial.rename some (φ (Q.coeff n)) * MvPolynomial.X none ^ n := by
  conv_lhs => rw [Q.as_sum_support_C_mul_X_pow]
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, map_sum, map_mul, map_pow, option_equiv_symm_C_eq_rename_valuation_height_bounds_5,
    MvPolynomial.optionEquivLeft_symm_X]


theorem teichmuller_lift_polynomial_identity {ι : Type*} (p l : ℕ) [Fact p.Prime] (hl : l.Prime)
    {σ : ℂ ≃+* ℂ} (hσ : σ (std_add_char_zmod p) = std_add_char_zmod p ^ l) (s : Finset ι) {A : ℕ}
    {F H : ι → ℍ → ℂ} {c : ι → ℕ → ℂ} (hc : ∀ i ∈ s, ∀ n, c i n ∈ cyclotomic_subring p)
    (hF : ∀ i ∈ s, qexp_weakly_holomorphic p (l * A) (F i) (c i))
    (hH : ∀ i ∈ s, qexp_weakly_holomorphic p (l * A) (H i) fun n => σ (c i n)) :
    all_coeffs_qexp_in_subgroup p (scalar_mul_add_subgroup (cyclotomic_subring p) l) fun τ =>
      ∏ j : Fin l, (MvPolynomial.X none - ∑ i ∈ s, MvPolynomial.X (some i) *
          MvPolynomial.C (F i (ofComplex (((τ : ℂ) + p * (j : ℕ)) / l)))) -
        (MvPolynomial.X none ^ l -
          ∑ i ∈ s, MvPolynomial.X (some i) ^ l * MvPolynomial.C (H i τ)) := by
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have h_last_bound_2 : 0 < l := hl.pos
  have hR : ∀ x ∈ cyclotomic_subring p, ∀ y ∈ (cyclotomic_subring p).toAddSubgroup,
      x * y ∈ (cyclotomic_subring p).toAddSubgroup := fun x hx y hy => (cyclotomic_subring p).mul_mem hx hy
  have hM : ∀ x ∈ cyclotomic_subring p, ∀ y ∈ scalar_mul_add_subgroup (cyclotomic_subring p) l,
      x * y ∈ scalar_mul_add_subgroup (cyclotomic_subring p) l := fun x hx y hy => mul_mem_l_th_power_set hx hy
  obtain ⟨Q, hQ⟩ := circulant_charpoly_mod_p l hl
  obtain ⟨Φ, hΦ⟩ := frobenius_expansion_multinomial l hl s
  obtain ⟨g, hg⟩ : ∃ g : ι → ℕ → ℍ → ℂ,
      ∀ i r, g i r = if i ∈ s then q_series_shifted p A l r (c i) else 0 := ⟨_, fun _ _ => rfl⟩
  have hgs : ∀ i ∈ s, ∀ r, g i r = q_series_shifted p A l r (c i) := fun i hi r => by simp [hg, hi]
  have hgx : ∀ i r, qexp_convergent_in_add_subgroup p (cyclotomic_subring p).toAddSubgroup (g i r) := by
    intro i r
    by_cases hi : i ∈ s
    · rw [hgs i hi]
      exact ⟨A, fun n => c i (l * n + r), fun n => hc i hi _,
        fourier_coefficient_residue_decomposition hp h_last_bound_2 (hF i hi) r⟩
    · simp only [hg, hi, ↓reduceIte]
      exact qexp_convergent_in_add_subgroup.const (zero_mem _)
  obtain ⟨G, hG⟩ : ∃ G : ℍ → Fin l → MvPolynomial ι ℂ,
      ∀ τ r, G τ r = ∑ i ∈ s, MvPolynomial.X i * MvPolynomial.C (g i r τ) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℍ → Fin l → MvPolynomial ι ℂ, ∀ τ r, Ψ τ r =
      MvPolynomial.eval₂ (Int.castRingHom _)
        (fun i => MvPolynomial.X i * MvPolynomial.C (g i r τ)) Φ :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ι → ℍ → ℂ, ∀ i τ, E i τ =
      ∑ r : Fin l, Function.Periodic.qParam p τ ^ (r : ℕ) *
        (g i r τ ^ l - q_series_shifted p A l r (fun n => σ (c i n)) (farey_transform l none τ)) :=
    ⟨_, fun _ _ => rfl⟩
  have scaled_denominator_result : ∀ r, all_coeffs_qexp_in_subgroup p (cyclotomic_subring p).toAddSubgroup fun τ => G τ r := by
    intro r
    simp only [hG]
    exact all_coeffs_qexp_in_subgroup.growth_bound_finset_sum s fun i _ =>
      all_coeffs_qexp_in_subgroup.mul hp hR (variable_polynomial_has_qexp_in_subgroup i) (constant_polynomial_preserves_qexp_subgroup (hgx i r))
  have q_pair : all_coeffs_qexp_in_subgroup p (cyclotomic_subring p).toAddSubgroup fun τ =>
      (MvPolynomial.C (Function.Periodic.qParam p τ) : MvPolynomial ι ℂ) :=
    constant_polynomial_preserves_qexp_subgroup (q_param_modular_like _)
  have implies_sum_bounds : all_coeffs_qexp_in_subgroup p (cyclotomic_subring p).toAddSubgroup fun τ =>
      ∑ n ∈ Q.support, MvPolynomial.rename some (MvPolynomial.eval₂ (Int.castRingHom _)
        (fun k => Option.elim k (MvPolynomial.C (Function.Periodic.qParam p τ)) (G τ))
        (Q.coeff n)) *
        MvPolynomial.X none ^ n := by
    refine all_coeffs_qexp_in_subgroup.growth_bound_finset_sum _ fun n _ => all_coeffs_qexp_in_subgroup.mul hp hR ?_
      (all_coeffs_qexp_in_subgroup.pow hp (variable_polynomial_has_qexp_in_subgroup none) n)
    refine all_coeffs_qexp_in_subgroup.rename (Option.some_injective _) (all_coeffs_qexp_in_subgroup.eval₂ hp (Q.coeff n)
      (h := fun k τ => Option.elim k (MvPolynomial.C (Function.Periodic.qParam p τ)) (G τ)) ?_)
    rintro (_ | r)
    · exact q_pair
    · exact scaled_denominator_result r
  have inv_decomp_hypotheses : all_coeffs_qexp_in_subgroup p (cyclotomic_subring p).toAddSubgroup fun τ =>
      MvPolynomial.rename some (∑ r : Fin l,
        MvPolynomial.C (Function.Periodic.qParam p τ) ^ (r : ℕ) * Ψ τ r) := by
    refine all_coeffs_qexp_in_subgroup.rename (Option.some_injective _) (all_coeffs_qexp_in_subgroup.growth_bound_finset_sum _ fun r _ =>
      all_coeffs_qexp_in_subgroup.mul hp hR (all_coeffs_qexp_in_subgroup.pow hp q_pair r) ?_)
    simp only [hΨ]
    exact all_coeffs_qexp_in_subgroup.eval₂ hp Φ fun i =>
      all_coeffs_qexp_in_subgroup.mul hp hR (variable_polynomial_has_qexp_in_subgroup i) (constant_polynomial_preserves_qexp_subgroup (hgx i r))
  have h_poly_comb_prop : ∀ i ∈ s, qexp_convergent_in_add_subgroup p (scalar_mul_add_subgroup (cyclotomic_subring p) l) (E i) := by
    intro i hi
    have : E i = fun τ => E i τ := rfl
    rw [this]
    simp only [hE]
    refine qexp_convergent_in_add_subgroup.growth_bound_finset_sum _ fun r _ => qexp_convergent_in_add_subgroup.mul hp (I := (cyclotomic_subring p).toAddSubgroup)
      (fun x hx y hy => mul_mem_l_th_power_set hx hy)
      (qexp_convergent_in_add_subgroup.pow hp (q_param_modular_like _) r) ?_
    rw [hgs i hi]
    exact qexp_convergent_in_add_subgroup.frobenius_lift_congruence p l hl hσ (fun n => hc i hi (l * n + r))
      (fourier_coefficient_residue_decomposition hp h_last_bound_2 (hF i hi) r) (fourier_coefficient_residue_decomposition hp h_last_bound_2 (hH i hi) r)
  have hfin := (((all_coeffs_qexp_in_subgroup.scalar_mul_valuation_height_bounds_5_2 l (implies_sum_bounds.sub_2 inv_decomp_hypotheses)).sub_2 (all_coeffs_qexp_in_subgroup.growth_bound_finset_sum s fun i hi =>
    all_coeffs_qexp_in_subgroup.mul hp hM (all_coeffs_qexp_in_subgroup.pow hp (variable_polynomial_has_qexp_in_subgroup (some i)) l)
      (constant_polynomial_preserves_qexp_subgroup (h_poly_comb_prop i hi)))))
  convert hfin using 1
  funext τ
  have H_product_rule := factorization_of_modular_polynomial_product hp h_last_bound_2 s hF τ
  have h_eval_zero_6 : (fun r : Fin l => ∑ i ∈ s, MvPolynomial.X i *
      MvPolynomial.C (q_series_shifted p A l r (c i) τ)) = G τ := by
    funext r
    rw [hG]
    exact Finset.sum_congr rfl fun i hi => by rw [hgs i hi]
  rw [h_eval_zero_6, charpoly_of_matrix_poly_construction hQ] at H_product_rule
  have house_pow_le_pow_house : ∀ r : Fin l, G τ r ^ l =
      ∑ i ∈ s, MvPolynomial.X i ^ l * MvPolynomial.C (g i r τ ^ l) + l * Ψ τ r := by
    intro r
    have := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom (MvPolynomial ι ℂ))
      fun i => MvPolynomial.X i * MvPolynomial.C (g i r τ)) hΦ
    simpa [hG, hΨ, map_sum, mul_pow] using this
  have hk : ((farey_transform l none τ : ℍ) : ℂ) = l * τ := by
    have hasFDeriv_im_of_hasDerivAt : 0 < ((l : ℂ) * τ).im := by
      simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr h_last_bound_2 : (0 : ℝ) < l) τ.im_pos
    simp only [farey_transform]
    rw [ofComplex_apply_of_im_pos hasFDeriv_im_of_hasDerivAt]
  have h_weight_compat : ∀ i ∈ s, H i τ = ∑ r : Fin l, Function.Periodic.qParam p τ ^ (r : ℕ) *
      q_series_shifted p A l r (fun n => σ (c i n)) (farey_transform l none τ) := by
    intro i hi
    have h1 := (hH i hi).fourier_expansion_shifted_argument hp h_last_bound_2 (farey_transform l none τ) 0
    have h2 : ofComplex ((((farey_transform l none τ : ℍ) : ℂ) + p * ((0 : ℕ) : ℂ)) / l) = τ := by
      simp [hk, h_last_bound_2.ne', ofComplex_apply]
    have h3 : Function.Periodic.qParam ((l : ℝ) * p) (farey_transform l none τ) =
        Function.Periodic.qParam p τ := by
      simp only [Function.Periodic.qParam, hk]
      congr 1
      push_cast
      have hl' : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h_last_bound_2.ne'
      have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
      rw [div_eq_div_iff (mul_ne_zero hl' hp') hp']
      ring
    rw [h2] at h1
    rw [h1]
    simp [h3]
  have root_field_bound : ∀ i ∈ s, E i τ = ∑ r : Fin l, Function.Periodic.qParam p τ ^ (r : ℕ) * g i r τ ^ l -
      H i τ := by
    intro i hi
    rw [hE, h_weight_compat i hi, ← Finset.sum_sub_distrib]
    simp only [mul_sub]
  have hsum : MvPolynomial.rename some (∑ r : Fin l,
      MvPolynomial.C (Function.Periodic.qParam p τ) ^ (r : ℕ) * G τ r ^ l) =
      ∑ i ∈ s, MvPolynomial.X (some i) ^ l * MvPolynomial.C (∑ r : Fin l,
        Function.Periodic.qParam p τ ^ (r : ℕ) * g i r τ ^ l) +
      (l : MvPolynomial (Option ι) ℂ) * MvPolynomial.rename some (∑ r : Fin l,
        MvPolynomial.C (Function.Periodic.qParam p τ) ^ (r : ℕ) * Ψ τ r) := by
    simp only [house_pow_le_pow_house, mul_add, Finset.sum_add_distrib, map_add, Finset.mul_sum, map_sum, map_mul,
      map_pow, map_natCast, MvPolynomial.rename_X, MvPolynomial.rename_C]
    rw [Finset.sum_comm]
    refine congrArg₂ (· + ·) ?_ ?_
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by ring
    · exact Finset.sum_congr rfl fun r _ => by ring
  rw [H_product_rule, map_add, map_sub, map_mul, map_pow, map_natCast, MvPolynomial.optionEquivLeft_symm_X,
    option_equiv_symm_C_eq_rename_valuation_height_bounds_5, hsum, option_equiv_symm_map_expansion, MvPolynomial.coe_eval₂Hom]
  have h_extra_e : ∑ i ∈ s, MvPolynomial.X (some i) ^ l * MvPolynomial.C (E i τ) =
      ∑ i ∈ s, MvPolynomial.X (some i) ^ l * MvPolynomial.C (∑ r : Fin l,
        Function.Periodic.qParam p τ ^ (r : ℕ) * g i r τ ^ l) -
      ∑ i ∈ s, MvPolynomial.X (some i) ^ l * MvPolynomial.C (H i τ) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i hi => by rw [root_field_bound i hi, map_sub, mul_sub]
  rw [h_extra_e]
  ring

end valuation_height_bounds_4
