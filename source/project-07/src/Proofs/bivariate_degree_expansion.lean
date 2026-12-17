module
public import Proofs.bivariate_poly_density

@[expose] public section

noncomputable section

namespace bounded_height_framework.valid_construction.hilbert_irreducibility_main

open MvPolynomial

namespace bivariate_degree_two_expansion

def pair_finsupp (i j : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j

def coeff_at_pair (f : lie_adjoint_and_bilinear_forms) (i j : ℕ) : ℚ := f.coeff (pair_finsupp i j)

lemma pair_finsupp_zero_eq (i j : ℕ) : pair_finsupp i j 0 = i := by simp [pair_finsupp]

lemma pair_to_monomial_exponent (i j : ℕ) : pair_finsupp i j 1 = j := by simp [pair_finsupp]

lemma monomial_exponent_roundtrip (m : Fin 2 →₀ ℕ) : m = pair_finsupp (m 0) (m 1) := by
  ext k; fin_cases k <;> simp [pair_finsupp]

lemma linear_degree_bound {f : lie_adjoint_and_bilinear_forms} (hf : f.totalDegree ≤ 2) {m : Fin 2 →₀ ℕ} (hm : m ∈ f.support) :
    m 0 + m 1 ≤ 2 := by
  have h := le_totalDegree hm
  have h2 : (m.sum fun _ e => e) = m 0 + m 1 := by
    rw [Finsupp.sum_fintype _ _ (by simp)]; simp [Fin.sum_univ_two]
  omega

lemma eval_expansion_degree2 {f : lie_adjoint_and_bilinear_forms} (hf : f.totalDegree ≤ 2) (x : Fin 2 → ℚ) :
    eval x f = coeff_at_pair f 2 0 * x 0 ^ 2 + coeff_at_pair f 1 1 * (x 0 * x 1) + coeff_at_pair f 0 2 * x 1 ^ 2 +
      coeff_at_pair f 1 0 * x 0 + coeff_at_pair f 0 1 * x 1 + coeff_at_pair f 0 0 := by
  have hinj : Set.InjOn (fun p : ℕ × ℕ => pair_finsupp p.1 p.2) Set.univ := by
    intro p _ q _ h
    have h0 := congrArg (fun m : Fin 2 →₀ ℕ => m 0) h
    have h1 := congrArg (fun m : Fin 2 →₀ ℕ => m 1) h
    simp only [pair_finsupp_zero_eq, pair_to_monomial_exponent] at h0 h1
    exact Prod.ext h0 h1
  have hsub : f.support ⊆ ({(2, 0), (1, 1), (0, 2), (1, 0), (0, 1), (0, 0)} : Finset (ℕ × ℕ)).image
      (fun p => pair_finsupp p.1 p.2) := by
    intro m hm
    have h := linear_degree_bound hf hm
    rw [Finset.mem_image]
    refine ⟨(m 0, m 1), ?_, (monomial_exponent_roundtrip m).symm⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  rw [eval_eq', Finset.sum_subset hsub, Finset.sum_image (fun p _ q _ h => hinj trivial trivial h)]
  · simp [Fin.prod_univ_two, coeff_at_pair, pair_finsupp_zero_eq, pair_to_monomial_exponent]
    ring
  · intro m _ hm
    rw [mem_support_iff, not_not] at hm
    simp [hm]

lemma degreeOf_zero_le_one_when_x2_coeff_zero {f : lie_adjoint_and_bilinear_forms} (hf : f.totalDegree ≤ 2) (h : coeff_at_pair f 2 0 = 0) :
    f.degreeOf 0 ≤ 1 := by
  rw [degreeOf_le_iff]
  intro m hm
  have h2 := linear_degree_bound hf hm
  by_contra hc
  rw [mem_support_iff] at hm
  apply hm
  rw [monomial_exponent_roundtrip m, show m 0 = 2 by omega, show m 1 = 0 by omega]
  exact h

def eval_succ_poly (w : ℚ) : lie_adjoint_and_bilinear_forms ≃ₐ[ℚ] lie_adjoint_and_bilinear_forms :=
  AlgEquiv.ofAlgHom (aeval ![C w * X 0 + X 1, X 0]) (aeval ![X 1, X 0 - C w * X 1])
    (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp)
    (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp)

lemma shear_alg_equiv_action_on_points (w : ℚ) (z : ℚ × ℚ) : half_module (eval_succ_poly w) z = (w * z.1 + z.2, z.1) := by
  simp [half_module, eval_succ_poly, ev]

lemma shear_eval_commutes (w : ℚ) (f : lie_adjoint_and_bilinear_forms) (x : Fin 2 → ℚ) :
    eval x (eval_succ_poly w f) = eval ![w * x 0 + x 1, x 0] f := by
  have h1 : eval x (eval_succ_poly w f) = aeval x (aeval ![C w * X 0 + X 1, X 0] f) := rfl
  have h2 : (fun i => aeval x (![C w * X 0 + X 1, X 0] i)) = ![w * x 0 + x 1, x 0] := by
    funext i; fin_cases i <;> simp
  rw [h1, comp_aeval_apply, h2, aeval_eq_eval]


lemma degreeOf_zero_of_x1_only_poly (a b g : ℚ) : (C a * X 1 ^ 2 + C b * X 1 + C g : lie_adjoint_and_bilinear_forms).degreeOf 0 = 0 := by
  have hX : (X 1 : lie_adjoint_and_bilinear_forms).degreeOf 0 = 0 := by simp [degreeOf_X]
  apply Nat.eq_zero_of_le_zero
  refine (degreeOf_add_le _ _ _).trans
    (max_le ((degreeOf_add_le _ _ _).trans (max_le ?_ ?_)) (by simp))
  · refine (degreeOf_C_mul_le _ _ _).trans ((degreeOf_pow_le _ _ _).trans ?_)
    simp [hX]
  · exact (degreeOf_C_mul_le _ _ _).trans hX.le

lemma degreeOf_zero_linear_combination_bound (p q : lie_adjoint_and_bilinear_forms) (hp : p.degreeOf 0 = 0) (hq : q.degreeOf 0 = 0) :
    (X 0 * p + q).degreeOf 0 ≤ 1 := by
  refine (degreeOf_add_le _ _ _).trans (max_le ((degreeOf_mul_le _ _ _).trans ?_) (by omega))
  simp [hp]

lemma rational_root_implies_splitting {f : lie_adjoint_and_bilinear_forms} {S : Set (ℚ × ℚ)} (hf : f.totalDegree ≤ 2) (hS : field_setup S) (w : ℚ)
    (hw : coeff_at_pair f 2 0 * w ^ 2 + coeff_at_pair f 1 1 * w + coeff_at_pair f 0 2 = 0) : asymptotic_ray_in_set f S := by
  refine ⟨eval_succ_poly w, 0, by simp [shear_alg_equiv_action_on_points], ?_, ?_⟩
  · have heq : eval_succ_poly w f = X 0 * (C (2 * coeff_at_pair f 2 0 * w + coeff_at_pair f 1 1) * X 1 +
          C (coeff_at_pair f 1 0 * w + coeff_at_pair f 0 1)) +
        (C (coeff_at_pair f 2 0) * X 1 ^ 2 + C (coeff_at_pair f 1 0) * X 1 + C (coeff_at_pair f 0 0)) := by
      apply MvPolynomial.funext
      intro x
      rw [shear_eval_commutes, eval_expansion_degree2 hf]
      simp
      linear_combination x 0 ^ 2 * hw
    rw [heq]
    apply degreeOf_zero_linear_combination_bound _ _ _ (degreeOf_zero_of_x1_only_poly _ _ _)
    have := degreeOf_zero_of_x1_only_poly 0 (2 * coeff_at_pair f 2 0 * w + coeff_at_pair f 1 1)
      (coeff_at_pair f 1 0 * w + coeff_at_pair f 0 1)
    simpa using this
  · intro c hc
    obtain ⟨c', hc'⟩ := hS (|w| + 1)
    refine ⟨max c' c, fun t ht => ?_⟩
    have htc : c < t := lt_of_le_of_lt (le_max_right _ _) ht
    rw [shear_alg_equiv_action_on_points]
    apply hc'
    · calc |w * t + c| ≤ |w * t| + |c| := abs_add_le _ _
        _ = |w| * t + c := by rw [abs_mul, abs_of_pos (hc.trans htc), abs_of_pos hc]
        _ ≤ (|w| + 1) * t := by nlinarith
    · exact lt_of_le_of_lt (le_max_left _ _) ht

lemma irreducible_quadratic_form {f : lie_adjoint_and_bilinear_forms} (hf : f.totalDegree ≤ 2) (ha : coeff_at_pair f 2 0 ≠ 0)
    (hD : ¬ IsSquare (coeff_at_pair f 1 1 ^ 2 - 4 * coeff_at_pair f 2 0 * coeff_at_pair f 0 2)) : degenerate_or_pell_form f := by
  set a := coeff_at_pair f 2 0 with ha'
  set b := coeff_at_pair f 1 1 with hb'
  set c := coeff_at_pair f 0 2 with hc'
  set d := coeff_at_pair f 1 0 with hd'
  set e := coeff_at_pair f 0 1 with coroot_commutes_with_other_e
  set g := coeff_at_pair f 0 0 with hg'
  set D := b ^ 2 - 4 * a * c with hd_def
  have hD0 : D ≠ 0 := fun h => hD ⟨0, by rw [h]; ring⟩
  have hden : (D.den : ℚ) ≠ 0 := by positivity
  have hnum : (D.num : ℚ) = D * D.den := (Rat.mul_den_eq_num D).symm
  set L := 4 * a * e - 2 * b * d with hL
  right
  refine ⟨C (2 * a) * X 0 + C b * X 1 + C d, C (1 / (D.den : ℚ)) * (X 1 - C (L / (2 * D))),
    D.num * D.den, 1 / (4 * a), (4 * a * g - d ^ 2 + L ^ 2 / (4 * D)) / (4 * a), ?_, ?_⟩
  · rintro ⟨r, hr⟩
    apply hD
    refine ⟨r / D.den, ?_⟩
    have hr' : (D.num : ℚ) * D.den = (r : ℚ) * r := by exact_mod_cast hr
    rw [hnum] at hr'
    field_simp
    linear_combination hr'
  · apply MvPolynomial.funext
    intro x
    rw [eval_expansion_degree2 hf]
    simp only [map_add, map_mul, map_sub, eval_C, eval_X, map_pow]
    push_cast
    rw [hnum]
    field_simp
    rw [hd_def, hL]
    ring

end bivariate_degree_two_expansion

open bivariate_degree_two_expansion in
theorem main_classification_theorem_hilbert_irreducibility_main : low_degree_trichotomy := by
  intro f S hf hS
  by_cases ha : coeff_at_pair f 2 0 = 0
  · exact Or.inr (Or.inr (degreeOf_zero_le_one_when_x2_coeff_zero hf ha))
  by_cases hD : IsSquare (coeff_at_pair f 1 1 ^ 2 - 4 * coeff_at_pair f 2 0 * coeff_at_pair f 0 2)
  · obtain ⟨r, hr⟩ := hD
    refine Or.inl (rational_root_implies_splitting hf hS ((r - coeff_at_pair f 1 1) / (2 * coeff_at_pair f 2 0)) ?_)
    field_simp
    linear_combination (-1 : ℚ) * hr
  · exact Or.inr (Or.inl (irreducible_quadratic_form hf ha hD))
end bounded_height_framework.valid_construction.hilbert_irreducibility_main
