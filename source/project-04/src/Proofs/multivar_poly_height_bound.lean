module
public import Proofs.sigma_four_lattice_decomp

@[expose] public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.sigma_four_decomposition

open diophantine_approximation_height_bounds Real Module MvPolynomial

namespace multivariable_polynomial_over_zmod

noncomputable def multivariable_polynomial_p (p : ℕ) [NeZero p] : MvPolynomial (Option (ZMod p)) ℤ :=
  ∑ t : ZMod p, C 6 * X (some t) ^ 2 - C (p : ℤ) * X none

variable {p : ℕ} [NeZero p]

theorem multivariable_polynomial_eval_multivariable_polynomial_over_zmod (v : Option (ZMod p) → ℂ) :
    aeval v (multivariable_polynomial_p p) = ∑ t : ZMod p, 6 * v (some t) ^ 2 - p * v none := by
  simp [multivariable_polynomial_p]

theorem multivariable_polynomial_coeff (m : Option (ZMod p) →₀ ℕ) :
    (multivariable_polynomial_p p).coeff m = (∑ t : ZMod p, if Finsupp.single (some t) 2 = m then 6 else 0) -
      if Finsupp.single none 1 = m then (p : ℤ) else 0 := by
  classical
  rw [multivariable_polynomial_p, coeff_sub, coeff_sum, coeff_C_mul, coeff_X]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]

theorem multivariable_polynomial_total_degree : (multivariable_polynomial_p p).totalDegree ≤ 2 := by
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun t _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, totalDegree_X_pow]
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, totalDegree_X]
    norm_num

theorem multivariable_polynomial_L1_norm :
    ∑ m ∈ (multivariable_polynomial_p p).support, |((multivariable_polynomial_p p).coeff m : ℝ)| = 7 * p := by
  classical
  set T : Finset (Option (ZMod p) →₀ ℕ) :=
    insert (Finsupp.single none 1) (Finset.univ.image fun t : ZMod p => Finsupp.single (some t) 2)
  have hsq : ∀ t s : ZMod p, Finsupp.single (some t) 2 = Finsupp.single (some s) 2 ↔ t = s := by
    intro t s
    constructor
    · intro h
      exact Option.some_injective _ (Finsupp.single_left_injective two_ne_zero h)
    · rintro rfl
      rfl
  have kernel_nonzero : ∀ t : ZMod p, Finsupp.single (some t) 2 ≠ Finsupp.single (none : Option (ZMod p)) 1 := by
    intro t h
    have := congrArg (fun f : Option (ZMod p) →₀ ℕ => f none) h
    simp at this
  have hsub : (multivariable_polynomial_p p).support ⊆ T := by
    intro m hm
    by_contra hT
    apply (mem_support_iff.1 hm)
    simp only [T, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or,
      not_exists] at hT
    rw [multivariable_polynomial_coeff, ite_eq_right (Ne.symm hT.1), Finset.sum_eq_zero fun t _ => ite_eq_right (hT.2 t)]
    simp
  rw [Finset.sum_subset hsub fun m _ hm => by rw [notMem_support_iff.1 hm]; simp]
  rw [Finset.sum_insert (by simpa using fun t => kernel_nonzero t),
    Finset.sum_image fun t _ s _ h => (hsq t s).1 h]
  have h1 : (multivariable_polynomial_p p).coeff (Finsupp.single none 1) = -p := by
    rw [multivariable_polynomial_coeff, ite_eq_left rfl, Finset.sum_eq_zero fun t _ => ite_eq_right (kernel_nonzero t)]
    simp
  have h2 : ∀ s : ZMod p, (multivariable_polynomial_p p).coeff (Finsupp.single (some s) 2) = 6 := by
    intro s
    rw [multivariable_polynomial_coeff, ite_eq_right (kernel_nonzero s).symm]
    simp [hsq]
  simp only [h1, h2]
  simp
  ring

end multivariable_polynomial_over_zmod

open multivariable_polynomial_over_zmod in
theorem main_height_bound_chain_result : multivariable_polynomial_over_zmod := by
  intro hL p _ L _ j Λ ν h γ hp h_main_bound h_extra_58 hγ h_diag_bound
  obtain ⟨-, -, hlv⟩ := hL p L j Λ (eigenspace_of_vector ν) _ hp h_main_bound h_extra_58 rfl
  set v : Option (ZMod p) → ℂ := fun i =>
    i.elim (Λ.g₂ / 2) fun t => Λ.weierstrassP (sum_of_two_lattice_shifts Λ h (t • ν)) with fatou_component
  have complex_sign_to_zmod2 : ∀ i, v i = Λ.g₂ / 2 ∨ ∃ (h : Fin 2 → ZMod 2) (a : Fin 2 → ZMod p),
      v i = Λ.weierstrassP (sum_of_two_lattice_shifts Λ h a) ∨ v i = Λ.derivWeierstrassP (sum_of_two_lattice_shifts Λ h a) := by
    rintro (_ | t)
    · exact Or.inl rfl
    · exact Or.inr ⟨h, t • ν, Or.inl rfl⟩
  have heval : ((γ : hypothesis_bundle_discriminant_height_main) : ℂ) = aeval v (multivariable_polynomial_p p) := by
    rw [hγ, multivariable_polynomial_eval_multivariable_polynomial_over_zmod, Finset.sum_sub_distrib]
    simp [fatou_component, Finset.card_univ, ZMod.card]
  have key := hlv _ (multivariable_polynomial_p p) v γ complex_sign_to_zmod2 heval h_diag_bound
  rw [multivariable_polynomial_L1_norm] at key
  refine le_trans ?_ key
  have total_coeff_degree : ((multivariable_polynomial_p p).totalDegree : ℝ) ≤ 2 := by exact_mod_cast multivariable_polynomial_total_degree
  have h_approx_bound_12 : 0 ≤ ht j := by
    unfold ht
    positivity
  have hl : 0 ≤ loc_scale (finrank ℚ L) (ht j) p := by
    unfold loc_scale
    have : 0 ≤ Real.log p := Real.log_natCast_nonneg p
    positivity
  nlinarith

end valuation_height_bounds_4.main_result_and_hypothesis_chain.sigma_four_decomposition
