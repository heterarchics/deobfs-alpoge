module
public import Proofs.bivariate_poly_density

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.hilbert_irreducibility_main
namespace minpoly_binary_substitution
open MvPolynomial

theorem quadratic_monic_aeval_expansion {L : Type*} [CommRing L] [Algebra ℚ L] (p : Polynomial ℚ)
    (hp : p.Monic) (h2 : p.natDegree = 2) (x : L) :
    Polynomial.aeval x p =
      x ^ 2 + algebraMap ℚ L (p.coeff 1) * x + algebraMap ℚ L (p.coeff 0) := by
  have h : p.coeff 2 = 1 := by rw [← h2]; exact hp.coeff_natDegree
  rw [Polynomial.aeval_eq_sum_range, h2]
  simp [Finset.sum_range_succ, h, Algebra.smul_def]
  ring

theorem quadratic_irrational_conjugate_galois (a : ℝ) (ha : (minpoly ℚ a).natDegree = 2) :
    ∃ (K : IntermediateField ℚ ℝ) (τ : K →+* K) (α α' : K), (α : ℝ) = a ∧ α ≠ α' ∧ τ α = α' ∧
      (∀ x, τ (τ x) = x) ∧ (∀ x, τ x = x → x ∈ Set.range (algebraMap ℚ K)) ∧
      α + α' = -algebraMap ℚ K ((minpoly ℚ a).coeff 1) ∧
      α * α' = algebraMap ℚ K ((minpoly ℚ a).coeff 0) := by
  have hint : IsIntegral ℚ a := by
    by_contra h
    rw [minpoly.eq_zero h] at ha
    simp at ha
  have h_nat_degree_bound : (minpoly ℚ a).Monic := minpoly.monic hint
  set p := minpoly ℚ a with min_fac_def
  let pb := IntermediateField.adjoin.powerBasis hint
  set α : IntermediateField.adjoin ℚ {a} := IntermediateField.AdjoinSimple.gen ℚ a with adjoin_def
  have hgen : pb.gen = α := IntermediateField.adjoin.powerBasis_gen hint
  have exists_orthogonal_nilpotent_element : minpoly ℚ pb.gen = p := by rw [hgen]; exact IntermediateField.minpoly_gen ℚ a
  set β : IntermediateField.adjoin ℚ {a} := algebraMap ℚ _ (p.coeff 1) with hβ
  set γ : IntermediateField.adjoin ℚ {a} := algebraMap ℚ _ (p.coeff 0) with hγ
  have bounded_integral_power_and_root : α ^ 2 + β * α + γ = 0 := by
    have := IntermediateField.aeval_gen_minpoly ℚ a
    rwa [← min_fac_def, quadratic_monic_aeval_expansion p h_nat_degree_bound ha] at this
  set α' : IntermediateField.adjoin ℚ {a} := -β - α with hα'
  have minpoly_aeval_zero : Polynomial.aeval α' (minpoly ℚ pb.gen) = 0 := by
    rw [exists_orthogonal_nilpotent_element, quadratic_monic_aeval_expansion p h_nat_degree_bound ha, hα']
    linear_combination bounded_integral_power_and_root
  let σ := pb.lift α' minpoly_aeval_zero
  have h_sigma_ne_zero_2 : σ α = α' := by rw [← hgen]; exact pb.lift_gen α' minpoly_aeval_zero
  have sigma_fixes_beta : σ β = β := σ.commutes _
  have h_involution : σ.comp σ = AlgHom.id ℚ _ := by
    apply pb.algHom_ext
    rw [AlgHom.comp_apply, hgen, h_sigma_ne_zero_2, hα', map_sub, map_neg, sigma_fixes_beta, h_sigma_ne_zero_2, AlgHom.id_apply, hα']
    ring
  have kernel_nonzero : α ≠ α' := by
    intro h
    have h1 : α = algebraMap ℚ (IntermediateField.adjoin ℚ {a}) (-(p.coeff 1) / 2) := by
      rw [map_div₀, map_neg (algebraMap ℚ _) (p.coeff 1), ← hβ, map_ofNat (algebraMap ℚ _) 2]
      rw [hα'] at h
      linear_combination h / 2
    have h2 : a = algebraMap ℚ ℝ (-(p.coeff 1) / 2) := by
      rw [← IntermediateField.AdjoinSimple.algebraMap_gen ℚ a, ← adjoin_def, h1,
        ← IsScalarTower.algebraMap_apply]
    rw [min_fac_def, h2, minpoly.eq_X_sub_C, Polynomial.natDegree_X_sub_C] at ha
    norm_num at ha
  refine ⟨IntermediateField.adjoin ℚ {a}, σ.toRingHom, α, α', ?_, kernel_nonzero, h_sigma_ne_zero_2, ?_, ?_, ?_, ?_⟩
  · exact IntermediateField.AdjoinSimple.algebraMap_gen ℚ a
  · intro x
    exact congrArg (fun f => f x) h_involution
  · intro x hx
    obtain ⟨f, hf, rfl⟩ := pb.exists_eq_aeval x
    have hdim : pb.dim = 2 := by rw [IntermediateField.adjoin.powerBasis_dim]; exact ha
    have hf1 : f.natDegree ≤ 1 := by omega
    have hfx : f = Polynomial.C (f.coeff 1) * Polynomial.X + Polynomial.C (f.coeff 0) :=
      Polynomial.eq_X_add_C_of_natDegree_le_one hf1
    have hx' : σ (Polynomial.aeval pb.gen f) = Polynomial.aeval pb.gen f := hx
    rw [PowerBasis.lift_aeval, hgen, hfx] at hx'
    simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at hx'
    have hc : algebraMap ℚ (IntermediateField.adjoin ℚ {a}) (f.coeff 1) * (α - α') = 0 := by
      linear_combination -hx'
    rcases mul_eq_zero.mp hc with h | h
    · refine ⟨f.coeff 0, ?_⟩
      rw [hfx]
      simp [h]
    · exact absurd (sub_eq_zero.mp h) kernel_nonzero
  · rw [hα']; ring
  · rw [hα']; linear_combination -bounded_integral_power_and_root

end minpoly_binary_substitution
end bounded_height_framework.valid_construction.hilbert_irreducibility_main
