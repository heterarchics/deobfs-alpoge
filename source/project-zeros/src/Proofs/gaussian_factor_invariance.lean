module

public import Proofs.binomial_cone_transform
public import Proofs.zeta_frobenius_convergence

@[expose] public section

open scoped NNReal

noncomputable section

namespace spectral_character_approximation.sieve_equidistribution

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds Classical

variable (p : ℕ) [Fact p.Prime] {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)}

theorem gl_action_invariance_sieve_equidistribution (γ : GL (Fin 2) (ZMod p)) (a b : Fin 3 → OnePoint (ZMod p)) (s s' : OnePoint (ZMod p))
    (hab : ∀ i, γ • a i = b i) (hs : γ • s = s') (z z' : OnePoint (ZMod p) → M.F)
    (hz : ∀ u, z' (γ • u) = z u) :
    fibonacci_map_zmod_p p (Finset.univ.image b) z' s' = fibonacci_map_zmod_p p (Finset.univ.image a) z s := by
  have log_height_rational_bound : ∀ u : OnePoint (ZMod p), entropy_decomposition_determinant.probabilistic_independence_bounds.onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p (γ • u) =
      (γ.map (algebraMap (ZMod p) (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))) • entropy_decomposition_determinant.probabilistic_independence_bounds.onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p u :=
    fun u => OnePoint.map_smul (algebraMap (ZMod p) (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) γ u
  have hinv : ∀ u : OnePoint (ZMod p), Function.invFun (entropy_decomposition_determinant.probabilistic_independence_bounds.onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) (entropy_decomposition_determinant.probabilistic_independence_bounds.onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p u) = u :=
    fun u => Function.leftInverse_invFun (entropy_decomposition_determinant.probabilistic_independence_bounds.onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p).injective u
  have hN : (Finset.univ.image b).map (entropy_decomposition_determinant.probabilistic_independence_bounds.onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) =
      ((Finset.univ.image a).map (entropy_decomposition_determinant.probabilistic_independence_bounds.onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p)).image
        ((γ.map (algebraMap (ZMod p) (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))) • ·) := by
    ext v
    simp only [Finset.mem_map, Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, by rw [← hab i, log_height_rational_bound]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, by rw [← hab i, log_height_rational_bound]⟩
  unfold fibonacci_map_zmod_p
  rw [hN, ← hs, log_height_rational_bound, ← sum_gl_invariant p ((Finset.univ.image a).map (entropy_decomposition_determinant.probabilistic_independence_bounds.onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p))
    (fun v => z (Function.invFun (entropy_decomposition_determinant.probabilistic_independence_bounds.onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) (entropy_decomposition_determinant.probabilistic_independence_bounds.onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p s)
    (γ.map (algebraMap (ZMod p) (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)))]
  refine sum_congr_probabilistic_independence_bounds p _ _ _ _ fun v boolean_component_weight => ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 boolean_component_weight
  obtain ⟨u, -, rfl⟩ := Finset.mem_map.1 hx
  simp only [inv_smul_smul]
  rw [← log_height_rational_bound, hinv, hinv, hz]

theorem specific_point_invariance (hp : p ≠ 2) (z z' : OnePoint (ZMod p) → M.F)
    (h2 : z' ((2 : ZMod p) : OnePoint (ZMod p)) = z ((-1 : ZMod p) : OnePoint (ZMod p)))
    (h1 : z' ((1 : ZMod p) : OnePoint (ZMod p)) = z ((-2 : ZMod p) : OnePoint (ZMod p)))
    (h0 : z' ((0 : ZMod p) : OnePoint (ZMod p)) = z OnePoint.infty) :
    fibonacci_map_zmod_p p {((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)),
        ((2 : ZMod p) : OnePoint (ZMod p))} z' OnePoint.infty =
      fibonacci_map_zmod_p p {((-1 : ZMod p) : OnePoint (ZMod p)), ((-2 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty} z
        ((0 : ZMod p) : OnePoint (ZMod p)) := by
  have left_factor_ne_zero : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [CharP.cast_eq_zero_iff (ZMod p) p] at h'
    exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 h')
  have a_one_ne_zero : (-1 : ZMod p) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have exponential_inverse_for_level_two : (-2 : ZMod p) ≠ 0 := neg_ne_zero.2 left_factor_ne_zero
  have det_bound_divisibility : (!![0, -2; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod p)).det ≠ 0 := by
    rw [Matrix.det_fin_two_of]; simpa using left_factor_ne_zero
  set γ := Matrix.GeneralLinearGroup.mkOfDetNeZero _ det_bound_divisibility with h_gcd_def
  have hγ : (γ : Matrix (Fin 2) (Fin 2) (ZMod p)) = !![0, -2; 1, 0] := rfl
  have h_card_gamma : γ • ((-1 : ZMod p) : OnePoint (ZMod p)) = ((2 : ZMod p) : OnePoint (ZMod p)) := by
    rw [OnePoint.smul_some_eq_ite, hγ]
    simp [a_one_ne_zero]
  have h_gamma_le_b : γ • ((-2 : ZMod p) : OnePoint (ZMod p)) = ((1 : ZMod p) : OnePoint (ZMod p)) := by
    rw [OnePoint.smul_some_eq_ite, hγ]
    simp [exponential_inverse_for_level_two, left_factor_ne_zero]
  have h_continuous_2 : γ • (OnePoint.infty : OnePoint (ZMod p)) = ((0 : ZMod p) : OnePoint (ZMod p)) := by
    rw [OnePoint.smul_infty_eq_ite, hγ]
    simp
  have hγs : γ • ((0 : ZMod p) : OnePoint (ZMod p)) = OnePoint.infty := by
    rw [OnePoint.smul_some_eq_ite, hγ]
    simp
  let a : Fin 3 → OnePoint (ZMod p) :=
    ![((-1 : ZMod p) : OnePoint (ZMod p)), ((-2 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty]
  let b : Fin 3 → OnePoint (ZMod p) :=
    ![((2 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), ((0 : ZMod p) : OnePoint (ZMod p))]
  have hab : ∀ i, γ • a i = b i := by
    intro i
    fin_cases i
    · exact h_card_gamma
    · exact h_gamma_le_b
    · exact h_continuous_2
  have hz : ∀ u, (fun v => z (γ⁻¹ • v)) (γ • u) = z u := fun u => by simp only [inv_smul_smul]
  have log_bound_8 := gl_action_invariance_sieve_equidistribution p γ a b _ _ hab hγs z (fun v => z (γ⁻¹ • v)) hz
  have hA : Finset.univ.image a = {((-1 : ZMod p) : OnePoint (ZMod p)), ((-2 : ZMod p) : OnePoint (ZMod p)),
      OnePoint.infty} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
      Fin.exists_fin_succ, IsEmpty.exists_iff, or_false, a, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    constructor
    · rintro (h | h | h) <;> simp [← h]
    · rintro (h | h | h) <;> simp [h]
  have hB : Finset.univ.image b = {((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)),
      ((2 : ZMod p) : OnePoint (ZMod p))} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
      Fin.exists_fin_succ, IsEmpty.exists_iff, or_false, b, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    constructor
    · rintro (h | h | h) <;> simp [← h]
    · rintro (h | h | h) <;> simp [h]
  rw [hA, hB] at log_bound_8
  rw [← log_bound_8]
  have norm_inv_two_i_complex_le_one : γ⁻¹ • ((2 : ZMod p) : OnePoint (ZMod p)) = ((-1 : ZMod p) : OnePoint (ZMod p)) :=
    inv_smul_eq_iff.2 h_card_gamma.symm
  have hi1 : γ⁻¹ • ((1 : ZMod p) : OnePoint (ZMod p)) = ((-2 : ZMod p) : OnePoint (ZMod p)) :=
    inv_smul_eq_iff.2 h_gamma_le_b.symm
  have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : γ⁻¹ • ((0 : ZMod p) : OnePoint (ZMod p)) = OnePoint.infty := inv_smul_eq_iff.2 h_continuous_2.symm
  unfold fibonacci_map_zmod_p
  refine sum_congr_probabilistic_independence_bounds p _ _ _ _ fun v boolean_component_weight => ?_
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 boolean_component_weight
  have hinv : Function.invFun (entropy_decomposition_determinant.probabilistic_independence_bounds.onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) (entropy_decomposition_determinant.probabilistic_independence_bounds.onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p u) = u :=
    Function.leftInverse_invFun (entropy_decomposition_determinant.probabilistic_independence_bounds.onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p).injective u
  simp only [hinv]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl
  · rw [h0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi]
  · rw [h1, hi1]
  · rw [h2, norm_inv_two_i_complex_le_one]

end spectral_character_approximation.sieve_equidistribution
