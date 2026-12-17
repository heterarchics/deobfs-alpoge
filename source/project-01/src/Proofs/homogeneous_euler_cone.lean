import Proofs.smooth_jet_coupling

noncomputable section

open MvPolynomial bounded_height_framework_2.V.extended_scheme_height_properties

namespace bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain.witt_vector_dual_submodule

variable {k K : Type} [Field k] [Field K] [Algebra k K] {N : ℕ}

theorem derivation_chain_rule_witt_vector_dual_submodule (D : Derivation k K K) (x : Fin N → K) (G : MvPolynomial (Fin N) k) :
    D (aeval x G) = ∑ l, aeval x (pderiv l G) * D (x l) := by
  induction G using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hl : ∀ l, aeval x (pderiv l (p * X i)) * D (x l) =
        aeval x (pderiv l p) * D (x l) * x i + (if l = i then aeval x p * D (x i) else 0) := by
      intro l
      rw [Derivation.leibniz, pderiv_X]
      by_cases h : l = i
      · subst h
        simp only [Pi.single_eq_same, smul_eq_mul, mul_one, map_add, map_mul, aeval_X, ite_true]
        ring
      · simp only [Pi.single_apply, smul_eq_mul, map_mul, aeval_X, h, ite_false, mul_zero,
          zero_add, Ne.symm h]
        ring
    rw [Finset.sum_congr rfl fun l _ => hl l, Finset.sum_add_distrib, ← Finset.sum_mul, ← hp]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, map_mul, aeval_X, Derivation.leibniz,
      smul_eq_mul]
    ring

theorem homogeneous_euler_identity_witt_vector_dual_submodule (w : derivation_with_scalar_type k K) (x : Fin N → K) {G : MvPolynomial (Fin N) k}
    {e : ℕ} (hG : G.IsHomogeneous e) (scaled_denominator_result : aeval x G = 0) :
    ∑ l, apply_derivation_with_scalar w (x l) * aeval x (pderiv l G) = 0 := by
  have h1 := derivation_chain_rule_witt_vector_dual_submodule w.1 x G
  have h2 := congrArg (aeval x) hG.sum_X_mul_pderiv
  simp only [map_sum, map_mul, aeval_X, map_nsmul, scaled_denominator_result, nsmul_zero] at h2
  rw [scaled_denominator_result, map_zero] at h1
  simp only [apply_derivation_with_scalar, add_mul, Finset.sum_add_distrib]
  calc ∑ l, w.1 (x l) * aeval x (pderiv l G) + ∑ l, w.2 * x l * aeval x (pderiv l G)
      = (∑ l, aeval x (pderiv l G) * w.1 (x l)) + w.2 * ∑ l, x l * aeval x (pderiv l G) := by
        rw [Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl fun l _ => mul_comm _ _
        · exact Finset.sum_congr rfl fun l _ => mul_assoc _ _ _
    _ = 0 := by rw [← h1, h2, mul_zero, add_zero]

variable [Algebra k ℂ]

theorem eval_eq_aeval_over_complex (y : Fin N → ℂ) (F : MvPolynomial (Fin N) k) :
    MvPolynomial.eval y (map (algebraMap k ℂ) F) = aeval y F := by
  rw [eval_map, aeval_def]

theorem cone_smooth_point_transfer {n R : ℕ} {x : Fin N → K} (C₀ : Cone N n)
    (G : Fin C₀.count → MvPolynomial (Fin N) k) (hG : ∀ j, C₀.eqn j = map (algebraMap k ℂ) (G j))
    (scaled_denominator_result : ∀ j, ∃ e, (G j).IsHomogeneous e ∧ aeval x (G j) = 0) {y : complex_vector_main_multivariable_approximation N}
    (hy : ∀ (H : MvPolynomial (Fin N) k) (e : ℕ), H.IsHomogeneous e → aeval x H = 0 → aeval y H = 0)
    {F : Fin R → Fin N → MvPolynomial (Fin N) k} {lift_upper_half_plane : ℕ} (hF : ∀ i l, (F i l).IsHomogeneous lift_upper_half_plane)
    {ν : Fin R → derivation_with_scalar_type k K} (h_nonzero_9 : ∀ i l, aeval x (F i l) = apply_derivation_with_scalar (ν i) (x l)) (c : complex_vector_main_multivariable_approximation R) :
    C₀.busemann_retraction_structure y (eval_polynomial_family (fun i l => map (algebraMap k ℂ) (F i l)) y c) := by
  intro j
  obtain ⟨e, he, hx⟩ := scaled_denominator_result j
  have hi : ∀ i, ∑ l, aeval y (pderiv l (G j)) * aeval y (F i l) = 0 := by
    intro i
    have hH : (∑ l, F i l * pderiv l (G j)).IsHomogeneous (lift_upper_half_plane + (e - 1)) :=
      IsHomogeneous.sum _ _ _ fun l _ => (hF i l).mul he.pderiv
    have h_remaining_23 : aeval x (∑ l, F i l * pderiv l (G j)) = 0 := by
      simp only [map_sum, map_mul, h_nonzero_9]
      exact homogeneous_euler_identity_witt_vector_dual_submodule (ν i) x he hx
    have := hy _ _ hH h_remaining_23
    simpa [map_sum, map_mul, mul_comm] using this
  simp only [braid_vector, eval_polynomial_family, dotProduct, hG, pderiv_map, eval_eq_aeval_over_complex, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  calc ∑ l, aeval y (pderiv l (G j)) * (c i * aeval y (F i l))
      = c i * ∑ l, aeval y (pderiv l (G j)) * aeval y (F i l) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    _ = 0 := by rw [hi i, mul_zero]

end bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain.witt_vector_dual_submodule
