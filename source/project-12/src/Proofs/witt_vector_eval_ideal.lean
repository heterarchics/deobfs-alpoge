module
public import Proofs.witt_frobenius_endomorphism

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
namespace witt_vector_evaluation_congruence

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem ev_truncate_congruence {ι S : Type} [CommRing S] [Algebra K S] (n : ℕ) (z z' : main_hypothesis_structure_valuation_geometric_conditions_2 p ι S)
    (h : ∀ l, ∀ j < n, (z l).coeff j = (z' l).coeff j) :
    ev K (fun _ : ι => n) z = ev K (fun _ : ι => n) z' := by
  apply MvPolynomial.algHom_ext
  intro v
  simp only [ev, aeval_X]
  exact h v.1.1 v.1.2 v.2

theorem ev_commutes_with_algebra_map_witt_vector_evaluation_congruence {ι S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S'] (n : ℕ)
    (ψ : S →ₐ[K] S') (z : main_hypothesis_structure_valuation_geometric_conditions_2 p ι S) :
    ψ.comp (ev K (fun _ : ι => n) z) = ev K (fun _ : ι => n) (fun l => WittVector.map ψ.toRingHom (z l)) := by
  apply MvPolynomial.algHom_ext
  intro v
  simp only [ev, AlgHom.comp_apply, aeval_X, WittVector.map_coeff]
  rfl

theorem matrix_transform_preserves_ideal_membership (algebraic_input : monomial_norm_membership) (κ : Type) (d n k : ℕ) (e : Fin d → Fin d → WittVector p K)
    {P : computable_with_exp_bound K (fun _ : κ × Fin d => n)}
    (hP : P ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ × Fin d => n) K 1 1 ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ × Fin d => n) K 1 k) :
    witt_frobenius_endomorphism p K κ d n e P ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ × Fin d => n) K 1 1 ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ × Fin d => n) K 1 k := by
  rw [Submodule.mem_inf] at hP
  obtain ⟨h1, h2⟩ := hP
  rw [weight_ge_submodule_graded_ideal_witt_constructions_2, mem_restrictSupport_iff] at h1
  rw [weight_le_submodule_graded_ideal_witt_constructions_2, mem_restrictSupport_iff] at h2
  rw [← P.support_sum_monomial_coeff, map_sum]
  refine Submodule.sum_mem _ (fun a ha => ?_)
  have hm : monomial a (P.coeff a) = P.coeff a • monomial a (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  refine Submodule.smul_mem _ _ ?_
  have hd : witt_frobenius_endomorphism p K κ d n e (monomial a 1) ∈
      weight_eq_submodule p (fun _ : κ × Fin d => n) K 1 (dual_vector_sum_formula p (1 : κ × Fin d → ℝ) a) :=
    algebraic_input p K κ d n e (fun _ => 1) a
  rw [weight_eq_submodule, mem_restrictSupport_iff] at hd
  have imaginary_part_inequality : 1 ≤ dual_vector_sum_formula p (1 : κ × Fin d → ℝ) a := h1 ha
  have main_implication_one_holds_number_theoretic_transfer : dual_vector_sum_formula p (1 : κ × Fin d → ℝ) a ≤ k := h2 ha
  rw [Submodule.mem_inf, weight_ge_submodule_graded_ideal_witt_constructions_2, weight_le_submodule_graded_ideal_witt_constructions_2, mem_restrictSupport_iff, mem_restrictSupport_iff]
  refine ⟨fun b hb => ?_, fun b hb => ?_⟩
  · have hb' : dual_vector_sum_formula p (1 : κ × Fin d → ℝ) b = dual_vector_sum_formula p (1 : κ × Fin d → ℝ) a := hd hb
    show 1 ≤ dual_vector_sum_formula p (1 : κ × Fin d → ℝ) b
    rw [hb']
    exact imaginary_part_inequality
  · have hb' : dual_vector_sum_formula p (1 : κ × Fin d → ℝ) b = dual_vector_sum_formula p (1 : κ × Fin d → ℝ) a := hd hb
    show dual_vector_sum_formula p (1 : κ × Fin d → ℝ) b ≤ k
    rw [hb']
    exact main_implication_one_holds_number_theoretic_transfer

end witt_vector_evaluation_congruence

open witt_vector_evaluation_congruence in
theorem witt_vector_ideal_composition_result (algebraic_input : monomial_norm_membership) (h_eval_eq_5 : evaluation_compatibility_bounded_height_framework) : coefficientwise_ideal_inclusion := by
  intro p _ K _ ν κ d n k ψ e r r' h
  rintro _ ⟨_, ⟨P, hP, rfl⟩, rfl⟩
  refine ⟨witt_frobenius_endomorphism p K κ d n e P, witt_vector_evaluation_congruence.matrix_transform_preserves_ideal_membership algebraic_input κ d n k e hP, ?_⟩
  have h1 := h_eval_eq_5 p K κ d n e (computable_with_exp_bound K (fun _ : ν => n)) r'
  have h2 := witt_vector_evaluation_congruence.ev_commutes_with_algebra_map_witt_vector_evaluation_congruence (K := K) n ψ r
  simp only [AlgHom.toLinearMap_apply]
  calc ev K (fun _ : κ × Fin d => n) r' (witt_frobenius_endomorphism p K κ d n e P)
      = ((ev K (fun _ : κ × Fin d => n) r').comp (witt_frobenius_endomorphism p K κ d n e)) P := rfl
    _ = ev K (fun _ : κ × Fin d => n) (fun l => WittVector.map ψ.toRingHom (r l)) P := by
        rw [h1]
        congr 1
        apply witt_vector_evaluation_congruence.ev_truncate_congruence
        intro l j hj
        rw [MvPolynomial.algebraMap_eq]
        exact (h l.1 l.2 j hj).symm
    _ = (ψ.comp (ev K (fun _ : κ × Fin d => n) r)) P := by rw [h2]
    _ = ψ (ev K (fun _ : κ × Fin d => n) r P) := rfl

end bounded_height_framework
