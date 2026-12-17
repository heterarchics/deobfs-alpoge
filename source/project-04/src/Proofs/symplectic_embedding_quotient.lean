import Proofs.vanishing_order_bump_functions

noncomputable section

open Set

namespace bounded_height_framework.height_bound_conjectures_2.Core

open main_multivariable_approximation (complex_vector_main_multivariable_approximation)
open adelic_structure (complex_points_of_subalgebra complex_points_of_subalgebra.val)

private lemma aeval_in_subalgebra_and_eval_commutes {K : Type} [Field K] [Algebra ℂ K] {n : ℕ} {R : Subalgebra ℂ K} (u : Fin n → K)
    (hu : ∀ l, u l ∈ R) (P : MvPolynomial (Fin n) ℂ) (φ : complex_points_of_subalgebra R) :
    MvPolynomial.aeval u P ∈ R ∧
      MvPolynomial.eval (fun l => complex_points_of_subalgebra.val (u l) φ) P = complex_points_of_subalgebra.val (MvPolynomial.aeval u P) φ := by
  set w : Fin n → R := fun l => ⟨u l, hu l⟩
  have hw : MvPolynomial.aeval u P = (MvPolynomial.aeval w P : K) := by
    rw [← Subalgebra.coe_val, MvPolynomial.comp_aeval_apply]
    rfl
  have hmem : MvPolynomial.aeval u P ∈ R := hw ▸ (MvPolynomial.aeval w P).2
  refine ⟨hmem, ?_⟩
  have hφ : ∀ l, complex_points_of_subalgebra.val (u l) φ = (show R →ₐ[ℂ] ℂ from φ) (w l) := fun l => by
    simp [complex_points_of_subalgebra.val, hu l, w]
  have hP : complex_points_of_subalgebra.val (MvPolynomial.aeval u P) φ = (show R →ₐ[ℂ] ℂ from φ) (MvPolynomial.aeval w P) := by
    simp only [complex_points_of_subalgebra.val, hmem, ↓reduceDIte]
    congr 1
    exact Subtype.ext hw
  rw [hP, funext hφ, ← MvPolynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply]
  rfl

private lemma evaluation_map_continuous_on_complex_points {K : Type} [Field K] [Algebra ℂ K] {R : Subalgebra ℂ K} (s : K) :
    Continuous (complex_points_of_subalgebra.val s : complex_points_of_subalgebra R → ℂ) := by
  have h : Continuous fun φ : complex_points_of_subalgebra R => fun t : K => complex_points_of_subalgebra.val t φ := continuous_induced_dom
  exact (continuous_apply s).comp h

private lemma cone_nonempty_finite_dimensional {K : Type} [Field K] [Algebra ℂ K] {n : ℕ} (u : Fin n → K)
    (hu : IntermediateField.adjoin ℂ (range u) = ⊤) : Nonempty (bounded_height_framework.V.extended_scheme_height_properties.presentation_data_descent_data_frobenius_lifting ℂ K) := by
  classical
  let v : Fin n → K := fun j => if u j = 0 then 1 else u j
  refine ⟨⟨n, Fin.cons 1 v, rfl, ?_, ?_⟩⟩
  · intro b
    refine Fin.cases one_ne_zero (fun j => ?_) b
    simp only [Fin.cons_succ, v]
    split_ifs with h
    · exact one_ne_zero
    · exact h
  · refine eq_top_iff.2 (hu ▸ IntermediateField.adjoin_le_iff.2 ?_)
    rintro _ ⟨j, rfl⟩
    by_cases h : u j = 0
    · rw [h]
      exact zero_mem _
    · apply IntermediateField.subset_adjoin
      exact ⟨j.succ, by simp [v, h]⟩

theorem core_alternative_implication_main : core_alternative_implication := by
  intro E hcf n I Δ hinf
  obtain ⟨K, _, _, u, i, pred_trace, hadj, hΔ, hI⟩ := hcf n I Δ hinf
  obtain ⟨D, hD⟩ := ((E.aux_monotonicity ℂ K 1).1) ![u i] pred_trace
  let w : Option (Fin n) → K := fun o => o.elim (MvPolynomial.aeval u Δ)⁻¹ u
  obtain ⟨R, U, hU, hw⟩ := E.existence_of_subalgebra_and_chart_height_bound_conjectures_3 ℂ K (Option (Fin n)) 1 ![u i] D w (cone_nonempty_finite_dimensional u hadj) pred_trace hD
  have hu : ∀ l, u l ∈ R := fun l => hw (some l)
  refine ⟨complex_points_of_subalgebra R, inferInstance, U, fun φ l => complex_points_of_subalgebra.val (u l) φ, i, hU.prime_homogeneous_ideal_from_evaluation,
    continuous_pi fun l => evaluation_map_continuous_on_complex_points (u l), fun l => hU.weakly_differentiable_of_norm_bounded _ (hu l), fun φ => ⟨?_, ?_, ?_⟩⟩
  · rw [hU.proj]
    rfl
  · obtain ⟨hmem, he⟩ := aeval_in_subalgebra_and_eval_commutes u hu Δ φ
    rw [he]
    intro h0
    have hinv : (MvPolynomial.aeval u Δ)⁻¹ ∈ R := hw none
    have hmul := map_mul (show R →ₐ[ℂ] ℂ from φ) ⟨_, hmem⟩ ⟨_, hinv⟩
    have h1 : (⟨_, hmem⟩ : R) * ⟨_, hinv⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hΔ)
    rw [h1, map_one] at hmul
    simp only [complex_points_of_subalgebra.val, hmem, ↓reduceDIte] at h0
    rw [h0, zero_mul] at hmul
    exact one_ne_zero hmul
  · intro Q hQ
    obtain ⟨hmem, he⟩ := aeval_in_subalgebra_and_eval_commutes u hu Q φ
    rw [he]
    simp only [complex_points_of_subalgebra.val, hmem, ↓reduceDIte]
    have : (⟨_, hmem⟩ : R) = 0 := Subtype.ext (hI Q hQ)
    rw [this]
    exact map_zero (show R →ₐ[ℂ] ℂ from φ)

end bounded_height_framework.height_bound_conjectures_2.Core
