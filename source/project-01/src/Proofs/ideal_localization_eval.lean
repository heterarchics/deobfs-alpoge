module
public import Proofs.generic_injectivity_locus

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial

variable {ι : Type} {d : ℕ}

private def eval_polynomial_at_variable (F : Polynomial (MvPolynomial (Fin d) ℂ)) (i : ι) :
    MvPolynomial (Fin d ⊕ Option ι) ℂ :=
  F.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr (some i)))

private def linear_factor_X_minus_C (d : ℕ) (p : ι → ℂ) (i₀ : ι) : MvPolynomial (Fin d ⊕ Option ι) ℂ :=
  X (Sum.inr (some i₀)) - C (p i₀)

private def defining_polynomial_j [Fintype ι] (b : Fin d → ι → ℂ) (p : ι → ℂ) (j : Fin d) :
    MvPolynomial (Fin d ⊕ Option ι) ℂ :=
  -(∑ i, C (b j i) * (X (Sum.inr (some i)) - C (p i))) * X (Sum.inr none)

private def ideal_for_localization (E : ι → Polynomial (MvPolynomial (Fin d) ℂ)) (N : MvPolynomial (Fin d) ℂ)
    (p : ι → ℂ) (i₀ : ι) : Ideal (MvPolynomial (Fin d ⊕ Option ι) ℂ) :=
  Ideal.span (Set.range (fun i => eval_polynomial_at_variable (E i) i) ∪
    {rename Sum.inl N, X (Sum.inr none) * linear_factor_X_minus_C d p i₀ - 1})

private def extended_eval_point (coord : Fin d → MvPolynomial ι ℂ) (p : ι → ℂ) (i₀ : ι) (x : ι → ℂ) :
    Fin d ⊕ Option ι → ℂ
  | Sum.inl j => eval x (coord j)
  | Sum.inr (some i) => x i
  | Sum.inr none => (x i₀ - p i₀)⁻¹

private lemma ideal_in_kernel_of_eval (coord : Fin d → MvPolynomial ι ℂ)
    (E : ι → Polynomial (MvPolynomial (Fin d) ℂ)) (N : MvPolynomial (Fin d) ℂ) (p : ι → ℂ)
    (i₀ : ι) {x : ι → ℂ} (hx : x ∈ common_zero_set_gaussian_theta_transformations coord E N) (kernel_nonzero : x i₀ ≠ p i₀) :
    ideal_for_localization E N p i₀ ≤ RingHom.ker (eval (extended_eval_point coord p i₀ x)) := by
  have hcomp : (eval (extended_eval_point coord p i₀ x)).comp
      (rename (R := ℂ) (Sum.inl (β := Option ι))).toRingHom = eval (fun j => eval x (coord j)) := by
    apply MvPolynomial.ringHom_ext <;> intro <;> simp [extended_eval_point]
  rw [ideal_for_localization, Ideal.span_le]
  rintro f (⟨i, rfl⟩ | hf)
  · have h := hx.1 i
    rw [SetLike.mem_coe, RingHom.mem_ker]
    dsimp only [eval_polynomial_at_variable]
    rw [Polynomial.hom_eval₂, hcomp]
    simpa [eval_poly_at_point_gaussian_theta_transformations, Polynomial.eval_map, extended_eval_point] using h
  · rcases hf with rfl | rfl
    · rw [SetLike.mem_coe, RingHom.mem_ker, eval_rename]
      exact hx.2
    · rw [SetLike.mem_coe, RingHom.mem_ker]
      simp [linear_factor_X_minus_C, extended_eval_point, inv_mul_cancel₀ (sub_ne_zero.mpr kernel_nonzero)]

private lemma eval_coord_shift_identity [Fintype ι] (coord : Fin d → MvPolynomial ι ℂ)
    (b : Fin d → ι → ℂ) (p : ι → ℂ) (i₀ : ι) (x : ι → ℂ) :
    (fun j => eval (extended_eval_point coord p i₀ x) (defining_polynomial_j b p j)) = projective_shift_map b p i₀ x := by
  funext j
  simp [defining_polynomial_j, projective_shift_map, extended_eval_point, div_eq_mul_inv]

private lemma nonzero_aeval_in_prime [Fintype ι] (E : ι → Polynomial (MvPolynomial (Fin d) ℂ))
    (N : MvPolynomial (Fin d) ℂ) (hE : ∀ i, (E i).Monic) (hN : N ≠ 0) (p : ι → ℂ) (i₀ : ι)
    (b : Fin d → ι → ℂ) (Q : Ideal (MvPolynomial (Fin d ⊕ Option ι) ℂ)) (hQp : Q.IsPrime)
    (hQ : ideal_for_localization E N p i₀ ≤ Q) :
    ∃ R : MvPolynomial (Fin d) ℂ, R ≠ 0 ∧ aeval (defining_polynomial_j b p) R ∈ Q := by
  by_contra hcon
  push Not at hcon
  let D := MvPolynomial (Fin d ⊕ Option ι) ℂ ⧸ Q
  let π : MvPolynomial (Fin d ⊕ Option ι) ℂ →ₐ[ℂ] D := Ideal.Quotient.mkₐ ℂ Q
  have hπ : ∀ f ∈ ideal_for_localization E N p i₀, π f = 0 := fun f hf =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (hQ hf)
  have h_poly_forall : ∀ {κ : Type} (v : κ → MvPolynomial (Fin d ⊕ Option ι) ℂ)
      (R : MvPolynomial κ ℂ), π (aeval v R) = aeval (fun j => π (v j)) R := fun v R => by
    rw [← AlgHom.comp_apply, comp_aeval]
  let g : Fin d ⊕ Option ι → D := fun s => π (X s)
  let y : Fin d → D := fun j => g (Sum.inl j)
  have hind : AlgebraicIndependent ℂ (fun j => π (defining_polynomial_j b p j)) := by
    rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
    intro R hR
    by_contra r_nonneg
    apply hcon R r_nonneg
    rw [← h_poly_forall] at hR
    exact Ideal.Quotient.eq_zero_iff_mem.mp hR
  let T := Algebra.adjoin ℂ (Set.range y)
  let seq_q_param_toM : MvPolynomial (Fin d) ℂ →+* T :=
    (aeval fun j => (⟨y j, Algebra.subset_adjoin ⟨j, rfl⟩⟩ : T)).toRingHom
  have h_cutoff_estimate : (algebraMap T D).comp seq_q_param_toM = π.toRingHom.comp (rename Sum.inl).toRingHom := by
    apply MvPolynomial.ringHom_ext <;> intro <;> simp [seq_q_param_toM, y, g]
  have hX : ∀ i, IsIntegral T (g (Sum.inr (some i))) := fun i => by
    refine ⟨(E i).map seq_q_param_toM, (hE i).map seq_q_param_toM, ?_⟩
    rw [Polynomial.eval₂_map, h_cutoff_estimate]
    exact (Polynomial.hom_eval₂ (E i) (rename Sum.inl).toRingHom π.toRingHom
      (X (Sum.inr (some i)))).symm.trans (hπ _ (Ideal.subset_span (Or.inl ⟨i, rfl⟩)))
  set u := π (linear_factor_X_minus_C d p i₀) with hu
  have hui : IsIntegral T u := by
    rw [hu, linear_factor_X_minus_C, map_sub, MvPolynomial.algHom_C,
      IsScalarTower.algebraMap_apply ℂ T D]
    exact (hX i₀).sub isIntegral_algebraMap
  have hW : g (Sum.inr none) * u = 1 := by
    have h := hπ _ (Ideal.subset_span (Or.inr (Or.inr rfl)))
    rwa [map_sub, map_mul, map_one, sub_eq_zero] at h
  have hu0 : u ≠ 0 := fun h => by
    rw [h, mul_zero] at hW
    exact zero_ne_one hW
  have applied : IsAlgebraic T (g (Sum.inr none)) :=
    IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hu0) hui.isAlgebraic
      (by rw [mul_comm, hW]; exact isAlgebraic_one)
  have h_graded_reduction_2 : aeval g = π := MvPolynomial.algHom_ext fun s => by simp [g]
  have htop : Algebra.adjoin ℂ (Set.range g) = ⊤ := by
    rw [Algebra.adjoin_range_eq_range_aeval, AlgHom.range_eq_top, h_graded_reduction_2]
    exact Ideal.Quotient.mkₐ_surjective ℂ Q
  have halg : Algebra.IsAlgebraic T D := ⟨fun a => by
    refine IsAlgebraic.adjoin_of_forall_isAlgebraic (s := Set.range g) ?_ ?_
    · rintro _ ⟨⟨s, rfl⟩, hs⟩
      rcases s with j | _ | i
      · exact absurd ⟨j, rfl⟩ hs
      · exact applied
      · exact (hX i).isAlgebraic
    · exact isAlgebraic_algebraMap (⟨a, htop ▸ Algebra.mem_top⟩ : Algebra.adjoin ℂ (Set.range g))⟩
  have hle : Cardinal.mk (Fin d) ≤ Algebra.trdeg ℂ D := hind.cardinalMk_le_trdeg
  have hbasis := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℂ y hle
  apply hN
  apply hbasis.1
  rw [map_zero]
  have h := hπ _ (Ideal.subset_span (Or.inr (Or.inl rfl)))
  rw [← h, ← h_graded_reduction_2, aeval_rename]
  rfl

theorem monic_zero_locus_separation_gaussian_theta_transformations_2 : monic_zero_locus_separation_gaussian_theta_transformations_3 := by
  intro ι _ d coord E N hE hN p i₀ b
  classical
  have hfin := (ideal_for_localization E N p i₀).finite_minimalPrimes_of_isNoetherianRing
  have hex : ∀ Q ∈ (ideal_for_localization E N p i₀).minimalPrimes, ∃ R : MvPolynomial (Fin d) ℂ,
      R ≠ 0 ∧ aeval (defining_polynomial_j b p) R ∈ Q := fun Q hQ =>
    nonzero_aeval_in_prime E N hE hN p i₀ b Q hQ.1.1 hQ.1.2
  choose! R r_nonneg rational_submodule_ext using hex
  refine ⟨∏ Q ∈ hfin.toFinset, R Q, ?_, ?_⟩
  · rw [Finset.prod_ne_zero_iff]
    exact fun Q hQ => r_nonneg Q (hfin.mem_toFinset.mp hQ)
  intro x hx kernel_nonzero
  have hmem : aeval (defining_polynomial_j b p) (∏ Q ∈ hfin.toFinset, R Q) ∈
      (ideal_for_localization E N p i₀).radical := by
    rw [← Ideal.sInf_minimalPrimes, Ideal.mem_sInf]
    intro Q hQ
    rw [map_prod, ← Finset.mul_prod_erase _ _ (hfin.mem_toFinset.mpr hQ)]
    exact Q.mul_mem_right _ (rational_submodule_ext Q hQ)
  obtain ⟨k, hk⟩ := hmem
  have h := ideal_in_kernel_of_eval coord E N p i₀ hx kernel_nonzero hk
  rw [RingHom.mem_ker, map_pow] at h
  have key : ∀ f : MvPolynomial (Fin d) ℂ, eval (extended_eval_point coord p i₀ x)
      (aeval (defining_polynomial_j b p) f) =
        eval (fun j => eval (extended_eval_point coord p i₀ x) (defining_polynomial_j b p j)) f := fun f => by
    induction f using MvPolynomial.induction_on with
    | C a => simp
    | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
    | mul_X f j hf => rw [map_mul, map_mul, map_mul, hf, aeval_X, eval_X]
  rw [← eval_coord_shift_identity coord b p i₀ x, ← key]
  exact (pow_eq_zero_iff'.mp h).1

end bounded_height_framework_2.gaussian_theta_transformations
