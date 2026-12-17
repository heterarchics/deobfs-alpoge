module
public import Proofs.gaussian_theta_ideals

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial MeasureTheory

private theorem kernel_element_in_algebra_map_range {L : Type} [Field L] {M : ℕ} (hM : 0 < M)
    {F : Type} [Field F] [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure 0 M) L →ₐ[L] F)
    (k : intermediate_field_from_ratio hM ρ) : (k : F) ∈ Set.range (algebraMap L F) := by
  have hle : intermediate_field_from_ratio hM ρ ≤ ⊥ := by
    unfold intermediate_field_from_ratio
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨c, rfl⟩
    obtain rfl : c = (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) := Subsingleton.elim _ _
    by_cases hx : ρ (X ((fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) : derivation_rank_kernel_structure 0 M)) = 0
    · simp [hx]
    · simp [div_self hx]
  exact IntermediateField.mem_bot.mp (hle k.2)

private theorem kernel_element_is_algebraic {L : Type} [Field L] {M : ℕ} (hM : 0 < M)
    {F : Type} [Field F] [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure 0 M) L →ₐ[L] F)
    (k : intermediate_field_from_ratio hM ρ) : IsAlgebraic L k := by
  obtain ⟨a, ha⟩ := kernel_element_in_algebra_map_range hM ρ k
  have hk : k = algebraMap L (intermediate_field_from_ratio hM ρ) a := Subtype.ext ha.symm
  rw [hk]
  exact isAlgebraic_algebraMap a

private theorem nonvanishing_under_kernel_decomposition {L : Type} [Field L] {M : ℕ} {F : Type} [Field F]
    [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure 0 M) L →ₐ[L] F) (s : L →+* ℂ)
    (τ : Matrix (Fin 0) (Fin 0) ℂ) (σ : derivation_rank_kernel_structure 0 M ≃ derivation_rank_kernel_structure 0 M)
    (ε : derivation_rank_kernel_structure 0 M → ℂ) (existence_of_differentiable_determinant_function : RingHom.ker ρ = evaluation_ideal_gaussian_theta_transformations_4 L s τ M σ ε)
    (P : MvPolynomial (derivation_rank_kernel_structure 0 M) L) (hP : ρ P ≠ 0) (z : Fin 0 → ℂ) :
    twisted_polynomial_eval s τ σ ε P z ≠ 0 := by
  intro hz
  apply hP
  rw [← RingHom.mem_ker, existence_of_differentiable_determinant_function, evaluation_ideal_gaussian_theta_transformations_4, RingHom.mem_ker]
  funext w
  obtain rfl : w = z := Subsingleton.elim _ _
  exact (eval₂_comp_left (Pi.evalRingHom (fun _ : Fin 0 → ℂ => ℂ) w) _ _ P).trans hz

private theorem nonvanishing_kernel_element {L : Type} [Field L] {M : ℕ} (hM : 0 < M) {F : Type}
    [Field F] [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure 0 M) L →ₐ[L] F) (s : L →+* ℂ)
    (τ : Matrix (Fin 0) (Fin 0) ℂ) (σ : derivation_rank_kernel_structure 0 M ≃ derivation_rank_kernel_structure 0 M)
    (ε : derivation_rank_kernel_structure 0 M → ℂ) (existence_of_differentiable_determinant_function : RingHom.ker ρ = evaluation_ideal_gaussian_theta_transformations_4 L s τ M σ ε)
    (k : intermediate_field_from_ratio hM ρ) (hk : k ≠ 0) (z : Fin 0 → ℂ) :
    twisted_rational_eval s τ σ ε ρ (k : F) z ≠ 0 := by
  obtain ⟨a, ha⟩ := kernel_element_in_algebra_map_range hM ρ k
  have hex : ∃ PQ : MvPolynomial (derivation_rank_kernel_structure 0 M) L × MvPolynomial (derivation_rank_kernel_structure 0 M) L,
      ρ PQ.2 ≠ 0 ∧ (k : F) = ρ PQ.1 / ρ PQ.2 := ⟨(C a, 1), by simp, by simp [← ha]⟩
  simp only [twisted_rational_eval, hex, ↓reduceDIte]
  obtain ⟨hQ, choose_spec_2⟩ := hex.choose_spec
  have hP : ρ hex.choose.1 ≠ 0 := by
    intro h
    rw [h, zero_div] at choose_spec_2
    exact hk (Subtype.ext choose_spec_2)
  exact div_ne_zero (nonvanishing_under_kernel_decomposition ρ s τ σ ε existence_of_differentiable_determinant_function _ hP z)
    (nonvanishing_under_kernel_decomposition ρ s τ σ ε existence_of_differentiable_determinant_function _ hQ z)

public theorem algebraic_independence_when_g_zero : g_zero := by
  intro M hM τ _ L _ _ i y _ _ F _ _ ρ _ s τ' σ ε _ _ existence_of_differentiable_determinant_function n r c hc hae
  refine (?_ : ∃ e : Fin n → intermediate_field_from_ratio hM ρ, e ≠ 0 ∧ ∑ j, e j * r j = 0).imp
    fun e he => ⟨fun j => kernel_element_is_algebraic hM ρ (e j), he⟩
  by_cases house_zero_eq_zero_house_function_and_theta_polynomials : ∃ j, r j = 0
  · obtain ⟨j, hj⟩ := house_zero_eq_zero_house_function_and_theta_polynomials
    refine ⟨Pi.single j 1, fun h =>
      (one_ne_zero : (1 : intermediate_field_from_ratio hM ρ) ≠ 0) (by simpa using congrFun h j), ?_⟩
    simp [Pi.single_apply, hj]
  push Not at house_zero_eq_zero_house_function_and_theta_polynomials
  match n, r, c, hc, hae, house_zero_eq_zero_house_function_and_theta_polynomials with
  | 0, _, c, hc, _, _ => exact absurd (Subsingleton.elim c 0) hc
  | 1, r, c, hc, hae, house_zero_eq_zero_house_function_and_theta_polynomials =>
    exfalso
    have : (ae (volume : Measure (Fin 0 → ℂ))).NeBot :=
      ae_neBot.2 (by rw [volume_pi, Measure.pi_of_empty]; exact Measure.dirac_ne_zero)
    obtain ⟨z, hz⟩ := hae.exists
    have hc0 : c 0 ≠ 0 := fun h0 => hc (funext fun j => by fin_cases j; simpa using h0)
    rw [Fin.sum_univ_one] at hz
    exact mul_ne_zero hc0 (nonvanishing_kernel_element hM ρ s τ' σ ε existence_of_differentiable_determinant_function (r 0) (house_zero_eq_zero_house_function_and_theta_polynomials 0) z) hz
  | m + 2, r, _, _, _, house_zero_eq_zero_house_function_and_theta_polynomials =>
    refine ⟨Pi.single 0 (r 1) - Pi.single 1 (r 0), fun h => house_zero_eq_zero_house_function_and_theta_polynomials 1 ?_, ?_⟩
    · simpa using congrFun h 0
    · simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring

end bounded_height_framework_2.gaussian_theta_transformations
