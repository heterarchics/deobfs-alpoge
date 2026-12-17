module
public import Proofs.field_extension_transfer

@[expose] public section

namespace bounded_height_framework.V.algebraic_independence_bounding.Field
open MvPolynomial

variable {K : Type} [Field K] [CharZero K]

private theorem derivation_chain_rule_mvpolynomial_derivations_monotonicity_valuations {ι : Type} [Fintype ι] (D : Derivation ℚ K K) (x : ι → K)
    (q : MvPolynomial ι ℤ) : D (aeval x q) = ∑ l, aeval x (pderiv l q) * D (x l) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, map_add, pderiv_X, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum, Pi.single_apply]
    simp [mul_comm, mul_left_comm]

private theorem derivation_zero_on_generators_field_extension_transfer {ι : Type} {w : ι → K} (hw : gen w = ⊤)
    (D : Derivation ℚ K K) (hD : ∀ l, D (w l) = 0) : D = 0 := by
  refine Derivation.ext fun a => ?_
  rw [Derivation.zero_apply]
  have ha : a ∈ gen w := hw ▸ IntermediateField.mem_top
  induction ha using IntermediateField.adjoin_induction with
  | mem b hb => obtain ⟨l, rfl⟩ := hb; exact hD l
  | algebraMap q => exact D.map_algebraMap q
  | add b c _ _ hb hc => rw [map_add, hb, hc, add_zero]
  | inv b _ hb => rw [Derivation.leibniz_inv, hb, smul_zero]
  | mul b c _ _ hb hc => rw [Derivation.leibniz, hb, hc, smul_zero, smul_zero, add_zero]

section spec_map_vanishing
variable {σ ν : Type} [Finite σ] [Fintype ν] [DecidableEq ν]
  {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → K}

private theorem derivation_zero_on_pair (hgen : gen x = ⊤) (house_zero_eq_zero_house_function_and_theta_polynomials : ∀ i, aeval x (ρ i) = 0)
    (det_bound_divisibility : (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0)
    (D : Derivation ℚ K K) (hD : ∀ s, D (x (.inl s)) = 0) : D = 0 := by
  have frame_derivative_formula : (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).mulVec
      (fun j => D (x (.inr j))) = 0 := by
    have := Fintype.ofFinite σ
    ext i
    have h := congrArg D (house_zero_eq_zero_house_function_and_theta_polynomials i)
    rw [map_zero, derivation_chain_rule_mvpolynomial_derivations_monotonicity_valuations, Fintype.sum_sum_type] at h
    simpa [hD, Matrix.mulVec, dotProduct] using h
  refine derivation_zero_on_generators_field_extension_transfer hgen D ?_
  rintro (s | j)
  · exact hD s
  · exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero det_bound_divisibility frame_derivative_formula) j

private theorem exists_map_global (h_matrix_identity_2 : dual_derivations_exist_diophantine_approximation_framework_2) {ι : Type} [Finite ι] [DecidableEq ι]
    {T : ι → K} (hT : IsTranscendenceBasis ℚ T) :
    ∃ D : ι → Derivation ℚ K K, ∀ i j, D i (T j) = if i = j then 1 else 0 := by
  have := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  have hT' : IsTranscendenceBasis (⊥ : IntermediateField ℚ K) (T ∘ e.symm) :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ _).1 ((isTranscendenceBasis_equiv e.symm).2 hT)
  obtain ⟨D, -, hD⟩ := h_matrix_identity_2 K ⊥ _ (T ∘ e.symm) hT'
  refine ⟨fun i => D (e i), fun i j => ?_⟩
  simpa [e.injective.eq_iff] using hD (e i) (e j)

private theorem transcendence_basis_from_jacobian_condition_field_extension_transfer (h_matrix_identity_2 : dual_derivations_exist_diophantine_approximation_framework_2) (hgen : gen x = ⊤)
    (house_zero_eq_zero_house_function_and_theta_polynomials : ∀ i, aeval x (ρ i) = 0)
    (det_bound_divisibility : (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0)
    (hind : AlgebraicIndependent ℚ (x ∘ .inl)) : IsTranscendenceBasis ℚ (x ∘ .inl) := by
  classical
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range x)) K := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top,
      show IntermediateField.adjoin ℚ _ = ⊤ from hgen, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨u, transcendence_basis_implies_intermediate_field_generation, h_tendsto_sum, hu⟩ := exists_isTranscendenceBasis_between (R := ℚ)
    (Set.range (x ∘ .inl)) (Set.range x) (Set.range_comp_subset_range _ _) hind.to_subtype_range
  have : Finite u := (Set.finite_range x).subset h_tendsto_sum
  obtain ⟨D, hD⟩ := exists_map_global h_matrix_identity_2 hu
  have h_u_fourth_bound : u = Set.range (x ∘ .inl) := by
    refine Set.Subset.antisymm (fun a ha => ?_) transcendence_basis_implies_intermediate_field_generation
    by_contra hna
    have h0 := derivation_zero_on_pair hgen house_zero_eq_zero_house_function_and_theta_polynomials det_bound_divisibility (D ⟨a, ha⟩) fun s => ?_
    · simpa [h0] using hD ⟨a, ha⟩ ⟨a, ha⟩
    · refine (hD ⟨a, ha⟩ ⟨x (.inl s), transcendence_basis_implies_intermediate_field_generation ⟨s, rfl⟩⟩).trans (ite_eq_right_iff.2 fun h => ?_)
      exact absurd ⟨s, (congrArg Subtype.val h).symm⟩ hna
  subst h_u_fourth_bound
  exact (isTranscendenceBasis_subtype_range hind.injective).1 hu

end spec_map_vanishing

theorem field_jacobian_from_base_theorem : field_jacobian_from_base := by
  intro h_matrix_identity_2 _ σ ν K _ _ _ _ _ _ ρ x hgen house_zero_eq_zero_house_function_and_theta_polynomials det_bound_divisibility hind
  obtain ⟨D, hD⟩ := exists_map_global h_matrix_identity_2 (transcendence_basis_from_jacobian_condition_field_extension_transfer h_matrix_identity_2 hgen house_zero_eq_zero_house_function_and_theta_polynomials det_bound_divisibility hind)
  let ev : Derivation ℚ K K →ₗ[K] σ → K :=
    { toFun := fun E t => E (x (.inl t)), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have homogeneous_form_eval_diophantine_approximation_main_2 (s : σ) : ev (D s) = fun t => if s = t then 1 else 0 := funext (hD s)
  have hli : LinearIndependent K D := by
    refine LinearIndependent.of_comp ev ?_
    convert (Pi.basisFun K σ).linearIndependent using 1
    ext s t
    simp [homogeneous_form_eval_diophantine_approximation_main_2, Pi.single_apply, eq_comm]
  have homogeneous_submodule_as_span : ⊤ ≤ Submodule.span K (Set.range D) := by
    intro E _
    have hE : E = ∑ s, ev E s • D s := by
      rw [← sub_eq_zero]
      refine derivation_zero_on_pair hgen house_zero_eq_zero_house_function_and_theta_polynomials det_bound_divisibility _ fun s => ?_
      have h : ev (E - ∑ s, ev E s • D s) = 0 := by
        rw [map_sub, map_sum, sub_eq_zero]
        simp only [map_smul, homogeneous_form_eval_diophantine_approximation_main_2]
        exact pi_eq_sum_univ (ev E)
      exact congrFun h s
    rw [hE]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  refine ⟨Module.Basis.mk hli homogeneous_submodule_as_span, ?_⟩
  simp only [Module.Basis.mk_apply]
  refine ⟨house_zero_eq_zero_house_function_and_theta_polynomials, det_bound_divisibility, hD, fun s i => ?_⟩
  have h := congrArg (D s) (house_zero_eq_zero_house_function_and_theta_polynomials i)
  rw [map_zero, derivation_chain_rule_mvpolynomial_derivations_monotonicity_valuations] at h
  simpa [mul_comm] using h

end bounded_height_framework.V.algebraic_independence_bounding.Field
