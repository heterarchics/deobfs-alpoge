module
public import Proofs.derivation_jacobian_construction

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.integral_closure_condition_integral_closure_valuation_correspondence.minimal_prime_specialization.Field
open MvPolynomial bounded_height_framework.V.integral_closure_condition_integral_closure_valuation_correspondence.minimal_prime_specialization.Derivation bounded_height_framework.V.integral_closure_condition_integral_closure_valuation_correspondence.minimal_prime_specialization.def_main_prop

variable {S : System} {lead : S.B → S.σ} {p : Ideal (MvPolynomial (S.σ ⊕ S.ν) ℚ)} {K : Type} [Field K]
  [CharZero K] {f : MvPolynomial (S.σ ⊕ S.ν) ℚ →+* K}

structure field_structure_field_structure_evaluation (S : System) (lead : S.B → S.σ) (p : Ideal (MvPolynomial (S.σ ⊕ S.ν) ℚ))
    (f : MvPolynomial (S.σ ⊕ S.ν) ℚ →+* K) : Prop where
  lead_is_section_2 : S.lead_is_section lead
  minimal : p ∈ ((relation_ideal S) lead).minimalPrimes
  h_jacobian_det_ne_zero : (jacobian_matrix_of_relations S).det ∉ p
  ker : ∀ r, f r = 0 ↔ r ∈ p
  fraction_ring_representation : fraction_surjective f

namespace field_structure_field_structure_evaluation
variable (hc : field_structure_field_structure_evaluation S lead p f)
include hc

theorem ring_hom_vanishes_on_ideal_field_structure_derivations {r : MvPolynomial (S.σ ⊕ S.ν) ℚ} (hr : r ∈ (relation_ideal S) lead) : f r = 0 :=
  (hc.ker r).2 (hc.minimal.1.2 hr)

theorem f_vanishes_on_generators (i : S.ν) : f ((lift_relations_to_mv_polynomial S) i) = 0 :=
  hc.ring_hom_vanishes_on_ideal_field_structure_derivations (Ideal.subset_span (Or.inl ⟨i, rfl⟩))

theorem f_maps_lead_variable_to_one (s : S.σ) : f (X (.inl (lead (S.β (.inl s))))) = 1 :=
  sub_eq_zero.1 (by rw [← map_one f, ← map_sub]; exact hc.ring_hom_vanishes_on_ideal_field_structure_derivations (Ideal.subset_span (Or.inr ⟨s, rfl⟩)))

theorem det_nonvanishing_under_f : f (jacobian_matrix_of_relations S).det ≠ 0 := fun h => hc.h_jacobian_det_ne_zero ((hc.ker _).1 h)

def matrix_extension (t : S.independent_pair_structure lead) : Derivation ℚ K K :=
  (f (jacobian_matrix_of_relations S).det)⁻¹ • induced_derivation_on_field ((derivation_on_polynomials S) t.1) hc.fraction_ring_representation fun r hr => (hc.ker _).2
    (derivation_preserves_minimal_prime _ ((derivation_preserves_ideal_derivation_jacobian_construction S) lead hc.lead_is_section_2 t) hc.minimal ((hc.ker r).1 hr))

theorem derivation_kronecker_delta (t : S.independent_pair_structure lead) (s : S.σ) : hc.matrix_extension t (f (X (.inl s))) = if t.1 = s then 1 else 0 := by
  simp only [matrix_extension, Derivation.smul_apply, induced_derivation_agrees_on_image, derivation_on_variable_derivation_jacobian_construction, derivation_coefficient_map_derivation_jacobian_construction, Sum.elim_inl,
    smul_eq_mul]
  by_cases h : t.1 = s
  · subst h; simp [inv_mul_cancel₀ hc.det_nonvanishing_under_f]
  · simp [h, Ne.symm h]

theorem derivation_zero_on_pair (E : Derivation ℚ K K) (hE : ∀ s, E (f (X (.inl s))) = 0) : E = 0 := by
  have frame_derivative_formula : Matrix.mulVec (f.mapMatrix (jacobian_matrix_of_relations S)) (fun j => E (f (X (.inr j)))) = 0 := by
    ext i
    have h0 := congrArg E (hc.f_vanishes_on_generators i)
    rw [map_zero, ring_hom_eq_aeval_derivation_quotient_rule f ((lift_relations_to_mv_polynomial S) i), derivation_chain_rule_mvpolynomial_derivations_monotonicity_valuations, Fintype.sum_sum_type] at h0
    simp only [hE, mul_zero, Finset.sum_const_zero, zero_add] at h0
    simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, Pi.zero_apply]
    rw [← h0]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [jacobian_matrix_of_relations, Matrix.of_apply, ring_hom_eq_aeval_derivation_quotient_rule f]
  have det_bound_divisibility : (f.mapMatrix (jacobian_matrix_of_relations S)).det ≠ 0 := by
    rw [← RingHom.map_det]; exact hc.det_nonvanishing_under_f
  have cubic_diophantine_bound_for_helper_fn : ∀ l, E (f (X l)) = 0 := by
    rintro (s | j)
    · exact hE s
    · exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero det_bound_divisibility frame_derivative_formula) j
  refine derivation_vanishing_on_image_is_zero hc.fraction_ring_representation E fun r => ?_
  rw [ring_hom_eq_aeval_derivation_quotient_rule f r, derivation_chain_rule_mvpolynomial_derivations_monotonicity_valuations]
  simp [cubic_diophantine_bound_for_helper_fn]

omit hc in
abbrev field_index_equiv (S : System) (lead : S.B → S.σ) : Fin (Fintype.card (S.independent_pair_structure lead)) ≃ S.independent_pair_structure lead :=
  (Fintype.equivFin _).symm

theorem derivations_linearly_independent_field_structure_derivations :
    LinearIndependent K fun j => hc.matrix_extension (field_index_equiv S lead j) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  have h := congrArg (fun E : Derivation ℚ K K => E (f (X (.inl (field_index_equiv S lead i).1)))) hg
  simp only [sum_of_derivations_eval, derivation_kronecker_delta, Derivation.zero_apply] at h
  rw [Finset.sum_eq_single i] at h
  · simpa using h
  · intro j _ hji
    rw [if_neg, mul_zero]
    intro h'
    exact hji ((field_index_equiv S lead).injective (Subtype.ext h'))
  · intro h'; exact absurd hi h'

theorem derivations_span_full_space : ⊤ ≤ Submodule.span K (Set.range fun j => hc.matrix_extension (field_index_equiv S lead j)) := by
  intro E _
  have hE : E = ∑ j, E (f (X (.inl (field_index_equiv S lead j).1))) • hc.matrix_extension (field_index_equiv S lead j) := by
    rw [← sub_eq_zero]
    refine hc.derivation_zero_on_pair _ fun s => ?_
    rw [Derivation.sub_apply, sum_of_derivations_eval]
    by_cases hs : lead (S.β (.inl s)) = s
    · have h1 := hc.f_maps_lead_variable_to_one s
      rw [hs] at h1
      simp [h1]
    · simp only [derivation_kronecker_delta]
      rw [Finset.sum_eq_single ((field_index_equiv S lead).symm ⟨s, hs⟩)]
      · simp
      · intro j _ hj
        rw [if_neg, mul_zero]
        intro h
        apply hj
        rw [Equiv.eq_symm_apply]
        exact Subtype.ext h
      · simp
  rw [hE]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

def derivation_basis_field_structure_derivations : Module.Basis (Fin (Fintype.card (S.independent_pair_structure lead))) K (Derivation ℚ K K) :=
  Module.Basis.mk hc.derivations_linearly_independent_field_structure_derivations hc.derivations_span_full_space

theorem basis_apply_construction (j : Fin (Fintype.card (S.independent_pair_structure lead))) :
    hc.derivation_basis_field_structure_derivations j = hc.matrix_extension (field_index_equiv S lead j) :=
  Module.Basis.mk_apply _ _ _

end field_structure_field_structure_evaluation

abbrev nonzero_var_indices (f : MvPolynomial (S.σ ⊕ S.ν) ℚ →+* K) : Type := {l : S.σ ⊕ S.ν // f (X l) ≠ 0}

def pad_with_one (f : MvPolynomial (S.σ ⊕ S.ν) ℚ →+* K) : Fin (Nat.card (nonzero_var_indices f) + 1) → K :=
  Fin.cons 1 fun i => f (X ((Finite.equivFin (nonzero_var_indices f)).symm i).1)

theorem evaluation_vector_succ_eq (l : S.σ ⊕ S.ν) (hl : f (X l) ≠ 0) :
    pad_with_one f ((Finite.equivFin (nonzero_var_indices f) ⟨l, hl⟩).succ) = f (X l) := by
  simp [pad_with_one]

namespace field_structure_field_structure_evaluation
variable (hc : field_structure_field_structure_evaluation S lead p f)
include hc

theorem adjoin_subtype_cons_one_eq_top : IntermediateField.adjoin ℚ (Set.range (pad_with_one f)) = ⊤ := by
  rw [eq_top_iff]
  intro y _
  obtain ⟨a, b, hb, rfl⟩ := hc.fraction_ring_representation y
  have h1 : ∀ l, f (X l) ∈ IntermediateField.adjoin ℚ (Set.range (pad_with_one f)) := by
    intro l
    by_cases hl : f (X l) = 0
    · rw [hl]; exact zero_mem _
    · exact IntermediateField.subset_adjoin _ _ ⟨_, evaluation_vector_succ_eq l hl⟩
  have hmem : ∀ r, f r ∈ IntermediateField.adjoin ℚ (Set.range (pad_with_one f)) := by
    intro r
    rw [ring_hom_eq_aeval_derivation_quotient_rule f r]
    induction r using MvPolynomial.induction_on with
    | C q => rw [aeval_C]; exact IntermediateField.algebraMap_mem _ q
    | add r q hr hq => rw [map_add]; exact add_mem hr hq
    | mul_X r l hr => rw [map_mul, aeval_X]; exact mul_mem hr (h1 l)
  exact div_mem (hmem a) (hmem b)

def prod_mk_2 : diophantine_approximation_height_bounds.Pair where
  K := K
  M := Nat.card (nonzero_var_indices f)
  x := pad_with_one f
  x_zero := rfl
  x_ne := by
    intro b
    refine Fin.cases ?_ (fun i => ?_) b
    · simp [pad_with_one]
    · simpa [pad_with_one] using ((Finite.equivFin (nonzero_var_indices f)).symm i).2
  adjoin_eq_top_4 := hc.adjoin_subtype_cons_one_eq_top
  n := Fintype.card (S.independent_pair_structure lead)
  shift_deriv := hc.derivation_basis_field_structure_derivations
  r := 1
  g := fun _ => 1
  deg := fun _ => 0
  homogeneous := fun _ => isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

def make_instance : S.auxiliary_polynomial_system_height_bound_transcendence lead where
  P := hc.prod_mk_2
  X := fun l => f (X l)
  zero i := by
    show aeval (fun l => f (X l)) (S.ρ i) = 0
    rw [← (aeval_rho_i S), ← ring_hom_eq_aeval_derivation_quotient_rule f]
    exact hc.f_vanishes_on_generators i
  jacobian := by
    show (Matrix.of fun i j => aeval (fun l => f (X l)) (pderiv (.inr j) (S.ρ i))).det ≠ 0
    rw [← (det_aeval_commute S), ← ring_hom_eq_aeval_derivation_quotient_rule f]
    exact hc.det_nonvanishing_under_f
  transcendental_poly_factorization_leading_coeff := hc.f_maps_lead_variable_to_one
  x_inl_formula := by
    intro b
    refine Fin.cases (Or.inl ?_) (fun i => Or.inr ⟨((Finite.equivFin (nonzero_var_indices f)).symm i).1, ?_⟩) b
    · exact hc.prod_mk_2.x_zero
    · show pad_with_one f i.succ = _
      exact Fin.cons_succ _ _ _
  coord := by
    intro l
    by_cases hl : f (X l) = 0
    · exact Or.inl hl
    · exact Or.inr ⟨(Finite.equivFin (nonzero_var_indices f) ⟨l, hl⟩).succ, evaluation_vector_succ_eq l hl⟩
  free := field_index_equiv S lead
  dual := by
    intro j s
    have h := hc.basis_apply_construction j
    show hc.derivation_basis_field_structure_derivations j (f (X (.inl s))) = _
    rw [h]
    exact hc.derivation_kronecker_delta _ s

theorem algebra_adjoin_extension {F : Type} [Field F] [CharZero F] (x : S.σ ⊕ S.ν → F)
    (hx : p ≤ RingHom.ker (aeval x : MvPolynomial (S.σ ⊕ S.ν) ℚ →ₐ[ℚ] F)) :
    ∃ φ : Algebra.adjoin ℚ (Set.range fun l => f (X l)) →ₐ[ℚ] F,
      ∀ l, φ ⟨f (X l), Algebra.subset_adjoin (Set.mem_range_self l)⟩ = x l := by
  let g : MvPolynomial (S.σ ⊕ S.ν) ℚ →ₐ[ℚ] K := aeval fun l => f (X l)
  have hg : ∀ r, g r = f r := fun r => (ring_hom_eq_aeval_derivation_quotient_rule f r).symm
  have existence_of_differentiable_determinant_function : ∀ a ∈ RingHom.ker g, aeval x a = 0 := by
    intro r hr
    apply hx
    rw [RingHom.mem_ker, hg] at hr
    exact (hc.ker r).1 hr
  have hadj : Algebra.adjoin ℚ (Set.range fun l => f (X l)) = g.range := Algebra.adjoin_range_eq_range_aeval ℚ _
  let e₁ : Algebra.adjoin ℚ (Set.range fun l => f (X l)) ≃ₐ[ℚ] g.range :=
    Subalgebra.equivOfEq (Algebra.adjoin ℚ (Set.range fun l => f (X l))) g.range hadj
  let e₂ : (MvPolynomial (S.σ ⊕ S.ν) ℚ ⧸ RingHom.ker g) ≃ₐ[ℚ] g.range := Ideal.quotientKerEquivRange g
  refine ⟨(Ideal.Quotient.liftₐ (RingHom.ker g) (aeval x) existence_of_differentiable_determinant_function).comp (e₂.symm.toAlgHom.comp e₁.toAlgHom),
    fun l => ?_⟩
  have h1 : e₁ ⟨f (X l), Algebra.subset_adjoin (Set.mem_range_self l)⟩ = e₂ (Ideal.Quotient.mk _ (X l)) := by
    apply Subtype.ext
    simp [e₁, e₂, Ideal.quotientKerEquivRange, g]
  show Ideal.Quotient.liftₐ (RingHom.ker g) (aeval x) existence_of_differentiable_determinant_function (e₂.symm (e₁ _)) = x l
  rw [h1, AlgEquiv.symm_apply_apply, Ideal.Quotient.liftₐ_apply]
  exact (Ideal.Quotient.lift_mk (RingHom.ker g) _ existence_of_differentiable_determinant_function).trans (by simp)

end field_structure_field_structure_evaluation

end bounded_height_framework.V.integral_closure_condition_integral_closure_valuation_correspondence.minimal_prime_specialization.Field
