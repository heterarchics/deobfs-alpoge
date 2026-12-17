import Proofs.derivation_height_bundle
import Proofs.height_degree_monotonicity
import Proofs.polynomial_genus_bound

noncomputable section

namespace bounded_height_framework.height_conjecture_bundle

open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module Matrix bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.Field bounded_height_framework.V.adelic_transcendence_setup
open bounded_height_framework.V.adelic_transcendence_setup.weighted_family bounded_height_framework.V.height_bound_framework_2
open Fintype (card)

namespace transcendence_basis_derivations_2

open bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.Field.transcendence_data_diophantine_approximation_framework_2.genus_preservation_and_variable_construction (height_rename_injective_number_field_approximation_and_witt_vectors property_preserved_under_index_equiv)

theorem equiv_invariant_transcendence_basis_derivations_6_2 {σ σ' F : Type} [CommRing F] {e : ℕ} (t : σ → F) (π : σ' ≃ σ) :
    bounded_algebraic_dependence e (t ∘ π) ↔ bounded_algebraic_dependence e t := by
  constructor
  · rintro ⟨H, hH, hb, hz⟩
    refine ⟨rename π H, fun h => hH (rename_injective _ π.injective (by rw [h, map_zero])),
      height_rename_injective_number_field_approximation_and_witt_vectors π.injective hb, ?_⟩
    rw [aeval_rename]
    exact hz
  · rintro ⟨H, hH, hb, hz⟩
    refine ⟨rename π.symm H, fun h => hH (rename_injective _ π.symm.injective (by rw [h, map_zero])),
      height_rename_injective_number_field_approximation_and_witt_vectors π.symm.injective hb, ?_⟩
    have hc : (t ∘ π) ∘ π.symm = t := by
      funext p
      simp
    rw [aeval_rename, hc]
    exact hz

theorem invariant_under_equiv_aeval_homogeneous_invariance {σ σ' F : Type} [CommRing F] {e : ℕ} (t : σ → F) (π : σ' ≃ σ) (x : F) :
    bounded_dependence_with_constant e (t ∘ π) x ↔ bounded_dependence_with_constant e t x :=
  ⟨property_preserved_under_index_equiv π.symm (fun p => by simp), property_preserved_under_index_equiv π fun _ => rfl⟩

theorem approximant_is_algebraic {K τ : Type} [Field K] [CharZero K] {y : τ → K} (hy : AlgebraicIndependent ℚ y)
    {g : ℕ} {x : K} (h : bounded_dependence_with_constant g y x) : IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x := by
  obtain ⟨H, hH, -, hz⟩ := h
  have hn : ¬ AlgebraicIndependent ℚ fun o : Option τ => o.elim x y := by
    intro hi
    apply hH
    have h1 : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 := by
      apply algebraicIndependent_iff.1 hi
      rw [MvPolynomial.aeval_map_algebraMap]
      exact hz
    exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (h1.trans (map_zero _).symm)
  rw [AlgebraicIndependent.option_iff] at hn
  by_contra hx
  exact hn ⟨hy, hx⟩

theorem algebraic_element_preserved_by_adjoin {K : Type} [Field K] [CharZero K] {S : Set K} {a : K}
    (ha : a ∈ IntermediateField.adjoin ℚ S) : IsAlgebraic (Algebra.adjoin ℚ S) a := by
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 ha
  by_cases h0 : s = 0
  · rw [h0, div_zero]
    exact isAlgebraic_zero
  · refine IsAlgebraic.of_mul (y := s) (mem_nonZeroDivisors_of_ne_zero h0)
      (isAlgebraic_algebraMap (⟨s, hs⟩ : Algebra.adjoin ℚ S)) ?_
    rw [show s * (r / s) = r by field_simp]
    exact isAlgebraic_algebraMap (⟨r, hr⟩ : Algebra.adjoin ℚ S)

variable (X : reduction_problem_data) {g : ℕ}

theorem transcendence_basis_from_hypothesis (hS : X.has_nat_size g) : IsTranscendenceBasis ℚ X.y := by
  refine hS.indep.isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun a => ?_⟩
  have hgen : ∀ x ∈ Set.range (Sum.elim X.c X.w) \ Set.range X.y,
      IsAlgebraic (Algebra.adjoin ℚ (Set.range X.y)) x := by
    rintro _ ⟨⟨l, rfl⟩, -⟩
    cases l with
    | inl k => exact approximant_is_algebraic hS.indep (hS.size.1 k)
    | inr l => exact approximant_is_algebraic hS.indep (hS.size.2.1 l)
  have ha : a ∈ gen (Sum.elim X.c X.w) := by
    rw [hS.top]
    exact IntermediateField.mem_top
  exact IsAlgebraic.adjoin_of_forall_isAlgebraic hgen (algebraic_element_preserved_by_adjoin ha)

theorem transcendence_basis_bot_to (hT : IsTranscendenceBasis ℚ X.y) :
    IsTranscendenceBasis (⊥ : IntermediateField ℚ X.K) (mv_polynomial_var_image X) := by
  have h2 : IsTranscendenceBasis ℚ (mv_polynomial_var_image X) := by
    show IsTranscendenceBasis ℚ (X.y ∘ finSumFinEquiv.symm)
    exact (isTranscendenceBasis_equiv _).2 hT
  haveI : Algebra.IsIntegral ℚ (⊥ : IntermediateField ℚ X.K) := Algebra.IsIntegral.of_finite ℚ _
  exact (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ X.K)).1 h2

theorem top_intermediate_field_fg_relative (hS : X.has_nat_size g) : (⊤ : IntermediateField (⊥ : IntermediateField ℚ X.K) X.K).FG := by
  rw [IntermediateField.fg_def]
  refine ⟨Set.range (Sum.elim X.c X.w), Set.finite_range _, ?_⟩
  apply IntermediateField.restrictScalars_injective ℚ
  rw [IntermediateField.restrictScalars_adjoin, IntermediateField.restrictScalars_top, eq_top_iff, ← hS.top]
  exact IntermediateField.adjoin_le_iff.2 fun x hx => IntermediateField.subset_adjoin _ _ (Set.mem_union_right _ hx)

theorem gen_is_finite_gen (hS : X.has_nat_size g) : (⊤ : IntermediateField ℚ X.K).FG := by
  rw [IntermediateField.fg_def]
  exact ⟨_, Set.finite_range (Sum.elim X.c X.w), hS.top⟩

theorem derivation_vanishes_on_bot (E : Derivation ℚ X.K X.K) {x : X.K} (hx : x ∈ (⊥ : IntermediateField ℚ X.K)) : E x = 0 := by
  obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
  exact E.map_algebraMap q

theorem sum_apply' {ι : Type} (t : Finset ι) (f : ι → Derivation ℚ X.K X.K) (x : X.K) :
    (∑ i ∈ t, f i) x = ∑ i ∈ t, f i x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, ih]

theorem linear_independent_X {n : ℕ} {T : Fin n → X.K} {D : Fin n → Derivation ℚ X.K X.K}
    (h_matrix_identity_2 : ∀ i j, D i (T j) = if i = j then 1 else 0) : LinearIndependent X.K D := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have := congrArg (fun d : Derivation ℚ X.K X.K => d (T i)) hc
  simpa [sum_apply', h_matrix_identity_2] using this

theorem c_j_in_kappa (hS : X.has_nat_size g) (k : Fin X.m) : X.c (X.j k) ∈ X.κ := by
  rw [hS.base]
  exact IntermediateField.subset_adjoin _ _ ⟨X.j k, rfl⟩

theorem D_eval_on (hS : X.has_nat_size g) (a : Fin X.s) (j : Fin (X.m + X.s)) :
    X.D a (mv_polynomial_var_image X j) = if Fin.natAdd X.m a = j then 1 else 0 := by
  obtain ⟨p, rfl⟩ := finSumFinEquiv.surjective j
  rcases p with k | b
  · have hc : mv_polynomial_var_image X (finSumFinEquiv (Sum.inl k)) = X.c (X.j k) := by simp [mv_polynomial_var_image, reduction_problem_data.y]
    rw [hc, X.vertical a _ (c_j_in_kappa X hS k), if_neg]
    intro h
    have h1 := congrArg Fin.val h
    have h2 := k.isLt
    simp at h1
    omega
  · have hc : mv_polynomial_var_image X (finSumFinEquiv (Sum.inr b)) = X.T b := by simp [mv_polynomial_var_image, reduction_problem_data.y]
    rw [hc, X.dual]
    rcases eq_or_ne a b with rfl | hab
    · simp
    · rw [if_neg hab, if_neg]
      intro h
      apply hab
      have h1 := congrArg Fin.val h
      simp at h1
      exact Fin.ext (by simpa using h1)

def empty_sum_equiv_fin_sum : Fin 0 ⊕ Fin (X.m + X.s) ≃ Fin X.m ⊕ Fin X.s :=
  (Equiv.emptySum (Fin 0) (Fin (X.m + X.s))).trans finSumFinEquiv.symm

theorem y_composed_with_equiv (A : derivation_structure_height_conjecture_bundle X) : A.local_deriv_bound.y = X.y ∘ empty_sum_equiv_fin_sum X := by
  funext p
  rcases p with i | i
  · exact i.elim0
  · first | rfl | simp [empty_sum_equiv_fin_sum, coord, reduction_problem_data.y]

theorem on_y_image (hS : X.has_nat_size g) (p : Fin X.m ⊕ Fin X.s) : bounded_dependence_with_constant g X.y (X.y p) := by
  rcases p with k | a
  · exact hS.size.1 (X.j k)
  · exact hS.size.2.2 a

theorem doubled (A : derivation_structure_height_conjecture_bundle X) (hS : X.has_nat_size g) : A.local_deriv_bound.has_nat_size (2 * g) := by
  have hy : ∀ p, A.local_deriv_bound.y p = X.y (empty_sum_equiv_fin_sum X p) := fun p => congrFun (y_composed_with_equiv X A) p
  have hle : g ≤ 2 * g := by omega
  refine ⟨?_, ?_, ?_, ?_, ⟨fun j => j.elim, fun l => ?_, fun i => ?_⟩⟩
  · rw [y_composed_with_equiv X A]
    exact (algebraicIndependent_equiv _).2 hS.indep
  · show (⊥ : IntermediateField ℚ X.K) = IntermediateField.adjoin ℚ (Set.range (Empty.elim : Empty → X.K))
    rw [Set.range_eq_empty, IntermediateField.adjoin_empty]
  · show IntermediateField.adjoin ℚ (Set.range (Sum.elim (Empty.elim : Empty → X.K) (Sum.elim X.c X.w))) = ⊤
    rw [Set.Sum.elim_range, Set.range_eq_empty, Set.empty_union]
    exact hS.top
  · have := hS.card_le
    simp only [Fintype.card_sum, Fintype.card_fin] at this
    show Fintype.card (Fin 0 ⊕ Fin (X.m + X.s)) + Fintype.card Empty + Fintype.card (X.γ ⊕ X.ι) + (X.m + X.s) ≤ 2 * g
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_empty]
    omega
  · rcases l with k | l
    · exact property_preserved_under_index_equiv _ hy (bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.valuation_algebraic_properties_and_monotonicity.evaluation_divisibility_monotone (hS.size.1 k) hle)
    · exact property_preserved_under_index_equiv _ hy (bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.valuation_algebraic_properties_and_monotonicity.evaluation_divisibility_monotone (hS.size.2.1 l) hle)
  · exact property_preserved_under_index_equiv _ hy
      (bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.valuation_algebraic_properties_and_monotonicity.evaluation_divisibility_monotone (on_y_image X hS (finSumFinEquiv.symm i)) hle)

end transcendence_basis_derivations_2

open transcendence_basis_derivations_2 in
theorem main_implication_chain_holds_height_conjecture_bundle : main_theorem_implication_chain_height_conjecture_bundle := by
  intro h_vertex _ vert X g hS
  have hT := transcendence_basis_from_hypothesis X hS
  have hB := transcendence_basis_bot_to X hT
  obtain ⟨D, h_forall_b_y, h_matrix_identity_2⟩ := h_vertex X.K ⊥ (X.m + X.s) (mv_polynomial_var_image X) hB
  have dual_derivations_to_basis : derivation_logarithmic_matrix.lattice_pairing_integer_def ⊥ D (mv_polynomial_var_image X) := ⟨fun i => h_forall_b_y i, h_matrix_identity_2⟩
  have exp_nilpotent_intertiner : ∀ E : Derivation ℚ X.K X.K, E = ∑ j, E (mv_polynomial_var_image X j) • D j :=
    fun E => vert X.K ⊥ _ (mv_polynomial_var_image X) D hB dual_derivations_to_basis E fun x hx => derivation_vanishes_on_bot X E hx
  let shift_deriv : Basis (Fin (X.m + X.s)) X.K (Derivation ℚ X.K X.K) :=
    Basis.mk (linear_independent_X X h_matrix_identity_2) fun E _ => by
      rw [exp_nilpotent_intertiner E]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have homogeneous_poly_deriv_at_zero : ∀ i, shift_deriv i = D i := fun i => Basis.mk_apply _ _ _
  have h_dual_result_2 : ∀ a, D (Fin.natAdd X.m a) = X.D a := by
    intro a
    rw [exp_nilpotent_intertiner (X.D a)]
    simp only [D_eval_on X hS, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  let A : derivation_structure_height_conjecture_bundle X := ⟨shift_deriv, hB, top_intermediate_field_fg_relative X hS, gen_is_finite_gen X hS, fun i j => by rw [homogeneous_poly_deriv_at_zero]; exact h_matrix_identity_2 i j,
    fun a => by rw [homogeneous_poly_deriv_at_zero]; exact h_dual_result_2 a⟩
  refine ⟨A, doubled X A hS, hT, fun R _ φ e => ?_⟩
  have hc : φ ∘ A.local_deriv_bound.y = (φ ∘ X.y) ∘ empty_sum_equiv_fin_sum X := by rw [y_composed_with_equiv X A]; rfl
  rw [hc]
  exact ⟨equiv_invariant_transcendence_basis_derivations_6_2 _ _, invariant_under_equiv_aeval_homogeneous_invariance _ _⟩

end bounded_height_framework.height_conjecture_bundle
