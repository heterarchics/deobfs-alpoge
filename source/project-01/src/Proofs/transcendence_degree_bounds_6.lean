import Proofs.valuation_transcendence
import Proofs.transcendence_basis_transfer_3

set_option autoImplicit false
namespace transcendence_main_conjectures.integral_element_degree_bounds
section full_closure_structure_instance
open MvPolynomial IntermediateField Set Module
variable {k K ι τ ν : Type} [Field k] [Field K] [Algebra k K]

theorem integrality_gluing {x : ν → K} {y : ι → K} (forall_measurable : AlgebraicIndependent k y) (top : adjoin k (range x) = ⊤)
    (h : ∀ l, IsIntegral (Algebra.adjoin k (range y)) (x l)) : IsTranscendenceBasis k y := by
  rw [forall_measurable.isTranscendenceBasis_iff_isAlgebraic, ← isAlgebraic_adjoin_iff_top]
  have : adjoin k (range x) ≤ (algebraicClosure (adjoin k (range y)) K).restrictScalars k :=
    adjoin_le_iff.2 (range_subset_iff.2 fun l => mem_algebraicClosure_iff.2 (isAlgebraic_adjoin_iff.2 (h l).isAlgebraic))
  exact ⟨fun a => mem_algebraicClosure_iff.1 (this (top ▸ mem_top))⟩

theorem finrank_adjoin_finite_subset_bound {x : ν → K} {s : ℕ} (h : ∀ l, finrank k k⟮x l⟯ ≤ s) (T : Finset ν) : finrank k (adjoin k (x '' T)) ≤ s ^ T.card := by
  induction T using Finset.cons_induction with
  | empty => rw [Finset.coe_empty, image_empty, adjoin_empty, IntermediateField.finrank_bot, Finset.card_empty, pow_zero]
  | cons a T ha ih =>
    rw [Finset.coe_cons, image_insert_eq, insert_eq, adjoin_union, Finset.card_cons, pow_succ']
    exact (finrank_sup_le _ _).trans (Nat.mul_le_mul (h a) ih)

theorem finrank_field_extension_bound [Fintype ν] {x : ν → K} {s : ℕ} (top : adjoin k (range x) = ⊤) (F : Type) [Field F] [Algebra k F] [Algebra F K]
    [IsScalarTower k F K] (h : ∀ l, finrank F F⟮x l⟯ ≤ s) : finrank F K ≤ s ^ Fintype.card ν := by
  have := finrank_adjoin_finite_subset_bound h Finset.univ
  have t : adjoin F (range x) = ⊤ := eq_top_iff.2 fun a _ =>
    (adjoin_le_iff (T := (adjoin F (range x)).restrictScalars k)).2 (subset_adjoin F _) (top ▸ mem_top)
  rwa [Finset.coe_univ, image_univ, t, finrank_top', Finset.card_univ] at this

theorem eval_one_eq_basis {F : Type} [Field F] [Algebra k F] [Algebra F K] [IsScalarTower k F K] {n : ℕ} {y : Fin n → F} (forall_measurable : AlgebraicIndependent k y)
    {a : K} {A : MvPolynomial (Fin (n + 1)) k} (e_two_arg_function : A ≠ 0) (z : aeval (Fin.cons a (algebraMap F K ∘ y) : Fin (n + 1) → K) A = 0) :
    finrank F F⟮a⟯ ≤ A.totalDegree := by
  have e : ((Polynomial.aeval a : Polynomial F →ₐ[F] K).restrictScalars k).comp ((Polynomial.mapAlgHom (aeval y)).comp
      (MvPolynomial.finSuccEquiv k n : _ →ₐ[k] _)) = aeval (Fin.cons a (algebraMap F K ∘ y) : Fin (n + 1) → K) := algHom_ext fun i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [finSuccEquiv_X_zero]
    · simp [finSuccEquiv_X_succ]
  have g_at_base : (MvPolynomial.finSuccEquiv k n A).map (aeval y : _ →ₐ[k] F).toRingHom ≠ 0 :=
    (Polynomial.map_ne_zero_iff forall_measurable).2 ((map_ne_zero_iff _ (MvPolynomial.finSuccEquiv k n).injective).2 e_two_arg_function)
  have degree_shifted_map : Polynomial.aeval a ((MvPolynomial.finSuccEquiv k n A).map (aeval y : _ →ₐ[k] F).toRingHom) = 0 := (DFunLike.congr_fun e A).trans z
  rw [adjoin.finrank (IsAlgebraic.isIntegral ⟨_, g_at_base, degree_shifted_map⟩)]
  exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd _ _ degree_shifted_map) g_at_base).trans (Polynomial.natDegree_map_le.trans
    ((natDegree_finSuccEquiv A).trans_le (degreeOf_le_totalDegree A 0)))

theorem eval_zero_implies_coefficient_zero {n : ℕ} {y : Fin n → K} (tb : IsTranscendenceBasis k y) (z : Fin (n + 1) → K) : ¬ AlgebraicIndependent k z := fun h => by
  have := h.cardinalMk_le_trdeg
  rw [← tb.cardinalMk_eq_trdeg, Cardinal.mk_fin, Cardinal.mk_fin] at this
  exact absurd (by exact_mod_cast this) (Nat.not_succ_le_self n)

theorem content_primitive_factorization {R : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] {Q : MvPolynomial τ R} (h : Q ≠ 0) :
    ∃ c ≠ (0 : R), ∃ P : MvPolynomial τ R, (∀ q, (∀ α, q ∣ P.coeff α) → IsUnit q) ∧ Q = C c * P := by
  obtain ⟨_⟩ : Nonempty (NormalizedGCDMonoid R) := inferInstance
  obtain ⟨P, hP⟩ : C (Q.support.gcd fun α => Q.coeff α) ∣ Q := (C_dvd_iff_dvd_coeff _ _).2 fun α => by
    by_cases m : α ∈ Q.support
    · exact Finset.gcd_dvd m
    · rw [notMem_support_iff.1 m]
      exact dvd_zero _
  have le : ∀ q, (∀ α, q ∣ Q.coeff α) → q ∣ Q.support.gcd fun α => Q.coeff α := fun q d => Finset.dvd_gcd fun α _ => d α
  generalize (Q.support.gcd fun α => Q.coeff α) = c at hP le
  have c0 : c ≠ 0 := fun z => h (by rw [hP, z, C_0, zero_mul])
  refine ⟨c, c0, P, fun q d => isUnit_of_dvd_one ((mul_dvd_mul_iff_left c0).1 ?_), hP⟩
  rw [mul_one]
  refine le _ fun α => ?_
  rw [hP, coeff_C_mul]
  exact mul_dvd_mul_left c (d α)

def bounded_by_m (d : ℕ) (Q : MvPolynomial τ (MvPolynomial ι k)) : Prop := ∀ α, (Q.coeff α).totalDegree ≤ d
theorem const_poly_degree_bounded {d : ℕ} {c : MvPolynomial ι k} (h : c.totalDegree ≤ d) : bounded_by_m d (C c : MvPolynomial τ _) := fun α => by
  classical
  rw [coeff_C]
  split_ifs
  · exact h
  · simp
theorem variable_degree_bounded_one (i : τ) : bounded_by_m 1 (X i : MvPolynomial τ (MvPolynomial ι k)) := fun α => by
  classical
  rw [X, coeff_monomial]
  split_ifs <;> simp
theorem entrywise_bound_mul {d e : ℕ} {P Q : MvPolynomial τ (MvPolynomial ι k)} (p : bounded_by_m d P) (q : bounded_by_m e Q) : bounded_by_m (d + e) (P * Q) := fun α => by
  classical
  rw [coeff_mul]
  exact totalDegree_finsetSum_le fun a _ => (totalDegree_mul _ _).trans (add_le_add (p _) (q _))
theorem aeval_degree_bounded {f : ν → MvPolynomial τ (MvPolynomial ι k)} (h : ∀ i, bounded_by_m 1 (f i)) (N : MvPolynomial ν k) : bounded_by_m N.totalDegree (aeval f N) := by
  have power_sum_product_bound : ∀ i m, bounded_by_m m (f i ^ m) := fun i m => by
    induction m with
    | zero => exact const_poly_degree_bounded (c := 1) (by simp)
    | succ m ih => exact pow_succ (f i) m ▸ entrywise_bound_mul ih (h i)
  have pr : ∀ (d : ν → ℕ) (T : Finset ν), bounded_by_m (∑ i ∈ T, d i) (∏ i ∈ T, f i ^ d i) := fun d T => by
    induction T using Finset.cons_induction with
    | empty => exact const_poly_degree_bounded (c := 1) (by simp)
    | cons a T ha ih =>
      rw [Finset.sum_cons, Finset.prod_cons]
      exact entrywise_bound_mul (power_sum_product_bound _ _) ih
  intro α
  rw [aeval_def, eval₂_eq, coeff_sum]
  refine totalDegree_finsetSum_le fun d hd => ?_
  have := entrywise_bound_mul (const_poly_degree_bounded (τ := τ) (c := C (N.coeff d)) (totalDegree_C _).le) (pr d d.support) α
  rw [zero_add] at this
  exact this.trans (le_totalDegree hd)

theorem encard_le_fintype_cover {α : Type} [Zero α] {S : Set α} {B : ℕ} (h : S.encard ≤ B) : ∃ b : Fin B → α, S ⊆ range b := by
  have := (finite_of_encard_le_coe h).fintype
  obtain ⟨e⟩ : Nonempty (S ↪ Fin B) := Function.Embedding.nonempty_of_card_le (by
    rw [← coe_fintypeCard] at h
    rw [Fintype.card_fin]
    exact_mod_cast h)
  exact ⟨Function.extend e Subtype.val 0, fun a ha => ⟨e ⟨a, ha⟩, e.injective.extend_apply _ _ _⟩⟩

theorem feasible_set_def [Fintype ν] {x : ν → K} {s : ℕ} {u : K} (h : u ∈ Submodule.span k (range x) ^ s) :
    ∃ c : (Fin s → ν) → k, ∑ w, c w • ∏ a, x (w a) = u := by
  rw [Submodule.span_pow] at h
  refine (Submodule.mem_span_range_iff_exists_fun k).1 (Submodule.span_mono (fun a ha => ?_) h)
  obtain ⟨f, rfl⟩ := Set.mem_pow.1 ha
  choose w hw using fun i => (f i).2
  exact ⟨w, by simp [List.prod_ofFn, hw]⟩

theorem extend_linear_combination {M : Type} [AddCommGroup M] [Module k M] [Fintype ν] [Fintype ι] (e : ν ↪ ι) (μ : ν → M) (t : ι → k) :
    ∑ j, t j • Function.extend e μ 0 j = ∑ j, (t ∘ e) j • μ j :=
  (Fintype.sum_of_injective e e.injective _ _ (fun i hi => by rw [Function.extend_apply' _ _ _ hi, Pi.zero_apply, smul_zero])
    fun i => by rw [e.injective.extend_apply]; rfl).symm

theorem mv_poly_sum_reindex [Fintype ν] [Fintype ι] (z : ν → K) (c : ι → ν → k) :
    ∑ j : ν × ι, c j.2 j.1 • (C (z j.1) * X j.2 : MvPolynomial ι K) = ∑ l, C (∑ w, c l w • z w) * X l := by
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun w _ => by rw [C_mul', C_mul', smul_assoc]

theorem linear_poly_coeff_single [Fintype ι] (u : ι → K) (l : ι) : (∑ l, C (u l) * X l : MvPolynomial ι K).coeff (Finsupp.single l 1) = u l := by
  classical
  rw [coeff_sum, Finset.sum_eq_single l (fun a _ h => ?_) (by simp)]
  · simp
  · rw [coeff_C_mul, X, coeff_monomial, if_neg, mul_zero]
    exact fun e => h (Finsupp.single_left_injective one_ne_zero e)

end full_closure_structure_instance

open MvPolynomial IntermediateField Set
open derivation_approximation_framework (ht)
open reduction_valuation_roth (value_group_of_family)
variable {k K ι τ : Type} [Field k] [Field K] [Algebra k K] [Fintype ι] {O : ValuationSubring K}

theorem gauss_val_bound_by_uniform {F : MvPolynomial τ K} {γ : O.ValueGroup} (h : ∀ α, O.valuation (F.coeff α) ≤ γ) : det_nonzero_adjoin O F ≤ γ := Finset.sup_le fun α _ => h α
theorem gauss_val_coeff_le (F : MvPolynomial τ K) (α : τ →₀ ℕ) : O.valuation (F.coeff α) ≤ det_nonzero_adjoin O F := by
  by_cases m : α ∈ F.support
  · exact Finset.le_sup (f := fun α => O.valuation (F.coeff α)) m
  · rw [notMem_support_iff.1 m, map_zero]
    exact bot_le
theorem monomial_coeff_val_bound (a : K) (β α : τ →₀ ℕ) : O.valuation ((C a * monomial β 1 : MvPolynomial τ K).coeff α) ≤ O.valuation a := by
  classical
  rw [coeff_C_mul, coeff_monomial]
  split_ifs <;> simp
theorem gauss_val_linear_eq_sup (u : ι → K) : det_nonzero_adjoin O (∑ l, C (u l) * X l : MvPolynomial ι K) = value_group_of_family O u := by
  refine le_antisymm (gauss_val_bound_by_uniform fun α => ?_) (Finset.sup_le fun l _ => linear_poly_coeff_single u l ▸ gauss_val_coeff_le _ _)
  rw [coeff_sum]
  exact O.valuation.map_sum_le fun l _ => (monomial_coeff_val_bound _ _ _).trans (derivation_approximation_framework.valuation_le_sup_weight O u l)
theorem gauss_val_pow (g : transcendence_main_conjectures.height_multiplicative_transcendence_main_conjectures) (F : MvPolynomial τ K) (J : ℕ) : det_nonzero_adjoin O (F ^ J) = det_nonzero_adjoin O F ^ J := by
  induction J with
  | zero =>
    rw [pow_zero, pow_zero]
    refine le_antisymm (gauss_val_bound_by_uniform fun α => ?_) ?_
    · simpa using monomial_coeff_val_bound (O := O) 1 0 α
    · simpa using gauss_val_coeff_le (O := O) (1 : MvPolynomial τ K) 0
  | succ J ih => rw [pow_succ, pow_succ, g, ih]

variable (k) in
def clifford_algebra_relations (y : ι → K) (F G : MvPolynomial τ K) : Prop := ∃ g, ∀ J, Le k y g (F ^ J) (G ^ J)
theorem clifford_algebra_relations.Le_refl (y : ι → K) (F : MvPolynomial τ K) : clifford_algebra_relations k y F F := ⟨0, fun _ => ⟨1, one_ne_zero, fun _ _ => by simp⟩⟩
theorem clifford_algebra_relations.trans {y : ι → K} {F G H : MvPolynomial τ K} (a : clifford_algebra_relations k y F G) (b : clifford_algebra_relations k y G H) : clifford_algebra_relations k y F H := by
  obtain ⟨g, a⟩ := a
  obtain ⟨g', b⟩ := b
  refine ⟨g' + g, fun J => ?_⟩
  obtain ⟨φ, phi_is_nonzero, a⟩ := a J
  obtain ⟨ψ, combined_map_first_component, b⟩ := b J
  refine ⟨ψ * φ, mul_ne_zero combined_map_first_component phi_is_nonzero, fun O o => ?_⟩
  rw [map_mul, mul_assoc, pow_add, ← mul_assoc (det_nonzero_adjoin O _)]
  exact (mul_le_mul' le_rfl (a O o)).trans ((mul_assoc _ _ _).ge.trans (mul_le_mul' (b O o) le_rfl))
theorem relation_symm_integral_element_degree_bounds {X : Set (τ → k)} {x x' : τ → k} (h : specialization_structure_main X x x') : specialization_structure_main X x' x := by
  obtain ⟨E, _, _, c, α, v, v', a, b, d⟩ := h
  exact ⟨E, _, _, c, α, v', v, b, a, d⟩

theorem restrict_total_degree_finrank_bound {M n s : ℕ} {x : Fin M → K} {y : Fin n → K} (tb : IsTranscendenceBasis k y) (top : adjoin k (range x) = ⊤)
    (Y_sum_component : ∀ i, y i ∈ derivation_approximation_framework.card_product_bound_T k x) (hn : n ≤ M) (rel : root_coefficient_relations k s x) : Module.finrank (adjoin k (range y)) K ≤ s ^ M := by
  obtain ⟨y', rfl⟩ : ∃ y' : Fin n → K, y' = y := ⟨y, rfl⟩
  have m : ∀ i, y' i ∈ adjoin k (range y') := fun i => subset_adjoin k _ ⟨i, rfl⟩
  generalize adjoin k (range y') = F at m
  refine (finrank_field_extension_bound top F fun l => ?_).trans_eq (by rw [Fintype.card_fin])
  obtain ⟨A, e_two_arg_function, adjoint_pair_cyclic_intertwiner_eigenvector, block_count_matrix⟩ := rel (n + 1) (by rw [Fintype.card_fin]; omega) (Fin.cons (x l) y')
    (Fin.cases (Submodule.subset_span ⟨l, rfl⟩) Y_sum_component) (eval_zero_implies_coefficient_zero tb _)
  have e : algebraMap F K ∘ (fun i => (⟨y' i, m i⟩ : F)) = y' := rfl
  have forall_measurable : AlgebraicIndependent k fun i => (⟨y' i, m i⟩ : F) := AlgebraicIndependent.of_comp F.val tb.1
  exact (eval_one_eq_basis forall_measurable e_two_arg_function (by rw [e]; exact block_count_matrix)).trans adjoint_pair_cyclic_intertwiner_eigenvector

theorem G_base_constant {ν : Type} [Fintype ν] {x : ν → K} {s : ℕ} {u : ι → K} (h : ∀ l, u l ∈ derivation_approximation_framework.card_product_bound_T k x ^ s) : ∃ t : (Fin s → ν) × ι → k,
    ∑ j, t j • (fun j : (Fin s → ν) × ι => (C (∏ a, x (j.1 a)) * X j.2 : MvPolynomial ι K)) j = ∑ l, C (u l) * X l := by
  choose c hc using fun l => feasible_set_def (h l)
  exact ⟨fun j => c j.2 j.1, (mv_poly_sum_reindex (fun w : Fin s → ν => ∏ a, x (w a)) c).trans (by simp only [hc])⟩

theorem linear_poly_ne_zero {u : ι → K} (h : u ≠ 0) : (∑ l, C (u l) * X l : MvPolynomial ι K) ≠ 0 := fun z =>
  h (_root_.funext fun l => by rw [← linear_poly_coeff_single u l, z]; rfl)

section
variable {ν : Type} {y : ι → K} (forall_measurable : AlgebraicIndependent k (algebraMap K (AlgebraicClosure K) ∘ y)) {N : MvPolynomial (τ ⊕ ι ⊕ ν) k}
include forall_measurable
omit [Fintype ι] in
theorem exists_factor_nonzero_map {t : ν → k} {F : MvPolynomial τ K} (hN : valuation_subring_not_mem_iff k y F = eval_mv_poly_map (algebraMap K _ ∘ y) (pointwise_subset_of_family_eq t N)) {δ : ℕ} (dg : matrix_entries_are_polynomials_of_bounded_degree k y δ F) :
    ∃ δ' ≤ N.totalDegree, ∃ c ≠ (0 : MvPolynomial ι k), ∃ P : MvPolynomial τ (MvPolynomial ι k), condition_P δ' P ∧ pointwise_subset_of_family_eq t N = C c * P := by
  have theta_nonvanishing_bound : pointwise_subset_of_family_eq t N ≠ 0 := fun z => by
    obtain ⟨a, a0, P, pr, q⟩ := dg
    rw [hN, z, eval_mv_poly_map, map_zero, eq_comm, mul_eq_zero, C_eq_zero, eval_mv_poly_map, map_eq_zero_iff _ (map_injective _ forall_measurable)] at q
    exact not_isUnit_zero (pr.1 0 fun α => by simp [q.resolve_left a0])
  obtain ⟨a, a0, P, pr, q⟩ := content_primitive_factorization theta_nonvanishing_bound
  refine ⟨_, Finset.sup_le fun α hα => ?_, a, a0, P, ⟨pr, rfl⟩, q⟩
  have : bounded_by_m N.totalDegree (pointwise_subset_of_family_eq t N) := aeval_degree_bounded (by
    rintro (l | l | l)
    · exact variable_degree_bounded_one l
    · exact const_poly_degree_bounded (totalDegree_X l).le
    · exact const_poly_degree_bounded ((totalDegree_C _).trans_le zero_le_one)) N
  have := this α
  rw [q, coeff_C_mul] at this
  exact (totalDegree_le_of_dvd_of_isDomain (dvd_mul_left _ _) (mul_ne_zero a0 (mem_support_iff.1 hα))).trans this

theorem growth_estimate [Fintype ν] {ν' : Type} [Fintype ν'] {μ : ν → MvPolynomial τ K} (hN : ∀ t, valuation_subring_not_mem_iff k y (∑ j, t j • μ j) = eval_mv_poly_map (algebraMap K _ ∘ y) (pointwise_subset_of_family_eq t N))
    {e : ν ↪ ν'} {X : Set (ν' → k)} {δ : ℕ}
    (im : (· ∘ e) '' X ≤ {t | ∃ c ≠ (0 : MvPolynomial ι k), ∃ P : MvPolynomial τ (MvPolynomial ι k), condition_P δ P ∧ pointwise_subset_of_family_eq t N = C c * P})
    (main_result_134 : ∀ x x', (∀ t ∈ X, matrix_entries_are_polynomials_of_bounded_degree k y δ (∑ j, t j • Function.extend e μ 0 j)) → specialization_structure_main X x x' →
      clifford_algebra_relations k y (∑ j, x' j • Function.extend e μ 0 j) (∑ j, x j • Function.extend e μ 0 j)) {z z' : ν' → k} (h : z = z' ∨ specialization_structure_main X z z') :
    clifford_algebra_relations k y (∑ j, (z ∘ e) j • μ j) (∑ j, (z' ∘ e) j • μ j) ∧ clifford_algebra_relations k y (∑ j, (z' ∘ e) j • μ j) (∑ j, (z ∘ e) j • μ j) := by
  rcases h with rfl | h
  · exact ⟨clifford_algebra_relations.Le_refl _ _, clifford_algebra_relations.Le_refl _ _⟩
  have dg : ∀ t ∈ X, matrix_entries_are_polynomials_of_bounded_degree k y δ (∑ j, t j • Function.extend e μ 0 j) := fun t ht => by
    obtain ⟨c, c0, P, pr, q⟩ := im ⟨t, ht, rfl⟩
    refine ⟨aeval (algebraMap K _ ∘ y) c, (map_ne_zero_iff _ forall_measurable).2 c0, P, pr, ?_⟩
    rw [extend_linear_combination e μ t, hN, show pointwise_subset_of_family_eq (t ∘ e) N = C c * P from q, eval_mv_poly_map, map_mul, map_C]
    rfl
  rw [← extend_linear_combination e μ z, ← extend_linear_combination e μ z']
  exact ⟨main_result_134 _ _ dg (relation_symm_integral_element_degree_bounds h), main_result_134 _ _ dg h⟩
end

theorem transcendence_basis_from_generic (reduction_map_adjoin_preserved : transcendence_main_conjectures.height_multiplicative_transcendence_main_conjectures) (eval_zero_iff_dvd_coefficients_valuation_integral_closure_2 : transcendence_main_conjectures.norm_coefficient_and_degree_property) (pair_eliminate : derivation_frame_existence.primcodable_structure.closure_under_arithmetic) : transcendence_main_conjectures.main_implication_chain_transcendence_main_conjectures_2 := by
  rintro partial_in_weierstrass main_result_implication_coefficient_valuation_bound ⟨c₁, k₁, from_2⟩ ⟨c₂, k₂, con⟩ main_result_134 lie
  obtain ⟨f, kf, hf⟩ : ∃ f : ℕ → ℕ, Computable f ∧ ∀ s, f s = s + s + (s + 2) * s ^ s :=
    ⟨_, ((pair_eliminate _ _).2 ((pair_eliminate _ _).2 Computable.id Computable.id).1 ((pair_eliminate _ _).2 ((pair_eliminate _ _).2 Computable.id (Computable.const 2)).1
      ((pair_eliminate _ _).2 Computable.id Computable.id).2.2.1).2.1).1, fun _ => rfl⟩
  have a1 : Computable fun s => f s + 1 := ((pair_eliminate f fun _ => 1).2 kf (Computable.const 1)).1
  have a2 : Computable fun s => c₂ (c₁ (f s)) := k₂.comp (k₁.comp kf)
  have a3 := ((pair_eliminate _ _).2 a1 a2).2.1
  have a_le_t_minus_invR_times_J_with_Q := ((pair_eliminate _ _).2 a3 (Computable.const 1)).1
  refine ⟨fun s => (f s + 1) * c₂ (c₁ (f s)) + 1, a_le_t_minus_invR_times_J_with_Q, ?_⟩
  intro s k K _ _ _ _ fg σ _ _ ac M hM x x1 top rel U hU
  obtain ⟨n, hn, y, forall_measurable, Y_sum_component, hh, int⟩ := partial_in_weierstrass k K (Fin M) x
  have tb := integrality_gluing forall_measurable top int
  rw [Fintype.card_fin] at hn
  rcases isEmpty_or_nonempty (Fin n) with em | ne
  · refine ⟨0, Fin.last _, Fin.last_pos, 0, fun J => ⟨1, one_ne_zero, fun O b p => ?_⟩⟩
    obtain ⟨-, -, u, i, d, -⟩ := p
    exact ((d.1.isEmpty_iff_isAlgebraic.2 (tb.isEmpty_iff_isAlgebraic.1 em)).false i).elim
  have s0 : 0 < s := (Fin.pos_iff_nonempty.2 ne).trans_le (hn.trans hM)
  have fr := (restrict_total_degree_finrank_bound tb top Y_sum_component hn rel).trans (Nat.pow_le_pow_right s0 hM)
  obtain ⟨μ, hμ⟩ : ∃ μ : (Fin s → Fin M) × Fin s → MvPolynomial (Fin s) K, μ = fun j => C (∏ a, x (j.1 a)) * X j.2 := ⟨_, rfl⟩
  obtain ⟨N, good_data_structure_homogeneous_approximation_4, hN⟩ := main_result_implication_coefficient_valuation_bound k K fg (Fin n) ac ne (Fin s) y tb _ μ s fun j => by
    rw [hμ]
    refine ⟨(totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X]), fun O o => gauss_val_bound_by_uniform fun α => (monomial_coeff_val_bound _ _ _).trans ?_⟩
    rw [map_prod, ← hh O o]
    exact (Finset.prod_le_pow_card _ _ _ fun a _ => derivation_approximation_framework.valuation_le_height x O _).trans_eq (by simp)
  replace good_data_structure_homogeneous_approximation_4 : N.totalDegree ≤ f s := good_data_structure_homogeneous_approximation_4.trans ((Nat.mul_le_mul_left _ fr).trans (hf s ▸ Nat.le_add_left _ _))
  have cd : Fintype.card (Fin s) + Fintype.card (Fin n) + Fintype.card ((Fin s → Fin M) × Fin s) ≤ f s := by
    have := Nat.pow_le_pow_left hM s
    simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_fun, hf]
    nlinarith
  choose m hm X e cut im using from_2 (f s) k _ _ _ N cd good_data_structure_homogeneous_approximation_4
  choose S Sc hS using fun δ => con (c₁ (f s)) k (m δ) (hm δ) (X δ) (cut δ)
  choose b hb using fun δ => encard_le_fintype_cover (Sc δ)
  have alg_indep_hyp : AlgebraicIndependent k (algebraMap K (AlgebraicClosure K) ∘ y) :=
    forall_measurable.map' (f := IsScalarTower.toAlgHom k K (AlgebraicClosure K)) (algebraMap K _).injective
  have key : ∀ i, ∃ p : Fin (f s + 1) × Fin (c₂ (c₁ (f s))), clifford_algebra_relations k y (∑ l, C (U i l) * MvPolynomial.X l) (∑ j, (b p.1 p.2 ∘ e p.1) j • μ j) ∧
      clifford_algebra_relations k y (∑ j, (b p.1 p.2 ∘ e p.1) j • μ j) (∑ l, C (U i l) * MvPolynomial.X l) := fun i => by
    obtain ⟨t, lift_upper_half_plane⟩ := G_base_constant (hU i).2
    rw [← hμ] at lift_upper_half_plane
    obtain ⟨δ, dg⟩ := (eval_zero_iff_dvd_coefficients_valuation_integral_closure_2 k K fg _ ac ne _ y tb _).2.1 (linear_poly_ne_zero (hU i).1)
    rw [← lift_upper_half_plane] at dg ⊢
    obtain ⟨δ', le, h⟩ := exists_factor_nonzero_map alg_indep_hyp (hN t) dg
    obtain ⟨z, hz, rfl⟩ := (im δ').ge h
    obtain ⟨z', hz', l⟩ := hS _ z hz
    obtain ⟨r, rfl⟩ := hb _ hz'
    exact ⟨(⟨δ', Nat.lt_succ_of_le (le.trans good_data_structure_homogeneous_approximation_4)⟩, r), growth_estimate alg_indep_hyp hN (im δ').le
      (fun x x' => main_result_134 k K fg _ ac ne _ y tb _ _ _ δ' x x') l⟩
  choose p hp using key
  obtain ⟨i, j, nat_log_eval, e⟩ : ∃ i j, i < j ∧ p i = p j := by
    obtain ⟨i, j, nat_log_eval, e⟩ := Fintype.exists_ne_map_eq_of_card_lt p (by simp only [Fintype.card_prod, Fintype.card_fin]; omega)
    exact nat_log_eval.lt_or_gt.elim (⟨i, j, ·, e⟩) (⟨j, i, ·, e.symm⟩)
  obtain ⟨g, hg⟩ := (hp j).1.trans (e ▸ (hp i).2)
  refine ⟨i, j, nat_log_eval, g, fun J => ?_⟩
  obtain ⟨φ, phi_is_nonzero, h⟩ := hg J
  refine ⟨φ, phi_is_nonzero, fun O b pd => ?_⟩
  have valuation_span_power_height_bound := lie k K fg σ _ _ x y x1 tb hh O b pd
  have := h O valuation_span_power_height_bound
  rwa [gauss_val_pow reduction_map_adjoin_preserved, gauss_val_pow reduction_map_adjoin_preserved, gauss_val_linear_eq_sup, gauss_val_linear_eq_sup, ← hh O valuation_span_power_height_bound.1] at this

end transcendence_main_conjectures.integral_element_degree_bounds
