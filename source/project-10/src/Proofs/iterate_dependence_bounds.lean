module
public import Proofs.coeff_sum_submultiplicative

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.size_bound_class.coefficient_norm_and_ball_containment
open MvPolynomial

variable {G : ℕ → ℕ}

theorem grow_fun_quadratic_lower_bound (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

theorem monotone_growth_bound (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b ≤ G b := by
  nlinarith [grow_fun_quadratic_lower_bound hG b]

theorem iterate_growth_lower_bound_field_extension_transfer (hG : good_function_structure_probabilistic_independence_bounds G) (k b : ℕ) : b ≤ G^[k] b := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (monotone_growth_bound hG _)

theorem iterate_monotone_in_iterations_coefficient_norm_and_ball_containment (hG : good_function_structure_probabilistic_independence_bounds G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, Function.iterate_add_apply]
  exact iterate_growth_lower_bound_field_extension_transfer hG k _

theorem monotone_in_degree_parameter_height_bound_implication_chain {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x :=
  let ⟨H, h_alg_indep_apply, h_second_component_6, hH⟩ := hx
  ⟨H, h_alg_indep_apply, poly_degree_monotone_algebraic_independence_bounding h h_second_component_6, hH⟩

theorem approximant_is_algebraic {τ K : Type} [Field K] [CharZero K] {y : τ → K}
    (hy : AlgebraicIndependent ℚ y) {g : ℕ} {x : K} (hx : bounded_dependence_with_constant g y x) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x := by
  obtain ⟨H, h_alg_indep_apply, -, hH⟩ := hx
  refine not_not.mp fun h => h_alg_indep_apply ?_
  have hind := (hy.option_iff_transcendental x).mpr h
  refine map_injective (algebraMap ℤ ℚ) (RingHom.injective_int _) (hind ?_)
  rw [aeval_map_algebraMap, map_zero, map_zero]
  exact hH

theorem algebraic_element_breaks_independence {ι K : Type} [Field K] [CharZero K] {y : ι → K} {x : K}
    (hx : IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x) :
    ¬ AlgebraicIndependent ℚ (fun o : Option ι => o.elim x y) := fun h =>
  (AlgebraicIndependent.option_iff.mp h).2 hx

theorem extract_independent_subset_with_algebraic_span {τ γ K : Type} [Field K] [CharZero K] (y : τ → K) (c : γ → K) :
    ∃ Y₂ J : Set K, Y₂ ⊆ Set.range y ∧ J ⊆ Set.range c ∪ Y₂ ∧
      AlgebraicIndependent (gen c) (Subtype.val : Y₂ → K) ∧
      AlgebraicIndependent ℚ (Subtype.val : J → K) ∧
      ∀ x : K, IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x →
        IsAlgebraic (Algebra.adjoin ℚ J) x := by
  obtain ⟨Y₂, h_map_im_eq⟩ := (AlgebraicIndependent.matroid (gen c) K).exists_isBasis (Set.range y)
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := (AlgebraicIndependent.matroid ℚ K).exists_isBasis (Set.range c ∪ Y₂)
  have matroid_basis_iff := AlgebraicIndependent.matroid_isBasis_iff.mp h_map_im_eq
  have hJ' := AlgebraicIndependent.matroid_isBasis_iff.mp left_kernel_of_one_minus_eps
  refine ⟨Y₂, J, matroid_basis_iff.2.1, hJ'.2.1, matroid_basis_iff.1, hJ'.1, fun x hx =>
    IsAlgebraic.adjoin_of_forall_isAlgebraic (R := ℚ) (S := K) (t := J) ?_ hx⟩
  rintro _ ⟨⟨i, rfl⟩, -⟩
  rw [AlgebraicIndependent.isAlgebraic_adjoin_iff_of_matroid_isBasis left_kernel_of_one_minus_eps]
  have h1 : IsAlgebraic (IntermediateField.adjoin (gen c) Y₂) (y i) :=
    IntermediateField.isAlgebraic_adjoin_iff.mpr (matroid_basis_iff.2.2 _ ⟨i, rfl⟩)
  have h2 : IsAlgebraic ((IntermediateField.adjoin (gen c) Y₂).restrictScalars ℚ) (y i) := h1
  rw [IntermediateField.adjoin_adjoin_left] at h2
  exact IntermediateField.isAlgebraic_adjoin_iff.mp h2

theorem span_monotone_in_intermediate_field {K : Type} [Field K] [CharZero K] {L F : IntermediateField ℚ K}
    (h : L ≤ F) {s : Set K} {x : K} (hx : x ∈ Submodule.span L s) : x ∈ Submodule.span F s := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx => exact Submodule.smul_mem _ (⟨a, h a.2⟩ : F) hx

theorem refine_coefficients_with_height_bound (hG : good_function_structure_probabilistic_independence_bounds G) (h_intro_var_36 : number_field_p_adic_transfer G) (cramer_rule_det : cramer_rule_determinant G)
    (E : alg_indep_data_algebraic_independence_bounding) {g e : ℕ} {γ ι B Y : Type} [Fintype ι] (c : γ → E.K)
    (hc : ∀ i, bounded_dependence_with_constant g E.y (c i)) (independent_on_Z : g ≤ e) (hι : Fintype.card ι ≤ e) (y₂ : Y → E.K)
    (hy₂ : AlgebraicIndependent (gen c) y₂) (R : Option ι → B → MvPolynomial (Y ⊕ γ) ℤ)
    (hR : ∀ k b, main_estimates_and_descent e (R k b)) (a : ι → E.K) (ha : ∀ j, a j ∈ gen c)
    (h_solution_exists : ∀ b, aeval (Sum.elim y₂ c) (R none b) =
      ∑ j, a j * aeval (Sum.elim y₂ c) (R (some j) b)) :
    ∃ a' : ι → E.K, (∀ j, a' j ∈ gen c ∧ bounded_dependence_with_constant (G (G e)) E.y (a' j)) ∧
      ∀ b, aeval (Sum.elim y₂ c) (R none b) =
        ∑ j, a' j * aeval (Sum.elim y₂ c) (R (some j) b) := by
  classical
  let supported_by_K_only : γ → gen c := fun i => ⟨c i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  let ψ : MvPolynomial γ ℤ →+* gen c := aeval (R := ℤ) supported_by_K_only
  let f : MvPolynomial (Y ⊕ γ) ℤ → (Y →₀ ℕ) → E.K := fun P m =>
    (ψ ((sumAlgEquiv ℤ Y γ P).coeff m) : E.K)
  have hf : ∀ P m, f P m = aeval c ((sumAlgEquiv ℤ Y γ P).coeff m) := fun P m => by
    change algebraMap (gen c) E.K (aeval supported_by_K_only _) = _
    rw [← aeval_algebraMap_apply]
    rfl
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ P, aeval y₂ (map ψ (sumAlgEquiv ℤ Y γ P)) = aeval (Sum.elim y₂ c) P := fun P => by
    rw [aeval_map_sumAlgEquiv_compat]
    rfl
  have key : ∀ a : ι → E.K, (∀ j, a j ∈ gen c) → ∀ b,
      (aeval (Sum.elim y₂ c) (R none b) = ∑ j, a j * aeval (Sum.elim y₂ c) (R (some j) b) ↔
        ∀ m, f (R none b) m = ∑ j, a j * f (R (some j) b) m) := by
    intro a ha b
    let false_paired_element_from_galois : ι → gen c := fun j => ⟨a j, ha j⟩
    let Φ := map ψ (sumAlgEquiv ℤ Y γ (R none b)) -
      ∑ j, C (false_paired_element_from_galois j) * map ψ (sumAlgEquiv ℤ Y γ (R (some j) b))
    have h1 : aeval y₂ Φ = aeval (Sum.elim y₂ c) (R none b) -
        ∑ j, a j * aeval (Sum.elim y₂ c) (R (some j) b) := by
      simp [Φ, homogeneous_form_eval_diophantine_approximation_main_2, false_paired_element_from_galois]
    have h2 : ∀ m, ((Φ.coeff m : gen c) : E.K) =
        f (R none b) m - ∑ j, a j * f (R (some j) b) m := by
      intro m
      simp [Φ, f, false_paired_element_from_galois, coeff_map]
    rw [← sub_eq_zero, ← h1]
    constructor
    · intro h m
      have hΦ : Φ = 0 := hy₂ (by rw [h, map_zero])
      rw [← sub_eq_zero, ← h2, hΦ]
      simp
    · intro h
      have hΦ : Φ = 0 := by
        ext m
        have := h2 m
        rw [h m, sub_self] at this
        exact_mod_cast this
      rw [hΦ, map_zero]
  have hentry : ∀ k b m, f (R k b) m ∈ gen c ∧ bounded_dependence_with_constant (G e) E.y (f (R k b) m) := fun k b m =>
    ⟨SetLike.coe_mem _, (h_intro_var_36 E e γ).1 c _ (fun l => monotone_in_degree_parameter_height_bound_implication_chain independent_on_Z (hc l))
      ⟨_, 1, height_sum_alg_equiv_coeff (hR k b) m, poly_degree_monotone_algebraic_independence_bounding (Nat.zero_le _) degree_bound_of_one_bounded_complexity_framework,
        by simp, by rw [hf]; simp⟩⟩
  obtain ⟨a', ha', h_sum_extend⟩ := cramer_rule_det E (G e) (gen c) (B × (Y →₀ ℕ)) ι
    (fun p j => f (R (some j) p.1) p.2) (fun p => f (R none p.1) p.2)
    (hι.trans (monotone_growth_bound hG e)) (fun p => ⟨hentry _ _ _, fun j => hentry _ _ _⟩)
    ⟨a, fun p => by rw [(key a ha p.1).mp (h_solution_exists p.1) p.2]; simp [mul_comm]⟩
  refine ⟨a', ha', fun b => (key a' (fun j => (ha' j).1) b).mpr fun m => ?_⟩
  rw [← h_sum_extend (b, m)]
  simp [mul_comm]

end bounded_height_framework.V.algebraic_independence_bounding.size_bound_class.coefficient_norm_and_ball_containment
