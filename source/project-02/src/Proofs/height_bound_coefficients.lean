module
public import Proofs.valuation_height_bound
public import Proofs.poly_coefficient_norms

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.iterated_approximation_valuations.regularity_lift_condition
open NumberField Height Module MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

private theorem mvpoly_bound_monotone {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : bounded_height_number_field_structure g P) :
    bounded_height_number_field_structure g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem coeff_sum_support_subset {σ : Type} {P : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ s) :
    ∑ a ∈ s, (P.coeff a).natAbs = ∑ a ∈ P.support, (P.coeff a).natAbs :=
  (Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]).symm

private theorem coeff_sum_subtriangle {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P - Q).support, ((P - Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  rw [← coeff_sum_support_subset (support_sub σ P Q),
    ← coeff_sum_support_subset (s := P.support ∪ Q.support) Finset.subset_union_left,
    ← coeff_sum_support_subset (s := P.support ∪ Q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_sub_le _ _

private theorem nat_abs_coeff_sum_invariant_under_injective_rename {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ ℤ) :
    ∑ a ∈ (rename f P).support, ((rename f P).coeff a).natAbs =
      ∑ a ∈ P.support, (P.coeff a).natAbs := by
  classical
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simp [coeff_rename_mapDomain f hf]

private theorem height_bound_option_variable {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure g P) :
    bounded_height_number_field_structure (g + 1) (X none - rename some P : MvPolynomial (Option σ) ℤ) := by
  refine ⟨(totalDegree_sub _ _).trans (max_le ?_ ?_), (coeff_sum_subtriangle _ _).trans ?_⟩
  · rw [totalDegree_X]
    omega
  · exact (totalDegree_rename_le _ _).trans (hP.1.trans (Nat.le_succ g))
  · classical
    rw [nat_abs_coeff_sum_invariant_under_injective_rename (Option.some_injective σ), support_X, Finset.sum_singleton,
      coeff_X]
    simp only [ite_true, Int.natAbs_one, pow_succ]
    have := hP.2
    have : 1 ≤ 2 ^ g := Nat.one_le_two_pow
    omega

private theorem X_minus_rename_nonzero {σ : Type} (P : MvPolynomial σ ℤ) :
    (X none - rename some P : MvPolynomial (Option σ) ℤ) ≠ 0 := by
  intro h
  have := congrArg (aeval fun o : Option σ => o.elim (P + 1) X) h
  rw [map_sub, aeval_X, aeval_rename] at this
  simp [Function.comp_def] at this

private theorem degree_bound_aeval_2 {τ K : Type} [CommRing K] {g : ℕ} (y : τ → K)
    {P : MvPolynomial τ ℤ} (hP : bounded_height_number_field_structure g P) : bounded_dependence_with_constant (g + 1) y (aeval y P) := by
  refine ⟨X none - rename some P, X_minus_rename_nonzero P, height_bound_option_variable hP, ?_⟩
  rw [map_sub, aeval_X, aeval_rename]
  simp [Function.comp_def]

private theorem base_case_schanuel_main_existence {τ K : Type} [CommRing K] (y : τ → K) (a : τ) : bounded_dependence_with_constant 1 y (y a) := by
  have kernel_nonzero : (X none - X (some a) : MvPolynomial (Option τ) ℤ) ≠ 0 := sub_ne_zero.mpr fun h => by
    have := X_injective (R := ℤ) h
    simp at this
  have hb : bounded_height_number_field_structure 1 (X none - X (some a) : MvPolynomial (Option τ) ℤ) := by
    refine ⟨(totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (totalDegree_X _).le), ?_⟩
    refine (coeff_sum_subtriangle _ _).trans ?_
    simp [support_X, coeff_X]
  refine ⟨_, kernel_nonzero, hb, ?_⟩
  simp

private theorem g_tightness_option_equiv {σ : Type} {g : ℕ} {R : MvPolynomial (Option σ) ℤ}
    (hR : bounded_height_number_field_structure g R) : bounded_univariate_poly_of_mv g (optionEquivLeft ℤ σ R) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := bounded_poly_closure_properties_holds σ σ g g 0 0
  exact h R hR

private theorem aeval_optionEquivLeft_eval2 {σ A : Type} [CommRing A] (a : A) (v : σ → A)
    (P : MvPolynomial (Option σ) ℤ) :
    aeval (fun o : Option σ => o.elim a v) P =
      (optionEquivLeft ℤ σ P).eval₂ (aeval v).toRingHom a := by
  induction P using MvPolynomial.induction_on with
  | C r => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

private theorem alg_indep_aeval_nonzero_parametrized_height_bounds_2 {τ K : Type} [Field K] [CharZero K] {y : τ → K}
    (hy : AlgebraicIndependent ℚ y) {c : MvPolynomial τ ℤ} (hc : c ≠ 0) : aeval y c ≠ 0 := by
  intro h
  rw [← MvPolynomial.aeval_map_algebraMap ℚ] at h
  refine hc (map_injective _ (algebraMap ℤ ℚ).injective_int ?_)
  rw [algebraicIndependent_iff.1 hy _ h, map_zero]

private theorem valuation_aeval_commutes_parametrized_height_bounds_2 {ι K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) (w : ι → K)
    (hw : ∀ l, w l ∈ z.A) (Q : MvPolynomial ι ℤ) :
    aeval w Q ∈ z.A ∧ z.val (aeval w Q) = aeval (z.val ∘ w) Q := by
  classical
  set ψ : MvPolynomial ι ℤ →+* z.A := eval₂Hom (Int.castRingHom z.A) fun l => ⟨w l, hw l⟩
  have h1 : z.A.subtype.comp ψ = (aeval w).toRingHom :=
    ringHom_ext (fun r => by simp [ψ]) fun l => by simp [ψ]
  have h2 : z.φ.comp ψ = (aeval (z.val ∘ w)).toRingHom :=
    ringHom_ext (fun r => by simp [ψ]) fun l => by simp [ψ, pointed_stalk_hom.val, hw l]
  have e : aeval w Q = ψ Q := (congrArg (· Q) h1).symm
  have hmem : aeval w Q ∈ z.A := e ▸ (ψ Q).2
  refine ⟨hmem, ?_⟩
  rw [pointed_stalk_hom.val, dite_eq_left hmem, show (⟨aeval w Q, hmem⟩ : z.A) = ψ Q from Subtype.ext e]
  exact congrArg (· Q) h2

private theorem valuation_zero_at_zero_valuation_residue_field_approximation {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) : z.val 0 = 0 := by
  rw [pointed_stalk_hom.val, dite_eq_left z.A.zero_mem]
  exact map_zero z.φ

theorem logHeight_bound_iterated {G : ℕ → ℕ} (hR : parametrized_height_bounds.log_height_bounds_2 G) {K : Type} [Field K] [CharZero K] {τ : Type}
    [Fintype τ] {v : τ → K} (frame_derivative_formula : AlgebraicIndependent ℚ v) {m m' : ℕ} (hm : m + 1 ≤ m') {x : K}
    (hx : bounded_dependence_with_constant m v x) {F : Type} [Field F] [NumberField F] (z : pointed_stalk_hom K F) (hz : has_basis_decomposition m' v z) :
    logHeight₁ (z.val x) ≤ G m * (finrank ℚ F + ∑ a, logHeight₁ (z.val (v a))) := by
  classical
  obtain ⟨H, h_alg_indep_apply, h_second_component_24, h_remaining_21⟩ := hx
  have h_exists_poly : ∀ a, v a ∈ z.A := fun a =>
    (hz (v a) (let ⟨P, hP0, hPb, h_matrix_identity⟩ := base_case_schanuel_main_existence v a; ⟨P, hP0, mvpoly_bound_monotone (by omega) hPb, h_matrix_identity⟩)).1
  have hxA : x ∈ z.A := (hz x ⟨H, h_alg_indep_apply, mvpoly_bound_monotone (by omega) h_second_component_24, h_remaining_21⟩).1
  have hRb : bounded_univariate_poly_of_mv m (optionEquivLeft ℤ τ H) := g_tightness_option_equiv h_second_component_24
  have r_nonneg : optionEquivLeft ℤ τ H ≠ 0 := fun h =>
    h_alg_indep_apply ((optionEquivLeft ℤ τ).injective (h.trans (map_zero _).symm))
  have hq : (optionEquivLeft ℤ τ H).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr r_nonneg
  have hc : aeval v (optionEquivLeft ℤ τ H).leadingCoeff ≠ 0 := alg_indep_aeval_nonzero_parametrized_height_bounds_2 frame_derivative_formula hq
  have hermitian_matrix_eq : bounded_dependence_with_constant m' v (aeval v (optionEquivLeft ℤ τ H).leadingCoeff) :=
    let ⟨P, hP0, hPb, h_matrix_identity⟩ := degree_bound_aeval_2 v (hRb.2 (optionEquivLeft ℤ τ H).natDegree)
    ⟨P, hP0, mvpoly_bound_monotone hm hPb, h_matrix_identity⟩
  have hcz := (hz _ hermitian_matrix_eq).2 hc
  rw [(valuation_aeval_commutes_parametrized_height_bounds_2 z v h_exists_poly _).2] at hcz
  have hw : ∀ o, (fun o : Option τ => o.elim x v) o ∈ z.A := fun o => by cases o <;> simp [hxA, h_exists_poly]
  have aeval_vanishes_4 := (valuation_aeval_commutes_parametrized_height_bounds_2 z _ hw H).2
  rw [h_remaining_21, valuation_zero_at_zero_valuation_residue_field_approximation] at aeval_vanishes_4
  have hcomp : (z.val ∘ fun o : Option τ => o.elim x v) = fun o => o.elim (z.val x) (z.val ∘ v) := by
    funext o
    cases o <;> rfl
  rw [hcomp, aeval_optionEquivLeft_eval2] at aeval_vanishes_4
  have key := hR m F τ (z.val ∘ v) (z.val x) _ hRb ⟨_, hcz⟩ aeval_vanishes_4.symm
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have e : ∀ y : F, diophantine_approximation_height_bounds.ht y = logHeight₁ y / finrank ℚ F := fun y => rfl
  simp only [e, Function.comp_apply, ← Finset.sum_div] at key
  rw [div_le_iff₀ hF] at key
  calc logHeight₁ (z.val x) ≤ G m * (1 + (∑ a, logHeight₁ (z.val (v a))) / finrank ℚ F) * finrank ℚ F := key
    _ = G m * (finrank ℚ F + ∑ a, logHeight₁ (z.val (v a))) := by field_simp

end valuation_height_bounds_3.derivation_height_main.iterated_approximation_valuations.regularity_lift_condition
