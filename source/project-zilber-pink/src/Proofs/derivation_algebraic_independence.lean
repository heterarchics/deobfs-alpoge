module
public import Proofs.partial_derivative_expansion

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.option_equiv_substitution.good_hypothesis
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.four_distinct_indices
open Fintype (card)
open bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.option_equiv_substitution.partial_derivative_expansion

section eta_nonneg

theorem alg_indep_bot_iff {F ι : Type} [Field F] [CharZero F] (x : ι → F) :
    AlgebraicIndependent (⊥ : IntermediateField ℚ F) x ↔ AlgebraicIndependent ℚ x := by
  have h := algebraicIndependent_ringHom_iff_of_comp_eq (x := x) (R := ℚ) (S := (⊥ : IntermediateField ℚ F))
    (A := F) (B := F) (IntermediateField.botEquiv ℚ F).symm.toRingEquiv (RingHom.id F) (fun _ _ h => h)
    (RingHom.ext_rat _ _)
  simpa using h

theorem transcendence_basis_bot_iff {F ι : Type} [Field F] [CharZero F] (x : ι → F) :
    IsTranscendenceBasis (⊥ : IntermediateField ℚ F) x ↔ IsTranscendenceBasis ℚ x := by
  simp only [IsTranscendenceBasis, AlgebraicIndepOn, alg_indep_bot_iff]

theorem adjoin_eq_top_is_algebraic {k : Type} [Field k] [CharZero k] (G : Set k)
    (hG : IntermediateField.adjoin ℚ G = ⊤) : Algebra.IsAlgebraic (Algebra.adjoin ℚ G) k := by
  constructor
  intro x
  have hx : x ∈ IntermediateField.adjoin ℚ G := hG ▸ IntermediateField.mem_top
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hx
  by_cases h0 : s = 0
  · rw [h0, div_zero]
    exact isAlgebraic_zero
  · refine ⟨Polynomial.C (⟨s, hs⟩ : Algebra.adjoin ℚ G) * Polynomial.X - Polynomial.C ⟨r, hr⟩, ?_, ?_⟩
    · intro h
      have h1 := congrArg (fun p => Polynomial.coeff p 1) h
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, ite_true,
        Polynomial.coeff_zero] at h1
      apply h0
      have h2 := congrArg Subtype.val h1
      simpa using h2
    · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      change s * (r / s) - r = 0
      field_simp
      ring

end eta_nonneg

section good_hypothesis
variable {γ σ k : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field k] [CharZero k] {s r : ℕ}
  (𝒮 : structure_quotient_projection_lift γ s (σ ⊕ Fin r)) (matrix_map_K_to_C : γ → k)

abbrev algebraic_closure_mv_frac (k : Type) [Field k] (s : ℕ) : Type := AlgebraicClosure (FractionRing (MvPolynomial (Fin s) k))

def mv_polynomial_vars_in_closure : Fin s → algebraic_closure_mv_frac k s := fun i => algebraMap (MvPolynomial (Fin s) k) _ (X i)

theorem derivation_extension_finite_gen (h_dual_derivations : derivation_logarithmic_matrix.existence_dual_derivations) (h_intro_34 : derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3)
    (hfg : (⊤ : IntermediateField ℚ k).FG) (D : Derivation ℚ k k) (K : Type) [Field K] [CharZero K] [Algebra k K] :
    ∃ δ : Derivation ℚ K K, ∀ x, δ (algebraMap k K x) = algebraMap k K (D x) := by
  classical
  have : IsScalarTower ℚ k K := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  obtain ⟨G, hG⟩ := hfg
  have := adjoin_eq_top_is_algebraic (G : Set k) hG
  obtain ⟨t, g_le_t, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (A := k) (G : Set k)
  have : Fintype t := ((G.finite_toSet).subset g_le_t).fintype
  obtain ⟨T', hT'⟩ := exists_isTranscendenceBasis k K
  have hx := ht.sumElim_comp (A := K) hT'
  rw [← transcendence_basis_bot_iff] at hx
  obtain ⟨part, valuation_bound_estimate_discriminant_solution_decomposition⟩ := h_dual_derivations K ⊥ _ _ hx
  have hp : ∀ j i : t, part (Sum.inr j) (algebraMap k K i) = if j = i then 1 else 0 := fun j i => by
    simpa using valuation_bound_estimate_discriminant_solution_decomposition.2 (Sum.inr j) (Sum.inr i)
  let δ : Derivation ℚ K K := ∑ i : t, algebraMap k K (D i) • part (Sum.inr i)
  refine ⟨δ, ?_⟩
  let d1 : Derivation ℚ k K := δ.compAlgebraMap k
  let d2 : Derivation ℚ k K := (Algebra.linearMap k K).compDer D
  have key := h_intro_34 k ⊥ K t (↑) ((transcendence_basis_bot_iff _).mpr ht) (d1 - d2) ?_ ?_
  · intro x
    have := congrArg (fun d : Derivation ℚ k K => d x) key
    simpa [sub_eq_zero, d1, d2] using this
  · intro x hx
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.mp hx
    exact Derivation.map_algebraMap _ q
  · intro i
    simp [d1, d2, δ, hp, Algebra.smul_def]

theorem derivation_log_derivative_ratio_algebraic_independence_integrality {γ' σ' S : Type} [Fintype γ'] [Fintype σ'] [DecidableEq σ'] [Field S] {s' r' : ℕ}
    (𝒯 : structure_quotient_projection_lift γ' s' (σ' ⊕ Fin r')) (h_eval_formulas : derivation_evaluation_formulas) (d : Derivation ℤ S S) (c : γ' → S)
    (t : Fin s' → S) (ϑ : S) (hW : poly_eval_via_split_hom c t ϑ 𝒯.W = 0) (hW' : poly_eval_via_split_hom c t ϑ (Polynomial.derivative 𝒯.W) ≠ 0)
    (hB : poly_eval_via_split_hom c t ϑ 𝒯.B ≠ 0) (l : σ' ⊕ Fin r') (hA : poly_eval_via_split_hom c t ϑ (𝒯.A l) ≠ 0) :
    𝒯.partial_derivative_log_ratio c t ϑ (Sum.elim (d ∘ c) (d ∘ t)) l = d (𝒯.submodule_finite_support_basis c t ϑ l) / 𝒯.submodule_finite_support_basis c t ϑ l := by
  unfold structure_quotient_projection_lift.partial_derivative_log_ratio structure_quotient_projection_lift.submodule_finite_support_basis
  rw [← h_eval_formulas γ' σ' S s' r' 𝒯 d c t ϑ _ hW hW', ← h_eval_formulas γ' σ' S s' r' 𝒯 d c t ϑ _ hW hW',
    Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem is_integral_adjoin_restrict {k' K : Type} [Field k'] [Field K] [CharZero K] [Algebra k' K]
    (κ' : IntermediateField ℚ K) (hκ' : ∀ x, x ∈ κ' → x ∈ Set.range (algebraMap k' K)) (R : Set K) (x : K)
    (h : IsIntegral (Algebra.adjoin κ' R) x) : IsIntegral (Algebra.adjoin k' R) x := by
  have hle : ∀ y ∈ Algebra.adjoin κ' R, y ∈ Algebra.adjoin k' R := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem z hz => exact Algebra.subset_adjoin hz
    | algebraMap z =>
      obtain ⟨a, ha⟩ := hκ' z z.2
      change (z : K) ∈ _
      rw [← ha]
      exact Subalgebra.algebraMap_mem _ a
    | add y z _ _ hy hz => exact add_mem hy hz
    | mul y z _ _ hy hz => exact mul_mem hy hz
  let φ : Algebra.adjoin κ' R →+* Algebra.adjoin k' R :=
    { toFun := fun a => ⟨a, hle a a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact IsIntegral.map_of_comp_eq φ (RingHom.id K) (by ext; rfl) h

theorem is_integral_ratio_from_derivation (hLog : derivation_logarithmic_matrix.valuation_subring_separation_derivation_logarithmic_matrix) (h_eval_formulas : derivation_evaluation_formulas) {K : Type} [Field K]
    [CharZero K] [Algebra k K] (κ' : IntermediateField ℚ K) (hκ' : ∀ x, x ∈ κ' ↔ x ∈ Set.range (algebraMap k K))
    (hfg : (⊤ : IntermediateField κ' K).FG) (D : Derivation ℚ k k) (δ : Derivation ℚ K K)
    (hδ : ∀ x, δ (algebraMap k K x) = algebraMap k K (D x)) (t : Fin s → K) (ϑ : K)
    (hW : aeval (pointwise_algebraic_independence_and_height_bound t ϑ) (subst matrix_map_K_to_C 𝒮.W) = 0) (I : Fin s → σ ⊕ Fin r)
    (hd : aeval (pointwise_algebraic_independence_and_height_bound t ϑ) (discriminant_denominator 𝒮 matrix_map_K_to_C * jacobian_determinant_partial_derivative_expansion 𝒮 matrix_map_K_to_C I) ≠ 0) (l : σ ⊕ Fin r) :
    IsIntegral (Algebra.adjoin k (Set.range fun I' =>
        aeval (pointwise_algebraic_independence_and_height_bound t ϑ) (jacobian_determinant_partial_derivative_expansion 𝒮 matrix_map_K_to_C I') / aeval (pointwise_algebraic_independence_and_height_bound t ϑ) (jacobian_determinant_partial_derivative_expansion 𝒮 matrix_map_K_to_C I)))
      (aeval (pointwise_algebraic_independence_and_height_bound t ϑ) (cofactor_expansion_partial_derivative_expansion 𝒮 matrix_map_K_to_C (fun g => D (matrix_map_K_to_C g)) I l) /
        aeval (pointwise_algebraic_independence_and_height_bound t ϑ) (discriminant_denominator 𝒮 matrix_map_K_to_C * jacobian_determinant_partial_derivative_expansion 𝒮 matrix_map_K_to_C I)) := by
  classical
  have hP : aeval (pointwise_algebraic_independence_and_height_bound t ϑ) (discriminant_denominator 𝒮 matrix_map_K_to_C) ≠ 0 := by
    rw [map_mul] at hd; exact left_ne_zero_of_mul hd
  have hμ : aeval (pointwise_algebraic_independence_and_height_bound t ϑ) (jacobian_determinant_partial_derivative_expansion 𝒮 matrix_map_K_to_C I) ≠ 0 := by
    rw [map_mul] at hd; exact right_ne_zero_of_mul hd
  have hP' := hP
  simp only [discriminant_denominator, map_mul, map_prod] at hP'
  have hW' : poly_eval_via_split_hom (algebraMap k K ∘ matrix_map_K_to_C) t ϑ (Polynomial.derivative 𝒮.W) ≠ 0 := by
    rw [eval_polynomial_mvar_subst]; exact left_ne_zero_of_mul (left_ne_zero_of_mul hP')
  have hB : poly_eval_via_split_hom (algebraMap k K ∘ matrix_map_K_to_C) t ϑ 𝒮.B ≠ 0 := by
    rw [eval_polynomial_mvar_subst]; exact right_ne_zero_of_mul (left_ne_zero_of_mul hP')
  have hA : ∀ l', poly_eval_via_split_hom (algebraMap k K ∘ matrix_map_K_to_C) t ϑ (𝒮.A l') ≠ 0 := by
    intro l'; rw [eval_polynomial_mvar_subst]
    exact (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hP')) l' (Finset.mem_univ _)
  have h_w_nonneg : poly_eval_via_split_hom (algebraMap k K ∘ matrix_map_K_to_C) t ϑ 𝒮.W = 0 := by rw [eval_polynomial_mvar_subst]; exact hW
  have exists_orthogonal_nilpotent_element : ∀ J, 𝒮.next_lead_determinant (algebraMap k K ∘ matrix_map_K_to_C) t ϑ J * aeval (pointwise_algebraic_independence_and_height_bound t ϑ) (discriminant_denominator 𝒮 matrix_map_K_to_C) ^ s =
      aeval (pointwise_algebraic_independence_and_height_bound t ϑ) (jacobian_determinant_partial_derivative_expansion 𝒮 matrix_map_K_to_C J) := fun J => jacobian_determinant_eval 𝒮 matrix_map_K_to_C t ϑ hP J
  have h_def_5 : 𝒮.next_lead_determinant (algebraMap k K ∘ matrix_map_K_to_C) t ϑ I ≠ 0 := by
    intro h; apply hμ; rw [← exists_orthogonal_nilpotent_element I, h, zero_mul]
  have hz : algebraMap k K ∘ (Sum.elim (fun g => D (matrix_map_K_to_C g)) 0 : γ ⊕ Fin s → k) =
      Sum.elim (algebraMap k K ∘ fun g => D (matrix_map_K_to_C g)) 0 := by
    funext x; cases x <;> simp
  have nonvanishing_log_representation : ∀ l', 𝒮.partial_derivative_log_ratio (algebraMap k K ∘ matrix_map_K_to_C) t ϑ (Sum.elim (algebraMap k K ∘ fun g => D (matrix_map_K_to_C g)) 0) l' *
      aeval (pointwise_algebraic_independence_and_height_bound t ϑ) (discriminant_denominator 𝒮 matrix_map_K_to_C) = aeval (pointwise_algebraic_independence_and_height_bound t ϑ) (wronskian_style_cross_term 𝒮 matrix_map_K_to_C (Sum.elim (fun g => D (matrix_map_K_to_C g)) 0) l') := by
    intro l'; rw [← hz]; exact implicit_partial_eval 𝒮 matrix_map_K_to_C t ϑ _ hP l'
  have hV : aeval (pointwise_algebraic_independence_and_height_bound t ϑ) (cofactor_expansion_partial_derivative_expansion 𝒮 matrix_map_K_to_C (fun g => D (matrix_map_K_to_C g)) I l) /
      aeval (pointwise_algebraic_independence_and_height_bound t ϑ) (discriminant_denominator 𝒮 matrix_map_K_to_C * jacobian_determinant_partial_derivative_expansion 𝒮 matrix_map_K_to_C I) =
      (𝒮.partial_derivative_log_ratio (algebraMap k K ∘ matrix_map_K_to_C) t ϑ (Sum.elim (algebraMap k K ∘ fun g => D (matrix_map_K_to_C g)) 0) l *
          𝒮.next_lead_determinant (algebraMap k K ∘ matrix_map_K_to_C) t ϑ I -
        ∑ i, 𝒮.partial_derivative_log_ratio (algebraMap k K ∘ matrix_map_K_to_C) t ϑ (Sum.elim (algebraMap k K ∘ fun g => D (matrix_map_K_to_C g)) 0) (I i) *
          𝒮.next_lead_determinant (algebraMap k K ∘ matrix_map_K_to_C) t ϑ (Function.update I i l)) / 𝒮.next_lead_determinant (algebraMap k K ∘ matrix_map_K_to_C) t ϑ I := by
    have hnum : aeval (pointwise_algebraic_independence_and_height_bound t ϑ) (cofactor_expansion_partial_derivative_expansion 𝒮 matrix_map_K_to_C (fun g => D (matrix_map_K_to_C g)) I l) =
        aeval (pointwise_algebraic_independence_and_height_bound t ϑ) (discriminant_denominator 𝒮 matrix_map_K_to_C) ^ (s + 1) *
        (𝒮.partial_derivative_log_ratio (algebraMap k K ∘ matrix_map_K_to_C) t ϑ (Sum.elim (algebraMap k K ∘ fun g => D (matrix_map_K_to_C g)) 0) l *
          𝒮.next_lead_determinant (algebraMap k K ∘ matrix_map_K_to_C) t ϑ I -
        ∑ i, 𝒮.partial_derivative_log_ratio (algebraMap k K ∘ matrix_map_K_to_C) t ϑ (Sum.elim (algebraMap k K ∘ fun g => D (matrix_map_K_to_C g)) 0) (I i) *
          𝒮.next_lead_determinant (algebraMap k K ∘ matrix_map_K_to_C) t ϑ (Function.update I i l)) := by
      simp only [cofactor_expansion_partial_derivative_expansion, map_sub, map_mul, map_sum, ← nonvanishing_log_representation, ← exists_orthogonal_nilpotent_element]
      rw [mul_sub, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun i _ => by ring
    have hden : aeval (pointwise_algebraic_independence_and_height_bound t ϑ) (discriminant_denominator 𝒮 matrix_map_K_to_C * jacobian_determinant_partial_derivative_expansion 𝒮 matrix_map_K_to_C I) =
        aeval (pointwise_algebraic_independence_and_height_bound t ϑ) (discriminant_denominator 𝒮 matrix_map_K_to_C) ^ (s + 1) * 𝒮.next_lead_determinant (algebraMap k K ∘ matrix_map_K_to_C) t ϑ I := by
      rw [map_mul, ← exists_orthogonal_nilpotent_element]; ring
    rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero _ hP)]
  by_contra hnot
  have hnot' : ¬ IsIntegral (Algebra.adjoin κ' (Set.range fun I' =>
      aeval (pointwise_algebraic_independence_and_height_bound t ϑ) (jacobian_determinant_partial_derivative_expansion 𝒮 matrix_map_K_to_C I') / aeval (pointwise_algebraic_independence_and_height_bound t ϑ) (jacobian_determinant_partial_derivative_expansion 𝒮 matrix_map_K_to_C I)))
      (aeval (pointwise_algebraic_independence_and_height_bound t ϑ) (cofactor_expansion_partial_derivative_expansion 𝒮 matrix_map_K_to_C (fun g => D (matrix_map_K_to_C g)) I l) /
        aeval (pointwise_algebraic_independence_and_height_bound t ϑ) (discriminant_denominator 𝒮 matrix_map_K_to_C * jacobian_determinant_partial_derivative_expansion 𝒮 matrix_map_K_to_C I)) :=
    fun h => hnot (is_integral_adjoin_restrict κ' (fun x hx => (hκ' x).1 hx) _ _ h)
  have h_adjoin_property : (Algebra.adjoin κ' (Set.range fun I' =>
      aeval (pointwise_algebraic_independence_and_height_bound t ϑ) (jacobian_determinant_partial_derivative_expansion 𝒮 matrix_map_K_to_C I') / aeval (pointwise_algebraic_independence_and_height_bound t ϑ) (jacobian_determinant_partial_derivative_expansion 𝒮 matrix_map_K_to_C I))).FG := by
    rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image]
    exact Subalgebra.fg_adjoin_finset _
  obtain ⟨O, a_in_o, h_valuation_5, h_open_set⟩ := hLog K κ' hfg _ h_adjoin_property _ hnot'
  have hpres : derivation_logarithmic_matrix.derivation_stable_on_subfield κ' δ := by
    intro x hx
    obtain ⟨y, rfl⟩ := (hκ' x).1 hx
    rw [hδ]; exact (hκ' _).2 ⟨_, rfl⟩
  obtain ⟨E, hE, h_existence_5⟩ := h_open_set δ hpres
  have hdc : ((δ - E).restrictScalars ℤ : Derivation ℤ K K) ∘ (algebraMap k K ∘ matrix_map_K_to_C) =
      algebraMap k K ∘ fun g => D (matrix_map_K_to_C g) := by
    funext g
    simp only [Function.comp_apply, Derivation.restrictScalars_apply, Derivation.coe_sub, Pi.sub_apply, hδ,
      hE _ ((hκ' _).2 ⟨_, rfl⟩), sub_zero]
  have hw : ∀ l', 𝒮.partial_derivative_log_ratio (algebraMap k K ∘ matrix_map_K_to_C) t ϑ
      (Sum.elim (algebraMap k K ∘ fun g => D (matrix_map_K_to_C g)) (((δ - E).restrictScalars ℤ : Derivation ℤ K K) ∘ t)) l' ∈ O := by
    intro l'
    rw [← hdc, derivation_log_derivative_ratio_algebraic_independence_integrality 𝒮 h_eval_formulas _ _ t ϑ h_w_nonneg hW' hB l' (hA l')]
    exact h_existence_5 _
  apply h_valuation_5
  rw [hV, determinant_expansion_step 𝒮 (algebraMap k K ∘ matrix_map_K_to_C) t ϑ I _ 0
    (((δ - E).restrictScalars ℤ : Derivation ℤ K K) ∘ t) l, sub_div, Finset.sum_div]
  refine sub_mem ?_ (sum_mem fun i _ => ?_)
  · rw [mul_div_assoc, div_self h_def_5, mul_one]; exact hw l
  · rw [mul_div_assoc]
    refine mul_mem (hw _) ?_
    have : 𝒮.next_lead_determinant (algebraMap k K ∘ matrix_map_K_to_C) t ϑ (Function.update I i l) / 𝒮.next_lead_determinant (algebraMap k K ∘ matrix_map_K_to_C) t ϑ I =
        aeval (pointwise_algebraic_independence_and_height_bound t ϑ) (jacobian_determinant_partial_derivative_expansion 𝒮 matrix_map_K_to_C (Function.update I i l)) / aeval (pointwise_algebraic_independence_and_height_bound t ϑ) (jacobian_determinant_partial_derivative_expansion 𝒮 matrix_map_K_to_C I) := by
      rw [← exists_orthogonal_nilpotent_element, ← exists_orthogonal_nilpotent_element, mul_div_mul_right _ _ (pow_ne_zero _ hP)]
    rw [this]
    exact a_in_o _ (Algebra.subset_adjoin ⟨_, rfl⟩)

abbrev adjoin_vars_union_element (ϑ : algebraic_closure_mv_frac k s) : IntermediateField k (algebraic_closure_mv_frac k s) :=
  IntermediateField.adjoin k (Set.range mv_polynomial_vars_in_closure ∪ {ϑ})

def vars_in_adjoin_vars_union (ϑ : algebraic_closure_mv_frac k s) : Fin s → adjoin_vars_union_element ϑ :=
  fun i => ⟨mv_polynomial_vars_in_closure i, IntermediateField.subset_adjoin _ _ (Or.inl ⟨i, rfl⟩)⟩

def element_in_adjoin_vars_union (ϑ : algebraic_closure_mv_frac k s) : adjoin_vars_union_element ϑ :=
  ⟨ϑ, IntermediateField.subset_adjoin _ _ (Or.inr rfl)⟩

omit [CharZero k] in
theorem eval_compat_vars_union (ϑ : algebraic_closure_mv_frac k s) :
    (adjoin_vars_union_element ϑ).val ∘ pointwise_algebraic_independence_and_height_bound (vars_in_adjoin_vars_union ϑ) (element_in_adjoin_vars_union ϑ) = pointwise_algebraic_independence_and_height_bound mv_polynomial_vars_in_closure ϑ := by
  funext o
  cases o <;> rfl

omit [CharZero k] in
theorem aeval_compat_adjoin_vars_union (ϑ : algebraic_closure_mv_frac k s) (p : MvPolynomial (Option (Fin s)) k) :
    (adjoin_vars_union_element ϑ).val (aeval (pointwise_algebraic_independence_and_height_bound (vars_in_adjoin_vars_union ϑ) (element_in_adjoin_vars_union ϑ)) p) = aeval (pointwise_algebraic_independence_and_height_bound mv_polynomial_vars_in_closure ϑ) p := by
  rw [MvPolynomial.comp_aeval_apply, ← eval_compat_vars_union ϑ]
  rfl

abbrev bottom_restrict_to_rationals (K : Type) [Field K] [CharZero K] [Algebra k K] : IntermediateField ℚ K :=
  (⊥ : IntermediateField k K).restrictScalars ℚ

theorem mem_bottom_restrict_iff_range {K : Type} [Field K] [CharZero K] [Algebra k K] (x : K) :
    x ∈ bottom_restrict_to_rationals (k := k) K ↔ x ∈ Set.range (algebraMap k K) := by
  rw [IntermediateField.mem_restrictScalars, IntermediateField.mem_bot]

theorem top_fg_adjoin_vars_union (ϑ : algebraic_closure_mv_frac k s) :
    (⊤ : IntermediateField (bottom_restrict_to_rationals (k := k) (adjoin_vars_union_element ϑ)) (adjoin_vars_union_element ϑ)).FG := by
  classical
  refine ⟨(Finset.univ.image (vars_in_adjoin_vars_union ϑ)) ∪ {element_in_adjoin_vars_union ϑ}, ?_⟩
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ -
  refine IntermediateField.adjoin_induction (p := fun y hy => (⟨y, hy⟩ : adjoin_vars_union_element ϑ) ∈
    IntermediateField.adjoin (bottom_restrict_to_rationals (k := k) (adjoin_vars_union_element ϑ))
      (↑((Finset.univ.image (vars_in_adjoin_vars_union ϑ)) ∪ {element_in_adjoin_vars_union ϑ}) : Set (adjoin_vars_union_element ϑ))) k ?_ ?_ ?_ ?_ ?_ hx
  · rintro y (⟨i, rfl⟩ | rfl)
    · exact IntermediateField.subset_adjoin _ _ (by simp [vars_in_adjoin_vars_union])
    · exact IntermediateField.subset_adjoin _ _ (by simp [element_in_adjoin_vars_union])
  · intro a
    have hmem : (algebraMap k (adjoin_vars_union_element ϑ) a) ∈ bottom_restrict_to_rationals (k := k) (adjoin_vars_union_element ϑ) :=
      (mem_bottom_restrict_iff_range _).2 ⟨a, rfl⟩
    exact IntermediateField.algebraMap_mem _ (⟨_, hmem⟩ : bottom_restrict_to_rationals (k := k) (adjoin_vars_union_element ϑ))
  · intro y z hy hz one_point_to_pair_snd smul_zero_is_zero
    exact IntermediateField.add_mem _ one_point_to_pair_snd smul_zero_is_zero
  · intro y hy one_point_to_pair_snd
    exact IntermediateField.inv_mem _ one_point_to_pair_snd
  · intro y z hy hz one_point_to_pair_snd smul_zero_is_zero
    exact IntermediateField.mul_mem _ one_point_to_pair_snd smul_zero_is_zero

omit [CharZero k] in
theorem is_integral_map_adjoin_image {A B : Type} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] (f : A →ₐ[k] B)
    (R : Set A) {x : A} (hx : IsIntegral (Algebra.adjoin k R) x) : IsIntegral (Algebra.adjoin k (f '' R)) (f x) := by
  have hle : ∀ a : Algebra.adjoin k R, f a ∈ Algebra.adjoin k (f '' R) := fun a => by
    rw [← AlgHom.map_adjoin]
    exact ⟨a, a.2, rfl⟩
  refine IsIntegral.map_of_comp_eq (((f.comp (Algebra.adjoin k R).val).codRestrict _ hle).toRingHom)
    f.toRingHom ?_ hx
  ext a
  rfl

theorem integral_ratio_is_integral (hLog : derivation_logarithmic_matrix.valuation_subring_separation_derivation_logarithmic_matrix) (h_dual_derivations : derivation_logarithmic_matrix.existence_dual_derivations)
    (h_intro_34 : derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3) (h_eval_formulas : derivation_evaluation_formulas) (hfg : (⊤ : IntermediateField ℚ k).FG)
    (D : Derivation ℚ k k) (ϑ : algebraic_closure_mv_frac k s) (hW : aeval (pointwise_algebraic_independence_and_height_bound mv_polynomial_vars_in_closure ϑ) (subst matrix_map_K_to_C 𝒮.W) = 0)
    (I : Fin s → σ ⊕ Fin r) (hd : aeval (pointwise_algebraic_independence_and_height_bound mv_polynomial_vars_in_closure ϑ) (discriminant_denominator 𝒮 matrix_map_K_to_C * jacobian_determinant_partial_derivative_expansion 𝒮 matrix_map_K_to_C I) ≠ 0)
    (l : σ ⊕ Fin r) :
    IsIntegral (Algebra.adjoin k (Set.range fun I' =>
        aeval (pointwise_algebraic_independence_and_height_bound mv_polynomial_vars_in_closure ϑ) (jacobian_determinant_partial_derivative_expansion 𝒮 matrix_map_K_to_C I') / aeval (pointwise_algebraic_independence_and_height_bound mv_polynomial_vars_in_closure ϑ) (jacobian_determinant_partial_derivative_expansion 𝒮 matrix_map_K_to_C I)))
      (aeval (pointwise_algebraic_independence_and_height_bound mv_polynomial_vars_in_closure ϑ) (cofactor_expansion_partial_derivative_expansion 𝒮 matrix_map_K_to_C (fun g => D (matrix_map_K_to_C g)) I l) /
        aeval (pointwise_algebraic_independence_and_height_bound mv_polynomial_vars_in_closure ϑ) (discriminant_denominator 𝒮 matrix_map_K_to_C * jacobian_determinant_partial_derivative_expansion 𝒮 matrix_map_K_to_C I)) := by
  obtain ⟨δ, hδ⟩ := derivation_extension_finite_gen h_dual_derivations h_intro_34 hfg D (adjoin_vars_union_element ϑ)
  have hW' : aeval (pointwise_algebraic_independence_and_height_bound (vars_in_adjoin_vars_union ϑ) (element_in_adjoin_vars_union ϑ)) (subst matrix_map_K_to_C 𝒮.W) = 0 := by
    apply Subtype.val_injective
    exact (aeval_compat_adjoin_vars_union ϑ _).trans hW
  have hd' : aeval (pointwise_algebraic_independence_and_height_bound (vars_in_adjoin_vars_union ϑ) (element_in_adjoin_vars_union ϑ)) (discriminant_denominator 𝒮 matrix_map_K_to_C * jacobian_determinant_partial_derivative_expansion 𝒮 matrix_map_K_to_C I) ≠ 0 := by
    intro h
    apply hd
    rw [← aeval_compat_adjoin_vars_union, h]
    rfl
  have key := is_integral_ratio_from_derivation 𝒮 matrix_map_K_to_C hLog h_eval_formulas (bottom_restrict_to_rationals (k := k) (adjoin_vars_union_element ϑ)) mem_bottom_restrict_iff_range
    (top_fg_adjoin_vars_union ϑ) D δ hδ (vars_in_adjoin_vars_union ϑ) (element_in_adjoin_vars_union ϑ) hW' I hd' l
  have is_unit_preserved_under_ring_map := is_integral_map_adjoin_image (adjoin_vars_union_element ϑ).val _ key
  have h_set_eq_singleton : (adjoin_vars_union_element ϑ).val '' (Set.range fun I' =>
      aeval (pointwise_algebraic_independence_and_height_bound (vars_in_adjoin_vars_union ϑ) (element_in_adjoin_vars_union ϑ)) (jacobian_determinant_partial_derivative_expansion 𝒮 matrix_map_K_to_C I') /
        aeval (pointwise_algebraic_independence_and_height_bound (vars_in_adjoin_vars_union ϑ) (element_in_adjoin_vars_union ϑ)) (jacobian_determinant_partial_derivative_expansion 𝒮 matrix_map_K_to_C I)) =
      Set.range fun I' => aeval (pointwise_algebraic_independence_and_height_bound mv_polynomial_vars_in_closure ϑ) (jacobian_determinant_partial_derivative_expansion 𝒮 matrix_map_K_to_C I') / aeval (pointwise_algebraic_independence_and_height_bound mv_polynomial_vars_in_closure ϑ) (jacobian_determinant_partial_derivative_expansion 𝒮 matrix_map_K_to_C I) := by
    rw [← Set.range_comp]
    congr 1
    funext I'
    rw [Function.comp_apply, map_div₀, aeval_compat_adjoin_vars_union, aeval_compat_adjoin_vars_union]
  rw [h_set_eq_singleton, map_div₀, aeval_compat_adjoin_vars_union, aeval_compat_adjoin_vars_union] at is_unit_preserved_under_ring_map
  exact is_unit_preserved_under_ring_map
end good_hypothesis
end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.option_equiv_substitution.good_hypothesis
