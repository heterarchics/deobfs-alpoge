module
public import Proofs.subst_degree_bound
public import Proofs.derivation_algebraic_independence

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.option_equiv_substitution
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.four_distinct_indices
open Fintype (card)
open bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.option_equiv_substitution.partial_derivative_expansion bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.option_equiv_substitution.subst_degree_bounds bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.option_equiv_substitution.good_hypothesis

section gl_final_implication
variable {γ σ k : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field k] {s r : ℕ}
  (𝒮 : structure_quotient_projection_lift γ s (σ ⊕ Fin r)) (matrix_map_K_to_C : γ → k)

def mv_polynomial_option_construction (seminorm_vanishes_on_j : γ → k) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) :
    Option (Fin s → σ ⊕ Fin r) → MvPolynomial (Option (Fin s)) k :=
  fun o => Option.elim o (cofactor_expansion_partial_derivative_expansion 𝒮 matrix_map_K_to_C seminorm_vanishes_on_j I l) fun I' => discriminant_denominator 𝒮 matrix_map_K_to_C * jacobian_determinant_partial_derivative_expansion 𝒮 matrix_map_K_to_C I'

def denominator_polynomial_def (I : Fin s → σ ⊕ Fin r) : MvPolynomial (Option (Fin s)) k := discriminant_denominator 𝒮 matrix_map_K_to_C * jacobian_determinant_partial_derivative_expansion 𝒮 matrix_map_K_to_C I

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem option_eval2_eq_aeval {S : Type} [CommRing S] [Algebra k S] (t : Fin s → S) (ϑ : S)
    (p : MvPolynomial (Option (Fin s)) k) :
    (optionEquivLeft k (Fin s) p).eval₂ (aeval t).toRingHom ϑ = aeval (pointwise_algebraic_independence_and_height_bound t ϑ) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p q hp hq => simp only [map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p n hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    cases n with
    | none => simp [optionEquivLeft_X_none, pointwise_algebraic_independence_and_height_bound]
    | some i => simp [optionEquivLeft_X_some, pointwise_algebraic_independence_and_height_bound]

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem optionEquiv_aeval_single_var (ϑ : algebraic_closure_mv_frac k s) (p : MvPolynomial (Option (Fin s)) k) :
    Polynomial.aeval ϑ (optionEquivLeft k (Fin s) p) = aeval (pointwise_algebraic_independence_and_height_bound mv_polynomial_vars_in_closure ϑ) p := by
  have is_unit_preserved_under_ring_map : algebraMap (MvPolynomial (Fin s) k) (algebraic_closure_mv_frac k s) = (aeval mv_polynomial_vars_in_closure).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => by simp [mv_polynomial_vars_in_closure])
    simp [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin s) k) (algebraic_closure_mv_frac k s)]
  rw [Polynomial.aeval_def, is_unit_preserved_under_ring_map, option_eval2_eq_aeval]

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem optionEquiv_subst_map (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    optionEquivLeft k (Fin s) (subst matrix_map_K_to_C h) =
      h.map (eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C (matrix_map_K_to_C g)) X)) := by
  have hc : (optionEquivLeft k (Fin s)).toRingHom.comp
      (eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C (matrix_map_K_to_C g)) (fun i => X (some i)))) =
      Polynomial.C.comp (eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C (matrix_map_K_to_C g)) X)) := by
    refine MvPolynomial.ringHom_ext (fun n => by simp) (fun i => ?_)
    cases i <;> simp [optionEquivLeft_C, optionEquivLeft_X_some]
  have := Polynomial.hom_eval₂ h
    (eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C (matrix_map_K_to_C g)) (fun i => X (some i))))
    (optionEquivLeft k (Fin s)).toRingHom (X none)
  simp only [subst]
  rw [show (optionEquivLeft k (Fin s)) _ = (optionEquivLeft k (Fin s)).toRingHom _ from rfl, this, hc]
  simp [optionEquivLeft_X_none, Polynomial.map]

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem optionEquiv_subst_monic : (optionEquivLeft k (Fin s) (subst matrix_map_K_to_C 𝒮.W)).Monic := by
  rw [optionEquiv_subst_map]
  exact 𝒮.monic.map _

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem optionEquiv_subst_natDegree_le : (optionEquivLeft k (Fin s) (subst matrix_map_K_to_C 𝒮.W)).natDegree ≤ 𝒮.W.natDegree := by
  rw [optionEquiv_subst_map]
  exact Polynomial.natDegree_map_le

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem generic_points_algebraically_independent : AlgebraicIndependent k (mv_polynomial_vars_in_closure : Fin s → algebraic_closure_mv_frac k s) := by
  have hinj : Function.Injective (IsScalarTower.toAlgHom k (MvPolynomial (Fin s) k) (algebraic_closure_mv_frac k s)) := by
    rw [IsScalarTower.coe_toAlgHom', IsScalarTower.algebraMap_eq (MvPolynomial (Fin s) k)
      (FractionRing (MvPolynomial (Fin s) k)) (algebraic_closure_mv_frac k s), RingHom.coe_comp]
    exact (algebraMap (FractionRing (MvPolynomial (Fin s) k)) (algebraic_closure_mv_frac k s)).injective.comp
      (IsFractionRing.injective _ _)
  have h := (MvPolynomial.algebraicIndependent_X (Fin s) k).map' hinj
  have he : (IsScalarTower.toAlgHom k (MvPolynomial (Fin s) k) (algebraic_closure_mv_frac k s)) ∘ X = mv_polynomial_vars_in_closure := by
    funext i
    simp [mv_polynomial_vars_in_closure]
  rwa [he] at h

theorem parameter_lower_bound {a : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) (b : ℕ) : b ≤ G b ∧ b * b ≤ G b := by
  have h1 : 1 ≤ a + b + 2 := by omega
  have h2 : 2 ≤ (a + 10) ^ 2 := by nlinarith
  have hsq : b * b ≤ (a + b + 2) ^ 2 := by nlinarith
  have hp : (a + b + 2) ^ 2 ≤ tower_growth_function_number_field_approximation_and_witt_vectors a b := Nat.pow_le_pow_right h1 h2
  refine ⟨?_, hsq.trans (hp.trans (hG.2 b))⟩
  have : b ≤ (a + b + 2) ^ 2 := by nlinarith
  exact this.trans (hp.trans (hG.2 b))

theorem double_g_leq_Gprime {a : ℕ} {G G' : ℕ → ℕ} (hS : matrix_reduction_relation a G G') (g : ℕ) : g * G (tower_growth_function_number_field_approximation_and_witt_vectors a g) ≤ G' g := by
  have hF := hS.1
  have hmono : Monotone fun n => G^[n] g := by
    refine monotone_nat_of_le_succ fun n => ?_
    rw [Function.iterate_succ_apply']
    exact (parameter_lower_bound hF _).1
  have h1 : tower_growth_function_number_field_approximation_and_witt_vectors a g ≤ G g := hF.2 g
  have h2 : G (tower_growth_function_number_field_approximation_and_witt_vectors a g) ≤ G (G g) := hF.1 h1
  have h3 : g ≤ G (G g) := (parameter_lower_bound hF g).1.trans (parameter_lower_bound hF (G g)).1
  have h4 : G (G g) * G (G g) ≤ G (G (G g)) := (parameter_lower_bound hF _).2
  have h5 : G (G (G g)) ≤ G' g := by
    have : G^[3] g ≤ G^[9] g := hmono (by norm_num)
    exact this.trans (hS.2 g)
  calc g * G (tower_growth_function_number_field_approximation_and_witt_vectors a g) ≤ G (G g) * G (G g) := Nat.mul_le_mul h3 h2
    _ ≤ G' g := h4.trans h5

theorem map_totalDegree_le_tower_exponential_bounds {ι R T : Type} [CommSemiring R] [CommSemiring T] (f : R →+* T) (p : MvPolynomial ι R) :
    (map f p).totalDegree ≤ p.totalDegree := by
  classical
  exact Finset.sup_mono (support_map_subset f p)

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem fg_extension_transitive {Ω : Type} [Field Ω] [CharZero Ω] {κ : IntermediateField ℚ Ω} (h : κ.FG) :
    (⊤ : IntermediateField ℚ κ).FG :=
  IntermediateField.fg_top_iff.mpr (IntermediateField.essFiniteType_iff.mpr h)

end gl_final_implication

section Relation
variable {γ σ k : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field k] [CharZero k] {s r : ℕ}
  (𝒮 : structure_quotient_projection_lift γ s (σ ⊕ Fin r)) (matrix_map_K_to_C : γ → k)

theorem derivation_monic_polynomial_exists {a : ℕ} {G : ℕ → ℕ} (algebraic_input : restrict_degree_bounds a G) (hLog : derivation_logarithmic_matrix.valuation_subring_separation_derivation_logarithmic_matrix)
    (h_dual_derivations : derivation_logarithmic_matrix.existence_dual_derivations) (h_intro_34 : derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3) (h_eval_formulas : derivation_evaluation_formulas)
    (hfg : (⊤ : IntermediateField ℚ k).FG) (D : Derivation ℚ k k) {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ}
    {g : ℕ} (hg : 𝒮.size_bound_class ρ g) (hs : s ≤ card σ) (ha : card σ + r ≤ a) (ϑ : algebraic_closure_mv_frac k s)
    (hW : aeval (pointwise_algebraic_independence_and_height_bound mv_polynomial_vars_in_closure ϑ) (subst matrix_map_K_to_C 𝒮.W) = 0) (I : Fin s → σ ⊕ Fin r)
    (hd : aeval (pointwise_algebraic_independence_and_height_bound mv_polynomial_vars_in_closure ϑ) (denominator_polynomial_def 𝒮 matrix_map_K_to_C I) ≠ 0) (l : σ ⊕ Fin r) :
    ∃ q : Polynomial (MvPolynomial (Fin s → σ ⊕ Fin r) k), q.Monic ∧ q.natDegree ≤ G (tower_growth_function_number_field_approximation_and_witt_vectors a g) ∧
      (∀ n, (q.coeff n).totalDegree ≤ G (tower_growth_function_number_field_approximation_and_witt_vectors a g)) ∧
      q.eval₂ (aeval fun i => aeval (pointwise_algebraic_independence_and_height_bound mv_polynomial_vars_in_closure ϑ) (mv_polynomial_option_construction 𝒮 matrix_map_K_to_C (fun x => D (matrix_map_K_to_C x)) I l (some i)) /
          aeval (pointwise_algebraic_independence_and_height_bound mv_polynomial_vars_in_closure ϑ) (denominator_polynomial_def 𝒮 matrix_map_K_to_C I)).toRingHom
        (aeval (pointwise_algebraic_independence_and_height_bound mv_polynomial_vars_in_closure ϑ) (mv_polynomial_option_construction 𝒮 matrix_map_K_to_C (fun x => D (matrix_map_K_to_C x)) I l none) /
          aeval (pointwise_algebraic_independence_and_height_bound mv_polynomial_vars_in_closure ϑ) (denominator_polynomial_def 𝒮 matrix_map_K_to_C I)) = 0 := by
  set pt := pointwise_algebraic_independence_and_height_bound mv_polynomial_vars_in_closure ϑ
  set f : Option (Fin s → σ ⊕ Fin r) → algebraic_closure_mv_frac k s :=
    fun o => aeval pt (mv_polynomial_option_construction 𝒮 matrix_map_K_to_C (fun x => D (matrix_map_K_to_C x)) I l o) / aeval pt (denominator_polynomial_def 𝒮 matrix_map_K_to_C I) with hf
  have hsa : s ≤ a := by omega
  have h_w_nonneg : subst matrix_map_K_to_C 𝒮.W ≠ 0 := by
    intro h0
    have := (optionEquiv_subst_monic 𝒮 matrix_map_K_to_C).ne_zero
    rw [h0, map_zero] at this
    exact this rfl
  have total_coeff_degree := fun I' => total_degree_bounds_for_substitutions 𝒮 matrix_map_K_to_C hg hs ha (fun x => D (matrix_map_K_to_C x)) I' l
  have hP : aeval pt (discriminant_denominator 𝒮 matrix_map_K_to_C) ≠ 0 := by
    intro h0; apply hd; simp [denominator_polynomial_def, h0]
  have hnum : ∀ o, (mv_polynomial_option_construction 𝒮 matrix_map_K_to_C (fun x => D (matrix_map_K_to_C x)) I l o).totalDegree ≤ tower_growth_function_number_field_approximation_and_witt_vectors a g ∧
      aeval pt (denominator_polynomial_def 𝒮 matrix_map_K_to_C I) * f o = aeval pt (mv_polynomial_option_construction 𝒮 matrix_map_K_to_C (fun x => D (matrix_map_K_to_C x)) I l o) := by
    intro o
    refine ⟨?_, mul_div_cancel₀ _ hd⟩
    cases o with
    | none => exact (total_coeff_degree I).2.2
    | some I' => exact (total_coeff_degree I').2.1
  have h_ratio_in_oval : (f ∘ some) = fun I' => aeval pt (jacobian_determinant_partial_derivative_expansion 𝒮 matrix_map_K_to_C I') / aeval pt (jacobian_determinant_partial_derivative_expansion 𝒮 matrix_map_K_to_C I) := by
    funext I'
    simp only [Function.comp, hf, mv_polynomial_option_construction, denominator_polynomial_def, Option.elim, map_mul]
    exact mul_div_mul_left _ _ hP
  have hint := integral_ratio_is_integral 𝒮 matrix_map_K_to_C hLog h_dual_derivations h_intro_34 h_eval_formulas hfg D ϑ hW I hd l
  obtain ⟨q, hq, h_fourth_component, hqc, h_approx_3⟩ := algebraic_input (tower_growth_function_number_field_approximation_and_witt_vectors a g) s k (algebraic_closure_mv_frac k s) (Fin s → σ ⊕ Fin r) pt (subst matrix_map_K_to_C 𝒮.W)
    (denominator_polynomial_def 𝒮 matrix_map_K_to_C I) (mv_polynomial_option_construction 𝒮 matrix_map_K_to_C (fun x => D (matrix_map_K_to_C x)) I l) f hsa h_w_nonneg (total_coeff_degree I).1 hW (total_coeff_degree I).2.1 hd hnum
    (generic_points_algebraically_independent (k := k)) (by rw [h_ratio_in_oval]; exact hint)
  exact ⟨q, hq, h_fourth_component, hqc, h_approx_3⟩

theorem derivation_monic_polynomial_uniform {a : ℕ} {G G' : ℕ → ℕ} (matrix_reduction : matrix_reduction_relation a G G') (algebraic_input : restrict_degree_bounds a G)
    (hLog : derivation_logarithmic_matrix.valuation_subring_separation_derivation_logarithmic_matrix) (h_dual_derivations : derivation_logarithmic_matrix.existence_dual_derivations) (h_intro_34 : derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3)
    (h_eval_formulas : derivation_evaluation_formulas) (hfg : (⊤ : IntermediateField ℚ k).FG) (D : Derivation ℚ k k)
    {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} {g : ℕ} (hg : 𝒮.size_bound_class ρ g) (hs : s ≤ card σ) (ha : card σ + r ≤ a)
    (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) :
    ∃ Q : Polynomial (MvPolynomial (Fin s → σ ⊕ Fin r) k), Q.Monic ∧ Q.natDegree = G' g ∧
      (∀ n, (Q.coeff n).totalDegree ≤ G' g) ∧ ∀ ϑ : algebraic_closure_mv_frac k s,
        aeval (pointwise_algebraic_independence_and_height_bound mv_polynomial_vars_in_closure ϑ) (subst matrix_map_K_to_C 𝒮.W) = 0 → aeval (pointwise_algebraic_independence_and_height_bound mv_polynomial_vars_in_closure ϑ) (denominator_polynomial_def 𝒮 matrix_map_K_to_C I) ≠ 0 →
        Q.eval₂ (aeval fun i => aeval (pointwise_algebraic_independence_and_height_bound mv_polynomial_vars_in_closure ϑ) (mv_polynomial_option_construction 𝒮 matrix_map_K_to_C (fun x => D (matrix_map_K_to_C x)) I l (some i)) /
            aeval (pointwise_algebraic_independence_and_height_bound mv_polynomial_vars_in_closure ϑ) (denominator_polynomial_def 𝒮 matrix_map_K_to_C I)).toRingHom
          (aeval (pointwise_algebraic_independence_and_height_bound mv_polynomial_vars_in_closure ϑ) (mv_polynomial_option_construction 𝒮 matrix_map_K_to_C (fun x => D (matrix_map_K_to_C x)) I l none) /
            aeval (pointwise_algebraic_independence_and_height_bound mv_polynomial_vars_in_closure ϑ) (denominator_polynomial_def 𝒮 matrix_map_K_to_C I)) = 0 := by
  classical
  set eigenvector_condition_analytic_diophantine_approximation := optionEquivLeft k (Fin s) (subst matrix_map_K_to_C 𝒮.W)
  set roots := (eigenvector_condition_analytic_diophantine_approximation.map (algebraMap (MvPolynomial (Fin s) k) (algebraic_closure_mv_frac k s))).roots.toFinset
  have kernel_nonzero : eigenvector_condition_analytic_diophantine_approximation.map (algebraMap (MvPolynomial (Fin s) k) (algebraic_closure_mv_frac k s)) ≠ 0 :=
    ((optionEquiv_subst_monic 𝒮 matrix_map_K_to_C).map _).ne_zero
  have hmem : ∀ ϑ, ϑ ∈ roots ↔ aeval (pointwise_algebraic_independence_and_height_bound mv_polynomial_vars_in_closure ϑ) (subst matrix_map_K_to_C 𝒮.W) = 0 := by
    intro ϑ
    rw [Multiset.mem_toFinset, Polynomial.mem_roots kernel_nonzero, Polynomial.IsRoot, Polynomial.eval_map,
      ← Polynomial.aeval_def, optionEquiv_aeval_single_var]
  have hcard : roots.card ≤ g :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le.trans
      ((optionEquiv_subst_natDegree_le 𝒮 matrix_map_K_to_C).trans hg.2.1.1)))
  let good : algebraic_closure_mv_frac k s → Prop := fun ϑ =>
    aeval (pointwise_algebraic_independence_and_height_bound mv_polynomial_vars_in_closure ϑ) (subst matrix_map_K_to_C 𝒮.W) = 0 ∧ aeval (pointwise_algebraic_independence_and_height_bound mv_polynomial_vars_in_closure ϑ) (denominator_polynomial_def 𝒮 matrix_map_K_to_C I) ≠ 0
  let lift_taylor_coefficient : algebraic_closure_mv_frac k s → Polynomial (MvPolynomial (Fin s → σ ⊕ Fin r) k) := fun ϑ =>
    if h : good ϑ then Classical.choose
      (derivation_monic_polynomial_exists 𝒮 matrix_map_K_to_C algebraic_input hLog h_dual_derivations h_intro_34 h_eval_formulas hfg D hg hs ha ϑ h.1 I h.2 l) else 1
  have hq : ∀ ϑ, (lift_taylor_coefficient ϑ).Monic ∧ (lift_taylor_coefficient ϑ).natDegree ≤ G (tower_growth_function_number_field_approximation_and_witt_vectors a g) ∧
      ∀ n, ((lift_taylor_coefficient ϑ).coeff n).totalDegree ≤ G (tower_growth_function_number_field_approximation_and_witt_vectors a g) := by
    intro ϑ
    by_cases h : good ϑ
    · have := Classical.choose_spec
        (derivation_monic_polynomial_exists 𝒮 matrix_map_K_to_C algebraic_input hLog h_dual_derivations h_intro_34 h_eval_formulas hfg D hg hs ha ϑ h.1 I h.2 l)
      simp only [lift_taylor_coefficient, dite_eq_left h]
      exact ⟨this.1, this.2.1, this.2.2.1⟩
    · simp only [lift_taylor_coefficient, dite_eq_right h]
      refine ⟨Polynomial.monic_one, by simp, fun n => ?_⟩
      rw [Polynomial.coeff_one]
      split_ifs <;> simp
  set Q₀ := ∏ ϑ ∈ roots, lift_taylor_coefficient ϑ
  have prod_monic : Q₀.Monic := Polynomial.monic_prod_of_monic _ _ fun ϑ _ => (hq ϑ).1
  have hbound : roots.card * G (tower_growth_function_number_field_approximation_and_witt_vectors a g) ≤ G' g :=
    (Nat.mul_le_mul_right _ hcard).trans (double_g_leq_Gprime matrix_reduction g)
  have nat_degree_le : Q₀.natDegree ≤ G' g := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun ϑ _ => (hq ϑ).1]
    refine (Finset.sum_le_sum fun ϑ _ => (hq ϑ).2.1).trans ?_
    simpa using hbound
  have coeff_deg_bound : ∀ n, (Q₀.coeff n).totalDegree ≤ G' g := by
    intro n
    refine (total_degree_finset_prod_bound_partial_derivative_expansion roots lift_taylor_coefficient (fun _ => G (tower_growth_function_number_field_approximation_and_witt_vectors a g)) (fun ϑ _ => (hq ϑ).2.2) n).trans ?_
    simpa using hbound
  obtain ⟨h_witness_exists_2, h_intro_52⟩ := monic_pad_to_degree prod_monic nat_degree_le
  refine ⟨Q₀ * Polynomial.X ^ (G' g - Q₀.natDegree), h_witness_exists_2, h_intro_52,
    total_degree_mul_X_pow_bound coeff_deg_bound _, fun ϑ hW hd => ?_⟩
  have cone_satisfaction : good ϑ := ⟨hW, hd⟩
  have bounded_integral_power_and_root : ϑ ∈ roots := (hmem ϑ).2 hW
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_finsetProd]
  refine mul_eq_zero_of_left (Finset.prod_eq_zero bounded_integral_power_and_root ?_) _
  have := Classical.choose_spec
    (derivation_monic_polynomial_exists 𝒮 matrix_map_K_to_C algebraic_input hLog h_dual_derivations h_intro_34 h_eval_formulas hfg D hg hs ha ϑ cone_satisfaction.1 I cone_satisfaction.2 l)
  simp only [lift_taylor_coefficient, dite_eq_left cone_satisfaction]
  exact this.2.2.2

end Relation

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.option_equiv_substitution

namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.four_distinct_indices option_equiv_substitution
open bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.option_equiv_substitution.partial_derivative_expansion bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.option_equiv_substitution.subst_degree_bounds bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.option_equiv_substitution.good_hypothesis

theorem bounded_degree_polynomial_relation_schinzel_height_bounds_2 : main_implication_chain_3_schinzel_height_bounds := by
  intro hLog h_dual_derivations h_intro_34 h_eval_formulas h_log_bound_11 a G G' matrix_reduction algebraic_input γ σ Ω _ _ _ _ _ _ s r g 𝒮 ρ c κ hc D hκ hs ha hg
  classical
  set matrix_map_K_to_C : γ → κ := fun x => ⟨c x, hc x⟩ with h_pair_elim
  set seminorm_vanishes_on_j : γ → κ := fun x => D (matrix_map_K_to_C x) with hdk
  have hfg : (⊤ : IntermediateField ℚ κ).FG := fg_extension_transitive hκ
  choose Q h_witness_exists_2 h_intro_52 one_minus_eps_commutes_with_ad hQe using
    fun I l => derivation_monic_polynomial_uniform 𝒮 matrix_map_K_to_C matrix_reduction algebraic_input hLog h_dual_derivations h_intro_34 h_eval_formulas hfg D hg hs ha I l
  refine ⟨fun I l k => MvPolynomial.map (algebraMap κ Ω) ((Q I l).coeff k),
    fun I l k => (map_totalDegree_le_tower_exponential_bounds _ _).trans (one_minus_eps_commutes_with_ad I l k), ?_⟩
  intro S' _ _ t ϑ
  intro c' hreg I y exists_orthogonal_nilpotent_element v boolean_component_weight l
  have he : ∀ h, poly_eval_via_split_hom c' t ϑ h = aeval (pointwise_algebraic_independence_and_height_bound t ϑ) (subst matrix_map_K_to_C h) := fun h => eval_polynomial_mvar_subst matrix_map_K_to_C t ϑ h
  have hB : poly_eval_via_split_hom c' t ϑ 𝒮.B ≠ 0 := fun h0 => hreg.2.2 l (by simp [structure_quotient_projection_lift.submodule_finite_support_basis, h0])
  have hA : ∀ l', poly_eval_via_split_hom c' t ϑ (𝒮.A l') ≠ 0 := fun l' h0 => hreg.2.2 l' (by simp [structure_quotient_projection_lift.submodule_finite_support_basis, h0])
  have hP : aeval (pointwise_algebraic_independence_and_height_bound t ϑ) (discriminant_denominator 𝒮 matrix_map_K_to_C) ≠ 0 := by
    simp only [discriminant_denominator, map_mul, map_prod, ← he]
    exact mul_ne_zero (mul_ne_zero hreg.2.1 hB) (Finset.prod_ne_zero_iff.mpr fun l' _ => hA l')
  have h_det_formula : ∀ I', 𝒮.next_lead_determinant c' t ϑ I' * aeval (pointwise_algebraic_independence_and_height_bound t ϑ) (discriminant_denominator 𝒮 matrix_map_K_to_C) ^ s = aeval (pointwise_algebraic_independence_and_height_bound t ϑ) (jacobian_determinant_partial_derivative_expansion 𝒮 matrix_map_K_to_C I') :=
    fun I' => jacobian_determinant_eval 𝒮 matrix_map_K_to_C t ϑ hP I'
  have hμ : aeval (pointwise_algebraic_independence_and_height_bound t ϑ) (jacobian_determinant_partial_derivative_expansion 𝒮 matrix_map_K_to_C I) ≠ 0 := by
    rw [← h_det_formula I]
    exact mul_ne_zero exists_orthogonal_nilpotent_element (pow_ne_zero _ hP)
  have hd : aeval (pointwise_algebraic_independence_and_height_bound t ϑ) (denominator_polynomial_def 𝒮 matrix_map_K_to_C I) ≠ 0 := by
    simp only [denominator_polynomial_def, map_mul]
    exact mul_ne_zero hP hμ
  have v_eval_ratio_eq : v l = aeval (pointwise_algebraic_independence_and_height_bound t ϑ) (mv_polynomial_option_construction 𝒮 matrix_map_K_to_C seminorm_vanishes_on_j I l none) / aeval (pointwise_algebraic_independence_and_height_bound t ϑ) (denominator_polynomial_def 𝒮 matrix_map_K_to_C I) :=
    eq_div_of_mul_eq hd (cofactor_expansion_eval 𝒮 matrix_map_K_to_C t ϑ seminorm_vanishes_on_j hP I y boolean_component_weight l)
  have h_ratio_in_oval : (fun I' => 𝒮.next_lead_determinant c' t ϑ I' / 𝒮.next_lead_determinant c' t ϑ I) =
      fun I' => aeval (pointwise_algebraic_independence_and_height_bound t ϑ) (mv_polynomial_option_construction 𝒮 matrix_map_K_to_C seminorm_vanishes_on_j I l (some I')) / aeval (pointwise_algebraic_independence_and_height_bound t ϑ) (denominator_polynomial_def 𝒮 matrix_map_K_to_C I) := by
    funext I'
    simp only [mv_polynomial_option_construction, denominator_polynomial_def, Option.elim, map_mul]
    rw [mul_div_mul_left _ _ hP, ← h_det_formula I', ← h_det_formula I, mul_div_mul_right _ _ (pow_ne_zero _ hP)]
  set F := denominator_polynomial_def 𝒮 matrix_map_K_to_C I * polynomial_of_mvar_eval (Q I l) (G' g) (G' g) (mv_polynomial_option_construction 𝒮 matrix_map_K_to_C seminorm_vanishes_on_j I l) (denominator_polynomial_def 𝒮 matrix_map_K_to_C I) with hF
  have hgen : ∀ θ : AlgebraicClosure (FractionRing (MvPolynomial (Fin s) κ)),
      Polynomial.aeval θ (optionEquivLeft κ (Fin s) (subst matrix_map_K_to_C 𝒮.W)) = 0 →
        Polynomial.aeval θ (optionEquivLeft κ (Fin s) F) = 0 := by
    intro θ hθ
    rw [optionEquiv_aeval_single_var] at hθ ⊢
    by_cases h0 : aeval (pointwise_algebraic_independence_and_height_bound mv_polynomial_vars_in_closure θ) (denominator_polynomial_def 𝒮 matrix_map_K_to_C I) = 0
    · simp [F, h0]
    · rw [hF, map_mul, eval_homogeneous_dehomogenization_identity _ (Q I l) _ _ (h_intro_52 I l).le (one_minus_eps_commutes_with_ad I l) _ _ h0, hQe I l θ hθ h0]
      simp
  have hspec := h_log_bound_11 κ s _ _ (optionEquiv_subst_monic 𝒮 matrix_map_K_to_C) hgen S' t ϑ
    (by rw [option_eval2_eq_aeval, ← he]; exact hreg.1)
  rw [option_eval2_eq_aeval, hF, map_mul, eval_homogeneous_dehomogenization_identity _ (Q I l) _ _ (h_intro_52 I l).le (one_minus_eps_commutes_with_ad I l) _ _ hd] at hspec
  have house_zero_eq_zero_house_function_and_theta_polynomials := (mul_eq_zero.mp ((mul_eq_zero.mp hspec).resolve_left hd)).resolve_left (pow_ne_zero _ hd)
  rw [monic_eval_expansion _ (h_witness_exists_2 I l) (h_intro_52 I l), ← h_ratio_in_oval, ← v_eval_ratio_eq] at house_zero_eq_zero_house_function_and_theta_polynomials
  simpa [MvPolynomial.aeval_map_algebraMap] using house_zero_eq_zero_house_function_and_theta_polynomials

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive
