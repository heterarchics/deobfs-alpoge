module
public import Proofs.diophantine_complexity_bounds_4
public import Proofs.diophantine_approximation_conjecture
public import Proofs.bounded_height_computation

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2

theorem schinzel_bound_lower (n d t : ℕ) :
    n ≤ complexity_threshold_value n d t ∧ 3 ≤ complexity_threshold_value n d t ∧ 2 * complexity_base_n n d t ^ 2 + 7 ≤ complexity_threshold_value n d t := by
  have h : n ≤ aux_final n d t := by
    unfold aux_final aux_combined
    generalize bound_r_m_N (2 * (n - 1)) (aux_32ndt n d t) = a
    generalize aux_d1n2 n d t = b
    generalize aux_32ndt n d t = c
    omega
  unfold complexity_threshold_value
  generalize complexity_base_n n d t ^ 2 = a
  generalize aux_final n d t = b at h ⊢
  generalize (d + 2 * delta_n_linear_bound d t + 2) ^ 8 = c
  refine ⟨?_, by omega, by omega⟩
  nlinarith

theorem fintype_card_bound_diophantine_approximation_bounds_3 (n d t : ℕ) :
    Fintype.card (index_type_a_diophantine_approximation_bounds_3 (complexity_base_n n d t ^ 2 + 1)) ≤ complexity_threshold_value n d t ∧
      Fintype.card (index_type_b_diophantine_approximation_bounds_3 (complexity_base_n n d t ^ 2 + 1)) ≤ complexity_threshold_value n d t ∧
      Fintype.card (index_type_diophantine_approximation_bounds_3 (complexity_base_n n d t ^ 2 + 1)) ≤ complexity_threshold_value n d t := by
  have hk := (schinzel_bound_lower n d t).2.2
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  generalize complexity_base_n n d t ^ 2 = a at hk ⊢
  omega

theorem condition_monotone_beta {n d : ℕ} {κ β β' C : ℝ} {F : MvPolynomial (Fin 2) ℤ} (hC : 0 ≤ C) (hβ : β' ≤ β)
    (h : diophantine_approximation_bound_diophantine_approximation_bounds_3_4 n d κ β' C F) : diophantine_approximation_bound_diophantine_approximation_bounds_3_4 n d κ β C F := by
  intro x y hxy hm hH
  have hL := log_of_mvpoly_expression_nonneg F
  have h0 : 0 ≤ Real.log (max_abs_int_pair x y) := le_trans (mul_nonneg hC (by linarith)) hH
  have h1 := h x y hxy hm hH
  nlinarith [mul_nonneg (sub_nonneg.2 hβ) h0]

theorem monotone_in_beta_diophantine_approximation_bounds_3_2 {n d : ℕ} {κ β β' C : ℝ} {F : MvPolynomial (Fin 2) ℤ} (hC : 0 ≤ C) (hβ : β' ≤ β)
    (h : diophantine_bound_with_sieve n d κ β' C F) : diophantine_bound_with_sieve n d κ β C F := by
  intro S hS x y hxy hm hH
  have hL := log_of_mvpoly_expression_nonneg F
  have h0 : 0 ≤ Real.log (max_abs_int_pair x y) := le_trans (mul_nonneg hC (by linarith)) hH
  have h1 := h S hS x y hxy hm hH
  nlinarith [mul_nonneg (sub_nonneg.2 hβ) h0]

theorem monotone_in_beta_diophantine_approximation_bounds_3_3 {n d : ℕ} {κ β β' C : ℝ} {F : MvPolynomial (Fin 2) ℤ} (hC : 0 ≤ C) (hβ : β' ≤ β)
    (h : coprime_root_log_bound n d κ β' C F) : coprime_root_log_bound n d κ β C F := by
  intro S hS x y hxy hm local_smoothness
  rcases h S hS x y hxy hm local_smoothness with h1 | h1
  · exact Or.inl h1
  · by_cases hH : C * (1 + Real.log (continuity_law_structure F)) ≤ Real.log (max_abs_int_pair x y)
    · have hL := log_of_mvpoly_expression_nonneg F
      have h0 : 0 ≤ Real.log (max_abs_int_pair x y) := le_trans (mul_nonneg hC (by linarith)) hH
      exact Or.inr (by nlinarith [mul_nonneg (sub_nonneg.2 hβ) h0])
    · exact Or.inl (not_le.mp hH)

theorem from_negative_exponent {n d : ℕ} {κ β C : ℝ} {F : MvPolynomial (Fin 2) ℤ} (hC : 1 ≤ C)
    (hneg : (d : ℝ) - κ - 2 * β < 0) : diophantine_approximation_bound_diophantine_approximation_bounds_3_4 n d κ β C F := by
  intro x y _ _ hH
  have hL := log_of_mvpoly_expression_nonneg F
  have h0 : 0 < Real.log (max_abs_int_pair x y) := by nlinarith
  have hN : 0 ≤ defect_sum (n - 1) (eval_two_var F x y) := Finset.sum_nonneg fun l hl =>
    mul_nonneg (Nat.cast_nonneg _)
      (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hl).one_lt.le))
  nlinarith [mul_neg_of_neg_of_pos hneg h0]

theorem from_diophantine_approximation_bounds_3_2 {C : ℕ → ℕ → ℕ → ℕ} (h : parametric_constant_bound C) : existence_of_constant_diophantine_approximation_bounds_3_3 := by
  intro n d hn hd β hβ _
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hβ
  exact ⟨C n d t, fun κ hκ F hF => condition_monotone_beta (Nat.cast_nonneg _) ht.le (h n d t hn hd κ hκ F hF)⟩

theorem from_diophantine_approximation_bounds_3_3 {C : ℕ → ℕ → ℕ → ℕ} (h : computable_bound_multivar C) : existence_of_bound_multivar := by
  intro n d hn hd β hβ _
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hβ
  exact ⟨C n d t, fun κ hκ F hF => monotone_in_beta_diophantine_approximation_bounds_3_2 (Nat.cast_nonneg _) ht.le (h n d t hn hd κ hκ F hF)⟩

theorem from_diophantine_approximation_bounds_3_4 {C : ℕ → ℕ → ℕ → ℕ} (h : computable_bound_coprime_root C) : existence_of_bound_coprime_root := by
  intro n d hn hd β hβ _
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hβ
  exact ⟨C n d t, fun κ hκ F hF => monotone_in_beta_diophantine_approximation_bounds_3_3 (Nat.cast_nonneg _) ht.le (h n d t hn hd κ hκ F hF)⟩

theorem from_diophantine_approximation_bounds_3_5 {C : ℕ → ℕ → ℕ} (h : computable_irrationality_measure C) : existence_of_irrationality_measure := by
  intro d hd ε hε _
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hε
  refine ⟨C d t, fun f hf hirr α hα S hS x y hx hy hxy hY => ?_⟩
  have h1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
  exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le h1 (by linarith))
    (h d t hd f hf hirr α hα S hS x y hx hy hxy hY)

theorem from_diophantine_approximation_bounds_3_6 {C : ℕ → ℕ} (h : computable_abc_bound C) : existence_of_abc_bound := by
  intro ε hε
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hε
  refine ⟨C t, fun a b c ha hb hab hc hC => ?_⟩
  have hr : (1 : ℝ) ≤ ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2
      (Finset.prod_ne_zero_iff.2 fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero)
  exact lt_of_lt_of_le (h t a b c ha hb hab hc hC) (Real.rpow_le_rpow_of_exponent_le hr (by linarith))

theorem from_existence_and_admissibility {adm : ℕ → ℕ → ℝ → Prop} {J₀ Q : ℕ → ℕ → ℕ → ℕ}
    (hC : ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d →
      witt_vector_submodule_bounds (index_type_a_diophantine_approximation_bounds_3 (complexity_base_n n d t ^ 2 + 1)) (index_type_b_diophantine_approximation_bounds_3 (complexity_base_n n d t ^ 2 + 1)) (index_type_diophantine_approximation_bounds_3 (complexity_base_n n d t ^ 2 + 1))
        n 2 (complexity_threshold_value n d t) (J₀ n d t) (Q n d t))
    (hP : admissibility_criterion adm) (hL : main_hypothesis_prop_diophantine_approximation_bounds_3) (hS : constant_upgrade_prop) :
    bound_property_diophantine_approximation_bounds_3_2 adm fun n d t => aux_c_d (aux_j0qk (J₀ n d t) (Q n d t) (complexity_threshold_value n d t)) d := by
  intro n d t hn hd κ hκ F hF
  by_cases hβ : 2 * (1 / ((t : ℝ) + 1)) ≤ d - κ
  swap
  · exact from_negative_exponent (by unfold aux_c_d; exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity))
      (by linarith)
  obtain ⟨K, h, e, t₀, hG, hN⟩ := hP n d t hn hd κ hκ hβ
  exact hS n d _ κ _ hd
    (fun F' hF' ha => hL n d _ _ K h e t₀ _ _ κ _ hd hG hN (hC n d t hn hd) F' hF' ha) F hF

theorem existence_J0_Q {tower_height : ℕ → ℕ} (hM : existence_of_smoothness_bounded_height_framework_3) (hC : cover_property_bounded_height_framework tower_height) (n d t : ℕ) (hn : 0 < n) :
    ∃ J₀ Q : ℕ, witt_vector_submodule_bounds (index_type_a_diophantine_approximation_bounds_3 (complexity_base_n n d t ^ 2 + 1)) (index_type_b_diophantine_approximation_bounds_3 (complexity_base_n n d t ^ 2 + 1))
      (index_type_diophantine_approximation_bounds_3 (complexity_base_n n d t ^ 2 + 1)) n 2 (complexity_threshold_value n d t) J₀ Q := by
  have hk := schinzel_bound_lower n d t
  have hc := fintype_card_bound_diophantine_approximation_bounds_3 n d t
  obtain ⟨𝒯, hT, h⟩ := hC (index_type_a_diophantine_approximation_bounds_3 _) (index_type_b_diophantine_approximation_bounds_3 _) (index_type_diophantine_approximation_bounds_3 _) n 2 (complexity_threshold_value n d t) hc.1 hc.2.1 hc.2.2 hn
    hk.1 (by omega)
  obtain ⟨J₀, Q, hH⟩ := uniform_J0Q_exists hM 𝒯 fun T hT' => (hT T hT').1
  exact ⟨_, _, h J₀ Q hH⟩

theorem admissibility_monotone_diophantine_approximation_bounds_3_2 {adm h_obtain : ℕ → ℕ → ℝ → Prop} {C : ℕ → ℕ → ℕ → ℕ} (hA : ∀ n d κ, h_obtain n d κ → adm n d κ)
    (h : bound_property_diophantine_approximation_bounds_3_2 adm C) : bound_property_diophantine_approximation_bounds_3_2 h_obtain C :=
  fun n d t hn hd κ hκ F hF => h n d t hn hd κ (hA n d κ hκ) F hF

theorem admissibility_monotone_diophantine_approximation_bounds_3_3 {adm h_obtain : ℕ → ℕ → ℝ → Prop} {C : ℕ → ℕ → ℕ → ℕ} (hA : ∀ n d κ, h_obtain n d κ → adm n d κ)
    (h : bound_property_diophantine_approximation_bounds_3_3 adm C) : bound_property_diophantine_approximation_bounds_3_3 h_obtain C :=
  fun n d t hn hd κ hκ F hF => h n d t hn hd κ (hA n d κ hκ) F hF

theorem conjunction_of_properties_from_hypotheses {tower_height : ℕ → ℕ} (hM : existence_of_smoothness_bounded_height_framework_3) (hC : cover_property_bounded_height_framework tower_height) (hP : main_conclusion_proposition) (hL : main_hypothesis_prop_diophantine_approximation_bounds_3)
    (hS : constant_upgrade_prop) (hCS : admissibility_implies_coverage_diophantine_approximation_bounds_3_2) (alt_path_symplectic : coverage_implies_main) (hR : specific_admissibility_coverage) (hA : specific_admissibility_main) (hK : specific_implies_conclusion_2) :
    existence_of_constant_diophantine_approximation_bounds_3_3 ∧ existence_of_bound_multivar ∧ existence_of_bound_coprime_root ∧ existence_of_irrationality_measure ∧ existence_of_abc_bound := by
  choose! J₀ Q hbound_2 using existence_J0_Q hM hC
  have h := from_existence_and_admissibility (J₀ := J₀) (Q := Q) (fun n d t hn _ => hbound_2 n d t (by omega)) hP hL hS
  have hs := hCS _ _ h
  exact ⟨from_diophantine_approximation_bounds_3_2 h, from_diophantine_approximation_bounds_3_3 hs, from_diophantine_approximation_bounds_3_4 (alt_path_symplectic _ _ hs), from_diophantine_approximation_bounds_3_5 (hR _ (admissibility_monotone_diophantine_approximation_bounds_3_3 hK hs)),
    from_diophantine_approximation_bounds_3_6 (hA _ (admissibility_monotone_diophantine_approximation_bounds_3_2 hK h))⟩

theorem existence_and_properties_from_hypotheses {tower_height : ℕ → ℕ} (hM : existence_of_smoothness_bounded_height_framework_3) (hC : cover_property_bounded_height_framework tower_height) (hP : admissibility_criterion admissible_condition)
    (hL : main_hypothesis_prop_diophantine_approximation_bounds_3) (hS : constant_upgrade_prop) (hCS : admissibility_implies_coverage_diophantine_approximation_bounds_3_2) (alt_path_symplectic : coverage_implies_main) (hR : specific_admissibility_coverage) (hA : specific_admissibility_main) :
    (∃ C : ℕ → ℕ → ℕ → ℕ, bound_property_diophantine_approximation_bounds_3_2 admissible_condition C ∧ bound_property_diophantine_approximation_bounds_3_3 admissible_condition C ∧ bound_property_diophantine_approximation_bounds_3_4 admissible_condition C) ∧
      existence_of_irrationality_measure ∧ existence_of_abc_bound := by
  choose! J₀ Q hbound_2 using existence_J0_Q hM hC
  have h := from_existence_and_admissibility (J₀ := J₀) (Q := Q) (fun n d t hn _ => hbound_2 n d t (by omega)) hP hL hS
  have hs := hCS _ _ h
  exact ⟨⟨_, h, hs, alt_path_symplectic _ _ hs⟩, from_diophantine_approximation_bounds_3_5 (hR _ hs), from_diophantine_approximation_bounds_3_6 (hA _ h)⟩

theorem derived_conditions_from_B {B : ℕ → ℕ} (hB : finite_type_bound_property B) (hP : main_conclusion_proposition) (hL : main_hypothesis_prop_diophantine_approximation_bounds_3)
    (hS : constant_upgrade_prop) (hCS : admissibility_implies_coverage_diophantine_approximation_bounds_3_2) (alt_path_symplectic : coverage_implies_main) (hR : specific_admissibility_coverage) (hA : specific_admissibility_main) (hK : specific_implies_conclusion_2) :
    parametric_constant_bound (iterated_bound_from_threshold B) ∧ computable_bound_multivar (iterated_bound_from_threshold B) ∧ computable_bound_coprime_root (iterated_bound_from_threshold B) ∧ computable_irrationality_measure (auxiliary_expression_c (iterated_bound_from_threshold B)) ∧
      computable_abc_bound (auxiliary_expression_t (iterated_bound_from_threshold B)) := by
  have h : parametric_constant_bound (iterated_bound_from_threshold B) := from_existence_and_admissibility (J₀ := fun n d t => B (complexity_threshold_value n d t))
    (Q := fun n d t => B (complexity_threshold_value n d t))
    (fun n d t hn _ => hB _ _ _ n 2 (complexity_threshold_value n d t) (fintype_card_bound_diophantine_approximation_bounds_3 n d t).1 (fintype_card_bound_diophantine_approximation_bounds_3 n d t).2.1
      (fintype_card_bound_diophantine_approximation_bounds_3 n d t).2.2 (by omega) (schinzel_bound_lower n d t).1 (by have := (schinzel_bound_lower n d t).2.1; omega))
    hP hL hS
  have hs := hCS _ _ h
  exact ⟨h, hs, alt_path_symplectic _ _ hs, hR _ (admissibility_monotone_diophantine_approximation_bounds_3_3 hK hs), hA _ (admissibility_monotone_diophantine_approximation_bounds_3_2 hK h)⟩

theorem from_B {B : ℕ → ℕ} (hB : finite_type_bound_property B) (n d t : ℕ) (hn : 2 ≤ n) :
    witt_vector_submodule_bounds (index_type_a_diophantine_approximation_bounds_3 (complexity_base_n n d t ^ 2 + 1)) (index_type_b_diophantine_approximation_bounds_3 (complexity_base_n n d t ^ 2 + 1)) (index_type_diophantine_approximation_bounds_3 (complexity_base_n n d t ^ 2 + 1))
      n 2 (complexity_threshold_value n d t) (B (complexity_threshold_value n d t)) (B (complexity_threshold_value n d t)) :=
  hB _ _ _ n 2 (complexity_threshold_value n d t) (fintype_card_bound_diophantine_approximation_bounds_3 n d t).1 (fintype_card_bound_diophantine_approximation_bounds_3 n d t).2.1 (fintype_card_bound_diophantine_approximation_bounds_3 n d t).2.2
    (by omega) (schinzel_bound_lower n d t).1 (by have := (schinzel_bound_lower n d t).2.1; omega)

theorem main_construction_properties_diophantine_approximation_bounds_3 {B : ℕ → ℕ} (hB : finite_type_bound_property B) (hP : admissibility_criterion admissible_condition) (hL : main_hypothesis_prop_diophantine_approximation_bounds_3)
    (hS : constant_upgrade_prop) (hCS : admissibility_implies_coverage_diophantine_approximation_bounds_3_2) (alt_path_symplectic : coverage_implies_main) (hR : specific_admissibility_coverage) (hA : specific_admissibility_main) :
    bound_property_diophantine_approximation_bounds_3_2 admissible_condition (iterated_bound_from_threshold B) ∧ bound_property_diophantine_approximation_bounds_3_3 admissible_condition (iterated_bound_from_threshold B) ∧ bound_property_diophantine_approximation_bounds_3_4 admissible_condition (iterated_bound_from_threshold B) ∧
      computable_irrationality_measure (auxiliary_expression_c (iterated_bound_from_threshold B)) ∧ computable_abc_bound (auxiliary_expression_t (iterated_bound_from_threshold B)) := by
  have h : bound_property_diophantine_approximation_bounds_3_2 admissible_condition (iterated_bound_from_threshold B) := from_existence_and_admissibility (J₀ := fun n d t => B (complexity_threshold_value n d t))
    (Q := fun n d t => B (complexity_threshold_value n d t)) (fun n d t hn _ => from_B hB n d t hn) hP hL hS
  have hs := hCS _ _ h
  exact ⟨h, hs, alt_path_symplectic _ _ hs, hR _ hs, hA _ h⟩

def computability_of_construction : Prop := ∀ B : ℕ → ℕ, Computable B →
  Computable (fun a : ℕ × ℕ × ℕ => iterated_bound_from_threshold B a.1 a.2.1 a.2.2) ∧
    Computable (fun a : ℕ × ℕ => auxiliary_expression_c (iterated_bound_from_threshold B) a.1 a.2)

theorem main_result_with_computability_diophantine_approximation_bounds_3 {B : ℕ → ℕ} (hB : finite_type_bound_property B) (tower_height_base : Computable B) (hc : computability_of_construction)
    (hP : main_conclusion_proposition) (hL : main_hypothesis_prop_diophantine_approximation_bounds_3) (hS : constant_upgrade_prop) (hCS : admissibility_implies_coverage_diophantine_approximation_bounds_3_2) (alt_path_symplectic : coverage_implies_main)
    (hR : specific_admissibility_coverage) (hA : specific_admissibility_main) (hK : specific_implies_conclusion_2) : computable_constant_exists_diophantine_approximation_bounds_3_3 ∧ computable_existence_coprime_root ∧ computable_existence_irrationality_measure := by
  obtain ⟨h1, -, h3, h4, -⟩ := derived_conditions_from_B hB hP hL hS hCS alt_path_symplectic hR hA hK
  exact ⟨⟨_, (hc B tower_height_base).1, h1⟩, ⟨_, (hc B tower_height_base).1, h3⟩, ⟨_, (hc B tower_height_base).2, h4⟩⟩

theorem auxiliary_construction_properties {B : ℕ → ℕ} (hB : finite_type_bound_property B) (hP : admissibility_criterion admissible_condition) (hL : main_hypothesis_prop_diophantine_approximation_bounds_3)
    (hS : constant_upgrade_prop) (hCS : admissibility_implies_coverage_diophantine_approximation_bounds_3_2) (alt_path_symplectic : coverage_implies_main) (hR : specific_admissibility_coverage) (hA : specific_admissibility_main) (h_equivariant_perm : combined_admissibility_conjunction) :
    specialized_bound_diophantine_approximation_bounds_3_2 aux_param_d_t (fun d t => iterated_bound_from_threshold B (aux_param_d_t d t) d (aux_param_t t)) ∧
      specialized_bound_diophantine_approximation_bounds_3_3 aux_param_d_t (fun d t => iterated_bound_from_threshold B (aux_param_d_t d t) d (aux_param_t t)) := by
  obtain ⟨h1, h2, -⟩ := main_construction_properties_diophantine_approximation_bounds_3 hB hP hL hS hCS alt_path_symplectic hR hA
  exact h_equivariant_perm _ h1 h2

theorem combined_properties_result {B : ℕ → ℕ} (hB : finite_type_bound_property B) (tower_height_base : Computable B) (hc : computability_of_construction)
    (hP : admissibility_criterion admissible_condition) (hL : main_hypothesis_prop_diophantine_approximation_bounds_3) (hS : constant_upgrade_prop) (hCS : admissibility_implies_coverage_diophantine_approximation_bounds_3_2) (alt_path_symplectic : coverage_implies_main)
    (hR : specific_admissibility_coverage) (hA : specific_admissibility_main) : exists_computable_bound_diophantine_approximation_bounds_3_2 ∧ computable_existence_irrationality_measure := by
  obtain ⟨h1, -, -, h4, -⟩ := main_construction_properties_diophantine_approximation_bounds_3 hB hP hL hS hCS alt_path_symplectic hR hA
  exact ⟨⟨_, (hc B tower_height_base).1, h1⟩, ⟨_, (hc B tower_height_base).2, h4⟩⟩

end bounded_height_framework.diophantine_approximation_bounds_2
