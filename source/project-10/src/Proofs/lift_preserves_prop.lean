module
public import Proofs.iterate_dependence_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.size_bound_class
open MvPolynomial coefficient_norm_and_ball_containment

theorem opaque_proposition_instance : lift_preserves_prop_i_bounded_complexity_framework_2 := by
  intro G G' hGG' h_extra_17 h_intro_var_36 h_intro_ctx cramer_rule_det hSA h_extra_param E g γ ι _ _ c z x hc hz hx h_deformation
  classical
  have hG := hGG'.1
  obtain ⟨Y₂, J, indep_subset_h, h_indep_subset, h_alg_span, h_indep_subset_2, h_span_condition⟩ := extract_independent_subset_with_algebraic_span E.y c
  have h_finite_range : Y₂.Finite := (Set.finite_range E.y).subset indep_subset_h
  have finite_encard : J.Finite := ((Set.finite_range c).union h_finite_range).subset h_indep_subset
  let : Fintype Y₂ := h_finite_range.fintype
  let : Fintype J := finite_encard.fintype
  let E' : alg_indep_data_algebraic_independence_bounding := { K := E.K, τ := J, y := Subtype.val, indep := h_indep_subset_2 }
  have hsq := grow_fun_quadratic_lower_bound hG g
  have wronskian_valuation_bounds_2 := monotone_growth_bound hG g
  have h2g : 2 * g + 1 ≤ G g := by nlinarith
  have term_obpbsh := monotone_growth_bound hG (G g)
  have card_le_g : Fintype.card Y₂ ≤ g := by
    refine le_trans ?_ hc.1
    calc Fintype.card Y₂ = Y₂.toFinset.card := (Set.toFinset_card _).symm
      _ ≤ (Finset.univ.image E.y).card := Finset.card_le_card fun a ha => by
          obtain ⟨i, rfl⟩ := indep_subset_h (Set.mem_toFinset.mp ha)
          simp
      _ ≤ _ := Finset.card_image_le
  have h_card_bound_12 : Fintype.card J ≤ 2 * g := by
    have h_card_image_le : (Finset.univ.image c).card ≤ g := Finset.card_image_le.trans hc.2.1
    calc Fintype.card J = J.toFinset.card := (Set.toFinset_card _).symm
      _ ≤ (Finset.univ.image c ∪ Y₂.toFinset).card := Finset.card_le_card fun a ha => by
          rcases h_indep_subset (Set.mem_toFinset.mp ha) with ⟨i, rfl⟩ | h <;> simp [*]
      _ ≤ _ := (Finset.card_union_le _ _).trans (by rw [Set.toFinset_card]; omega)
  have hyi : ∀ i, bounded_dependence_with_constant (G g) E.y (E.y i) := (h_extra_17 E g x x hx hx).2.2.2.2.1
  have h_bounded_dep_2 : ∀ a : J, bounded_dependence_with_constant (G g) E.y (a : E.K) := fun a => by
    rcases h_indep_subset a.2 with ⟨i, hi⟩ | h
    · rw [← hi]
      exact monotone_in_degree_parameter_height_bound_implication_chain wronskian_valuation_bounds_2 (hc.2.2 i)
    · obtain ⟨i, hi⟩ := indep_subset_h h
      rw [← hi]
      exact hyi i
  have over_field : ∀ v, bounded_dependence_with_constant (G g) E.y v → bounded_dependence_with_constant (G (G g)) E'.y v := fun v boolean_component_weight =>
    h_intro_ctx E (G g) (Option J) (fun o => o.elim v Subtype.val)
      ⟨hc.1.trans wronskian_valuation_bounds_2, by rw [Fintype.card_option]; omega, fun o => by
        cases o
        exacts [boolean_component_weight, h_bounded_dep_2 _]⟩
      (algebraic_element_breaks_independence (by
        rw [Subtype.range_coe]
        exact h_span_condition v (approximant_is_algebraic E.indep boolean_component_weight)))
  have h_j_bound_2 : ∀ v, bounded_dependence_with_constant g E.y v → bounded_dependence_with_constant (G (G g)) E'.y v := fun v boolean_component_weight =>
    over_field v (monotone_in_degree_parameter_height_bound_implication_chain wronskian_valuation_bounds_2 boolean_component_weight)
  set w : Y₂ ⊕ γ → E.K := Sum.elim Subtype.val c with hw
  have h_aeval_eq_map : ∀ l, w l ∈ gen w := fun l => IntermediateField.subset_adjoin ℚ _ ⟨l, rfl⟩
  have h_val_bound_9 : gen c ≤ gen w := IntermediateField.adjoin.mono ℚ _ _ (by
    rintro _ ⟨i, rfl⟩
    exact ⟨Sum.inr i, rfl⟩)
  have h_gen_membership : ∀ i, E'.y i ∈ gen w := fun i => by
    rcases h_indep_subset i.2 with ⟨j, hj⟩ | h
    · change (i : E.K) ∈ gen w
      rw [← hj]
      exact h_aeval_eq_map (Sum.inr j)
    · exact h_aeval_eq_map (Sum.inl ⟨_, h⟩)
  obtain ⟨B, h_fiber_eq, h_bound_12, h_basis⟩ := exists_linearIndependent (gen w) (Set.range z)
  have h_b_finite : B.Finite := (Set.finite_range z).subset h_fiber_eq
  let : Fintype B := h_b_finite.fintype
  have card_b_le_g : Fintype.card B ≤ g := by
    refine le_trans ?_ hz.2.1
    calc Fintype.card B = B.toFinset.card := (Set.toFinset_card _).symm
      _ ≤ (Finset.univ.image z).card := Finset.card_le_card fun a ha => by
          obtain ⟨i, rfl⟩ := h_fiber_eq (Set.mem_toFinset.mp ha)
          simp
      _ ≤ _ := Finset.card_image_le
  have h_bounded_dep_4 : ∀ b : B, bounded_dependence_with_constant g E.y (b : E.K) := fun b => by
    obtain ⟨j, hj⟩ := h_fiber_eq b.2
    rw [← hj]
    exact hz.2.2 j
  let v : Option ι → E.K := fun k => k.elim x z
  have h_bounded_dep : ∀ k, bounded_dependence_with_constant g E.y (v k) := fun k => by
    cases k
    exacts [hx, hz.2.2 _]
  have h_span_range : ∀ k, v k ∈ Submodule.span (gen w) (Set.range (Subtype.val : B → E.K)) := by
    intro k
    rw [Subtype.range_coe, h_bound_12]
    cases k
    · exact span_monotone_in_intermediate_field h_val_bound_9 h_deformation
    · exact Submodule.subset_span ⟨_, rfl⟩
  choose β hβ h_sa_bound using fun k => hSA E' (G (G g)) (gen w) B Subtype.val (v k) h_gen_membership
    ⟨by change Fintype.card J ≤ _; omega, by omega, fun b => h_j_bound_2 _ (h_bounded_dep_4 b)⟩
    (h_j_bound_2 _ (h_bounded_dep k)) (h_span_range k)
  have field_descent_to_valuation := monotone_growth_bound hG (G (G g))
  have h_witness_37 : ∀ l, bounded_dependence_with_constant (G (G (G g))) E'.y (w l) := fun l => by
    cases l with
    | inl a =>
      obtain ⟨i, hi⟩ := indep_subset_h a.2
      have ha : bounded_dependence_with_constant (G g) E.y (a : E.K) := hi ▸ hyi i
      exact monotone_in_degree_parameter_height_bound_implication_chain field_descent_to_valuation (over_field _ ha)
    | inr i => exact monotone_in_degree_parameter_height_bound_implication_chain field_descent_to_valuation (h_j_bound_2 _ (hc.2.2 i))
  choose P Q hP hQ h_log_height_nonneg hPQ using fun k b => h_extra_param E' (G (G (G g))) (Y₂ ⊕ γ) w (β k b)
    ⟨by change Fintype.card J ≤ _; omega, by rw [Fintype.card_sum]; have := hc.2.1; omega,
      h_witness_37⟩
    (hβ k b).2 (hβ k b).1
  set e := G (G (G (G g)))
  have he : g ≤ e := wronskian_valuation_bounds_2.trans (term_obpbsh.trans (field_descent_to_valuation.trans (monotone_growth_bound hG _)))
  let R : Option ι → B → MvPolynomial (Y₂ ⊕ γ) ℤ := fun k b =>
    P k b * ∏ k' ∈ Finset.univ.erase k, Q k' b
  have hR : ∀ k b, main_estimates_and_descent (G e) (R k b) := fun k b => by
    refine poly_degree_monotone_algebraic_independence_bounding ?_ (g_tightness_mul (hP k b) (g_tightness_prod _ _ fun k' _ => hQ k' b))
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_option,
      Nat.add_sub_cancel]
    have := grow_fun_quadratic_lower_bound hG e
    have := hz.2.1
    nlinarith
  have hD : ∀ k b, aeval w (∏ k', Q k' b) * β k b = aeval w (R k b) := fun k b => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), map_mul, mul_right_comm, hPQ,
      ← map_mul]
  have hD0 : ∀ b, aeval w (∏ k', Q k' b) ≠ 0 := fun b => by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => h_log_height_nonneg k b
  have derivation_comb_zero : ∀ a : ι → E.K, ∑ j, a j * z j = ∑ b : B, (∑ j, a j * β (some j) b) * b := by
    intro a
    calc ∑ j, a j * z j = ∑ j, a j * ∑ b : B, β (some j) b * b :=
          Finset.sum_congr rfl fun j _ => congrArg (a j * ·) (h_sa_bound (some j))
      _ = _ := by
          simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
  have hrel : ∀ a : ι → E.K, (∀ j, a j ∈ gen w) →
      (x = ∑ j, a j * z j ↔ ∀ b, β none b = ∑ j, a j * β (some j) b) := by
    intro a ha
    have hx' : x = ∑ b : B, β none b * b := h_sa_bound none
    rw [derivation_comb_zero]
    constructor
    · intro h b
      have hmem : ∀ b, β none b - ∑ j, a j * β (some j) b ∈ gen w := fun b =>
        sub_mem (hβ none b).1 (sum_mem fun j _ => mul_mem (ha j) (hβ (some j) b).1)
      have h0 := Fintype.linearIndependent_iff.mp h_basis (fun b => ⟨_, hmem b⟩) (by
        simp only [Algebra.smul_def, IntermediateField.algebraMap_apply, sub_mul,
          Finset.sum_sub_distrib]
        rw [← hx', ← h, sub_self]) b
      simpa [sub_eq_zero] using congrArg Subtype.val h0
    · intro h
      rw [hx']
      exact Finset.sum_congr rfl fun b _ => by rw [h b]
  have coefficients_realizable_as_mvpolynomials : ∀ a : ι → E.K, (∀ j, a j ∈ gen w) →
      (x = ∑ j, a j * z j ↔ ∀ b, aeval w (R none b) = ∑ j, a j * aeval w (R (some j) b)) := by
    intro a ha
    rw [hrel a ha]
    refine forall_congr' fun b => ?_
    simp_rw [← hD, mul_left_comm _ (aeval w (∏ k', Q k' b)), ← Finset.mul_sum]
    exact (mul_right_inj' (hD0 b)).symm
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun (gen c)).mp h_deformation
  have hxa : x = ∑ j, (a j : E.K) * z j := by
    rw [← ha]
    simp [Algebra.smul_def]
  have const_fn_bound := he.trans (monotone_growth_bound hG e)
  obtain ⟨a', h_le_2, h_height_bound_7⟩ := refine_coefficients_with_height_bound hG h_intro_var_36 cramer_rule_det E c hc.2.2 const_fn_bound
    (hz.2.1.trans const_fn_bound) (Subtype.val : Y₂ → E.K) h_alg_span R hR (fun j => a j) (fun j => (a j).2)
    ((coefficients_realizable_as_mvpolynomials _ fun j => h_val_bound_9 (a j).2).mp hxa)
  refine ⟨a', fun j => ⟨(h_le_2 j).1, monotone_in_degree_parameter_height_bound_implication_chain ?_ (h_le_2 j).2⟩,
    (coefficients_realizable_as_mvpolynomials a' fun j => h_val_bound_9 (h_le_2 j).1).mpr h_height_bound_7⟩
  exact (iterate_monotone_in_iterations_coefficient_norm_and_ball_containment hG (by norm_num : 7 ≤ 99) g).trans (hGG'.2 g)

end bounded_height_framework.V.algebraic_independence_bounding.size_bound_class
