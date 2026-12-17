import Proofs.computable_ring_hom_bounds

noncomputable section

namespace bounded_height_framework.computable_polynomial_axioms_and_schanuel.main_conjecture_hypotheses_conjunction

open MvPolynomial V.extended_scheme_height_properties

abbrev state_type_product_alias : Type := (ℕ × signed_nat_list × List signed_nat_list × List signed_nat_list) × ℕ

def trunc (N : ℕ) (x : ℕ → ℂ) (i : ℕ) : ℂ := if i < N + 1 then x i else 0

def filtration_data_structure_submodule_filtration_floor_decomposition (a : state_type_product_alias) (x : ℕ → ℂ) : Prop :=
  (a.1.2.1.val fun _ => x 0) = 0 ∧ (∀ c ∈ a.1.2.2.1, c.val (trunc a.1.1 x) = 0) ∧
    (∃ c ∈ a.1.2.2.2, c.val (trunc a.1.1 x) ≠ 0) ∧ x (a.2 + 1) = 1

theorem trunc_condition_satisfiable (hDL : arithmetically_definable_relation_axioms) (h_tl_upper_bound : recursion_scheme_axioms) : arithmetically_definable_computable_polynomial_axioms_and_schanuel filtration_data_structure_submodule_filtration_floor_decomposition := by
  have hb : ComputablePred fun p : (state_type_product_alias × signed_nat_list) × ℕ => p.2 < p.1.1.1.1 + 1 :=
    computable_pred_nat_lt_number_field_bounds_and_homogeneous_components Computable.snd
      (Computable.succ.comp (Computable.fst.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))))
  have pred_trace : binary_tree fun (p : (state_type_product_alias × signed_nat_list) × ℕ) x => trunc p.1.1.1.1 x p.2 :=
    congr_number_field_bounds_and_homogeneous_components_3 (h_tl_upper_bound.ite hb (h_tl_upper_bound.var Computable.snd) (h_tl_upper_bound.int (f := fun _ => (0 : ℤ)) (Computable.const 0)))
      fun p x => by simp [trunc]
  have boolean_component_weight : binary_tree fun (q : state_type_product_alias × signed_nat_list) x => q.2.val (trunc q.1.1.1 x) :=
    congr_number_field_bounds_and_homogeneous_components_3 (h_tl_upper_bound.val (c := Prod.snd) Computable.snd pred_trace) fun q x => rfl
  have h0 := h_tl_upper_bound.eq boolean_component_weight (h_tl_upper_bound.int (f := fun _ => (0 : ℤ)) (Computable.const 0))
  have hG : arithmetically_definable_computable_polynomial_axioms_and_schanuel fun (a : state_type_product_alias) x => ∀ c ∈ a.1.2.2.1, c.val (trunc a.1.1 x) = 0 :=
    congr_number_field_bounds_and_homogeneous_components_2 (hDL.all h0.1 (l := fun a : state_type_product_alias => a.1.2.2.1)
      (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.fst)))) fun a x => by simp
  have hH : arithmetically_definable_computable_polynomial_axioms_and_schanuel fun (a : state_type_product_alias) x => ∃ c ∈ a.1.2.2.2, c.val (trunc a.1.1 x) ≠ 0 :=
    congr_number_field_bounds_and_homogeneous_components_2 (hDL.any h0.2 (l := fun a : state_type_product_alias => a.1.2.2.2)
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.fst)))) fun a x => by simp
  have hw : arithmetically_definable_computable_polynomial_axioms_and_schanuel fun (a : state_type_product_alias) x => (a.1.2.1.val fun _ => x 0) = 0 :=
    congr_number_field_bounds_and_homogeneous_components_2 (h_tl_upper_bound.eq (h_tl_upper_bound.val (c := fun a : state_type_product_alias => a.1.2.1)
      (Computable.fst.comp (Computable.snd.comp Computable.fst))
      (h_tl_upper_bound.var (f := fun _ : state_type_product_alias × ℕ => 0) (Computable.const 0)))
      (h_tl_upper_bound.int (f := fun _ : state_type_product_alias => (0 : ℤ)) (Computable.const 0))).1 fun a x => by simp
  have h1 : arithmetically_definable_computable_polynomial_axioms_and_schanuel fun (a : state_type_product_alias) x => x (a.2 + 1) = 1 :=
    congr_number_field_bounds_and_homogeneous_components_2 (h_tl_upper_bound.eq (h_tl_upper_bound.var (f := fun a : state_type_product_alias => a.2 + 1) (Computable.succ.comp Computable.snd))
      (h_tl_upper_bound.int (f := fun _ : state_type_product_alias => (1 : ℤ)) (Computable.const 1))).1 fun a x => by simp
  exact congr_number_field_bounds_and_homogeneous_components_2 (hDL.and hw (hDL.and hG (hDL.and hH h1))) fun a x => Iff.rfl

variable {N : ℕ} {w : signed_nat_list} {G H : List signed_nat_list} {θ : ℂ}

theorem trunc_eq_cons {x : ℕ → ℂ} : trunc N x = scaled_base_point (x 0) (fun j : Fin N => x (j + 1)) := by
  funext i
  cases i with
  | zero => simp [trunc]
  | succ j =>
    rw [prepend_get_succ, trunc]
    by_cases h : j < N
    · simp [h]
    · simp [h]

def mv_poly_from_unary (θ : ℂ) (N : ℕ) (c : signed_nat_list) : MvPolynomial (Fin N) (IntermediateField.adjoin ℚ ({θ} : Set ℂ)) :=
  c.val (scaled_base_point (C (IntermediateField.AdjoinSimple.gen ℚ θ)) X)

theorem aeval_mv_poly_from_unary (c : signed_nat_list) (z : Fin N → ℂ) : aeval z (mv_poly_from_unary θ N c) = c.val (scaled_base_point θ z) := by
  have h := ring_hom_commutes_with_poly_eval_alt (aeval z).toRingHom (scaled_base_point (C (IntermediateField.AdjoinSimple.gen ℚ θ)) X) c
  have e : (aeval z).toRingHom ∘ scaled_base_point (C (IntermediateField.AdjoinSimple.gen ℚ θ)) X = scaled_base_point θ z := by
    funext i
    rw [Function.comp_apply, prepend_get_map _ (map_zero _)]
    congr 1
    · simp
    · funext j; simp
  rw [mv_poly_from_unary, ← e, ← h]
  rfl

theorem homogenized_eval_expanded (c : signed_nat_list) (z : Fin N → ℂ) : c.val (scaled_base_point θ z) =
    ∑ a ∈ Finset.range ((mv_poly_from_unary θ N c).totalDegree + 1), aeval z (homogeneousComponent a (mv_poly_from_unary θ N c)) := by
  rw [← aeval_mv_poly_from_unary, ← map_sum, sum_homogeneousComponent]

theorem homogeneous_component_vanishes_number_field_bounds_and_homogeneous_components_3 (hG : ∀ c : ℂ, ∀ y ∈ common_zero_set_computable_polynomial_axioms_and_schanuel θ N G, c • y ∈ common_zero_set_computable_polynomial_axioms_and_schanuel θ N G) {c : signed_nat_list} (hc : c ∈ G)
    {z : Fin N → ℂ} (hz : z ∈ common_zero_set_computable_polynomial_axioms_and_schanuel θ N G) (a : ℕ) : aeval z (homogeneousComponent a (mv_poly_from_unary θ N c)) = 0 :=
  homogeneous_component_vanishes_number_field_bounds_and_homogeneous_components_2 (fun s => by rw [aeval_mv_poly_from_unary]; exact hG s z hz c hc) a

theorem main_result_with_initial_condition (bound_result : number_field_and_isomorphism_invariance) (hPG : homogeneous_polynomial_adjoin_condition)
    (hw : Irreducible (w.val fun _ => (Polynomial.X : Polynomial ℚ))) (hθ : w.val (fun _ => θ) = 0)
    (hG : ∀ c : ℂ, ∀ y ∈ common_zero_set_computable_polynomial_axioms_and_schanuel θ N G, c • y ∈ common_zero_set_computable_polynomial_axioms_and_schanuel θ N G)
    (hH : ∀ c : ℂ, ∀ y ∈ common_zero_set_computable_polynomial_axioms_and_schanuel θ N H, c • y ∈ common_zero_set_computable_polynomial_axioms_and_schanuel θ N H)
    (hyp : main_multivariable_approximation.separated_set_condition (common_zero_set_computable_polynomial_axioms_and_schanuel θ N G \ {0}) (common_zero_set_computable_polynomial_axioms_and_schanuel θ N H)) {b : ℕ} (hb : b < N)
    {x : ℕ → ℂ} (hx : filtration_data_structure_submodule_filtration_floor_decomposition ((N, w, G, H), b) x) (hx0 : x 0 = θ) : schanuel_condition (adjoin_initial_segment (N + 1) x) := by
  set y : Fin N → ℂ := fun j => x (j + 1) with hy
  have pred_trace : trunc N x = scaled_base_point θ y := by rw [trunc_eq_cons, hx0]
  obtain ⟨-, h_g_def, ⟨c, h_card_mul_le, h_smul_eq⟩, hxb⟩ := hx
  dsimp only at h_g_def h_smul_eq h_card_mul_le
  rw [pred_trace] at h_g_def h_smul_eq
  have hint : IsIntegral ℚ θ :=
    (show IsAlgebraic ℚ θ from ⟨_, hw.ne_zero, by rw [aeval_X_eq_val]; exact hθ⟩).isIntegral
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({θ} : Set ℂ)) :=
    IntermediateField.adjoin.finiteDimensional hint
  have : NumberField (IntermediateField.adjoin ℚ ({θ} : Set ℂ)) := ⟨⟩
  have h_y_property : y ∈ common_zero_set_computable_polynomial_axioms_and_schanuel θ N G := h_g_def
  obtain ⟨e, he⟩ : ∃ e, aeval y (homogeneousComponent e (mv_poly_from_unary θ N c)) ≠ 0 := by
    by_contra kernel_nonzero
    push Not at kernel_nonzero
    exact h_smul_eq (by rw [homogenized_eval_expanded]; exact Finset.sum_eq_zero fun a _ => kernel_nonzero a)
  have hgen := hPG (IntermediateField.adjoin ℚ ({θ} : Set ℂ)) N (common_zero_set_computable_polynomial_axioms_and_schanuel θ N G \ {0}) (common_zero_set_computable_polynomial_axioms_and_schanuel θ N H) y ⟨b, hb⟩ e
    (homogeneousComponent e (mv_poly_from_unary θ N c)) hyp hxb (fun z norm_nonneg_z hz => ⟨fun c' hc' => by
      show c'.val (scaled_base_point θ z) = 0
      rw [homogenized_eval_expanded]
      exact Finset.sum_eq_zero fun a _ =>
        hz a _ (homogeneousComponent_isHomogeneous a _) (homogeneous_component_vanishes_number_field_bounds_and_homogeneous_components_3 hG hc' h_y_property a), norm_nonneg_z⟩)
    (homogeneousComponent_isHomogeneous e _) (fun z hz => homogeneous_component_vanishes_number_field_bounds_and_homogeneous_components_3 hH h_card_mul_le hz e) he
  have h_zero_locus_prop : x '' Set.Iio (N + 1) = {θ} ∪ Set.range y := by
    ext z
    constructor
    · rintro ⟨i, hi, rfl⟩
      cases i with
      | zero => exact Or.inl hx0
      | succ j => exact Or.inr ⟨⟨j, by have := Set.mem_Iio.mp hi; omega⟩, rfl⟩
    · rintro (h | ⟨j, rfl⟩)
      · exact ⟨0, Set.mem_Iio.mpr (Nat.succ_pos N), hx0.trans (Set.mem_singleton_iff.mp h).symm⟩
      · exact ⟨j + 1, Set.mem_Iio.mpr (by omega), rfl⟩
  have e1 : (IntermediateField.adjoin (IntermediateField.adjoin ℚ ({θ} : Set ℂ)) (Set.range y)).restrictScalars ℚ =
      adjoin_initial_segment (N + 1) x := by
    rw [IntermediateField.adjoin_adjoin_left, adjoin_initial_segment, h_zero_locus_prop]
  exact bound_result.2 _ _ (IntermediateField.equivOfEq e1).toRingEquiv hgen

theorem main_result_number_field_bounds_and_homogeneous_components (bound_result : number_field_and_isomorphism_invariance) (hPG : homogeneous_polynomial_adjoin_condition) (hDL : arithmetically_definable_relation_axioms) (h_tl_upper_bound : recursion_scheme_axioms)
    (hw : Irreducible (w.val fun _ => (Polynomial.X : Polynomial ℚ))) (hθ : w.val (fun _ => θ) = 0)
    (hG : ∀ c : ℂ, ∀ y ∈ common_zero_set_computable_polynomial_axioms_and_schanuel θ N G, c • y ∈ common_zero_set_computable_polynomial_axioms_and_schanuel θ N G)
    (hH : ∀ c : ℂ, ∀ y ∈ common_zero_set_computable_polynomial_axioms_and_schanuel θ N H, c • y ∈ common_zero_set_computable_polynomial_axioms_and_schanuel θ N H)
    (hyp : main_multivariable_approximation.separated_set_condition (common_zero_set_computable_polynomial_axioms_and_schanuel θ N G \ {0}) (common_zero_set_computable_polynomial_axioms_and_schanuel θ N H)) {b : ℕ} (hb : b < N)
    {x : ℕ → ℂ} (hx : filtration_data_structure_submodule_filtration_floor_decomposition ((N, w, G, H), b) x) : schanuel_condition (adjoin_initial_segment (N + 1) x) := by
  obtain ⟨σ, hσ⟩ := complex_ring_equiv_roots hw (by rw [aeval_X_eq_val]; exact hx.1) (by rw [aeval_X_eq_val]; exact hθ)
  have hx' : filtration_data_structure_submodule_filtration_floor_decomposition ((N, w, G, H), b) (σ.toRingHom ∘ x) := (hDL.map (trunc_condition_satisfiable hDL h_tl_upper_bound)) _ x σ.toRingHom hx
  have key := main_result_with_initial_condition bound_result hPG hw hθ hG hH hyp hb hx' (by simp [hσ])
  have e : adjoin_initial_segment (N + 1) (σ.toRingHom ∘ x) = (adjoin_initial_segment (N + 1) x).map σ.toRingHom.toRatAlgHom := by
    simp only [adjoin_initial_segment, IntermediateField.adjoin_map, Set.image_comp]
    rfl
  exact bound_result.2 _ _ ((IntermediateField.equivOfEq e).trans
    (IntermediateField.equivMap (adjoin_initial_segment (N + 1) x) σ.toRingHom.toRatAlgHom).symm).toRingEquiv key

end bounded_height_framework.computable_polynomial_axioms_and_schanuel.main_conjecture_hypotheses_conjunction
