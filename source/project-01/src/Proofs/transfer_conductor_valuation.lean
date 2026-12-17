import Proofs.ultrapower_number_field_lift
import Proofs.transcendental_derivation_valuation
import Proofs.eventually_bounded_specialization

namespace E291425
open MvPolynomial NumberField Height Filter
variable {U : Ultrafilter ℕ} {Φ : Type} [Field Φ] [Algebra dual_algebraic_closure_Q Φ] [transcendental_extension_class_derivation_conductor_valuation dual_algebraic_closure_Q Φ]

theorem ultrafilter_limit_homomorphism.transfer (hL : vanderpoorten_conjecture_statement) (σ : ultrafilter_limit_homomorphism U Φ) {t : Φ} (ht : Transcendental dual_algebraic_closure_Q t) (C : Finset dual_algebraic_closure_Q)
    (S S₀ : Finset (surjective_valuation_structure dual_algebraic_closure_Q Φ)) (hS : ∀ v : surjective_valuation_structure dual_algebraic_closure_Q Φ, ∀ c ∈ C, v.valuation_bound_by_exp (t - algebraMap dual_algebraic_closure_Q Φ c) 1 → v ∈ S ∨ v ∈ S₀)
    (G : Finset Φ) (hG : ∀ g ∈ G, ∀ v : surjective_valuation_structure dual_algebraic_closure_Q Φ, v.valuation_bound_by_exp t 0 → v.valuation_bound_by_exp g 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ G' : Finset Φ, ∀ (K : Subfield dual_algebraic_closure_Q) [NumberField K], (∀ g ∈ G', g ∈ σ.subfield_of_limit K) → ∀ T₀ : Finset (FinitePlace K),
      ∀ᶠ n in U, ∃ T : Finset (FinitePlace K), Disjoint T T₀ ∧
        ((C.card : ℝ) - 2 - S₀.card / degree_2 dual_algebraic_closure_Q t - ε) * logHeight₁ (σ.approx_of_leq_R K n t) ≤ top_val T ∧
        ∀ w ∈ T, ∃ v ∈ S, ∀ g ∈ G, ∀ M : ℕ, v.valuation_bound_by_exp g M → w (σ.approx_of_leq_R K n g) ≤ (hermitian_norm w)⁻¹ ^ M := by
  classical
  have kernel_nonzero : ∀ c, t - algebraMap dual_algebraic_closure_Q Φ c ≠ 0 := fun c => sub_ne_zero.2 (transcendental_iff_not_in_k.1 ht c)
  have hfin : ∀ (v : surjective_valuation_structure dual_algebraic_closure_Q Φ) c, v.valuation_bound_by_exp (t - algebraMap dual_algebraic_closure_Q Φ c) 1 → v.valuation_bound_by_exp t 0 := fun v c h => by
    simpa using (h.mono zero_le_one).add (v.algebraMap_val_nonneg c)
  obtain ⟨c₀, haux⟩ := periodicity_data_structure.witt_vector_matrix_bound (σ := σ) ht
  obtain ⟨M, hM⟩ := exists_nat_gt (max 0 (c₀ / (ε / 3)))
  have omega1_relation : (0 : ℝ) < M := (le_max_left _ _).trans_lt hM
  have hM1 : c₀ ≤ M * (ε / 3) := (div_le_iff₀ (by positivity)).1 ((le_max_right _ _).trans hM.le)
  obtain ⟨A, G₁, h_poly_coeff_nonneg, h_extra_40, hA⟩ := haux (S₀.filter fun v => v.valuation_bound_by_exp t 0) M fun v ratio_le_sum_cross => (Finset.mem_filter.1 ratio_le_sum_cross).2
  obtain ⟨G₂, hG₂⟩ := periodicity_data_structure.eventually_forall fun c : C => (periodicity_data_structure.valuation_power_bound_eventually_bounded_specialization (σ := σ) ht (kernel_nonzero c) ((S ∪ S₀).filter fun v => v.valuation_bound_by_exp t 0)
    (fun v ratio_le_sum_cross => Finset.mem_filter.2 ⟨Finset.mem_union.2 (hS v c c.2 ratio_le_sum_cross), hfin v c ratio_le_sum_cross⟩)
    (fun v ratio_le_sum_cross => (Finset.mem_filter.1 ratio_le_sum_cross).2) (insert A G) (Finset.forall_mem_insert _ _ _ |>.2 ⟨h_poly_coeff_nonneg, hG⟩)).holds_for_and
    (periodicity_data_structure.aeval_preserves_eventually_bounded ![t, algebraMap dual_algebraic_closure_Q Φ c, t - algebraMap dual_algebraic_closure_Q Φ c] (X 2) (X 0 - X 1) (by simp))
  refine ⟨insert t (C.image (algebraMap dual_algebraic_closure_Q Φ)) ∪ (G₁ ∪ G₂), fun K _ hK T₀ => ?_⟩
  have h_bound_product := hK t (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
  have hKC : ∀ c ∈ C, c ∈ K := fun c hc => σ.algebraMap_mem_subfield_of_limit_iff.1
    (hK _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hc))))
  obtain ⟨c₁, h1⟩ := hA K fun g hg => hK g (Finset.mem_union_right _ (Finset.mem_union_left _ hg))
  obtain ⟨T₁, h2⟩ := hG₂ K fun g hg => hK g (Finset.mem_union_right _ (Finset.mem_union_right _ hg))
  obtain ⟨c₂, h3⟩ := hL K (C.image (alg_indep_elim K)) (ε / 3) (by positivity)
  choose T₂ hT₂ using fun c : dual_algebraic_closure_Q => periodicity_data_structure.algebraic_integer_bounded_places (alg_indep_elim K c)
  rw [Finset.card_image_of_injOn fun c hc c' hc' e => by rw [← subfield_elem_or_zero_coe (hKC c hc), ← subfield_elem_or_zero_coe (hKC c' hc'), e]] at h3
  have h_pow_le := σ.transcendental_log_height_tends_to_infinity ht K h_bound_product
  filter_upwards [h1, h2, eventually_all.2 fun c : C => periodicity_data_structure.algebra_map_specialization_eventually σ K c,
    eventually_all.2 fun c : C => h_pow_le.eventually_gt_atTop (logHeight₁ (alg_indep_elim K c)),
    h_pow_le.eventually_ge_atTop ((c₂ + top_val (T₀ ∪ (T₁ ∪ C.biUnion T₂)) + c₁ / M) / (ε / 3))] with n e1 e2 phi_preserves_sum_condition bounded_rational_projection_from_linear_map bounded_height_and_index_main_implication
  obtain ⟨T, hT, hT'⟩ := h3 (σ.approx_of_leq_R K n t) fun h => by
    obtain ⟨c, hc, e⟩ := Finset.mem_image.1 h
    exact (bounded_rational_projection_from_linear_map ⟨c, hc⟩).ne (congrArg _ e)
  obtain ⟨T', hmem⟩ : ∃ T' : Finset (FinitePlace K), ∀ w, w ∈ T' ↔ w ∈ T ∧ w ∉ T₀ ∧
      ∃ v ∈ S, ∀ g ∈ G, ∀ M : ℕ, v.valuation_bound_by_exp g M → w (σ.approx_of_leq_R K n g) ≤ (hermitian_norm w)⁻¹ ^ M := ⟨T.filter _, fun w => Finset.mem_filter⟩
  refine ⟨T', Finset.disjoint_left.2 fun w hw => ((hmem w).1 hw).2.1, ?_, fun w hw => ((hmem w).1 hw).2.2⟩
  have k := bounding_lemma Finset.univ T ![fun w => w ∈ T', fun w => w ∈ T₀ ∪ (T₁ ∪ C.biUnion T₂),
      fun w => w (σ.approx_of_leq_R K n A) ≤ (hermitian_norm w)⁻¹ ^ M]
    ![top_val T', top_val (T₀ ∪ (T₁ ∪ C.biUnion T₂)), logHeight₁ (σ.approx_of_leq_R K n A) / M] (fun w hw => by
      by_cases hb : w ∈ T₀ ∪ (T₁ ∪ C.biUnion T₂)
      · exact ⟨1, Finset.mem_univ _, hb⟩
      simp only [Finset.mem_union, Finset.mem_biUnion, not_or, not_exists, not_and] at hb
      obtain ⟨_, ha, hlt⟩ := hT' w hw
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 ha
      have hint : w (σ.approx_of_leq_R K n t) ≤ 1 := by
        have := w.add_le (σ.approx_of_leq_R K n t - alg_indep_elim K c) (alg_indep_elim K c)
        rw [sub_add_cancel] at this
        exact this.trans (max_le hlt.le (hT₂ c w (hb.2.2 c hc)))
      obtain ⟨nat_index_eq, pair_two_eq_add⟩ := e2 w hb.2.1 hint ⟨c, hc⟩
      have pair_three_eq_mul : σ.approx_of_leq_R K n (t - algebraMap dual_algebraic_closure_Q Φ c) = σ.approx_of_leq_R K n t - σ.approx_of_leq_R K n (algebraMap dual_algebraic_closure_Q Φ c) := by simpa using pair_two_eq_add
      obtain ⟨v, ratio_le_sum_cross, h_v_maps_to_a⟩ := nat_index_eq (by rwa [pair_three_eq_mul, phi_preserves_sum_condition ⟨c, hc⟩])
      obtain ⟨hv1, global_presentation_existence_conjecture_trivial⟩ := Finset.mem_filter.1 ratio_le_sum_cross
      rcases Finset.mem_union.1 hv1 with h | h
      · exact ⟨0, Finset.mem_univ _, (hmem w).2 ⟨hw, hb.1, v, h, fun g hg => h_v_maps_to_a g (Finset.mem_insert_of_mem hg)⟩⟩
      · exact ⟨2, Finset.mem_univ _, h_v_maps_to_a A (Finset.mem_insert_self _ _) M (h_extra_40 v (Finset.mem_filter.2 ⟨h, global_presentation_existence_conjecture_trivial⟩))⟩)
    fun i _ T'' _ hp => by
      fin_cases i
      exacts [monotone_derivation_conductor_valuation hp, monotone_derivation_conductor_valuation hp, (le_div_iff₀' omega1_relation).2 (bound_via_element e1.1 M T'' hp)]
  simp only [Fin.sum_univ_three, Matrix.cons_val] at k
  have hh := zero_le_logHeight₁ (σ.approx_of_leq_R K n t)
  have pair_four_eq_neg : ((S₀.filter fun v => v.valuation_bound_by_exp t 0).card : ℝ) / degree_2 dual_algebraic_closure_Q t ≤ S₀.card / degree_2 dual_algebraic_closure_Q t :=
    div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) (Nat.cast_nonneg _)
  have pair_five_eq_inv : logHeight₁ (σ.approx_of_leq_R K n A) / M ≤ (S₀.card / degree_2 dual_algebraic_closure_Q t + ε / 3) * logHeight₁ (σ.approx_of_leq_R K n t) + c₁ / M := by
    rw [div_le_iff₀' omega1_relation, mul_add, mul_div_cancel₀ _ omega1_relation.ne', ← mul_assoc, mul_add]
    exact e1.2.trans (add_le_add (mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left pair_four_eq_neg omega1_relation.le) hM1) hh) le_rfl)
  rw [div_le_iff₀ (by positivity)] at bounded_height_and_index_main_implication
  linarith

theorem ultrafilter_limit_homomorphism.simplified_transfer (hL : vanderpoorten_conjecture_statement) (σ : ultrafilter_limit_homomorphism U Φ) {t : Φ} (ht : Transcendental dual_algebraic_closure_Q t)
    (S : Finset (surjective_valuation_structure dual_algebraic_closure_Q Φ)) (hS : ∀ v ∈ S, v.valuation_bound_by_exp t 0)
    (G : Finset Φ) (hG : ∀ g ∈ G, ∀ v : surjective_valuation_structure dual_algebraic_closure_Q Φ, v.valuation_bound_by_exp t 0 → v.valuation_bound_by_exp g 0) :
    ∃ G' : Finset Φ, ∀ (K : Subfield dual_algebraic_closure_Q) [NumberField K], (∀ g ∈ G', g ∈ σ.subfield_of_limit K) → ∀ T₀ : Finset (FinitePlace K),
      ∀ᶠ n in U, ∃ T : Finset (FinitePlace K), Disjoint T T₀ ∧
        ((S.card : ℝ) / degree_2 dual_algebraic_closure_Q t - 3) * logHeight₁ (σ.approx_of_leq_R K n t) ≤ top_val T ∧
        ∀ w ∈ T, ∃ v ∈ S, ∀ g ∈ G, ∀ M : ℕ, v.valuation_bound_by_exp g M → w (σ.approx_of_leq_R K n g) ≤ (hermitian_norm w)⁻¹ ^ M := by
  classical
  choose! r hr using fun v (ratio_le_sum_cross : v ∈ S) => v.lattice_shift_surjection (hS v ratio_le_sum_cross)
  have kernel_nonzero : ∀ c, t - algebraMap dual_algebraic_closure_Q Φ c ≠ 0 := fun c => sub_ne_zero.2 (transcendental_iff_not_in_k.1 ht c)
  have morphism_evaluation_at_points : ∀ c, ∃ Z : Finset (surjective_valuation_structure dual_algebraic_closure_Q Φ), Z.card ≤ degree_2 dual_algebraic_closure_Q t ∧ ∀ v, v.valuation_bound_by_exp (t - algebraMap dual_algebraic_closure_Q Φ c) 1 → v ∈ Z :=
    fun c => by
    have hfin : {v : surjective_valuation_structure dual_algebraic_closure_Q Φ | 1 ≤ v.to_fin_conversion (t - algebraMap dual_algebraic_closure_Q Φ c)}.Finite :=
      (nonzero_valuation_set_finite (k := dual_algebraic_closure_Q) _).subset fun v (ratio_le_sum_cross : 1 ≤ _) => ne_of_gt (zero_lt_one.trans_le ratio_le_sum_cross)
    refine ⟨hfin.toFinset, ?_, fun v ratio_le_sum_cross => hfin.mem_toFinset.2 ((v.le_valuation_iff_int (kernel_nonzero c)).1 ratio_le_sum_cross)⟩
    have h1 := finsupp_sum_valuation_equals_degree (k := dual_algebraic_closure_Q) (t - algebraMap dual_algebraic_closure_Q Φ c)
    have h2 : IntermediateField.adjoin dual_algebraic_closure_Q {t - algebraMap dual_algebraic_closure_Q Φ c} = IntermediateField.adjoin dual_algebraic_closure_Q {t} :=
      le_antisymm (IntermediateField.adjoin_simple_le_iff.2
        (sub_mem (IntermediateField.mem_adjoin_simple_self _ _) (IntermediateField.algebraMap_mem _ c)))
        (IntermediateField.adjoin_simple_le_iff.2 (by
          simpa using add_mem (IntermediateField.mem_adjoin_simple_self dual_algebraic_closure_Q (t - algebraMap dual_algebraic_closure_Q Φ c))
            (IntermediateField.algebraMap_mem _ c)))
    have h3 : degree_2 dual_algebraic_closure_Q (t - algebraMap dual_algebraic_closure_Q Φ c) = degree_2 dual_algebraic_closure_Q t :=
      congrArg (fun E : IntermediateField dual_algebraic_closure_Q Φ => Module.finrank E Φ) h2
    rw [h3, finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) fun v ratio_le_sum_cross => hfin.mem_toFinset.2 (by
      have : max (v.to_fin_conversion (t - algebraMap dual_algebraic_closure_Q Φ c)) 0 ≠ 0 := ratio_le_sum_cross
      change 1 ≤ v.to_fin_conversion (t - algebraMap dual_algebraic_closure_Q Φ c)
      omega)] at h1
    have h4 := Finset.card_nsmul_le_sum hfin.toFinset (fun v => max (v.to_fin_conversion (t - algebraMap dual_algebraic_closure_Q Φ c)) 0) 1
      fun v ratio_le_sum_cross => le_max_of_le_left (hfin.mem_toFinset.1 ratio_le_sum_cross)
    rw [h1, nsmul_one] at h4
    exact_mod_cast h4
  choose Z jac_det_field hZ2 using morphism_evaluation_at_points
  have hsub : S ⊆ (S.image r).biUnion Z := fun v ratio_le_sum_cross =>
    Finset.mem_biUnion.2 ⟨r v, Finset.mem_image_of_mem _ ratio_le_sum_cross, hZ2 _ v (hr v ratio_le_sum_cross)⟩
  have hcard := (Finset.card_sdiff_add_card_eq_card hsub).trans_le
    (Finset.card_biUnion_le_card_mul _ _ _ fun c _ => jac_det_field c)
  obtain ⟨G', h⟩ := σ.transfer hL ht (S.image r) S ((S.image r).biUnion Z \ S) (fun v c hc ratio_le_sum_cross =>
    (em (v ∈ S)).imp_right fun h => Finset.mem_sdiff.2 ⟨Finset.mem_biUnion.2 ⟨c, hc, hZ2 c v ratio_le_sum_cross⟩, h⟩) G hG one_pos
  refine ⟨G', fun K _ hK T₀ => (h K hK T₀).mono fun n => Exists.imp fun T hT => ⟨hT.1,
    le_trans (mul_le_mul_of_nonneg_right ?_ (zero_le_logHeight₁ _)) hT.2.1, hT.2.2⟩⟩
  have hδ : (0 : ℝ) < degree_2 dual_algebraic_closure_Q t := by exact_mod_cast transcendence_degree_positive_derivation_conductor_valuation ht
  have : ((((S.image r).biUnion Z \ S).card : ℝ) + S.card) / degree_2 dual_algebraic_closure_Q t ≤ (S.image r).card :=
    (div_le_iff₀ hδ).2 (by exact_mod_cast hcard)
  rw [add_div] at this
  linarith

theorem ultrafilter_limit_homomorphism.theta_transformation_nonnegativity (hL : vanderpoorten_conjecture_statement) (σ : ultrafilter_limit_homomorphism U Φ) : 0 ≤ chi_extended dual_algebraic_closure_Q Φ := by
  classical
  obtain ⟨t, C, S, ht, hS, h_eval_product⟩ := transcendental_conductor_formula (k := dual_algebraic_closure_Q) (Φ := Φ)
  have hδ : (0 : ℝ) < degree_2 dual_algebraic_closure_Q t := by exact_mod_cast transcendence_degree_positive_derivation_conductor_valuation ht
  obtain ⟨G', h⟩ := σ.transfer hL ht C ∅ S (fun v c hc ratio_le_sum_cross => .inr (hS v c hc ratio_le_sum_cross)) ∅ (by simp)
    (ε := 1 / 2 / degree_2 dual_algebraic_closure_Q t) (by positivity)
  obtain ⟨K, _, hK⟩ := σ.field (insert t G')
  obtain ⟨n, ⟨T, -, h1, h2⟩, h3⟩ := ((h K (fun g hg => hK g (Finset.mem_insert_of_mem hg)) ∅).and
    ((σ.transcendental_log_height_tends_to_infinity ht K (hK t (Finset.mem_insert_self _ _))).eventually_gt_atTop 0)).exists
  have hT : T = ∅ := Finset.eq_empty_of_forall_notMem fun w hw => by simpa using h2 w hw
  rw [hT, top_val, Finset.sum_empty] at h1
  have h4 : (C.card : ℝ) - 2 ≤ (S.card + 1 / 2) / degree_2 dual_algebraic_closure_Q t := by
    rw [add_div]
    linarith [nonpos_of_mul_nonpos_left h1 h3]
  rw [le_div_iff₀ hδ] at h4
  have h5 : ((-1 : ℤ) : ℝ) < ((S.card - ((C.card : ℤ) - 2) * degree_2 dual_algebraic_closure_Q t : ℤ) : ℝ) := by
    push_cast
    linarith
  rw [h_eval_product]
  exact Int.add_one_le_of_lt (Int.cast_lt.1 h5)

end E291425
