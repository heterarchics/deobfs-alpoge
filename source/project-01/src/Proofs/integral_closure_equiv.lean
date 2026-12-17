import Proofs.number_field_structure_transfer
import Proofs.ramification_uniformization
import Proofs.theta_norm_algebraic_ratio
import Proofs.computable_height_bounds_7
import Proofs.good_reduction_search
import Proofs.greedy_filter_computability
import Proofs.combined_growth_bounds
import Proofs.abelian_smooth_model
import Proofs.computable_sum_operations
import Proofs.iterated_growth_bounds
import Proofs.krull_dim_torsion_bound

namespace abelian_variety_classification

open CategoryTheory AlgebraicGeometry MonObj NumberField IntermediateField Height Module Matrix galois_stabilizer_spec matrix_quadratic_forms_2
  factorial_growth_bounds_and_computability solution_search_encoding

def complexity_bound_composition (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (b n : ℕ) : ℕ :=
  (b + 1) * factorial_growth_bounds_and_computability.aux_func_final_composite b n (bounding_function_b_n_E b n (composed_bound_function_matrix_quadratic_forms e C b))

def main_conjunction_statement : Prop := evaluation_continuity_factorization ∧ ∀ e C, (elimination_height_bounds.determinant_height_bound_statement e C → theta_algebraicity_bound_property (combined_growth_bound_matrix_quadratic_forms e C) ∧
  computable_ideal_bound_exists_computable_ideal_enumeration (iterated_pair_second_component e C) ∧ noetherian_fiberwise_analysis (complexity_bound_composition e C) ∧ fiber_partition_property fun T => full_partial_solution_search_definition T e C) ∧
    (Computable e → Computable₂ C →
      Computable (combined_growth_bound_matrix_quadratic_forms e C) ∧ Computable₂ (iterated_pair_second_component e C) ∧ Computable₂ (complexity_bound_composition e C))

variable {K : intermediate_field_Q_abelian_variety_classification} {A B : proper_integral_group_scheme K} {b n m g : ℕ}

abbrev proper_integral_group_scheme.forget_to_base_structure {F : Type} [Field F] (A : proper_integral_group_scheme F) : proper_integral_group_object_galois_stabilizer_arithmetic F :=
  ⟨A.X, A.grp, A.proper, A.integral⟩

abbrev integral_closure_to_algebra (A : proper_integral_group_object_galois_stabilizer_arithmetic K) : proper_integral_group_scheme K := ⟨.mk A.X, A.proper, A.integral⟩

theorem property_transfer_via_forget {w} : A.ramification_condition_ramification_uniformization w ↔ galois_stabilizer_spec.ramification_condition_ramification_uniformization A.forget_to_base_structure w :=
  abelian_variety_height_bounds.property_transfer_via_forget (A := abelian_variety_height_bounds.integral_closure_to_algebra A.forget_to_base_structure)

theorem ring_membership_equiv [NumberField K] {δ : 𝓞 K} : A.cover_structure b δ ↔ matrix_quadratic_forms_2.cover_structure b (δ : K) A.forget_to_base_structure :=
  abelian_variety_height_bounds.ring_membership_equiv (A := abelian_variety_height_bounds.integral_closure_to_algebra A.forget_to_base_structure)

theorem valuation_ring_char_property {o Z} : A.cone_structure_probabilistic_independence_bounds o Z ↔ ∃ c : matrix_quadratic_forms_2.affine_cover_data_matrix_quadratic_forms A.X (Fin m),
    c.lifts_to (0 : main_structure_unitary_approximation_setup A.forget_to_base_structure).additive_spec_hom_left_component o ∧
      ∀ y, (∃ P : main_structure_unitary_approximation_setup A.forget_to_base_structure, c.lifts_to P.additive_spec_hom_left_component y) ↔ y ≠ 0 ∧ y ∈ Z :=
  ⟨fun ⟨c, h⟩ => ⟨⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩, h⟩,
    fun ⟨c, h⟩ => ⟨⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩, h⟩⟩

theorem group_isomorphism_from_ideal_equivalence (h : isomorphic_divisor_classes A.forget_to_base_structure B.forget_to_base_structure) : Nonempty (A.toGrp ≅ B.toGrp) :=
  abelian_variety_height_bounds.group_isomorphism_from_ideal_equivalence (A := abelian_variety_height_bounds.integral_closure_to_algebra A.forget_to_base_structure) (B := abelian_variety_height_bounds.integral_closure_to_algebra B.forget_to_base_structure) h

theorem groups_equiv_from_shared_valuation {o} {Z : Set (Fin m → _)} (h : A.cone_structure_probabilistic_independence_bounds o Z) (h' : B.cone_structure_probabilistic_independence_bounds o Z) :
    isomorphic_divisor_classes A.forget_to_base_structure B.forget_to_base_structure :=
  have ⟨c, o₁, h⟩ := valuation_ring_char_property.1 h
  have ⟨c', o₂, h'⟩ := valuation_ring_char_property.1 h'
  equivalence_preserves_zero_witness c c' (fun y => (h y).trans (h' y).symm) o₁ o₂

theorem invariant_under_iso_abelian_variety_classification_3 (f : A.toGrp ≅ B.toGrp) : A.topological_krull_dim_nat_ramification_uniformization = B.topological_krull_dim_nat_ramification_uniformization := by
  have e : A.X.left ≅ B.X.left := (Over.forget _).mapIso ((Grp.forget _).mapIso f)
  unfold proper_integral_group_scheme.topological_krull_dim_nat_ramification_uniformization
  rw [IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph]

theorem membership_preserved_under_iso (f : A.toGrp ≅ B.toGrp) {w} (h : A.ramification_condition_ramification_uniformization w) : B.ramification_condition_ramification_uniformization w := by
  intro p _ e s n P h₁ h₂ h₃ h₄
  have k := h p e s n (P ≫ f.inv.hom.hom) h₁ h₂ h₃ (by rw [← MonObj.pow_comp, h₄, MonObj.one_comp])
  have i : f.inv.hom.hom ≫ f.hom.hom.hom = 𝟙 _ := ((Grp.forget _).mapIso f).inv_hom_id
  have j : (P ≫ f.inv.hom.hom).left ≫ f.hom.hom.hom.left = P.left := by
    rw [← Over.comp_left, Category.assoc, i, Category.comp_id]
  rw [← j, ← Category.assoc, k]

theorem cone_lift_structure.surj_membership_lift {X : Type} {v : X → algebraic_closure_Q_abelian_variety_classification} {x : witness_data_type_abelian_variety_classification X}
    (h : matrix_quadratic_forms_2.cone_lift_structure (x.1.map v, x.2.map (·.map (Prod.map v id))) A.forget_to_base_structure) : cone_lift_structure v x A :=
  valuation_ring_char_property.2 (h.2.2.imp fun _ => And.imp_right fun k y => (k y).trans (by simp [Function.comp_def]))

theorem soundness_completeness_transfer [NumberField K] {X : Type} {v : X → algebraic_closure_Q_abelian_variety_classification} {l : witness_data_type_abelian_variety_classification X → Prop} {δ : 𝓞 K}
    (sound : ∀ x, l x → ∃ A : proper_integral_group_object_galois_stabilizer_arithmetic K, matrix_quadratic_forms_2.cover_structure b (δ : K) A ∧ cone_lift_structure v x (integral_closure_to_algebra A))
    (complete : ∀ A : proper_integral_group_object_galois_stabilizer_arithmetic K, matrix_quadratic_forms_2.cover_structure b (δ : K) A → ∃ x, l x ∧ cone_lift_structure v x (integral_closure_to_algebra A)) :
    (∀ x, l x → ∃ A : proper_integral_group_scheme K, cone_lift_structure v x A) ∧
      ∀ A : proper_integral_group_scheme K, A.cover_structure b δ ↔ ∃ x, l x ∧ cone_lift_structure v x A := by
  refine ⟨fun x hx => (sound x hx).elim fun A k => ⟨_, k.2⟩, fun A => ⟨fun k => complete _ (ring_membership_equiv.1 k), ?_⟩⟩
  rintro ⟨x, hx, p⟩
  obtain ⟨B, k, q⟩ := sound x hx
  obtain ⟨f⟩ := group_isomorphism_from_ideal_equivalence (groups_equiv_from_shared_valuation q p)
  replace k := (ring_membership_equiv (A := integral_closure_to_algebra B)).2 k
  exact ⟨invariant_under_iso_abelian_variety_classification_3 f ▸ k.1, fun w hw => membership_preserved_under_iso f (k.2 w hw)⟩

theorem feasible_set_def : evaluation_continuity_factorization := by
  obtain ⟨h₁, -, h₂⟩ := abelian_variety_height_bounds.feasible_set_def
  refine ⟨fun K _ => ⟨⟨⟨_, (integralBasis K).reindex (Fintype.equivFin _), fun i k j =>
    ((RingOfIntegers.basis K).reindex (Fintype.equivFin _)).repr ((RingOfIntegers.basis K).reindex (Fintype.equivFin _) i *
      (RingOfIntegers.basis K).reindex (Fintype.equivFin _) j) k, fun i j => ?_⟩, (h₁ K).1.2⟩, fun A => ?_⟩,
    fun g => ⟨(h₂ g).1, ?_, ?_, fun n n₀ => ?_⟩⟩
  · have := congrArg (algebraMap _ K) (((RingOfIntegers.basis K).reindex (Fintype.equivFin _)).sum_repr
      ((RingOfIntegers.basis K).reindex (Fintype.equivFin _) i * (RingOfIntegers.basis K).reindex (Fintype.equivFin _) j))
    simpa only [map_sum, map_zsmul, map_mul, Basis.reindex_apply, integralBasis_apply] using this.symm
  · obtain ⟨a, b, c, -⟩ := (h₁ K).2 (abelian_variety_height_bounds.integral_closure_to_algebra A.forget_to_base_structure)
    exact ⟨a, b, c, fun B => ⟨fun m o Z h h' => group_isomorphism_from_ideal_equivalence (groups_equiv_from_shared_valuation h h'),
      fun b δ f k => ⟨invariant_under_iso_abelian_variety_classification_3 f ▸ k.1, fun w hw => membership_preserved_under_iso f (k.2 w hw)⟩⟩⟩
  · obtain ⟨K, _, A, h⟩ := (h₂ g).2.1
    exact ⟨K, ‹_›, integral_closure_to_algebra A.forget_to_base_structure, h⟩
  · obtain ⟨K, _, A, w, d, h⟩ := no_good_division_algebra_of_dim_g_proof _ g.succ_ne_zero
    exact ⟨K, ‹_›, integral_closure_to_algebra A, d, w, mt property_transfer_via_forget.1 h⟩
  · obtain ⟨K, _, A, h⟩ := (h₂ g).2.2 n n₀
    exact ⟨K, ‹_›, integral_closure_to_algebra A.forget_to_base_structure, h⟩

theorem algorithm_correctness {Φ : ∀ {n}, _ → _ → ℕ → Part (Finset (solution_encoding_type n))} (h : ∀ (K : field_structure_def) [NumberField K] n
    (β : Basis (Fin n) ℚ K) T, basis_multiplication_table β T → ∀ δ b, δ ≠ 0 → IsIntegral ℤ (encode_2 β δ) → ∃ out ∈ Φ T δ b,
      (∀ x ∈ out, ∃ A : proper_integral_group_object_galois_stabilizer_arithmetic K, matrix_quadratic_forms_2.cover_structure b (encode_2 β δ) A ∧ matrix_quadratic_forms_2.cone_lift_structure (x.mv_to_adjoin β) A) ∧
        ∀ A : proper_integral_group_object_galois_stabilizer_arithmetic K, matrix_quadratic_forms_2.cover_structure b (encode_2 β δ) A → ∃ x ∈ out, matrix_quadratic_forms_2.cone_lift_structure (x.mv_to_adjoin β) A) :
    fiber_partition_property Φ := fun K n β T δ b table δ₀ => by
  have := Module.Finite.of_basis β
  have : NumberField K := {}
  have e₁ : (fun v => (β.equivFun.symm v : algebraic_closure_Q_abelian_variety_classification)) = encode_2 β := funext fun v => by
    rw [encode_2, Basis.equivFun_symm_apply]
  have e₂ : encode_2 β (β.equivFun δ) = (δ : K) := by rw [← e₁]; simp only [LinearEquiv.symm_apply_apply]
  obtain ⟨out, mem, sound, complete⟩ := h K n β T table _ b
    (β.equivFun.map_ne_zero_iff.2 (RingOfIntegers.coe_ne_zero_iff.2 δ₀))
    (e₂ ▸ δ.isIntegral_coe.map K.val.toRingHom.toIntAlgHom)
  rw [e₂] at sound complete
  rw [e₁]
  exact ⟨out, mem, soundness_completeness_transfer (fun x hx => (sound x hx).imp fun _ => And.imp_right .surj_membership_lift)
    fun A k => (complete A k).imp fun _ => And.imp_right .surj_membership_lift⟩

attribute [local irreducible] Computable factorial_growth_bounds_and_computability.aux_func_final_composite bounding_function_b_n_E in
theorem formal_system_implies : main_conjunction_statement := by
  refine ⟨feasible_set_def, fun e C => ⟨fun h => ⟨fun K _ A => combined_bound_is_valid h K (computable_enumeration_number_fields.integral_closure_to_algebra A.forget_to_base_structure),
    fun g d F _ _ A hg hd => (main_growth_claim_instance e C h g d).injection_card_bound F A.forget_to_base_structure hd hg, fun b n K _ d D => ?_,
    algorithm_correctness (main_correctness_of_search_procedure e C h)⟩,
    fun he hC => ⟨combined_bound_computable he hC, computable_binary_operation he hC, ?_⟩⟩⟩
  · have h := (main_theorem_10 e C h b n _ le_rfl).classes
    unfold complexity_bound_composition
    generalize factorial_growth_bounds_and_computability.aux_func_final_composite _ _ _ = H at h ⊢
    choose l hl hl' using fun g : Fin (b + 1) => abelian_variety_height_bounds.finite_hitting_set_from_pigeonhole
      (r := fun A B : proper_integral_group_scheme K => Nonempty (A.toGrp ≅ B.toGrp)) (fun _ _ ⟨f⟩ => ⟨f.symm⟩)
      H (p := fun A => A.topological_krull_dim_nat_ramification_uniformization = g ∧ A.cover_structure b n.factorial) fun f hf =>
        (h g g.is_le K (fun i => (f i).forget_to_base_structure) d D (fun i => (hf i).1) fun i => ((abelian_variety_height_bounds.integral_bounded_rank_iff
          (A := abelian_variety_height_bounds.integral_closure_to_algebra (f i).forget_to_base_structure)).1 (hf i).2).2).imp fun _ => Exists.imp fun _ k =>
            ⟨k.1, group_isomorphism_from_ideal_equivalence k.2⟩
    refine ⟨(List.ofFn l).flatten, ?_, fun A good => (hl' ⟨_, Nat.lt_succ_of_le good.1⟩ A ⟨rfl, good⟩).imp fun B k =>
      ⟨List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨_, rfl⟩, k.1⟩, k.2⟩⟩
    rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
    exact (Finset.sum_le_card_nsmul _ _ _ fun g _ => hl g).trans_eq (by simp)
  · have E := (computable_matrix_quadratic_forms_2 (scaled_enumeration_computable he)
      (binary_function_computable he hC (scaled_enumeration_computable he))).comp (.fst (α := ℕ) (β := ℕ))
    exact number_field_discriminant_height_bounds.prime_ideal_containment_set.mul (number_field_discriminant_height_bounds.prime_ideal_containment_set.add .fst (.const 1)) (computable_factorial_growth_bounds_and_computability .fst (computable_lambda_b_n_S .fst E .snd) .snd)

theorem coprime_condition_implies_property {r : ℕ} (h : implies_proper_smooth_model (¬ · ∣ r)) : reduction_smoothness_property r := fun K _ A w hw good =>
  (axiom_bundle.nonempty_kz_exponential_property w).elim fun E => (h K A.forget_to_base_structure w ⟨E.p, E.e, E.above⟩
    (fun d => hw (by simpa [derivation_structure_standard_etale_charts] using (divisibility_iff_dvd ⟨E.p, E.e, E.above⟩ r).2 d)) (property_transfer_via_forget.1 good)).imp fun _ => and_assoc.2

theorem good_ring_implies_pairwise_nonisomorphic_lists {L b} (h : good_ring_def L b) : pairwise_disjoint_classification L b := fun α δ d o => by
  have : NumberField ℚ⟮α⟯ :=
    have := adjoin.finiteDimensional ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic α).isIntegral
    {}
  have i := δ.isIntegral_coe.map ℚ⟮α⟯.val.toRingHom.toIntAlgHom
  obtain ⟨sound, complete⟩ := h.1 α (δ : ℚ⟮α⟯) d (δ : ℚ⟮α⟯).2 (by simpa using o) i
  have code {x} {A : proper_integral_group_object_galois_stabilizer_arithmetic ℚ⟮α⟯} (k : matrix_quadratic_forms_2.cone_lift_structure x A) : cone_lift_structure id x (integral_closure_to_algebra A) := .surj_membership_lift (by simpa using k)
  refine and_assoc.1 ⟨soundness_completeness_transfer (fun x hx => (sound x hx).imp fun _ => And.imp_right code)
    fun A k => (complete A k).imp fun _ => And.imp_right code,
    (h.2 α (δ : ℚ⟮α⟯) d (δ : ℚ⟮α⟯).2 (by simpa using o) i).imp_of_mem fun hx hy k A p q => ?_⟩
  obtain ⟨B, -, p'⟩ := sound _ hx
  obtain ⟨B', -, q'⟩ := sound _ hy
  exact k A.forget_to_base_structure B' (p'.satisfaction_downward_closed (groups_equiv_from_shared_valuation p (code p'))) q' (groups_equiv_from_shared_valuation q (code q'))

end abelian_variety_classification
