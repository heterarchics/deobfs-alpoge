import Proofs.integral_closure_equiv
import Proofs.abelian_variety_computability
import Proofs.cross_ratio_encoding
import Proofs.computable_bound_conjecture

namespace abelian_variety_classification

open CategoryTheory MonObj NumberField Module galois_stabilizer_spec matrix_quadratic_forms_2 solution_search_encoding

theorem computable_add_mul_implies_existence [Primcodable algebraic_closure_Q_abelian_variety_classification] (add : Computable₂ fun a b : algebraic_closure_Q_abelian_variety_classification => a + b)
    (mul : Computable₂ fun a b : algebraic_closure_Q_abelian_variety_classification => a * b) : (elimination_height_bounds.height_bound_system → ∀ b, ∃ L, Computable L ∧ pairwise_disjoint_classification L b) ∧
      (elimination_height_bounds.exists_computable_pair_relation_with_computability → ∃ L, Computable L ∧ ∀ b, pairwise_disjoint_classification L b) :=
  (scoped_holds ⟨add, mul⟩).imp (fun k h b => (k h b).imp fun _ => And.imp_right good_ring_implies_pairwise_nonisomorphic_lists)
    fun k h => (k h).imp fun _ => And.imp_right fun l b => good_ring_implies_pairwise_nonisomorphic_lists (l b)

variable {K : intermediate_field_Q_abelian_variety_classification} {A B : proper_integral_group_scheme K} {n : ℕ} {β : Basis (Fin n) ℚ K} {x : solution_encoding_type n}

theorem group_isomorphism_preserves_property (f : A.toGrp ≅ B.toGrp) : isomorphic_divisor_classes A.forget_to_base_structure B.forget_to_base_structure :=
  ⟨(Grp.forget _).mapIso f, .mk' (fun P => Additive.ofMul (P.hom ≫ f.hom.hom.hom))
    fun P Q => mul_comp P.hom Q.hom f.hom.hom.hom, fun _ => rfl⟩

theorem cone_lift_structure.mv_to_adjoin (h : cone_lift_structure (encode_2 β) x A) : matrix_quadratic_forms_2.cone_lift_structure (x.mv_to_adjoin β) A.forget_to_base_structure := by
  refine ⟨fun a ha => ?_, fun Q hQ t ht => ?_, (valuation_ring_char_property.1 h).imp fun _ => And.imp_right fun k y =>
    (k y).trans (and_congr_right' (List.forall_mem_map.trans (by simp only [List.map_map]; rfl)).symm)⟩
  · obtain ⟨v, -, rfl⟩ := List.mem_map.1 ha
    exact Subtype.prop _
  · obtain ⟨Q, -, rfl⟩ := List.mem_map.1 hQ
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 ht
    exact Subtype.prop _

theorem epsilon_delta_construction (h : main_approximation_conjecture_solution_search_encoding) {e C} (gauss_norm : elimination_height_bounds.determinant_height_bound_statement e C) :
    unique_extension_property_abelian_variety_classification fun T δ b => candidate_finset_from_functions T δ e C b := fun K n β T δ b table δ₀ => by
  have := Module.Finite.of_basis β
  have : NumberField K := {}
  have e₁ : (fun v => (β.equivFun.symm v : algebraic_closure_Q_abelian_variety_classification)) = encode_2 β := funext fun v => by
    rw [encode_2, Basis.equivFun_symm_apply]
  have e₂ : encode_2 β (β.equivFun δ) = (δ : K) := by rw [← e₁]; simp only [LinearEquiv.symm_apply_apply]
  obtain ⟨sound, complete, once⟩ := h e C gauss_norm K n β T table _ b
    (β.equivFun.map_ne_zero_iff.2 (RingOfIntegers.coe_ne_zero_iff.2 δ₀))
    (e₂ ▸ δ.isIntegral_coe.map K.val.toRingHom.toIntAlgHom)
  rw [e₂] at sound complete
  rw [e₁]
  obtain ⟨p, q⟩ := soundness_completeness_transfer (fun x hx => (sound x hx).imp fun _ => And.imp_right .surj_membership_lift)
    fun A k => (complete A k).imp fun _ => And.imp_right .surj_membership_lift
  exact ⟨fun x hx => ⟨p x hx, fun A k => ⟨(q A).2 ⟨x, hx, k⟩, fun B f =>
    .surj_membership_lift (k.mv_to_adjoin.satisfaction_downward_closed (group_isomorphism_preserves_property f))⟩⟩, fun A good => ((q A).1 good).imp fun x k =>
      ⟨k, fun y l => once y l.1 x k.1 _ _ l.2.mv_to_adjoin k.2.mv_to_adjoin (group_isomorphism_preserves_property (.refl _))⟩⟩

end abelian_variety_classification
