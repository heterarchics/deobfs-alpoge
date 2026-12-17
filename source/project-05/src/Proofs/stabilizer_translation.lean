module
public import Proofs.equivalence_specialization

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.number_field_setup.stabilizer_translation
open NumberField MvPolynomial gluing_data_structure_derivation_height_main Pointwise
variable (S : number_field_setup) {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

private theorem const_is_identity (c : S.G.pointed_stalk_hom S.E) : S.const S.E c = c := by
  have := S.G.base_change_map_ideal_hom_spec S.homogeneous (IsScalarTower.toAlgHom S.k S.E S.E) (pointed_stalk_hom.representative_satisfies_representative_relation c)
  simp only [IsScalarTower.toAlgHom_apply, Algebra.algebraMap_self, RingHom.id_apply] at this
  exact pointed_stalk_hom.compatibility_condition_extension_data_boundedness.ext this (pointed_stalk_hom.representative_satisfies_representative_relation c)

private theorem const_fixed_by_equiv (f : K →ₐ[S.E] L) (c : S.G.pointed_stalk_hom S.E) :
    S.G.map S.homogeneous (f.restrictScalars S.k) (S.const K c) = S.const L c := by
  unfold number_field_setup.const
  have e : (f.restrictScalars S.k).comp (IsScalarTower.toAlgHom S.k S.E K) = IsScalarTower.toAlgHom S.k S.E L :=
    AlgHom.ext fun t => f.commutes t
  rw [S.G.sub_map_map, e]

private theorem map_id_restrict_scalars (P : S.G.pointed_stalk_hom K) : S.G.map S.homogeneous ((AlgHom.id S.E K).restrictScalars S.k) P = P :=
  pointed_stalk_hom.compatibility_condition_extension_data_boundedness.ext (S.G.base_change_map_ideal_hom_spec S.homogeneous _ (pointed_stalk_hom.representative_satisfies_representative_relation P)) (pointed_stalk_hom.representative_satisfies_representative_relation P)

theorem add_const_2 (P : S.G.pointed_stalk_hom K) (b : S.G.pointed_stalk_hom S.E) : S.frobenius_twisted_vector (P + S.const K b) = b +ᵥ S.frobenius_twisted_vector P := by
  ext p
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  constructor
  · intro hp
    have := specialization_equivalence.congruence_add_const S hp (-b)
    have e1 : P + S.const K b + S.const K (-b) = P := by rw [map_neg, add_neg_cancel_right]
    have e2 : p + S.const S.E (-b) = -b + p := by rw [const_is_identity, add_comm]
    rw [e1, e2] at this
    exact this
  · intro hp
    have := specialization_equivalence.congruence_add_const S hp b
    have e : -b + p + S.const S.E b = p := by rw [const_is_identity]; abel
    rw [e] at this
    exact this

private theorem aeval_mem_intermediate_field_stabilizer_translation (F : IntermediateField S.E K) {n : Type} (v : n → K) (boolean_component_weight : ∀ s, v s ∈ F)
    (p : MvPolynomial n S.k) : aeval v p ∈ F := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C, IsScalarTower.algebraMap_apply S.k S.E K]; exact F.algebraMap_mem _
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (boolean_component_weight i)

private theorem adjoin_range_le_of_shifted {Q : S.G.pointed_stalk_hom K} {x ξ : Fin (S.r + 1) → K} (hx : Q.compatibility_condition_extension_data_boundedness x)
    (c : S.G.pointed_stalk_hom S.E) {b : Fin (S.r + 1)} (hξ : (Q - S.const K c).compatibility_condition_extension_data_boundedness ξ) (hb : ξ b = 1) :
    IntermediateField.adjoin S.E (Set.range ξ) ≤ IntermediateField.adjoin S.E (Set.range x) := by
  let F := IntermediateField.adjoin S.E (Set.range x)
  have hc := S.G.base_change_map_ideal_hom_spec S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) (pointed_stalk_hom.representative_satisfies_representative_relation c)
  obtain ⟨j, l, hjl⟩ := S.G.complete K Q (S.const K c) _ _ hx hc
  let w := fun m => aeval (Sum.elim x fun l => (IsScalarTower.toAlgHom S.k S.E K) (c.1.rep l)) (S.G.law j m)
  have hw : (Q - S.const K c).compatibility_condition_extension_data_boundedness w := S.G.sound K Q (S.const K c) _ _ hx hc j l hjl
  have h_aeval_eq_map : ∀ m, w m ∈ F := fun m => aeval_mem_intermediate_field_stabilizer_translation S F _ (by
    rintro (s | s)
    · exact IntermediateField.subset_adjoin _ _ ⟨s, rfl⟩
    · simpa using F.algebraMap_mem (c.1.rep s)) _
  obtain ⟨u, -, h_intro_84⟩ := hw.kernel_eq_image_pi_smul hξ
  have hu : u = (w b)⁻¹ := by
    have := congrFun h_intro_84 b
    simp only [hb, Pi.smul_apply, smul_eq_mul] at this
    exact eq_inv_of_mul_eq_one_left this.symm
  rw [IntermediateField.adjoin_le_iff]
  rintro _ ⟨m, rfl⟩
  rw [h_intro_84, Pi.smul_apply, smul_eq_mul, hu]
  exact mul_mem (inv_mem (h_aeval_eq_map b)) (h_aeval_eq_map m)

theorem mem_iff_shift (P : S.G.pointed_stalk_hom K) (b : S.G.pointed_stalk_hom S.E) :
    b ∈ S.stabilizer_subgroup_transcendence_setup P ↔ ∀ p ∈ S.frobenius_twisted_vector P, p + b ∈ S.frobenius_twisted_vector P := by
  change b +ᵥ S.frobenius_twisted_vector P = S.frobenius_twisted_vector P ↔ _
  constructor
  · intro hb p hp
    rw [← hb, add_comm]
    exact Set.vadd_mem_vadd_set hp
  · intro h
    have hsub : b +ᵥ S.frobenius_twisted_vector P ⊆ S.frobenius_twisted_vector P := by
      rintro _ ⟨p, hp, rfl⟩
      change b + p ∈ S.frobenius_twisted_vector P
      rw [add_comm]
      exact h p hp
    have h1 : P.structure_equivalence_under_substitution S.E (P + S.const K b) := by
      rw [← specialization_equivalence.equivalence_iff]
      intro q e hq h_homogeneous_in_set
      refine (specialization_equivalence.equivalence_iff S (P + S.const K b) (P + S.const K b)).2 (fun q e hq h0 => h0) q e hq
        fun p hp => h_homogeneous_in_set p (hsub ?_)
      rwa [← add_const_2]
    obtain ⟨index_three, ξ, x, h_boundedness_2, hpx, h_complex_lift, hxc, -⟩ := h1.elim_2 S.homogeneous
    have hle := adjoin_range_le_of_shifted S hpx b (by rw [add_sub_cancel_right]; exact h_boundedness_2) h_complex_lift.2.1
    have h2 : (P + S.const K b).structure_equivalence_under_substitution S.E P := h1.eq_of_specialization_with_trdeg_bound h_boundedness_2 hpx h_complex_lift.2.1 hxc.2.1
      (trdeg_le_of_injective (IntermediateField.inclusion hle) (IntermediateField.inclusion_injective hle))
    refine Set.Subset.antisymm hsub fun p hp => ?_
    rw [← add_const_2]
    exact h2.trans hp

theorem is_denominator.exists_aut_translating {P : S.G.pointed_stalk_hom K} (h : S.is_denominator P) :
    ∃ τ : Multiplicative (S.stabilizer_subgroup_transcendence_setup P) →* (K ≃ₐ[S.E] K), ∀ b : S.stabilizer_subgroup_transcendence_setup P,
      S.G.map S.homogeneous ((τ (.ofAdd b) : K →ₐ[S.E] K).restrictScalars S.k) P = P + S.const K b := by
  have homogeneous_submodule_as_span : ∀ b : S.stabilizer_subgroup_transcendence_setup P, P.structure_equivalence_under_substitution S.E (P + S.const K b) ∧ (P + S.const K b).structure_equivalence_under_substitution S.E P := by
    intro b
    have hl : S.frobenius_twisted_vector (P + S.const K b) = S.frobenius_twisted_vector P := by
      rw [add_const_2]
      exact AddAction.mem_stabilizer_iff.1 b.2
    refine ⟨?_, ?_⟩
    · rw [← specialization_equivalence.equivalence_iff, ← hl, specialization_equivalence.equivalence_iff]
      exact fun q e hq h0 => h0
    · rw [← specialization_equivalence.equivalence_iff, hl, specialization_equivalence.equivalence_iff]
      exact fun q e hq h0 => h0
  choose F hF using fun b => specialization_equivalence.is_denominator.algebra_adjoin_extension S h (homogeneous_submodule_as_span b).1 (homogeneous_submodule_as_span b).2
  have hcomp : ∀ b c, (F b).comp (F c) = F (b + c) := fun b c => specialization_equivalence.is_denominator.alg_hom_eq_of_X_and_C_agree S h (by
    have e : ((F b).comp (F c)).restrictScalars S.k = ((F b).restrictScalars S.k).comp ((F c).restrictScalars S.k) :=
      rfl
    rw [e, ← S.G.sub_map_map, hF c, map_add, hF b, const_fixed_by_equiv, hF (b + c), AddSubgroup.coe_add, map_add, add_assoc])
  have house_zero_eq_zero_house_function_and_theta_polynomials : F 0 = AlgHom.id S.E K := specialization_equivalence.is_denominator.alg_hom_eq_of_X_and_C_agree S h (by
    rw [hF 0, map_id_restrict_scalars, AddSubgroup.coe_zero, map_zero, add_zero])
  let e : S.stabilizer_subgroup_transcendence_setup P → (K ≃ₐ[S.E] K) := fun b => AlgEquiv.ofAlgHom (F b) (F (-b))
    (by rw [hcomp, add_neg_cancel, house_zero_eq_zero_house_function_and_theta_polynomials]) (by rw [hcomp, neg_add_cancel, house_zero_eq_zero_house_function_and_theta_polynomials])
  refine ⟨{ toFun := fun b => e b.toAdd, map_one' := ?_, map_mul' := ?_ }, fun b => hF b⟩
  · ext x
    show F 0 x = x
    rw [house_zero_eq_zero_house_function_and_theta_polynomials]
    rfl
  · intro b c
    ext x
    show F (b.toAdd + c.toAdd) x = F b.toAdd (F c.toAdd x)
    rw [← hcomp]
    rfl

end valuation_height_bounds_4.derivation_height_main.number_field_setup.stabilizer_translation
