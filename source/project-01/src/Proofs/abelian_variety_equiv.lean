import Proofs.computability_transfer
import Proofs.krull_dim_soundness_conjecture
import Proofs.height_bound_witness
import Proofs.proper_group_scheme_pullback
import Proofs.solution_classification
import Proofs.integral_basis_approx
import Proofs.cover_equivalence

namespace abelian_variety_computability

open CategoryTheory NumberField Module matrix_quadratic_forms_2 solution_search_encoding
open abelian_variety_classification (complexity_bound_composition)

def main_conjunction_statement : Prop := evaluation_continuity_factorization ∧ ∀ e C, (elimination_height_bounds.determinant_height_bound_statement e C → theta_algebraicity_bound_property (combined_growth_bound_matrix_quadratic_forms e C) ∧
  computable_ideal_bound_exists_computable_ideal_enumeration (iterated_pair_second_component e C) ∧ noetherian_fiberwise_analysis (complexity_bound_composition e C) ∧ fiber_partition_property (fun T => finset_with_shifted_params T e C) Exists ∧
    fiber_partition_property (fun T δ => candidate_finset_from_functions T δ e C) ExistsUnique) ∧ (fiber_partition_property (fun T => finset_with_shifted_params T e C) fun _ => True) ∧
    (Computable e → Computable₂ C →
      Computable (combined_growth_bound_matrix_quadratic_forms e C) ∧ Computable₂ (iterated_pair_second_component e C) ∧ Computable₂ (complexity_bound_composition e C))

variable {K : intermediate_field_Q_abelian_variety_classification} {A : proper_integral_group_scheme K} {b m : ℕ}

abbrev proper_integral_group_scheme.alg_to_integral_structure {F : Type} [Field F] (A : proper_integral_group_scheme F) : abelian_variety_classification.proper_integral_group_scheme F :=
  ⟨A.toGrp, A.proper, A.integral⟩

abbrev integral_alg_to_alg (A : abelian_variety_classification.proper_integral_group_scheme K) : proper_integral_group_scheme K := ⟨A.toGrp, A.proper, A.integral⟩

theorem valuation_ring_char_property {o : Fin m → _} {Z} : A.cone_structure_probabilistic_independence_bounds o Z ↔ A.alg_to_integral_structure.cone_structure_probabilistic_independence_bounds o Z :=
  ⟨fun ⟨c, h⟩ => ⟨⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩, h⟩,
    fun ⟨c, h⟩ => ⟨⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩, h⟩⟩

variable [NumberField K]

theorem property_transfer_via_forget {w} : A.ramification_condition_ramification_uniformization w ↔ A.alg_to_integral_structure.ramification_condition_ramification_uniformization w :=
  (abelian_variety_classification.property_transfer_via_forget.trans (cover_equivalence_main_result K A.alg_to_integral_structure.forget_to_base_structure w)).symm

theorem ring_membership_equiv {δ} : A.cover_structure b δ ↔ A.alg_to_integral_structure.cover_structure b δ :=
  and_congr_right' (forall₂_congr fun _ _ => property_transfer_via_forget)

theorem feasible_set_def : evaluation_continuity_factorization := by
  obtain ⟨h₁, h₂⟩ := abelian_variety_classification.feasible_set_def
  refine ⟨fun K _ => ⟨⟨(h₁ K).1.1, (h₁ K).1.2.2⟩, fun A => ?_⟩, fun F _ A => abelian_variety_classification.topological_krull_dim_is_finite A.alg_to_integral_structure,
    fun g => ⟨(h₂ g).1, ?_, ?_, fun n n₀ => ?_⟩⟩
  · obtain ⟨-, a, b, c⟩ := (h₁ K).2 A.alg_to_integral_structure
    exact ⟨abelian_variety_classification.topological_krull_dim_equals A.alg_to_integral_structure, fun _ => property_transfer_via_forget, a.subset fun w => mt property_transfer_via_forget.2, b, fun B => ⟨fun m o Z h =>
      ⟨fun k => (c B.alg_to_integral_structure).1 m o Z (valuation_ring_char_property.1 h) (valuation_ring_char_property.1 k), fun ⟨f⟩ =>
        valuation_ring_char_property.2 (abelian_variety_classification.invariant_under_iso_abelian_variety_classification_2 (A := B.alg_to_integral_structure) (B := A.alg_to_integral_structure) f.symm (valuation_ring_char_property.1 h))⟩,
      fun b δ f k => ring_membership_equiv.2 ((c B.alg_to_integral_structure).2 b δ f (ring_membership_equiv.1 k))⟩⟩
  · obtain ⟨K, _, A, h⟩ := (h₂ g).2.1
    exact ⟨K, ‹_›, integral_alg_to_alg A, h⟩
  · obtain ⟨K, _, A, d, w, h⟩ := (h₂ g).2.2.1
    exact ⟨K, ‹_›, integral_alg_to_alg A, d, w, mt property_transfer_via_forget.1 h⟩
  · obtain ⟨K, _, A, h⟩ := (h₂ g).2.2.2 n n₀
    exact ⟨K, ‹_›, integral_alg_to_alg A, h⟩

theorem sound (e C) : fiber_partition_property (fun T => finset_with_shifted_params T e C) fun _ => True := fun K _ n β T δ b table δ₀ => by
  have e₁ : (fun v => (β.equivFun.symm v : algebraic_closure_Q_abelian_variety_classification)) = encode_2 β := funext fun v => by
    rw [encode_2, Basis.equivFun_symm_apply]
  have e₂ : encode_2 β (β.equivFun δ) = (δ : K) := by rw [← e₁]; simp only [LinearEquiv.symm_apply_apply]
  have h := integral_basis_approximation_holds e C K n β T table _ b (β.equivFun.map_ne_zero_iff.2 (RingOfIntegers.coe_ne_zero_iff.2 δ₀))
    (e₂ ▸ δ.isIntegral_coe.map K.val.toRingHom.toIntAlgHom)
  rw [e₂] at h
  rw [e₁]
  exact ⟨fun x hx => (h x hx).elim fun A k => ⟨integral_alg_to_alg (abelian_variety_classification.integral_closure_to_algebra A), ring_membership_equiv.2
    (abelian_variety_classification.ring_membership_equiv.2 k.1), valuation_ring_char_property.2 (abelian_variety_classification.cone_lift_structure.surj_membership_lift k.2)⟩, fun _ _ => trivial⟩

theorem formal_system_implies : main_conjunction_statement := by
  refine ⟨feasible_set_def, fun e C => ⟨fun h => ?_, sound e C, (abelian_variety_classification.formal_system_implies.2 e C).2⟩⟩
  obtain ⟨h₁, h₂, h₃, -⟩ := (abelian_variety_classification.formal_system_implies.2 e C).1 h
  refine ⟨fun K _ A S σ Λ k good => h₁ K A.alg_to_integral_structure S σ Λ k fun w hw => property_transfer_via_forget.1 (good w hw),
    fun g d F _ _ A => h₂ g d F A.alg_to_integral_structure, fun b n K _ d D => ?_, fun K _ n β T δ b t o => ?_,
    fun K _ n β T δ b t o => ?_⟩
  · obtain ⟨l, hl, k⟩ := h₃ b n K d D
    exact ⟨l.map integral_alg_to_alg, (l.length_map _).trans_le hl, fun A good =>
      (k A.alg_to_integral_structure (ring_membership_equiv.1 good)).elim fun B k => ⟨integral_alg_to_alg B, List.mem_map_of_mem k.1, k.2⟩⟩
  · obtain ⟨_, mem, -, q⟩ := abelian_variety_classification.witness_construction_under_height_bound h K n β T δ b t o
    obtain rfl := Part.mem_some_iff.1 mem
    exact ⟨(sound e C K n β T δ b t o).1,
      fun A good => ((q A.alg_to_integral_structure).1 (ring_membership_equiv.1 good)).imp fun _ => And.imp_right valuation_ring_char_property.2⟩
  · obtain ⟨p, q⟩ := abelian_variety_classification.epsilon_delta_construction main_approximation_conjecture_holds h K n β T δ b t o
    exact ⟨fun x hx => (p x hx).1.elim fun A k => ⟨integral_alg_to_alg A, ring_membership_equiv.2 ((p x hx).2 A k).1, valuation_ring_char_property.2 k⟩,
      fun A good => (existsUnique_congr fun _ => and_congr_right' valuation_ring_char_property).2 (q A.alg_to_integral_structure (ring_membership_equiv.1 good))⟩

end abelian_variety_computability
