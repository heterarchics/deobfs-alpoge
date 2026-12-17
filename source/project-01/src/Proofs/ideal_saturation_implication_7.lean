import Proofs.ideal_saturation_main_2
import Proofs.homogeneous_degree_lifting

set_option autoImplicit false
namespace ideal_saturation_main_theorems
open MvPolynomial derivation_frame_existence

theorem main_implication_chain_ideal_saturation_main_theorems_4 : derivation_frame_existence.subst_operational_identities → saturation_axioms → graded_system_axioms → field_extension_ideal_axioms → gl_action_axioms → gl_action_preserves_val_axioms → gl_action_preserves_conditions → property_field_invariance := by
  intro pointwise_subset_of_family_eq multi_index_sub_add_single gb fb mv relation_compose sum_is_type_fn N n d a b K J _ _ G ⟨fg_implies_finite_span, bound_span, lin, top⟩
  refine ⟨fun L _ φ => ?_, fun G' g e => ?_⟩
  · let _ := φ.toAlgebra
    obtain ⟨e1, -, -, bounded_rational_projection_from_linear_map⟩ := (gb N K J G).2.2.2 L φ
    have e2 : saturation_2 (gen (span_2 φ G)) = (saturation_2 (gen G)).map (map (algebraMap K L)) := (congrArg saturation_2 e1).trans (fb N K L (gen G)).2.1
    have pair_three_eq_not := (fb N K L (saturation_2 (gen G))).2.2
    refine ⟨bounded_rational_projection_from_linear_map n d a b fg_implies_finite_span, ?_, ?_, ?_⟩
    · rw [e1]
      exact ((multi_index_sub_add_single N K (gen G)).2.2.2.2.2.2 L φ).2.2.2.1 bound_span
    · rw [e2]
      exact homogeneous_polynomial_lifting.linear_form_shift pair_three_eq_not lin
    · rw [e2]
      exact homogeneous_polynomial_lifting.card_product_bound_T pair_three_eq_not top
  · obtain ⟨-, -, -, galois_division_valuation, transfer_integral_closure, -, -, chart_existence, -⟩ := mv N K (gen G) g
    obtain ⟨-, rho_inv_mul_eq_one, -, -, -, -, -, -, pair_descent⟩ := mv N K (saturation_2 (gen G)) g
    have e1 : gen G' = move g (gen G) := by
      rw [← transfer_integral_closure J G]
      exact (Submodule.span_span_of_tower K (exponential_map_posdef N K) _).symm.trans
        ((congrArg (fun S : Submodule K (exponential_map_posdef N K) => Submodule.span (exponential_map_posdef N K) (S : Set (exponential_map_posdef N K))) e).trans (Submodule.span_span_of_tower K (exponential_map_posdef N K) _))
    have h : ∀ j, (G' j).IsHomogeneous d := fun j => by
      have l : Submodule.span K (Set.range fun j => subst g.val (G j)) ≤ homogeneousSubmodule (Fin N) K d :=
        Submodule.span_le.2 (Set.range_subset_iff.2 fun j => (pointwise_subset_of_family_eq N K (G j)).2.2.1 g.val d (fg_implies_finite_span.1 j))
      exact l (e.le (Submodule.subset_span ⟨j, rfl⟩))
    obtain ⟨e₀, γ, c⟩ := fg_implies_finite_span.2.2
    obtain ⟨e', γ', c', -⟩ := (relation_compose N n a b K (gen G) g).1 e₀ γ c
    refine ⟨⟨h, (sum_is_type_fn N _ K J J G G' g e1).2 fg_implies_finite_span.2.1, e', γ', ?_⟩, ?_, ?_, ?_⟩
    · rw [e1]
      exact c'
    · rw [e1]
      exact chart_existence bound_span
    · rw [e1, galois_division_valuation]
      exact pair_descent (multi_index_sub_add_single N K (gen G)).2.1 lin
    · rw [e1, galois_division_valuation, e]
      intro f m q
      have e2 : subst g.val (subst (g⁻¹).val f) = f := by rw [(pointwise_subset_of_family_eq N K f).2.1, Units.inv_mul, (pointwise_subset_of_family_eq N K f).1]
      have r := top _ ((rho_inv_mul_eq_one _).1 (e2.symm ▸ m)) ((pointwise_subset_of_family_eq N K f).2.2.1 (g⁻¹).val d q)
      have s := Submodule.mem_map_of_mem (f := (aeval (fun i => ∑ j, C (g.val i j) * X j) : exponential_map_posdef N K →ₐ[K] exponential_map_posdef N K).toLinearMap) r
      rw [Submodule.map_span, ← Set.range_comp] at s
      rw [← e2]
      exact s

end ideal_saturation_main_theorems
