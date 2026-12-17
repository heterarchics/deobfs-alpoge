import Proofs.tensor_norm_box_property
import Proofs.tensor_box_submodule_filtration

namespace bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence

open Module TensorProduct
open scoped NNReal Classical

theorem implication_chain_prop_a : prop_imp_chain_a_lattice_reduction_valuation_main_results := by
  intro hC hK k F _ _ _ _ X hg Q
  have hfac : ∀ s, Q.ι s = Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k Q.Φ Q.G) Q.j
      (LinearMap.rTensor F Q.i.toLinearMap s) := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul u q => simp [extension_frame_data.iota_tmul_eq]
    | add s t hs ht => rw [map_add, map_add, map_add, hs, ht]
  have h_injective_10 : Function.Injective Q.i.toLinearMap := Q.i.toRingHom.injective
  have monic_root_height_bound := Module.Flat.rTensor_preserves_injective_linearMap (M := F) Q.i.toLinearMap h_injective_10
  have hinj : Function.Injective Q.ι := fun s t h => monic_root_height_bound (Q.inj (by rw [← hfac, ← hfac]; exact h))
  have h_j_lt_bound : ∀ n : ℤ, ∀ q ∈ X.R n 0, Q.j q ∈ Q.Y.R n 0 := by
    intro n q hq
    have hq' : q ∈ bounded_element_submodule k (n • X.K + 0) := hq
    have h1 := (hC.valuation_ring_membership k F _ _).1 hq'
    show Q.j q ∈ bounded_element_submodule Q.Φ (n • Q.Y.K + 0)
    refine (hC.valuation_ring_membership Q.Φ Q.G _ _).2 fun P' => ?_
    rcases Q.nonempty_extension_existence_valuation_ideal_multiplicative_properties P' with ⟨P, hP⟩ | row_op_closed
    · have hKP := ((hK k F X hg Q).1 P' P hP).1
      have := h1 P
      simp only [Finsupp.smul_apply, add_zero,
        smul_eq_mul, hKP] at this ⊢
      by_cases zero_character_bounded_denominator : q = 0
      · left; rw [zero_character_bounded_denominator, map_zero]
      · right
        rw [hP q]
        exact this.resolve_left zero_character_bounded_denominator
    · have hK0 := ((hK k F X hg Q).2 P' row_op_closed).1
      simp only [Finsupp.smul_apply, add_zero,
        smul_eq_mul, hK0, mul_zero, neg_zero]
      exact row_op_closed q
  refine ⟨hinj, fun n s hs => ?_, fun n hn => ?_⟩
  · refine box_submodule_induction (p := fun s => Q.ι s ∈ Q.Y.R n 0) (fun u _ q hq => ?_) (fun s t h1 h2 => ?_) hs
    · rw [extension_frame_data.iota_tmul_eq, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (h_j_lt_bound n q hq)
    · rw [map_add]
      exact Submodule.add_mem _ h1 h2
  · have hW : FiniteDimensional k (X.R n 0) := hC.h_finite_dim_7 k F _
    set exponent_bound_approximation_framework := Module.finBasis k (X.R n 0) with h_presheaf_map_2
    set v : Fin (finrank k (X.R n 0)) → F := fun l => (exponent_bound_approximation_framework l : F) with v_def_3
    have frame_derivative_formula : LinearIndependent k v := exponent_bound_approximation_framework.linearIndependent.map' (X.R n 0).subtype (Submodule.ker_subtype _)
    have hind : LinearIndependent Q.Φ (fun l => Q.j (v l)) := by
      rw [Fintype.linearIndependent_iff]
      intro g h_cond l
      have h1 := Module.Flat.linearIndependent_one_tmul (S := Q.Φ) frame_derivative_formula
      rw [Fintype.linearIndependent_iff] at h1
      refine h1 g ?_ l
      apply Q.inj
      rw [map_zero, ← h_cond, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, Algebra.TensorProduct.productMap_apply_tmul,
        IsScalarTower.coe_toAlgHom', Algebra.smul_def]
    have h_deformation : Submodule.span Q.Φ (Q.j '' X.R n 0) = Submodule.span Q.Φ (Set.range fun l => Q.j (v l)) := by
      refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
      · rintro _ ⟨q, hq, rfl⟩
        have e1 := congrArg Subtype.val (exponent_bound_approximation_framework.sum_repr ⟨q, hq⟩)
        simp only [Submodule.coe_sum, Submodule.coe_smul] at e1
        rw [← e1, map_sum]
        refine Submodule.sum_mem _ fun l _ => ?_
        rw [map_smul]
        exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
      · rintro _ ⟨l, rfl⟩
        exact ⟨v l, (exponent_bound_approximation_framework l).2, rfl⟩
    have hfr : finrank Q.Φ (Submodule.span Q.Φ (Set.range fun l => Q.j (v l))) = finrank k (X.R n 0) := by
      rw [finrank_span_eq_card hind, Fintype.card_fin]
    have hle : Submodule.span Q.Φ (Q.j '' X.R n 0) ≤ Q.Y.R n 0 :=
      Submodule.span_le.2 (by rintro _ ⟨q, hq, rfl⟩; exact h_j_lt_bound n q hq)
    have finite_set_x : FiniteDimensional Q.Φ (Q.Y.R n 0) := hC.h_finite_dim_7 Q.Φ Q.G _
    have h_cond : (2 : ℤ) ≤ genus_2 k F := by exact_mod_cast hg
    have hnz : (2 : ℤ) ≤ n := hn
    have d1 : (n • Q.Y.K + 0).degree_2 = n * (2 * genus_2 k F - 2) := by
      rw [add_zero, degree_smul, hC.rank_formula_3 Q.Φ Q.G Q.Y, Q.v_rank_eq_g]
    have d2 : (n • X.K + 0).degree_2 = n * (2 * genus_2 k F - 2) := by
      rw [add_zero, degree_smul, hC.rank_formula_3 k F X]
    have h1 : (finrank Q.Φ (Q.Y.R n 0) : ℤ) = n * (2 * genus_2 k F - 2) + 1 - genus_2 k F := by
      have := hC.finrank_degree Q.Φ Q.G (n • Q.Y.K + 0) (by rw [d1, Q.v_rank_eq_g]; nlinarith)
      rw [d1, Q.v_rank_eq_g] at this
      exact this
    have h2 : (finrank k (X.R n 0) : ℤ) = n * (2 * genus_2 k F - 2) + 1 - genus_2 k F := by
      have := hC.finrank_degree k F (n • X.K + 0) (by rw [d2]; nlinarith)
      rw [d2] at this
      exact this
    refine (Submodule.eq_of_le_of_finrank_le hle ?_).symm
    rw [h_deformation, hfr]
    have : (finrank Q.Φ (Q.Y.R n 0) : ℤ) = finrank k (X.R n 0) := by rw [h1, h2]
    exact_mod_cast this.le

end bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence
