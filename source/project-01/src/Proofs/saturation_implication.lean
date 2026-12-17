import Proofs.ideal_saturation_main_2
import Proofs.partial_derivative_ideal

set_option autoImplicit false
open MvPolynomial
namespace ideal_saturation_main_theorems

theorem five_hypothesis_implication_to_saturation_result : saturation_axioms → graded_system_axioms → field_extension_ideal_axioms → cramer_rule_determinant → combinatorial_structure_probabilistic_independence_bounds_2 → is_denominator := by
  intro pointwise_subset_of_family_eq gb fb cr derivation_ideal_power N c k J _ _ _ G rk extended_model L _ φ x on
  classical
  obtain ⟨ι, κ, hΔ⟩ := rk L φ x on
  haveI : CharZero L := charZero_of_injective_ringHom φ.injective
  obtain ⟨box_power, box_scalar_multiple, -⟩ := (gb N k J G).2.2.2 L φ
  have card_le_two_pow_threshold := ((gb N k (Fin c) (G ∘ ι)).2.2.2 L φ).1
  obtain ⟨s1, s2, -, main_theorem_chain_3_main_implication_chains, -⟩ := pointwise_subset_of_family_eq N L (gen (span_2 φ G))
  obtain ⟨-, -, -, -, -, -, e7_weight_finset⟩ := pointwise_subset_of_family_eq N k (gen G)
  have d : eval x (det_update_col_def (span_2 φ (G ∘ ι)) id κ) ≠ 0 := by
    rw [show det_update_col_def (span_2 φ (G ∘ ι)) id κ = det_update_col_def (span_2 φ G) ι κ from rfl, box_scalar_multiple, eval_map]
    exact hΔ
  have one_le_I1 : is_pull_family (gen (span_2 φ G)) (RingHom.id L) x := by
    rw [box_power]
    exact ((e7_weight_finset L φ).2.1 L (RingHom.id L) x).1.2 (by rwa [RingHom.id_comp])
  have h_valid_index : ∀ f ∈ saturation_2 (gen (span_2 φ G)), eval x f = 0 := fun f hf =>
    (eval₂_id f).symm.trans (((main_theorem_chain_3_main_implication_chains L (RingHom.id L) x).1.2 one_le_I1).2 f hf)
  have mem : ∀ l, span_2 φ G l ∈ saturation_2 (gen (span_2 φ G)) := fun l => s1 (Ideal.subset_span ⟨l, rfl⟩)
  have hW : ∀ j, ∀ f ∈ saturation_2 (gen (span_2 φ G)), ∑ i, pderiv i f * extended_jacobian_entry (span_2 φ (G ∘ ι)) κ j (X i) ∈ saturation_2 (gen (span_2 φ G)) := fun j => by
    have a : ∀ f ∈ gen (span_2 φ G), ∑ i, pderiv i f * extended_jacobian_entry (span_2 φ (G ∘ ι)) κ j (X i) ∈ saturation_2 (gen (span_2 φ G)) := fun f hf => by
      refine Submodule.span_induction
        (p := fun f _ => ∑ i, pderiv i f * extended_jacobian_entry (span_2 φ (G ∘ ι)) κ j (X i) ∈ saturation_2 (gen (span_2 φ G))) ?_ (by simp)
        (fun a b _ _ ha hb => ?_) (fun a b hb h => ?_) hf
      · rintro _ ⟨l, rfl⟩
        have e : extended_jacobian_entry (span_2 φ (G ∘ ι)) κ j (span_2 φ G l) =
            det_update_col_def (span_2 φ G) (Fin.cons l ι : Fin (c + 1) → J) (Fin.cons j κ : Fin (c + 1) → Fin N) :=
          congrArg Matrix.det (Matrix.ext fun a b => Fin.cases rfl (fun _ => rfl) a)
        rw [← (cr N c L _ κ j).1, e, box_scalar_multiple, box_power]
        exact (e7_weight_finset L φ).1 (Ideal.mem_map_of_mem _ (extended_model _ _))
      · simp only [map_add, add_mul, Finset.sum_add_distrib]
        exact Ideal.add_mem _ ha hb
      · rw [smul_eq_mul, partial_derivative_ideal_lemmas.product_rule_derivative]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h) (Ideal.mul_mem_right _ _ (s1 hb))
    intro f hf
    refine s2.le (show truncation_cone_approximation (saturation_2 (gen (span_2 φ G))) _ from fun l => ?_)
    obtain ⟨e, he⟩ := (show truncation_cone_approximation _ f from hf) l
    have := a _ he
    rw [partial_derivative_ideal_lemmas.product_rule_derivative] at this
    exact ⟨e, (Ideal.add_mem_iff_left _ (Ideal.mul_mem_right _ _ hf)).1 this⟩
  obtain ⟨aeval_ring_hom_transcendence_composite_result, j_cusp_form_discriminant_decay⟩ := derivation_ideal_power N c L (span_2 φ (G ∘ ι)) κ x (fun i => h_valid_index _ (mem (ι i))) d
  have le : gen (span_2 φ (G ∘ ι)) ≤ saturation_2 (gen (span_2 φ G)) := Ideal.span_le.2 (by
    rintro _ ⟨i, rfl⟩
    exact mem (ι i))
  have kronecker_2 : ∀ l, ∃ h, eval x h ≠ 0 ∧ h * span_2 φ G l ∈ gen (span_2 φ (G ∘ ι)) := fun l => j_cusp_form_discriminant_decay _ _ fun r => by
    obtain ⟨q, field_extension_valuation_closure, existence_of_t_and_pi⟩ := aeval_ring_hom_transcendence_composite_result (span_2 φ G l) r
    have := partial_derivative_ideal_lemmas.index_type_constructor κ x _ d (fun j i => extended_jacobian_entry (span_2 φ (G ∘ ι)) κ j (X i)) (fun j => (cr N c L _ κ j).2.2.1) _ h_valid_index hW r q field_extension_valuation_closure
      ((Submodule.sub_mem_iff_right _ (Ideal.mem_sup_left (mem l))).1 (sup_le_sup_right le _ existence_of_t_and_pi))
    rwa [this, map_zero, sub_zero] at existence_of_t_and_pi
  choose h h1 h2 using kronecker_2
  letI := φ.toAlgebra
  have eval_composed_with_w_nonzero := fun π => (fb N k L (gen (G ∘ ι))).2.2 Unit J (fun j _ => G j) (fun _ => ∏ l, h l) π fun j => by
    rw [Fintype.sum_unique]
    show span_2 φ G j * ∏ l, h l ∈ (gen (G ∘ ι)).map (map φ)
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), mul_comm, mul_assoc]
    exact card_le_two_pow_threshold.le (Ideal.mul_mem_left _ _ (h2 j))
  choose g g1 g2 using eval_composed_with_w_nonzero
  obtain ⟨π, hπ⟩ := partial_derivative_ideal_lemmas.alg_indep_elim x (∏ l, h l) (by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun l _ => h1 l) (fun π => g π ()) fun π => g1 π ()
  refine ⟨ι, κ, g π (), fun j => ?_, ?_⟩
  · have := g2 π j
    rwa [Fintype.sum_unique, mul_comm] at this
  · rw [eval₂_mul]
    exact mul_ne_zero hπ hΔ

end ideal_saturation_main_theorems
