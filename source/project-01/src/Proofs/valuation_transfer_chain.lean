import Proofs.valuation_hypotheses_bundle
import Proofs.jacobian_adjoin_valuation
import Proofs.wronskian_transcendence_2
import Proofs.transcendence_basis_fraction_ring
set_option autoImplicit false

open MvPolynomial derivation_frame_existence bounded_height_framework_2 bounded_height_framework_2.main_multivariable_approximation

namespace ideal_saturation_main_theorems.B

theorem main_implication_chain_ambient_hypotheses_valuation_transfer : cone_bound_implication_chain.existence_smooth_transcendence_witness → derivation_frame_existence.derivation_axioms → finite_adjoin_valuation_covering := by
  intro lm fourier_transform_sum_a_identity k E _ _ _ _ T t prod_type_decidable
  have fg : (⊤ : IntermediateField k E).FG := prod_type_decidable ▸ IntermediateField.fg_adjoin_of_finite t
  obtain ⟨p, τ, tb⟩ := ideal_saturation_main_theorems.fraction_ring_transcendence_basis.integrality_gluing fg
  obtain ⟨M, x, x0, bounded_nat_quantifier_transfer, product_over_columns_group_permutation_cost_bounds, real_part, summed_defect_commutator_unprimed⟩ := algebraic_closure_coefficient_map.sup_exponential_weight t prod_type_decidable
  obtain ⟨δ, hδ⟩ := (fourier_transform_sum_a_identity k E).2.1 p τ tb.1
  obtain ⟨Y, h⟩ := lm k E ⟨M, x, x0, bounded_nat_quantifier_transfer, product_over_columns_group_permutation_cost_bounds⟩ p 1 1 (fun _ => X 0) ⟨τ, tb⟩ (fun _ => isHomogeneous_X _ _) ⟨0, (aeval_X x 0).trans_ne (bounded_nat_quantifier_transfer 0)⟩
  choose b₀ le h using fun b => (h b).2
  have m : ∀ b i, x i / x (b₀ b) ∈ Y.fin2_decompose b := fun b i => le b (Algebra.subset_adjoin ⟨i, rfl⟩)
  have w : ∀ b, (x 0 / x (b₀ b))⁻¹ = x (b₀ b) := fun b => by rw [x0, one_div, inv_inv]
  choose S s embed_real_vector using fun b => zeta_theta_valuation_subring.n_lt_T_bound (A := Y.fin2_decompose b) (P := fun σ => algebraic_closure_coefficient_map.universal_polynomial δ (fun i => Y.x i / Y.x b) (Y.fin2_decompose b) σ) fun q u => by
    obtain ⟨z, a, l, term_one_x, total_scale, -⟩ := h b q u
    exact algebraic_closure_coefficient_map.of_target (γ := fun i => Y.x i / Y.x b) (A := Y.fin2_decompose b) (fun l => Algebra.subset_adjoin (Set.mem_range_self l)) (zeta_theta_valuation_subring.power_product_in Y.adjoin_eq_top_2 Y.x_zero (Y.x_ne b)) hδ q (fun i => (term_one_x i).1) total_scale
  choose z D d1 d2 d3 using fun ν : Σ b, S b => (s ν.1 ν.2.1 ν.2.2).2
  obtain ⟨q, ⟨e⟩⟩ := Finite.exists_equiv_fin (Σ b, S b)
  obtain ⟨B, hB⟩ : ∃ B : (Σ b, S b) → Subalgebra k E, ∀ ν, B ν = Algebra.adjoin k (Set.range (fun i => Y.x i / Y.x ν.1) ∪ {((ν.2.1 : Y.fin2_decompose ν.1) : E)⁻¹, (x 0 / x (b₀ ν.1))⁻¹}) :=
    ⟨_, fun _ => rfl⟩
  refine ⟨q, p, fun ν => B (e.symm ν), fun ν => z (e.symm ν), fun ν => D (e.symm ν), fun ν => ?_, fun O o distance_struct => ?_⟩
  · beta_reduce
    generalize e.symm ν = ν
    obtain ⟨r1, r2, real_inequality_convexity, zmod4_eval_ring_hom⟩ := algebraic_closure_coefficient_map.ring (γ := fun i => Y.x i / Y.x ν.1) (A := Y.fin2_decompose ν.1) rfl (s ν.1 ν.2.1 ν.2.2).1 ν.2.1.2 (m ν.1 0) (hB ν)
    refine ⟨Subalgebra.fg_def.2 ⟨_, (Set.finite_range _).union (Set.toFinite _), (hB ν).symm⟩, fun a u => ?_, ⟨fg, derivation_wronskian_transcendence.integrality_gluing (fourier_transform_sum_a_identity k E).1 δ τ _ tb hδ (d1 ν), d2 ν⟩,
      fun i => ⟨real_inequality_convexity _ (d3 ν i).1, real_inequality_convexity _ (d3 ν i).2.1, zmod4_eval_ring_hom _ (d3 ν i).2.2⟩⟩
    rcases eq_or_ne a 0 with rfl | n
    · exact zero_mem _
    · obtain ⟨i, rfl⟩ := real_part a u n
      rw [w] at r2
      have := mul_mem (r1 (m ν.1 i)) r2
      rwa [div_mul_cancel₀ (x i) (bounded_nat_quantifier_transfer (b₀ ν.1))] at this
  · obtain ⟨b, c⟩ := zeta_theta_valuation_subring.adjoin_contained_in_valuation_subring Y.x_ne O o
    obtain ⟨σ, u, v⟩ := embed_real_vector b O c
    refine ⟨e ⟨b, σ, u⟩, ?_⟩
    beta_reduce
    rw [e.symm_apply_apply, hB]
    refine fun a => algebraic_closure_coefficient_map.sub_2 O o ?_ a
    rintro a (t | rfl | rfl)
    · exact c a (Algebra.subset_adjoin t)
    · exact (O.valuation_le_one_iff _).1 (by rw [map_inv₀, v, inv_one])
    · rw [w]
      exact (summed_defect_commutator_unprimed (b₀ b)).elim (fun g => g.symm ▸ O.one_mem) fun g => distance_struct g

end ideal_saturation_main_theorems.B
