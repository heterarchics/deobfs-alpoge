import Proofs.valuation_approximation_hierarchy
import Proofs.valuation_ring_extension_4

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy
open valuation_derivation_degree.V IsLocalRing
open scoped Classical

namespace valuation_degree_bound_2

theorem valuation_degree_bound {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] [transcendence_cone_data K L] {W : ValuationSubring K}
    {f z : L} (total_coeff_degree : ∀ c : tangent_data W f, c.D.degree = ∑ᶠ V ∈ relevant_valuations_set W f, (c.E V).degree) (b : tower_solution L W)
    (on : b.1 ∈ relevant_valuations_set W f) (only : ∀ b' : tower_solution L W, b'.1 ∈ relevant_valuations_set W f → b'.center_subring f = b.center_subring f → b' = b)
    {D : valuation_finsupp_type K L} (hz : z ∈ bounded_element_submodule D) (v1 : b.1.V.valuation z = 1)
    (hD : ∀ P, center_subring W f (core_K_indexed W P) = b.center_subring f → D P = 0) : b.2.to_fin_conversion (b.1.subgroup_map z) ≤ D.degree := by
  have z0 : z ≠ 0 := fun e => by simp [e] at v1
  let c : tangent_data W f :=
    { t := fun O => if O = b.center_subring f then z⁻¹ else 1
      D := (monomial_weight K z).filter fun P => center_subring W f (core_K_indexed W P) = b.center_subring f
      E := Pi.single b.1 (Finsupp.single b.2 (b.2.to_fin_conversion (b.1.subgroup_map z)))
      unit := fun b' h_valid_index => by
        split_ifs with e
        · rw [only b' h_valid_index e, map_inv₀, v1, inv_one]
        · exact map_one _
      lifted_polynomial := fun P => by
        rw [Finsupp.filter_apply, valuation_of_element]
        split_ifs <;> simp [place_type_measure_minkowski_constructions.to_fin_conversion]
      closed := fun b' h_valid_index => by
        split_ifs with e
        · rw [only b' h_valid_index e, Pi.single_eq_same, Finsupp.single_eq_same, b.1.red_inv_val_eq_one v1]
          simp [place_type_measure_minkowski_constructions.to_fin_conversion]
        · rw [lifted_valuation.red_one_eq_one, show b'.2.to_fin_conversion 1 = 0 by simp [place_type_measure_minkowski_constructions.to_fin_conversion], neg_zero]
          obtain ⟨V, P⟩ := b
          obtain ⟨V', P'⟩ := b'
          by_cases s : V' = V
          · subst s
            rw [Pi.single_eq_same]
            exact Finsupp.single_eq_of_ne fun e' : P' = P => e (by rw [e'])
          · rw [Pi.single_eq_of_ne s]
            rfl }
  have sigma_embedding_s_component : ∀ P, c.D P = if center_subring W f (core_K_indexed W P) = b.center_subring f then P.to_fin_conversion z else 0 := fun P => by
    rw [← valuation_of_element]; rfl
  have c1 : c.E b.1 = Finsupp.single b.2 (b.2.to_fin_conversion (b.1.subgroup_map z)) := by simp only [c, Pi.single_eq_same]
  have c0 : ∀ V ≠ b.1, c.E V = 0 := fun V ne => Pi.single_eq_of_ne ne _
  have deg : c.D.degree = b.2.to_fin_conversion (b.1.subgroup_map z) := by
    rw [total_coeff_degree c, finsum_eq_single _ b.1 fun V ne => by simp [c0 V ne], c1]
    simp [on]
  have le : 0 ≤ D + monomial_weight K z - c.D := fun P => by
    have := (mem_bounded_iff_valuation_lower_bound z0).1 hz P
    rw [Finsupp.sub_apply, Finsupp.add_apply, valuation_of_element, sigma_embedding_s_component, Finsupp.zero_apply]
    split_ifs with e
    · rw [hD P e]
      omega
    · omega
  have nn : 0 ≤ (D + monomial_weight K z - c.D).degree := Finset.sum_nonneg fun P _ => le P
  rw [map_sub, map_add, valuation_degree_zero, deg] at nn
  omega

end valuation_degree_bound_2

theorem main_implication_5 (h : prop_level_2) : valuation_approximation_hierarchy.bounded_depth_valuation_condition := fun K L _ _ _ _ _ _ W hW f m Q ν chain_from_atTop_convergence i _ _ hz v1 hD =>
  valuation_degree_bound_2.valuation_degree_bound (h.exact K L W hW f m Q ν).2.2.1 _ (ν.log_sum_in_factorization i) (h.valuation_data_axioms_2 K L W hW f m Q ν chain_from_atTop_convergence i).2.1 hz v1 hD

end bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy
