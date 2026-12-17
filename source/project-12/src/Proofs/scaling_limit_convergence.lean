module

public import Proofs.pullback_limit_convergence
import Proofs.solution_extension_preservation

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.pullback_limit_convergence
open path_x

variable {ρ κ ρ' κ' : Type}

def scale_state (k : ℕ) (s : zeta_function_structure pair_index_type_entropy_decomposition_determinant ρ κ) : zeta_function_structure Nat_index_type ρ κ := ⟨s.v, fun i => (s.x i).pull k, s.β⟩

theorem scale_preserves_property_pullback_limit_convergence [DecidableEq ρ] {s : zeta_function_structure pair_index_type_entropy_decomposition_determinant ρ κ} (h : s.is_basis_x path_x.shift_admissible_point) (k : ℕ) :
    (scale_state k s).is_basis_x path_x.shift_admissible_point :=
  ⟨fun i => pull_preserves_cauchy_property (h.1 i) k, h.2⟩

theorem scale_commutes_with_composition (k : ℕ) (s : zeta_function_structure pair_index_type_entropy_decomposition_determinant ρ κ) (u : Matrix ρ κ' ℤ) (s' : zeta_function_structure pair_index_type_entropy_decomposition_determinant ρ' κ') :
    scale_state k (s.transport_object u s') = (scale_state k s).transport_object u (scale_state k s') := by
  simp only [zeta_function_structure.transport_object, scale_state, zeta_function_structure.mk.injEq, true_and, and_true]
  funext i
  cases i <;> rfl

variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {m : mass_distribution_structure_entropy_decomposition_determinant_3 Nat_index_type}
  {f : functional_on_states_type Nat_index_type} {f' : functional_on_states_type pair_index_type_entropy_decomposition_determinant}

theorem dist_bound_via_morphism (hf : is_upper_bound_valuation path_x.shift_admissible_point (integrated_step_function m.F) f) {v : Matrix ρ κ ℤ} (boolean_component_weight : has_standard_column_property v)
    {x x' : κ → path_x Nat_index_type} (hx : ∀ i, (x i).shift_admissible_point) (hx' : ∀ i, (x' i).shift_admissible_point) (β : κ → ℝ) :
    dist (f ⟨v, x, β⟩) (f ⟨v, x', β⟩) ≤ ∑ i, dist (m.F (x i)) (m.F (x' i)) := by
  have sup_icIci_family : ∀ {x x' : κ → path_x Nat_index_type}, (∀ i, (x i).shift_admissible_point) → (∀ i, (x' i).shift_admissible_point) →
      f ⟨v, x, β⟩ - f ⟨v, x', β⟩ ≤ ∑ i, dist (m.F (x i)) (m.F (x' i)) := fun hx hx' =>
    (hf.le_supr_of_le_singleton is_closed_entropy_decomposition_determinant_2 m.J_delta_satisfy ⟨v, _, β⟩ _ ⟨hx, boolean_component_weight⟩ hx').trans (Finset.sum_le_sum fun i _ =>
      m.rep.pairing_bound_from_hypothesis is_closed_entropy_decomposition_determinant_2 m.J_delta_satisfy (hx i) (hx' i))
  exact abs_sub_le_iff.2 ⟨sup_icIci_family hx hx', by simpa only [dist_comm] using sup_icIci_family hx' hx⟩

structure tendsto_limit_structure_pullback_limit_convergence (f : functional_on_states_type Nat_index_type) (f' : functional_on_states_type pair_index_type_entropy_decomposition_determinant) : Prop where
  tendsto : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : zeta_function_structure pair_index_type_entropy_decomposition_determinant ρ κ), s.is_basis_x path_x.shift_admissible_point →
    Tendsto (fun k => f (scale_state k s)) atTop (𝓝 (f' s))

def limit_under_scaling (f : functional_on_states_type Nat_index_type) : functional_on_states_type pair_index_type_entropy_decomposition_determinant := fun s => limUnder atTop fun k => f (scale_state k s)

theorem limit_exists_under_hypothesis (hf : is_upper_bound_valuation path_x.shift_admissible_point (integrated_step_function m.F) f) : tendsto_limit_structure_pullback_limit_convergence f (limit_under_scaling f) where
  tendsto s hs := by
    refine CauchySeq.tendsto_limUnder (cauchySeq_iff_tendsto_dist_atTop_0.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun p => dist_bound_via_morphism hf hs.2 (scale_preserves_property_pullback_limit_convergence hs p.1).1 (scale_preserves_property_pullback_limit_convergence hs p.2).1 s.β) ?_))
    simpa [scale_state] using tendsto_finsetSum Finset.univ fun i _ =>
      cauchySeq_iff_tendsto_dist_atTop_0.1 (m.functional_cauchy_sequence (hs.1 i))

theorem morphism_limit_convergence (m : mass_distribution_structure_entropy_decomposition_determinant_3 Nat_index_type) : tendsto_limit_structure_pullback_limit_convergence (integrated_step_function m.F) (integrated_step_function (limit_under_pullback m)) where
  tendsto s hs := by
    simp only [integral_equiv_reindex]
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun k => weighted_sum_lipschitz m.mass hs.2 _ _ s.β) ?_)
    simpa [scale_state] using tendsto_finsetSum Finset.univ fun i _ =>
      tendsto_iff_dist_tendsto_zero.1 (pullback_limit_converges m (hs.1 i))

namespace tendsto_limit_structure_pullback_limit_convergence
variable (lim : tendsto_limit_structure_pullback_limit_convergence f f')
include lim

theorem eq {s : zeta_function_structure pair_index_type_entropy_decomposition_determinant ρ κ} {s' : zeta_function_structure pair_index_type_entropy_decomposition_determinant ρ' κ'} (hs : s.is_basis_x path_x.shift_admissible_point) (hs' : s'.is_basis_x path_x.shift_admissible_point)
    (h : ∀ k, f (scale_state k s) = f (scale_state k s')) : f' s = f' s' :=
  tendsto_nhds_unique ((lim.tendsto s hs).congr h) (lim.tendsto s' hs')

theorem le {s : zeta_function_structure pair_index_type_entropy_decomposition_determinant ρ κ} {s' : zeta_function_structure pair_index_type_entropy_decomposition_determinant ρ' κ'} (hs : s.is_basis_x path_x.shift_admissible_point) (hs' : s'.is_basis_x path_x.shift_admissible_point)
    (h : ∀ k, f (scale_state k s) ≤ f (scale_state k s')) : f' s ≤ f' s' :=
  le_of_tendsto_of_tendsto' (lim.tendsto s hs) (lim.tendsto s' hs') h

theorem move (hf : is_upper_bound_valuation path_x.shift_admissible_point (integrated_step_function m.F) f) (s : zeta_function_structure pair_index_type_entropy_decomposition_determinant ρ κ) (g : Equiv.Perm (coordinate_function_space pair_index_type_entropy_decomposition_determinant))
    (hs : s.is_basis_x path_x.shift_admissible_point) (hg : is_renaming_perm g) : f' (s.map_tuples (path_x.move g)) = f' s := by
  obtain ⟨h, multi_poly_index_map, approx⟩ := exists_perm_approximation m hs.1 hg
  have valid : (s.map_tuples (path_x.move g)).is_basis_x path_x.shift_admissible_point := ⟨fun i => (approx i).chain, hs.2⟩
  refine tendsto_nhds_unique (((lim.tendsto _ valid).congr_dist (squeeze_zero (fun _ => dist_nonneg)
    (fun k => dist_bound_via_morphism hf hs.2 (scale_preserves_property_pullback_limit_convergence valid k).1
      (fun i => is_closed_entropy_decomposition_determinant_2.move (pull_preserves_cauchy_property (hs.1 i) k) (multi_poly_index_map k)) s.β) ?_)).congr
    fun k => hf.f_is_additive.move _ (h k) (scale_preserves_property_pullback_limit_convergence hs k) (multi_poly_index_map k)) (lim.tendsto s hs)
  simpa [scale_state, zeta_function_structure.map_tuples] using tendsto_finsetSum Finset.univ fun i _ =>
    (pullback_limit_converges m (approx i).chain).dist (approx i).tendsto

theorem f_is_additive (hf : is_upper_bound_valuation path_x.shift_admissible_point (integrated_step_function m.F) f) : entropy_admissibility path_x.shift_admissible_point f' where
  add s s' hs hs' := by
    refine tendsto_nhds_unique ((lim.tendsto _ (hs.derivation_finite_sum_bound hs')).congr fun k => ?_)
      ((lim.tendsto s hs).add (lim.tendsto s' hs'))
    rw [zeta_function_structure.derivation_finite_sum_bound, scale_commutes_with_composition]
    exact hf.f_is_additive.add _ _ (scale_preserves_property_pullback_limit_convergence hs k) (scale_preserves_property_pullback_limit_convergence hs' k)
  diag x β hx := tendsto_nhds_unique ((lim.tendsto _ (zeta_function_structure.satisfies_of_family hx β)).congr fun k =>
    hf.f_is_additive.diag _ β fun j => pull_preserves_cauchy_property (hx j) k) tendsto_const_nhds
  mono s s' p p' q hs hs' e e' boolean_component_weight hq := lim.le hs' hs fun k =>
    hf.f_is_additive.mono _ _ p p' q (scale_preserves_property_pullback_limit_convergence hs k) (scale_preserves_property_pullback_limit_convergence hs' k) e e' boolean_component_weight fun i i' hi =>
      ⟨congrArg (pull k) (hq i i' hi).1, (hq i i' hi).2⟩
  triangular_map s u s' hs hs' hb := lim.le (hs.derivation_finite_sum_bound hs') hb fun k => by
    have valid := scale_preserves_property_pullback_limit_convergence hb k
    rw [scale_commutes_with_composition] at valid
    rw [zeta_function_structure.derivation_finite_sum_bound, scale_commutes_with_composition, scale_commutes_with_composition]
    exact hf.f_is_additive.triangular_map _ u _ (scale_preserves_property_pullback_limit_convergence hs k) (scale_preserves_property_pullback_limit_convergence hs' k) valid
  move s g hs hg := lim.move hf s g hs hg
  context s I I' x' hs on hx' h_valid_index hd :=
    lim.eq ⟨fun i => is_closed_entropy_decomposition_determinant_2.add (hs.1 i) hx' (on i) h_valid_index hd, hs.2⟩ hs fun k => by
      simpa only [scale_state, zeta_function_structure.map_tuples, pull_additivity] using hf.f_is_additive.context _ _ _ _ (scale_preserves_property_pullback_limit_convergence hs k)
        (fun i => (pull_preserves_properties_admissible_path_inner_product k (hs.1 i) (on i)).2) (pull_preserves_cauchy_property hx' k) (pull_preserves_properties_admissible_path_inner_product k hx' h_valid_index).2 (pull_disjointness k hd k)
  raise s c hs := tendsto_nhds_unique
    ((lim.tendsto (s.replace_coefficients_basis_system_property_preservation fun i => s.β i + c) hs).congr fun k => hf.f_is_additive.raise _ c (scale_preserves_property_pullback_limit_convergence hs k))
    ((lim.tendsto s hs).add_const _)
end tendsto_limit_structure_pullback_limit_convergence

theorem delta_map_is_valid (m : mass_distribution_structure_entropy_decomposition_determinant_3 Nat_index_type) : entropy_method_data path_x.shift_admissible_point (integrated_step_function (limit_under_pullback m)) fun ℓ => limit_under_scaling (m.Δ ℓ) :=
  have lim := morphism_limit_convergence m
  have prime_convergence : ∀ ℓ : ℕ, ℓ.Prime → tendsto_limit_structure_pullback_limit_convergence (m.Δ ℓ) (limit_under_scaling (m.Δ ℓ)) :=
    fun _ hℓ => limit_exists_under_hypothesis (m.J_delta_satisfy.prime_power_valuation_bound hℓ)
  { f_is_additive := fun ℓ hℓ => (prime_convergence ℓ hℓ).f_is_additive (m.J_delta_satisfy.prime_power_valuation_bound hℓ)
    prime := fun ℓ hℓ _ _ _ _ _ _ _ i hs hs' => (prime_convergence ℓ hℓ).eq hs' hs fun k =>
      m.limit_of_primewise_limit.prime ℓ hℓ _ i (scale_preserves_property_pullback_limit_convergence hs k) (scale_preserves_property_pullback_limit_convergence hs' k)
    le := fun ℓ hℓ _ _ _ _ _ s hs => le_of_tendsto_of_tendsto' ((prime_convergence ℓ hℓ).tendsto s hs) (lim.tendsto s hs)
      fun k => m.limit_of_primewise_limit.le ℓ hℓ _ (scale_preserves_property_pullback_limit_convergence hs k)
    star := fun s hs P hP ε hε => by
      obtain ⟨sh, w, share, existence_of_encoding_with_bounds, total_cost_group_permutation_cost_bounds⟩ := limit_preserves_subgradient_bound_entropy_decomposition_determinant_2 atTop s.v s.β
        (fun k β => integrated_step_function m.F (scale_state k (s.replace_coefficients_basis_system_property_preservation β))) (fun β => integrated_step_function (limit_under_pullback m) (s.replace_coefficients_basis_system_property_preservation β))
        (fun k => ∑ ℓ ∈ P, Real.log ℓ * (integrated_step_function m.F (scale_state k s) - m.Δ ℓ (scale_state k s)))
        (∑ ℓ ∈ P, Real.log ℓ * (integrated_step_function (limit_under_pullback m) s - limit_under_scaling (m.Δ ℓ) s)) (fun β => lim.tendsto (s.replace_coefficients_basis_system_property_preservation β) hs)
        (tendsto_finsetSum _ fun ℓ hℓ => ((lim.tendsto s hs).sub ((prime_convergence ℓ (hP ℓ hℓ)).tendsto s hs)).const_mul _)
        (.of_forall fun k => m.limit_of_primewise_limit.star _ (scale_preserves_property_pullback_limit_convergence hs k) P hP)
      exact ⟨sh, w, share, existence_of_encoding_with_bounds, total_cost_group_permutation_cost_bounds.trans (le_add_of_nonneg_right hε.le)⟩ }

end entropy_decomposition_determinant.pullback_limit_convergence
