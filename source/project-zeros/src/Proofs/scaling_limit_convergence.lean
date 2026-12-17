module
public import Proofs.admissible_path_pullback
import Proofs.solution_construction_preservation

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.pullback_limit_convergence
open path_x

variable {ρ κ ρ' κ' : Type}

def scale_state (k : ℕ) (s : zeta_measure_structure pair_index_type_entropy_decomposition_determinant ρ κ) : zeta_measure_structure Nat_index_type ρ κ := ⟨s.v, fun i => (s.x i).pull k, s.β⟩

theorem shift_preserves_pullback_limit_convergence [DecidableEq ρ] {s : zeta_measure_structure pair_index_type_entropy_decomposition_determinant ρ κ} (h : s.is_basis_x path_x.filtration_data_field_galois_approximation) (k : ℕ) :
    (scale_state k s).is_basis_x path_x.filtration_data_field_galois_approximation := And.intro (fun i => pull_preserves_property_pullback_limit_convergence (h.1 i) k) h.2

theorem shift_commutes_with_glue (k : ℕ) (s : zeta_measure_structure pair_index_type_entropy_decomposition_determinant ρ κ) (u : Matrix ρ κ' ℤ) (s' : zeta_measure_structure pair_index_type_entropy_decomposition_determinant ρ' κ') :
    scale_state k (s.sigma_reindexed_sum u s') = (scale_state k s).sigma_reindexed_sum u (scale_state k s') := by
  simp only [scale_state, zeta_measure_structure.sigma_reindexed_sum, zeta_measure_structure.mk.injEq, true_and, and_true]
  funext i
  cases i <;> rfl

private theorem shift_commutes_with_product (k : ℕ) (s : zeta_measure_structure pair_index_type_entropy_decomposition_determinant ρ κ) (s' : zeta_measure_structure pair_index_type_entropy_decomposition_determinant ρ' κ') :
    scale_state k (s.marginalize s') = (scale_state k s).marginalize (scale_state k s') := shift_commutes_with_glue k s 0 s'

variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {m : mass_distribution_structure_entropy_decomposition_determinant_3 Nat_index_type}
  {f : functional_on_states_type Nat_index_type} {f' : functional_on_states_type pair_index_type_entropy_decomposition_determinant}

theorem lipschitz_bound_on_f (hf : is_upper_bound_valuation path_x.filtration_data_field_galois_approximation (integrated_step_function m.F) f) {v : Matrix ρ κ ℤ} (boolean_component_weight : has_standard_column_property v)
    {x x' : κ → path_x Nat_index_type} (hx : ∀ i, (x i).filtration_data_field_galois_approximation) (hx' : ∀ i, (x' i).filtration_data_field_galois_approximation) (β : κ → ℝ) :
    dist (f ⟨v, x, β⟩) (f ⟨v, x', β⟩) ≤ ∑ i, dist (m.F (x i)) (m.F (x' i)) := by
  have key : ∀ y y' : κ → path_x Nat_index_type, (∀ i, (y i).filtration_data_field_galois_approximation) → (∀ i, (y' i).filtration_data_field_galois_approximation) →
      f ⟨v, y, β⟩ - f ⟨v, y', β⟩ ≤ ∑ i, dist (m.F (y i)) (m.F (y' i)) := fun y y' hy hy' =>
    (is_upper_bound_valuation.f_difference_bound is_entropy_decomposition_determinant_2 m.J_delta_satisfy_property hf ⟨v, y, β⟩ y' (And.intro hy boolean_component_weight) hy').trans
      (Finset.sum_le_sum fun i _ => m.rep.J_at_zero_le_dist is_entropy_decomposition_determinant_2 m.J_delta_satisfy_property (hy i) (hy' i))
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨key x x' hx hx', by simpa only [dist_comm] using key x' x hx' hx⟩

structure tendsto_limit_structure_pullback_limit_convergence (f : functional_on_states_type Nat_index_type) (f' : functional_on_states_type pair_index_type_entropy_decomposition_determinant) : Prop where
  tendsto : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : zeta_measure_structure pair_index_type_entropy_decomposition_determinant ρ κ), s.is_basis_x path_x.filtration_data_field_galois_approximation →
    Tendsto (fun k => f (scale_state k s)) atTop (𝓝 (f' s))

def limit_under_scaling (f : functional_on_states_type Nat_index_type) : functional_on_states_type pair_index_type_entropy_decomposition_determinant := fun s => limUnder atTop fun k => f (scale_state k s)

theorem f_prime_well_defined (hf : is_upper_bound_valuation path_x.filtration_data_field_galois_approximation (integrated_step_function m.F) f) : tendsto_limit_structure_pullback_limit_convergence f (limit_under_scaling f) := by
  refine ⟨fun s hs => ?_⟩
  have hC : CauchySeq fun k => f (scale_state k s) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0, ← prod_atTop_atTop_eq]
    refine squeeze_zero (fun _ => dist_nonneg)
      (g := fun p : ℕ × ℕ => ∑ i, dist (m.F ((s.x i).pull p.1)) (m.F ((s.x i).pull p.2))) (fun p => ?_) ?_
    · exact lipschitz_bound_on_f hf hs.2 (fun i => pull_preserves_property_pullback_limit_convergence (hs.1 i) p.1) (fun i => pull_preserves_property_pullback_limit_convergence (hs.1 i) p.2) s.β
    · simpa using tendsto_finsetSum Finset.univ fun i _ =>
        ((pull_F_converges m (hs.1 i)).comp tendsto_fst).dist ((pull_F_converges m (hs.1 i)).comp tendsto_snd)
  exact hC.tendsto_limUnder

theorem f_prime_of_m_F_eq_m_of_m (m : mass_distribution_structure_entropy_decomposition_determinant_3 Nat_index_type) : tendsto_limit_structure_pullback_limit_convergence (integrated_step_function m.F) (integrated_step_function (limit_under_pullback m)) := by
  refine ⟨fun s hs => tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ => dist_nonneg)
    (g := fun k => ∑ i, dist (m.F ((s.x i).pull k)) (limit_under_pullback m (s.x i))) (fun k => ?_) ?_⟩
  · rw [Real.dist_eq, eval_eq_integral_decomposition, eval_eq_integral_decomposition]
    exact lipschitz_bound_entropy_decomposition_determinant m.mass hs.2 _ _ _
  · simpa using tendsto_finsetSum Finset.univ fun i _ =>
      (pull_F_converges m (hs.1 i)).dist (tendsto_const_nhds (x := limit_under_pullback m (s.x i)))

namespace tendsto_limit_structure_pullback_limit_convergence
variable (lim : tendsto_limit_structure_pullback_limit_convergence f f')
include lim

theorem eq {s : zeta_measure_structure pair_index_type_entropy_decomposition_determinant ρ κ} {s' : zeta_measure_structure pair_index_type_entropy_decomposition_determinant ρ' κ'} (hs : s.is_basis_x path_x.filtration_data_field_galois_approximation) (hs' : s'.is_basis_x path_x.filtration_data_field_galois_approximation)
    (h : ∀ k, f (scale_state k s) = f (scale_state k s')) : f' s = f' s' :=
  tendsto_nhds_unique ((lim.tendsto s hs).congr h) (lim.tendsto s' hs')

theorem le {s : zeta_measure_structure pair_index_type_entropy_decomposition_determinant ρ κ} {s' : zeta_measure_structure pair_index_type_entropy_decomposition_determinant ρ' κ'} (hs : s.is_basis_x path_x.filtration_data_field_galois_approximation) (hs' : s'.is_basis_x path_x.filtration_data_field_galois_approximation)
    (h : ∀ k, f (scale_state k s) ≤ f (scale_state k s')) : f' s ≤ f' s' :=
  le_of_tendsto_of_tendsto' (lim.tendsto s hs) (lim.tendsto s' hs') h

private theorem f_prime_limit_eq {s : zeta_measure_structure pair_index_type_entropy_decomposition_determinant ρ κ} (hs : s.is_basis_x path_x.filtration_data_field_galois_approximation) {u : ℕ → ℝ} {a : ℝ}
    (hu : Tendsto u atTop (𝓝 a)) (h : ∀ k, f (scale_state k s) = u k) : f' s = a :=
  tendsto_nhds_unique (lim.tendsto s hs) (hu.congr fun k => (h k).symm)

theorem move (hf : is_upper_bound_valuation path_x.filtration_data_field_galois_approximation (integrated_step_function m.F) f) (s : zeta_measure_structure pair_index_type_entropy_decomposition_determinant ρ κ) (g : Equiv.Perm (coordinate_function_space pair_index_type_entropy_decomposition_determinant))
    (hs : s.is_basis_x path_x.filtration_data_field_galois_approximation) (hg : is_renaming_perm g) : f' (s.map_tuples (path_x.move g)) = f' s := by
  obtain ⟨h, hh, happ⟩ := exists_perm_sequence_moving m hs.1 hg
  have hs' : (s.map_tuples (path_x.move g)).is_basis_x path_x.filtration_data_field_galois_approximation := And.intro (fun i => (happ i).chain) hs.2
  refine tendsto_nhds_unique (lim.tendsto _ hs') ((lim.tendsto s hs).congr_dist ?_)
  refine squeeze_zero (fun _ => dist_nonneg)
    (g := fun k => ∑ i, dist (m.F (((s.x i).pull k).move (h k))) (m.F (((s.x i).move g).pull k))) (fun k => ?_) ?_
  · rw [← hf.f_prime_additive.move (scale_state k s) (h k) (shift_preserves_pullback_limit_convergence hs k) (hh k)]
    exact lipschitz_bound_on_f hf hs.2 (fun i => is_entropy_decomposition_determinant_2.move (pull_preserves_property_pullback_limit_convergence (hs.1 i) k) (hh k))
      (fun i => pull_preserves_property_pullback_limit_convergence (happ i).chain k) s.β
  · simpa using tendsto_finsetSum Finset.univ fun i _ => (happ i).tendsto.dist (pull_F_converges m (happ i).chain)

theorem f_prime_additive (hf : is_upper_bound_valuation path_x.filtration_data_field_galois_approximation (integrated_step_function m.F) f) : entropy_admissibility path_x.filtration_data_field_galois_approximation f' where
  add s s' hs hs' := lim.f_prime_limit_eq (zeta_measure_structure.is_basis_x.marginalize hs hs') ((lim.tendsto s hs).add (lim.tendsto s' hs')) fun k => by
    rw [shift_commutes_with_product]
    exact hf.f_prime_additive.add _ _ (shift_preserves_pullback_limit_convergence hs k) (shift_preserves_pullback_limit_convergence hs' k)
  diag x β hx := lim.f_prime_limit_eq (zeta_measure_structure.indexed_family_preserves_Q hx β) tendsto_const_nhds fun k =>
    hf.f_prime_additive.diag (fun j => (x j).pull k) β fun j => pull_preserves_property_pullback_limit_convergence (hx j) k
  mono s s' p p' q hs hs' e e' boolean_component_weight hq := lim.le hs' hs fun k =>
    hf.f_prime_additive.mono (scale_state k s) (scale_state k s') p p' q (shift_preserves_pullback_limit_convergence hs k) (shift_preserves_pullback_limit_convergence hs' k) e e' boolean_component_weight
      fun i i' hi => ⟨congrArg (path_x.pull k) (hq i i' hi).1, (hq i i' hi).2⟩
  partial_unit_update s u s' hs hs' hb := lim.le (zeta_measure_structure.is_basis_x.marginalize hs hs') hb fun k => by
    rw [shift_commutes_with_product, shift_commutes_with_glue]
    exact hf.f_prime_additive.partial_unit_update _ u _ (shift_preserves_pullback_limit_convergence hs k) (shift_preserves_pullback_limit_convergence hs' k) (by rw [← shift_commutes_with_glue]; exact shift_preserves_pullback_limit_convergence hb k)
  move s g hs hg := lim.move hf s g hs hg
  context s I I' x' hs on hx' h_valid_index hd := by
    have hs' : (s.map_tuples fun x => x.add x').is_basis_x path_x.filtration_data_field_galois_approximation :=
      And.intro (fun i => is_entropy_decomposition_determinant_2.add (hs.1 i) hx' (on i) h_valid_index hd) hs.2
    refine lim.eq hs' hs fun k => ?_
    have e : scale_state k (s.map_tuples fun x => x.add x') = (scale_state k s).map_tuples fun y => y.add (x'.pull k) := by
      simp only [scale_state, zeta_measure_structure.map_tuples, path_x.pull_is_additive]
    rw [e]
    exact hf.f_prime_additive.context (scale_state k s) (pair_index_type_entropy_decomposition_determinant.function_from_p k I) (pair_index_type_entropy_decomposition_determinant.function_from_p k I') (x'.pull k) (shift_preserves_pullback_limit_convergence hs k)
      (fun i => (path_x.pull_preserves_properties_admissible_path_inner_product k (hs.1 i) (on i)).2) (pull_preserves_property_pullback_limit_convergence hx' k) (path_x.pull_preserves_properties_admissible_path_inner_product k hx' h_valid_index).2
      (path_x.disjoint_pull_preserves_disjointness k hd k)
  raise s c hs := lim.f_prime_limit_eq (s := s.replace_coefficients_basis_system_property_preservation fun i => s.β i + c) hs ((lim.tendsto s hs).add_const _) fun k =>
    hf.f_prime_additive.raise (scale_state k s) c (shift_preserves_pullback_limit_convergence hs k)
end tendsto_limit_structure_pullback_limit_convergence

theorem delta_map_is_valid (m : mass_distribution_structure_entropy_decomposition_determinant_3 Nat_index_type) : entropy_method_data path_x.filtration_data_field_galois_approximation (integrated_step_function (limit_under_pullback m)) fun ℓ => limit_under_scaling (m.Δ ℓ) :=
  have lim := f_prime_of_m_F_eq_m_of_m m
  have prime_convergence : ∀ ℓ : ℕ, ℓ.Prime → tendsto_limit_structure_pullback_limit_convergence (m.Δ ℓ) (limit_under_scaling (m.Δ ℓ)) :=
    fun _ hℓ => f_prime_well_defined (m.J_delta_satisfy_property.relation_Q_J_Delta_prime_holds hℓ)
  { f_prime_additive := fun ℓ hℓ => (prime_convergence ℓ hℓ).f_prime_additive (m.J_delta_satisfy_property.relation_Q_J_Delta_prime_holds hℓ)
    prime := fun ℓ hℓ _ _ _ _ _ _ _ i hs hs' => (prime_convergence ℓ hℓ).eq hs' hs fun k =>
      m.limit_of_primewise_limit.prime ℓ hℓ _ i (shift_preserves_pullback_limit_convergence hs k) (shift_preserves_pullback_limit_convergence hs' k)
    le := fun ℓ hℓ _ _ _ _ _ s hs => le_of_tendsto_of_tendsto' ((prime_convergence ℓ hℓ).tendsto s hs) (lim.tendsto s hs)
      fun k => m.limit_of_primewise_limit.le ℓ hℓ _ (shift_preserves_pullback_limit_convergence hs k)
    star := fun s hs P hP ε hε => by
      obtain ⟨sh, w, share, existence_of_bound_constants, score_function⟩ := limit_preserves_subgradient_bound_entropy_decomposition_determinant_3 atTop s.v s.β
        (fun k β => integrated_step_function m.F (scale_state k (s.replace_coefficients_basis_system_property_preservation β))) (fun β => integrated_step_function (limit_under_pullback m) (s.replace_coefficients_basis_system_property_preservation β))
        (fun k => ∑ ℓ ∈ P, Real.log ℓ * (integrated_step_function m.F (scale_state k s) - m.Δ ℓ (scale_state k s)))
        (∑ ℓ ∈ P, Real.log ℓ * (integrated_step_function (limit_under_pullback m) s - limit_under_scaling (m.Δ ℓ) s)) (fun β => lim.tendsto (s.replace_coefficients_basis_system_property_preservation β) hs)
        (tendsto_finsetSum _ fun ℓ hℓ => ((lim.tendsto s hs).sub ((prime_convergence ℓ (hP ℓ hℓ)).tendsto s hs)).const_mul _)
        (.of_forall fun k => m.limit_of_primewise_limit.star _ (shift_preserves_pullback_limit_convergence hs k) P hP)
      exact ⟨sh, w, share, existence_of_bound_constants, score_function.trans (le_add_of_nonneg_right hε.le)⟩ }

end entropy_decomposition_determinant.pullback_limit_convergence
