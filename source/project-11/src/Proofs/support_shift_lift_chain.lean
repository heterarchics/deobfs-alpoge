module

public import Proofs.valuation_model_lift
import Proofs.solution_extension_preservation

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.lift_chain_limit
open path_x
set_option linter.unusedSectionVars false

variable {N : Type} [class_with_size_at_least_two N] [DecidableEq N] {ρ κ ρ' κ' : Type} {I I' : Finset N}

abbrev up (ϱ : ℝ) (I : Finset N) (s : zeta_function_structure N ρ κ) : zeta_function_structure N ρ κ := s.map_tuples (lift ϱ I)

theorem up_commutes_with_lift_chain_limit_2 (ϱ : ℝ) (s : zeta_function_structure N ρ κ) (u : Matrix ρ κ' ℤ) (s' : zeta_function_structure N ρ' κ') :
    up ϱ I (s.transport_object u s') = (up ϱ I s).transport_object u (up ϱ I s') := by
  simp only [zeta_function_structure.transport_object, zeta_function_structure.map_tuples, zeta_function_structure.mk.injEq, true_and, and_true]
  funext i
  cases i <;> rfl

theorem up_commutes_with_lift_chain_limit_3 (ϱ : ℝ) (x x' : path_x N) (ϑ : ℝ) :
    up ϱ I (zeta_function_structure.shifted_pair x x' ϑ) = zeta_function_structure.shifted_pair (x.lift ϱ I) (x'.lift ϱ I) ϑ := by
  simp only [zeta_function_structure.shifted_pair, zeta_function_structure.map_tuples, apply_ite (lift ϱ I)]

theorem supported_on_superset {s : zeta_function_structure N ρ κ} (h : s.is_pull_family I) (le : I ⊆ I') : s.is_pull_family I' := fun i => (h i).support_monotone_admissible_path_inner_product le

theorem supported_on_common_index {s : zeta_function_structure N ρ κ} {s' : zeta_function_structure N ρ' κ'} (h : s.is_pull_family I) (h' : s'.is_pull_family I) (u : Matrix ρ κ' ℤ) :
    (s.transport_object u s').is_pull_family I := by
  rintro (i | i)
  exacts [h i, h' i]

theorem supported_on_common_index_shift {x x' : path_x N} (h : x.is_valid_path I) (h' : x'.is_valid_path I) (ϑ : ℝ) : (zeta_function_structure.shifted_pair x x' ϑ).is_pull_family I := by
  rintro (_ | _)
  exacts [h, h']

theorem intermediate_point_in_set {Q : path_x N → Prop} {x x' : path_x N} (h : Q x) (h' : Q x') (ϑ : ℝ) :
    (zeta_function_structure.shifted_pair x x' ϑ).is_basis_x Q := zeta_function_structure.pair_preserves_property_Q_basis_system_property_preservation h h' 0 ϑ

variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
  {s : zeta_function_structure N ρ κ} {s' : zeta_function_structure N ρ' κ'}

theorem implies_exists (hs : s.is_basis_x is_admissible_path_admissible_path_inner_product) : ∃ I, s.is_pull_family I := loc_finite_support s.x hs.1

theorem exists_common_support (hs : s.is_basis_x is_admissible_path_admissible_path_inner_product) (hs' : s'.is_basis_x is_admissible_path_admissible_path_inner_product) : ∃ I, s.is_pull_family I ∧ s'.is_pull_family I :=
  let ⟨I, h⟩ := implies_exists hs
  let ⟨I', h'⟩ := implies_exists hs'
  ⟨I ∪ I', supported_on_superset h Finset.subset_union_left, supported_on_superset h' Finset.subset_union_right⟩

theorem eventually_valid_after_up (hs : s.is_basis_x is_admissible_path_admissible_path_inner_product) (on : s.is_pull_family I) : ∀ᶠ ϱ : ℝ in atTop, (up ϱ I s).is_basis_x path_x.chain_of_boxes :=
  (eventually_all.2 fun i => (on i).lift_eventually_satisfies).mono fun _ h => ⟨h, hs.2⟩

variable {f f' : functional_on_states_type N}

theorem f_invariant_under_disjoint_shift_lift_chain_limit (hf : entropy_admissibility path_x.chain_of_boxes f) (hs : s.is_basis_x is_admissible_path_admissible_path_inner_product) (on : s.is_pull_family I) {x' : path_x N} (h_valid_index : x'.is_valid_path I')
    (hd : Disjoint I I') :
    ∀ᶠ ϱ : ℝ in atTop, f (up ϱ (I ∪ I') (s.map_tuples fun x => x.add x')) = f (up ϱ I s) := by
  filter_upwards [eventually_valid_after_up hs on, h_valid_index.lift_eventually_satisfies, eventually_ge_atTop 0] with ϱ valid chain h_kernel_cond
  rw [← hf.context _ I I' _ valid (fun i => (on i).lift h_kernel_cond) chain (h_valid_index.lift h_kernel_cond) hd]
  simp only [zeta_function_structure.map_tuples, fun i => lift_add_disjoint_admissible_path_inner_product_2 (on i) h_valid_index hd h_kernel_cond]

theorem f_invariant_under_support_choice (hf : entropy_admissibility path_x.chain_of_boxes f) (hs : s.is_basis_x is_admissible_path_admissible_path_inner_product) (on : s.is_pull_family I) (h_valid_index : s.is_pull_family I') :
    ∀ᶠ ϱ : ℝ in atTop, f (up ϱ I s) = f (up ϱ I' s) := by
  have bound_sq : ∀ {A B : Finset N}, s.is_pull_family A → ∀ᶠ ϱ : ℝ in atTop, f (up ϱ (A ∪ B) s) = f (up ϱ A s) := fun {A B} h => by
    simpa only [add_zero_right, Finset.union_sdiff_self_eq_union] using!
      f_invariant_under_disjoint_shift_lift_chain_limit hf hs h (is_mono (I := B \ A)) Finset.disjoint_sdiff
  filter_upwards [bound_sq (B := I') on, bound_sq (B := I) h_valid_index] with ϱ e e'
  rw [← e, ← e', Finset.union_comm]

structure tendsto_limit_structure_lift_chain_limit (l : Filter ℝ) (f f' : functional_on_states_type N) : Prop where
  tendsto : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : zeta_function_structure N ρ κ} {I : Finset N},
    s.is_basis_x is_admissible_path_admissible_path_inner_product → s.is_pull_family I → Tendsto (fun ϱ => f (up ϱ I s)) l (𝓝 (f' s))

def limit_function_def (l : Filter ℝ) (f : functional_on_states_type N) : functional_on_states_type N :=
  fun s => limUnder l fun ϱ => f (up ϱ (Classical.epsilon s.is_pull_family) s)

variable {l : Filter ℝ}

theorem limit_function_satisfies_tendsto (hl : l ≤ atTop) (hf : entropy_admissibility path_x.chain_of_boxes f)
    (conv : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : zeta_function_structure N ρ κ} {I : Finset N},
      s.is_basis_x is_admissible_path_admissible_path_inner_product → s.is_pull_family I → ∃ a, Tendsto (fun ϱ => f (up ϱ I s)) l (𝓝 a)) : tendsto_limit_structure_lift_chain_limit l f (limit_function_def l f) where
  tendsto hs on :=
    have h_epsilon_spec := Classical.epsilon_spec (implies_exists hs)
    (tendsto_nhds_limUnder (conv hs h_epsilon_spec)).congr' (hl (f_invariant_under_support_choice hf hs h_epsilon_spec on))

namespace tendsto_limit_structure_lift_chain_limit
variable [l.NeBot] (lim : tendsto_limit_structure_lift_chain_limit l f f') (hl : l ≤ atTop)
include lim hl

theorem eq (hs : s.is_basis_x is_admissible_path_admissible_path_inner_product) (hs' : s'.is_basis_x is_admissible_path_admissible_path_inner_product) (on : s.is_pull_family I) (h_valid_index : s'.is_pull_family I')
    (h : ∀ᶠ ϱ : ℝ in atTop, f (up ϱ I s) = f (up ϱ I' s')) : f' s = f' s' :=
  tendsto_nhds_unique ((lim.tendsto hs on).congr' (hl h)) (lim.tendsto hs' h_valid_index)

theorem le (hs : s.is_basis_x is_admissible_path_admissible_path_inner_product) (hs' : s'.is_basis_x is_admissible_path_admissible_path_inner_product) (on : s.is_pull_family I) (h_valid_index : s'.is_pull_family I')
    (h : ∀ᶠ ϱ : ℝ in atTop, f (up ϱ I s) ≤ f (up ϱ I' s')) : f' s ≤ f' s' :=
  le_of_tendsto_of_tendsto (lim.tendsto hs on) (lim.tendsto hs' h_valid_index) (hl h)

theorem move (hf : entropy_admissibility path_x.chain_of_boxes f) (s : zeta_function_structure N ρ κ) (g : Equiv.Perm (coordinate_function_space N)) (hs : s.is_basis_x is_admissible_path_admissible_path_inner_product)
    (hg : is_renaming_perm g) : f' (s.map_tuples (path_x.move g)) = f' s := by
  obtain ⟨A, multi_poly_index_map⟩ := hg
  obtain ⟨B, on⟩ := implies_exists hs
  replace multi_poly_index_map := multi_poly_index_map.mono (Finset.subset_union_left (s₂ := B))
  replace on := supported_on_superset on (Finset.subset_union_right (s₁ := A))
  refine lim.eq hl ⟨fun i => (hs.1 i).move ⟨_, multi_poly_index_map⟩, hs.2⟩ hs
    (fun i => (on i).move multi_poly_index_map.perm_moves_index_set.1 multi_poly_index_map.perm_moves_index_set.2) on ((eventually_valid_after_up hs on).mono fun ϱ valid => ?_)
  rw [← hf.move _ g valid ⟨_, multi_poly_index_map⟩]
  simp only [zeta_function_structure.map_tuples, move_lift_commute multi_poly_index_map]

theorem f_is_additive (hf : entropy_admissibility path_x.chain_of_boxes f) : entropy_admissibility is_admissible_path_admissible_path_inner_product f' where
  add s s' hs hs' := by
    obtain ⟨I, on, h_valid_index⟩ := exists_common_support hs hs'
    refine tendsto_nhds_unique ((lim.tendsto (hs.finsum_x hs') (supported_on_common_index on h_valid_index 0)).congr' (hl ?_))
      ((lim.tendsto hs on).add (lim.tendsto hs' h_valid_index))
    filter_upwards [eventually_valid_after_up hs on, eventually_valid_after_up hs' h_valid_index] with ϱ valid valid'
    rw [zeta_function_structure.finsum_x, up_commutes_with_lift_chain_limit_2]
    exact hf.add _ _ valid valid'
  diag x β hx := by
    have hs := zeta_function_structure.satisfies_of_family hx β
    obtain ⟨I, on⟩ := implies_exists hs
    exact tendsto_nhds_unique ((lim.tendsto hs on).congr'
      (hl ((eventually_valid_after_up hs on).mono fun ϱ valid => hf.diag _ β valid.1))) tendsto_const_nhds
  mono s s' p p' q hs hs' e e' boolean_component_weight hq := by
    obtain ⟨I, on, h_valid_index⟩ := exists_common_support hs hs'
    refine lim.le hl hs' hs h_valid_index on ?_
    filter_upwards [eventually_valid_after_up hs on, eventually_valid_after_up hs' h_valid_index] with ϱ valid valid'
    exact hf.mono _ _ p p' q valid valid' e e' boolean_component_weight fun i i' hi => ⟨congrArg (lift ϱ I) (hq i i' hi).1, (hq i i' hi).2⟩
  triangular_map s u s' hs hs' hb := by
    obtain ⟨I, on, h_valid_index⟩ := exists_common_support hs hs'
    refine lim.le hl (hs.finsum_x hs') hb (supported_on_common_index on h_valid_index 0) (supported_on_common_index on h_valid_index u) ?_
    filter_upwards [eventually_valid_after_up hs on, eventually_valid_after_up hs' h_valid_index, eventually_valid_after_up hb (supported_on_common_index on h_valid_index u)]
      with ϱ valid valid' block
    rw [up_commutes_with_lift_chain_limit_2] at block
    rw [zeta_function_structure.finsum_x, up_commutes_with_lift_chain_limit_2, up_commutes_with_lift_chain_limit_2]
    exact hf.triangular_map _ u _ valid valid' block
  move s g hs hg := lim.move hl hf s g hs hg
  context s I I' x' hs on _ h_valid_index hd :=
    lim.eq hl ⟨fun i => ⟨_, (on i).add h_valid_index hd⟩, hs.2⟩ hs (fun i => (on i).add h_valid_index hd) on
      (f_invariant_under_disjoint_shift_lift_chain_limit hf hs on h_valid_index hd)
  raise s c hs := by
    obtain ⟨I, on⟩ := implies_exists hs
    exact tendsto_nhds_unique ((lim.tendsto (s := s.replace_coefficients_basis_system_property_preservation fun i => s.β i + c) hs on).congr'
      (hl ((eventually_valid_after_up hs on).mono fun ϱ valid => hf.raise _ c valid))) ((lim.tendsto hs on).add_const _)

theorem column_update [DecidableEq κ] {i : κ} {q : ℤ} {c : ℝ}
    (hf : ∀ s : zeta_function_structure N ρ κ, s.is_basis_x path_x.chain_of_boxes → (s.column_update i q c).is_basis_x path_x.chain_of_boxes → f (s.column_update i q c) = f s)
    (hs : s.is_basis_x is_admissible_path_admissible_path_inner_product) (hs' : (s.column_update i q c).is_basis_x is_admissible_path_admissible_path_inner_product) : f' (s.column_update i q c) = f' s :=
  let ⟨_, on⟩ := implies_exists hs
  lim.eq hl hs' hs on on ((eventually_valid_after_up hs on).mono fun _ valid => hf _ valid ⟨valid.1, hs'.2⟩)

theorem limit_of_primewise_limit {Δ Δ' : ℕ → functional_on_states_type N} (h : entropy_method_data path_x.chain_of_boxes f Δ)
    (prime_convergence : ∀ ℓ : ℕ, ℓ.Prime → tendsto_limit_structure_lift_chain_limit l (Δ ℓ) (Δ' ℓ)) : entropy_method_data is_admissible_path_admissible_path_inner_product f' Δ' where
  f_is_additive ℓ hℓ := (prime_convergence ℓ hℓ).f_is_additive hl (h.f_is_additive ℓ hℓ)
  prime ℓ hℓ _ _ _ _ _ _ _ i := (prime_convergence ℓ hℓ).column_update hl fun s => h.prime ℓ hℓ s i
  le ℓ hℓ _ _ _ _ _ _ hs :=
    let ⟨_, on⟩ := implies_exists hs
    le_of_tendsto_of_tendsto ((prime_convergence ℓ hℓ).tendsto hs on) (lim.tendsto hs on)
      (hl ((eventually_valid_after_up hs on).mono fun _ valid => h.le ℓ hℓ _ valid))
  star s hs P hP ε hε := by
    obtain ⟨I, on⟩ := implies_exists hs
    obtain ⟨sh, w, share, existence_of_encoding_with_bounds, total_cost_group_permutation_cost_bounds⟩ := limit_preserves_subgradient_bound_entropy_decomposition_determinant_2 l s.v s.β
      (fun ϱ β => f (up ϱ I (s.replace_coefficients_basis_system_property_preservation β))) (fun β => f' (s.replace_coefficients_basis_system_property_preservation β))
      (fun ϱ => ∑ ℓ ∈ P, Real.log ℓ * (f (up ϱ I s) - Δ ℓ (up ϱ I s)))
      (∑ ℓ ∈ P, Real.log ℓ * (f' s - Δ' ℓ s)) (fun β => lim.tendsto (s := s.replace_coefficients_basis_system_property_preservation β) hs on)
      (tendsto_finsetSum _ fun ℓ hℓ => ((lim.tendsto hs on).sub ((prime_convergence ℓ (hP ℓ hℓ)).tendsto hs on)).const_mul _)
      (hl ((eventually_valid_after_up hs on).mono fun _ valid => h.star _ valid P hP))
    exact ⟨sh, w, share, existence_of_encoding_with_bounds, total_cost_group_permutation_cost_bounds.trans (le_add_of_nonneg_right hε.le)⟩
end tendsto_limit_structure_lift_chain_limit

end entropy_decomposition_determinant.lift_chain_limit
