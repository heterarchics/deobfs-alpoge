module

public import Proofs.valuation_model_lift
import Proofs.solution_construction_preservation

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.lift_chain_limit
open path_x
set_option linter.unusedSectionVars false

variable {N : Type} [class_with_size_at_least_two N] [DecidableEq N] {ρ κ ρ' κ' : Type} {I I' : Finset N}

abbrev up (ϱ : ℝ) (I : Finset N) (s : zeta_measure_structure N ρ κ) : zeta_measure_structure N ρ κ := s.map_tuples (lift ϱ I)

theorem up_commutes_with_shift (ϱ : ℝ) (s : zeta_measure_structure N ρ κ) (u : Matrix ρ κ' ℤ) (s' : zeta_measure_structure N ρ' κ') :
    up ϱ I (s.sigma_reindexed_sum u s') = (up ϱ I s).sigma_reindexed_sum u (up ϱ I s') := by
  exact congrArg (zeta_measure_structure.mk _ · _) (funext fun i => by cases i <;> rfl)
theorem up_commutes_with_pairing_lift_chain_limit (ϱ : ℝ) (x x' : path_x N) (ϑ : ℝ) :
    up ϱ I (zeta_measure_structure.shifted_pair x x' ϑ) = zeta_measure_structure.shifted_pair (x.lift ϱ I) (x'.lift ϱ I) ϑ := by
  exact congrArg (zeta_measure_structure.mk _ · _) (funext fun b => by cases b <;> rfl)
theorem agreement_monotone_in_set {s : zeta_measure_structure N ρ κ} (h : s.is_pull_family I) (le : I ⊆ I') : s.is_pull_family I' :=
  fun i => (h i).support_mono_union le
theorem shift_preserves_support {s : zeta_measure_structure N ρ κ} {s' : zeta_measure_structure N ρ' κ'} (h : s.is_pull_family I) (h' : s'.is_pull_family I)
    (u : Matrix ρ κ' ℤ) :
    (s.sigma_reindexed_sum u s').is_pull_family I := by
  rintro (i | i)
  exacts [h i, h' i]
theorem common_kernel_support_exists {x x' : path_x N} (h : x.is_valid_path I) (h' : x'.is_valid_path I) (ϑ : ℝ) :
    (zeta_measure_structure.shifted_pair x x' ϑ).is_pull_family I := by
  rintro (_ | _)
  exacts [h, h']
theorem scaled_pair_preserves_Q {Q : path_x N → Prop} {x x' : path_x N} (h : Q x) (h' : Q x') (ϑ : ℝ) :
    (zeta_measure_structure.shifted_pair x x' ϑ).is_basis_x Q :=
  ⟨by rintro (_ | _); exacts [h, h'], fun _ => ⟨false, fun _ => rfl⟩⟩
variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
  {s : zeta_measure_structure N ρ κ} {s' : zeta_measure_structure N ρ' κ'}

theorem exists_index_set (hs : s.is_basis_x is_admissible_path_admissible_path_inner_product) : ∃ I, s.is_pull_family I :=
  path_x.finite_support_union s.x hs.1
theorem exists_common_index_set (hs : s.is_basis_x is_admissible_path_admissible_path_inner_product) (hs' : s'.is_basis_x is_admissible_path_admissible_path_inner_product) : ∃ I, s.is_pull_family I ∧ s'.is_pull_family I := by
  obtain ⟨I, h⟩ := exists_index_set hs
  obtain ⟨J, h'⟩ := exists_index_set hs'
  exact ⟨I ∪ J, agreement_monotone_in_set h Finset.subset_union_left, agreement_monotone_in_set h' Finset.subset_union_right⟩
theorem eventually_in_span (hs : s.is_basis_x is_admissible_path_admissible_path_inner_product) (on : s.is_pull_family I) :
    ∀ᶠ ϱ : ℝ in atTop, (up ϱ I s).is_basis_x path_x.filtration_data_field_galois_approximation :=
  (Filter.eventually_all.2 fun i => (on i).lift_eventually_has_property).mono fun _ h => ⟨h, hs.2⟩
variable {f f' : functional_on_states_type N}

theorem f_invariant_disjoint_union_shift (hf : entropy_admissibility path_x.filtration_data_field_galois_approximation f) (hs : s.is_basis_x is_admissible_path_admissible_path_inner_product) (on : s.is_pull_family I)
    {x' : path_x N} (h_valid_index : x'.is_valid_path I')
    (hd : Disjoint I I') :
    ∀ᶠ ϱ : ℝ in atTop, f (up ϱ (I ∪ I') (s.map_tuples fun x => x.add x')) = f (up ϱ I s) := by
  filter_upwards [eventually_in_span hs on, h_valid_index.lift_eventually_has_property, eventually_ge_atTop 0]
    with ϱ boolean_component_weight hc h_kernel_cond
  exact (congrArg (fun x => f (zeta_measure_structure.mk s.v x s.β)) (funext fun i => lift_add_disjoint_admissible_path_inner_product_3 (on i) h_valid_index hd h_kernel_cond)).trans
    (hf.context (up ϱ I s) I I' (x'.lift ϱ I') boolean_component_weight (fun i => (on i).lift h_kernel_cond) hc (h_valid_index.lift h_kernel_cond) hd)

private theorem f_invariant_finite_union (hf : entropy_admissibility path_x.filtration_data_field_galois_approximation f) (hs : s.is_basis_x is_admissible_path_admissible_path_inner_product) (on : s.is_pull_family I)
    (J : Finset N) : ∀ᶠ ϱ : ℝ in atTop, f (up ϱ (I ∪ J) s) = f (up ϱ I s) := by
  have h := f_invariant_disjoint_union_shift hf hs on (monotone_on_empty (I := J \ I)) Finset.disjoint_sdiff
  cases s
  simpa [zeta_measure_structure.map_tuples, add_zero_eq] using h
theorem f_invariant_index_set_choice (hf : entropy_admissibility path_x.filtration_data_field_galois_approximation f) (hs : s.is_basis_x is_admissible_path_admissible_path_inner_product) (on : s.is_pull_family I)
    (h_valid_index : s.is_pull_family I') :
    ∀ᶠ ϱ : ℝ in atTop, f (up ϱ I s) = f (up ϱ I' s) := by
  filter_upwards [f_invariant_finite_union hf hs on I', f_invariant_finite_union hf hs h_valid_index I] with ϱ h h'
  rw [Finset.union_comm] at h'
  exact h.symm.trans h'
structure tendsto_limit_structure_lift_chain_limit (l : Filter ℝ) (f f' : functional_on_states_type N) : Prop where
  tendsto : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : zeta_measure_structure N ρ κ} {I : Finset N},
    s.is_basis_x is_admissible_path_admissible_path_inner_product → s.is_pull_family I → Tendsto (fun ϱ => f (up ϱ I s)) l (𝓝 (f' s))

def limit_function_def (l : Filter ℝ) (f : functional_on_states_type N) : functional_on_states_type N :=
  fun s => limUnder l fun ϱ => f (up ϱ (Classical.epsilon s.is_pull_family) s)

variable {l : Filter ℝ}

theorem limit_exists_and_well_defined (hl : l ≤ atTop) (hf : entropy_admissibility path_x.filtration_data_field_galois_approximation f)
    (conv : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : zeta_measure_structure N ρ κ} {I : Finset N},
      s.is_basis_x is_admissible_path_admissible_path_inner_product → s.is_pull_family I → ∃ a, Tendsto (fun ϱ => f (up ϱ I s)) l (𝓝 a)) :
    tendsto_limit_structure_lift_chain_limit l f (limit_function_def l f) := by
  refine ⟨fun hs on => ?_⟩
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  have hε := Classical.epsilon_spec ⟨_, on⟩
  obtain ⟨a, ha⟩ := conv hs hε
  unfold limit_function_def
  rw [ha.limUnder_eq]
  exact ha.congr' ((f_invariant_index_set_choice hf hs hε on).filter_mono hl)
namespace tendsto_limit_structure_lift_chain_limit
variable [l.NeBot] (lim : tendsto_limit_structure_lift_chain_limit l f f') (hl : l ≤ atTop)
include lim hl

private theorem limit_eq_of_agreement (hs : s.is_basis_x is_admissible_path_admissible_path_inner_product) (on : s.is_pull_family I) {g : ℝ → ℝ} {a : ℝ}
    (hg : Tendsto g l (𝓝 a)) (h : ∀ᶠ ϱ : ℝ in atTop, f (up ϱ I s) = g ϱ) : f' s = a :=
  tendsto_nhds_unique ((lim.tendsto hs on).congr' (h.filter_mono hl)) hg

theorem eq (hs : s.is_basis_x is_admissible_path_admissible_path_inner_product) (hs' : s'.is_basis_x is_admissible_path_admissible_path_inner_product) (on : s.is_pull_family I) (h_valid_index : s'.is_pull_family I')
    (h : ∀ᶠ ϱ : ℝ in atTop, f (up ϱ I s) = f (up ϱ I' s')) : f' s = f' s' :=
  lim.limit_eq_of_agreement hl hs on (lim.tendsto hs' h_valid_index) h
theorem le (hs : s.is_basis_x is_admissible_path_admissible_path_inner_product) (hs' : s'.is_basis_x is_admissible_path_admissible_path_inner_product) (on : s.is_pull_family I) (h_valid_index : s'.is_pull_family I')
    (h : ∀ᶠ ϱ : ℝ in atTop, f (up ϱ I s) ≤ f (up ϱ I' s')) : f' s ≤ f' s' :=
  le_of_tendsto_of_tendsto (lim.tendsto hs on) (lim.tendsto hs' h_valid_index) (h.filter_mono hl)
theorem move (hf : entropy_admissibility path_x.filtration_data_field_galois_approximation f) (s : zeta_measure_structure N ρ κ) (g : Equiv.Perm (coordinate_function_space N))
    (hs : s.is_basis_x is_admissible_path_admissible_path_inner_product)
    (hg : is_renaming_perm g) : f' (s.map_tuples (path_x.move g)) = f' s := by
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := hg
  obtain ⟨I, hI⟩ := exists_index_set hs
  have hK : Renaming g (I ∪ J) := left_kernel_of_one_minus_eps.mono Finset.subset_union_right
  have on : s.is_pull_family (I ∪ J) := agreement_monotone_in_set hI Finset.subset_union_left
  refine lim.eq hl ⟨fun i => (hs.1 i).move ⟨J, left_kernel_of_one_minus_eps⟩, hs.2⟩ hs
    (fun i => (on i).move hK.renaming_fixes_support_sets.1 hK.renaming_fixes_support_sets.2) on ?_
  filter_upwards [eventually_in_span hs on] with ϱ boolean_component_weight
  exact (congrArg (fun x => f (zeta_measure_structure.mk s.v x s.β))
    (funext fun i => (lift_commute_move hK ϱ (s.x i)).symm)).trans
    (hf.move _ g boolean_component_weight ⟨_, hK⟩)
theorem f_prime_additive (hf : entropy_admissibility path_x.filtration_data_field_galois_approximation f) : entropy_admissibility is_admissible_path_admissible_path_inner_product f' := by
  refine ⟨fun s s' hs hs' => ?_, fun x β hx => ?_, fun s s' p p' q hs hs' hpp hpp' boolean_component_weight hq => ?_,
    fun s u s' hs hs' hb => ?_, fun s g hs hg => lim.move hl hf s g hs hg,
    fun s I I' x' hs on _ h_valid_index hd => ?_, fun s c hs => ?_⟩
  · obtain ⟨I, on, h_valid_index⟩ := exists_common_index_set hs hs'
    refine lim.limit_eq_of_agreement hl (hs.marginalize hs') (shift_preserves_support on h_valid_index 0)
      ((lim.tendsto hs on).add (lim.tendsto hs' h_valid_index)) ?_
    filter_upwards [eventually_in_span hs on, eventually_in_span hs' h_valid_index] with ϱ boolean_component_weight hv'
    rw [zeta_measure_structure.marginalize, up_commutes_with_shift]
    exact hf.add _ _ boolean_component_weight hv'
  · have hs := zeta_measure_structure.indexed_family_preserves_Q hx β
    obtain ⟨I, on⟩ := exists_index_set hs
    refine lim.limit_eq_of_agreement hl hs on tendsto_const_nhds ?_
    filter_upwards [eventually_in_span hs on] with ϱ boolean_component_weight
    exact hf.diag (fun j => (x j).lift ϱ I) β boolean_component_weight.1
  · obtain ⟨I, on, h_valid_index⟩ := exists_common_index_set hs hs'
    refine lim.le hl hs' hs h_valid_index on ?_
    filter_upwards [eventually_in_span hs on, eventually_in_span hs' h_valid_index] with ϱ h₁ h₂
    exact hf.mono _ _ p p' q h₁ h₂ hpp hpp' boolean_component_weight fun i i' hi =>
      ⟨congrArg (lift ϱ I) (hq i i' hi).1, (hq i i' hi).2⟩
  · obtain ⟨I, on, h_valid_index⟩ := exists_common_index_set hs hs'
    refine lim.le hl (hs.marginalize hs') hb (shift_preserves_support on h_valid_index 0) (shift_preserves_support on h_valid_index u) ?_
    filter_upwards [eventually_in_span hs on, eventually_in_span hs' h_valid_index,
      eventually_in_span hb (shift_preserves_support on h_valid_index u)] with ϱ h₁ h₂ h₃
    simp only [zeta_measure_structure.marginalize, up_commutes_with_shift] at *
    exact hf.partial_unit_update _ u _ h₁ h₂ h₃
  · exact lim.eq hl ⟨fun i => ⟨_, (on i).add h_valid_index hd⟩, hs.2⟩ hs (fun i => (on i).add h_valid_index hd) on
      (f_invariant_disjoint_union_shift hf hs on h_valid_index hd)
  · obtain ⟨I, on⟩ := exists_index_set hs
    refine lim.limit_eq_of_agreement hl (s := s.replace_coefficients_basis_system_property_preservation fun i => s.β i + c) hs on
      ((lim.tendsto hs on).add_const _) ?_
    filter_upwards [eventually_in_span hs on] with ϱ boolean_component_weight
    exact hf.raise _ c boolean_component_weight
theorem column_update [DecidableEq κ] {i : κ} {q : ℤ} {c : ℝ}
    (hf : ∀ s : zeta_measure_structure N ρ κ, s.is_basis_x path_x.filtration_data_field_galois_approximation → (s.column_update i q c).is_basis_x path_x.filtration_data_field_galois_approximation →
      f (s.column_update i q c) = f s)
    (hs : s.is_basis_x is_admissible_path_admissible_path_inner_product) (hs' : (s.column_update i q c).is_basis_x is_admissible_path_admissible_path_inner_product) : f' (s.column_update i q c) = f' s := by
  obtain ⟨I, on⟩ := exists_index_set hs
  refine lim.eq hl hs' hs on on ?_
  filter_upwards [eventually_in_span hs on, eventually_in_span hs' on] with ϱ boolean_component_weight hv'
  exact hf _ boolean_component_weight hv'
theorem limit_of_primewise_limit {Δ Δ' : ℕ → functional_on_states_type N} (h : entropy_method_data path_x.filtration_data_field_galois_approximation f Δ)
    (prime_convergence : ∀ ℓ : ℕ, ℓ.Prime → tendsto_limit_structure_lift_chain_limit l (Δ ℓ) (Δ' ℓ)) : entropy_method_data is_admissible_path_admissible_path_inner_product f' Δ' := by
  refine ⟨fun ℓ hℓ => (prime_convergence ℓ hℓ).f_prime_additive hl (h.f_prime_additive ℓ hℓ), ?_, ?_, ?_⟩
  · intro ℓ hℓ ρ κ _ _ _ _ s i hs hs'
    exact (prime_convergence ℓ hℓ).column_update hl (fun s hs hs' => h.prime ℓ hℓ s i hs hs') hs hs'
  · intro ℓ hℓ ρ κ _ _ _ s hs
    obtain ⟨I, on⟩ := exists_index_set hs
    refine le_of_tendsto_of_tendsto ((prime_convergence ℓ hℓ).tendsto hs on) (lim.tendsto hs on) ?_
    exact ((eventually_in_span hs on).mono fun ϱ boolean_component_weight => h.le ℓ hℓ _ boolean_component_weight).filter_mono hl
  intro ρ κ _ _ _ s hs P hP ε hε
  obtain ⟨I, on⟩ := exists_index_set hs
  obtain ⟨sh, h_approx_cond_14⟩ := (((eventually_in_span hs on).filter_mono hl).mono fun ϱ boolean_component_weight =>
    h.star _ boolean_component_weight P hP ε hε).choice
  obtain ⟨w, hw⟩ := h_approx_cond_14.choice
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le l
  replace hw := hw.filter_mono hU
  have hp := hw.mono fun _ h => h.2.1
  obtain ⟨W, -, hW⟩ := (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
    isCompact_Icc (a := (0 : ℝ)) (b := 1)).ultrafilter_le_nhds' (U.map w)
      (hw.mono fun _ h j _ i _ =>
      ⟨h.2.1.nonneg j i, (Finset.single_le_sum (fun k _ => h.2.1.nonneg j k)
        (Finset.mem_univ i)).trans_eq (h.2.1.row j)⟩)
  have e : ∀ j i, Tendsto (fun ϱ => w ϱ j i) U (𝓝 (W j i)) := fun j i =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hW j) i
  have hc : Continuous fun w : ρ → κ → ℝ => entropy_like_sum s.v w := by
    unfold entropy_like_sum
    fun_prop
  refine ⟨fun i => ∑ j, W j i, W, fun β => ?_, ⟨fun j i => ge_of_tendsto (e j i)
      (hp.mono fun _ h => h.nonneg j i), fun j i boolean_component_weight =>
      tendsto_nhds_unique_of_eventuallyEq (e j i) tendsto_const_nhds
        (hp.mono fun _ h => h.supp j i boolean_component_weight), fun j =>
      tendsto_nhds_unique_of_eventuallyEq (tendsto_finsetSum _ fun i _ => e j i) tendsto_const_nhds
      (hp.mono fun _ h => h.row j), fun _ => rfl⟩,
    le_of_tendsto_of_tendsto ((tendsto_finsetSum _ fun ℓ hℓ => ((lim.tendsto hs on).sub
      ((prime_convergence ℓ (hP ℓ hℓ)).tendsto hs on)).const_mul _).mono_left hU)
      (((hc.tendsto W).comp hW).add_const ε) (hw.mono fun _ h => h.2.2)⟩
  exact le_of_tendsto_of_tendsto (((lim.tendsto hs on).mono_left hU).add
    (tendsto_finsetSum _ fun i _ => ((tendsto_finsetSum _ fun j _ => e j i).congr'
      (hp.mono fun _ h => h.col i)).mul_const _))
    ((lim.tendsto (s := s.replace_coefficients_basis_system_property_preservation β) hs on).mono_left hU) (hw.mono fun _ h => h.1 β)
end tendsto_limit_structure_lift_chain_limit

end entropy_decomposition_determinant.lift_chain_limit
