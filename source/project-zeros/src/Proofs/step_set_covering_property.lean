module
public import Proofs.permutation_renaming_unpair
public import Proofs.shift_renaming_support
public import Proofs.admissible_group_action
public import Proofs.cone_isometry_preservation
public import Proofs.convex_cone_partial_sums
public import Proofs.lattice_weight_antitone
public import Proofs.kernel_rank_homomorphism_extension
public import Proofs.modular_lattice_metric

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace spectral_character_approximation.matroid_extension

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds
open spectral_character_approximation.matroid_extension.shift_renaming_support_properties

variable {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K)

def finset_cover (I : Finset pair_index_type_entropy_decomposition_determinant) {κ : Type} [Fintype κ] (S : W.M.Sub κ) : Prop :=
  matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive {U | ∃ (x : path_x pair_index_type_entropy_decomposition_determinant) (a : ℝ), x.is_valid_path I ∧ U = (W.F x).step a} κ S

def approximation_by_small_measure : Prop :=
  ∀ (κ : Type) [Fintype κ] (S : W.M.Sub κ), ∀ ε > 0, ∃ S', W.sub_module_closure_inductive S' ∧ valued_lattice.D1_lt_d S S' < ε

theorem monotone_in_finset {I J : Finset pair_index_type_entropy_decomposition_determinant} (hIJ : I ⊆ J) {κ : Type} [Fintype κ] {S : W.M.Sub κ}
    (hS : finset_cover W I S) : finset_cover W J S := by
  unfold finset_cover at hS ⊢
  refine span_monotone_in_submodule_span_decomposition_and_domain_preservation ?_ hS
  rintro _ ⟨x, a, hx, hU⟩
  exact ⟨x, a, hx.support_mono_union hIJ, hU⟩

theorem exists_finset_satisfying_predicate {κ : Type} [Fintype κ] {S : W.M.Sub κ} (hS : W.sub_module_closure_inductive S) : ∃ I, finset_cover W I S := by
  unfold admissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive at hS
  induction hS with
  | gen hU =>
    obtain ⟨x, a, ⟨I, hx⟩, rfl⟩ := hU
    exact ⟨I, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.gen ⟨x, a, hx, rfl⟩⟩
  | bot ι => exact ⟨∅, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.bot ι⟩
  | inf _ _ ih_result_2 sub_equiv_mapped_2 =>
    obtain ⟨I, hA⟩ := ih_result_2
    obtain ⟨J, hB⟩ := sub_equiv_mapped_2
    exact ⟨I ∪ J, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.inf (monotone_in_finset W Finset.subset_union_left hA)
      (monotone_in_finset W Finset.subset_union_right hB)⟩
  | sup _ _ ih_result_2 sub_equiv_mapped_2 =>
    obtain ⟨I, hA⟩ := ih_result_2
    obtain ⟨J, hB⟩ := sub_equiv_mapped_2
    exact ⟨I ∪ J, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.sup (monotone_in_finset W Finset.subset_union_left hA)
      (monotone_in_finset W Finset.subset_union_right hB)⟩
  | map t _ ih =>
    obtain ⟨I, hA⟩ := ih
    exact ⟨I, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.map t hA⟩
  | comap t _ ih =>
    obtain ⟨I, hA⟩ := ih
    exact ⟨I, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.comap t hA⟩

theorem renaming_preserves_predicate {I : Finset pair_index_type_entropy_decomposition_determinant} {g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant} (hg : Renaming g.1 I) {κ : Type} [Fintype κ]
    {S : W.M.Sub κ} (hS : finset_cover W I S) : finset_cover W I ((W.act.hom g).app κ S) := by
  unfold finset_cover at hS ⊢
  induction hS with
  | gen hU =>
    obtain ⟨x, a, hx, rfl⟩ := hU
    rw [W.morphism_act_step_compat g x a ⟨I, hx⟩]
    exact matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.gen ⟨x.move g.1, a, hx.move (Renaming.renaming_fixes_support_sets hg).1 (Renaming.renaming_fixes_support_sets hg).2, rfl⟩
  | bot ι => rw [BotHomClass.map_bot]; exact matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.bot ι
  | inf _ _ ih_result_2 sub_equiv_mapped_2 => rw [InfHomClass.map_inf]; exact matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.inf ih_result_2 sub_equiv_mapped_2
  | sup _ _ ih_result_2 sub_equiv_mapped_2 => rw [SupHomClass.map_sup]; exact matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.sup ih_result_2 sub_equiv_mapped_2
  | map t _ ih => rw [(W.act.hom g).graded_component_homomorphism_compat]; exact matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.map t ih
  | comap t _ ih => rw [(W.act.hom g).reindex_t_app]; exact matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.comap t ih

abbrev point_with_positive_value : Type := {p : path_x pair_index_type_entropy_decomposition_determinant × ℝ // p.1.is_admissible_path_admissible_path_inner_product}

def truncated_scale (o : Option point_with_positive_value) : W.M.Sub Unit := o.elim ⊤ fun p => (W.F p.1.1).step p.1.2

def sub_from_option_shifted (o : Option point_with_positive_value) : W.M.Sub Unit := o.elim ⊤ fun p => (W.F (p.1.1.support_image 0)).step p.1.2

theorem exists_renaming_unifying_sub {ι : Type} [Finite ι] (a : ι → Option point_with_positive_value) :
    ∃ s : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant, ∀ i, sub_from_option_shifted W (a i) = (W.act.hom s).app Unit (truncated_scale W (a i)) := by
  obtain ⟨I, hI⟩ := path_x.finite_support_union (fun i => (a i).elim path_x.zero_2 fun p => p.1.1) (fun i => by
    show ((a i).elim path_x.zero_2 fun p => p.1.1).is_admissible_path_admissible_path_inner_product
    cases a i with
    | none => exact ⟨∅, path_x.monotone_on_empty⟩
    | some p => exact p.2)
  obtain ⟨σ, s, -, hs, hσ, -⟩ := exists_shift_extending_finset I
  refine ⟨s, fun i => ?_⟩
  have hx : ((a i).elim path_x.zero_2 fun p => p.1.1).is_valid_path I := hI i
  revert hx
  cases a i with
  | none =>
    intro _
    show (⊤ : W.M.Sub Unit) = (W.act.hom s).app Unit ⊤
    exact (TopHomClass.map_top _).symm
  | some p =>
    intro hx
    change p.1.1.is_valid_path I at hx
    show (W.F (p.1.1.support_image 0)).step p.1.2 = (W.act.hom s).app Unit ((W.F p.1.1).step p.1.2)
    rw [W.morphism_act_step_compat s p.1.1 p.1.2 p.2, move_eq_shift_on_support hx hs hσ]

theorem sup_equality_via_renaming {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Option point_with_positive_value) (t : Matrix κ ι K) :
    finite_strict_complete_distance.is_pow_of_succ (M := W.M) (⨆ i, matroid_structure_entropy_decomposition_determinant_4.Sub.Sub_scaled (fun k => t k i) (truncated_scale W (a i))) =
      finite_strict_complete_distance.is_pow_of_succ (M := W.M) (⨆ i, matroid_structure_entropy_decomposition_determinant_4.Sub.Sub_scaled (fun k => t k i) (sub_from_option_shifted W (a i))) := by
  obtain ⟨s, hs⟩ := exists_renaming_unifying_sub W a
  have hk : finite_strict_complete_distance.preserves_length (W.act.hom s) := fun ι _ S => W.log_bound_invariant s ι S
  have e : (⨆ i, matroid_structure_entropy_decomposition_determinant_4.Sub.Sub_scaled (fun k => t k i) (sub_from_option_shifted W (a i)) : W.M.Sub κ) =
      (W.act.hom s).app κ (⨆ i, matroid_structure_entropy_decomposition_determinant_4.Sub.Sub_scaled (fun k => t k i) (truncated_scale W (a i))) := by
    rw [hk.phi_app_iSup]
    refine iSup_congr fun i => ?_
    rw [hs i]
    exact ((W.act.hom s).graded_component_homomorphism_compat _ _).symm
  rw [e, W.log_bound_invariant]

theorem continuous_extension_uniqueness {κ : Type} [Fintype κ] {f f' : W.M.Sub κ → W.M.Sub κ}
    (hf : ∀ a b, valued_lattice.D1_lt_d (f a) (f b) = valued_lattice.D1_lt_d a b) (hf' : ∀ a b, valued_lattice.D1_lt_d (f' a) (f' b) = valued_lattice.D1_lt_d a b)
    {D : Set (W.M.Sub κ)} (hD : ∀ a, ∀ ε > 0, ∃ b ∈ D, valued_lattice.D1_lt_d a b < ε) (h : ∀ b ∈ D, f b = f' b)
    (a : W.M.Sub κ) : f a = f' a := by
  refine valued_lattice.edist_eq_zero_implies_eq (le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (valued_lattice.dist_nonneg_modular_lattice_metric _ _))
  obtain ⟨b, hb, hab⟩ := hD a (ε / 2) (half_pos hε)
  calc valued_lattice.D1_lt_d (f a) (f' a) ≤ valued_lattice.D1_lt_d (f a) (f b) + valued_lattice.D1_lt_d (f b) (f' a) := valued_lattice.edist_triangle_inequality _ _ _
    _ = valued_lattice.D1_lt_d a b + valued_lattice.D1_lt_d a b := by rw [hf, h b hb, hf', valued_lattice.dist_comm_modular_lattice_metric_3 b a]
    _ < 0 + ε := by linarith

theorem hom_commutes_with_action_approximation_and_galois_module_lifting (χ : W.M.tomatroid_structure_entropy_decomposition_determinant_4.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_4)
    (hχ : ∀ (I : Finset pair_index_type_entropy_decomposition_determinant) (s : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (σ : Equiv.Perm pair_index_type_entropy_decomposition_determinant),
      (∀ (ω : coordinate_function_space pair_index_type_entropy_decomposition_determinant) (n : pair_index_type_entropy_decomposition_determinant), (s.1 ω (σ n) : ℕ) = ω n) → (∀ n ∈ I, σ n = pair_index_type_entropy_decomposition_determinant.pair_shift 0 n) →
      ∀ {κ : Type} [Fintype κ] (S : W.M.Sub κ), finset_cover W I S → χ.app κ S = (W.act.hom s).app κ S)
    (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) {κ : Type} [Fintype κ] {S : W.M.Sub κ} (hS : W.sub_module_closure_inductive S) :
    χ.app κ ((W.act.hom g).app κ S) = (W.act.hom (pair_shift g)).app κ (χ.app κ S) := by
  obtain ⟨I, hI⟩ := exists_finset_satisfying_predicate W hS
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := g.2
  obtain ⟨σ, s, -, hs, hσ, -⟩ := exists_shift_extending_finset (I ∪ J)
  have hg : Renaming g.1 (I ∪ J) := left_kernel_of_one_minus_eps.mono Finset.subset_union_right
  have hS' : finset_cover W (I ∪ J) S := monotone_in_finset W Finset.subset_union_left hI
  rw [hχ _ s σ hs hσ _ (renaming_preserves_predicate W hg hS'), hχ _ s σ hs hσ _ hS', ← W.act.mul, ← W.act.mul,
    ← conjugation_by_shift_equals_renaming hg σ s hs hσ, inv_mul_cancel_right]

theorem exists_special_homomorphism (hd : approximation_by_small_measure W) :
    ∃ cp : W.M.tomatroid_structure_entropy_decomposition_determinant_4.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_4, finite_strict_complete_distance.preserves_length cp ∧
      (∀ (I : Finset pair_index_type_entropy_decomposition_determinant) (s : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (σ : Equiv.Perm pair_index_type_entropy_decomposition_determinant),
        (∀ (ω : coordinate_function_space pair_index_type_entropy_decomposition_determinant) (n : pair_index_type_entropy_decomposition_determinant), (s.1 ω (σ n) : ℕ) = ω n) → (∀ n ∈ I, σ n = pair_index_type_entropy_decomposition_determinant.pair_shift 0 n) →
        ∀ {κ : Type} [Fintype κ] (S : W.M.Sub κ), finset_cover W I S → cp.app κ S = (W.act.hom s).app κ S) ∧
      ∀ (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) {κ : Type} [Fintype κ] (S : W.M.Sub κ),
        cp.app κ ((W.act.hom g).app κ S) = (W.act.hom (pair_shift g)).app κ (cp.app κ S) := by
  have hgen : ∀ (ι : Type) [Fintype ι],
      valued_lattice.epsilon_closure (L := W.M.Sub ι) {A | matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (Set.range (truncated_scale W)) ι A} = Set.univ := by
    intro ι _
    refine Set.eq_univ_of_forall fun S => ?_
    simp only [valued_lattice.epsilon_closure, Set.mem_setOf_eq]
    intro ε hε
    obtain ⟨S', hS', hd'⟩ := hd ι S ε hε
    refine ⟨S', span_monotone_in_submodule_span_decomposition_and_domain_preservation ?_ hS', hd'⟩
    rintro _ ⟨x, a, hx, rfl⟩
    exact ⟨some ⟨(x, a), hx⟩, rfl⟩
  obtain ⟨χ, hχ, hk⟩ := finite_strict_complete_distance.homomorphism_extension_from_generators (M := W.M) (N := W.M) (U := truncated_scale W) (V := sub_from_option_shifted W)
    rfl rfl (fun a t => sup_equality_via_renaming W a t) hgen
  have h2 : ∀ (I : Finset pair_index_type_entropy_decomposition_determinant) (s : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (σ : Equiv.Perm pair_index_type_entropy_decomposition_determinant),
      (∀ (ω : coordinate_function_space pair_index_type_entropy_decomposition_determinant) (n : pair_index_type_entropy_decomposition_determinant), (s.1 ω (σ n) : ℕ) = ω n) → (∀ n ∈ I, σ n = pair_index_type_entropy_decomposition_determinant.pair_shift 0 n) →
      ∀ {κ : Type} [Fintype κ] (S : W.M.Sub κ), finset_cover W I S → χ.app κ S = (W.act.hom s).app κ S := by
    intro I s σ hs hσ κ _ S hS
    unfold finset_cover at hS
    induction hS with
    | gen hU =>
      obtain ⟨x, a, hx, rfl⟩ := hU
      have e : χ.app Unit ((W.F x).step a) = (W.F (x.support_image 0)).step a := hχ (some ⟨(x, a), ⟨I, hx⟩⟩)
      rw [e, W.morphism_act_step_compat s x a ⟨I, hx⟩, move_eq_shift_on_support hx hs hσ]
    | bot ι => rw [BotHomClass.map_bot, BotHomClass.map_bot]
    | inf _ _ ih_result_2 sub_equiv_mapped_2 => rw [InfHomClass.map_inf, InfHomClass.map_inf, ih_result_2, sub_equiv_mapped_2]
    | sup _ _ ih_result_2 sub_equiv_mapped_2 => rw [SupHomClass.map_sup, SupHomClass.map_sup, ih_result_2, sub_equiv_mapped_2]
    | map t _ ih => rw [χ.graded_component_homomorphism_compat, (W.act.hom s).graded_component_homomorphism_compat, ih]
    | comap t _ ih => rw [χ.reindex_t_app, (W.act.hom s).reindex_t_app, ih]
  refine ⟨χ, hk, h2, fun g κ _ S => ?_⟩
  have hg : finite_strict_complete_distance.preserves_length (W.act.hom g) := fun ι _ S => W.log_bound_invariant g ι S
  have hg' : finite_strict_complete_distance.preserves_length (W.act.hom (pair_shift g)) := fun ι _ S => W.log_bound_invariant (pair_shift g) ι S
  exact continuous_extension_uniqueness W (f := fun S => χ.app κ ((W.act.hom g).app κ S))
    (f' := fun S => (W.act.hom (pair_shift g)).app κ (χ.app κ S))
    (fun a b => by simp only [hk.D1_lt_d, hg.D1_lt_d]) (fun a b => by simp only [hk.D1_lt_d, hg'.D1_lt_d])
    (D := {S | W.sub_module_closure_inductive S}) (fun a ε hε => hd κ a ε hε) (fun b hb => hom_commutes_with_action_approximation_and_galois_module_lifting W χ h2 g hb) S

variable {W} (hd : approximation_by_small_measure W)

def chosen_homomorphism : W.M.tomatroid_structure_entropy_decomposition_determinant_4.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_4 := (exists_special_homomorphism W hd).choose

theorem chosen_hom_is_special : finite_strict_complete_distance.preserves_length (chosen_homomorphism hd) := (exists_special_homomorphism W hd).choose_spec.1

def apply_chosen_hom_to_element (y : W.M.F) : W.M.F := finite_strict_complete_distance.lift_filter_from_submodule (chosen_homomorphism hd) (fun A => chosen_hom_is_special hd Unit A) y

theorem chosen_hom_equals_smul {I S₀ : Finset pair_index_type_entropy_decomposition_determinant} {σ : Equiv.Perm pair_index_type_entropy_decomposition_determinant} {s : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant}
    (hs : ∀ (ω : coordinate_function_space pair_index_type_entropy_decomposition_determinant) (n : pair_index_type_entropy_decomposition_determinant), (s.1 ω (σ n) : ℕ) = ω n) (hσ : ∀ n ∈ I, σ n = pair_index_type_entropy_decomposition_determinant.pair_shift 0 n)
    (h_regulator_bound : ∀ n ∉ S₀, σ n = n) {y : W.M.F} (hy : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I y) : apply_chosen_hom_to_element hd y = s • y := by
  refine step_function_structure_entropy_decomposition_determinant.ext (funext fun a => ?_)
  simp only [apply_chosen_hom_to_element, finite_strict_complete_distance.isometry_step_commutes, admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, admissible_structure_entropy_decomposition_determinant.step_commutes_with_group_action_admissible_group_action]
  have hfix : ∀ (h : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (J : Finset pair_index_type_entropy_decomposition_determinant), Renaming h.1 J → Disjoint I J →
      (W.act.hom h).app Unit (y.step a) = y.step a := fun h J hh left_kernel_of_one_minus_eps => by
    have e := congrArg (fun z : W.M.F => z.step a) (hy h J hh left_kernel_of_one_minus_eps)
    simpa only [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, admissible_structure_entropy_decomposition_determinant.step_commutes_with_group_action_admissible_group_action] using e
  refine valued_lattice.edist_eq_zero_implies_eq (le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (valued_lattice.dist_nonneg_modular_lattice_metric _ _))
  obtain ⟨S', hS', hZS⟩ := hd Unit (y.step a) (ε / 2) (half_pos hε)
  obtain ⟨K', hK'⟩ := exists_finset_satisfying_predicate W hS'
  obtain ⟨σ', s', S₁, hs', hσ', hS₁⟩ := exists_shift_extending_finset (K' ∪ I)
  have hcp : (chosen_homomorphism hd).app Unit S' = (W.act.hom s').app Unit S' :=
    (exists_special_homomorphism W hd).choose_spec.2.1 (K' ∪ I) s' σ' hs' hσ' S' (monotone_in_finset W Finset.subset_union_left hK')
  have left_kernel_of_one_minus_eps : Renaming (s⁻¹ * s').1 ((S₀ ∪ S₁) \ I) :=
    renaming_composition_shift_renaming_support_properties hs hs' (fun n hn => (hσ' n (Finset.mem_union_right _ hn)).trans (hσ n hn).symm) h_regulator_bound hS₁
  have hss : (W.act.hom s').app Unit (y.step a) = (W.act.hom s).app Unit (y.step a) := by
    calc (W.act.hom s').app Unit (y.step a) = (W.act.hom (s * (s⁻¹ * s'))).app Unit (y.step a) := by
          rw [mul_inv_cancel_left]
      _ = (W.act.hom s).app Unit (y.step a) := by rw [W.act.mul, hfix _ _ left_kernel_of_one_minus_eps Finset.disjoint_sdiff]
  have hka : finite_strict_complete_distance.preserves_length (W.act.hom s') := fun ι _ S => W.log_bound_invariant s' ι S
  calc valued_lattice.D1_lt_d ((chosen_homomorphism hd).app Unit (y.step a)) ((W.act.hom s).app Unit (y.step a))
      ≤ valued_lattice.D1_lt_d ((chosen_homomorphism hd).app Unit (y.step a)) ((chosen_homomorphism hd).app Unit S') +
        valued_lattice.D1_lt_d ((chosen_homomorphism hd).app Unit S') ((W.act.hom s).app Unit (y.step a)) := valued_lattice.edist_triangle_inequality _ _ _
    _ = valued_lattice.D1_lt_d (y.step a) S' + valued_lattice.D1_lt_d S' (y.step a) := by
        rw [(chosen_hom_is_special hd).D1_lt_d, hcp, ← hss, hka.D1_lt_d]
    _ < 0 + ε := by rw [valued_lattice.dist_comm_modular_lattice_metric_3 S']; linarith

theorem exists_group_element_for_finset (I : Finset pair_index_type_entropy_decomposition_determinant) : ∃ g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant, ∀ y : W.M.F, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I y → apply_chosen_hom_to_element hd y = g • y := by
  obtain ⟨σ, s, S₀, hs, hσ, h_regulator_bound⟩ := exists_shift_extending_finset I
  exact ⟨s, fun y hy => chosen_hom_equals_smul hd hs hσ h_regulator_bound hy⟩

theorem equivariant_map_commutes_with_smul_approximation_and_galois_module_lifting (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (y : W.M.F) : apply_chosen_hom_to_element hd (g • y) = pair_shift g • apply_chosen_hom_to_element hd y := by
  refine step_function_structure_entropy_decomposition_determinant.ext (funext fun a => ?_)
  simp only [apply_chosen_hom_to_element, finite_strict_complete_distance.isometry_step_commutes, admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, admissible_structure_entropy_decomposition_determinant.step_commutes_with_group_action_admissible_group_action]
  exact (exists_special_homomorphism W hd).choose_spec.2.2 g (y.step a)

theorem span_image_preservation {I : Finset pair_index_type_entropy_decomposition_determinant} {y : W.M.F} (hy : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I y) :
    renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (I.image (pair_index_type_entropy_decomposition_determinant.pair_shift 0)) (apply_chosen_hom_to_element hd y) := by
  obtain ⟨σ, s, S₀, hs, hσ, h_regulator_bound⟩ := exists_shift_extending_finset I
  rw [chosen_hom_equals_smul hd hs hσ h_regulator_bound hy]
  intro g I' hg hd'
  have hk : Renaming (s⁻¹ * g * s).1 (I'.image σ.symm) := conjugate_renaming hs hg
  have hdisj : Disjoint I (I'.image σ.symm) := by
    rw [Finset.disjoint_left]
    intro n hn hn'
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn'
    exact Finset.disjoint_left.1 hd' (Finset.mem_image_of_mem (pair_index_type_entropy_decomposition_determinant.pair_shift 0) hn)
      (by rw [← hσ _ hn, σ.apply_symm_apply]; exact hm)
  calc g • s • y = s • (s⁻¹ * g * s) • y := by
        rw [smul_smul, smul_smul]
        congr 1
        group
    _ = s • y := by rw [hy _ _ hk hdisj]

end spectral_character_approximation.matroid_extension
