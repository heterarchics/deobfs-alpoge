module

public import Proofs.renaming_dependent_functions

import Proofs.agreement_on_index_sets

@[expose] public section

open MeasureTheory

open scoped BigOperators

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds

variable {Γ Δ Θ : Type}

namespace independent_family_measure

theorem is_iff_ker_eq_independent_family_measure_3 {J : Finset pair_index_type_entropy_decomposition_determinant} {E : product_finite_type → Γ} :
    (partition_block.identity_basis J).Is E ↔ Setoid.ker E = rescaled_eta J := Iff.rfl

theorem is_implies_depends_on_independent_family_measure_3 {J : Finset pair_index_type_entropy_decomposition_determinant} {E : product_finite_type → Γ} (h : (partition_block.identity_basis J).Is E) : DependsOn E
    (J : Set pair_index_type_entropy_decomposition_determinant) := by
  intro x y hxy
  have existence_of_differentiable_determinant_function : (rescaled_eta J) x y := funext fun n : J => hxy n n.2
  rwa [← is_iff_ker_eq_independent_family_measure_3.mp h] at existence_of_differentiable_determinant_function

theorem is_and_card_implies_surjective_independent_family_measure_3 [Fintype Γ] {J : Finset pair_index_type_entropy_decomposition_determinant} {E : product_finite_type → Γ} (h : (partition_block.identity_basis J).Is E)
    (card : Fintype.card (dependent_fin_family_type J) = Fintype.card Γ) : uniform_random_variable E := by
  let f : dependent_fin_family_type J → Γ := fun x => E (extend_fin_fun J x)
  have hf : Function.Injective f := fun x y hxy => by
    have h_mem_t_3 : coordinate_projection_probabilistic_independence_bounds J (extend_fin_fun J x) = coordinate_projection_probabilistic_independence_bounds J (extend_fin_fun J y) := (is_iff_ker_eq_independent_family_measure_3.mp h ▸ hxy : rescaled_eta J _ _)
    rwa [left_inverse_of, left_inverse_of] at h_mem_t_3
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, card⟩)
  have q_exists : E = fun ω => e (coordinate_projection_probabilistic_independence_bounds J ω) := funext fun ω => (depends_on_preserved_under (is_implies_depends_on_independent_family_measure_3 h) ω).symm
  exact q_exists ▸ indep_equiv_map (indep_finset_family J) e

theorem card_singleton_partition {q : ℕ} (hq : 2 ≤ q) (l : ℕ) : Fintype.card (dependent_fin_family_type {index_split q l}) = q := by
  simp; exact Nat.sub_add_cancel hq

theorem exists_disjoint_partition_of_cardinality (I : Finset pair_index_type_entropy_decomposition_determinant) {q : ℕ} (hq : 0 < q) :
    ∃ J : Finset pair_index_type_entropy_decomposition_determinant, Disjoint I J ∧ Fintype.card (dependent_fin_family_type J) = q := by
  rcases Nat.lt_or_ge q 2 with h | h
  · exact ⟨∅, Finset.disjoint_empty_right I, by simp; omega⟩
  · exact ⟨{index_split q ((I.image Prod.snd).sup id + 1)}, Finset.disjoint_singleton_right.mpr fun hmem =>
      Nat.not_succ_le_self _ (Finset.le_sup (f := id) (Finset.mem_image_of_mem Prod.snd hmem)),
      card_singleton_partition h _⟩

end independent_family_measure

theorem exists_power_r_divisors (Γ : Type) [Fintype Γ] [Nonempty Γ] (I : Finset pair_index_type_entropy_decomposition_determinant) :
    ∃ (E : product_finite_type → Γ) (J : Finset pair_index_type_entropy_decomposition_determinant), Disjoint I J ∧ uniform_random_variable E ∧ (partition_block.identity_basis J).Is E := by
  obtain ⟨J, hIJ, hcard⟩ := independent_family_measure.exists_disjoint_partition_of_cardinality I (Fintype.card_pos (α := Γ))
  let e : independent_family_measure.dependent_fin_family_type J ≃ Γ := Fintype.equivOfCardEq hcard
  have his : (partition_block.identity_basis J).Is fun ω => e (coordinate_projection_probabilistic_independence_bounds J ω) :=
    independent_family_measure.is_iff_ker_eq_independent_family_measure_3.mpr (by ext x y; exact e.injective.eq_iff)
  exact ⟨_, J, hIJ, independent_family_measure.is_and_card_implies_surjective_independent_family_measure_3 his hcard, his⟩

theorem exists_independent_rename (Γ : Type) [Fintype Γ] [Nonempty Γ] {Z : product_finite_type → Δ} (h : Loc Z) :
    ∃ E : product_finite_type → Γ, uniform_random_variable E ∧ Indep E Z := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨E, J, hIJ, hunif, his⟩ := exists_power_r_divisors Γ I
  exact ⟨E, hunif, indep_of_disjoint_index_sets (independent_family_measure.is_implies_depends_on_independent_family_measure_3 his) hI hIJ.symm⟩

namespace independent_family_measure

theorem card_filter_mul_eq_card_and {X : Type} [Fintype X]
    (p q : X → Prop) [Fintype {x // p x}] [Nonempty {x // p x}] :
    gl_index_type.probability_x (fun x : {x // p x} => q x) * gl_index_type.probability_x p = gl_index_type.probability_x fun x => q x ∧ p x := by
  classical
  have hpos := (Fintype.card_pos (α := { x // p x })).ne'
  unfold gl_index_type.probability_x
  rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_subtype,
    Fintype.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter p q).trans
      (Equiv.subtypeEquivRight fun _ => and_comm))]
  field_simp

private theorem probability_depends_on_restriction {Z : product_finite_type → Δ} {I : Finset pair_index_type_entropy_decomposition_determinant} (h : DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant))
    (P : Δ → Prop) :
    probability_x (fun ω => P (Z ω)) = gl_index_type.probability_x fun x : dependent_fin_family_type I => P (Z (extend_fin_fun I x)) := by
  rw [prob_eq_finite_sum fun ω ω' hh => congrArg P (h hh)]; unfold approx_probability; congr 1

private theorem setoid_ker_agree_on_predicate {p : pair_index_type_entropy_decomposition_determinant → Prop} {ω ω' : product_finite_type} :
    Setoid.ker (fun (ω : product_finite_type) (n : {n // p n}) => ω n) ω ω' ↔ ∀ n, p n → ω n = ω' n :=
  Setoid.ker_def.trans (funext_iff.trans ⟨fun h n hn => h ⟨n, hn⟩, fun h n => h n n.2⟩)

theorem exists_independent_complement_rename {Z' : product_finite_type → Δ} {E : product_finite_type → Θ} (h' : Loc Z') (hE : Loc E) (I : Finset pair_index_type_entropy_decomposition_determinant) :
    ∃ (φ : Set.range E → product_finite_type → Δ) (J : Finset pair_index_type_entropy_decomposition_determinant), Disjoint I J ∧
        (∀ e, DependsOn (φ e) (J : Set pair_index_type_entropy_decomposition_determinant)) ∧
      ∀ e z, probability_x (fun ω => φ e ω = z) * probability_x (fun ω => E ω = e) = probability_x fun ω => Z' ω = z ∧ E ω = e := by
  classical
  have : Fintype (Set.range E) := (Loc.step_property_implies_finite_step_range hE).fintype
  obtain ⟨K, hK⟩ := Loc.shifted_pair h' hE
  have energy_eq : DependsOn E (K : Set pair_index_type_entropy_decomposition_determinant) := fun _ _ h => congrArg Prod.snd (hK h)
  have _ : ∀ e : Set.range E, Nonempty {x : dependent_fin_family_type K // E (extend_fin_fun K x) = e} :=
    fun ⟨_, ω, he⟩ => ⟨⟨coordinate_projection_probabilistic_independence_bounds K ω, (depends_on_preserved_under energy_eq ω).trans he⟩⟩
  obtain ⟨T, J, hIJ, hT, h_bilinear_action⟩ := exists_power_r_divisors
    ((e : Set.range E) → {x : dependent_fin_family_type K // E (extend_fin_fun K x) = e}) I
  refine ⟨fun e ω => Z' (extend_fin_fun K (T ω e).1), J, hIJ, fun e ω ω' h => congrArg
    (fun t => Z' (extend_fin_fun K (t e).1)) (is_implies_depends_on_independent_family_measure_3 h_bilinear_action h), fun e z => ?_⟩
  rw [probability_of_preimage (((indep_pi_iff (E := fun α ω => T ω α)).1 hT).1 e)
      (fun x => Z' (extend_fin_fun K x.1) = z),
    probability_depends_on_restriction energy_eq (· = e.1), probability_depends_on_restriction (Z := shifted_pair Z' E) hK (fun c => c.1 = z ∧ c.2 = e.1)]
  convert card_filter_mul_eq_card_and (fun x => E (extend_fin_fun K x) = e.1) (fun x => Z' (extend_fin_fun K x) = z) using 2

end independent_family_measure

theorem conditionally_independent.equiv_basis_exists {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} {E : product_finite_type → Θ} (h : conditionally_independent Z Z' E)
    (hE : measurable_wrt E Z)
    {I : Finset pair_index_type_entropy_decomposition_determinant} (hI : DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant)) : ∃ (g : equiv_relabeling_as_monodromy_matrix) (I₁ : Finset pair_index_type_entropy_decomposition_determinant),
        Disjoint I I₁ ∧
      loc_action g Z = Z ∧ measurable_wrt (loc_action g Z') (shifted_pair E (coordinate_projection_probabilistic_independence_bounds I₁)) := by
  obtain ⟨one_point_weighted_sum_probabilistic_independence_bounds, hZ', h_k_exists_2, h_nilpotent_3⟩ := h
  obtain ⟨φ, J, hIJ, h_subset_product_empty, hφ⟩ := independent_family_measure.exists_independent_complement_rename hZ' h_k_exists_2 I
  let Y : product_finite_type → Δ := fun ω => φ ⟨E ω, ω, rfl⟩ ω
  have hY : measurable_wrt Y (shifted_pair E (coordinate_projection_probabilistic_independence_bounds J)) := fun ω ω' h => by
    have he : (⟨E ω, ω, rfl⟩ : Set.range E) = ⟨E ω', ω', rfl⟩ := Subtype.ext (congrArg Prod.fst h)
    exact (congrArg (φ · ω) he).trans (h_subset_product_empty _ fun n hn => congrFun (congrArg Prod.snd h) ⟨n, hn⟩)
  suffices analyticity_hyp : vector_disagreement_negligible (shifted_pair Z Z') (shifted_pair Z Y) by
    obtain ⟨g, hg, hg'⟩ := independent_family_measure.conj_pair_local (Loc.shifted_pair one_point_weighted_sum_probabilistic_independence_bounds hZ')
      (Loc.shifted_pair one_point_weighted_sum_probabilistic_independence_bounds (Loc.pair_relation_base (Loc.shifted_pair h_k_exists_2 (independent_family_measure.reindex_is_local J)) hY)) analyticity_hyp
    exact ⟨g, J, hIJ, hg, hg' ▸ hY⟩
  rintro ⟨a, z⟩
  obtain ⟨omega_singleton, rfl⟩ | ha := em (∃ ω, Z ω = a)
  swap
  · rw [independent_family_measure.probability_of_false_event fun ω h => ha ⟨ω, congrArg Prod.fst h⟩,
      independent_family_measure.probability_of_false_event fun ω h => ha ⟨ω, congrArg Prod.fst h⟩]
  set e : Set.range E := ⟨E omega_singleton, omega_singleton, rfl⟩
  have tau_im_bound : ∀ ω, Z ω = Z omega_singleton → Y ω = φ e ω :=
    fun ω h => congrArg (φ · ω) (Subtype.ext (hE ω omega_singleton h) : (⟨E ω, ω, rfl⟩ : Set.range E) = e)
  have hleft : (probability_x fun ω => shifted_pair Z Z' ω = (Z omega_singleton, z)) =
      probability_x fun ω => Z ω = Z omega_singleton ∧ Z' ω = z ∧ E ω = E omega_singleton := independent_family_measure.probability_congr fun ω =>
    ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h, hE ω omega_singleton (congrArg Prod.fst h)⟩,
      fun h => Prod.ext h.1 h.2.1⟩
  have hright : (probability_x fun ω => shifted_pair Z Y ω = (Z omega_singleton, z)) =
      (probability_x fun ω => Z ω = Z omega_singleton) * probability_x fun ω => φ e ω = z := by
    rw [← independent_family_measure.independent_events_factor (A := fun ω => Z ω = Z omega_singleton)
      (fun ω ω' h => congrArg (· = Z omega_singleton) (hI h)) (fun ω ω' h => congrArg (· = z) (h_subset_product_empty _ h)) hIJ]
    exact independent_family_measure.probability_congr fun ω => ⟨fun h => ⟨congrArg Prod.fst h,
      (tau_im_bound ω (congrArg Prod.fst h)).symm.trans (congrArg Prod.snd h)⟩,
        fun h => Prod.ext h.1 ((tau_im_bound ω h.1).trans h.2)⟩
  have h_pow_le_e : (probability_x fun ω => Z ω = Z omega_singleton) = probability_x fun ω => Z ω = Z omega_singleton ∧ E ω = E omega_singleton :=
    independent_family_measure.probability_congr fun ω => ⟨fun h => ⟨h, hE ω omega_singleton h⟩, And.left⟩
  rw [hleft, hright, h_pow_le_e]
  refine mul_right_cancel₀ (?_ : 0 < probability_x fun ω => E ω = E omega_singleton).ne' ?_
  · exact independent_family_measure.prob_positive_if_holds (Loc.comp h_k_exists_2 (· = E omega_singleton)) rfl
  rw [h_nilpotent_3, ← hφ e z, mul_assoc]

namespace independent_family_measure

theorem is_preserved_under_move {B : partition_block} {Z : product_finite_type → Γ} (h : B.Is Z) (g : equiv_relabeling_as_monodromy_matrix) : (B.move g).Is (loc_action g Z) :=
  (ker_action_eq_move g Z).trans (congrArg _ h)

theorem preserved_under_move_independent_family_measure_2 {B : partition_block} {Z : product_finite_type → Γ} (h : B.kernel_refines_block_move Z) (g : equiv_relabeling_as_monodromy_matrix) : (B.move g).kernel_refines_block_move (loc_action g Z) :=
  ((tree_node_tree_pullback_submodule.move_le_iff_le g.1).2 h).trans_eq (ker_action_eq_move g Z).symm

theorem preserved_under_move_independent_family_measure_3 {B : partition_block} {Z : product_finite_type → Γ} (h : B.is_compatible_with Z) (g : equiv_relabeling_as_monodromy_matrix) :
    (B.move g).is_compatible_with (loc_action g Z) :=
  ⟨Loc.loc_action h.1 g, ((tree_node_tree_pullback_submodule.move_le_iff_le g.1).2 h.2).trans_eq (ker_action_eq_move g Z).symm⟩

theorem move_inverse_eq_default (B : partition_block) : B.move B.g⁻¹ = partition_block.identity_basis B.I :=
  congrArg (fun g => (⟨g, B.I⟩ : partition_block)) (inv_mul_cancel B.g)

theorem disjoint_dependence_implies_independence {I J : Finset pair_index_type_entropy_decomposition_determinant} (hd : Disjoint I J) {Z : product_finite_type → Γ}
    (h : DependsOn Z (J : Set pair_index_type_entropy_decomposition_determinant)) :
    (partition_block.identity_basis I).is_compatible_with Z :=
  ⟨⟨J, h⟩, fun {_ _} h' => Setoid.ker_def.2 (h fun n hn =>
    setoid_ker_agree_on_predicate.1 h' n (Finset.disjoint_right.1 hd hn))⟩

theorem sigma_algebra_disjoint_decomposition {I J : Finset pair_index_type_entropy_decomposition_determinant} (hd : Disjoint I J) : sqrt_2 I = rescaled_eta J ⊓ sqrt_2 (I ∪ J) := by
  ext ω ω'
  unfold sqrt_2 rescaled_eta
  rw [Setoid.inf_iff_and, setoid_ker_agree_on_predicate, setoid_ker_agree_on_predicate, setoid_ker_agree_on_predicate]
  refine ⟨fun h => ⟨fun n hn => h n (Finset.disjoint_right.1 hd hn),
    fun n hn => h n fun hI => hn (Finset.mem_union_left J hI)⟩, fun ⟨left_kernel_of_one_minus_eps, hIJ'⟩ n hn => ?_⟩
  exact if disjoint_not_mem : n ∈ J then left_kernel_of_one_minus_eps n disjoint_not_mem else hIJ' n (Finset.notMem_union.2 ⟨hn, disjoint_not_mem⟩)

private theorem range_implies_nonempty {Γ : Type} (Z : product_finite_type → Γ) : Nonempty Γ :=
  ⟨Z fun n => ⟨0, lt_of_lt_of_le two_pos (class_with_size_at_least_two.two_le n)⟩⟩

private theorem renaming_fixes_sigma_algebra {g : Equiv.Perm product_finite_type} {K : Finset pair_index_type_entropy_decomposition_determinant} (hg : Renaming g K) :
    tree_node_tree_pullback_submodule.move g (sqrt_2 K) = sqrt_2 K := by
  have e ω : sqrt_2 K ω (g.symm ω) := by simpa using hg.1 (g.symm ω)
  exact Setoid.ext fun ω ω' => ⟨fun h => ((e ω).trans h).trans ((sqrt_2 K).symm' (e ω')),
    fun h => ((sqrt_2 K).symm' (e ω)).trans (h.trans (e ω'))⟩

private theorem default_block_is_of_renamed {B : partition_block} {Z : product_finite_type → Γ} (h : B.Is Z) : (partition_block.identity_basis B.I).Is
    (loc_action B.g⁻¹ Z) := by
  simpa [move_inverse_eq_default] using is_preserved_under_move h B.g⁻¹

theorem exists_rename_between_independent_blocks [Fintype Γ] {I J : Finset pair_index_type_entropy_decomposition_determinant} (hd : Disjoint I J) {X Y : product_finite_type → Γ}
    (hX : (partition_block.identity_basis I).Is X) (hY : (partition_block.identity_basis J).Is Y) (prob_indep_bound_2 : uniform_random_variable X) (h_indep_19 : uniform_random_variable Y) :
    ∃ g : equiv_relabeling_as_monodromy_matrix, loc_action g Y = X ∧ (sqrt_2 J).move g.1 = sqrt_2 I := by
  obtain ⟨dX, imaginary_part_det⟩ := And.intro (is_implies_depends_on_independent_family_measure_3 hX) (is_implies_depends_on_independent_family_measure_3 hY)
  obtain ⟨g, hg, e⟩ := conj (span_depends_on imaginary_part_det dX)
    ((span_depends_on dX imaginary_part_det).mono (Finset.coe_subset.2 (Finset.union_comm I J).le))
    (measurable_pair_preservation (indep_of_disjoint_index_sets imaginary_part_det dX hd.symm) (indep_of_disjoint_index_sets dX imaginary_part_det hd)
      (independent_implies_2 h_indep_19 prob_indep_bound_2) (independent_implies_2 prob_indep_bound_2 h_indep_19))
  have teichmuller_lift_zero_teichmuller_lift_aggregation : loc_action g X = Y := funext fun ω => congrArg Prod.snd (congrFun e ω)
  refine ⟨g, funext fun ω => congrArg Prod.fst (congrFun e ω), ?_⟩
  rw [sigma_algebra_disjoint_decomposition hd.symm, show ∀ A B : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant, tree_node_tree_pullback_submodule.move (↑g) (A ⊓ B) =
    tree_node_tree_pullback_submodule.move ↑g A ⊓ tree_node_tree_pullback_submodule.move ↑g B from fun _ _ => Setoid.ext fun _ _ => Iff.rfl,
    ← is_iff_ker_eq_independent_family_measure_3.1 hX, ← ker_action_eq_move, teichmuller_lift_zero_teichmuller_lift_aggregation, is_iff_ker_eq_independent_family_measure_3.1 hY, renaming_fixes_sigma_algebra hg, Finset.union_comm J I,
    ← sigma_algebra_disjoint_decomposition hd]

theorem exists_move_preserving_invariant [Fintype Γ] {B B' : partition_block} {X Y : product_finite_type → Γ} (hX : B.Is X)
    (hY : B'.Is Y) (prob_indep_bound_2 : uniform_random_variable X)
    (h_indep_19 : uniform_random_variable Y) : ∃ g : equiv_relabeling_as_monodromy_matrix, loc_action g Y = X ∧ (B'.move g).block_to_move_alt = B.block_to_move_alt := by
  have := independent_family_measure.range_implies_nonempty X
  obtain ⟨E, K, hK, sub_zero_one, hE⟩ := exists_power_r_divisors Γ (B.I ∪ B'.I)
  obtain ⟨g₁, e₁, c₁⟩ := exists_rename_between_independent_blocks (Finset.disjoint_union_left.1 hK).2.symm
    hE (default_block_is_of_renamed hY) sub_zero_one (uniform_random_variable.loc_action h_indep_19 B'.g⁻¹)
  obtain ⟨g₂, e₂, c₂⟩ := exists_rename_between_independent_blocks (Finset.disjoint_union_left.1 hK).1
    (default_block_is_of_renamed hX) hE (uniform_random_variable.loc_action prob_indep_bound_2 B.g⁻¹) sub_zero_one
  refine ⟨B.g * g₂ * g₁ * B'.g⁻¹, ?_, ?_⟩
  · simp only [rename_mul, e₁, e₂, rename_involutive]
  · change tree_node_tree_pullback_submodule.move (↑(B.g * g₂ * g₁ * B'.g⁻¹ * B'.g)) (sqrt_2 B'.I) = tree_node_tree_pullback_submodule.move (↑B.g) (sqrt_2 B.I)
    rw [inv_mul_cancel_right, ← c₂, ← c₁]; rfl

theorem union_eq_inf (I J : Finset pair_index_type_entropy_decomposition_determinant) : rescaled_eta (I ∪ J) = rescaled_eta I ⊓ rescaled_eta J := by
  ext ω ω'
  unfold rescaled_eta
  simp only [Setoid.inf_iff_and, Setoid.ker_def, funext_iff, Subtype.forall, Finset.mem_union,
    or_imp, forall_and]

end independent_family_measure

theorem Indep.indep_implies_exists_basis {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ}
    (h : Indep Z Z') : ∃ B : partition_block, B.kernel_refines_block_move Z ∧ B.is_compatible_with Z' := by
  obtain ⟨one_point_weighted_sum_probabilistic_independence_bounds, hZ', -⟩ := id h
  obtain ⟨g₁, I₁, -, h₁⟩ := independent_family_measure.local_implies_disjoint_dependent one_point_weighted_sum_probabilistic_independence_bounds ∅
  obtain ⟨g₂, I₂, hI, h₂⟩ := independent_family_measure.local_implies_disjoint_dependent hZ' I₁
  have hi := indep_of_disjoint_index_sets h₁ h₂ hI
  obtain ⟨g, e₁, e₂⟩ := independent_family_measure.conj_pair_local (Loc.shifted_pair hi.1 hi.2.1) (Loc.shifted_pair one_point_weighted_sum_probabilistic_independence_bounds hZ')
    (independent_family_measure.measurable_pair_preservation hi h (independent_family_measure.loc_implies_measurable_transform one_point_weighted_sum_probabilistic_independence_bounds g₁)
      (independent_family_measure.loc_implies_measurable_transform hZ' g₂))
  have h_main_implication_2 : (partition_block.identity_basis I₁).kernel_refines_block_move (probabilistic_independence_bounds.loc_action g₁ Z) := fun _ _ hω => h₁ fun i hi =>
      congrFun hω ⟨i, hi⟩
  exact ⟨partition_block.move g (partition_block.identity_basis I₁), e₁ ▸ independent_family_measure.preserved_under_move_independent_family_measure_2 h_main_implication_2 g,
    e₂ ▸ independent_family_measure.preserved_under_move_independent_family_measure_3 (independent_family_measure.disjoint_dependence_implies_independence hI h₂) g⟩

theorem uniform_random_variable.indep_implies_exists_basis [Fintype Γ] {E : product_finite_type → Γ} {Z : product_finite_type → Δ} (hE : uniform_random_variable E) (h : Indep E Z) :
    ∃ B : partition_block, B.Is E ∧ B.is_compatible_with Z := by
  obtain ⟨h_log_bound_16, ⟨I, hI⟩, -⟩ := id h
  have := independent_family_measure.range_implies_nonempty E
  obtain ⟨E₀, J, hIJ, h_disjoint_surj_4, left_kernel_of_one_minus_eps⟩ := exists_power_r_divisors Γ I
  have corrected_q_module_map := independent_family_measure.is_implies_depends_on_independent_family_measure_3 left_kernel_of_one_minus_eps
  obtain ⟨g, e₁, e₂⟩ := independent_family_measure.conj_pair_local (Loc.shifted_pair ⟨J, corrected_q_module_map⟩ ⟨I, hI⟩) (Loc.shifted_pair h_log_bound_16 ⟨I, hI⟩)
    (independent_family_measure.measurable_pair_preservation (indep_of_disjoint_index_sets corrected_q_module_map hI hIJ.symm) h
      (independent_family_measure.independent_implies_2 h_disjoint_surj_4 hE) fun _ => rfl)
  exact ⟨partition_block.move g (partition_block.identity_basis J), e₁ ▸ independent_family_measure.is_preserved_under_move left_kernel_of_one_minus_eps g,
    e₂ ▸ independent_family_measure.preserved_under_move_independent_family_measure_3 (independent_family_measure.disjoint_dependence_implies_independence hIJ.symm hI) g⟩

theorem partition_block.decompose_finsupp_low_high [Fintype Γ] [Fintype Δ] {B : partition_block} {E : product_finite_type → Γ} {E' : product_finite_type → Δ}
    (h : B.Is (shifted_pair E E'))
    (hu : uniform_random_variable (shifted_pair E E')) : ∃ B₁ B₂, B.matrix_split_data B₁ B₂ ∧ B₁.Is E ∧ B₂.Is E' := by
  obtain ⟨_, _⟩ : Nonempty Γ ∧ Nonempty Δ :=
      ⟨independent_family_measure.range_implies_nonempty E, independent_family_measure.range_implies_nonempty E'⟩
  obtain ⟨E₁, J₁, -, u₁, h₁⟩ := exists_power_r_divisors Γ ∅
  obtain ⟨E₂, J₂, left_kernel_of_one_minus_eps, sum_problem_instance_parameters, h₂⟩ := exists_power_r_divisors Δ J₁
  have h₁₂ : (partition_block.identity_basis (J₁ ∪ J₂)).Is (shifted_pair E₁ E₂) := by
    rw [independent_family_measure.is_iff_ker_eq_independent_family_measure_3, independent_family_measure.union_eq_inf,
      ← independent_family_measure.is_iff_ker_eq_independent_family_measure_3.1 h₁, ← independent_family_measure.is_iff_ker_eq_independent_family_measure_3.1 h₂]
    exact Setoid.ext fun _ _ => Prod.ext_iff
  have u₁₂ := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨u₁, sum_problem_instance_parameters, indep_of_disjoint_index_sets
    (independent_family_measure.is_implies_depends_on_independent_family_measure_3 h₁) (independent_family_measure.is_implies_depends_on_independent_family_measure_3 h₂) left_kernel_of_one_minus_eps⟩
  obtain ⟨g, e, c⟩ := independent_family_measure.exists_move_preserving_invariant h h₁₂ hu u₁₂
  have e₁ : loc_action g E₁ = E := funext fun ω => congrArg Prod.fst (congrFun e ω)
  have e₂ : loc_action g E₂ = E' := funext fun ω => congrArg Prod.snd (congrFun e ω)
  exact ⟨_, _, ⟨g * 1, J₁, J₂, left_kernel_of_one_minus_eps, rfl, rfl, rfl, rfl,
    h ▸ e ▸ independent_family_measure.is_preserved_under_move h₁₂ g, c.symm⟩,
    e₁ ▸ independent_family_measure.is_preserved_under_move h₁ g, e₂ ▸ independent_family_measure.is_preserved_under_move h₂ g⟩

theorem partition_block.Is.depends_on {B : partition_block} {Z : product_finite_type → Γ} (h : B.Is Z) : Loc Z := by
  rw [← independent_family_measure.rename_involutive B.g Z]
  exact Loc.loc_action ⟨B.I, independent_family_measure.is_implies_depends_on_independent_family_measure_3 (independent_family_measure.default_block_is_of_renamed h)⟩ B.g

private theorem size_of {q : ℕ} (hq : 2 ≤ q) (k : ℕ) : class_with_size_at_least_two.size (index_split q k) = q :=
  show q - 2 + 2 = q by omega

theorem is_probabilistic_independence_bounds_3 {q : ℕ} (hq : 2 ≤ q) (l : ℕ) : (partition_block.identity_basis {index_split q l}).Is (crt_push_filter q l) := by
  refine independent_family_measure.is_iff_ker_eq_independent_family_measure_3.2 (Setoid.ext fun ω ω' => ?_)
  unfold rescaled_eta
  simp [crt_push_filter, Setoid.ker_def, funext_iff, ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt ((Fin.isLt _).trans_eq (size_of hq _)), Fin.val_inj]

private theorem is_indexed_family {q : ℕ} (hq : 2 ≤ q) {σ : Type} [Fintype σ] (i : σ ↪ ℕ) :
    (partition_block.identity_basis (Finset.univ.image fun α => index_split q (i α))).Is fun ω α => crt_push_filter q (i α) ω := by
  refine independent_family_measure.is_iff_ker_eq_independent_family_measure_3.2 (Setoid.ext fun ω ω' => ?_)
  unfold rescaled_eta
  simp [crt_push_filter, Setoid.ker_def, funext_iff, ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt ((Fin.isLt _).trans_eq (size_of hq _)), Fin.val_inj]

theorem a_measurable {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {σ : Type} [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ) :
    uniform_random_variable fun ω α => crt_push_filter q (i α) ω := by
  refine independent_family_measure.is_and_card_implies_surjective_independent_family_measure_3 (is_indexed_family hq i) ?_
  simp only [Fintype.card_pi, ZMod.card, Fintype.card_fin]
  rw [Finset.prod_coe_sort _ class_with_size_at_least_two.size,
    Finset.prod_image (g := fun α => index_split q (i α)) fun _ _ _ _ h => i.injective (Prod.mk.inj h).2]
  simp [size_of hq]

theorem partition_block.exists_move_matching_indexed_family {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {σ : Type} [Fintype σ] [DecidableEq σ] {B : partition_block}
    {E : σ → product_finite_type → ZMod q} (hB : B.Is fun ω α => E α ω) (hE : uniform_random_variable fun ω α => E α ω) (i : σ ↪ ℕ) :
    ∃ g : equiv_relabeling_as_monodromy_matrix, (∀ α, loc_action g (crt_push_filter q (i α)) = E α) ∧
      (partition_block.mk g (Finset.univ.image fun α => index_split q (i α))).block_to_move_alt = B.block_to_move_alt := by
  obtain ⟨g, hg, hcov⟩ := independent_family_measure.exists_move_preserving_invariant hB (is_indexed_family hq i) hE
      (a_measurable hq i)
  exact ⟨g, fun α => funext fun ω => congrFun (congrFun hg ω) α, by
      simpa [partition_block.move, partition_block.identity_basis] using hcov⟩

end entropy_decomposition_determinant.probabilistic_independence_bounds
