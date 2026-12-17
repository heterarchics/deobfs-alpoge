module
public import Proofs.renaming_fixes_perm

@[expose] public section

open scoped BigOperators
noncomputable section
namespace spectral_character_approximation.matrix_word_data.renaming_permutation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

section Metric

variable {X : Type} [MetricSpace X] [MulAction equiv_relabeling_as_monodromy_matrix X] [IsIsometricSMul equiv_relabeling_as_monodromy_matrix X]

theorem dist_smul_inv_eq_smul (c : equiv_relabeling_as_monodromy_matrix) (u : X) : dist (c⁻¹ • u) u = dist (c • u) u := by
  calc dist (c⁻¹ • u) u = dist (c • c⁻¹ • u) (c • u) := (dist_smul c (c⁻¹ • u) u).symm
    _ = dist u (c • u) := by rw [smul_inv_smul]
    _ = dist (c • u) u := dist_comm _ _

theorem dist_conjugate_bound (ς b : equiv_relabeling_as_monodromy_matrix) {u : X} (hb : b • u = u) : dist ((ς * b * ς⁻¹) • u) u ≤ 2 * dist (ς • u) u := by
  have e1 : dist ((ς * b * ς⁻¹) • u) (ς • u) = dist (ς⁻¹ • u) u := by
    rw [mul_smul, mul_smul, dist_smul]
    calc dist (b • ς⁻¹ • u) u = dist (b • ς⁻¹ • u) (b • u) := by rw [hb]
      _ = dist (ς⁻¹ • u) u := dist_smul b (ς⁻¹ • u) u
  calc dist ((ς * b * ς⁻¹) • u) u ≤ dist ((ς * b * ς⁻¹) • u) (ς • u) + dist (ς • u) u := dist_triangle _ _ _
    _ = 2 * dist (ς • u) u := by rw [e1, dist_smul_inv_eq_smul]; ring

theorem dist_commutator_bound (π c : equiv_relabeling_as_monodromy_matrix) {u : X} (hπ : π • u = u) :
    dist ((π⁻¹ * c⁻¹ * π * c) • u) u ≤ 2 * dist (c • u) u := by
  have hπ' : π⁻¹ • u = u := by rw [inv_smul_eq_iff, hπ]
  simp only [mul_smul]
  have e1 : dist (π⁻¹ • c⁻¹ • π • c • u) u = dist (c⁻¹ • π • c • u) u := by
    have e := dist_smul π⁻¹ (c⁻¹ • π • c • u) u
    rwa [hπ'] at e
  have e2 : dist (c⁻¹ • π • c • u) (c⁻¹ • u) = dist (c • u) u := by
    rw [dist_smul]
    have e := dist_smul π (c • u) u
    rwa [hπ] at e
  rw [e1]
  calc dist (c⁻¹ • π • c • u) u ≤ dist (c⁻¹ • π • c • u) (c⁻¹ • u) + dist (c⁻¹ • u) u := dist_triangle _ _ _
    _ = 2 * dist (c • u) u := by rw [e2, dist_smul_inv_eq_smul]; ring

end Metric

section decomposition_data_support_decomposition_orthogonality

def top (F : Finset pair_index_type_entropy_decomposition_determinant) : ℕ := F.sup (fun m : pair_index_type_entropy_decomposition_determinant => m.2) + 1

theorem le_top_implies_not_mem {F : Finset pair_index_type_entropy_decomposition_determinant} {n : pair_index_type_entropy_decomposition_determinant} (h : top F ≤ n.2) : n ∉ F := fun hn => by
  have := Finset.le_sup (f := fun m : pair_index_type_entropy_decomposition_determinant => m.2) hn
  unfold top at h
  exact Nat.not_succ_le_self _ (h.trans this)

variable {G : Type} [AddCommGroup G] [Fintype G]

def mk_pair_from_group_elem (F : Finset pair_index_type_entropy_decomposition_determinant) (s : ℕ) (α : G) : pair_index_type_entropy_decomposition_determinant := (s, top F + (Fintype.equivFin G α : ℕ))

def image_set_of_pairs (G : Type) [Fintype G] (F : Finset pair_index_type_entropy_decomposition_determinant) (s : ℕ) : Finset pair_index_type_entropy_decomposition_determinant :=
  Finset.univ.image fun α : G => ((s, top F + (Fintype.equivFin G α : ℕ)) : pair_index_type_entropy_decomposition_determinant)

def approximation_step_frobenius_approximation_convergence (F : Finset pair_index_type_entropy_decomposition_determinant) (n : pair_index_type_entropy_decomposition_determinant) : G :=
  (Fintype.equivFin G).symm ⟨(n.2 - top F) % Fintype.card G, Nat.mod_lt _ Fintype.card_pos⟩

theorem decode_encode_roundtrip_renaming_permutation (F : Finset pair_index_type_entropy_decomposition_determinant) (s : ℕ) (α : G) : approximation_step_frobenius_approximation_convergence F (mk_pair_from_group_elem F s α) = α := by
  unfold approximation_step_frobenius_approximation_convergence mk_pair_from_group_elem
  rw [Equiv.symm_apply_eq]
  exact Fin.ext (by simp [Nat.mod_eq_of_lt (Fintype.equivFin G α).2])

omit [AddCommGroup G] in
theorem encoded_pair_in_image_set (F : Finset pair_index_type_entropy_decomposition_determinant) (s : ℕ) (α : G) : mk_pair_from_group_elem F s α ∈ image_set_of_pairs G F s :=
  Finset.mem_image_of_mem _ (Finset.mem_univ α)

omit [AddCommGroup G] in
theorem encoded_pair_not_in_F (F : Finset pair_index_type_entropy_decomposition_determinant) (s : ℕ) (α : G) : mk_pair_from_group_elem F s α ∉ F :=
  le_top_implies_not_mem (by simp [mk_pair_from_group_elem])

omit [AddCommGroup G] in
theorem exists_group_elem_from_image {F : Finset pair_index_type_entropy_decomposition_determinant} {s : ℕ} {n : pair_index_type_entropy_decomposition_determinant} (h : n ∈ image_set_of_pairs G F s) : ∃ α : G, mk_pair_from_group_elem F s α = n := by
  obtain ⟨α, -, rfl⟩ := Finset.mem_image.1 h
  exact ⟨α, rfl⟩

omit [AddCommGroup G] in
theorem image_set_disjoint_from_F {F : Finset pair_index_type_entropy_decomposition_determinant} {s : ℕ} {n : pair_index_type_entropy_decomposition_determinant} (h : n ∈ image_set_of_pairs G F s) : n ∉ F := by
  obtain ⟨α, rfl⟩ := exists_group_elem_from_image h
  exact encoded_pair_not_in_F F s α

omit [AddCommGroup G] in
theorem image_set_element_size {F : Finset pair_index_type_entropy_decomposition_determinant} {s : ℕ} {n : pair_index_type_entropy_decomposition_determinant} (h : n ∈ image_set_of_pairs G F s) : class_with_size_at_least_two.size n = s + 2 := by
  obtain ⟨α, rfl⟩ := exists_group_elem_from_image h
  rfl

end decomposition_data_support_decomposition_orthogonality

section valuation_pullback_relations

variable {G : Type} [AddCommGroup G] [Fintype G] {Q : Type} [Group Q] [Fintype Q]
  (F : Finset pair_index_type_entropy_decomposition_determinant) (s : ℕ) (hs : s + 2 = Fintype.card Q) (hf : G → Q)

def equiv_fin_to_Q (n : pair_index_type_entropy_decomposition_determinant) (hn : class_with_size_at_least_two.size n = s + 2) : Fin (class_with_size_at_least_two.size n) ≃ Q :=
  (finCongr (hn.trans hs)).trans (Fintype.equivFin Q).symm

def lift_to_Q (ω : product_finite_type) (α : G) : Q := equiv_fin_to_Q s hs (mk_pair_from_group_elem F s α) rfl (ω (mk_pair_from_group_elem F s α))

def perm_on_fin (x : G) (n : pair_index_type_entropy_decomposition_determinant) : Equiv.Perm (Fin (class_with_size_at_least_two.size n)) :=
  if h : n ∈ image_set_of_pairs G F s then (equiv_fin_to_Q s hs n (image_set_element_size h)).symm.permCongr (Equiv.mulRight (hf (x - approximation_step_frobenius_approximation_convergence F n)))
  else 1

theorem perm_is_identity_outside_image (x : G) {n : pair_index_type_entropy_decomposition_determinant} (h : n ∉ image_set_of_pairs G F s) : perm_on_fin F s hs hf x n = 1 := dif_neg h

def rel_update (a : product_finite_type → G) (ha : ∀ ω ω', (∀ n ∉ image_set_of_pairs G F s, ω n = ω' n) → a ω = a ω') : Equiv.Perm product_finite_type :=
  mk_renaming_perm (image_set_of_pairs G F s) (fun ω => perm_on_fin F s hs hf (a ω)) (fun _ _ hn => perm_is_identity_outside_image F s hs hf _ hn)
    (fun ω ω' h => congrArg (perm_on_fin F s hs hf) (ha ω ω' h))

variable {a : product_finite_type → G} {ha : ∀ ω ω', (∀ n ∉ image_set_of_pairs G F s, ω n = ω' n) → a ω = a ω'}

theorem unipotent_transvection_action (ω : product_finite_type) (n : pair_index_type_entropy_decomposition_determinant) : rel_update F s hs hf a ha ω n = perm_on_fin F s hs hf (a ω) n (ω n) := rfl

theorem symm_composition_rule (ω : product_finite_type) (n : pair_index_type_entropy_decomposition_determinant) :
    (rel_update F s hs hf a ha).symm ω n = (perm_on_fin F s hs hf (a ω) n).symm (ω n) := rfl

theorem modified_map_identity_outside_support (ω : product_finite_type) {n : pair_index_type_entropy_decomposition_determinant} (h : n ∉ image_set_of_pairs G F s) : rel_update F s hs hf a ha ω n = ω n :=
  mk_renaming_perm_trivial_outside ω h

theorem transformed_map_evaluation (ω : product_finite_type) (α : G) :
    lift_to_Q F s hs (rel_update F s hs hf a ha ω) α = lift_to_Q F s hs ω α * hf (a ω - α) := by
  simp only [lift_to_Q, unipotent_transvection_action, perm_on_fin, dif_pos (encoded_pair_in_image_set F s α), Equiv.permCongr_apply, Equiv.symm_symm,
    Equiv.apply_symm_apply, Equiv.coe_mulRight, decode_encode_roundtrip_renaming_permutation]

theorem map_congruence_on_support {ω ω' : product_finite_type} (h : ∀ n ∈ image_set_of_pairs G F s, ω n = ω' n) : lift_to_Q (G := G) F s hs ω = lift_to_Q F s hs ω' := by
  funext α
  unfold lift_to_Q
  rw [h _ (encoded_pair_in_image_set F s α)]

end valuation_pullback_relations

section Core

variable {Γ G : Type} [Fintype Γ] [AddCommGroup G] [Fintype G]

theorem commutator_decomposition_disjoint {I J I' : Finset pair_index_type_entropy_decomposition_determinant} (hIJ : Disjoint I J) (h_param : Disjoint I I') (h_disjoint_j_i : Disjoint J I')
    {T : product_finite_type → Γ} (hT : (partition_block.identity_basis I).Is T) {A : product_finite_type → G} (a_prod_dvd_j : DependsOn A (J : Set pair_index_type_entropy_decomposition_determinant)) {ι : Γ → G}
    (hι : Function.Injective ι) {ς : equiv_relabeling_as_monodromy_matrix} (h_mono_5 : Renaming ς.1 (I ∪ J))
    (h_reindex_eq_3 : loc_action ς A = fun ω => A ω + ι (T ω)) {g : equiv_relabeling_as_monodromy_matrix} (hg : renaming_fixes_and_preserves g I I') :
    ∃ π b : equiv_relabeling_as_monodromy_matrix, (∃ S : Finset pair_index_type_entropy_decomposition_determinant, Renaming π.1 S ∧ Disjoint I S) ∧
      (∃ S : Finset pair_index_type_entropy_decomposition_determinant, Renaming b.1 S ∧ Disjoint I S) ∧ g = π⁻¹ * (ς * b * ς⁻¹)⁻¹ * π * (ς * b * ς⁻¹) := by
  classical
  by_cases hQ : Fintype.card (Equiv.Perm (indexed_finite_family I')) ≤ 1
  · have hsub : Subsingleton (Equiv.Perm (indexed_finite_family I')) := Fintype.card_le_one_iff_subsingleton.1 hQ
    have hg1 : g = 1 := by
      refine Subtype.ext (Equiv.ext fun ω => ?_)
      rw [hg.evaluation_decomposition_renaming_permutation, Subsingleton.elim (shift_erase hg ω) 1]
      exact update_with_restriction_is_identity I' ω
    refine ⟨1, 1, ⟨∅, Renaming.stab_one _, Finset.disjoint_empty_right _⟩,
      ⟨∅, Renaming.stab_one _, Finset.disjoint_empty_right _⟩, ?_⟩
    rw [hg1]
    group
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s + 2 = Fintype.card (Equiv.Perm (indexed_finite_family I')) :=
    ⟨Fintype.card (Equiv.Perm (indexed_finite_family I')) - 2, by omega⟩
  set F : Finset pair_index_type_entropy_decomposition_determinant := I ∪ J ∪ I'
  set K : Finset pair_index_type_entropy_decomposition_determinant := image_set_of_pairs G F s
  have hKI : ∀ n ∈ K, n ∉ I := fun n hn h => image_set_disjoint_from_F hn (by simp [F, h])
  have k_j_eq_j : ∀ n ∈ K, n ∉ J := fun n hn h => image_set_disjoint_from_F hn (by simp [F, h])
  have disjoint_k_iprime : ∀ n ∈ K, n ∉ I' := fun n hn h => image_set_disjoint_from_F hn (by simp [F, h])
  have h_mem_t_3 : DependsOn T (I : Set pair_index_type_entropy_decomposition_determinant) := independent_family_measure.is_implies_depends_on_independent_family_measure_3 hT
  have existence_of_differentiable_determinant_function : Setoid.ker T = rescaled_eta I := independent_family_measure.is_iff_ker_eq_independent_family_measure_3.1 hT
  let hf : G → Equiv.Perm (indexed_finite_family I') := fun x => if h : ∃ ω, ι (T ω) = x then shift_erase hg h.choose else 1
  have decomposition_teichmuller_bernstein_twists_3 : ∀ ω, hf (ι (T ω)) = shift_erase hg ω := by
    intro ω
    have hex : ∃ ω', ι (T ω') = ι (T ω) := ⟨ω, rfl⟩
    simp only [hf, dif_pos hex]
    apply hg.restriction_well_defined
    have e : T hex.choose = T ω := hι hex.choose_spec
    have bilinear_form_neg_left : (rescaled_eta I) hex.choose ω := by
      rw [← existence_of_differentiable_determinant_function]
      exact e
    exact agree_on_finset.1 bilinear_form_neg_left
  have h_poly_coeff_nonneg : ∀ ω ω', (∀ n ∉ K, ω n = ω' n) → A ω = A ω' := fun ω ω' h =>
    a_prod_dvd_j fun i hi => h i fun hk => k_j_eq_j i hk hi
  let a₁ : product_finite_type → G := fun ω => A ω + ι (T ω)
  have hA1 : ∀ ω ω', (∀ n ∉ K, ω n = ω' n) → a₁ ω = a₁ ω' := fun ω ω' h => by
    simp only [a₁]
    rw [h_poly_coeff_nonneg ω ω' h, h_mem_t_3 fun i hi => h i fun hk => hKI i hk hi]
  let β := rel_update F s hs hf A h_poly_coeff_nonneg
  let β' := rel_update F s hs hf a₁ hA1
  let Φ : product_finite_type → Equiv.Perm (indexed_finite_family I') := fun ω => lift_to_Q F s hs ω (A ω)
  have hΦ : ∀ ω ω', (∀ n ∉ I', ω n = ω' n) → Φ ω = Φ ω' := fun ω ω' h => by
    simp only [Φ]
    rw [map_congruence_on_support F s hs fun n hn => h n (disjoint_k_iprime n hn), a_prod_dvd_j fun i hi => h i fun hk => Finset.disjoint_left.1 h_disjoint_j_i hi hk]
  let π := twisted_gl_map I' Φ hΦ
  have beta_norm_bound : Renaming β (J ∪ K) :=
    mk_renaming_perm_is_renaming Finset.subset_union_right fun ω ω' h =>
      congrArg (perm_on_fin F s hs hf) (a_prod_dvd_j fun i hi => h i (Finset.mem_union_left _ hi))
  have h_pi_in_sq : Renaming π (J ∪ K ∪ I') := by
    refine renaming_is_renaming Finset.subset_union_right fun ω ω' h => ?_
    simp only [Φ]
    rw [map_congruence_on_support F s hs fun n hn => h n (Finset.mem_union_left _ (Finset.mem_union_right _ hn)),
      a_prod_dvd_j fun i hi => h i (Finset.mem_union_left _ (Finset.mem_union_left _ hi))]
  let b : equiv_relabeling_as_monodromy_matrix := ⟨β, J ∪ K, beta_norm_bound⟩
  let equiv_relabeling_2 : equiv_relabeling_as_monodromy_matrix := ⟨π, J ∪ K ∪ I', h_pi_in_sq⟩
  have disjoint_union : Disjoint I (J ∪ K) := Finset.disjoint_union_right.2 ⟨hIJ, Finset.disjoint_left.2 fun n hn hk => hKI n hk hn⟩
  have hconj : (ς * b * ς⁻¹).1 = β' := by
    refine Equiv.ext fun ω => funext fun n => ?_
    show ς.1 (β (ς.1.symm ω)) n = β' ω n
    have hoff : ∀ (x : product_finite_type) (k : pair_index_type_entropy_decomposition_determinant), k ∉ I ∪ J → ς.1 x k = x k := fun x k hk => agree_outside_finset.1 (h_mono_5.1 x) k hk
    have h_y_bound_2 : ∀ (x : product_finite_type) (k : pair_index_type_entropy_decomposition_determinant), k ∉ I ∪ J → ς.1.symm x k = x k := fun x k hk =>
      agree_outside_finset.1 (h_mono_5.renaming_inv.1 x) k hk
    by_cases hn : n ∈ I ∪ J
    · have n_cast_ne_zero : n ∉ K := fun hk => by
        rcases Finset.mem_union.1 hn with h | h
        · exact hKI n hk h
        · exact k_j_eq_j n hk h
      have e1 : ∀ k ∈ I ∪ J, β (ς.1.symm ω) k = ς.1.symm ω k := fun k hk => by
        apply modified_map_identity_outside_support
        intro hk'
        rcases Finset.mem_union.1 hk with h | h
        · exact hKI k hk' h
        · exact k_j_eq_j k hk' h
      rw [agree_on_finset.1 (h_mono_5.2 _ _ (agree_on_finset.2 e1)) n hn, Equiv.apply_symm_apply, modified_map_identity_outside_support _ _ _ _ _ n_cast_ne_zero]
    · have hA' : A (ς.1.symm ω) = a₁ ω := congrFun h_reindex_eq_3 ω
      rw [hoff _ n hn, unipotent_transvection_action, unipotent_transvection_action, hA', h_y_bound_2 ω n hn]
  have h_intro_33 : ∀ ω, π.symm (β'.symm (π (β' ω))) = g.1 ω := by
    intro ω
    have h1 : ∀ n ∉ K, β' ω n = ω n := fun n hn => modified_map_identity_outside_support _ _ _ _ ω hn
    have lift_seq_eq_upper : A (β' ω) = A ω := h_poly_coeff_nonneg _ _ h1
    have analytic_approx : T (β' ω) = T ω := h_mem_t_3 fun i hi => h1 i fun hk => hKI i hk hi
    have hx1 : coordinate_projection_probabilistic_independence_bounds I' (β' ω) = coordinate_projection_probabilistic_independence_bounds I' ω := funext fun m => h1 m.1 fun hk => disjoint_k_iprime m.1 hk m.2
    have extension_defect : lift_to_Q F s hs (β' ω) (A ω) = lift_to_Q F s hs ω (A ω) * shift_erase hg ω := by
      rw [transformed_map_evaluation]
      simp only [a₁, add_sub_cancel_left, decomposition_teichmuller_bernstein_twists_3]
    have h2 : π (β' ω) = fin_sum_concat I' (β' ω) ((lift_to_Q F s hs ω (A ω) * shift_erase hg ω) (coordinate_projection_probabilistic_independence_bounds I' ω)) := by
      show fin_sum_concat I' (β' ω) (lift_to_Q F s hs (β' ω) (A (β' ω)) (coordinate_projection_probabilistic_independence_bounds I' (β' ω))) = _
      rw [lift_seq_eq_upper, extension_defect, hx1]
    have h3 : β'.symm (π (β' ω)) = fin_sum_concat I' ω ((lift_to_Q F s hs ω (A ω) * shift_erase hg ω) (coordinate_projection_probabilistic_independence_bounds I' ω)) := by
      have ha : a₁ (π (β' ω)) = a₁ ω := by
        rw [← hA1 _ _ h1]
        simp only [a₁]
        rw [h2, a_prod_dvd_j fun i hi => update_outside_unchanged _ _ fun h => Finset.disjoint_left.1 h_disjoint_j_i hi h,
          h_mem_t_3 fun i hi => update_outside_unchanged _ _ fun h => Finset.disjoint_left.1 h_param hi h]
      funext n
      rw [symm_composition_rule, ha]
      by_cases h_infinite_place_3 : n ∈ I'
      · have n_cast_ne_zero : n ∉ K := fun hk => disjoint_k_iprime n hk h_infinite_place_3
        rw [perm_is_identity_outside_image F s hs hf _ n_cast_ne_zero, h2, update_inside_gives_new_value _ _ h_infinite_place_3, update_inside_gives_new_value _ _ h_infinite_place_3]
        rfl
      · rw [h2, update_outside_unchanged _ _ h_infinite_place_3, update_outside_unchanged _ _ h_infinite_place_3, unipotent_transvection_action, Equiv.symm_apply_apply]
    rw [h3, hg.evaluation_decomposition_renaming_permutation]
    show fin_sum_concat I' (fin_sum_concat I' ω _) ((lift_to_Q F s hs (fin_sum_concat I' ω _) (A (fin_sum_concat I' ω _))).symm (coordinate_projection_probabilistic_independence_bounds I' (fin_sum_concat I' ω _))) = _
    rw [map_congruence_on_support F s hs (fun n hn => update_outside_unchanged _ _ fun h => disjoint_k_iprime n hn h),
      a_prod_dvd_j fun i hi => update_outside_unchanged _ _ fun h => Finset.disjoint_left.1 h_disjoint_j_i hi h, restriction_inverts_update, nested_update_simplification,
      Equiv.Perm.mul_apply, Equiv.symm_apply_apply]
  refine ⟨equiv_relabeling_2, b, ⟨J ∪ K ∪ I', h_pi_in_sq, Finset.disjoint_union_right.2 ⟨disjoint_union, h_param⟩⟩, ⟨J ∪ K, beta_norm_bound, disjoint_union⟩, ?_⟩
  generalize hc : ς * b * ς⁻¹ = c at hconj
  refine Subtype.ext (Equiv.ext fun ω => ?_)
  show g.1 ω = π.symm (c.1.symm (π (c.1 ω)))
  rw [hconj]
  exact (h_intro_33 ω).symm

theorem commutator_metric_bound {X : Type} [MetricSpace X] [MulAction equiv_relabeling_as_monodromy_matrix X] [IsIsometricSMul equiv_relabeling_as_monodromy_matrix X]
    {I J I' : Finset pair_index_type_entropy_decomposition_determinant} (hIJ : Disjoint I J) (h_param : Disjoint I I') (h_disjoint_j_i : Disjoint J I')
    {T : product_finite_type → Γ} (hT : (partition_block.identity_basis I).Is T) {A : product_finite_type → G} (a_prod_dvd_j : DependsOn A (J : Set pair_index_type_entropy_decomposition_determinant)) {ι : Γ → G}
    (hι : Function.Injective ι) {ς : equiv_relabeling_as_monodromy_matrix} (h_mono_5 : Renaming ς.1 (I ∪ J))
    (h_reindex_eq_3 : loc_action ς A = fun ω => A ω + ι (T ω)) {u : X} (hu : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I u) {δ : ℝ} (hδ : dist (ς • u) u ≤ δ)
    {g : equiv_relabeling_as_monodromy_matrix} (hg : renaming_fixes_and_preserves g I I') : dist (g • u) u ≤ 4 * δ := by
  obtain ⟨π, b, ⟨S, hS, hIS⟩, ⟨S', hS', h_divided_power⟩, rfl⟩ := commutator_decomposition_disjoint hIJ h_param h_disjoint_j_i hT a_prod_dvd_j hι h_mono_5 h_reindex_eq_3 hg
  have hπ : π • u = u := hu π S hS hIS
  have hb : b • u = u := hu b S' hS' h_divided_power
  calc dist ((π⁻¹ * (ς * b * ς⁻¹)⁻¹ * π * (ς * b * ς⁻¹)) • u) u ≤ 2 * dist ((ς * b * ς⁻¹) • u) u :=
        dist_commutator_bound π _ hπ
    _ ≤ 2 * (2 * dist (ς • u) u) := by gcongr; exact dist_conjugate_bound ς b hb
    _ ≤ 4 * δ := by linarith

end Core

end spectral_character_approximation.matrix_word_data.renaming_permutation
