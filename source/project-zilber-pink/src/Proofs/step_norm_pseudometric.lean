module

public import Proofs.step_function_symmetry

@[expose] public section

open Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_stable_part
open entropy_decomposition_determinant.probabilistic_independence_bounds
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

section valuation_linear_combination_transcendence
variable {e f g : weighted_family M} {A B : M.Sub Unit}

theorem idempotent_fix (he : e * e = e) (h : A ≤ proj_first_component e) : A.sub_map_by_endomorphism e = A := by
  have fix : ∀ x ∈ A.1, (fun i => e.1 (x i)) = x :=
    fun x hx => funext ((matroid_structure_entropy_decomposition_determinant_4.Sub.top_seminorm_idempotent_mem_iff he).1 (h hx))
  exact le_antisymm (matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_map_le_iff.2 fun x hx => by rw [fix x hx]; exact hx)
    fun x hx => ⟨x, hx, fix x hx⟩

theorem fix_eq_bot_iff_le_complement : A ≤ matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_by_endomorphism f ⊥ ↔ A.sub_map_by_endomorphism f = ⊥ :=
  (matroid_structure_entropy_decomposition_determinant_4.Sub.gc_map_comap_algEndo f A ⊥).symm.trans le_bot_iff

theorem fix_monotone_in_distance (f : weighted_family M) (A B : M.Sub Unit) :
    valued_lattice.D1_lt_d (L := M.Sub Unit) (A.sub_map_by_endomorphism f) (B.sub_map_by_endomorphism f) ≤ valued_lattice.D1_lt_d A B := by
  have key : ∀ A B : M.Sub Unit, valued_lattice.rel (A.sub_map_by_endomorphism f) (B.sub_map_by_endomorphism f) ≤ valued_lattice.rel A B :=
    fun A B => by
      rw [valued_lattice.rel_eq_val_join_sub_val_modular_lattice_metric_3, valued_lattice.rel_eq_val_join_sub_val_modular_lattice_metric_3, ← matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_map_preserves_sup]
      exact finite_strict_complete_distance.rank_preimage_sub_le_rank_sub f le_sup_right
  rw [valued_lattice.dist_eq_rel_add, valued_lattice.dist_eq_rel_add]
  exact add_le_add (key A B) (key B A)

theorem rel_le_modular_lattice_metric (A B : M.Sub Unit) : valued_lattice.rel A B ≤ valued_lattice.D1_lt_d A B := by
  rw [valued_lattice.dist_eq_rel_add]
  linarith [valued_lattice.rel_nonneg_modular_lattice_metric_3 B A]

theorem fix_rel_bound (h : B.sub_map_by_endomorphism g = ⊥) (A : M.Sub Unit) :
    finite_strict_complete_distance.theta_log_map (M := M) (A.sub_map_by_endomorphism g) ≤ valued_lattice.rel A B := by
  have h₁ := finite_strict_complete_distance.rank_decompose_via_hom g A
  have h₂ := finite_strict_complete_distance.rank_monotone_in_naturals (inf_le_inf_left A (fix_eq_bot_iff_le_complement.2 h))
  show _ ≤ finite_strict_complete_distance.theta_log_map A - finite_strict_complete_distance.theta_log_map (A ⊓ B)
  linarith

theorem pseudometric_triangle_idempotent (he : e * e = e) (f : weighted_family M) :
    finite_strict_complete_distance.rank_in_subset (f - e) ≤ valued_lattice.rel (proj_first_component f) (proj_first_component e) + valued_lattice.rel (proj_first_component (1 - f)) (proj_first_component (1 - e)) := by
  have coroot_commutes_with_other_e : IsIdempotentElem e := he
  rw [show f - e = (1 - e) * f + -(e * (1 - f)) by noncomm_ring]
  refine (finite_strict_complete_distance.measure_subadditivity_drop_distance_truncation _ _).trans ?_
  rw [finite_strict_complete_distance.seminorm_negation_invariance, ← norm_eval_eq_apply, ← norm_eval_eq_apply, support_mul_anti_mul, support_mul_anti_mul]
  exact add_le_add (fix_rel_bound (by rw [← support_mul_anti_mul, coroot_commutes_with_other_e.one_sub_mul_self, support_eq_bot_iff_x]) _)
    (fix_rel_bound (by rw [← support_mul_anti_mul, coroot_commutes_with_other_e.mul_one_sub_self, support_eq_bot_iff_x]) _)

theorem lead_weight_bounded_by_B (f g h : weighted_family M) : finite_strict_complete_distance.rank_in_subset (f - h) ≤ finite_strict_complete_distance.rank_in_subset (f - g) + finite_strict_complete_distance.rank_in_subset (g - h) := by
  have := finite_strict_complete_distance.measure_subadditivity_drop_distance_truncation (f - g) (g - h)
  rwa [sub_add_sub_cancel] at this

theorem pseudometric_symmetry (f g : weighted_family M) : finite_strict_complete_distance.rank_in_subset (f - g) = finite_strict_complete_distance.rank_in_subset (g - f) := by
  rw [← neg_sub, finite_strict_complete_distance.seminorm_negation_invariance]

theorem seminorm_smul_le (c : K) (f : weighted_family M) : finite_strict_complete_distance.rank_in_subset (c • f) ≤ finite_strict_complete_distance.rank_in_subset f :=
  finite_strict_complete_distance.rank_monotone_in_naturals (matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_map_smul_le_submodule_lattice_operations_2 c f ⊤)
end valuation_linear_combination_transcendence

variable (G : orthogonal_decomposition_probabilistic_independence_bounds M) {φ ψ : weighted_family M} {S T : M.Sub Unit}

def averaging_map (φ : weighted_family M) : weighted_family M := (G.exists_unit_matching_right_action fun i => G.π i * φ).choose

theorem averaging_map_pi_commute (φ : weighted_family M) (i : ℤ) : averaging_map G φ * G.π i = G.π i * φ * G.π i :=
  (G.exists_unit_matching_right_action fun i => G.π i * φ).choose_spec i

theorem map_one_eq_one_graded_stable_part : averaging_map G 1 = 1 :=
  G.right_cancellation_generators fun i => by simp [averaging_map_pi_commute, G.idem]

theorem map_zero_eq_zero_graded_stable_part : averaging_map G 0 = 0 :=
  G.right_cancellation_generators fun i => by simp [averaging_map_pi_commute]

theorem map_additive_graded_stable_part (φ ψ : weighted_family M) : averaging_map G (φ + ψ) = averaging_map G φ + averaging_map G ψ :=
  G.right_cancellation_generators fun i => by simp [averaging_map_pi_commute, add_mul, mul_add]

theorem filter_map_add (φ ψ : weighted_family M) : averaging_map G (φ - ψ) = averaging_map G φ - averaging_map G ψ :=
  G.right_cancellation_generators fun i => by simp [averaging_map_pi_commute, sub_mul, mul_sub]

theorem filter_map_smul_graded_stable_part (c : K) (φ : weighted_family M) : averaging_map G (c • φ) = c • averaging_map G φ :=
  G.right_cancellation_generators fun i => by simp [averaging_map_pi_commute, smul_mul_assoc, mul_smul_comm]

theorem pi_mul_tail_vanishes (i : ℤ) : G.π i * G.probability_x (Set.Ici (i + 1)) = 0 :=
  G.right_cancellation_generators fun j => by
    rw [mul_assoc, G.indicator_pi_mul_pi, zero_mul]
    split_ifs with h
    · exact G.multidim_character_sum _ _ (by simp only [Set.mem_Ici] at h; omega)
    · exact mul_zero _

private theorem filtration_decomposition_graded_stable_part (i : ℤ) : G.probability_x (Set.Ici i) = G.π i + G.probability_x (Set.Ici (i + 1)) := by
  rw [← G.ici_indicator_difference, sub_add_cancel]

variable {G} in
theorem stab_pi_tail_eq_pi (h : ∀ i, Stab φ (G.upper_tail_sup i)) (i : ℤ) :
    G.π i * φ * G.probability_x (Set.Ici i) = G.π i * φ * G.π i := by
  have fix : G.probability_x (Set.Ici (i + 1)) * (φ * G.probability_x (Set.Ici (i + 1))) =
      φ * G.probability_x (Set.Ici (i + 1)) := by
    rw [← support_le_idempotent_iff (G.indicator_idempotent_filtration_shift_and_stabilization _), support_mul_anti_mul, ← G.upper_tail_eq_indicator_icci]
    exact h _
  rw [filtration_decomposition_graded_stable_part, mul_add, mul_assoc _ φ (G.probability_x _), ← fix, ← mul_assoc, ← mul_assoc,
    pi_mul_tail_vanishes, zero_mul, zero_mul, add_zero]

variable {G} in
theorem filter_map_mul (h : ∀ i, Stab φ (G.upper_tail_sup i)) (h' : ∀ i, Stab ψ (G.upper_tail_sup i)) :
    averaging_map G (φ * ψ) = averaging_map G φ * averaging_map G ψ :=
  G.right_cancellation_generators fun i => by
    have fix : G.probability_x (Set.Ici i) * (ψ * G.π i) = ψ * G.π i := by
      rw [← support_le_idempotent_iff (G.indicator_idempotent_filtration_shift_and_stabilization _), support_mul_anti_mul, ← G.upper_tail_eq_indicator_icci]
      exact (matroid_structure_entropy_decomposition_determinant_4.Sub.monotone_in_sub_submodule_rank_support ψ (G.pi_le_upper_tail le_rfl)).trans (h' i)
    rw [mul_assoc, averaging_map_pi_commute, averaging_map_pi_commute]
    simp only [← mul_assoc]
    rw [averaging_map_pi_commute, ← stab_pi_tail_eq_pi h]
    simp only [mul_assoc, fix]

def span_power (S : M.Sub Unit) (i : ℤ) : M.Sub Unit := (S ⊓ G.upper_tail_sup i).sub_map_by_endomorphism (G.π i)
def stable_part (S : M.Sub Unit) : M.Sub Unit := ⨆ i, span_power G S i

theorem subunit_monotone (h : S ≤ T) : stable_part G S ≤ stable_part G T :=
  iSup_mono fun _ => matroid_structure_entropy_decomposition_determinant_4.Sub.monotone_in_sub_submodule_rank_support _ (inf_le_inf_right _ h)

theorem filtration_inf_proj_eq_next (i : ℤ) : G.upper_tail_sup i ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_by_endomorphism (G.π i) ⊥ = G.upper_tail_sup (i + 1) := by
  refine le_antisymm ?_ (le_inf (G.antitone_filtration_shift_and_stabilization (by omega)) (fix_eq_bot_iff_le_complement.2 ?_))
  · have hA : (G.upper_tail_sup i ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_by_endomorphism (G.π i) ⊥).sub_map_by_endomorphism (G.π i) = ⊥ := fix_eq_bot_iff_le_complement.1 inf_le_right
    refine (idempotent_fix (G.indicator_idempotent_filtration_shift_and_stabilization _) (inf_le_left.trans (G.upper_tail_eq_indicator_icci i).le)).ge.trans ?_
    rw [filtration_decomposition_graded_stable_part, G.upper_tail_eq_indicator_icci (i + 1)]
    exact (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism_add_le _ _ _).trans (sup_le (hA.le.trans bot_le) (sub_norm_le_global_norm _ _))
  · rw [G.upper_tail_eq_indicator_icci, ← support_mul_anti_mul, pi_mul_tail_vanishes, support_eq_bot_iff_x]

theorem graded_piece_length (S : M.Sub Unit) (i : ℤ) :
    finite_strict_complete_distance.theta_log_map (span_power G S i) = finite_strict_complete_distance.theta_log_map (S ⊓ G.upper_tail_sup i) - finite_strict_complete_distance.theta_log_map (S ⊓ G.upper_tail_sup (i + 1)) := by
  have := finite_strict_complete_distance.rank_decompose_via_hom (G.π i) (S ⊓ G.upper_tail_sup i)
  rw [inf_assoc, filtration_inf_proj_eq_next] at this
  unfold span_power
  linarith

theorem graded_sum_teorithm (S : M.Sub Unit) {a b : ℤ} (h : a ≤ b) :
    finite_strict_complete_distance.theta_log_map (⨆ i ∈ Set.Ico a b, span_power G S i) = finite_strict_complete_distance.theta_log_map (S ⊓ G.upper_tail_sup a) - finite_strict_complete_distance.theta_log_map (S ⊓ G.upper_tail_sup b) := by
  induction b, h using Int.leInduction with
  | base => simp [finite_strict_complete_distance.rank_bot_zero]
  | succ b hab ih =>
    have e : Set.Ico a (b + 1) = insert b (Set.Ico a b) := by
      ext; simp only [Set.mem_Ico, Set.mem_insert_iff]; omega
    have hd : span_power G S b ⊓ (⨆ i ∈ Set.Ico a b, span_power G S i) = ⊥ :=
      le_bot_iff.1 ((inf_le_inf ((sub_norm_le_global_norm _ _).trans (G.pi_le_upper_tail le_rfl))
        (iSup₂_le fun i hi => (sub_norm_le_global_norm _ _).trans (G.pi_le hi.2))).trans
        (G.is_compl b).inf_eq_bot.le)
    have := finite_strict_complete_distance.rank_modular_law_matroid_filtration_valuation (span_power G S b) (⨆ i ∈ Set.Ico a b, span_power G S i)
    rw [hd, finite_strict_complete_distance.rank_bot_zero, graded_piece_length, ih] at this
    rw [e, iSup_insert]
    linarith

theorem hilbert_series_length_preserved (S : M.Sub Unit) : finite_strict_complete_distance.theta_log_map (stable_part G S) = finite_strict_complete_distance.theta_log_map S := by
  have mono : Monotone fun n : ℕ => ⨆ i ∈ Set.Ico (-(n : ℤ)) n, span_power G S i :=
    fun m n h => biSup_mono fun i hi => by simp only [Set.mem_Ico] at hi ⊢; omega
  have sup : ⨆ n : ℕ, ⨆ i ∈ Set.Ico (-(n : ℤ)) n, span_power G S i = stable_part G S :=
    le_antisymm (iSup_le fun _ => iSup₂_le fun i _ => le_iSup (span_power G S) i)
      (iSup_le fun i => le_iSup_of_le (i.natAbs + 1)
        (le_iSup₂_of_le (f := fun i _ => span_power G S i) i (by simp only [Set.mem_Ico]; omega) le_rfl))
  have top : ⨆ n : ℕ, G.upper_tail_sup (-(n : ℤ)) = ⊤ :=
    top_le_iff.1 (G.sup_projection_is_top.ge.trans
      (iSup_le fun i => le_iSup_of_le i.natAbs (G.antitone_filtration_shift_and_stabilization (by omega))))
  have bot : ⨅ n : ℕ, G.upper_tail_sup n = ⊥ :=
    le_bot_iff.1 ((le_iInf fun i : ℤ => iInf_le_of_le i.toNat (G.antitone_filtration_shift_and_stabilization (by omega)) :
      ⨅ n : ℕ, G.upper_tail_sup n ≤ ⨅ i : ℤ, G.upper_tail_sup i).trans G.inf_projection_is_bot.le)
  have dir : Monotone fun n : ℕ => G.upper_tail_sup (-(n : ℤ)) := fun m n h => G.antitone_filtration_shift_and_stabilization (by omega)
  have hS : ⨆ n : ℕ, S ⊓ G.upper_tail_sup (-(n : ℤ)) = S := by
    rw [← valued_complete_lattice.inf_distrib_iSup_directed dir.directed_le S, top, inf_top_eq]
  have hB : ⨅ n : ℕ, S ⊓ G.upper_tail_sup n = ⊥ := by rw [← inf_iInf, bot, inf_bot_eq]
  have t₁ := valued_complete_lattice.monotone_val_tendsto_iSup mono
  have t₂ := valued_complete_lattice.monotone_val_tendsto_iSup (fun m n h => inf_le_inf_left S (dir h) :
    Monotone fun n : ℕ => S ⊓ G.upper_tail_sup (-(n : ℤ)))
  have t₃ := valued_complete_lattice.antitone_val_tendsto_iInf (fun m n h => inf_le_inf_left S (G.antitone_filtration_shift_and_stabilization (by omega)) :
    Antitone fun n : ℕ => S ⊓ G.upper_tail_sup n)
  rw [sup] at t₁
  rw [hS] at t₂
  rw [hB] at t₃
  have := tendsto_nhds_unique t₁ ((t₂.sub t₃).congr fun n => (graded_sum_teorithm G S (by omega)).symm)
  change finite_strict_complete_distance.theta_log_map _ = finite_strict_complete_distance.theta_log_map S - finite_strict_complete_distance.theta_log_map ⊥ at this
  rwa [finite_strict_complete_distance.rank_bot_zero, sub_zero] at this

variable {G} in
theorem stab_fixed_point (h : ∀ i, Stab (G.π i) S) : stable_part G S = S :=
  finite_strict_complete_distance.rank_antisymm_matroid_filtration_valuation_3 (iSup_le fun i => (matroid_structure_entropy_decomposition_determinant_4.Sub.monotone_in_sub_submodule_rank_support _ inf_le_left).trans (h i))
    (hilbert_series_length_preserved G S).ge

variable {G} in
theorem hilbert_series_annihilator_bound (h : ∀ i, Stab φ (G.upper_tail_sup i)) (S : M.Sub Unit) :
    (stable_part G S).sub_map_by_endomorphism (averaging_map G φ) ≤ stable_part G (S.sub_map_by_endomorphism φ) := by
  unfold stable_part
  rw [finite_strict_complete_distance.seminorm_iSup_eq_iSup]
  refine iSup_mono fun i => ?_
  have fix := idempotent_fix (G.indicator_idempotent_filtration_shift_and_stabilization (Set.Ici i))
    (inf_le_right.trans (G.upper_tail_eq_indicator_icci i).le : S ⊓ G.upper_tail_sup i ≤ _)
  simp only [span_power]
  rw [← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism_mul, averaging_map_pi_commute, ← stab_pi_tail_eq_pi h, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism_mul, fix, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism_mul]
  exact matroid_structure_entropy_decomposition_determinant_4.Sub.monotone_in_sub_submodule_rank_support _
    (le_inf (matroid_structure_entropy_decomposition_determinant_4.Sub.monotone_in_sub_submodule_rank_support _ inf_le_left) ((matroid_structure_entropy_decomposition_determinant_4.Sub.monotone_in_sub_submodule_rank_support _ inf_le_right).trans (h i)))

variable {G} in
theorem hilbert_series_support_bound (h : ∀ i, Stab φ (G.upper_tail_sup i)) : proj_first_component (averaging_map G φ) ≤ stable_part G (proj_first_component φ) := by
  have := hilbert_series_annihilator_bound h ⊤
  rwa [stab_fixed_point (S := ⊤) fun _ => le_top] at this

variable {G} in
theorem hilbert_series_degree_bound (h : ∀ i, Stab φ (G.upper_tail_sup i)) : finite_strict_complete_distance.rank_in_subset (averaging_map G φ) ≤ finite_strict_complete_distance.rank_in_subset φ :=
  (finite_strict_complete_distance.rank_monotone_in_naturals (hilbert_series_support_bound h)).trans (hilbert_series_length_preserved G _).le

variable {G} in
theorem hilbert_series_unit_annihilator_eq {u : (weighted_family M)ˣ} (h : ∀ i, Stab u.1 (G.upper_tail_sup i))
    (h' : ∀ i, Stab u⁻¹.1 (G.upper_tail_sup i)) (S : M.Sub Unit) :
    (stable_part G S).sub_map_by_endomorphism (averaging_map G u.1) = stable_part G (S.sub_map_by_endomorphism u.1) := by
  let v : (weighted_family M)ˣ := ⟨averaging_map G u.1, averaging_map G u⁻¹.1,
    by rw [← filter_map_mul h h', u.mul_inv, map_one_eq_one_graded_stable_part], by rw [← filter_map_mul h' h, u.inv_mul, map_one_eq_one_graded_stable_part]⟩
  refine finite_strict_complete_distance.rank_antisymm_matroid_filtration_valuation_3 (hilbert_series_annihilator_bound h S) ?_
  rw [hilbert_series_length_preserved, unit_action_preserves_card u, ← hilbert_series_length_preserved G S]
  exact (unit_action_preserves_card v _).ge

end entropy_decomposition_determinant.module_map_teichmuller.graded_stable_part
