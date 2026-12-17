module

public import Proofs.step_function_shift_equiv

@[expose] public section

open Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_stable_part
open entropy_decomposition_determinant.probabilistic_independence_bounds
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

section valuation_linear_combination_transcendence
variable {e f g : weighted_family M} {A B : M.Sub Unit}

theorem idempotent_mul_eq_self (he : e * e = e) (h : A ≤ sub_of_unit e) : A.map_algEndo e = A := by
  have fix : ∀ x ∈ A.1, (fun i => e.1 (x i)) = x := fun x hx =>
    funext ((matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_top_idempotent_mem_iff he).1 (h hx))
  exact le_antisymm (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_mem_iff.2 fun x hx => (fix x hx).symm ▸ hx) fun x hx => ⟨x, hx, fix x hx⟩

theorem le_complement_iff_mul_eq_bot : A ≤ matroid_structure_entropy_decomposition_determinant_2.Sub.comap_algEndo f ⊥ ↔ A.map_algEndo f = ⊥ := by
  rw [← le_bot_iff]
  exact ((matroid_structure_entropy_decomposition_determinant_2.Sub.gc_map_comap_algEndo f) A ⊥).symm

theorem mul_rel_monotone (f : weighted_family M) (A B : M.Sub Unit) :
    valued_lattice.rel (L := M.Sub Unit) (A.map_algEndo f) (B.map_algEndo f) ≤ valued_lattice.rel A B := by
  rw [valued_lattice.rel_eq_val_join_sub_val_modular_lattice_metric_2, valued_lattice.rel_eq_val_join_sub_val_modular_lattice_metric_2, ← matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_sup_submodule_lattice_operations_2]
  exact finite_strict_complete_distance.rank_map_sub_le f le_sup_right

theorem mul_metric_monotone (f : weighted_family M) (A B : M.Sub Unit) :
    valued_lattice.join_meet_val_diff (L := M.Sub Unit) (A.map_algEndo f) (B.map_algEndo f) ≤ valued_lattice.join_meet_val_diff A B := by
  rw [valued_lattice.symmetric_rel_decomposition, valued_lattice.symmetric_rel_decomposition]
  exact add_le_add (mul_rel_monotone f A B) (mul_rel_monotone f B A)

theorem rel_le_graded_stable_part (A B : M.Sub Unit) : valued_lattice.rel A B ≤ valued_lattice.join_meet_val_diff A B := by
  rw [valued_lattice.symmetric_rel_decomposition]
  exact le_add_of_nonneg_right (valued_lattice.rel_nonneg_modular_lattice_metric_2 B A)

theorem stab_implies_rel_bound (h : B.map_algEndo g = ⊥) (A : M.Sub Unit) : finite_strict_complete_distance.log_cubed_bound (M := M) (A.map_algEndo g) ≤ valued_lattice.rel A B := by
  have ker := finite_strict_complete_distance.rank_mono_2 (inf_le_inf_left A (le_complement_iff_mul_eq_bot.2 h))
  rw [valued_lattice.rel, finite_strict_complete_distance.val_unfold, finite_strict_complete_distance.val_unfold]
  linarith [finite_strict_complete_distance.entropy_comap_add g A]

theorem idempotent_seminorm_triangle (he : e * e = e) (f : weighted_family M) :
    finite_strict_complete_distance.rank_in_subset (f - e) ≤ valued_lattice.rel (sub_of_unit f) (sub_of_unit e) + valued_lattice.rel (sub_of_unit (1 - f)) (sub_of_unit (1 - e)) := by
  have coroot_commutes_with_other_e : IsIdempotentElem e := he
  have split : f - e = (1 - e) * f + -(e * (1 - f)) := by noncomm_ring
  rw [split]
  refine (finite_strict_complete_distance.step_norm_triangle_ineq _ _).trans (add_le_add ?_ ?_)
  · rw [← support_eq_lifted_degree_bound, support_mul_anti_mul]
    exact stab_implies_rel_bound (by rw [← support_mul_anti_mul, coroot_commutes_with_other_e.one_sub_mul_self, support_eq_bot_iff_x]) _
  · rw [finite_strict_complete_distance.step_norm_neg, ← support_eq_lifted_degree_bound, support_mul_anti_mul]
    exact stab_implies_rel_bound (by rw [← support_mul_anti_mul, coroot_commutes_with_other_e.mul_one_sub_self, support_eq_bot_iff_x]) _

theorem lead_bound_by_B (f g h : weighted_family M) : finite_strict_complete_distance.rank_in_subset (f - h) ≤ finite_strict_complete_distance.rank_in_subset (f - g) + finite_strict_complete_distance.rank_in_subset (g - h) := by
  simpa only [sub_add_sub_cancel] using finite_strict_complete_distance.step_norm_triangle_ineq (f - g) (g - h)

theorem seminorm_symmetric_graded_stable_part (f g : weighted_family M) : finite_strict_complete_distance.rank_in_subset (f - g) = finite_strict_complete_distance.rank_in_subset (g - f) := by rw [← neg_sub, finite_strict_complete_distance.step_norm_neg]

theorem seminorm_smul_le (c : K) (f : weighted_family M) : finite_strict_complete_distance.rank_in_subset (c • f) ≤ finite_strict_complete_distance.rank_in_subset f :=
  finite_strict_complete_distance.rank_mono_2 (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_smul_le_submodule_lattice_operations_2 c f ⊤)
end valuation_linear_combination_transcendence

variable (G : orthogonal_decomposition_probabilistic_independence_bounds M) {φ ψ : weighted_family M} {S T : M.Sub Unit}

def averaging_map (φ : weighted_family M) : weighted_family M := (G.exists_sum_over_fintype fun i => G.π i * φ).choose

theorem averaging_map_pi_commute (φ : weighted_family M) (i : ℤ) : averaging_map G φ * G.π i = G.π i * φ * G.π i :=
  (G.exists_sum_over_fintype fun i => G.π i * φ).choose_spec i

theorem averaging_map_one : averaging_map G 1 = 1 := G.right_cancellation_x fun i => by rw [averaging_map_pi_commute, mul_one, G.idem, one_mul]

theorem averaging_map_zero : averaging_map G 0 = 0 := G.right_cancellation_x fun i => by simp [averaging_map_pi_commute]

theorem averaging_map_additive (φ ψ : weighted_family M) : averaging_map G (φ + ψ) = averaging_map G φ + averaging_map G ψ := G.right_cancellation_x fun i => by
  simp only [averaging_map_pi_commute, add_mul, mul_add]

theorem averaging_map_subtractive (φ ψ : weighted_family M) : averaging_map G (φ - ψ) = averaging_map G φ - averaging_map G ψ := G.right_cancellation_x fun i => by
  simp only [averaging_map_pi_commute, sub_mul, mul_sub]

theorem averaging_map_smul (c : K) (φ : weighted_family M) : averaging_map G (c • φ) = c • averaging_map G φ := G.right_cancellation_x fun i => by
  simp only [averaging_map_pi_commute, smul_mul_assoc, mul_smul_comm]

theorem pi_mul_tail_zero (i : ℤ) : G.π i * G.probability_x (Set.Ici (i + 1)) = 0 := G.right_cancellation_x fun j => by
  rw [mul_assoc, G.indicator_mul_pi_indicator_submodule_annihilator, zero_mul]
  split_ifs with h
  exacts [G.greedy_orthogonal_outside i j (by simp only [Set.mem_Ici] at h; omega), mul_zero _]

variable {G} in
theorem stab_tail_idempotent {i : ℤ} (h : Stab φ (G.upper_tail_sup i)) :
    G.probability_x (Set.Ici i) * (φ * G.probability_x (Set.Ici i)) = φ * G.probability_x (Set.Ici i) := by
  rw [← support_le_idempotent_iff (G.indicator_idempotent_filtration_shift_and_stabilization _), support_mul_anti_mul, ← G.upper_tail_eq_indicator_icci]
  exact h

variable {G} in
theorem stab_pi_triple_identity (h : ∀ i, Stab φ (G.upper_tail_sup i)) (i : ℤ) : G.π i * φ * G.probability_x (Set.Ici i) = G.π i * φ * G.π i := by
  have zero : G.π i * φ * G.probability_x (Set.Ici (i + 1)) = 0 := by
    rw [mul_assoc, ← stab_tail_idempotent (h (i + 1)), ← mul_assoc, pi_mul_tail_zero, zero_mul]
  rw [← sub_zero (G.π i * φ * G.probability_x (Set.Ici i)), ← zero, ← mul_sub, G.indicator_icci_difference]

variable {G} in
theorem induced_map_mul_graded_stable_part (h : ∀ i, Stab φ (G.upper_tail_sup i)) (h' : ∀ i, Stab ψ (G.upper_tail_sup i)) :
    averaging_map G (φ * ψ) = averaging_map G φ * averaging_map G ψ := G.right_cancellation_x fun i => by
  have up : G.probability_x (Set.Ici i) * (ψ * G.π i) = ψ * G.π i := by
    rw [← support_le_idempotent_iff (G.indicator_idempotent_filtration_shift_and_stabilization _), support_mul_anti_mul, ← G.upper_tail_eq_indicator_icci]
    exact (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_le_of_le ψ (G.pi_le_upper_tail le_rfl)).trans (h' i)
  calc averaging_map G (φ * ψ) * G.π i = G.π i * φ * (ψ * G.π i) := by simp only [averaging_map_pi_commute, mul_assoc]
    _ = G.π i * φ * G.π i * (ψ * G.π i) := by rw [← stab_pi_triple_identity       h, mul_assoc _ (G.probability_x _), up]
    _ = averaging_map G φ * averaging_map G ψ * G.π i := by rw [mul_assoc (averaging_map G φ), averaging_map_pi_commute, ← averaging_map_pi_commute]; simp only [mul_assoc]

def meet_step_sub (S : M.Sub Unit) (i : ℤ) : M.Sub Unit := (S ⊓ G.upper_tail_sup i).map_algEndo (G.π i)
def stable_part (S : M.Sub Unit) : M.Sub Unit := ⨆ i, meet_step_sub G S i

theorem stable_part_monotone (h : S ≤ T) : stable_part G S ≤ stable_part G T :=
  iSup_mono fun _ => matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_le_of_le _ (inf_le_inf_right _ h)

theorem graded_piece_le_kernel (S : M.Sub Unit) (i : ℤ) : meet_step_sub G S i ≤ sub_of_unit (G.π i) := support_action_le_support _ _

theorem filter_intersection_succ (i : ℤ) : G.upper_tail_sup i ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.comap_algEndo (G.π i) ⊥ = G.upper_tail_sup (i + 1) := by
  refine le_antisymm ?_ (le_inf (G.upper_tail_antitone (by omega)) (le_complement_iff_mul_eq_bot.2 ?_))
  · set A := G.upper_tail_sup i ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.comap_algEndo (G.π i) ⊥
    have fix : A.map_algEndo (G.probability_x (Set.Ici i)) = A := idempotent_mul_eq_self (G.indicator_idempotent_filtration_shift_and_stabilization _) (inf_le_left.trans (G.upper_tail_eq_indicator_icci i).le)
    rw [← fix, eq_add_of_sub_eq (G.indicator_icci_difference i), G.upper_tail_eq_indicator_icci (i + 1)]
    refine (matroid_structure_entropy_decomposition_determinant_2.Sub.map_algEndo_add_le _ _ A).trans (sup_le ?_ (support_action_le_support _ _))
    exact (le_complement_iff_mul_eq_bot.1 inf_le_right).trans_le bot_le
  · rw [G.upper_tail_eq_indicator_icci, ← support_mul_anti_mul, pi_mul_tail_zero, support_eq_bot_iff_x]

theorem length_graded_piece (S : M.Sub Unit) (i : ℤ) :
    finite_strict_complete_distance.log_cubed_bound (meet_step_sub G S i) = finite_strict_complete_distance.log_cubed_bound (S ⊓ G.upper_tail_sup i) - finite_strict_complete_distance.log_cubed_bound (S ⊓ G.upper_tail_sup (i + 1)) := by
  rw [finite_strict_complete_distance.entropy_comap_add (G.π i) (S ⊓ G.upper_tail_sup i), inf_assoc, filter_intersection_succ, add_sub_cancel_right, meet_step_sub]

theorem length_sup_graded_pieces (S : M.Sub Unit) {a b : ℤ} (h : a ≤ b) :
    finite_strict_complete_distance.log_cubed_bound (⨆ i ∈ Set.Ico a b, meet_step_sub G S i) = finite_strict_complete_distance.log_cubed_bound (S ⊓ G.upper_tail_sup a) - finite_strict_complete_distance.log_cubed_bound (S ⊓ G.upper_tail_sup b) := by
  induction b, h using Int.leInduction with
  | base => simp [finite_strict_complete_distance.val_bot_eq_zero_matroid_filtration_valuation]
  | succ b hb ih =>
    have ins : Set.Ico a (b + 1) = insert b (Set.Ico a b) := by
      ext i
      simp only [Set.mem_Ico, Set.mem_insert_iff]
      omega
    have disjoint_spans_preserved : meet_step_sub G S b ⊓ ⨆ i ∈ Set.Ico a b, meet_step_sub G S i = ⊥ :=
      ((G.ker_range_is_compl b).disjoint.mono ((graded_piece_le_kernel G S b).trans (G.pi_le_upper_tail le_rfl))
        (iSup₂_le fun i hi => (graded_piece_le_kernel G S i).trans (G.pi_le_lower_tail hi.2))).eq_bot
    have add := finite_strict_complete_distance.modular_law (meet_step_sub G S b) (⨆ i ∈ Set.Ico a b, meet_step_sub G S i)
    rw [disjoint_spans_preserved, finite_strict_complete_distance.val_bot_eq_zero_matroid_filtration_valuation, add_zero, ih, length_graded_piece] at add
    rw [ins, iSup_insert, add]
    ring

theorem stable_part_preserves_length (S : M.Sub Unit) : finite_strict_complete_distance.log_cubed_bound (stable_part G S) = finite_strict_complete_distance.log_cubed_bound S := by
  have mono : Monotone fun n : ℕ => ⨆ i ∈ Set.Ico (-n : ℤ) n, meet_step_sub G S i := fun m n h =>
    biSup_mono fun i hi => ⟨by have := hi.1; omega, by have := hi.2; omega⟩
  have all : ⨆ n : ℕ, ⨆ i ∈ Set.Ico (-n : ℤ) n, meet_step_sub G S i = stable_part G S :=
    le_antisymm (iSup_le fun _ => iSup₂_le fun i _ => le_iSup _ i) (iSup_le fun i =>
      le_iSup_of_le (i.natAbs + 1) (le_iSup₂_of_le i ⟨by omega, by omega⟩ le_rfl))
  have lim := valued_complete_lattice.val_monotone_tendsto_iSup mono
  rw [all] at lim
  have anti : Antitone fun i => S ⊓ G.upper_tail_sup i := fun _ _ h => inf_le_inf_left S (G.upper_tail_antitone h)
  have low : Tendsto (fun n : ℕ => val (S ⊓ G.upper_tail_sup (-n))) atTop (𝓝 (val S)) := by
    have mono' : Monotone fun n : ℕ => G.upper_tail_sup (-n) := fun _ _ h => G.upper_tail_antitone (by omega)
    have top : ⨆ n : ℕ, G.upper_tail_sup (-n) = ⊤ := top_le_iff.1 (G.upper_filtration_sup_is_top.ge.trans (iSup_le fun i =>
      le_iSup_of_le i.natAbs (G.upper_tail_antitone (by omega))))
    have := valued_complete_lattice.val_monotone_tendsto_iSup (a := fun n : ℕ => S ⊓ G.upper_tail_sup (-n)) fun _ _ h => anti (by omega)
    rwa [← valued_complete_lattice.inf_iSup_distrib mono'.directed_le, top, inf_top_eq] at this
  have high : Tendsto (fun n : ℕ => val (S ⊓ G.upper_tail_sup n)) atTop (𝓝 0) := by
    have := valued_complete_lattice.val_antitone_tendsto_iInf anti
    rw [← inf_iInf, G.upper_filtration_inf_is_bot, inf_bot_eq, valued_complete_lattice.val_bot] at this
    exact this.comp tendsto_natCast_atTop_atTop
  refine tendsto_nhds_unique lim ?_
  simpa only [sub_zero, finite_strict_complete_distance.val_unfold, ← length_sup_graded_pieces G S (neg_le_self (Int.natCast_nonneg _))] using low.sub high

variable {G} in
theorem fixpoint_x (h : ∀ i, Stab (G.π i) S) : stable_part G S = S :=
  finite_strict_complete_distance.rank_antisymm_matroid_filtration_valuation_2 (iSup_le fun i => (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_le_of_le _ inf_le_left).trans (h i)) (stable_part_preserves_length G S).ge

theorem stable_part_top : stable_part G ⊤ = ⊤ := fixpoint_x fun _ => le_top

variable {G} in
theorem stable_part_map_le (h : ∀ i, Stab φ (G.upper_tail_sup i)) (S : M.Sub Unit) :
    (stable_part G S).map_algEndo (averaging_map G φ) ≤ stable_part G (S.map_algEndo φ) := by
  rw [stable_part, finite_strict_complete_distance.sub_map_iSup]
  refine iSup_mono fun i => ?_
  have fix : (S ⊓ G.upper_tail_sup i).map_algEndo (G.probability_x (Set.Ici i)) = S ⊓ G.upper_tail_sup i :=
    idempotent_mul_eq_self (G.indicator_idempotent_filtration_shift_and_stabilization _) (inf_le_right.trans (G.upper_tail_eq_indicator_icci i).le)
  rw [meet_step_sub, ← matroid_structure_entropy_decomposition_determinant_2.Sub.map_algEndo_mul, averaging_map_pi_commute, ← stab_pi_triple_identity h, matroid_structure_entropy_decomposition_determinant_2.Sub.map_algEndo_mul, fix, matroid_structure_entropy_decomposition_determinant_2.Sub.map_algEndo_mul]
  exact matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_le_of_le _ (le_inf (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_le_of_le φ inf_le_left)
    ((matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_le_of_le φ inf_le_right).trans (h i)))

variable {G} in
theorem kernel_stable_part_le (h : ∀ i, Stab φ (G.upper_tail_sup i)) : sub_of_unit (averaging_map G φ) ≤ stable_part G (sub_of_unit φ) := by
  simpa only [stable_part_top, sub_of_unit] using stable_part_map_le h ⊤

variable {G} in
theorem induced_map_length_le (h : ∀ i, Stab φ (G.upper_tail_sup i)) : finite_strict_complete_distance.rank_in_subset (averaging_map G φ) ≤ finite_strict_complete_distance.rank_in_subset φ :=
  (finite_strict_complete_distance.rank_mono_2 (kernel_stable_part_le h)).trans_eq (stable_part_preserves_length G _)

variable {G} in
theorem stable_part_unit_map_eq {u : (weighted_family M)ˣ} (h : ∀ i, Stab u.1 (G.upper_tail_sup i)) (h' : ∀ i, Stab u⁻¹.1 (G.upper_tail_sup i))
    (S : M.Sub Unit) : (stable_part G S).map_algEndo (averaging_map G u.1) = stable_part G (S.map_algEndo u.1) := by
  let v : (weighted_family M)ˣ := ⟨averaging_map G u.1, averaging_map G u⁻¹.1, by rw [← induced_map_mul_graded_stable_part h h', Units.mul_inv, averaging_map_one],
    by rw [← induced_map_mul_graded_stable_part h' h, Units.inv_mul, averaging_map_one]⟩
  refine finite_strict_complete_distance.rank_antisymm_matroid_filtration_valuation_2 (stable_part_map_le h S) ?_
  rw [stable_part_preserves_length, unit_cardinality_invariance u, ← stable_part_preserves_length G S]
  exact (unit_cardinality_invariance v _).ge

end entropy_decomposition_determinant.module_map_teichmuller.graded_stable_part
