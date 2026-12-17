module
public import Proofs.approximable_lattice
import Proofs.modular_lattice_metric_2

@[expose] public section

open Filter Topology
noncomputable section
namespace entropy_decomposition_determinant
namespace matrix_step_filtration_foundations
namespace cauchy_approximation_convergence
open valued_lattice
variable {K : Type} [Field K] {Λ : chain_threshold_structure K} {M : finite_strict_complete_distance.{0} K}
private theorem one_point_coord_nonzero (s : OnePoint K) : scaled_y0 s ≠ 0 := by
  induction s using OnePoint.rec <;> simp [scaled_y0]

theorem pull_at_shifted_index (𝔟 : integral_element_structure M) (f : ℕ) : (𝔟.pull Λ).at Λ (f + 1) = 𝔟.at Λ f := by
  funext s
  simp only [integral_element_structure.at]
  rw [𝔟.pull_map_point Λ _ (one_point_coord_nonzero _)]
  congr 1
  induction s using OnePoint.rec <;>
    simp [scaled_y0, chain_threshold_structure.factorization_exponent_stability_result, -Function.iterate_succ, Function.iterate_succ_apply']

private theorem approx_step_succ {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : integral_element_structure M} {ε : ℝ} (h : witt_congruence_pair Λ x f 𝔟 ε) :
    witt_congruence_pair Λ x (f + 1) (𝔟.pull Λ) ε :=
  ⟨(𝔟.pull_scales_by_q Λ).2.1.2 h.1, fun s => by rw [pull_at_shifted_index]; exact h.2 s⟩

theorem approx_monotone_step {x : OnePoint K → M.Sub Unit} {f g : ℕ} {𝔟 : integral_element_structure M} {ε : ℝ} (h : witt_congruence_pair Λ x f 𝔟 ε)
    (hfg : f ≤ g) : ∃ 𝔠, witt_congruence_pair Λ x g 𝔠 ε := by
  induction g, hfg using Nat.le_induction with
  | base => exact ⟨𝔟, h⟩
  | succ g _ ih => obtain ⟨𝔠, h_span_def⟩ := ih; exact ⟨_, approx_step_succ h_span_def⟩

theorem approx_common_step (x y : transfer_structure_embedding_tower_proportionality Λ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ f 𝔞 𝔟, witt_congruence_pair Λ x.1 f 𝔞 ε ∧ witt_congruence_pair Λ y.1 f 𝔟 ε := by
  obtain ⟨⟨f, 𝔞, ha⟩, ⟨g, 𝔟, hb⟩⟩ := And.intro (x.2 ε hε) (y.2 ε hε)
  obtain ⟨⟨h_approx_extension, ha'⟩, ⟨approx_extension, hb'⟩⟩ :=
    And.intro (approx_monotone_step ha (le_max_left f g)) (approx_monotone_step hb (le_max_right f g))
  exact ⟨_, h_approx_extension, approx_extension, ha', hb'⟩

theorem at_val_eq_cauchy_approximation_convergence_3 (𝔟 : integral_element_structure M) (f : ℕ) (s : OnePoint K) : val (𝔟.at Λ f s) = 𝔟.rank_in_subset := 𝔟.norm_of_eq_step_size (one_point_coord_nonzero _)
theorem elem_val_eq (x : transfer_structure_embedding_tower_proportionality Λ M) (s : OnePoint K) : val (x.1 s) = x.rank_in_subset := by
  show val (x.1 s) = val (x.1 OnePoint.infty)
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨f, 𝔟, h⟩ := x.2 (ε / 2) (half_pos hε)
  have h1 := abs_le.1 ((abs_val_diff_le_dist_modular_lattice_metric_3 (x.1 s) _).trans (h.2 s))
  have h2 := abs_le.1 ((abs_val_diff_le_dist_modular_lattice_metric_3 (x.1 OnePoint.infty) _).trans (h.2 OnePoint.infty))
  rw [at_val_eq_cauchy_approximation_convergence_3] at h1 h2
  exact (Real.dist_eq _ _).le.trans (abs_le.2 ⟨by linarith, by linarith⟩)

theorem approx_implies_cauchy {g : OnePoint K → M.Sub Unit} (h : ∀ ε > 0, ∃ c : transfer_structure_embedding_tower_proportionality Λ M, ∀ s, D1_lt_d (g s) (c.1 s) ≤ ε) :
    approximable_matrix_step_filtration_foundations Λ g := by
  intro ε hε
  obtain ⟨c, hc⟩ := h (ε / 2) (half_pos hε)
  obtain ⟨f, 𝔟, h_basis_le⟩ := c.2 (ε / 2) (half_pos hε)
  exact ⟨f, 𝔟, h_basis_le.1, fun s => (edist_triangle_inequality _ (c.1 s) _).trans (by linarith [hc s, h_basis_le.2 s])⟩
theorem cauchy_sequence_has_limit_cauchy_approximation_convergence_3 (c : ℕ → transfer_structure_embedding_tower_proportionality Λ M) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ m n s, D1_lt_d ((c m).1 s) ((c n).1 s) ≤ δ m + δ n) :
    ∃ b : transfer_structure_embedding_tower_proportionality Λ M, ∀ n s, D1_lt_d (b.1 s) ((c n).1 s) ≤ δ n := by
  have hC : ∀ ε > 0, ∃ k, ∀ n ≥ k, δ n < ε / 2 := fun ε hε =>
    eventually_atTop.1 (hδ.eventually (gt_mem_nhds (half_pos hε)))
  choose b hb using fun s => existence_of_phi_good_function_structure (fun n => (c n).1 s) fun ε hε => by
    obtain ⟨k, hk⟩ := hC ε hε
    exact ⟨k, fun m hm n hn => (h m n s).trans_lt (by linarith [hk m hm, hk n hn])⟩
  have key : ∀ n s, D1_lt_d (b s) ((c n).1 s) ≤ δ n := fun n s => by
    have := ge_of_tendsto' ((hb s).add (hδ.add_const (δ n))) fun m =>
      (edist_triangle_inequality (b s) ((c m).1 s) ((c n).1 s)).trans (by rw [dist_comm_modular_lattice_metric_3 (b s)]; exact add_le_add le_rfl (h m n s))
    simpa using this
  refine ⟨⟨b, approx_implies_cauchy fun ε hε => ?_⟩, key⟩
  obtain ⟨k, hk⟩ := hC ε hε
  exact ⟨c k, fun s => (key k s).trans (by linarith [hk k le_rfl])⟩

theorem subadditivity_meet {L : Type*} [Lattice L] [valued_lattice L] (a b a' b' : L) :
    D1_lt_d (a ⊓ a') (b ⊓ b') ≤ D1_lt_d a b + D1_lt_d a' b' := by
  linarith [four_element_inequality a b a' b', dist_nonneg_modular_lattice_metric (a ⊔ a') (b ⊔ b')]
theorem subadditivity_join {L : Type*} [Lattice L] [valued_lattice L] (a b a' b' : L) :
    D1_lt_d (a ⊔ a') (b ⊔ b') ≤ D1_lt_d a b + D1_lt_d a' b' := by
  linarith [four_element_inequality a b a' b', dist_nonneg_modular_lattice_metric (a ⊓ a') (b ⊓ b')]

theorem tendsto_cofinite_cauchy_approximation_convergence_3 (f : ℕ) : Tendsto (Λ.factorization_exponent_stability_result f) cofinite cofinite :=
  Function.Injective.tendsto_cofinite (Option.map_injective (Λ.φ.symm.injective.iterate f))

variable [Infinite K]

theorem inf_at_tendsto_meet_value {𝔞 𝔟 : integral_element_structure M} (ha : 𝔞.bdd_above_condition) (hb : 𝔟.bdd_above_condition) (f : ℕ) :
    Tendsto (fun s => val (𝔞.at Λ f s ⊓ 𝔟.at Λ f s)) cofinite (𝓝 (𝔞.good_map_inter 𝔟).rank_in_subset) :=
  (integral_element_structure.inf_tendsto ha hb).comp (tendsto_cofinite_cauchy_approximation_convergence_3 f)

theorem meet_bound_everywhere (x y : transfer_structure_embedding_tower_proportionality Λ M) {c : ℝ} (h : ∀ᶠ s in cofinite, c ≤ val (x.1 s ⊓ y.1 s))
    (s : OnePoint K) : c ≤ val (x.1 s ⊓ y.1 s) := by
  have : Infinite (OnePoint K) := Infinite.of_injective _ OnePoint.coe_injective
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨f, 𝔞, 𝔟, ha, hb⟩ := approx_common_step x y (show 0 < ε / 4 by positivity)
  have Z_satisfies_relation : ∀ t, |val (x.1 t ⊓ y.1 t) - val (𝔞.at Λ f t ⊓ 𝔟.at Λ f t)| ≤ ε / 2 := fun t =>
    (abs_val_diff_le_dist_modular_lattice_metric_3 _ _).trans ((subadditivity_meet _ _ _ _).trans (by linarith [ha.2 t, hb.2 t]))
  have hrk : c - ε / 2 ≤ (𝔞.good_map_inter 𝔟).rank_in_subset := ge_of_tendsto (inf_at_tendsto_meet_value (Λ := Λ) ha.1 hb.1 f)
    (h.mono fun t ht => by linarith [(abs_le.1 (Z_satisfies_relation t)).2])
  have hs : (𝔞.good_map_inter 𝔟).rank_in_subset ≤ val (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) := integral_element_structure.meet_val_bound 𝔞 𝔟 (one_point_coord_nonzero _)
  linarith [(abs_le.1 (Z_satisfies_relation s)).1]

theorem rel_bound_everywhere (x y : transfer_structure_embedding_tower_proportionality Λ M) {ε : ℝ} (h : ∀ᶠ s in cofinite, rel (x.1 s) (y.1 s) ≤ ε)
    (s : OnePoint K) : rel (x.1 s) (y.1 s) ≤ ε := by
  have key : ∀ t, rel (x.1 t) (y.1 t) = x.rank_in_subset - val (x.1 t ⊓ y.1 t) := fun t => by rw [valued_lattice.rel, elem_val_eq]
  have := meet_bound_everywhere x y (c := x.rank_in_subset - ε) (h.mono fun t ht => by linarith [key t]) s
  linarith [key s]

theorem dist_bound_everywhere (x y : transfer_structure_embedding_tower_proportionality Λ M) {ε : ℝ} (h : ∀ᶠ s in cofinite, D1_lt_d (x.1 s) (y.1 s) ≤ ε)
    (s : OnePoint K) : D1_lt_d (x.1 s) (y.1 s) ≤ ε := by
  have key : ∀ t, D1_lt_d (x.1 t) (y.1 t) = x.rank_in_subset + y.rank_in_subset - 2 * val (x.1 t ⊓ y.1 t) := fun t => by
    rw [formula_modular_lattice_metric, elem_val_eq, elem_val_eq]
  have := meet_bound_everywhere x y (c := (x.rank_in_subset + y.rank_in_subset - ε) / 2) (h.mono fun t ht => by linarith [key t]) s
  linarith [key s]

theorem le_of_rel_tendsto_zero {x y : transfer_structure_embedding_tower_proportionality Λ M} {δ : OnePoint K → ℝ} (hδ : Tendsto δ cofinite (𝓝 0))
    (h : ∀ s, rel (x.1 s) (y.1 s) ≤ δ s) : x ≤ y := fun s =>
  le_of_rel_nonpos_modular_lattice_metric_3 (le_of_forall_gt_imp_ge_of_dense fun _ hε =>
    rel_bound_everywhere x y ((hδ.eventually (eventually_le_nhds hε)).mono fun t ht => (h t).trans ht) s)

theorem exists_lifting_for {g : OnePoint K → M.Sub Unit}
    (h : ∀ ε > 0, ∃ c : transfer_structure_embedding_tower_proportionality Λ M, ∀ᶠ s in cofinite, D1_lt_d (c.1 s) (g s) ≤ ε) :
    ∃ c : transfer_structure_embedding_tower_proportionality Λ M, Tendsto (fun s => D1_lt_d (c.1 s) (g s)) cofinite (𝓝 0) := by
  choose c hc using fun n : ℕ => h (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  obtain ⟨b, hb⟩ := cauchy_sequence_has_limit_cauchy_approximation_convergence_3 c tendsto_one_div_add_atTop_nhds_zero_nat fun m n s => by
    show _ ≤ 1 / ((m : ℝ) + 1) + 1 / ((n : ℝ) + 1)
    exact dist_bound_everywhere _ _ (((hc m).and (hc n)).mono fun t ht =>
      (edist_triangle_inequality _ (g t) _).trans (by rw [dist_comm_modular_lattice_metric_3 (g t)]; linarith [ht.1, ht.2])) s
  refine ⟨b, tendsto_order.2 ⟨fun a ha => .of_forall fun s => ha.trans_le (dist_nonneg_modular_lattice_metric _ _), fun a ha => ?_⟩⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos ha)
  exact (hc n).mono fun s hs => by
    have h1 : D1_lt_d (b.1 s) ((c n).1 s) ≤ 1 / ((n : ℝ) + 1) := hb n s
    linarith [edist_triangle_inequality (b.1 s) ((c n).1 s) (g s)]

end cauchy_approximation_convergence
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
