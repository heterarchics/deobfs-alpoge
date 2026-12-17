module

public import Proofs.approximable_basis_lattice
import Proofs.lattice_val_pair_ineq

@[expose] public section

open Filter Topology
noncomputable section
namespace entropy_decomposition_determinant
namespace matrix_step_filtration_foundations
namespace cauchy_approximation_convergence
open valued_lattice
variable {K : Type} [Field K] {Λ : chain_threshold_structure K} {M : finite_strict_complete_distance.{0} K}

theorem pull_at_succ_eq_at (𝔟 : integral_element_structure M) (f : ℕ) : (𝔟.pull Λ).at Λ (f + 1) = 𝔟.at Λ f := funext fun s => by
  rw [integral_element_structure.at, integral_element_structure.at, integral_element_structure.pull_map_point _ _ _ (pair_s_one_ne_zero _), ← chain_threshold_structure.up_decomposition, chain_threshold_structure.frobenius_up_succ_commutes]

theorem approx_extension_to_larger_index {x : OnePoint K → M.Sub Unit} {f g : ℕ} {𝔟 : integral_element_structure M} {ε : ℝ} (h : witt_congruence_pair Λ x f 𝔟 ε)
    (hfg : f ≤ g) : ∃ 𝔠, witt_congruence_pair Λ x g 𝔠 ε := by
  induction hfg with
  | refl => exact ⟨𝔟, h⟩
  | step _ ih =>
    obtain ⟨𝔠, hc⟩ := ih
    exact ⟨𝔠.pull Λ, (𝔠.pull_scales Λ).2.1.2 hc.1, fun s => (pull_at_succ_eq_at 𝔠 _).symm ▸ hc.2 s⟩

theorem common_approximation_index (x y : iteration_data Λ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ f 𝔞 𝔟, witt_congruence_pair Λ x.1 f 𝔞 ε ∧ witt_congruence_pair Λ y.1 f 𝔟 ε := by
  obtain ⟨f, 𝔞, ha⟩ := x.2 ε hε
  obtain ⟨g, 𝔟, hb⟩ := y.2 ε hε
  obtain ⟨h_approx_extension, ha'⟩ := approx_extension_to_larger_index ha (le_max_left f g)
  obtain ⟨approx_extension_2, hb'⟩ := approx_extension_to_larger_index hb (le_max_right f g)
  exact ⟨_, h_approx_extension, approx_extension_2, ha', hb'⟩

theorem at_val_eq_cauchy_approximation_convergence_2 (𝔟 : integral_element_structure M) (f : ℕ) (s : OnePoint K) : val (𝔟.at Λ f s) = 𝔟.rank_in_subset := 𝔟.pointwise_equals_global_limit (pair_s_one_ne_zero _)

theorem x1_val_eq (x : iteration_data Λ M) (s : OnePoint K) : val (x.1 s) = x.rank_in_subset := by
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  obtain ⟨f, 𝔟, hb⟩ := x.2 _ (half_pos hε)
  have h₁ := abs_le.1 ((abs_val_diff_le_dist_modular_lattice_metric_2 _ _).trans (hb.2 s))
  have h₂ := abs_le.1 ((abs_val_diff_le_dist_modular_lattice_metric_2 _ _).trans (hb.2 OnePoint.infty))
  rw [at_val_eq_cauchy_approximation_convergence_2] at h₁ h₂
  rw [iteration_data.rank_in_subset, ← finite_strict_complete_distance.val_unfold, abs_le]
  constructor <;> linarith

theorem uniform_approx_implies_cauchy {g : OnePoint K → M.Sub Unit} (h : ∀ ε > 0, ∃ c : iteration_data Λ M, ∀ s, discr_abs_ge_one (g s) (c.1 s) ≤ ε) :
    approximable_matrix_step_filtration_foundations Λ g := fun ε hε => by
  obtain ⟨c, hc⟩ := h _ (half_pos hε)
  obtain ⟨f, 𝔟, hb⟩ := c.2 _ (half_pos hε)
  exact ⟨f, 𝔟, hb.1, fun s => by linarith [triangle_inequality_relation (g s) (c.1 s) (𝔟.at Λ f s), hc s, hb.2 s]⟩

theorem cauchy_sequence_has_limit_cauchy_approximation_convergence_2 (c : ℕ → iteration_data Λ M) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ m n s, discr_abs_ge_one ((c m).1 s) ((c n).1 s) ≤ δ m + δ n) : ∃ b : iteration_data Λ M, ∀ n s, discr_abs_ge_one (b.1 s) ((c n).1 s) ≤ δ n := by
  have lim : ∀ s, ∃ b, Tendsto (fun n => discr_abs_ge_one ((c n).1 s) b) atTop (𝓝 0) := fun s => bounded_seq_has_limit _ fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (hδ.eventually_lt_const (half_pos hε))
    exact ⟨k, fun m hm n hn => by linarith [h m n s, hk m hm, hk n hn]⟩
  choose b hb using lim
  have of_target : ∀ n s, discr_abs_ge_one (b s) ((c n).1 s) ≤ δ n := fun n s => by
    refine ge_of_tendsto' (by simpa using ((hb s).add hδ).add_const (δ n)) fun m => ?_
    linarith [triangle_inequality_relation (b s) ((c m).1 s) ((c n).1 s), dist_comm_modular_lattice_metric_2 (b s) ((c m).1 s), h m n s]
  refine ⟨⟨b, uniform_approx_implies_cauchy fun ε hε => ?_⟩, of_target⟩
  obtain ⟨n, hn⟩ := (hδ.eventually_lt_const hε).exists
  exact ⟨c n, fun s => (of_target n s).trans hn.le⟩

theorem subadditivity_meet {L : Type*} [Lattice L] [valued_lattice L] (a b a' b' : L) :
    discr_abs_ge_one (a ⊓ a') (b ⊓ b') ≤ discr_abs_ge_one a b + discr_abs_ge_one a' b' := by
  linarith [val_pair_four_element_ineq a b a' b', symmetric_rel_nonneg (a ⊔ a') (b ⊔ b')]

theorem subadditivity_join {L : Type*} [Lattice L] [valued_lattice L] (a b a' b' : L) :
    discr_abs_ge_one (a ⊔ a') (b ⊔ b') ≤ discr_abs_ge_one a b + discr_abs_ge_one a' b' := by
  linarith [val_pair_four_element_ineq a b a' b', symmetric_rel_nonneg (a ⊓ a') (b ⊓ b')]

theorem tendsto_cofinite_cauchy_approximation_convergence_2 (f : ℕ) : Tendsto (Λ.exists_root_extending_independent_tuple f) cofinite cofinite :=
  (Function.LeftInverse.injective (Λ.up_down_id_one_point f)).tendsto_cofinite

variable [Infinite K]

theorem inf_at_tendsto_meet_value {𝔞 𝔟 : integral_element_structure M} (ha : 𝔞.bdd_above_condition) (hb : 𝔟.bdd_above_condition) (f : ℕ) :
    Tendsto (fun s => val (𝔞.at Λ f s ⊓ 𝔟.at Λ f s)) cofinite (𝓝 (𝔞.combine_x 𝔟).rank_in_subset) :=
  (integral_element_structure.tendsto_inf_of_pair ha hb).comp (tendsto_cofinite_cauchy_approximation_convergence_2 f)

theorem eventually_le_implies_pointwise_le (x y : iteration_data Λ M) {c : ℝ} (h : ∀ᶠ s in cofinite, c ≤ val (x.1 s ⊓ y.1 s))
    (s : OnePoint K) : c ≤ val (x.1 s ⊓ y.1 s) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨f, 𝔞, 𝔟, ha, hb⟩ := common_approximation_index x y (ε := ε / 4) (by positivity)
  have of_target : ∀ t, |val (x.1 t ⊓ y.1 t) - val (𝔞.at Λ f t ⊓ 𝔟.at Λ f t)| ≤ ε / 2 := fun t => by
    linarith [abs_val_diff_le_dist_modular_lattice_metric_2 (x.1 t ⊓ y.1 t) (𝔞.at Λ f t ⊓ 𝔟.at Λ f t),
      subadditivity_meet (x.1 t) (𝔞.at Λ f t) (y.1 t) (𝔟.at Λ f t), ha.2 t, hb.2 t]
  have h₁ : c - ε / 2 ≤ (𝔞.combine_x 𝔟).rank_in_subset :=
    ge_of_tendsto (inf_at_tendsto_meet_value (Λ := Λ) ha.1 hb.1 f)
      (h.mono fun t ht => by linarith [(abs_le.1 (of_target t)).2])
  have h₂ : (𝔞.combine_x 𝔟).rank_in_subset ≤ val (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) := integral_element_structure.meet_val_lower_bound 𝔞 𝔟 (pair_s_one_ne_zero _)
  linarith [(abs_le.1 (of_target s)).1]

theorem eventually_rel_le_implies_pointwise (x y : iteration_data Λ M) {ε : ℝ} (h : ∀ᶠ s in cofinite, rel (x.1 s) (y.1 s) ≤ ε)
    (s : OnePoint K) : rel (x.1 s) (y.1 s) ≤ ε := by
  simp only [rel, x1_val_eq, sub_le_comm] at h ⊢
  exact eventually_le_implies_pointwise_le x y h s

theorem eventually_dist_le_implies_pointwise (x y : iteration_data Λ M) {ε : ℝ} (h : ∀ᶠ s in cofinite, discr_abs_ge_one (x.1 s) (y.1 s) ≤ ε)
    (s : OnePoint K) : discr_abs_ge_one (x.1 s) (y.1 s) ≤ ε := by
  simp only [val_pair_formula, x1_val_eq] at h ⊢
  linarith [eventually_le_implies_pointwise_le x y (c := (x.rank_in_subset + y.rank_in_subset - ε) / 2) (h.mono fun t ht => by linarith) s]

theorem rel_squeeze {x y : iteration_data Λ M} {δ : OnePoint K → ℝ} (hδ : Tendsto δ cofinite (𝓝 0))
    (h : ∀ s, rel (x.1 s) (y.1 s) ≤ δ s) : x ≤ y := fun s =>
  le_of_rel_nonpos_modular_lattice_metric_2 (le_of_forall_pos_le_add fun ε hε => (zero_add ε).symm ▸
    eventually_rel_le_implies_pointwise x y ((hδ.eventually_lt_const hε).mono fun t ht => (h t).trans ht.le) s)

theorem surj_units_and_elements {g : OnePoint K → M.Sub Unit}
    (h : ∀ ε > 0, ∃ c : iteration_data Λ M, ∀ᶠ s in cofinite, discr_abs_ge_one (c.1 s) (g s) ≤ ε) :
    ∃ c : iteration_data Λ M, Tendsto (fun s => discr_abs_ge_one (c.1 s) (g s)) cofinite (𝓝 0) := by
  choose c hc using fun n : ℕ => h (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  have lim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨b, hb⟩ := cauchy_sequence_has_limit_cauchy_approximation_convergence_2 c lim fun m n => eventually_dist_le_implies_pointwise _ _ <| by
    filter_upwards [hc m, hc n] with s hm hn
    linarith [triangle_inequality_relation ((c m).1 s) (g s) ((c n).1 s), dist_comm_modular_lattice_metric_2 (g s) ((c n).1 s)]
  refine ⟨b, tendsto_order.2 ⟨fun ε hε => .of_forall fun s => hε.trans_le (symmetric_rel_nonneg _ _), fun ε hε => ?_⟩⟩
  obtain ⟨n, hn⟩ := (lim.eventually_lt_const (half_pos hε)).exists
  filter_upwards [hc n] with s hs
  linarith [triangle_inequality_relation (b.1 s) ((c n).1 s) (g s), hb n s]

end cauchy_approximation_convergence
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
