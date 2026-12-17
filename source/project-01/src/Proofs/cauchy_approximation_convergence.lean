module

public import Proofs.approximation_convergence

@[expose] public section

open Filter Topology
noncomputable section
namespace entropy_decomposition_determinant
namespace matrix_step_filtration_foundations
namespace cauchy_approximation_convergence
open valued_lattice
variable {K : Type} [Field K] {Λ : chain_threshold_structure K} {M : finite_strict_complete_distance.{0} K}

theorem unit_submodule_is_le_all (S : M.Sub Unit) : approximable_matrix_step_filtration_foundations Λ fun _ => S := by
  have e : (integral_element_structure.const S).at Λ 0 = fun _ => S := funext fun s => integral_element_structure.const_eval_eq S _
  exact e ▸ iteration_data.basis_at_approximable (integral_element_structure.const_bounded_density_zero S).1 0

theorem rank_strictly_monotone : StrictMono (iteration_data.rank_in_subset : iteration_data Λ M → ℝ) := fun x y h => by
  have hle : x.rank_in_subset ≤ y.rank_in_subset := val_monotone_modular_lattice_metric_2 (h.le OnePoint.infty)
  refine hle.lt_of_ne fun e => h.ne (iteration_data.ext fun s => val_antisymm (h.le s) ?_)
  rw [x1_val_eq, x1_val_eq, e]

theorem pointwise_limit_is_cauchy {g : OnePoint K → M.Sub Unit} {a : ℕ → iteration_data Λ M}
    (lim : ∀ s, Tendsto (fun n => (a n).rank_in_subset) atTop (𝓝 (val (g s))))
    (h : ∀ n s, discr_abs_ge_one (g s) ((a n).1 s) = |val (g s) - (a n).rank_in_subset|) : approximable_matrix_step_filtration_foundations Λ g := uniform_approx_implies_cauchy fun ε hε => by
  have h₀ : Tendsto (fun n => |val (g OnePoint.infty) - (a n).rank_in_subset|) atTop (𝓝 0) := by
    simpa using ((lim OnePoint.infty).const_sub (val (g OnePoint.infty))).abs
  obtain ⟨n, hn⟩ := (h₀.eventually_lt_const hε).exists
  exact ⟨a n, fun s => by rw [h, tendsto_nhds_unique (lim s) (lim OnePoint.infty)]; exact hn.le⟩

theorem monotone_seq_has_limit_complete_lattice_valuation_rank (a : ℕ → iteration_data Λ M) (h : Monotone a) :
    ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n => (a n).rank_in_subset) atTop (𝓝 b.rank_in_subset) := by
  have le : ∀ n s, (a n).1 s ≤ ⨆ n, (a n).1 s := fun n s => le_iSup (fun n => (a n).1 s) n
  have lim : ∀ s, Tendsto (fun n => (a n).rank_in_subset) atTop (𝓝 (val (⨆ n, (a n).1 s))) := fun s => by
    simpa only [x1_val_eq] using valued_complete_lattice.val_monotone_tendsto_iSup (a := fun n => (a n).1 s) fun _ _ hmn => h hmn s
  refine ⟨⟨_, pointwise_limit_is_cauchy lim fun n s => ?_⟩, le, lim OnePoint.infty⟩
  rw [dist_comm_modular_lattice_metric_2, dist_eq_rank_sub (le n s), ← x1_val_eq (a n) s, abs_of_nonneg (sub_nonneg.2 (val_monotone_modular_lattice_metric_2 (le n s)))]

theorem antitone_seq_has_limit_complete_lattice_valuation_rank (a : ℕ → iteration_data Λ M) (h : Antitone a) :
    ∃ b, (∀ n, b ≤ a n) ∧ Tendsto (fun n => (a n).rank_in_subset) atTop (𝓝 b.rank_in_subset) := by
  have le : ∀ n s, ⨅ n, (a n).1 s ≤ (a n).1 s := fun n s => iInf_le (fun n => (a n).1 s) n
  have lim : ∀ s, Tendsto (fun n => (a n).rank_in_subset) atTop (𝓝 (val (⨅ n, (a n).1 s))) := fun s => by
    simpa only [x1_val_eq] using valued_complete_lattice.val_antitone_tendsto_iInf (a := fun n => (a n).1 s) fun _ _ hmn => h hmn s
  refine ⟨⟨_, pointwise_limit_is_cauchy lim fun n s => ?_⟩, le, lim OnePoint.infty⟩
  rw [dist_eq_rank_sub (le n s), ← x1_val_eq (a n) s, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (val_monotone_modular_lattice_metric_2 (le n s)))]

theorem distance_tendsto_val {c : iteration_data Λ M} {g : OnePoint K → M.Sub Unit}
    (h : Tendsto (fun s => discr_abs_ge_one (c.1 s) (g s)) cofinite (𝓝 0)) : Tendsto (fun s => val (g s)) cofinite (𝓝 c.rank_in_subset) :=
  tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun s => by
    rw [Real.dist_eq, abs_sub_comm, ← x1_val_eq c s]
    exact abs_val_diff_le_dist_modular_lattice_metric_2 _ _) h)

private theorem rel_le_graded_stable_part {L : Type*} [Lattice L] [valued_lattice L] (a b : L) : rel a b ≤ discr_abs_ge_one a b := by
  linarith [symmetric_rel_decomposition a b, rel_nonneg_modular_lattice_metric_2 b a]

variable [Infinite K]

section valuation_growth_and_submultiplicativity
variable {𝔞 𝔟 : integral_element_structure M} (ha : 𝔞.bdd_above_condition) (hb : 𝔟.bdd_above_condition) (f : ℕ)
include ha hb

theorem meet_approx_tendsto_zero :
    Tendsto (fun s => discr_abs_ge_one ((𝔞.combine_x 𝔟).at Λ f s) (𝔞.at Λ f s ⊓ 𝔟.at Λ f s)) cofinite (𝓝 0) := by
  have le : ∀ s, (𝔞.combine_x 𝔟).at Λ f s ≤ 𝔞.at Λ f s ⊓ 𝔟.at Λ f s := fun s =>
    le_inf (integral_element_structure.valuation_monotone_in_basis (integral_element_structure.le_iff_forall_b_le.2 fun _ => inf_le_left) _) (integral_element_structure.valuation_monotone_in_basis (integral_element_structure.le_iff_forall_b_le.2 fun _ => inf_le_right) _)
  simpa only [dist_eq_rank_sub (le _), at_val_eq_cauchy_approximation_convergence_2, sub_self] using
    (inf_at_tendsto_meet_value (Λ := Λ) ha hb f).sub_const (𝔞.combine_x 𝔟).rank_in_subset

theorem join_approx_tendsto_zero :
    Tendsto (fun s => discr_abs_ge_one ((𝔞.merge_two_families 𝔟).at Λ f s) (𝔞.at Λ f s ⊔ 𝔟.at Λ f s)) cofinite (𝓝 0) := by
  have le : ∀ s, 𝔞.at Λ f s ⊔ 𝔟.at Λ f s ≤ (𝔞.merge_two_families 𝔟).at Λ f s := fun s =>
    sup_le (integral_element_structure.valuation_monotone_in_basis integral_element_structure.first_le_join _) (integral_element_structure.valuation_monotone_in_basis integral_element_structure.second_le_join _)
  have e : ∀ s, discr_abs_ge_one ((𝔞.merge_two_families 𝔟).at Λ f s) (𝔞.at Λ f s ⊔ 𝔟.at Λ f s) =
      val (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) - (𝔞.combine_x 𝔟).rank_in_subset := fun s => by
    have := val_add_lattice (𝔞.at Λ f s) (𝔟.at Λ f s)
    rw [at_val_eq_cauchy_approximation_convergence_2, at_val_eq_cauchy_approximation_convergence_2] at this
    rw [dist_comm_modular_lattice_metric_2, dist_eq_rank_sub (le s), at_val_eq_cauchy_approximation_convergence_2]
    linarith [integral_element_structure.join_measure_additivity ha hb]
  simpa only [e, sub_self] using (inf_at_tendsto_meet_value (Λ := Λ) ha hb f).sub_const (𝔞.combine_x 𝔟).rank_in_subset
end valuation_growth_and_submultiplicativity

theorem exists_meet_approximant (x y : iteration_data Λ M) : ∃ m : iteration_data Λ M, Tendsto (fun s => discr_abs_ge_one (m.1 s) (x.1 s ⊓ y.1 s)) cofinite (𝓝 0) :=
  surj_units_and_elements fun ε hε => by
    obtain ⟨f, 𝔞, 𝔟, ha, hb⟩ := common_approximation_index x y (ε := ε / 3) (by positivity)
    refine ⟨iteration_data.gen Λ f _ (ha.1.combine_x hb.1), ?_⟩
    filter_upwards [(meet_approx_tendsto_zero (Λ := Λ) ha.1 hb.1 f).eventually_lt_const (u := ε / 3) (by positivity)] with s hs
    have h₁ := triangle_inequality_relation ((𝔞.combine_x 𝔟).at Λ f s) (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) (x.1 s ⊓ y.1 s)
    have h₂ := subadditivity_meet (x.1 s) (𝔞.at Λ f s) (y.1 s) (𝔟.at Λ f s)
    rw [dist_comm_modular_lattice_metric_2] at h₂
    exact h₁.trans (by linarith [ha.2 s, hb.2 s])

theorem integral_exists_in_L (x y : iteration_data Λ M) : ∃ j : iteration_data Λ M, Tendsto (fun s => discr_abs_ge_one (j.1 s) (x.1 s ⊔ y.1 s)) cofinite (𝓝 0) :=
  surj_units_and_elements fun ε hε => by
    obtain ⟨f, 𝔞, 𝔟, ha, hb⟩ := common_approximation_index x y (ε := ε / 3) (by positivity)
    refine ⟨iteration_data.gen Λ f _ (ha.1.merge_two_families hb.1), ?_⟩
    filter_upwards [(join_approx_tendsto_zero (Λ := Λ) ha.1 hb.1 f).eventually_lt_const (u := ε / 3) (by positivity)] with s hs
    have h₁ := triangle_inequality_relation ((𝔞.merge_two_families 𝔟).at Λ f s) (𝔞.at Λ f s ⊔ 𝔟.at Λ f s) (x.1 s ⊔ y.1 s)
    have h₂ := subadditivity_join (x.1 s) (𝔞.at Λ f s) (y.1 s) (𝔟.at Λ f s)
    rw [dist_comm_modular_lattice_metric_2] at h₂
    exact h₁.trans (by linarith [ha.2 s, hb.2 s])

theorem meet_approx_is_glb {x y m : iteration_data Λ M} (h : Tendsto (fun s => discr_abs_ge_one (m.1 s) (x.1 s ⊓ y.1 s)) cofinite (𝓝 0)) :
    IsGLB {x, y} m := by
  refine ⟨fun z hz => rel_squeeze h fun s => (rel_antimono_right _ ?_).trans (rel_le_graded_stable_part _ _),
    fun w hw => rel_squeeze h fun s => ?_⟩
  · rcases hz with rfl | rfl
    exacts [inf_le_left, inf_le_right]
  · rw [dist_comm_modular_lattice_metric_2]
    exact (rel_mono_left_modular_lattice_metric_2 (le_inf (hw (by simp) s) (hw (by simp) s)) _).trans (rel_le_graded_stable_part _ _)

theorem tendsto_zero_implies_lub_pair {x y j : iteration_data Λ M} (h : Tendsto (fun s => discr_abs_ge_one (j.1 s) (x.1 s ⊔ y.1 s)) cofinite (𝓝 0)) :
    IsLUB {x, y} j := by
  refine ⟨fun z hz => rel_squeeze h fun s => ?_,
    fun w hw => rel_squeeze h fun s => (rel_antimono_right _ ?_).trans (rel_le_graded_stable_part _ _)⟩
  · rw [dist_comm_modular_lattice_metric_2]
    refine (rel_mono_left_modular_lattice_metric_2 ?_ _).trans (rel_le_graded_stable_part _ _)
    rcases hz with rfl | rfl
    exacts [le_sup_left, le_sup_right]
  · exact sup_le (hw (by simp) s) (hw (by simp) s)

theorem glb_pair_implies_tendsto_zero {x y m : iteration_data Λ M} (h : IsGLB {x, y} m) :
    Tendsto (fun s => discr_abs_ge_one (m.1 s) (x.1 s ⊓ y.1 s)) cofinite (𝓝 0) := by
  obtain ⟨m', hm⟩ := exists_meet_approximant x y
  rwa [h.unique (meet_approx_is_glb hm)]

theorem lub_pair_implies_tendsto_zero {x y j : iteration_data Λ M} (h : IsLUB {x, y} j) :
    Tendsto (fun s => discr_abs_ge_one (j.1 s) (x.1 s ⊔ y.1 s)) cofinite (𝓝 0) := by
  obtain ⟨j', hj⟩ := integral_exists_in_L x y
  rwa [h.unique (tendsto_zero_implies_lub_pair hj)]

theorem rank_modular_law_complete_lattice_valuation_rank {x y j m : iteration_data Λ M} (hj : IsLUB {x, y} j) (hm : IsGLB {x, y} m) :
    j.rank_in_subset + m.rank_in_subset = x.rank_in_subset + y.rank_in_subset := by
  have h := (distance_tendsto_val (lub_pair_implies_tendsto_zero hj)).add (distance_tendsto_val (glb_pair_implies_tendsto_zero hm))
  simp only [val_add_lattice, x1_val_eq] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

theorem exists_lub_of_set (S : Set (iteration_data Λ M)) : ∃ b, IsLUB S b := by
  choose j hj using fun x y : iteration_data Λ M => (integral_exists_in_L x y).imp fun _ => tendsto_zero_implies_lub_pair
  choose m hm using fun x y : iteration_data Λ M => (exists_meet_approximant x y).imp fun _ => meet_approx_is_glb
  let : Lattice (iteration_data Λ M) :=
    { (inferInstance : PartialOrder (iteration_data Λ M)) with
      sup := j
      le_sup_left := fun x y => (hj x y).1 (by simp)
      le_sup_right := fun x y => (hj x y).1 (by simp)
      sup_le := fun x y z hx hy => (hj x y).2 (by simp [upperBounds, hx, hy])
      inf := m
      inf_le_left := fun x y => (hm x y).1 (by simp)
      inf_le_right := fun x y => (hm x y).1 (by simp)
      le_inf := fun x y z hx hy => (hm y z).2 (by simp [lowerBounds, hx, hy]) }
  let : BoundedOrder (iteration_data Λ M) :=
    { top := ⟨_, unit_submodule_is_le_all ⊤⟩, le_top := fun _ _ => le_top, bot := ⟨_, unit_submodule_is_le_all ⊥⟩, bot_le := fun _ _ => bot_le }
  let : valued_lattice (iteration_data Λ M) :=
    ⟨iteration_data.rank_in_subset, fun x y => rank_modular_law_complete_lattice_valuation_rank (hj x y) (hm x y), rank_strictly_monotone, fun a h _ => monotone_seq_has_limit_complete_lattice_valuation_rank a h, fun a h _ => antitone_seq_has_limit_complete_lattice_valuation_rank a h⟩
  exact exists_lub_bounded_order S

end cauchy_approximation_convergence
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
