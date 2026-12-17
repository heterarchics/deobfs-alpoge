module
public import Proofs.cauchy_approx_convergence

@[expose] public section

open Filter Topology
noncomputable section
namespace entropy_decomposition_determinant
namespace matrix_step_filtration_foundations
namespace cauchy_approximation_convergence
open valued_lattice
variable {K : Type} [Field K] {Λ : chain_threshold_structure K} {M : finite_strict_complete_distance.{0} K}

private theorem rel_le_dist_right_mono {L : Type*} [Lattice L] [valued_lattice L] {a b : L} (c : L) (h : a ≤ b) :
    rel a c ≤ D1_lt_d c b := by
  linarith [rel_triangle_ineq a b c, rel_zero_of_le h, dist_eq_rel_add b c, dist_comm_modular_lattice_metric_3 b c, rel_nonneg_modular_lattice_metric_3 c b]

private theorem rel_le_dist_left_mono {L : Type*} [Lattice L] [valued_lattice L] (a : L) {b c : L} (h : b ≤ c) :
    rel a c ≤ D1_lt_d a b := by
  linarith [rel_triangle_ineq a b c, rel_zero_of_le h, dist_eq_rel_add a b, rel_nonneg_modular_lattice_metric_3 b a]

theorem const_sub_is_bounded (S : M.Sub Unit) : approximable_matrix_step_filtration_foundations Λ fun _ => S := fun ε hε =>
  ⟨0, integral_element_structure.const S, (integral_element_structure.const_satisfies_with_zero_limit S).1, fun s => by simp [integral_element_structure.at, integral_element_structure.const_eq_set, dist_self_eq_zero_modular_lattice_metric, hε.le]⟩

theorem rank_strictly_monotone : StrictMono (transfer_structure_embedding_tower_proportionality.rank_in_subset : transfer_structure_embedding_tower_proportionality Λ M → ℝ) := fun x y h => by
  have hle : ∀ s, x.1 s ≤ y.1 s := fun s => h.le s
  refine lt_of_le_of_ne ?_ fun he => h.ne (transfer_structure_embedding_tower_proportionality.ext fun s => antisymmetry_of_val (hle s) ?_)
  · simpa only [elem_val_eq] using val_monotone_orthogonal_pair_lattice_steps_3 (hle OnePoint.infty)
  · rw [elem_val_eq, elem_val_eq, he]

theorem limit_of_approximating_sequence {g : OnePoint K → M.Sub Unit} {a : ℕ → transfer_structure_embedding_tower_proportionality Λ M}
    (lim : ∀ s, Tendsto (fun n => (a n).rank_in_subset) atTop (𝓝 (val (g s))))
    (h : ∀ n s, D1_lt_d (g s) ((a n).1 s) = |val (g s) - (a n).rank_in_subset|) : approximable_matrix_step_filtration_foundations Λ g := by
  have boolean_component_weight : ∀ s, val (g s) = val (g OnePoint.infty) := fun s => tendsto_nhds_unique (lim s) (lim _)
  refine approx_implies_cauchy fun ε hε => ?_
  obtain ⟨n, hn⟩ := ((lim OnePoint.infty).eventually (Metric.ball_mem_nhds _ hε)).exists
  have hn' := Metric.mem_ball.1 hn
  rw [Real.dist_eq] at hn'
  exact ⟨a n, fun s => by rw [h, boolean_component_weight, abs_sub_comm]; exact hn'.le⟩

theorem analytic_function_degree_monotone (a : ℕ → transfer_structure_embedding_tower_proportionality Λ M) (h : Monotone a) :
    ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n => (a n).rank_in_subset) atTop (𝓝 b.rank_in_subset) := by
  let g : OnePoint K → M.Sub Unit := fun s => ⨆ n, (a n).1 s
  have le : ∀ n s, (a n).1 s ≤ g s := fun n s => le_iSup (fun n => (a n).1 s) n
  have lim : ∀ s, Tendsto (fun n => (a n).rank_in_subset) atTop (𝓝 (val (g s))) := fun s => by
    simpa only [elem_val_eq] using
      valued_complete_lattice.monotone_val_tendsto_iSup (fun m n hmn => h hmn s : Monotone fun n => (a n).1 s)
  let b : transfer_structure_embedding_tower_proportionality Λ M := ⟨g, limit_of_approximating_sequence lim fun n s => by
    rw [dist_comm_modular_lattice_metric_3, dist_of_le (le n s), elem_val_eq,
      abs_of_nonneg (sub_nonneg.2 (elem_val_eq (a n) s ▸ val_monotone_orthogonal_pair_lattice_steps_3 (le n s)))]⟩
  exact ⟨b, fun n s => le n s, elem_val_eq b OnePoint.infty ▸ lim _⟩

theorem antitone_seq_has_inf_and_converges (a : ℕ → transfer_structure_embedding_tower_proportionality Λ M) (h : Antitone a) :
    ∃ b, (∀ n, b ≤ a n) ∧ Tendsto (fun n => (a n).rank_in_subset) atTop (𝓝 b.rank_in_subset) := by
  let g : OnePoint K → M.Sub Unit := fun s => ⨅ n, (a n).1 s
  have le : ∀ n s, g s ≤ (a n).1 s := fun n s => iInf_le (fun n => (a n).1 s) n
  have lim : ∀ s, Tendsto (fun n => (a n).rank_in_subset) atTop (𝓝 (val (g s))) := fun s => by
    simpa only [elem_val_eq] using
      valued_complete_lattice.antitone_val_tendsto_iInf (fun m n hmn => h hmn s : Antitone fun n => (a n).1 s)
  let b : transfer_structure_embedding_tower_proportionality Λ M := ⟨g, limit_of_approximating_sequence lim fun n s => by
    rw [dist_of_le (le n s), elem_val_eq, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 (elem_val_eq (a n) s ▸ val_monotone_orthogonal_pair_lattice_steps_3 (le n s)))]⟩
  exact ⟨b, fun n s => le n s, elem_val_eq b OnePoint.infty ▸ lim _⟩

theorem cofinite_tendsto_val {c : transfer_structure_embedding_tower_proportionality Λ M} {g : OnePoint K → M.Sub Unit}
    (h : Tendsto (fun s => D1_lt_d (c.1 s) (g s)) cofinite (𝓝 0)) : Tendsto (fun s => val (g s)) cofinite (𝓝 c.rank_in_subset) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) h
  rw [Real.norm_eq_abs, ← elem_val_eq c s, abs_sub_comm]
  exact abs_val_diff_le_dist_modular_lattice_metric_3 _ _

variable [Infinite K]

section valuation_growth_and_submultiplicativity
variable {𝔞 𝔟 : integral_element_structure M} (ha : 𝔞.bdd_above_condition) (hb : 𝔟.bdd_above_condition) (f : ℕ)
include ha hb

theorem meet_tendsto_zero :
    Tendsto (fun s => D1_lt_d ((𝔞.good_map_inter 𝔟).at Λ f s) (𝔞.at Λ f s ⊓ 𝔟.at Λ f s)) cofinite (𝓝 0) := by
  have e : ∀ s, D1_lt_d ((𝔞.good_map_inter 𝔟).at Λ f s) (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) =
      val (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) - (𝔞.good_map_inter 𝔟).rank_in_subset := fun s => by
    have hle : (𝔞.good_map_inter 𝔟).at Λ f s ≤ 𝔞.at Λ f s ⊓ 𝔟.at Λ f s :=
      le_inf (integral_element_structure.monotone_in_height_filtration_winding_number_lattice (integral_element_structure.le_iff_forall_b_le.2 fun e => inf_le_left) _)
        (integral_element_structure.monotone_in_height_filtration_winding_number_lattice (integral_element_structure.le_iff_forall_b_le.2 fun e => inf_le_right) _)
    rw [dist_of_le hle, at_val_eq_cauchy_approximation_convergence_3]
  simp only [e]
  simpa using (inf_at_tendsto_meet_value ha hb f).sub_const (𝔞.good_map_inter 𝔟).rank_in_subset

theorem join_tendsto_zero :
    Tendsto (fun s => D1_lt_d ((𝔞.min_add_x 𝔟).at Λ f s) (𝔞.at Λ f s ⊔ 𝔟.at Λ f s)) cofinite (𝓝 0) := by
  have e : ∀ s, D1_lt_d ((𝔞.min_add_x 𝔟).at Λ f s) (𝔞.at Λ f s ⊔ 𝔟.at Λ f s) =
      val (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) - (𝔞.good_map_inter 𝔟).rank_in_subset := fun s => by
    have hle : 𝔞.at Λ f s ⊔ 𝔟.at Λ f s ≤ (𝔞.min_add_x 𝔟).at Λ f s :=
      sup_le (integral_element_structure.monotone_in_height_filtration_winding_number_lattice integral_element_structure.first_le_join _) (integral_element_structure.monotone_in_height_filtration_winding_number_lattice integral_element_structure.second_le_join _)
    rw [dist_comm_modular_lattice_metric_3, dist_of_le hle]
    linarith [valued_lattice.val_add_modular (𝔞.at Λ f s) (𝔟.at Λ f s), at_val_eq_cauchy_approximation_convergence_3 (Λ := Λ) (𝔞.min_add_x 𝔟) f s,
      at_val_eq_cauchy_approximation_convergence_3 (Λ := Λ) 𝔞 f s, at_val_eq_cauchy_approximation_convergence_3 (Λ := Λ) 𝔟 f s, integral_element_structure.rate_additivity_join_meet ha hb]
  simp only [e]
  simpa using (inf_at_tendsto_meet_value ha hb f).sub_const (𝔞.good_map_inter 𝔟).rank_in_subset
end valuation_growth_and_submultiplicativity

theorem exists_approximate_meet (x y : transfer_structure_embedding_tower_proportionality Λ M) : ∃ m : transfer_structure_embedding_tower_proportionality Λ M, Tendsto (fun s => D1_lt_d (m.1 s) (x.1 s ⊓ y.1 s)) cofinite (𝓝 0) := by
  refine exists_lifting_for fun ε hε => ?_
  obtain ⟨f, 𝔞, 𝔟, ⟨ha, ha'⟩, hb, hb'⟩ := approx_common_step x y (by positivity : 0 < ε / 3)
  refine ⟨transfer_structure_embedding_tower_proportionality.gen Λ f _ (ha.good_map_inter hb), ?_⟩
  filter_upwards [(meet_tendsto_zero (Λ := Λ) ha hb f).eventually
    (Iic_mem_nhds (by positivity : (0 : ℝ) < ε / 3))] with s hs
  show D1_lt_d ((𝔞.good_map_inter 𝔟).at Λ f s) _ ≤ ε
  linarith [edist_triangle_inequality ((𝔞.good_map_inter 𝔟).at Λ f s) (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) (x.1 s ⊓ y.1 s), ha' s, hb' s,
    subadditivity_meet (𝔞.at Λ f s) (x.1 s) (𝔟.at Λ f s) (y.1 s), dist_comm_modular_lattice_metric_3 (x.1 s) (𝔞.at Λ f s),
    dist_comm_modular_lattice_metric_3 (y.1 s) (𝔟.at Λ f s), Set.mem_Iic.1 hs]

theorem zj_minus_delta_bound (x y : transfer_structure_embedding_tower_proportionality Λ M) : ∃ j : transfer_structure_embedding_tower_proportionality Λ M, Tendsto (fun s => D1_lt_d (j.1 s) (x.1 s ⊔ y.1 s)) cofinite (𝓝 0) := by
  refine exists_lifting_for fun ε hε => ?_
  obtain ⟨f, 𝔞, 𝔟, ⟨ha, ha'⟩, hb, hb'⟩ := approx_common_step x y (by positivity : 0 < ε / 3)
  refine ⟨transfer_structure_embedding_tower_proportionality.gen Λ f _ (ha.min_add_x hb), ?_⟩
  filter_upwards [(join_tendsto_zero (Λ := Λ) ha hb f).eventually
    (Iic_mem_nhds (by positivity : (0 : ℝ) < ε / 3))] with s hs
  show D1_lt_d ((𝔞.min_add_x 𝔟).at Λ f s) _ ≤ ε
  linarith [edist_triangle_inequality ((𝔞.min_add_x 𝔟).at Λ f s) (𝔞.at Λ f s ⊔ 𝔟.at Λ f s) (x.1 s ⊔ y.1 s), ha' s, hb' s,
    subadditivity_join (𝔞.at Λ f s) (x.1 s) (𝔟.at Λ f s) (y.1 s), dist_comm_modular_lattice_metric_3 (x.1 s) (𝔞.at Λ f s),
    dist_comm_modular_lattice_metric_3 (y.1 s) (𝔟.at Λ f s), Set.mem_Iic.1 hs]

theorem approximate_meet_implies_glb {x y m : transfer_structure_embedding_tower_proportionality Λ M} (h : Tendsto (fun s => D1_lt_d (m.1 s) (x.1 s ⊓ y.1 s)) cofinite (𝓝 0)) :
    IsGLB {x, y} m := by
  have hx : m ≤ x := le_of_rel_tendsto_zero h fun s => rel_le_dist_left_mono _ inf_le_left
  have hy : m ≤ y := le_of_rel_tendsto_zero h fun s => rel_le_dist_left_mono _ inf_le_right
  refine ⟨by rintro z (rfl | rfl) <;> assumption, fun w hw => le_of_rel_tendsto_zero h fun s => ?_⟩
  exact rel_le_dist_right_mono _ (le_inf (hw (Set.mem_insert _ _) s) (hw (Set.mem_insert_of_mem _ rfl) s))

theorem approximate_join_implies_lub {x y j : transfer_structure_embedding_tower_proportionality Λ M} (h : Tendsto (fun s => D1_lt_d (j.1 s) (x.1 s ⊔ y.1 s)) cofinite (𝓝 0)) :
    IsLUB {x, y} j := by
  have hx : x ≤ j := le_of_rel_tendsto_zero h fun s => rel_le_dist_right_mono _ le_sup_left
  have hy : y ≤ j := le_of_rel_tendsto_zero h fun s => rel_le_dist_right_mono _ le_sup_right
  refine ⟨by rintro z (rfl | rfl) <;> assumption, fun w hw => le_of_rel_tendsto_zero h fun s => ?_⟩
  exact rel_le_dist_left_mono _ (sup_le (hw (Set.mem_insert _ _) s) (hw (Set.mem_insert_of_mem _ rfl) s))

theorem glb_implies_approximate_meet {x y m : transfer_structure_embedding_tower_proportionality Λ M} (h : IsGLB {x, y} m) :
    Tendsto (fun s => D1_lt_d (m.1 s) (x.1 s ⊓ y.1 s)) cofinite (𝓝 0) := by
  obtain ⟨m', hm'⟩ := exists_approximate_meet x y
  rwa [h.unique (approximate_meet_implies_glb hm')]

theorem lub_implies_approximate_join {x y j : transfer_structure_embedding_tower_proportionality Λ M} (h : IsLUB {x, y} j) :
    Tendsto (fun s => D1_lt_d (j.1 s) (x.1 s ⊔ y.1 s)) cofinite (𝓝 0) := by
  obtain ⟨j', hj'⟩ := zj_minus_delta_bound x y
  rwa [h.unique (approximate_join_implies_lub hj')]

theorem measure_modular_identity {x y j m : transfer_structure_embedding_tower_proportionality Λ M} (hj : IsLUB {x, y} j) (hm : IsGLB {x, y} m) :
    j.rank_in_subset + m.rank_in_subset = x.rank_in_subset + y.rank_in_subset := by
  have : Infinite (OnePoint K) := Infinite.of_injective _ OnePoint.coe_injective
  refine tendsto_nhds_unique ((cofinite_tendsto_val (lub_implies_approximate_join hj)).add
    (cofinite_tendsto_val (glb_implies_approximate_meet hm))) ?_
  simp only [valued_lattice.val_add_modular, elem_val_eq]
  exact tendsto_const_nhds

theorem submodule_set_has_lub (S : Set (transfer_structure_embedding_tower_proportionality Λ M)) : ∃ b, IsLUB S b := by
  let _ : Lattice (transfer_structure_embedding_tower_proportionality Λ M) :=
    { (inferInstance : PartialOrder (transfer_structure_embedding_tower_proportionality Λ M)) with
      sup := fun x y => (zj_minus_delta_bound x y).choose
      inf := fun x y => (exists_approximate_meet x y).choose
      le_sup_left := fun x y => (approximate_join_implies_lub (zj_minus_delta_bound x y).choose_spec).1 (Set.mem_insert _ _)
      le_sup_right := fun x y =>
        (approximate_join_implies_lub (zj_minus_delta_bound x y).choose_spec).1 (Set.mem_insert_of_mem _ rfl)
      sup_le := fun x y z hx hy =>
        (approximate_join_implies_lub (zj_minus_delta_bound x y).choose_spec).2 (by rintro w (rfl | rfl) <;> assumption)
      inf_le_left := fun x y => (approximate_meet_implies_glb (exists_approximate_meet x y).choose_spec).1 (Set.mem_insert _ _)
      inf_le_right := fun x y =>
        (approximate_meet_implies_glb (exists_approximate_meet x y).choose_spec).1 (Set.mem_insert_of_mem _ rfl)
      le_inf := fun x y z hy hz =>
        (approximate_meet_implies_glb (exists_approximate_meet y z).choose_spec).2 (by rintro w (rfl | rfl) <;> assumption) }
  let _ : valued_lattice (transfer_structure_embedding_tower_proportionality Λ M) := ⟨transfer_structure_embedding_tower_proportionality.rank_in_subset,
    fun a b => measure_modular_identity (approximate_join_implies_lub (zj_minus_delta_bound a b).choose_spec)
      (approximate_meet_implies_glb (exists_approximate_meet a b).choose_spec),
    rank_strictly_monotone, fun a h _ => analytic_function_degree_monotone a h, fun a h _ => antitone_seq_has_inf_and_converges a h⟩
  let _ : BoundedOrder (transfer_structure_embedding_tower_proportionality Λ M) :=
    { top := ⟨_, const_sub_is_bounded ⊤⟩, le_top := fun _ _ => le_top,
      bot := ⟨_, const_sub_is_bounded ⊥⟩, bot_le := fun _ _ => bot_le }
  exact valued_lattice.lub_exists_in_bounded_order S

end cauchy_approximation_convergence
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
