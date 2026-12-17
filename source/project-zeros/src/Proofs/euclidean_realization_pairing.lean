module

public import Proofs.gaussian_relation_measure
import Proofs.tagged_section_pullback
import Proofs.lattice_tagged_relation_bounds

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
open ProbabilityTheory MeasureTheory
variable {C R J : Type}

def gaussian_embedding_chernoff (r : tagged_rmk C R) (pc : J → ℝ → C) (pr : J → ℝ → R) (G : J → J → ℝ) : Prop :=
  ∃ (q : ℕ) (ξ : J → EuclideanSpace ℝ (Fin q))
    (r' : tagged_rmk (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin q))),
    gaussian_convexity_structure r' ∧ (∀ j j', inner ℝ (ξ j) (ξ j') = G j j') ∧
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → J × ℝ≥0 × ℝ) (a : ι → J × ℝ≥0 × ℝ)
      (m : Matrix κ ι ℚ),
      r.N (fun k => ⟨pr (b k).1 (b k).2.1, (b k).2.2⟩)
        (fun i => ⟨pc (a i).1 (a i).2.1, (a i).2.2⟩) m =
      r'.N (fun k => ⟨((b k).2.1 : ℝ) • ξ (b k).1, (b k).2.2⟩)
        (fun i => ⟨((a i).2.1 : ℝ) • ξ (a i).1, (a i).2.2⟩) m

structure dual_pairing_condition_indexed_norm_entropy_fiber (r : tagged_rmk C R) (c₀ : C) (pr : ℝ → R) (σ b : ℝ) (u : C) : Prop where
  below : r.column_monotone_in_tag u c₀
  kill : ∀ y ≥ (0 : ℝ), r.stab_one ⟨pr y, 0⟩ ⟨u, 0⟩ ≤ Real.exp (-(y * b))
  mass : gaussian_tail_probability_indexed_norm_entropy_fiber σ b ≤ r.stab_one ⟨pr 0, 0⟩ ⟨u, 0⟩

structure primal_pairing_condition (r : tagged_rmk C R) (r₀ : R) (pc : ℝ → C) (σ b : ℝ) (τ : R) : Prop where
  below : r.row_monotone_in_tag τ r₀
  kill : ∀ y ≥ (0 : ℝ), r.stab_one ⟨τ, 0⟩ ⟨pc y, 0⟩ ≤ Real.exp (y * b)
  mass : 1 - gaussian_tail_probability_indexed_norm_entropy_fiber σ b ≤ r.stab_one ⟨τ, 0⟩ ⟨pc 0, 0⟩

namespace gaussian_embedding_chernoff
variable {r : tagged_rmk C R} {pc : J → ℝ → C} {pr : J → ℝ → R} {G : J → J → ℝ} (h : gaussian_embedding_chernoff r pc pr G)
  {c₀ : C} {r₀ : R} (hc : ∀ j, pc j 0 = c₀) (hr : ∀ j, pr j 0 = r₀) (ρ : relation_data_indexed_norm_entropy_fiber r)
include h hc hr

private theorem euclidean_realization_existence : ∃ (q : ℕ) (ξ : J → EuclideanSpace ℝ (Fin q)) (r' : tagged_rmk _ _),
    tagged_relation_lattice.well_formed_decomposition_data r pc pr c₀ r₀ r' ξ ∧ (∀ j j', inner ℝ (ξ j) (ξ j') = G j j') ∧
      (∀ j, ‖ξ j‖ ^ 2 = G j j) ∧ ∀ j, ‖ξ j‖ = √(G j j) := by
  obtain ⟨q, ξ, r', hf, hG, hN⟩ := h
  have hn : ∀ j, ‖ξ j‖ ^ 2 = G j j := fun j => by rw [← hG, real_inner_self_eq_norm_sq]
  refine ⟨q, ξ, r', ⟨hf, hc, hr, fun b a m => hN (fun k => ((b k).c.1, (b k).c.2, (b k).h))
    (fun i => ((a i).c.1, (a i).c.2, (a i).h)) m⟩, hG, hn, fun j => ?_⟩
  rw [← hn, Real.sqrt_sq (norm_nonneg _)]

theorem kernel_pairing_r0_pc (j : J) {y : ℝ} (hy : 0 ≤ y) (c d : ℝ) :
    r.stab_one ⟨r₀, d⟩ ⟨pc j y, c⟩ = Real.exp (c - d + y ^ 2 * G j j / 2) := by
  obtain ⟨q, ξ, r', hC, -, hn, -⟩ := euclidean_realization_existence h hc hr
  rw [← hr j, hC.kernel_pairing_r0_pc j j hy le_rfl, zero_smul, sub_zero, norm_smul, mul_pow, hn,
    Real.norm_eq_abs, sq_abs]

theorem measure_rel_pc_base (j : J) (c b : ℝ) : ρ.M.rel (ρ.step_indicator_diff_orthogonal_pair_lattice_steps ⟨r₀, 0⟩ (pc j) c b) (ρ.K ⟨r₀, 0⟩) =
    ENNReal.ofReal (Real.exp c * gaussian_tail_probability_indexed_norm_entropy_fiber √(G j j) b) := by
  obtain ⟨q, ξ, r', hC, -, -, hs⟩ := euclidean_realization_existence h hc hr
  rw [hC.measure_rel_pc_base, hs]

theorem measure_rel_infimum_two_pc (j j' : J) {p q s : ℝ} (hp : p ^ 2 = G j j) (hq : p * q = G j j')
    (hs : q ^ 2 + s ^ 2 = G j' j') (a b : ℝ) :
    ρ.M.rel (ρ.step_indicator_diff_orthogonal_pair_lattice_steps ⟨r₀, 0⟩ (pc j) 0 a ⊓ ρ.step_indicator_diff_orthogonal_pair_lattice_steps ⟨r₀, 0⟩ (pc j') 0 b) (ρ.K ⟨r₀, 0⟩) =
      ENNReal.ofReal (bivariate_gaussian_probability p q s a b) := by
  obtain ⟨n, ξ, r', hC, hG, hn, -⟩ := euclidean_realization_existence h hc hr
  exact hC.measure_rel_infimum_two_pc ρ j j' (by rw [hn, hp]) (by rw [hG, hq]) (by rw [hn, hs]) a b

theorem kernel_swap_bool_unit (j : J) {y : ℝ} (hy : 0 ≤ y) (β β' : ℝ) :
    r.ones_matrix (fun _ : Unit => ⟨r₀, 0⟩) (fun o : Bool => if o then ⟨pc j y, β⟩ else ⟨c₀, β'⟩) =
      softplus_gaussian_expectation (y * √(G j j)) β β' := by
  obtain ⟨q, ξ, r', hC, -, -, hs⟩ := euclidean_realization_existence h hc hr
  rw [hC.kernel_swap_bool_unit j hy, norm_smul, Real.norm_eq_abs, abs_of_nonneg hy, hs]

theorem kernel_swap_unit_bool (j : J) {y : ℝ} (hy : 0 ≤ y) (β β' : ℝ) :
    r.ones_matrix (fun o : Bool => if o then ⟨pr j y, -β⟩ else ⟨r₀, -β'⟩) (fun _ : Unit => ⟨c₀, 0⟩) =
      softplus_gaussian_expectation (y * √(G j j)) β β' := by
  obtain ⟨q, ξ, r', hC, -, -, hs⟩ := euclidean_realization_existence h hc hr
  rw [hC.kernel_swap_unit_bool j hy, norm_smul, Real.norm_eq_abs, abs_of_nonneg hy, hs]

theorem kernel_pairing_pr_c0 (j : J) {y : ℝ} (hy : 0 ≤ y) (c d : ℝ) :
    r.stab_one ⟨pr j y, d⟩ ⟨c₀, c⟩ = Real.exp (c - d + y ^ 2 * G j j / 2) := by
  obtain ⟨q, ξ, r', hC, -, hn, -⟩ := euclidean_realization_existence h hc hr
  rw [← hc j, hC.kernel_pairing_r0_pc j j le_rfl hy, zero_smul, zero_sub, norm_neg, norm_smul, mul_pow, hn,
    Real.norm_eq_abs, sq_abs]

theorem approximation_pc_finite_sup (j : J) {y : ℝ} (hy : 0 < y) (c : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ B : Finset ℝ,
    ρ.M.rel (ρ.U ⟨pc j y, c⟩) ((B.sup fun b => ρ.step_indicator_diff_orthogonal_pair_lattice_steps ⟨r₀, 0⟩ (pc j) (c + y * b) b) ⊔ ρ.K ⟨r₀, 0⟩)
      ≤ ε := by
  obtain ⟨q, ξ, r', hC, -⟩ := euclidean_realization_existence h hc hr
  exact hC.approximation_pc_finite_sup ρ j hy c hε

omit h hc hr in
private theorem K_le_pc_halfspace (j : J) (c b : ℝ) : ρ.K ⟨r₀, 0⟩ ≤ ρ.step_indicator_diff_orthogonal_pair_lattice_steps ⟨r₀, 0⟩ (pc j) c b :=
  (relation_data_indexed_norm_entropy_fiber.glb_characterization_of ρ _ _ c b).2 <| by rintro _ ⟨y, -, rfl⟩; exact le_sup_right

private theorem U_le_pc_halfspace_decay (hs : r.rmk_exp_scaling) (j : J) {b : ℝ} {u : C} (below : r.column_monotone_in_tag u c₀)
    (kill : ∀ y ≥ (0 : ℝ), r.stab_one ⟨pr j y, 0⟩ ⟨u, 0⟩ ≤ Real.exp (-(y * b))) (c : ℝ) :
    ρ.U ⟨u, c⟩ ≤ ρ.step_indicator_diff_orthogonal_pair_lattice_steps ⟨r₀, 0⟩ (pc j) c b := by
  obtain ⟨q, ξ, r', hC, -⟩ := euclidean_realization_existence h hc hr
  refine (relation_data_indexed_norm_entropy_fiber.glb_of_strictly_smaller_b ρ hs _ _ c b).2 ?_
  rintro _ ⟨b'', h_b_elem, rfl⟩
  obtain ⟨b', h1, h2⟩ := exists_between h_b_elem
  have hK : ρ.M.corner_distance_structure atTop (fun _ : ℝ => ρ.U ⟨u, c⟩) fun y => ρ.K ⟨pr j y, -(y * b')⟩ :=
    tagged_relation_lattice.exponential_decay_convergence ρ (c := c) (sub_pos.2 h2) fun y hy => by
      rw [tagged_relation_lattice.shift_formula_tagged_relation_lattice hs]
      exact (mul_le_mul_of_nonneg_left (kill y hy) (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add]; ring_nf)
  have hU : ∀ y : ℝ, ρ.U ⟨u, c⟩ ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K ⟨r₀, 0⟩ ⊓ ρ.K ⟨pr j y, -(y * b')⟩ := fun y =>
    (relation_data_indexed_norm_entropy_fiber.U_bound_via_relation ρ below c fun o : Bool =>
      if o then (⟨r₀, 0⟩ : Tag R) else ⟨pr j y, -(y * b')⟩).trans <| sup_le_sup_left (by
        rw [relation_data_indexed_norm_entropy_fiber.low.eq_1]
        exact le_inf (Finset.inf_le (mem_univ true)) (Finset.inf_le (mem_univ false))) _
  exact strict_complete_distance.converges_const_imp_le ρ.M (l := atTop) <|
    ((distance_structure_entropy_decomposition_determinant.corner_distance_structure.monotone_first (Eventually.of_forall hU)).converges_inf_left hK).trans <|
      (distance_structure_entropy_decomposition_determinant.corner_distance_structure.monotone_first (Eventually.of_forall fun _ => tagged_relation_lattice.lattice_inequality_modular)).trans
        (hC.limsup_measure_convergence ρ j c h1)

theorem U_join_K_eq_pc_halfspace (hs : r.rmk_exp_scaling) (j : J) (hj : 0 < G j j) {b : ℝ} {u : C}
    (hu : dual_pairing_condition_indexed_norm_entropy_fiber r c₀ (pr j) √(G j j) b u) (c : ℝ) :
    ρ.U ⟨u, c⟩ ⊔ ρ.K ⟨r₀, 0⟩ = ρ.step_indicator_diff_orthogonal_pair_lattice_steps ⟨r₀, 0⟩ (pc j) c b := by
  have hX : ρ.U ⟨u, c⟩ ⊔ ρ.K ⟨r₀, 0⟩ ≤ ρ.step_indicator_diff_orthogonal_pair_lattice_steps ⟨r₀, 0⟩ (pc j) c b :=
    sup_le (U_le_pc_halfspace_decay h hc hr ρ hs j hu.below hu.kill c) (K_le_pc_halfspace ρ j c b)
  refine le_antisymm hX (strict_complete_distance.strict _ ?_)
  have ideal_restriction_norm_bound : ρ.M.rel (ρ.step_indicator_diff_orthogonal_pair_lattice_steps ⟨r₀, 0⟩ (pc j) c b) (ρ.K ⟨r₀, 0⟩) ≤
      ρ.M.rel (ρ.U ⟨u, c⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩) := by
    refine (measure_rel_pc_base h hc hr ρ j c b).le.trans
      ((?_ : _ ≤ ρ.M.rel (ρ.U ⟨u, c⟩) _).trans (ρ.M.equivalence_preserves_inequality le_sup_left le_rfl))
    rw [relation_data_indexed_norm_entropy_fiber.rel_U_K_eq_n, tagged_relation_lattice.shift_formula_tagged_relation_lattice hs, sub_zero, ← hr j]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hu.mass (Real.exp_pos c).le)
  rw [ρ.M.rel_add le_sup_right hX] at ideal_restriction_norm_bound
  exact le_zero_iff.1 ((ENNReal.add_le_add_iff_right (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((ρ.M.equivalence_preserves_inequality hX le_rfl).trans (measure_rel_pc_base h hc hr ρ j c b).le))).1 (by rwa [zero_add]))

omit h hr in
private theorem pc_halfspace_le_U_K (hs : r.rmk_exp_scaling) (j : J) {b b' : ℝ} (hb : b < b') {τ : R}
    (below : r.row_monotone_in_tag τ r₀)
    (kill : ∀ y ≥ (0 : ℝ), r.stab_one ⟨τ, 0⟩ ⟨pc j y, 0⟩ ≤ Real.exp (y * b)) (c : ℝ) :
    ρ.step_indicator_diff_orthogonal_pair_lattice_steps ⟨r₀, 0⟩ (pc j) c b' ≤ ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ := by
  have h0 : ρ.step_indicator_diff_orthogonal_pair_lattice_steps ⟨r₀, 0⟩ (pc j) c b' ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K ⟨r₀, 0⟩ := by
    simpa [hc] using (relation_data_indexed_norm_entropy_fiber.glb_characterization_of ρ ⟨r₀, 0⟩ (pc j) c b').1 ⟨0, le_rfl, rfl⟩
  have hK : ρ.M.corner_distance_structure atTop (fun y : ℝ => ρ.U ⟨pc j y, c - y * b'⟩) fun _ => ρ.K ⟨τ, 0⟩ :=
    tagged_relation_lattice.exponential_decay_convergence ρ (c := c) (sub_pos.2 hb) fun y hy => by
      rw [tagged_relation_lattice.shift_formula_tagged_relation_lattice hs, sub_zero]
      exact (mul_le_mul_of_nonneg_left (kill y hy) (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add]; ring_nf)
  have hX : ρ.M.corner_distance_structure atTop (fun _ : ℝ => ρ.step_indicator_diff_orthogonal_pair_lattice_steps ⟨r₀, 0⟩ (pc j) c b')
      fun y => ρ.U ⟨pc j y, c - y * b'⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ :=
    (((distance_structure_entropy_decomposition_determinant.corner_distance_structure.monotone_first (Eventually.of_forall fun _ => le_rfl)).converges_inf_left hK).sup_2
    (distance_structure_entropy_decomposition_determinant.corner_distance_structure.monotone_first (Eventually.of_forall fun _ => le_rfl))).mono
    ((eventually_ge_atTop 0).mono fun y hy => (relation_data_indexed_norm_entropy_fiber.glb_characterization_of ρ _ _ c b').1 ⟨y, hy, rfl⟩)
    (Eventually.of_forall fun _ => le_rfl)
  have pred_trace : ∀ y : ℝ, ρ.K ⟨r₀, 0⟩ ⊓ (ρ.U ⟨c₀, c⟩ ⊔ ρ.U ⟨pc j y, c - y * b'⟩) ≤ ρ.K ⟨τ, 0⟩ := by
    intro y
    refine (inf_le_inf_left _ (sup_le ?_ ?_)).trans (relation_data_indexed_norm_entropy_fiber.K_bound_via_relation ρ below 0 fun o : Bool =>
      if o then (⟨c₀, c⟩ : Tag C) else ⟨pc j y, c - y * b'⟩)
    all_goals rw [relation_data_indexed_norm_entropy_fiber.high.eq_1]
    exacts [Finset.le_sup_of_le (Finset.mem_univ true) le_rfl,
      Finset.le_sup_of_le (Finset.mem_univ false) le_rfl]
  exact strict_complete_distance.converges_const_imp_le ρ.M (l := atTop) <|
    ((distance_structure_entropy_decomposition_determinant.corner_distance_structure.monotone_first (Eventually.of_forall fun _ => h0)).converges_inf_left hX).trans
      (distance_structure_entropy_decomposition_determinant.corner_distance_structure.monotone_first (Eventually.of_forall fun y => tagged_relation_lattice.lattice_inequality_with_hypothesis_tagged_relation_lattice_3 (pred_trace y)))

private theorem measure_limit_above_b (j : J) (hj : 0 < G j j) {c b : ℝ} {Y : ρ.Sub Unit}
    (above : ∀ b' > b, ρ.step_indicator_diff_orthogonal_pair_lattice_steps ⟨r₀, 0⟩ (pc j) c b' ≤ Y)
    (len : ρ.M.rel Y (ρ.K ⟨r₀, 0⟩) ≤ ENNReal.ofReal (Real.exp c * gaussian_tail_probability_indexed_norm_entropy_fiber √(G j j) b)) :
    ρ.M.corner_distance_structure (𝓝[>] b) (fun _ => Y) fun b' => ρ.step_indicator_diff_orthogonal_pair_lattice_steps ⟨r₀, 0⟩ (pc j) c b' := by
  have ht : Tendsto (fun b' => Real.exp c * gaussian_tail_probability_indexed_norm_entropy_fiber √(G j j) b - Real.exp c * gaussian_tail_probability_indexed_norm_entropy_fiber √(G j j) b')
      (𝓝[>] b) (𝓝 0) := by
    have := (tendsto_const_nhds (x := Real.exp c * gaussian_tail_probability_indexed_norm_entropy_fiber √(G j j) b)).sub
      ((tagged_relation_lattice.tendsto_right_limit (Real.sqrt_pos.2 hj) b).const_mul (Real.exp c))
    rwa [sub_self] at this
  refine distance_structure_entropy_decomposition_determinant.corner_distance_structure.rel_tendsto_zero_imp_converges (by simpa using ENNReal.tendsto_ofReal ht) ?_
  filter_upwards [self_mem_nhdsWithin] with b' hb'
  exact tagged_relation_lattice.rel_triangle_subtraction ρ.M.todistance_structure_entropy_decomposition_determinant (K_le_pc_halfspace ρ j c b') (above b' hb') len
    (mul_nonneg (Real.exp_pos c).le (tagged_relation_lattice.nonneg_tagged_relation_lattice_4 _ _)) (measure_rel_pc_base h hc hr ρ j c b')

theorem U_meet_K_eq_pc_halfspace (hs : r.rmk_exp_scaling) (j : J) (hj : 0 < G j j) {b : ℝ} {τ : R}
    (hτ : primal_pairing_condition r r₀ (pc j) √(G j j) b τ) (c : ℝ) :
    ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ = ρ.step_indicator_diff_orthogonal_pair_lattice_steps ⟨r₀, 0⟩ (pc j) c b := by
  have hab := fun b' (hb' : b < b') => pc_halfspace_le_U_K hc ρ hs j hb' hτ.below hτ.kill c
  have hcb := fun b' (hb' : b < b') => relation_data_indexed_norm_entropy_fiber.monotonicity_of_fiber_count_bounds ρ ⟨r₀, 0⟩ (pc j) (c := c) le_rfl hb'.le
  have pred_trace : ρ.K ⟨r₀, 0⟩ ⊓ ρ.U ⟨c₀, c⟩ ≤ ρ.K ⟨τ, 0⟩ := by
    simpa [relation_data_indexed_norm_entropy_fiber.high.eq_1] using
      relation_data_indexed_norm_entropy_fiber.K_bound_via_relation ρ hτ.below 0 fun _ : Unit => (⟨c₀, c⟩ : Tag C)
  have e := tagged_relation_lattice.rel_meet_decomposition_tagged_relation_lattice_3 ρ.M.todistance_structure_entropy_decomposition_determinant pred_trace
  have h1 : r.stab_one ⟨r₀, 0⟩ ⟨c₀, c⟩ = Real.exp c := by simpa [hc] using kernel_pairing_r0_pc h hc hr j le_rfl c 0
  have h2 : ENNReal.ofReal (Real.exp c * (1 - gaussian_tail_probability_indexed_norm_entropy_fiber √(G j j) b)) ≤
      ρ.M.rel (ρ.U ⟨c₀, c⟩) (ρ.K ⟨τ, 0⟩) := by
    rw [relation_data_indexed_norm_entropy_fiber.rel_U_K_eq_n, tagged_relation_lattice.shift_formula_tagged_relation_lattice hs, sub_zero, ← hc j]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hτ.mass (Real.exp_pos c).le)
  rw [relation_data_indexed_norm_entropy_fiber.rel_U_K_eq_n, h1] at e
  refine le_antisymm (strict_complete_distance.converges_const_imp_le ρ.M ((measure_limit_above_b h hc hr ρ j hj hab ?_).mono
    (Eventually.of_forall fun _ => le_rfl) ?_)) (strict_complete_distance.converges_const_imp_le ρ.M
    ((measure_limit_above_b h hc hr ρ j hj hcb (measure_rel_pc_base h hc hr ρ j c b).le).mono
    (Eventually.of_forall fun _ => le_rfl) ?_))
  · refine ((distance_structure_entropy_decomposition_determinant.rel_modular_inequality_submodule_relation_properties_3 ρ.M.todistance_structure_entropy_decomposition_determinant (sup_comm _ _).le le_rfl).trans ?_).trans
      (ENNReal.le_sub_of_add_le_left ENNReal.ofReal_ne_top ((add_le_add h2 le_rfl).trans e.ge)
        |>.trans (tsub_le_iff_right.2 ?_))
    · rw [distance_structure_entropy_decomposition_determinant.rel_self_zero_ultrafilter_limit_completeness, zero_add]; exact distance_structure_entropy_decomposition_determinant.equivalence_preserves_inequality _ inf_le_right le_rfl
    · exact (ENNReal.ofReal_add_le).trans_eq' (by congr 1; ring)
  all_goals filter_upwards [self_mem_nhdsWithin] with b' hb'
  exacts [hcb b' hb', hab b' hb']

end gaussian_embedding_chernoff
end entropy_decomposition_determinant.indexed_norm_entropy_fiber
