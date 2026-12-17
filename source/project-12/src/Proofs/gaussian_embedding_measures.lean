module

public import Proofs.gaussian_softplus_expectation
import Proofs.tagged_relation_lattice
import Proofs.pairing_lattice_inequalities

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
open ProbabilityTheory MeasureTheory
variable {C R J : Type}

def gaussian_embedding_chernoff (r : tagged_rmk C R) (pc : J → ℝ → C) (pr : J → ℝ → R) (G : J → J → ℝ) : Prop :=
  ∃ (q : ℕ) (ξ : J → EuclideanSpace ℝ (Fin q)) (r' : tagged_rmk (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin q))),
    gaussian_space_structure r' ∧ (∀ j j', inner ℝ (ξ j) (ξ j') = G j j') ∧
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → J × ℝ≥0 × ℝ) (a : ι → J × ℝ≥0 × ℝ) (m : Matrix κ ι ℚ),
      r.N (fun k => ⟨pr (b k).1 (b k).2.1, (b k).2.2⟩) (fun i => ⟨pc (a i).1 (a i).2.1, (a i).2.2⟩) m =
      r'.N (fun k => ⟨((b k).2.1 : ℝ) • ξ (b k).1, (b k).2.2⟩) (fun i => ⟨((a i).2.1 : ℝ) • ξ (a i).1, (a i).2.2⟩) m

structure dual_pairing_condition_indexed_norm_entropy_fiber (r : tagged_rmk C R) (c₀ : C) (pr : ℝ → R) (σ b : ℝ) (u : C) : Prop where
  below : r.rmk_monotone_in_element u c₀
  kill : ∀ y ≥ (0 : ℝ), r.one_2 ⟨pr y, 0⟩ ⟨u, 0⟩ ≤ Real.exp (-(y * b))
  mass : gaussian_tail_probability_indexed_norm_entropy_fiber σ b ≤ r.one_2 ⟨pr 0, 0⟩ ⟨u, 0⟩

structure primal_pairing_condition (r : tagged_rmk C R) (r₀ : R) (pc : ℝ → C) (σ b : ℝ) (τ : R) : Prop where
  below : r.monotone_in_tau τ r₀
  kill : ∀ y ≥ (0 : ℝ), r.one_2 ⟨τ, 0⟩ ⟨pc y, 0⟩ ≤ Real.exp (y * b)
  mass : 1 - gaussian_tail_probability_indexed_norm_entropy_fiber σ b ≤ r.one_2 ⟨τ, 0⟩ ⟨pc 0, 0⟩

namespace gaussian_embedding_chernoff
variable {r : tagged_rmk C R} {pc : J → ℝ → C} {pr : J → ℝ → R} {G : J → J → ℝ} (h : gaussian_embedding_chernoff r pc pr G)
  {c₀ : C} {r₀ : R} (hc : ∀ j, pc j 0 = c₀) (hr : ∀ j, pr j 0 = r₀) (ρ : relation_data_indexed_norm_entropy_fiber r)
include h hc hr

private theorem exists_gaussian_embedding : ∃ (q : ℕ) (ξ : J → EuclideanSpace ℝ (Fin q)) (r' : tagged_rmk _ _),
    tagged_relation_lattice.extended_valuation_family r pc pr c₀ r₀ r' ξ ∧ (∀ j j', inner ℝ (ξ j) (ξ j') = G j j') ∧ (∀ j, ‖ξ j‖ ^ 2 = G j j) ∧
      ∀ j, ‖ξ j‖ = √(G j j) := by
  obtain ⟨q, ξ, r', gaussian_space, gram, agree⟩ := h
  have sq : ∀ j, ‖ξ j‖ ^ 2 = G j j := fun j => by rw [← gram, real_inner_self_eq_norm_sq]
  exact ⟨q, ξ, r', ⟨gaussian_space, hc, hr, fun b a m =>
      agree (fun k => ((b k).c.1, (b k).c.2, (b k).h)) (fun i => ((a i).c.1, (a i).c.2, (a i).h)) m⟩,
    gram, sq, fun j => by rw [← sq, Real.sqrt_sq (norm_nonneg _)]⟩

theorem one_eq_mk_zero_zero_gamma_ordered_group_construction (j : J) {y : ℝ} (hy : 0 ≤ y) (c d : ℝ) :
    r.one_2 ⟨r₀, d⟩ ⟨pc j y, c⟩ = Real.exp (c - d + y ^ 2 * G j j / 2) := by
  obtain ⟨q, ξ, r', adjoin_subalgebra, -, sq, -⟩ := exists_gaussian_embedding h hc hr
  rw [← hr j, adjoin_subalgebra.one_eq_mk_zero_zero_gamma_ordered_group_construction j j hy le_rfl, zero_smul, sub_zero, norm_smul, mul_pow, sq, Real.norm_eq_abs, sq_abs]

theorem rel_measure_single (j : J) (c b : ℝ) : ρ.M.rel (ρ.step_indicator_diff_orthogonal_pair_lattice_steps ⟨r₀, 0⟩ (pc j) c b) (ρ.K ⟨r₀, 0⟩) =
    ENNReal.ofReal (Real.exp c * gaussian_tail_probability_indexed_norm_entropy_fiber √(G j j) b) := by
  obtain ⟨q, ξ, r', adjoin_subalgebra, -, -, norm⟩ := exists_gaussian_embedding h hc hr
  rw [adjoin_subalgebra.rel_measure_single, norm]

theorem rel_measure_two_index_intersection (j j' : J) {p q s : ℝ} (hp : p ^ 2 = G j j) (hq : p * q = G j j') (hs : q ^ 2 + s ^ 2 = G j' j')
    (a b : ℝ) : ρ.M.rel (ρ.step_indicator_diff_orthogonal_pair_lattice_steps ⟨r₀, 0⟩ (pc j) 0 a ⊓ ρ.step_indicator_diff_orthogonal_pair_lattice_steps ⟨r₀, 0⟩ (pc j') 0 b) (ρ.K ⟨r₀, 0⟩) =
      ENNReal.ofReal (bivariate_gaussian_probability p q s a b) := by
  obtain ⟨_, ξ, r', adjoin_subalgebra, gram, sq, -⟩ := exists_gaussian_embedding h hc hr
  exact adjoin_subalgebra.rel_measure_two_index_intersection ρ j j' (hp.trans (sq j).symm) (hq.trans (gram j j').symm) (hs.trans (sq j').symm) a b

theorem forward_formula (j : J) {y : ℝ} (hy : 0 ≤ y) (β β' : ℝ) :
    r.ones_matrix (fun _ : Unit => ⟨r₀, 0⟩) (fun o : Bool => if o then ⟨pc j y, β⟩ else ⟨c₀, β'⟩) =
      softplus_gaussian_expectation (y * √(G j j)) β β' := by
  obtain ⟨q, ξ, r', adjoin_subalgebra, -, -, norm⟩ := exists_gaussian_embedding h hc hr
  rw [adjoin_subalgebra.forward_formula j hy, norm_smul, Real.norm_of_nonneg hy, norm]

theorem reverse_formula (j : J) {y : ℝ} (hy : 0 ≤ y) (β β' : ℝ) :
    r.ones_matrix (fun o : Bool => if o then ⟨pr j y, -β⟩ else ⟨r₀, -β'⟩) (fun _ : Unit => ⟨c₀, 0⟩) =
      softplus_gaussian_expectation (y * √(G j j)) β β' := by
  obtain ⟨q, ξ, r', adjoin_subalgebra, -, -, norm⟩ := exists_gaussian_embedding h hc hr
  rw [adjoin_subalgebra.reverse_formula j hy, norm_smul, Real.norm_of_nonneg hy, norm]

theorem bilinear_form_pr_explicit (j : J) {y : ℝ} (hy : 0 ≤ y) (c d : ℝ) :
    r.one_2 ⟨pr j y, d⟩ ⟨c₀, c⟩ = Real.exp (c - d + y ^ 2 * G j j / 2) := by
  obtain ⟨q, ξ, r', adjoin_subalgebra, -, sq, -⟩ := exists_gaussian_embedding h hc hr
  rw [← hc j, adjoin_subalgebra.one_eq_mk_zero_zero_gamma_ordered_group_construction j j le_rfl hy, zero_smul, zero_sub, norm_neg, norm_smul, mul_pow, sq, Real.norm_eq_abs,
    sq_abs]

theorem rel_U_covered_by_small_measure (j : J) {y : ℝ} (hy : 0 < y) (c : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ B : Finset ℝ,
    ρ.M.rel (ρ.U ⟨pc j y, c⟩) ((B.sup fun b => ρ.step_indicator_diff_orthogonal_pair_lattice_steps ⟨r₀, 0⟩ (pc j) (c + y * b) b) ⊔ ρ.K ⟨r₀, 0⟩) ≤ ε := by
  obtain ⟨q, ξ, r', adjoin_subalgebra, -⟩ := exists_gaussian_embedding h hc hr
  exact adjoin_subalgebra.rel_U_covered_by_small_measure ρ j hy c hε

omit h hc hr in
private theorem gaussian_dominates_K (j : J) (c b : ℝ) : ρ.K ⟨r₀, 0⟩ ≤ ρ.step_indicator_diff_orthogonal_pair_lattice_steps ⟨r₀, 0⟩ (pc j) c b :=
  (ρ.is_glb_fiber_count_bounds _ _ _ _).2 (by rintro _ ⟨y, -, rfl⟩; exact le_sup_right)

private theorem U_bounded_by_gaussian (hs : r.good_shift_structure) (j : J) {b : ℝ} {u : C} (below : r.rmk_monotone_in_element u c₀)
    (kill : ∀ y ≥ (0 : ℝ), r.one_2 ⟨pr j y, 0⟩ ⟨u, 0⟩ ≤ Real.exp (-(y * b))) (c : ℝ) :
    ρ.U ⟨u, c⟩ ≤ ρ.step_indicator_diff_orthogonal_pair_lattice_steps ⟨r₀, 0⟩ (pc j) c b := by
  obtain ⟨q, ξ, r', adjoin_subalgebra, -⟩ := exists_gaussian_embedding h hc hr
  refine (ρ.glb_limit_from_below hs _ _ _ _).2 ?_
  rintro _ ⟨b'', h_b_elem, rfl⟩
  obtain ⟨b', hb, hb'⟩ := exists_between h_b_elem
  have sandwich_submodule : ρ.M.witt_congruence_pair atTop (fun _ => ρ.U ⟨u, c⟩) fun y : ℝ => ρ.K ⟨pr j y, -(y * b')⟩ := by
    refine tagged_relation_lattice.pairing_decay_convergence ρ (c := c) (sub_pos.2 hb') fun y hy => ?_
    rw [tagged_relation_lattice.pairing_exp_scaling hs, (by ring : c - y * (b - b') = c - -(y * b') + -(y * b)), Real.exp_add]
    exact mul_le_mul_of_nonneg_left (kill y hy) (Real.exp_pos _).le
  have plain : ∀ y : ℝ, ρ.U ⟨u, c⟩ ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K ⟨r₀, 0⟩ ⊓ ρ.K ⟨pr j y, -(y * b')⟩ := fun y => by
    simpa [relation_data_indexed_norm_entropy_fiber.low, univ_fin2] using ρ.U_monotone_in_u below c ![⟨r₀, 0⟩, ⟨pr j y, -(y * b')⟩]
  exact ρ.M.le_of_tendsto_const (((distance_structure_entropy_decomposition_determinant.witt_congruence_pair.weight_dominate (.of_forall plain)).rel_tendsto_zero_inf_right sandwich_submodule).trans
    ((distance_structure_entropy_decomposition_determinant.witt_congruence_pair.weight_dominate (.of_forall fun _ => tagged_relation_lattice.lattice_inequality_distrib)).trans (adjoin_subalgebra.rel_limit_of_U_meets_K ρ j c hb)))

theorem U_join_K_equals_gaussian (hs : r.good_shift_structure) (j : J) (hj : 0 < G j j) {b : ℝ} {u : C}
    (hu : dual_pairing_condition_indexed_norm_entropy_fiber r c₀ (pr j) √(G j j) b u) (c : ℝ) :
    ρ.U ⟨u, c⟩ ⊔ ρ.K ⟨r₀, 0⟩ = ρ.step_indicator_diff_orthogonal_pair_lattice_steps ⟨r₀, 0⟩ (pc j) c b := by
  have le := sup_le (U_bounded_by_gaussian h hc hr ρ hs j hu.below hu.kill c) (gaussian_dominates_K ρ j c b)
  have len : ρ.M.rel (ρ.U ⟨u, c⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩) =
      ENNReal.ofReal (Real.exp c * r.one_2 ⟨pr j 0, 0⟩ ⟨u, 0⟩) := by
    rw [ρ.M.rel_sup_right, ρ.rel_U_K_eq, tagged_relation_lattice.pairing_exp_scaling hs, sub_zero, hr]
  have lower_step_map := tagged_relation_lattice.relation_subtraction_inequality ρ.M.todistance_structure_entropy_decomposition_determinant le_sup_right le (rel_measure_single h hc hr ρ j c b).le
    (mul_nonneg (Real.exp_pos c).le (tagged_relation_lattice.pairing_nonneg r _ _)) len
  rw [ENNReal.ofReal_of_nonpos (sub_nonpos.2 (mul_le_mul_of_nonneg_left hu.mass (Real.exp_pos c).le))] at lower_step_map
  exact le_antisymm le (ρ.M.strict (le_zero_iff.1 lower_step_map))

omit h hr in
private theorem gaussian_bounded_by_U_join_K (hs : r.good_shift_structure) (j : J) {b b' : ℝ} (hb : b < b') {τ : R} (below : r.monotone_in_tau τ r₀)
    (kill : ∀ y ≥ (0 : ℝ), r.one_2 ⟨τ, 0⟩ ⟨pc j y, 0⟩ ≤ Real.exp (y * b)) (c : ℝ) :
    ρ.step_indicator_diff_orthogonal_pair_lattice_steps ⟨r₀, 0⟩ (pc j) c b' ≤ ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ := by
  have good_pair_to_element : ∀ y ≥ (0 : ℝ), ρ.step_indicator_diff_orthogonal_pair_lattice_steps ⟨r₀, 0⟩ (pc j) c b' ≤ ρ.U ⟨pc j y, c - y * b'⟩ ⊔ ρ.K ⟨r₀, 0⟩ :=
    fun y hy => (ρ.is_glb_fiber_count_bounds _ _ _ _).1 ⟨y, hy, rfl⟩
  have plain : ρ.step_indicator_diff_orthogonal_pair_lattice_steps ⟨r₀, 0⟩ (pc j) c b' ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K ⟨r₀, 0⟩ := by
    simpa only [hc, zero_mul, sub_zero] using good_pair_to_element 0 le_rfl
  have sandwich_submodule : ρ.M.witt_congruence_pair atTop (fun y : ℝ => ρ.U ⟨pc j y, c - y * b'⟩) fun _ => ρ.K ⟨τ, 0⟩ := by
    refine tagged_relation_lattice.pairing_decay_convergence ρ (c := c) (sub_pos.2 hb) fun y hy => ?_
    rw [tagged_relation_lattice.pairing_exp_scaling hs, (by ring : c - y * (b' - b) = c - y * b' - 0 + y * b), Real.exp_add]
    exact mul_le_mul_of_nonneg_left (kill y hy) (Real.exp_pos _).le
  have trace : ∀ y : ℝ, ρ.K ⟨r₀, 0⟩ ⊓ (ρ.U ⟨c₀, c⟩ ⊔ ρ.U ⟨pc j y, c - y * b'⟩) ≤ ρ.K ⟨τ, 0⟩ := fun y => by
    simpa [relation_data_indexed_norm_entropy_fiber.high, univ_fin2] using ρ.K_monotone_in_t below 0 ![⟨c₀, c⟩, ⟨pc j y, c - y * b'⟩]
  have of_target : ρ.M.witt_congruence_pair atTop (fun _ => ρ.step_indicator_diff_orthogonal_pair_lattice_steps ⟨r₀, 0⟩ (pc j) c b')
      fun y : ℝ => ρ.U ⟨pc j y, c - y * b'⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ :=
    (distance_structure_entropy_decomposition_determinant.witt_congruence_pair.weight_dominate ((eventually_ge_atTop 0).mono good_pair_to_element)).trans
      (((distance_structure_entropy_decomposition_determinant.witt_congruence_pair.weight_dominate (.of_forall fun _ => le_rfl)).rel_tendsto_zero_inf_right sandwich_submodule).sup_2 (.weight_dominate (.of_forall fun _ => le_rfl)))
  exact ρ.M.le_of_tendsto_const (((distance_structure_entropy_decomposition_determinant.witt_congruence_pair.weight_dominate (.of_forall fun _ => plain)).rel_tendsto_zero_inf_right of_target).trans
    (.weight_dominate (.of_forall fun y => tagged_relation_lattice.lattice_inequality_with_hypothesis_tagged_relation_lattice_2 (trace y))))

private theorem limit_of_gaussian_family (j : J) (hj : 0 < G j j) {c b : ℝ} {Y : ρ.Sub Unit}
    (above : ∀ b' > b, ρ.step_indicator_diff_orthogonal_pair_lattice_steps ⟨r₀, 0⟩ (pc j) c b' ≤ Y)
    (len : ρ.M.rel Y (ρ.K ⟨r₀, 0⟩) ≤ ENNReal.ofReal (Real.exp c * gaussian_tail_probability_indexed_norm_entropy_fiber √(G j j) b)) :
    ρ.M.witt_congruence_pair (𝓝[>] b) (fun _ => Y) fun b' => ρ.step_indicator_diff_orthogonal_pair_lattice_steps ⟨r₀, 0⟩ (pc j) c b' := by
  have lim := ((tagged_relation_lattice.right_continuous_2 (Real.sqrt_pos.2 hj) b).const_mul (Real.exp c)).const_sub
    (Real.exp c * gaussian_tail_probability_indexed_norm_entropy_fiber √(G j j) b)
  refine .rel_tendsto_zero_of_domination (by simpa using ENNReal.tendsto_ofReal lim) (eventually_mem_nhdsWithin.mono fun b' hb' => ?_)
  exact tagged_relation_lattice.relation_subtraction_inequality ρ.M.todistance_structure_entropy_decomposition_determinant (gaussian_dominates_K ρ j c b') (above b' hb') len
    (mul_nonneg (Real.exp_pos c).le (tagged_relation_lattice.nonneg_tagged_relation_lattice_2 _ _)) (rel_measure_single h hc hr ρ j c b')

theorem U_meet_K_join_K_equals_gaussian (hs : r.good_shift_structure) (j : J) (hj : 0 < G j j) {b : ℝ} {τ : R}
    (hτ : primal_pairing_condition r r₀ (pc j) √(G j j) b τ) (c : ℝ) :
    ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ = ρ.step_indicator_diff_orthogonal_pair_lattice_steps ⟨r₀, 0⟩ (pc j) c b := by
  have above := fun b' (hb : b < b') => gaussian_bounded_by_U_join_K hc ρ hs j hb hτ.below hτ.kill c
  have mono := fun b' (hb : b < b') => ρ.monotone_fiber_count_bounds ⟨r₀, 0⟩ (pc j) (le_refl c) hb.le
  have len : ρ.M.rel (ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩) ≤
      ENNReal.ofReal (Real.exp c * gaussian_tail_probability_indexed_norm_entropy_fiber √(G j j) b) := by
    have trace : ρ.K ⟨r₀, 0⟩ ⊓ ρ.U ⟨c₀, c⟩ ≤ ρ.K ⟨τ, 0⟩ := by
      simpa [relation_data_indexed_norm_entropy_fiber.high] using ρ.K_monotone_in_t hτ.below 0 fun _ : Unit => ⟨c₀, c⟩
    have plain : r.one_2 ⟨r₀, 0⟩ ⟨c₀, c⟩ = Real.exp c := by simpa [hc] using one_eq_mk_zero_zero_gamma_ordered_group_construction h hc hr j le_rfl c 0
    have split := tagged_relation_lattice.rel_meet_decomposition_tagged_relation_lattice_2 ρ.M.todistance_structure_entropy_decomposition_determinant trace
    rw [ρ.rel_U_K_eq, ρ.rel_U_K_eq, plain, tagged_relation_lattice.pairing_exp_scaling hs, sub_zero, ← hc j] at split
    rw [ρ.M.rel_sup_right, ← hc j, ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top ((add_comm _ _).trans split.symm),
      ← ENNReal.ofReal_sub _ (mul_nonneg (Real.exp_pos c).le (tagged_relation_lattice.pairing_nonneg r _ _))]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul_of_nonneg_left hτ.mass (Real.exp_pos c).le
    linarith
  exact le_antisymm
    (ρ.M.le_of_tendsto_const ((limit_of_gaussian_family h hc hr ρ j hj above len).trans (.weight_dominate (eventually_mem_nhdsWithin.mono mono))))
    (ρ.M.le_of_tendsto_const ((limit_of_gaussian_family h hc hr ρ j hj mono (rel_measure_single h hc hr ρ j c b).le).trans
      (.weight_dominate (eventually_mem_nhdsWithin.mono above))))

end gaussian_embedding_chernoff
end entropy_decomposition_determinant.indexed_norm_entropy_fiber
