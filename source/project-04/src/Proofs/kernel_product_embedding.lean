module

public import Proofs.join_extension_bounds

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.flat_instance_coproduct_construction
open Flat (eval_subst_valuation)

theorem pair_kernel_diagonal {M : Type} [Fintype M] [DecidableEq M] (y : Fin 2 → euclidean_plane) (z : Fin 2 → M) :
    (flat_instance_indexed_norm_entropy_fiber.mem_and_inv_mem_implies_reduction_nonzero M y).T z = if z 0 = z 1 then 1 else 0 := by
  refine ite_congr (propext ⟨fun h => h 0 1, fun h => ?_⟩) (fun _ => rfl) fun _ => rfl
  simp [Fin.forall_fin_two, h]

theorem sum_kernel_vanishes {M V : Type} [Fintype M] [Fintype V] [DecidableEq V] (y : V → euclidean_plane) (z) : (flat_instance_indexed_norm_entropy_fiber.mem_and_inv_mem_implies_reduction_nonzero M y).step_integral z = 0 := by
  simp [flat_instance_indexed_norm_entropy_fiber.step_integral, flat_instance_indexed_norm_entropy_fiber.mem_and_inv_mem_implies_reduction_nonzero]

theorem mul_expectation (a b : flat_instance_indexed_norm_entropy_fiber) (z) : (a.mul b).step_integral z = a.step_integral (fun v => z (.inl v)) + b.step_integral fun v => z (.inr v) := by
  have : (a.mul b).step_integral z = (∑ v, a.wt v (z (.inl v)) + ∑ v, b.wt v (z (.inr v))) + (a.kronecker_delta_index + b.kronecker_delta_index) :=
    congrArg (· + (a.kronecker_delta_index + b.kronecker_delta_index)) (Fintype.sum_sum_type _)
  rw [this]
  simp only [flat_instance_indexed_norm_entropy_fiber.step_integral]
  ring

theorem pair_exponential_formula (F : Flat) (G : ℝ) (M : Type) [Fintype M] [Nonempty M] (p q : euclidean_plane) :
    (flat_instance_indexed_norm_entropy_fiber.mem_and_inv_mem_implies_reduction_nonzero M ![p, q]).ex F G = Real.exp (dist p q * Real.log (Fintype.card M) / G) := by
  classical
  have h0 : (flat_instance_indexed_norm_entropy_fiber.mem_and_inv_mem_implies_reduction_nonzero M ![p, q]).T ≠ 0 := fun h => by
    have := (pair_kernel_diagonal _ fun _ => Classical.arbitrary M).symm.trans (congrFun h _)
    exact one_ne_zero ((ite_eq_left rfl).symm.trans this)
  rw [flat_instance_indexed_norm_entropy_fiber.ex, ite_eq_right h0, flat_instance_indexed_norm_entropy_fiber.weight_of_constant_assignment, length_two_points]

namespace cost_structure
variable {H : weighted_labeling_data} {K K' : Type} [Fintype K] [Fintype K'] (F : Flat) {h s G : ℝ}

open Classical in
@[reducible] def power_two_le_n (J : Type) [Fintype J] (X : cost_structure H K) : cost_structure H K where
  O := J × X.O
  Z := J × X.Z
  T a b k x := if a.1 = b.1 then X.T a.2 b.2 k x else 0
  w a := X.w a.2

section power_two_le_n
variable {J J' : Type} [Fintype J] [Fintype J'] (X : cost_structure H K)

omit [Fintype K] in
theorem product_structure_embedding (e : J → J') (he : Function.Injective e) : (power_two_le_n J X).approximation_data_structure_inner_product_convergence (power_two_le_n J' X) := by
  classical
  exact .approx_intro (Prod.map e id) (Prod.map e id)
    (fun _ _ => funext₂ fun _ _ => ite_congr (propext he.eq_iff.symm) (fun _ => rfl) fun _ => rfl) fun _ => le_rfl

omit [Fintype K] in
theorem option_j_embedding_left : (power_two_le_n (Option J) X).approximation_data_structure_inner_product_convergence (X ⊞ power_two_le_n J X) := by
  classical
  refine .approx_intro (fun a => a.1.elim (.inl a.2) fun j => .inr (j, a.2))
    (fun b => b.1.elim (.inl b.2) fun j => .inr (j, b.2)) ?_ ?_
  · rintro ⟨_ | j, a⟩ ⟨_ | j', b⟩ <;> funext k x
    exacts [by simp, by simp, by simp, ite_congr (propext Option.some_inj) (fun _ => rfl) fun _ => rfl]
  · rintro ⟨_ | j, a⟩ <;> exact le_rfl

omit [Fintype K] in
theorem option_j_embedding_right : (X ⊞ power_two_le_n J X).approximation_data_structure_inner_product_convergence (power_two_le_n (Option J) X) := by
  classical
  refine .approx_intro (Sum.elim (Prod.mk none) (Prod.map some id)) (Sum.elim (Prod.mk none) (Prod.map some id)) ?_ ?_
  · rintro (a | ⟨j, a⟩) (b | ⟨j', b⟩) <;> funext k x
    exacts [by simp, by simp, by simp, (ite_congr (propext Option.some_inj) (fun _ => rfl) fun _ => rfl).symm]
  · rintro (a | ⟨j, a⟩) <;> exact le_rfl

theorem ex_scaling_by_cardinality [Nonempty J] (hG : 0 < G) (hh : 0 ≤ h) :
    (power_two_le_n J X).ex F h s G = Real.exp (h * Real.log (Fintype.card J) / G) * X.ex F h s G := by
  classical
  let b : flat_instance_indexed_norm_entropy_fiber := (flat_instance_indexed_norm_entropy_fiber.mem_and_inv_mem_implies_reduction_nonzero J ![0, !₂[0, h]]).mul (X.flat_instance_construction h s)
  let r : (∀ v, ((power_two_le_n J X).flat_instance_construction h s).X v) → ∀ v, b.X v := fun x =>
    Sum.rec ![(x .o).1, (x .z).1] (augmented_label.augmented_label_family_mkv (x .o).2 (x .z).2 (x .t) fun l => x (.fiber_product_construction l))
  have key : ((power_two_le_n J X).flat_instance_construction h s).structure_dominance_transitive_closure b ∧ b.structure_dominance_transitive_closure ((power_two_le_n J X).flat_instance_construction h s) := by
    refine local_bijection_implies_symmetric_relation r ?_ (fun x x' e => ?_) (fun x => ?_) (fun x _ => ?_) fun x _ => ?_
    · rintro (i | _ | _ | _ | l) x₁ x₂ e
      · fin_cases i
        exacts [congrArg Prod.fst (e .o rfl), congrArg Prod.fst (e .z rfl)]
      exacts [congrArg Prod.snd (e .o rfl), congrArg Prod.snd (e .z rfl), e .t rfl, e (.fiber_product_construction l) rfl]
    · funext v
      rcases v with _ | _ | _ | l
      exacts [Prod.ext (congrFun e (.inl (0 : Fin 2))) (congrFun e (.inr .o)),
        Prod.ext (congrFun e (.inl (1 : Fin 2))) (congrFun e (.inr .z)), congrFun e (.inr .t),
        congrFun e (.inr (.fiber_product_construction l))]
    · refine Eq.trans ?_ (congrArg (· * _) (pair_kernel_diagonal _ _).symm)
      exact (ite_congr rfl (fun _ => (one_mul _).symm) fun _ => (zero_mul _).symm).trans (ite_mul _ _ _ _).symm
    · refine ⟨augmented_label.augmented_label_family_mkv (x (.inl (0 : Fin 2)), x (.inr .o)) (x (.inl (1 : Fin 2)), x (.inr .z)) (x (.inr .t))
        fun l => x (.inr (.fiber_product_construction l)), funext ?_⟩
      rintro (i | _ | _ | _ | l)
      · fin_cases i <;> rfl
      all_goals rfl
    · obtain ⟨a, c, k, x, rfl⟩ := augmented_label.augmented_label_family_surjective x
      rw [cost_evaluation_formula, mul_expectation]
      exact ((congrArg₂ (· + ·) (sum_kernel_vanishes _ _) (cost_evaluation_formula X h s a.2 c.2 k x)).trans (zero_add _)).symm
  refine (le_antisymm (key.1.ex_upper_bound_probabilistic_independence_bounds_2 F hG) (key.2.ex_upper_bound_probabilistic_independence_bounds_2 F hG)).trans ?_
  rw [flat_instance_indexed_norm_entropy_fiber.ex_mul_multiplicative_flat_instance_energy, pair_exponential_formula, dist_zero_point_eq_t hh]
end power_two_le_n

theorem ex_submultiplicative_bound [Nonempty K] (P : cost_structure H K') (hG : 0 < G) (hs : h ≤ s) :
    (P.extend_by_finite_type K).ex F h s G ≤ P.ex F h h G * Real.exp ((s - h) * Real.log (Fintype.card K) / G) := by
  classical
  let b : flat_instance_indexed_norm_entropy_fiber := (P.flat_instance_construction h h).mul (flat_instance_indexed_norm_entropy_fiber.mem_and_inv_mem_implies_reduction_nonzero K ![!₂[0, h], !₂[0, s]])
  let r : (∀ v, ((P.extend_by_finite_type K).flat_instance_construction h s).X v) → ∀ v, b.X v := fun x =>
    Sum.rec (augmented_label.augmented_label_family_mkv (x .o) (x .z).1.1 (x .z).1.2 fun l => x (.fiber_product_construction l)) ![(x .z).2, x .t]
  have key : ((P.extend_by_finite_type K).flat_instance_construction h s).structure_dominance_transitive_closure b := by
    refine witness_criterion r ?_ (fun x => ?_) fun x _ => ?_
    · rintro ((_ | _ | _ | l) | i) x₁ x₂ e
      exacts [e .o rfl, congrArg (·.1.1) (e .z rfl), congrArg (·.1.2) (e .z rfl), e (.fiber_product_construction l) rfl,
        by fin_cases i; exacts [congrArg Prod.snd (e .z rfl), e .t rfl]]
    · refine Eq.trans ?_ (congrArg (_ * ·) (pair_kernel_diagonal _ _).symm)
      exact (ite_congr rfl (fun _ => (mul_one _).symm) fun _ => (mul_zero _).symm).trans (mul_ite _ _ _ _).symm
    · obtain ⟨a, c, k, x, rfl⟩ := augmented_label.augmented_label_family_surjective x
      rw [cost_evaluation_formula, mul_expectation]
      exact ((congrArg₂ (· + ·) (cost_evaluation_formula P h h a c.1.1 c.1.2 x) (sum_kernel_vanishes _ _)).trans (add_zero _)).ge
  refine (key.ex_upper_bound_probabilistic_independence_bounds_2 F hG).trans_eq ?_
  rw [flat_instance_indexed_norm_entropy_fiber.ex_mul_multiplicative_flat_instance_energy, pair_exponential_formula, dist_interval_endpoints hs]

open Classical in
@[reducible] def int_valuation (H : weighted_labeling_data) (K : Type) [Fintype K] : cost_structure H K where
  O := K
  Z := Unit
  T a _ k x := if a = k ∧ x = H.blank then 1 else 0
  w _ := 0

theorem ex_lower_bound_by_cardinality [Nonempty K] (hG : 0 < G) (hs : 0 ≤ s) :
    Real.exp (s * Real.log (Fintype.card K) / G) ≤ (int_valuation H K).ex F h s G := by
  classical
  have key : (flat_instance_indexed_norm_entropy_fiber.mem_and_inv_mem_implies_reduction_nonzero K ![0, !₂[0, s]]).structure_dominance_transitive_closure ((int_valuation H K).flat_instance_construction h s) := by
    refine witness_criterion (fun x : Fin 2 → K => augmented_label.augmented_label_family_mkv (x 0) () (x 1) H.blank) ?_ (fun x => ?_) fun x _ => ?_
    · rintro (_ | _ | _ | l) x₁ x₂ e
      exacts [e (0 : Fin 2) rfl, rfl, e (1 : Fin 2) rfl, rfl]
    · exact (pair_kernel_diagonal _ _).trans (ite_congr (propext (and_iff_left rfl).symm) (fun _ => rfl) fun _ => rfl)
    · exact (sum_kernel_vanishes _ _).trans_le (cost_evaluation_blank (int_valuation H K) h s _ _ _).ge
  refine le_of_eq_of_le ?_ (key.ex_upper_bound_probabilistic_independence_bounds_2 F hG)
  rw [pair_exponential_formula, dist_zero_point_eq_t hs]

open Classical in
@[reducible] def frame_point_map (H : weighted_labeling_data) (k₀ : K) (g : ℝ) : cost_structure H K where
  O := Unit
  Z := Unit
  T _ _ k x := if k = k₀ ∧ x = H.blank then 1 else 0
  w _ := g

theorem ex_single_point_evaluation (k₀ : K) (g : ℝ) (hG : 0 < G) : (frame_point_map H k₀ g).ex F h s G = Real.exp (g / G) := by
  classical
  let b : flat_instance_indexed_norm_entropy_fiber := (flat_instance_indexed_norm_entropy_fiber.mem_and_inv_mem_implies_reduction_nonzero (V := Empty) Unit Empty.elim).up g
  have hb : ∀ x, b.T x = 1 := fun x => by simp [b, flat_instance_indexed_norm_entropy_fiber.up, flat_instance_indexed_norm_entropy_fiber.mem_and_inv_mem_implies_reduction_nonzero]
  have hx : ((frame_point_map H k₀ g).flat_instance_construction h s).T (augmented_label.augmented_label_family_mkv () () k₀ H.blank) = 1 := ite_eq_left ⟨rfl, rfl⟩
  have key : b.structure_dominance_transitive_closure ((frame_point_map H k₀ g).flat_instance_construction h s) ∧ ((frame_point_map H k₀ g).flat_instance_construction h s).structure_dominance_transitive_closure b := by
    refine local_bijection_implies_symmetric_relation (fun _ => augmented_label.augmented_label_family_mkv () () k₀ H.blank) (fun _ _ _ _ => rfl)
      (fun _ _ _ => funext fun e : Empty => e.elim) (fun x => (hb x).trans hx.symm) (fun x h0 => ?_) fun x _ => ?_
    · obtain ⟨a, c, k, x, rfl⟩ := augmented_label.augmented_label_family_surjective x
      obtain ⟨rfl, rfl⟩ : k = k₀ ∧ x = H.blank := (ite_ne_right_iff.1 h0).1
      exact ⟨fun e : Empty => e.elim, rfl⟩
    · rw [cost_evaluation_blank]
      simp [b, flat_instance_indexed_norm_entropy_fiber.step_integral, flat_instance_indexed_norm_entropy_fiber.up, flat_instance_indexed_norm_entropy_fiber.mem_and_inv_mem_implies_reduction_nonzero]
  have h0 : b.T ≠ 0 := fun e => one_ne_zero ((hb fun e : Empty => e.elim).symm.trans (congrFun e _))
  refine (le_antisymm (key.2.ex_upper_bound_probabilistic_independence_bounds_2 F hG) (key.1.ex_upper_bound_probabilistic_independence_bounds_2 F hG)).trans ?_
  rw [flat_instance_indexed_norm_entropy_fiber.ex, ite_eq_right h0, flat_instance_indexed_norm_entropy_fiber.weight_shift_by_up, flat_instance_indexed_norm_entropy_fiber.weight_of_constant_assignment]
  simp

theorem ex_monotone_in_h (P : cost_structure H K) [Subsingleton P.Z] (h h' s : ℝ) (hG : 0 < G) :
    P.ex F h s G ≤ P.ex F h' s G := by
  refine (witness_criterion (a := P.flat_instance_construction h s) (b := P.flat_instance_construction h' s) id ?_ (fun _ => rfl) fun _ _ => le_rfl).ex_upper_bound_probabilistic_independence_bounds_2 F hG
  rintro (_ | _ | _ | l) x₁ x₂ e
  exacts [e .o rfl, Subsingleton.elim (α := P.Z) _ _, e .t rfl, e (.fiber_product_construction l) rfl]

end cost_structure
end entropy_decomposition_determinant.indexed_norm_entropy_fiber.flat_instance_coproduct_construction
