module

public import Proofs.coloring_weight_symmetry

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.group_action_coloring_valuation
variable {V X I J P G : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Group G] [MulAction G I]

theorem sum_pairwise_indicator_eq_sum {W Y M : Type} [Fintype W] [DecidableEq W] [Fintype Y] [Fintype M] [DecidableEq M]
    (S : (W → Y) → ℚ) (j : (W → Y) → M) (q : W) :
    approximation_data_structure_inner_product_convergence S fun z : W → Y × M =>
      if j (fun v => (z v).1) = (z q).2 then S fun v => (z v).1 else 0 := by
  have h := approximation_data_structure_inner_product_convergence.weighted_sum_eq (X := fun _ : W => Y) q (fun _ (_ : M) => (1 : ℚ))
    fun m x => if j x = m then S x else 0
  simp only [one_mul, sum_ite_eq, mem_univ, ite_true] at h
  exact h

theorem constant_on_erase_indicator {W M : Type} [Fintype W] [DecidableEq W] [DecidableEq M] {p u : W} (hu : u ≠ p)
    (z : W → M) :
    of_finset_x (univ.erase p) z = if ∀ a, a ≠ p → z a = z u then 1 else 0 := by
  simp only [of_finset_x, mem_erase, mem_univ, and_true]
  congr 1
  exact propext ⟨fun h a ha => h a ha u hu, fun h a ha b hb => (h a ha).trans (h b hb).symm⟩

variable (F : valuation_class_entropy_decomposition_determinant_3 P) (w : J → G) (T : (V → X) → ℚ) (u : V) (c : X → I) (y : V → P) (q p : P)

theorem val_bound_with_erase (o : Option (Option V)) {b : P}
    (h : (Set.range fun v : (univ.erase o : Finset _) => double_option_elim_q_p_y q p y v) = Set.range (option_elim_p_y b y)) :
    F.val (approx_of_leq_R (proj_second_component (iterate_R_ge_two T u c) (of_finset_x (A := J) (univ.erase o))) (double_option_elim_q_p_y q p y)) ≤
      F.val (approx_of_leq_R (iterate_R_ge_two T u c) (double_option_elim_q_p_y q p y)) + F.g (option_elim_p_y b y) * Real.log (Fintype.card J) := by
  exact (F.matrix_mul_span_mem _ _ _).trans (by rw [F.subset_uniform_entropy, F.entropy_range_equal h])

theorem val_bound_special_case :
    F.val (approx_of_leq_R (twisted_gl_map w T u c) (double_option_elim_q_p_y q p y)) ≤
      F.val (approx_of_leq_R (iterate_R_ge_two T u c) (double_option_elim_q_p_y q p y)) + F.g (option_elim_p_y q y) * Real.log (Fintype.card J) := by
  refine le_trans (F.lift_zmod_equidistribution_approximation (sum_pairwise_indicator_eq_sum _ (fun z => (z (some (some u))).2) none) _) <| le_trans
    (F.lift_zmod_equidistribution_approximation (approximation_data_structure_inner_product_convergence.sub' (fun a z => a.elim ((z.1.1.1, (w z.2)⁻¹ • z.1.1.2), z.2) fun _ => z.1) ?_) _)
    (val_bound_with_erase F T u c y q p (some none) ?_)
  · intro z
    simp only [twisted_gl_map, iterate_R_ge_two, proj_second_component, constant_on_erase_indicator (u := some (some u)) (p := some none) (by simp),
      Option.forall, Option.elim, eq_inv_smul_iff, mul_ite, mul_one, mul_zero, ← ite_and]
    congr 1
    grind
  · ext; simp [Option.exists]

theorem val_bound_under_hypothesis (hG : row_op_closed_property G T u c) :
    F.val (approx_of_leq_R (twisted_gl_map w T u c) (double_option_elim_q_p_y q p y)) ≤
      F.val (approx_of_leq_R (iterate_R_ge_two T u c) (double_option_elim_q_p_y q p y)) + F.g (option_elim_p_y p y) * Real.log (Fintype.card J) := by
  choose r hr hc using hG
  refine le_trans (F.lift_zmod_equidistribution_approximation (sum_pairwise_indicator_eq_sum _ (fun z => (z (some (some u))).2) (some none)) _) <| le_trans
    (F.lift_zmod_equidistribution_approximation (approximation_data_structure_inner_product_convergence.sub' (fun a z => a.elim z.1 fun b => b.elim ((z.1.1.1, w z.2 • z.1.1.2), z.2)
      fun v => ((r (w z.1.2) v z.1.1.1, z.1.1.2), z.1.2)) ?_) _)
    (val_bound_with_erase F T u c y q p none ?_)
  · intro z
    simp only [twisted_gl_map, iterate_R_ge_two, proj_second_component, constant_on_erase_indicator (u := some (some u)) (p := none) (by simp),
      Option.forall, Option.elim, hc, mul_ite, mul_one, mul_zero, ← ite_and]
    split_ifs with h1 h2 h2
    · exact (hr (w (z (some (some u))).1.2) _).symm.trans
        (congrArg T (funext fun v => by rw [h1.2.1 v]))
    all_goals grind [smul_left_cancel_iff]
  · ext; simp [Option.exists]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.group_action_coloring_valuation
