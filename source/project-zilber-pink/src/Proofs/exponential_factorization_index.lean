module

public import Proofs.join_extension_bounds

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.flat_instance_coproduct_construction
open Flat (eval_subst_valuation)

theorem collision_indicator_two_point {M : Type} [Fintype M] [DecidableEq M] (y : Fin 2 → grid_pair) (z : Fin 2 → M) :
    (flat_instance_indexed_norm_entropy_fiber.lift_mul_invariance M y).T z = if z 0 = z 1 then 1 else 0 := by
  simp only [flat_instance_indexed_norm_entropy_fiber.lift_mul_invariance, Fin.forall_fin_two]; by_cases h : z 0 = z 1 <;> simp [h, eq_comm]

theorem cross_term_vanishes_flat_instance_coproduct_construction {M V : Type} [Fintype M] [Fintype V] [DecidableEq V] (y : V → grid_pair) (z) :
    (flat_instance_indexed_norm_entropy_fiber.lift_mul_invariance M y).step_integral z = 0 := by
  simp [flat_instance_indexed_norm_entropy_fiber.step_integral, flat_instance_indexed_norm_entropy_fiber.lift_mul_invariance]

theorem ex_is_unit (F : Flat) (G : ℝ) (M : Type) [Fintype M] [Nonempty M] (p q : grid_pair) :
    (flat_instance_indexed_norm_entropy_fiber.lift_mul_invariance M ![p, q]).ex F G = Real.exp (dist p q * Real.log (Fintype.card M) / G) := by
  obtain ⟨m⟩ := ‹Nonempty M›
  have h1 : (flat_instance_indexed_norm_entropy_fiber.lift_mul_invariance M ![p, q]).T (fun _ => m) = 1 := by simp [flat_instance_indexed_norm_entropy_fiber.lift_mul_invariance]
  rw [flat_instance_indexed_norm_entropy_fiber.ex_eq_exp_when_nonzero F G fun h => by rw [h] at h1; exact zero_ne_one h1, flat_instance_indexed_norm_entropy_fiber.constant_map_entropy_formula, length_two_points]

namespace theta_function_properties_trace_identities_and_valuation_bounds
variable {H : weighted_labeling_data} {K K' : Type} [Fintype K] [Fintype K'] (F : Flat) {h s G : ℝ}

open Classical in
@[reducible] def nsmul_2 (J : Type) [Fintype J] (X : theta_function_properties_trace_identities_and_valuation_bounds H K) : theta_function_properties_trace_identities_and_valuation_bounds H K where
  O := J × X.O
  Z := J × X.Z
  T a b k x := if a.1 = b.1 then X.T a.2 b.2 k x else 0
  w a := X.w a.2

section nsmul_2
variable {J J' : Type} [Fintype J] [Fintype J'] (X : theta_function_properties_trace_identities_and_valuation_bounds H K)

omit [Fintype K] in
theorem injective_embedding_preserves_order (e : J → J') (he : Function.Injective e) : (nsmul_2 J X).approximation_data_structure_inner_product_convergence (nsmul_2 J' X) := by
  refine approximation_data_structure_inner_product_convergence.dominates_of_map (Prod.map e id) (Prod.map e id) (fun a b => funext fun k => funext fun x => ?_)
    fun _ => le_rfl
  by_cases h : a.1 = b.1 <;> simp [h, he.eq_iff]

omit [Fintype K] in
theorem option_construction_le_sum : (nsmul_2 (Option J) X).approximation_data_structure_inner_product_convergence (X ⊞ nsmul_2 J X) := by
  refine approximation_data_structure_inner_product_convergence.dominates_of_map (fun a => a.1.elim (.inl a.2) fun j => .inr (j, a.2))
    (fun b => b.1.elim (.inl b.2) fun j => .inr (j, b.2)) (fun a b => ?_) fun ⟨j, _⟩ => ?_
  · obtain ⟨_ | i, a⟩ := a <;> obtain ⟨_ | j, b⟩ := b <;> funext k x <;> simp
    by_cases h : i = j <;> simp [h]
  · cases j <;> exact le_rfl

omit [Fintype K] in
theorem sum_le_option_construction : (X ⊞ nsmul_2 J X).approximation_data_structure_inner_product_convergence (nsmul_2 (Option J) X) := by
  refine approximation_data_structure_inner_product_convergence.dominates_of_map (Sum.elim (fun a => (none, a)) fun a => (some a.1, a.2))
    (Sum.elim (fun b => (none, b)) fun b => (some b.1, b.2)) (fun a b => ?_) fun a => ?_
  · rcases a with a | ⟨i, a⟩ <;> rcases b with b | ⟨j, b⟩ <;> funext k x <;> simp
    by_cases h : i = j <;> simp [h]
  · rcases a with a | a <;> exact le_rfl

theorem exponential_factorization_over_index_set [Nonempty J] (hG : 0 < G) (hh : 0 ≤ h) :
    (nsmul_2 J X).ex F h s G = Real.exp (h * Real.log (Fintype.card J) / G) * X.ex F h s G := by
  classical
  let b := (flat_instance_indexed_norm_entropy_fiber.lift_mul_invariance J ![(0 : grid_pair), !₂[0, h]]).mul (X.flat_instance_construction h s)
  let r : (∀ v, ((nsmul_2 J X).flat_instance_construction h s).X v) → ∀ v, b.X v := fun x v => match v with
    | .inl i => ![(x augmented_label.o).1, (x augmented_label.z).1] i | .inr .o => (x augmented_label.o).2 | .inr .z => (x augmented_label.z).2
    | .inr .t => x augmented_label.t | .inr (.fiber_product_construction l) => x (augmented_label.fiber_product_construction l)
  have key := bijective_local_map_implies_iso (a := (nsmul_2 J X).flat_instance_construction h s) (b := b) r ?_ ?_ ?_ ?_ ?_
  · have hb : b.ex F G = Real.exp (h * Real.log (Fintype.card J) / G) * X.ex F h s G := by
      rw [flat_instance_indexed_norm_entropy_fiber.ex_mul_of_mem, ex_is_unit, dist_zero_point_eq_t hh]
    exact hb ▸ le_antisymm (key.1.ex_plus_one_le_2n_plus_51 F hG) (key.2.ex_plus_one_le_2n_plus_51 F hG)
  · rintro (i | (_ | _ | _ | l)) x₁ x₂ hx
    · fin_cases i <;> [exact congrArg (·.1) (hx augmented_label.o rfl); exact congrArg (·.1) (hx augmented_label.z rfl)]
    exacts [congrArg (·.2) (hx augmented_label.o rfl), congrArg (·.2) (hx augmented_label.z rfl), hx _ rfl, hx _ rfl]
  · intro x₁ x₂ hr; funext v; cases v
    exacts [Prod.ext (congrFun hr (.inl (0 : Fin 2))) (congrFun hr (.inr .o)),
      Prod.ext (congrFun hr (.inl (1 : Fin 2))) (congrFun hr (.inr .z)), congrFun hr (.inr .t),
      congrFun hr (.inr (.fiber_product_construction _))]
  · intro x
    by_cases hx : (x augmented_label.o).1 = (x augmented_label.z).1 <;>
      simp [b, r, flat_instance_indexed_norm_entropy_fiber.mul, flat_instance_indexed_norm_entropy_fiber.lift_mul_invariance, Fin.forall_fin_two, hx, eq_comm]
  · intro x' _
    refine ⟨fun v => match v with
      | .o => (x' (.inl (0 : Fin 2)), x' (.inr .o)) | .z => (x' (.inl (1 : Fin 2)), x' (.inr .z))
      | .t => x' (.inr .t) | .fiber_product_construction l => x' (.inr (.fiber_product_construction l)), funext ?_⟩
    rintro (i | (_ | _ | _ | _)) <;> try fin_cases i
    all_goals rfl
  · intro x _
    simp only [flat_instance_indexed_norm_entropy_fiber.step_integral, b, flat_instance_indexed_norm_entropy_fiber.mul]; erw [Fintype.sum_sum_type]; simp [flat_instance_indexed_norm_entropy_fiber.lift_mul_invariance, r, augmented_label.sum_eq]
end nsmul_2

theorem exponential_bound_with_projection [Nonempty K] (P : theta_function_properties_trace_identities_and_valuation_bounds H K') (hG : 0 < G) (hs : h ≤ s) :
    (P.bound_two_a K).ex F h s G ≤ P.ex F h h G * Real.exp ((s - h) * Real.log (Fintype.card K) / G) := by
  classical
  let b := (P.flat_instance_construction h h).mul (flat_instance_indexed_norm_entropy_fiber.lift_mul_invariance K ![!₂[0, h], !₂[0, s]])
  let r : (∀ v, ((P.bound_two_a K).flat_instance_construction h s).X v) → ∀ v, b.X v := fun x v => match v with
    | .inl .o => x augmented_label.o | .inl .z => (x augmented_label.z).1.1 | .inl .t => (x augmented_label.z).1.2
    | .inl (.fiber_product_construction l) => x (augmented_label.fiber_product_construction l) | .inr i => ![(x augmented_label.z).2, x augmented_label.t] i
  have hb : b.ex F G = P.ex F h h G * Real.exp ((s - h) * Real.log (Fintype.card K) / G) := by
    rw [flat_instance_indexed_norm_entropy_fiber.ex_mul_of_mem, ex_is_unit, dist_fin_two_interval hs]
  refine hb ▸ (height_order_morphism (a := (P.bound_two_a K).flat_instance_construction h s) (b := b) r ?_ (fun x => ?_)
    fun x _ => ?_).ex_plus_one_le_2n_plus_51 F hG
  · rintro ((_ | _ | _ | l) | i) x₁ x₂ hx
    pick_goal 5
    · fin_cases i <;> [exact congrArg (·.2) (hx augmented_label.z rfl); exact hx augmented_label.t rfl]
    exacts [hx augmented_label.o rfl, congrArg (·.1.1) (hx augmented_label.z rfl), congrArg (·.1.2) (hx augmented_label.z rfl),
      hx _ rfl]
  · by_cases hx : (x augmented_label.z).2 = x augmented_label.t <;>
      simp [b, r, flat_instance_indexed_norm_entropy_fiber.mul, flat_instance_indexed_norm_entropy_fiber.lift_mul_invariance, Fin.forall_fin_two, hx, eq_comm]
  · simp only [flat_instance_indexed_norm_entropy_fiber.step_integral, b, flat_instance_indexed_norm_entropy_fiber.mul]; erw [Fintype.sum_sum_type]; simp [flat_instance_indexed_norm_entropy_fiber.lift_mul_invariance, r, augmented_label.sum_eq]

open Classical in
@[reducible] def int_valuation (H : weighted_labeling_data) (K : Type) [Fintype K] : theta_function_properties_trace_identities_and_valuation_bounds H K where
  O := K
  Z := Unit
  T a _ k x := if a = k ∧ x = H.blank then 1 else 0
  w _ := 0

theorem exponential_lower_bound_flat_instance_combinatorics [Nonempty K] (hG : 0 < G) (hs : 0 ≤ s) :
    Real.exp (s * Real.log (Fintype.card K) / G) ≤ (int_valuation H K).ex F h s G := by
  classical
  have hT : ∀ x : Fin 2 → K, (flat_instance_indexed_norm_entropy_fiber.lift_mul_invariance K ![(0 : grid_pair), !₂[0, s]]).T x =
      (int_valuation H K).T (x 0) () (x 1) H.blank := fun x => by
    rw [collision_indicator_two_point]; by_cases hx : x 0 = x 1 <;> simp [hx]
  have := (height_order_morphism (a := flat_instance_indexed_norm_entropy_fiber.lift_mul_invariance K ![(0 : grid_pair), !₂[0, s]]) (b := (int_valuation H K).flat_instance_construction h s)
    (fun (x : Fin 2 → K) => augmented_label.mk_state (x 0) () (x 1) H.blank) ?_ hT fun x _ => ?_).ex_plus_one_le_2n_plus_51 F hG
  · rwa [ex_is_unit, dist_zero_point_eq_t hs] at this
  · rintro (_ | _ | _ | _) x₁ x₂ hx
    exacts [hx (0 : Fin 2) rfl, rfl, hx (1 : Fin 2) rfl, rfl]
  · rw [cross_term_vanishes_flat_instance_coproduct_construction]; exact (eval_blank_state (K := K) (int_valuation H K) h s _ _ _).ge

open Classical in
@[reducible] def scaled_y0 (H : weighted_labeling_data) (k₀ : K) (g : ℝ) : theta_function_properties_trace_identities_and_valuation_bounds H K where
  O := Unit
  Z := Unit
  T _ _ k x := if k = k₀ ∧ x = H.blank then 1 else 0
  w _ := g

theorem exponential_of_single_element (k₀ : K) (g : ℝ) (hG : 0 < G) : (scaled_y0 H k₀ g).ex F h s G = Real.exp (g / G) := by
  let a := (flat_instance_indexed_norm_entropy_fiber.lift_mul_invariance (V := Empty) Unit Empty.elim).up g
  have h1 : (flat_instance_indexed_norm_entropy_fiber.lift_mul_invariance (V := Empty) Unit Empty.elim).T Empty.elim = 1 := by simp [flat_instance_indexed_norm_entropy_fiber.lift_mul_invariance]
  have ha : a.ex F G = Real.exp (g / G) := by
    rw [flat_instance_indexed_norm_entropy_fiber.ex_shift_by_constant, flat_instance_indexed_norm_entropy_fiber.ex_eq_exp_when_nonzero F G fun h => by rw [h] at h1; exact zero_ne_one h1, flat_instance_indexed_norm_entropy_fiber.constant_map_entropy_formula]
    simp
  have key : a.structure_dominance_transitive_closure ((scaled_y0 H k₀ g).flat_instance_construction h s) ∧ ((scaled_y0 H k₀ g).flat_instance_construction h s).structure_dominance_transitive_closure a := by
    refine bijective_local_map_implies_iso (fun _ => augmented_label.mk_state () () k₀ H.blank) (fun _ _ _ _ => rfl)
      (fun _ _ _ => funext (·.elim)) (fun x => by simp [a, flat_instance_indexed_norm_entropy_fiber.up, flat_instance_indexed_norm_entropy_fiber.lift_mul_invariance, augmented_label.mk_state])
      (fun x hx => ⟨Empty.elim, ?_⟩) fun x _ => ?_
    · obtain ⟨_, _, k, y, rfl⟩ := augmented_label.state_surjective x
      have : k = k₀ ∧ y = H.blank := by by_contra kernel_nonzero; exact hx (by simp [augmented_label.mk_state, kernel_nonzero])
      rw [this.1, this.2]
    · rw [eval_blank_state]; simp [a, flat_instance_indexed_norm_entropy_fiber.step_integral, flat_instance_indexed_norm_entropy_fiber.up, flat_instance_indexed_norm_entropy_fiber.lift_mul_invariance]
  exact ha ▸ le_antisymm (key.2.ex_plus_one_le_2n_plus_51 F hG) (key.1.ex_plus_one_le_2n_plus_51 F hG)

theorem exponential_monotone_in_height (P : theta_function_properties_trace_identities_and_valuation_bounds H K) [Subsingleton P.Z] (h h' s : ℝ) (hG : 0 < G) :
    P.ex F h s G ≤ P.ex F h' s G := by
  refine (height_order_morphism (a := P.flat_instance_construction h s) (b := P.flat_instance_construction h' s) (fun x => x) ?_ (fun _ => rfl)
    fun _ _ => le_rfl).ex_plus_one_le_2n_plus_51 F hG
  rintro (_ | _ | _ | _) x₁ x₂ hx
  exacts [hx _ rfl, Subsingleton.elim _ _, hx _ rfl, hx _ rfl]

end theta_function_properties_trace_identities_and_valuation_bounds
end entropy_decomposition_determinant.indexed_norm_entropy_fiber.flat_instance_coproduct_construction
