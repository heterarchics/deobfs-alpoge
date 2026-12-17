module

public import Proofs.graded_section_fiber_decomposition

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
variable {A B A' B' : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] (F : Flat)

theorem flat_instance_indexed_norm_entropy_fiber.valuation_of_shifted_locus (a : flat_instance_indexed_norm_entropy_fiber) (c : ℝ) (x) : (a.up c).step_integral x = a.step_integral x + c := by
  exact (add_assoc _ _ _).symm

theorem flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.up {a b : flat_instance_indexed_norm_entropy_fiber} (h : a.structure_dominance_transitive_closure b) (c : ℝ) : (a.up c).structure_dominance_transitive_closure (b.up c) :=
  Relation.ReflTransGen.lift (fun a : flat_instance_indexed_norm_entropy_fiber => a.up c)
    (fun _ _ ⟨S, hT, hw⟩ => ⟨S, hT, fun x x' h0 hz => by
      rw [flat_instance_indexed_norm_entropy_fiber.valuation_of_shifted_locus, flat_instance_indexed_norm_entropy_fiber.valuation_of_shifted_locus]; linarith [hw x x' h0 hz]⟩) _ _ h

theorem flat_instance_indexed_norm_entropy_fiber.ex_invariant_under_weighted_shift (G : ℝ) (a : flat_instance_indexed_norm_entropy_fiber) (wt : ∀ v, a.X v → ℝ) (w_is_grade_zero : ℝ)
    (h : ∀ x, (a.update_fields a.y wt w_is_grade_zero).step_integral x = a.step_integral x) : (a.update_fields a.y wt w_is_grade_zero).ex F G = a.ex F G :=
  morphism_preserves_exponent F G
    (structure_dominance_transitive_closure.of_factorization id (fun _ => rfl) (fun _ _ => 1) (fun _ x => x) (fun _ => by simp [update_fields])
      fun x _ => (h x).le)
    (structure_dominance_transitive_closure.of_factorization id (fun _ => rfl) (fun _ _ => 1) (fun _ x => x) (fun _ => by simp [update_fields])
      fun x _ => (h x).ge)

theorem flat_instance_indexed_norm_entropy_fiber.shift_invariant_ex (G : ℝ) (a : flat_instance_indexed_norm_entropy_fiber) (c : grid_pair) : (a.shift c).ex F G = a.ex F G := by
  show (if a.T = 0 then _ else _) = _; unfold ex; split_ifs with h; rfl; rw [integral_shift_invariant F a h]

theorem flat_instance_indexed_norm_entropy_fiber.ex_equiv_flat_reindex {F F' : Flat} (h : flat_second_coordinate_negation_equivalence F F') (G : ℝ) (a : flat_instance_indexed_norm_entropy_fiber) :
    a.ex F' G = a.swap_parity_below_bound.ex F G := by
  unfold ex; show _ = if a.T = 0 then _ else _; split_ifs; rfl; rw [integral_eq_under_equiv h a]

theorem flat_instance_indexed_norm_entropy_fiber.ex_vanishes_when_T_zero (G : ℝ) {a : flat_instance_indexed_norm_entropy_fiber} (h : a.T = 0) : a.ex F G = 0 :=
  ex_eq_zero_when_T_zero F G h

def weighted_family.shift (e : weighted_family A) (p : grid_pair) : weighted_family A := { e with d := fun l => e.d l + p }

omit [Fintype A] in
theorem weighted_family.Loc.shift {e e' : weighted_family A} (h : e.Loc e') (p : grid_pair) : (e.shift p).Loc (e'.shift p) := by
  obtain ⟨K, hK, hT, hw⟩ := h
  exact ⟨K, kernel_pullback hK (· + p) id id (fun v _ _ h => h v rfl) (fun v _ _ h => h v rfl), hT, hw⟩

theorem bifunctor_section_eval (s : ℝ) (t : weighted_family B) (u : weighted_family A) (k : B → A → ℚ) (z) :
    (opaque_ext_implies_bound s t u k).step_integral z = t.step_integral (fun l => z (.inl l)) + u.step_integral fun l => z (.inr l) :=
  weighted_family.mul_eval_add t u z

private theorem pair_T_via_shift_mul (s : ℝ) (t : weighted_family B) (u : weighted_family A) (k : B → A → ℚ) (z) :
    (opaque_ext_implies_bound s t u k).T z =
      (((t.shift !₂[0, s]).mul u).linear_combination_of_evaluations fun _ : Unit => Function.uncurry k).T () z := by
  simp only [opaque_ext_implies_bound, weighted_family.linear_combination_of_evaluations, weighted_family.mul, weighted_family.shift, Fintype.sum_prod_type, Function.uncurry_apply_pair,
    mul_assoc]

theorem pair_loc_respects_loc {s : ℝ} {t t' : weighted_family B} {u u' : weighted_family A} (h : t.Loc t') (h' : u.Loc u')
    (k : B → A → ℚ) : (opaque_ext_implies_bound s t u k).matrix_reduction_relation (opaque_ext_implies_bound s t' u' k) := by
  obtain ⟨K, hK, hT, hw⟩ := ((h.shift !₂[0, s]).mul h').linear_combination_of_evaluations fun _ : Unit => Function.uncurry k
  exact flat_instance_indexed_norm_entropy_fiber.kernel_implies_morphism hK (fun x => by simp only [pair_T_via_shift_mul]; exact hT () x)
    fun x x' h0 => hw () x x' (by simpa only [pair_T_via_shift_mul] using h0)

theorem pair_respects {s : ℝ} {t t' : weighted_family B} {u u' : weighted_family A} (h : t.structure_dominance_transitive_closure t') (h' : u.structure_dominance_transitive_closure u')
    (k : B → A → ℚ) : (opaque_ext_implies_bound s t u k).structure_dominance_transitive_closure (opaque_ext_implies_bound s t' u' k) :=
  (Relation.ReflTransGen.lift (opaque_ext_implies_bound s · u k)
    (fun _ _ hs => pair_loc_respects_loc (weighted_family.step_membership_below.1 hs).2 (.identity_2 u) k) _ _ h).trans
  (Relation.ReflTransGen.lift (opaque_ext_implies_bound s t' · k)
    (fun _ _ hs => pair_loc_respects_loc (.identity_2 t') (weighted_family.step_membership_below.1 hs).2 k) _ _ h')

theorem pair_reindex_invariant (s : ℝ) (t : weighted_family B) (u : weighted_family A) (φ : B' → B) (ψ : A' → A)
    {k' : B' → A' → ℚ} {k : B → A → ℚ}
    (h : ∀ f : B → A → ℚ, ∑ β, ∑ α, k' β α * f (φ β) (ψ α) = ∑ β, ∑ α, k β α * f β α) :
    opaque_ext_implies_bound s (t.preimage_2 φ) (u.preimage_2 ψ) k' = opaque_ext_implies_bound s t u k := by
  show (opaque_ext_implies_bound s t u k).flat_set_T _ = (opaque_ext_implies_bound s t u k).flat_set_T (opaque_ext_implies_bound s t u k).T
  congr 1; funext z
  simpa only [opaque_ext_implies_bound, weighted_family.preimage_2, mul_assoc] using
    h fun β α => t.T β (fun l => z (.inl l)) * u.T α fun l => z (.inr l)

theorem pair_collapse_second_arg (s : ℝ) (t : weighted_family B) (u : weighted_family A) (k : B → A → ℚ) :
    opaque_ext_implies_bound s t u k = opaque_ext_implies_bound s t (u.linear_combination_of_evaluations k) fun β β' => Z_F_family (β = β') := by
  show (opaque_ext_implies_bound s t u k).flat_set_T (opaque_ext_implies_bound s t u k).T = (opaque_ext_implies_bound s t u k).flat_set_T _
  congr 1; funext z
  simp only [opaque_ext_implies_bound, weighted_family.linear_combination_of_evaluations, mul_assoc, sum_indicator_singleton_left]
  simp only [Finset.mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem pair_loc_via {s : ℝ} (t : weighted_family B) {u : weighted_family A} {u' : weighted_family A'} {k : B → A → ℚ}
    {k' : B → A' → ℚ} (h : (u.linear_combination_of_evaluations k).Loc (u'.linear_combination_of_evaluations k')) : (opaque_ext_implies_bound s t u k).matrix_reduction_relation (opaque_ext_implies_bound s t u' k') := by
  rw [pair_collapse_second_arg s t u k, pair_collapse_second_arg s t u' k']; exact pair_loc_respects_loc (.identity_2 t) h _

theorem pair_up_additive (s : ℝ) (t : weighted_family B) (u : weighted_family A) (k : B → A → ℚ) (c c' : ℝ) :
    opaque_ext_implies_bound s (t.up c) (u.up c') k = (opaque_ext_implies_bound s t u k).up (c + c') := by
  simp only [opaque_ext_implies_bound, weighted_family.up, flat_instance_indexed_norm_entropy_fiber.up]; congr 1; ring

theorem pair_scalar_kernel (s : ℝ) (t : weighted_family B) (u : weighted_family A) (c : ℚ) (k : B → A → ℚ) :
    (opaque_ext_implies_bound s t u fun β α => c * k β α).structure_dominance_transitive_closure (opaque_ext_implies_bound s t u k) :=
  flat_instance_indexed_norm_entropy_fiber.matrix_reduction_relation.g_S_bound <| pair_loc_via t <| weighted_family.Loc.loc_criterion_via_map_and_valuation id (fun l _ _ hx => hx l rfl) (fun _ => c)
    (constant_mem_kernel_submonoid c) (fun _ _ => by simp only [weighted_family.linear_combination_of_evaluations, Finset.mul_sum, mul_assoc, id])
    fun _ _ _ => le_rfl

private theorem pair_shift_negation_swap (s : ℝ) (t : weighted_family B) (u : weighted_family A) (k : B → A → ℚ) (p q : grid_pair)
    (h : !₂[0, s] + p = q) (h' : p = !₂[0, -s] + q) :
    ((opaque_ext_implies_bound s t u k).shift p).structure_dominance_transitive_closure ((opaque_ext_implies_bound (-s) u t fun α β => k β α).shift q) := by
  refine flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.of_factorization Sum.swap (fun v => ?_) (fun _ _ => 1)
    (fun | .inl _, x => x | .inr _, x => x) (fun z => ?_) fun z _ => ?_
  · rcases v with l | l
    · simp [flat_instance_indexed_norm_entropy_fiber.shift, flat_instance_indexed_norm_entropy_fiber.update_fields, opaque_ext_implies_bound, h', add_assoc]
    · simp [flat_instance_indexed_norm_entropy_fiber.shift, flat_instance_indexed_norm_entropy_fiber.update_fields, opaque_ext_implies_bound, ← h, add_assoc]
  · rw [prod_const_one, one_mul]; dsimp only [flat_instance_indexed_norm_entropy_fiber.shift, flat_instance_indexed_norm_entropy_fiber.update_fields, opaque_ext_implies_bound, Sum.swap_inl, Sum.swap_inr]
    rw [Finset.sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · refine le_of_eq (Eq.trans ?_ (bifunctor_section_eval (-s) u t (fun α β => k β α) _).symm)
    exact (bifunctor_section_eval s t u k z).trans (add_comm _ _)

theorem ex_pair_negation_symmetry (G s : ℝ) (t : weighted_family B) (u : weighted_family A) (k : B → A → ℚ) :
    (opaque_ext_implies_bound s t u k).ex F G = (opaque_ext_implies_bound (-s) u t fun α β => k β α).ex F G := by
  have h₁ := pair_shift_negation_swap s t u k 0 !₂[0, s] (by simp) (by ext i; fin_cases i <;> simp)
  have h₂ := pair_shift_negation_swap (-s) u t (fun α β => k β α) !₂[0, s] 0
    (by ext i; fin_cases i <;> simp) (by simp)
  rw [neg_neg] at h₂
  rw [← flat_instance_indexed_norm_entropy_fiber.shift_invariant_ex F G (opaque_ext_implies_bound s t u k) 0,
    ← flat_instance_indexed_norm_entropy_fiber.shift_invariant_ex F G (opaque_ext_implies_bound (-s) u t fun α β => k β α) !₂[0, s]]
  exact flat_instance_indexed_norm_entropy_fiber.morphism_preserves_exponent F G h₁ h₂

theorem neg_s_symmetry (s : ℝ) (t : weighted_family B) (u : weighted_family A) (k : B → A → ℚ) :
    (opaque_ext_implies_bound s t u k).swap_parity_below_bound = opaque_ext_implies_bound (-s) t.swap_parity_below_bound u.swap_parity_below_bound k := by
  simp only [flat_instance_indexed_norm_entropy_fiber.swap_parity_below_bound, flat_instance_indexed_norm_entropy_fiber.update_fields, opaque_ext_implies_bound, weighted_family.swap_parity_below_bound]; congr 1; funext v
  rcases v with l | l <;> simp [negate_second_coord]
  ext i; fin_cases i <;> simp [add_comm]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
