module

public import Proofs.shift_invariant_functional

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
open Flat (eval_subst_valuation)
variable {A B C M Q ι ι' P : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype M] [Fintype Q] [DecidableEq Q]
  [Fintype ι] [Fintype ι'] [Fintype P] (F : Flat) {G R : ℝ}

theorem flat_instance_indexed_norm_entropy_fiber.extension_entropy_bound (a : flat_instance_indexed_norm_entropy_fiber) (v₀ : a.V) (c : a.X v₀ → M) (q : Q → grid_pair) (hR : 0 ≤ R)
    (hq : ∀ p, dist (q p) (a.y v₀) ≤ R) (hG : 0 < G) :
    (a.flat_glue_vertex v₀ c q).ex F G ≤ a.ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card M) / G) := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨m₀⟩⟩
  · rw [flat_instance_indexed_norm_entropy_fiber.ex_zero_when_T_zero F G (funext fun z => hM.elim (c (z (Sum.inl v₀))))]
    exact mul_nonneg (flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_2 F G a) (Real.exp_pos _).le
  have h := flat_instance_indexed_norm_entropy_fiber.fiber_entropy_upper_bound F a {v₀} (Function.update (β := fun v => a.X v → M) (fun _ _ => m₀) v₀ c)
    (fun x _ u hu v ratio_le_sum_cross => by rw [mem_singleton.1 hu, mem_singleton.1 ratio_le_sum_cross]) (mem_singleton_self v₀) q hG
  rw [Function.update_self] at h
  have h₁ : eval_subst_valuation (Sum.elim (fun v : ({v₀} : Finset a.V) => a.y v) q) ≤ Real.pi * R := by
    refine (length_perturbation_bound _ (fun _ => a.y v₀) hR ?_).trans_eq (by rw [length_constant_map_zero, zero_add])
    rintro (⟨v, ratio_le_sum_cross⟩ | p)
    · simpa [mem_singleton.1 ratio_le_sum_cross] using hR
    · exact hq p
  have h₂ := nonneg_indexed_norm_entropy_fiber_2 fun v : ({v₀} : Finset a.V) => a.y v
  have h₃ := flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_2 F G a
  have h₄ := Real.log_natCast_nonneg (Fintype.card M)
  refine h.trans ?_
  gcongr
  linarith

def weighted_family.approximation_step_frobenius_approximation_convergence (e : weighted_family A) (π : C → A) (c : C → M) (q : Q → grid_pair) : weighted_family C where
  L := e.L ⊕ Q
  X := Sum.rec e.X fun _ => M
  mul_fintype := Sum.rec e.mul_fintype fun _ => inferInstance
  T γ z := chi_extended (∀ p, z (.inr p) = c γ) * e.T (π γ) fun l => z (.inl l)
  d := Sum.elim e.d q
  wt := Sum.rec e.wt fun _ _ => 0
  kronecker_delta_index := e.kronecker_delta_index

omit [Fintype A] [Fintype C] in
theorem weighted_family.extension_projection_eq (e : weighted_family A) (π : C → A) (c : C → M) (q : Q → grid_pair) (z) :
    (e.approximation_step_frobenius_approximation_convergence π c q).step_integral z = e.step_integral fun l => z (.inl l) := by
  refine congrArg (· + e.kronecker_delta_index) ((Fintype.sum_sum_type fun l => (e.approximation_step_frobenius_approximation_convergence π c q).wt l (z l)).trans ?_)
  exact (congrArg _ sum_const_zero).trans (add_zero _)

theorem flat_instance_indexed_norm_entropy_fiber.extend_eval (a : flat_instance_indexed_norm_entropy_fiber) (v₀ : a.V) (c : a.X v₀ → M) (q : Q → grid_pair) (z) :
    (a.flat_glue_vertex v₀ c q).step_integral z = a.step_integral fun v => z (.inl v) := by
  refine congrArg (· + a.kronecker_delta_index) ((Fintype.sum_sum_type fun l => (a.flat_glue_vertex v₀ c q).wt l (z l)).trans ?_)
  exact (congrArg _ sum_const_zero).trans (add_zero _)

omit [Fintype A] in
private theorem fiber_integral_domination_property (s : ℝ) (t : weighted_family B) (e : weighted_family A) (π : C → A) (c : C → M) (q : Q → grid_pair) {q₀ : Q}
    (h₀ : q q₀ = 0) (k : B → C → ℚ) : (growth_estimate s t (e.approximation_step_frobenius_approximation_convergence π c q) k).structure_dominance_transitive_closure
      ((growth_estimate s t (e.approximation_step_frobenius_approximation_convergence π c fun _ : Unit => 0) k).flat_glue_vertex (M := M) (.inr (.inr ())) (fun x => x) q) := by
  refine flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.entailment_intro (Sum.elim (Sum.map id (Sum.map id fun _ => q₀)) fun p => .inr (.inr p)) ?_ (fun _ _ => 1)
    (fun | .inl (.inl _) => id | .inl (.inr (.inl _)) => id | .inl (.inr (.inr _)) => id | .inr _ => id)
    (fun z => ?_) fun z _ => ?_
  · rintro ((l | l | l) | p)
    exacts [rfl, rfl, h₀.symm, rfl]
  · rw [prod_const_one, one_mul]
    refine Eq.symm ((prop_indicator_mul_c _).trans ((mul_sum ..).trans (sum_congr rfl fun β _ => (mul_sum ..).trans
      (sum_congr rfl fun γ _ => (mul_left_comm ..).trans (congrArg _ ((mul_assoc ..).symm.trans ?_))))))
    refine congrArg (· * _) ((prop_indicator_and_mul _ _).symm.trans (congrArg chi_extended (propext ?_)))
    exact ⟨fun h p => (h.1 p).trans (h.2 ()), fun h => ⟨fun p => (h p).trans (h q₀).symm, fun _ => h q₀⟩⟩
  · refine ((sum_selection_value ..).trans (Eq.symm ((flat_instance_indexed_norm_entropy_fiber.extend_eval ..).trans ((sum_selection_value ..).trans ?_)))).le
    exact congrArg₂ (· + ·) rfl ((weighted_family.extension_projection_eq ..).trans (weighted_family.extension_projection_eq e π c q fun l => z (.inr l)).symm)

omit [Fintype A] in
theorem extension_entropy_bound_with_query (s : ℝ) (t : weighted_family B) (e : weighted_family A) (π : C → A) (c : C → M) (q : Q → grid_pair) {q₀ : Q} (h₀ : q q₀ = 0)
    (k : B → C → ℚ) (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R) (hG : 0 < G) : (growth_estimate s t (e.approximation_step_frobenius_approximation_convergence π c q) k).ex F G ≤
      (growth_estimate s t (e.approximation_step_frobenius_approximation_convergence π c fun _ : Unit => 0) k).ex F G *
        Real.exp (Real.pi * R * Real.log (Fintype.card M) / G) :=
  ((fiber_integral_domination_property s t e π c q h₀ k).ex_upper_bound_probabilistic_independence_bounds_2 F hG).trans
    (flat_instance_indexed_norm_entropy_fiber.extension_entropy_bound F (M := M) (growth_estimate s t (e.approximation_step_frobenius_approximation_convergence π c fun _ : Unit => 0) k) (.inr (.inr ())) (fun x => x) q hR
      (fun p => (dist_zero_right _).trans_le (hq p)) hG)

omit [Fintype A] in
open Classical in
theorem weighted_family.indexed_family_loc_extension (a : ι → weighted_family A) (f : P → ι) :
    (main_existence_theorem_homogeneous_approximation_4 fun p => a (f p)).Loc ((main_existence_theorem_homogeneous_approximation_4 a).approximation_step_frobenius_approximation_convergence (Prod.map f id) Prod.fst (main_existence_theorem_homogeneous_approximation_4 a).d) := by
  let n (p : P) (y : ∀ l, (a (f p)).X l) : ∀ l, ((main_existence_theorem_homogeneous_approximation_4 a).approximation_step_frobenius_approximation_convergence (Prod.map f id) Prod.fst (main_existence_theorem_homogeneous_approximation_4 a).d).X l :=
    Sum.rec (pair_shift a (f p) y) fun _ => p
  let φ (x : ∀ l, ((main_existence_theorem_homogeneous_approximation_4 a).approximation_step_frobenius_approximation_convergence (Prod.map f id) Prod.fst (main_existence_theorem_homogeneous_approximation_4 a).d).X l) : ∀ o, (main_existence_theorem_homogeneous_approximation_4 fun p => a (f p)).X o :=
    Option.rec (x (.inr none)) fun q =>
      if x (.inr (some ⟨f q.1, q.2⟩)) = q.1 then x (.inl (some ⟨f q.1, q.2⟩)) else none
  have hφ (p y) : φ (n p y) = pair_shift (fun p => a (f p)) p y := (sigma_map_eq_iff _).2
    ⟨rfl, fun j l hj => ite_eq_right hj.symm, fun l => (ite_eq_left rfl).trans (update_family_at_index_tensor_product_filtration y l)⟩
  refine Loc.matrix_property_by_entrywise_induction (fun ω => n ω.1) (fun ω => (a (f ω.1)).T ω.2) (fun ω x => ?_)
    (conjunctive_kernel_mem (main_existence_theorem_homogeneous_approximation_4 fun p => a (f p)).d (fun o x x' => x o = φ x' o) (fun o _ _ x x' h h' => ?_)
      fun _ _ => funext_iff) (fun ω x => by simp only [hφ, pi_T_expand_sigma]) fun ω x y _ h => ?_
  · refine (congrArg _ (pi_T_expand_sigma ..)).trans ((mul_sum ..).trans (sum_congr rfl fun y _ => (mul_assoc ..).symm.trans ?_))
    refine congrArg (· * _) ((prop_indicator_and_mul _ _).symm.trans (congrArg chi_extended (propext ⟨fun h => funext ?_, ?_⟩)))
    · rintro (l | l)
      exacts [congrFun h.2 l, h.1 l]
    · rintro rfl
      exact ⟨fun _ => rfl, rfl⟩
  · have e : φ x o = φ x' o := by
      rcases o with _ | q
      · exact h' (.inr none) rfl
      · exact congrArg₂ (fun (p : P) (c : Option _) => if p = q.1 then c else none)
          (h' (.inr (some ⟨f q.1, q.2⟩)) rfl) (h' (.inl (some ⟨f q.1, q.2⟩)) rfl)
    simp only [e, h o rfl]
  · obtain rfl := (prop_indicator_ne_zero_iff.1 h).trans (hφ _ _)
    exact ((sigma_map_val_preserved (a := fun p => a (f p)) y).trans ((extension_projection_eq ..).trans (sigma_map_val_preserved y)).symm).le

omit [Fintype B] in
theorem weighted_family.weighted_sum_loc_preserved (a : ι → weighted_family A) (f : P → ι) (c : P → ℚ) (k : B → ι × A → ℚ) :
    (((main_existence_theorem_homogeneous_approximation_4 a).approximation_step_frobenius_approximation_convergence (Prod.map f id) Prod.fst fun _ : Unit => 0).linear_map_preserves_reduction fun β α => c α.1 * k β (Prod.map f id α)).Loc
      ((main_existence_theorem_homogeneous_approximation_4 a).linear_map_preserves_reduction k) := by
  refine Loc.Loc_criterion_via_factorization (fun x l => x (.inl l)) (fun l _ _ h => h (.inl l) rfl)
    (fun x => c (x (.inr ())) * chi_extended (x (.inl none) = f (x (.inr ()))))
    (kernel_well_defined_on_fiber.mem_2 (z := 0) fun _ _ _ _ h _ => by rw [h (.inr ()) rfl, h (.inl none) rfl]) (fun β x => ?_)
    fun _ x _ => (extension_projection_eq (main_existence_theorem_homogeneous_approximation_4 a) (Prod.map f id) Prod.fst (fun _ : Unit => 0) x).le
  refine Eq.trans ?_ (congrArg _ (pi_T_sum_fiberwise a (k β) _).symm)
  refine (Fintype.sum_prod_type _).trans ((Fintype.sum_eq_single (α := P) (x (.inr ())) fun p hp => ?_).trans ?_)
  · exact sum_eq_zero fun ω _ => mul_eq_zero_of_right _ (mul_eq_zero_of_left (prop_indicator_false fun h => hp (h ()).symm) _)
  refine (sum_congr rfl fun ω _ => ?_).trans (mul_sum ..).symm
  refine (congrArg _ ((congrArg (· * _) (prop_indicator_true fun _ => rfl)).trans (one_mul _))).trans ?_
  by_cases h : x (.inl none) = f (x (.inr ()))
  · rw [prop_indicator_true h, mul_one, mul_assoc, h]
    rfl
  · rw [prop_indicator_false h, mul_zero, zero_mul]
    exact mul_eq_zero_of_right _ (pi_T_zero_outside_support h)

theorem reindexed_family_entropy_bound (s : ℝ) (t : weighted_family B) (a : ι → weighted_family A) (f : P → ι) (c : P → ℚ) (k : B → ι × A → ℚ) (hR : 0 ≤ R)
    (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : 0 < G) :
    (growth_estimate s t (weighted_family.main_existence_theorem_homogeneous_approximation_4 fun p => a (f p)) fun β α => c α.1 * k β (Prod.map f id α)).ex F G ≤
      (growth_estimate s t (weighted_family.main_existence_theorem_homogeneous_approximation_4 a) k).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card P) / G) := by
  refine ((preserved_under_loc (weighted_family.Loc.Le_refl t) (weighted_family.indexed_family_loc_extension a f) _).mapped_sub.ex_upper_bound_probabilistic_independence_bounds_2 F hG).trans
    ((extension_entropy_bound_with_query F s t _ _ _ (weighted_family.main_existence_theorem_homogeneous_approximation_4 a).d (q₀ := none) rfl _ hR ?_ hG).trans (mul_le_mul_of_nonneg_right
      ((via_loc_of t (weighted_family.weighted_sum_loc_preserved a f c k)).mapped_sub.ex_upper_bound_probabilistic_independence_bounds_2 F hG) (Real.exp_pos _).le))
  rintro (_ | ⟨i, l⟩)
  · exact norm_zero.trans_le hR
  · exact ha i l

theorem matrix_combination_entropy_bound (s : ℝ) (t : weighted_family B) (a : ι → weighted_family A) (a' : ι' → weighted_family A) (q : ι → ι' → ℚ)
    (h : ∀ i i', q i i' ≠ 0 → (a' i').structure_dominance_transitive_closure (a i)) (k : B → ι × A → ℚ) (hR : 0 ≤ R) (ha : ∀ i l, ‖(a i).d l‖ ≤ R)
    (hG : 0 < G) : (growth_estimate s t (weighted_family.main_existence_theorem_homogeneous_approximation_4 a') fun β α => ∑ i, k β (i, α.2) * q i α.1).ex F G ≤
      (growth_estimate s t (weighted_family.main_existence_theorem_homogeneous_approximation_4 a) k).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card (ι × ι')) / G) := by
  classical
  let P := {p : ι × ι' // q p.1 p.2 ≠ 0}
  let k' : B → P × A → ℚ := fun β α => q α.1.1.1 α.1.1.2 * k β (α.1.1.1, α.2)
  have e : (growth_estimate s t (weighted_family.main_existence_theorem_homogeneous_approximation_4 a') fun β α => ∑ i, k β (i, α.2) * q i α.1) =
      growth_estimate s t ((weighted_family.main_existence_theorem_homogeneous_approximation_4 a').reindex_T (Prod.map (fun p : P => p.1.2) id)) k' := by
    refine (invariant_under_pullback s t (weighted_family.main_existence_theorem_homogeneous_approximation_4 a') id _ fun f => sum_congr rfl fun β _ => ?_).symm
    have hP (g : ι × ι' → ℚ) : ∑ p : P, q p.1.1 p.1.2 * g p.1 = ∑ p : ι × ι', q p.1 p.2 * g p := by
      rw [← sum_subtype (univ.filter fun p : ι × ι' => q p.1 p.2 ≠ 0) (by simp) fun p => q p.1 p.2 * g p]
      exact sum_filter_of_ne fun _ _ => left_ne_zero_of_mul
    calc _ = ∑ p : P, q p.1.1 p.1.2 * ∑ ω, k β (p.1.1, ω) * f β (p.1.2, ω) := by
          simp only [Fintype.sum_prod_type, mul_sum, k', mul_assoc, Prod.map, id]
      _ = _ := by
          rw [hP fun p => ∑ ω, k β (p.1, ω) * f β (p.2, ω), Fintype.sum_prod_type_right, Fintype.sum_prod_type]
          refine sum_congr rfl fun i' _ => ?_
          simp only [mul_sum, sum_mul]
          exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
  have h₁ := (preserved_under_loc (s := s) (weighted_family.Loc.Le_refl t) (weighted_family.loc_map_reindex a' fun p : P => p.1.2) k').mapped_sub
  have h₂ := preserved_under_inputs (s := s) (Relation.ReflTransGen.refl (a := t)) (weighted_family.of_pointwise_tensor_product_filtration_3 fun p : P => h _ _ p.2) k'
  have h₃ := reindexed_family_entropy_bound F s t a (fun p : P => p.1.1) (fun p => q p.1.1 p.1.2) k hR ha hG
  have h₄ : Real.log (Fintype.card P) ≤ Real.log (Fintype.card (ι × ι')) := by
    rcases (Fintype.card P).eq_zero_or_pos with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact Real.log_natCast_nonneg _
    · exact Real.log_le_log (Nat.cast_pos.2 h0) (Nat.cast_le.2 (Fintype.card_subtype_le _))
  have h₅ := flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_2 F G (growth_estimate s t (weighted_family.main_existence_theorem_homogeneous_approximation_4 a) k)
  rw [e]
  refine ((h₁.trans h₂).ex_upper_bound_probabilistic_independence_bounds_2 F hG).trans (h₃.trans ?_)
  gcongr

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
