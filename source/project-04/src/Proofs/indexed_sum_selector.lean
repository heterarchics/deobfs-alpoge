module

public import Proofs.kernel_product_embedding
public import Proofs.tensor_norm_entailment

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.flat_instance_coproduct_construction
variable {A ι ρ : Type} [Fintype A] [Fintype ι] [Fintype ρ]

open Classical in
@[reducible] def indexed_sum_structure_construction (a : ι → weighted_family A) : weighted_labeling_data where
  L := Σ i, (a i).L
  X p := Option ((a p.1).X p.2)
  d p := (a p.1).d p.2
  wt p o := o.elim 0 ((a p.1).wt p.2)
  blank _ := none
  wt_blank_zero _ := rfl

@[reducible] def weighted_family_from_matrix_and_coefficients (a : ι → weighted_family A) (v : Matrix ρ ι ℚ) : cost_structure (indexed_sum_structure_construction a) (ρ × A) where
  O := ι
  Z := Unit
  T i _ k x := v k.1 i * flat_instance_indexed_norm_entropy_fiber.conditional_sum_over_fiber (X := fun i => (a i).X) i ((a i).T k.2) x
  w i := (a i).kronecker_delta_index

def constant_family_from_real_constant (ρ A : Type) [Fintype A] (c : ℝ) : ρ → weighted_family A := fun _ => (weighted_family.delta_family A).up c

open Classical in
def selector_function (c : ℝ) (k : ρ × A) : ∀ l, (weighted_family.component_eval_map (constant_family_from_real_constant ρ A c)).X l :=
  Option.rec k.1 fun p => if p.1 = k.1 then some k.2 else none

theorem selector_injective (c : ℝ) : Function.Injective (selector_function (ρ := ρ) (A := A) c) := by
  classical
  rintro ⟨r, ω⟩ ⟨r', ω'⟩ e
  obtain rfl : r = r' := congrFun e none
  have key : ∀ ω : A, selector_function c (r, ω) (some ⟨r, ()⟩) = some ω := fun _ => ite_eq_left rfl
  rw [Option.some_injective _ ((key ω).symm.trans ((congrFun e _).trans (key ω')))]

theorem transform_at_selector_equals_one (c : ℝ) (k : ρ × A) : (weighted_family.component_eval_map (constant_family_from_real_constant ρ A c)).T k (selector_function c k) = 1 := by
  refine (ite_eq_left rfl).trans ((eval_composition_law (X := fun r => (constant_family_from_real_constant ρ A c r).X) (x := fun _ => k.2)
    (fun j _ hj => ite_eq_right hj) fun _ => ite_eq_left rfl).trans (ite_eq_left rfl))

theorem transform_nonzero_unique {c : ℝ} {k : ρ × A} {z} (h : (weighted_family.component_eval_map (constant_family_from_real_constant ρ A c)).T k z ≠ 0) : z = selector_function c k := by
  classical
  obtain ⟨h1, h2⟩ := ite_ne_right_iff.1 h
  obtain ⟨h3, x, hx, h4⟩ := nonzero_embedding_characterization h2
  have h5 : x () = k.2 := (ite_ne_right_iff.1 h4).1
  funext l
  rcases l with _ | ⟨r, l⟩
  · exact h1
  · by_cases hr : r = k.1
    · subst hr
      exact (hx l).trans ((congrArg some h5).trans (ite_eq_left rfl).symm)
    · exact (h3 r l hr).trans (ite_eq_right hr).symm

variable (s c : ℝ) (a : ι → weighted_family A) (v : Matrix ρ ι ℚ)

def combined_selector_extension (i : ι) (k : ρ × A) (x : ∀ l, (indexed_sum_structure_construction a).X l) : ∀ l, (onepoint_action s (constant_family_from_real_constant ρ A c) a v).X l :=
  Sum.rec (selector_function c k) (Option.rec i x)

theorem T_decomposition_inl_inr (i k x) : (onepoint_action s (constant_family_from_real_constant ρ A c) a v).T (combined_selector_extension s c a v i k x) = (weighted_family_from_matrix_and_coefficients a v).T i () k x := by
  classical
  refine (sum_eq_single k (fun β _ hβ => sum_eq_zero fun α _ => ?_) (by simp)).trans ?_
  · refine mul_eq_zero_of_left (mul_eq_zero_of_right _ (not_not.1 fun h => hβ ?_)) _
    exact (selector_injective c (transform_nonzero_unique h)).symm
  · refine (sum_eq_single (i, k.2) (fun α _ hα => ?_) (by simp)).trans ?_
    · by_cases h1 : k.2 = α.2
      · exact mul_eq_zero_of_right _ (ite_eq_right fun h2 : i = α.1 => hα (Prod.ext h2.symm h1.symm))
      · exact mul_eq_zero_of_left (mul_eq_zero_of_left (ite_eq_right h1) _) _
    · exact congrArg₂ (· * ·) ((congrArg₂ (· * ·) (ite_eq_left rfl) (transform_at_selector_equals_one c k)).trans (mul_one _))
        (ite_eq_left rfl)

theorem T_nonzero_surjective (z) (h : (onepoint_action s (constant_family_from_real_constant ρ A c) a v).T z ≠ 0) : ∃ i k x, z = combined_selector_extension s c a v i k x := by
  obtain ⟨β, -, h1⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨α, -, h2⟩ := exists_ne_zero_of_sum_ne_zero h1
  have h3 := transform_nonzero_unique (right_ne_zero_of_mul (left_ne_zero_of_mul h2))
  refine ⟨z (.inr none), β, fun p => z (.inr (some p)), funext ?_⟩
  rintro (l | _ | p)
  exacts [congrFun h3 l, rfl, rfl]

theorem v_function_formula (i k x) : (onepoint_action s (constant_family_from_real_constant ρ A c) a v).step_integral (combined_selector_extension s c a v i k x) =
    c + ((a i).kronecker_delta_index + ∑ l, (indexed_sum_structure_construction a).wt l (x l)) - s * Real.log (Fintype.card A) := by
  have h1 : ∑ l, (weighted_family.component_eval_map (constant_family_from_real_constant ρ A c)).wt l (selector_function c k l) = c := by
    refine (Fintype.sum_option _).trans
      ((congrArg₂ (· + ·) (zero_add c) (sum_eq_zero fun p _ => ?_)).trans (add_zero c))
    change Option.elim (selector_function c k (some p)) 0 (fun _ => (0 : ℝ)) = 0
    cases selector_function c k (some p) <;> rfl
  have h2 : ∑ l, (weighted_family.component_eval_map a).wt l (Option.rec (motive := (weighted_family.component_eval_map a).X) i x l) =
      (a i).kronecker_delta_index + ∑ l, (indexed_sum_structure_construction a).wt l (x l) := Fintype.sum_option _
  refine (congrArg₂ (· + ·) ((Fintype.sum_sum_type _).trans (congrArg₂ (· + ·) h1 h2)) rfl).trans ?_
  change _ + (0 + 0 + -(s * Real.log (Fintype.card A))) = _
  ring

theorem ex_function_factorization (F : Flat) {c G : ℝ} (hc : c = 0) (hG : 0 < G) : (onepoint_action s (constant_family_from_real_constant ρ A c) a v).ex F G =
    Real.exp (-(s * Real.log (Fintype.card A)) / G) * (weighted_family_from_matrix_and_coefficients a v).ex F s s G := by
  let b := ((weighted_family_from_matrix_and_coefficients a v).flat_instance_construction s s).up (-(s * Real.log (Fintype.card A)))
  have key : b.structure_dominance_transitive_closure (onepoint_action s (constant_family_from_real_constant ρ A c) a v) ∧ (onepoint_action s (constant_family_from_real_constant ρ A c) a v).structure_dominance_transitive_closure b := by
    refine local_bijection_implies_symmetric_relation (fun x => combined_selector_extension s c a v (x .o) (x .t) fun l => x (.fiber_product_construction l)) ?_ (fun x x' e => ?_)
      (fun x => (T_decomposition_inl_inr s c a v _ _ _).symm) (fun z hz => ?_) fun x _ => ?_
    · rintro (l | _ | p) x₁ x₂ e
      · have : x₁ .t = x₂ .t := e .t (by rcases l with _ | p <;> exact (zero_add _).symm)
        exact congrFun (congrArg (selector_function c) this) l
      exacts [e .o rfl, e (.fiber_product_construction p) rfl]
    · funext l
      rcases l with _ | _ | _ | p
      exacts [congrFun e (.inr none), rfl, selector_injective c (funext fun l => congrFun e (.inl l)),
        congrFun e (.inr (some p))]
    · obtain ⟨i, k, x, rfl⟩ := T_nonzero_surjective s c a v z hz
      exact ⟨augmented_label.augmented_label_family_mkv i () k x, rfl⟩
    · obtain ⟨i, _, k, x, rfl⟩ := augmented_label.augmented_label_family_surjective x
      refine Eq.trans ?_ (v_function_formula s c a v i k x).symm
      have := (weighted_family_from_matrix_and_coefficients a v).cost_evaluation_formula s s i () k x
      simp only [flat_instance_indexed_norm_entropy_fiber.step_integral, add_zero] at this
      refine (congrArg₂ (· + ·) this rfl).trans ?_
      change _ + (0 + -(s * Real.log (Fintype.card A))) = _
      rw [hc]
      ring
  exact (le_antisymm (key.2.ex_upper_bound_probabilistic_independence_bounds_2 F hG) (key.1.ex_upper_bound_probabilistic_independence_bounds_2 F hG)).trans (flat_instance_indexed_norm_entropy_fiber.ex_shift_by_up F _ _)

@[reducible] def coproduct_structure_def : cost_structure (indexed_sum_structure_construction a) (ρ × A) where
  O := ι ⊕ ρ × A
  Z := Unit
  T := Sum.elim (weighted_family_from_matrix_and_coefficients a v).T (cost_structure.int_valuation (indexed_sum_structure_construction a) (ρ × A)).T
  w := Sum.elim (weighted_family_from_matrix_and_coefficients a v).w fun _ => 0

theorem coproduct_satisfies_property : (cost_structure.int_valuation (indexed_sum_structure_construction a) (ρ × A)).approximation_data_structure_inner_product_convergence (coproduct_structure_def a v) :=
  .approx_intro .inr id (fun _ _ => rfl) fun _ => le_rfl

theorem coproduct_inl_restriction : (coproduct_structure_def a v).sub_2 .inl = weighted_family_from_matrix_and_coefficients a v := rfl

def extended_index_map (ρ : Type) (a : ι → weighted_family A) : ι ⊕ ρ → weighted_family A := Sum.elim a (constant_family_from_real_constant ρ A 0)

open Classical in
def lifted_configuration (o : ι ⊕ ρ × A) (x : ∀ l, (indexed_sum_structure_construction a).X l) : ∀ l, (indexed_sum_structure_construction (extended_index_map ρ a)).X l
  | ⟨.inl i, l⟩ => x ⟨i, l⟩
  | ⟨.inr r, _⟩ => o.elim (fun _ => none) fun k => if r = k.1 then some k.2 else none

theorem inl_preservation (i : ι) (T : (∀ l, (a i).X l) → ℚ) (x) :
    flat_instance_indexed_norm_entropy_fiber.conditional_sum_over_fiber (X := fun i => (a i).X) i T x =
      flat_instance_indexed_norm_entropy_fiber.conditional_sum_over_fiber (X := fun j => (extended_index_map ρ a j).X) (.inl i) T (lifted_configuration a (.inl i) x) := by
  by_cases h : (∀ j l, j ≠ i → x ⟨j, l⟩ = none) ∧ ∃ y : ∀ l, (a i).X l, ∀ l, x ⟨i, l⟩ = some (y l)
  · obtain ⟨h1, y, hy⟩ := h
    refine (eval_composition_law h1 hy).trans (eval_composition_law (X := fun j => (extended_index_map ρ a j).X) (i := .inl i) (x := y)
      (z := lifted_configuration a (.inl i) x) ?_ hy).symm
    rintro (j | r) l hj
    exacts [h1 j l fun e => hj (congrArg _ e), rfl]
  · refine Eq.trans (b := 0) (not_not.1 fun h' => h ?_) (Eq.symm (not_not.1 fun h' => h ?_))
    · obtain ⟨h1, y, hy, -⟩ := nonzero_embedding_characterization h'
      exact ⟨h1, y, hy⟩
    · obtain ⟨h1, y, hy, -⟩ := nonzero_embedding_characterization h'
      exact ⟨fun j l hj => h1 (.inl j) l fun e => hj (Sum.inl_injective e), y, hy⟩

open Classical in
theorem inr_evaluation (k : ρ × A) (ω : A) (x) :
    flat_instance_indexed_norm_entropy_fiber.conditional_sum_over_fiber (X := fun j => (extended_index_map ρ a j).X) (.inr k.1) ((weighted_family.delta_family A).T ω) (lifted_configuration a (.inr k) x) =
      if k.2 = ω ∧ x = (indexed_sum_structure_construction a).blank then 1 else 0 := by
  by_cases hx : x = (indexed_sum_structure_construction a).blank
  · refine (eval_composition_law (X := fun j => (extended_index_map ρ a j).X) (i := .inr k.1) (x := fun _ => k.2) ?_
      fun _ => ite_eq_left rfl).trans (ite_congr (propext (and_iff_left hx).symm) (fun _ => rfl) fun _ => rfl)
    rintro (j | r) l hj
    exacts [congrFun hx ⟨j, l⟩, ite_eq_right fun e => hj (congrArg _ e)]
  · refine Eq.trans (not_not.1 fun h' => hx (funext fun p => ?_)) (ite_eq_right fun e => hx e.2).symm
    exact (nonzero_embedding_characterization h').1 (.inl p.1) p.2 Sum.inl_ne_inr

theorem weight_sum_invariance_flat_instance_coproduct_construction_2 (o : ι ⊕ ρ × A) (x) :
    ∑ l, (indexed_sum_structure_construction (extended_index_map ρ a)).wt l (lifted_configuration a o x l) = ∑ l, (indexed_sum_structure_construction a).wt l (x l) := by
  rw [Fintype.sum_sigma, Fintype.sum_sigma, Fintype.sum_sum_type]
  refine add_eq_left.2 (sum_eq_zero fun r _ => sum_eq_zero fun l _ => ?_)
  change Option.elim (lifted_configuration a o x ⟨.inr r, l⟩) 0 (fun _ => (0 : ℝ)) = 0
  cases lifted_configuration a o x ⟨.inr r, l⟩ <;> rfl

theorem property_flat_instance_coproduct_construction [DecidableEq ρ] (h : ℝ) :
    ((coproduct_structure_def a v).flat_instance_construction h s).structure_dominance_transitive_closure ((weighted_family_from_matrix_and_coefficients (extended_index_map ρ a) (Matrix.fromCols v 1)).flat_instance_construction h s) := by
  classical
  refine witness_criterion (fun x => augmented_label.augmented_label_family_mkv (Sum.map id Prod.fst (x .o)) () (x .t) (lifted_configuration a (x .o) fun l => x (.fiber_product_construction l)))
    ?_ (fun x => ?_) fun x _ => ?_
  · rintro (_ | _ | _ | ⟨i | r, l⟩) x₁ x₂ e
    exacts [congrArg (Sum.map id Prod.fst) (e .o rfl), rfl, e .t rfl, e (.fiber_product_construction ⟨i, l⟩) rfl,
      congrArg (fun o => lifted_configuration a o (fun l => x₁ (.fiber_product_construction l)) ⟨.inr r, l⟩) (e .o rfl)]
  · obtain ⟨o, _, k, x, rfl⟩ := augmented_label.augmented_label_family_surjective x
    rcases o with i | k'
    · exact congrArg (v k.1 i * ·) (inl_preservation a i _ x)
    · refine Eq.trans ?_ (congrArg ((1 : Matrix ρ ρ ℚ) k.1 k'.1 * ·) (inr_evaluation a k' k.2 x).symm)
      change (cost_structure.int_valuation (indexed_sum_structure_construction a) (ρ × A)).T k' () k x = _
      simp only [Matrix.one_apply, Prod.ext_iff, ite_mul, one_mul, zero_mul, eq_comm (a := k.1), and_assoc, ite_and]
  · obtain ⟨o, _, k, x, rfl⟩ := augmented_label.augmented_label_family_surjective x
    refine (cost_structure.cost_evaluation_formula _ _ _ _ _ _ _).trans_le (le_of_le_of_eq ?_ (cost_structure.cost_evaluation_formula _ _ _ _ _ _ _).symm)
    refine add_le_add ?_ (weight_sum_invariance_flat_instance_coproduct_construction_2 a o x).ge
    rcases o with i | k'
    exacts [le_rfl, (add_zero (0 : ℝ)).ge]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.flat_instance_coproduct_construction
