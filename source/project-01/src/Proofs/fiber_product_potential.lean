module

public import Proofs.locus_pair_product_construction
public import Proofs.filtered_object_coproduct

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.fiber_product_tensor_decomposition
open weighted_family
open Flat (eval_subst_valuation)
variable {A B M ι κ : Type} [Fintype M] [Fintype ι] [Fintype κ] (F : Flat) {s G R : ℝ}

theorem exponent_bound_with_expansion (a : flat_instance_indexed_norm_entropy_fiber) (v₀ : a.V) (c : a.X v₀ → M) [Nonempty M] (Y : M → flat_instance_indexed_norm_entropy_fiber) (hY : ∀ m, (Y m).T ≠ 0)
    (hR : 0 ≤ R) (hq : ∀ m v, dist ((Y m).y v) (a.y v₀) ≤ R) (hG : 0 < G) : (a.extend_by_choice v₀ c Y).ex F G ≤
      (a.add_vertex_weight v₀ fun x => (Y (c x)).flat_energy F).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card M) / G) := by
  classical
  have h := flat_instance_indexed_norm_entropy_fiber.substitution_entropy_lower_bound F a {v₀} (Function.update (β := fun v => a.X v → M) (fun _ _ => Classical.arbitrary M) v₀ c)
    (fun x _ u hu v ratio_le_sum_cross => by rw [mem_singleton.1 hu, mem_singleton.1 ratio_le_sum_cross]) (mem_singleton_self v₀) Y hY hG
  rw [Function.update_self] at h
  have h₁ : eval_subst_valuation (Sum.elim (fun v : ({v₀} : Finset a.V) => a.y v) fun p : Σ m, (Y m).V => (Y p.1).y p.2) ≤
      Real.pi * R := by
    refine (length_perturbation_bound _ (fun _ => a.y v₀) hR ?_).trans_eq (by rw [length_constant_map_zero, zero_add])
    rintro (⟨v, ratio_le_sum_cross⟩ | p)
    · simpa [mem_singleton.1 ratio_le_sum_cross] using hR
    · exact hq p.1 p.2
  have h₂ := nonneg_indexed_norm_entropy_fiber_2 fun v : ({v₀} : Finset a.V) => a.y v
  have h₃ := flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_2 F G (a.add_vertex_weight v₀ fun x => (Y (c x)).flat_energy F)
  have h₄ := Real.log_natCast_nonneg (Fintype.card M)
  refine h.trans ?_
  gcongr
  linarith

open Classical in
def fiber_product_construction (Y : M → flat_instance_indexed_norm_entropy_fiber) : weighted_family M where
  L := Σ m, (Y m).V
  X p := Option ((Y p.1).X p.2)
  T m := flat_instance_indexed_norm_entropy_fiber.conditional_sum_over_fiber (X := fun m => (Y m).X) m (Y m).T
  d p := (Y p.1).y p.2
  wt p o := o.elim 0 ((Y p.1).wt p.2)
  kronecker_delta_index := 0

def lift_edge_labeling (Y : M → flat_instance_indexed_norm_entropy_fiber) (m : M) (y : ∀ v, (Y m).X v) : ∀ p, (fiber_product_construction Y).X p :=
  fun p => pair_shift (fun m => unit_filter_object (Y m)) m y (some p)

theorem tree_weight_decomposition (Y : M → flat_instance_indexed_norm_entropy_fiber) (m : M) (z) : (fiber_product_construction Y).T m z = ∑ y, chi_extended (z = lift_edge_labeling Y m y) * (Y m).T y := by
  have h := pi_T_expand_sigma (fun m => unit_filter_object (Y m)) (m, ()) fun | none => m | some p => z p
  refine (Eq.symm (h.symm.trans (ite_eq_left rfl))).trans ?_
  refine sum_congr rfl fun y _ => congrArg (chi_extended · * _) (propext ⟨fun h => funext fun p => congrFun h (some p), ?_⟩)
  rintro rfl
  exact funext fun o => by cases o <;> rfl

theorem potential_shift_identity (Y : M → flat_instance_indexed_norm_entropy_fiber) (m : M) (y) : (Y m).kronecker_delta_index + (fiber_product_construction Y).step_integral (lift_edge_labeling Y m y) = (Y m).step_integral y := by
  refine Eq.trans ?_ (sigma_map_val_preserved (a := fun m => unit_filter_object (Y m)) y)
  refine (add_assoc ..).symm.trans (congrArg (· + (0 : ℝ)) (Eq.symm ?_))
  exact Fintype.sum_option fun o => (main_existence_theorem_homogeneous_approximation_4 fun m => unit_filter_object (Y m)).wt o (pair_shift _ m y o)

theorem eval_shift_additive (a : ι → weighted_family A) (g : ι → ℝ) (z) :
    (main_existence_theorem_homogeneous_approximation_4 fun i => (a i).up (g i)).step_integral z = (main_existence_theorem_homogeneous_approximation_4 a).step_integral z + g (z none) := by
  refine (add_zero _).trans ((Fintype.sum_option fun o => (main_existence_theorem_homogeneous_approximation_4 fun i => (a i).up (g i)).wt o (z o)).trans (Eq.symm ?_))
  refine (congrArg (· + g (z none)) ((add_zero _).trans (Fintype.sum_option fun o => (main_existence_theorem_homogeneous_approximation_4 a).wt o (z o)))).trans ?_
  exact add_right_comm ..

variable (a : ι → weighted_family A) (c : ι → M) (Y : M → flat_instance_indexed_norm_entropy_fiber)

def valuation_comap_exists_bound : weighted_family (ι × A) := ((main_existence_theorem_homogeneous_approximation_4 fun i => (a i).up (Y (c i)).kronecker_delta_index).mul (fiber_product_construction Y)).reindex_T fun ω => (ω, c ω.1)

theorem local_injectivity_of_combined (hc : ∀ i j, (Y (c j)).V → c j = c i → j = i) :
    (main_existence_theorem_homogeneous_approximation_4 fun i => coproduct_filter_object (a i) (Y (c i))).Loc (valuation_comap_exists_bound a c Y) := by
  refine locus_construction_inverse (e := valuation_comap_exists_bound a c Y)
    (fun i y => Sum.rec (pair_shift a i fun l => y (.inl l)) (lift_edge_labeling Y (c i) fun v => y (.inr v))) (fun ω x => ?_)
    (fun i y => ?_) (fun x => fun | none => x (.inl none) | some ⟨i, .inl l⟩ => x (.inl (some ⟨i, l⟩))
                                  | some ⟨i, .inr v⟩ => x (.inr ⟨c i, v⟩)) ?_
    fun i y => (sigma_map_eq_iff _).2 ⟨rfl, ?_, ?_⟩
  · refine (congrArg₂ (· * ·) (pi_T_expand_sigma a ω fun l => x (.inl l)) (tree_weight_decomposition Y (c ω.1) fun l => x (.inr l))).trans
      ((sum_split_sum_type_circuit_complexity_encoding_2 (X := (coproduct_filter_object (a ω.1) (Y (c ω.1))).X) _ _).symm.trans (sum_congr rfl fun y _ => ?_))
    refine (mul_mul_mul_comm ..).trans (congrArg (· * _) ((prop_indicator_and_mul ..).symm.trans (congrArg chi_extended (propext ?_))))
    refine ⟨fun h => funext ?_, ?_⟩
    · rintro (l | l)
      exacts [congrFun h.1 l, congrFun h.2 l]
    · rintro rfl
      exact ⟨rfl, rfl⟩
  · refine Eq.ge ((mul_expectation (main_existence_theorem_homogeneous_approximation_4 fun i => (a i).up (Y (c i)).kronecker_delta_index) (fiber_product_construction Y) _).trans ?_)
    refine (congrArg (· + _) (eval_shift_additive a (fun i => (Y (c i)).kronecker_delta_index) (pair_shift a i fun l => y (.inl l)))).trans ?_
    exact (add_assoc ..).trans ((congrArg₂ (· + ·) (sigma_map_val_preserved _) (potential_shift_identity ..)).trans (coproduct_evaluation_decomposition ..).symm)
  · rintro (_ | ⟨i, l | v⟩) x x' h
    exacts [h (.inl none) rfl, h (.inl (some ⟨i, l⟩)) rfl, h (.inr ⟨c i, v⟩) rfl]
  · rintro j (l | v) hj
    exacts [update_family_off_index _ hj l, update_family_off_index (a := fun m => unit_filter_object (Y m)) _ (mt (hc i j v) hj) v]
  · rintro (l | v)
    exacts [update_family_at_index_tensor_product_filtration _ l, update_family_at_index_tensor_product_filtration (a := fun m => unit_filter_object (Y m)) _ v]

variable [Fintype A] [Fintype B]

theorem evaluation_compatibility_fiber_product_tensor_decomposition (t : weighted_family B) (k : B → ι × A → ℚ) :
    (growth_estimate s t (valuation_comap_exists_bound a c Y) k).structure_dominance_transitive_closure ((growth_estimate s t (main_existence_theorem_homogeneous_approximation_4 a) k).extend_by_choice (.inr none) c Y) := by
  refine flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.entailment_intro (fun | .inl (.inl l) => .inl l | .inl (.inr l) => .inr (.inl l) | .inr p => .inr (.inr p)) ?_
    (fun _ _ => 1) (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) (fun z => ?_) fun z _ => ?_
  · rintro ((l | l) | l) <;> rfl
  · rw [prod_const_one, one_mul]
    refine Eq.symm ((sum_mul ..).trans (sum_congr rfl fun β _ => (sum_mul ..).trans (sum_congr rfl fun α _ => ?_)))
    refine (mul_assoc ..).trans (congrArg _ ?_)
    by_cases h : z (.inr (.inl none)) = α.1
    · exact congrArg (fun i => _ * (fiber_product_construction Y).T (c i) fun p => z (.inr (.inr p))) h
    · have h0 := pi_T_zero_outside_support (a := a) (z := fun l => z (.inr (.inl l))) h
      exact (mul_eq_zero_of_left h0 _).trans (mul_eq_zero_of_left h0 _).symm
  · refine ((sum_selection_value ..).trans (Eq.symm ((flat_instance_fiber_sigma.eval_general_decomposition ..).trans ((congrArg (· + _) (sum_selection_value ..)).trans ?_)))).le
    refine (add_assoc ..).trans (congrArg _ (Eq.symm ((mul_expectation _ (fiber_product_construction Y) _).trans ?_)))
    refine (congrArg (· + _) (eval_shift_additive a (fun i => (Y (c i)).kronecker_delta_index) _)).trans ((add_assoc ..).trans ?_)
    exact congrArg _ (congrArg _ (add_zero _))

theorem main_exponent_bound [Nonempty M] (t : weighted_family B) (k : B → ι × A → ℚ) (hc : ∀ i j, (Y (c j)).V → c j = c i → j = i)
    (hY : ∀ m, (Y m).T ≠ 0) (hR : 0 ≤ R) (hq : ∀ m v, ‖(Y m).y v‖ ≤ R) (hG : 0 < G) :
    (growth_estimate s t (main_existence_theorem_homogeneous_approximation_4 fun i => coproduct_filter_object (a i) (Y (c i))) k).ex F G ≤
      (growth_estimate s t (main_existence_theorem_homogeneous_approximation_4 fun i => (a i).up ((Y (c i)).flat_energy F)) k).ex F G *
        Real.exp (Real.pi * R * Real.log (Fintype.card M) / G) := by
  refine (((preserved_under_loc (Loc.Le_refl t) (local_injectivity_of_combined a c Y hc) k).mapped_sub.trans (evaluation_compatibility_fiber_product_tensor_decomposition a c Y t k)).ex_upper_bound_probabilistic_independence_bounds_2 F hG).trans
    ((exponent_bound_with_expansion F (growth_estimate s t (main_existence_theorem_homogeneous_approximation_4 a) k) (.inr none) c Y hY hR
      (fun m v => (dist_zero_right _).trans_le (hq m v)) hG).trans
      (mul_le_mul_of_nonneg_right (flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.ex_upper_bound_probabilistic_independence_bounds_2 F ?_ hG) (Real.exp_pos _).le))
  refine flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.entailment_intro id (fun _ => rfl) (fun _ _ => 1) (fun _ => id) (fun z => ?_) fun z _ => ?_
  · rw [prod_const_one, one_mul]
    rfl
  · refine ((flat_instance_fiber_sigma.eval_real_extension_additive ..).trans ((congrArg (· + _) (sum_selection_value ..)).trans ((add_assoc ..).trans ?_))).le
    exact Eq.symm ((sum_selection_value ..).trans (congrArg _ (eval_shift_additive a (fun i => (Y (c i)).flat_energy F) _)))

private def one_2 : flat_instance_indexed_norm_entropy_fiber := { flat_instance_indexed_norm_entropy_fiber.mem_and_inv_mem_implies_reduction_nonzero Unit (Empty.elim : Empty → grid_pair) with T := fun _ => 1 }

private theorem trivial_object_is_local (e : weighted_family A) : e.structure_dominance_transitive_closure (coproduct_filter_object e one_2) := by
  refine structure_dominance_transitive_closure.entailment_intro (Sum.elim id Empty.elim) (Sum.rec (fun _ => rfl) fun v => v.elim)
    (fun l => Or.inr ⟨.inl l, rfl⟩) (fun _ _ => 1) (Sum.rec (fun _ => id) fun v => v.elim) (fun ω z => ?_)
    fun ω z _ => ?_
  · rw [prod_const_one, one_mul]
    exact (mul_one _).symm
  · exact Eq.ge ((coproduct_evaluation_decomposition ..).trans ((congrArg _ ((add_zero _).trans sum_const_zero)).trans (add_zero _)))

omit [Fintype A] in
private theorem up_transitivity (e : weighted_family A) (c c' : ℝ) : (e.up c).up c' = e.up (c + c') :=
  congrArg (fun w => { e with kronecker_delta_index := w }) (add_assoc ..)

theorem ex_bound_with_shifted_parameter {r r' : weighted_family A} {Y : flat_instance_indexed_norm_entropy_fiber} (h : r'.structure_dominance_transitive_closure (coproduct_filter_object r Y)) (hY : Y.T ≠ 0) (hR : 0 ≤ R)
    (hq : ∀ v, ‖Y.y v‖ ≤ R) (hG : 0 < G) (w : ℝ) (b : κ → weighted_family A) (a : ι → weighted_family A) (m : Matrix (Option κ) ι ℚ) :
    (onepoint_action s (fun o => o.elim (r'.up w) b) a m).ex F G ≤
      (onepoint_action s (fun o => o.elim (r.up (w + Y.flat_energy F)) b) a m).ex F G * Real.exp (Real.pi * R * Real.log 2 / G) := by
  have h1 : one_2.T ≠ 0 := Function.ne_iff.2 ⟨fun _ => (), one_ne_zero⟩
  have h2 : one_2.flat_energy F = 0 := flat_instance_fiber_sigma.eq_empty_V F ⟨Empty.elim⟩ h1
  have key := main_exponent_bound F (s := -s) (fun o : Option κ => o.elim (r.up w) b) Option.isSome
    (fun μ => cond μ one_2 Y) (main_existence_theorem_homogeneous_approximation_4 a) (fun α β => chi_extended (β.2 = α.2) * m β.1 α.1) ?_ ?_ hR ?_ hG
  · rw [← ex_symmetry_negation, ← ex_symmetry_negation, Fintype.card_bool, Nat.cast_ofNat] at key
    rw [matrix_pairing_eq_up_decomposition, matrix_pairing_eq_up_decomposition, flat_instance_indexed_norm_entropy_fiber.ex_shift_by_up, flat_instance_indexed_norm_entropy_fiber.ex_shift_by_up, mul_assoc]
    refine mul_le_mul_of_nonneg_left (((preserved_under_inputs (of_pointwise_tensor_product_filtration_3 ?_) (structure_dominance_transitive_closure.Le_refl _) _).ex_upper_bound_probabilistic_independence_bounds_2 F hG).trans (key.trans
      (mul_le_mul_of_nonneg_right ((preserved_under_inputs (of_pointwise_tensor_product_filtration_3 ?_) (structure_dominance_transitive_closure.Le_refl _) _).ex_upper_bound_probabilistic_independence_bounds_2 F hG) (Real.exp_pos _).le)))
      (Real.exp_pos _).le
    · rintro (_ | k)
      exacts [coproduct_up_compatibility r Y w ▸ h.up le_rfl, trivial_object_is_local _]
    · rintro (_ | k)
      · exact up_transitivity r w _ ▸ structure_dominance_transitive_closure.Le_refl _
      · simpa [weighted_family.up, h2] using structure_dominance_transitive_closure.Le_refl (b k)
  · rintro (_ | i) (_ | j) v ratio_le_sum_cross
    exacts [rfl, v.elim, absurd ratio_le_sum_cross Bool.false_ne_true, v.elim]
  · rintro (_ | _)
    exacts [hY, h1]
  · rintro (_ | _) v
    exacts [hq v, v.elim]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.fiber_product_tensor_decomposition
