module

public import Proofs.tensor_pairing_multiplicative

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.fiber_product_tensor_decomposition
open weighted_family
variable {A B : Type} (F : Flat) {R : ℝ}

def unit_filter_object (Y : flat_instance_indexed_norm_entropy_fiber) : weighted_family Unit := { L := Y.V, X := Y.X, T := fun _ => Y.T, d := Y.y, wt := Y.wt, kronecker_delta_index := Y.kronecker_delta_index }

def coproduct_filter_object (e : weighted_family A) (Y : flat_instance_indexed_norm_entropy_fiber) : weighted_family A := (e.mul (unit_filter_object Y)).reindex_T (·, ())

theorem coproduct_evaluation_decomposition (e : weighted_family A) (Y : flat_instance_indexed_norm_entropy_fiber) (z) :
    (coproduct_filter_object e Y).step_integral z = e.step_integral (fun l => z (.inl l)) + Y.step_integral fun v => z (.inr v) := mul_expectation e (unit_filter_object Y) z

theorem coproduct_up_compatibility (e : weighted_family A) (Y : flat_instance_indexed_norm_entropy_fiber) (c : ℝ) : (coproduct_filter_object e Y).up c = coproduct_filter_object (e.up c) Y :=
  congrArg (fun w => { coproduct_filter_object e Y with kronecker_delta_index := w }) (add_right_comm ..)

variable [Fintype A] [Fintype B]

theorem mul_apply_eq_apply_mul_right_compat (e : weighted_family A) (Y : flat_instance_indexed_norm_entropy_fiber) (f : weighted_family B) : ((coproduct_filter_object e Y).mul f).structure_dominance_transitive_closure (coproduct_filter_object (e.mul f) Y) := by
  refine structure_dominance_transitive_closure.entailment_intro (fun | .inl (.inl l) => .inl (.inl l) | .inl (.inr l) => .inr l | .inr v => .inl (.inr v)) ?_ ?_
    (fun _ _ => 1) (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) (fun ω z => ?_) fun ω z _ => ?_
  · rintro ((l | l) | l) <;> rfl
  · rintro ((l | l) | l)
    exacts [Or.inr ⟨.inl (.inl l), rfl⟩, Or.inr ⟨.inr l, rfl⟩, Or.inr ⟨.inl (.inr l), rfl⟩]
  · rw [prod_const_one, one_mul]
    exact mul_right_comm ..
  · refine ((mul_expectation ..).trans ((congrArg (· + _) (coproduct_evaluation_decomposition ..)).trans ((add_right_comm ..).trans ?_))).le
    exact Eq.symm ((coproduct_evaluation_decomposition ..).trans (congrArg (· + _) (mul_expectation ..)))

theorem mul_apply_eq_apply_mul_left_compat (f : weighted_family B) (e : weighted_family A) (Y : flat_instance_indexed_norm_entropy_fiber) : (f.mul (coproduct_filter_object e Y)).structure_dominance_transitive_closure (coproduct_filter_object (f.mul e) Y) := by
  refine structure_dominance_transitive_closure.entailment_intro (fun | .inl (.inl l) => .inl l | .inl (.inr l) => .inr (.inl l) | .inr v => .inr (.inr v)) ?_ ?_
    (fun _ _ => 1) (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) (fun ω z => ?_) fun ω z _ => ?_
  · rintro ((l | l) | l) <;> rfl
  · rintro (l | l | l)
    exacts [Or.inr ⟨.inl (.inl l), rfl⟩, Or.inr ⟨.inl (.inr l), rfl⟩, Or.inr ⟨.inr l, rfl⟩]
  · rw [prod_const_one, one_mul]
    exact (mul_assoc ..).symm
  · refine ((mul_expectation ..).trans ((congrArg (_ + ·) (coproduct_evaluation_decomposition ..)).trans ((add_assoc ..).symm.trans ?_))).le
    exact Eq.symm ((coproduct_evaluation_decomposition ..).trans (congrArg (· + _) (mul_expectation ..)))

theorem apply_respects_equality {e e' : weighted_family A} (h : e.structure_dominance_transitive_closure e') (Y : flat_instance_indexed_norm_entropy_fiber) : (coproduct_filter_object e Y).structure_dominance_transitive_closure (coproduct_filter_object e' Y) :=
  (h.mul (structure_dominance_transitive_closure.Le_refl _)).reindex_T _

theorem shift_mul_compatibility (s : ℝ) (t : weighted_family B) (Y : flat_instance_indexed_norm_entropy_fiber) (u : weighted_family A) (k : B → A → ℚ) :
    (disjoint_sum_with_coupling s (coproduct_filter_object t Y) u k).structure_dominance_transitive_closure ((disjoint_sum_with_coupling s t u k).mul (Y.shift !₂[0, s])) := by
  refine flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.entailment_intro (fun | .inl (.inl l) => .inl (.inl l) | .inl (.inr l) => .inr l | .inr v => .inl (.inr v)) ?_
    (fun _ _ => 1) (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) (fun z => ?_) fun z _ => ?_
  · rintro ((l | l) | l) <;> rfl
  · rw [prod_const_one, one_mul]
    refine Eq.symm ((sum_mul ..).trans (sum_congr rfl fun β _ => (sum_mul ..).trans (sum_congr rfl fun α _ => ?_)))
    exact (mul_right_comm ..).trans (congrArg (· * _) (mul_assoc ..))
  · refine ((sum_selection_value ..).trans ((congrArg (· + _) (coproduct_evaluation_decomposition ..)).trans ((add_right_comm ..).trans ?_))).le
    exact Eq.symm ((flat_instance_fiber_sigma.mul_expectation ..).trans (congrArg (· + _) (sum_selection_value ..)))

theorem unit_T_is_indicator (ω : A) (z) : (delta_family A).T ω z = finset_sum_zf (z () = ω) := (prop_indicator_mul_c 1).trans (mul_one _)

theorem of_zero_is_zero (z) : (delta_family A).step_integral z = 0 := (add_zero _).trans sum_const_zero

theorem T_shift_diagonal_identity (s : ℝ) (τ : weighted_family A) (z) : (disjoint_sum_with_coupling s τ (delta_family A) fun β α => finset_sum_zf (β = α)).T z =
    τ.T (z (.inr ())) fun l => z (.inl l) := by
  refine (sum_congr rfl fun β _ => (sum_congr rfl fun α _ => mul_assoc ..).trans (sum_indicator_eq_at_symm_indexed_norm_entropy_fiber β _)).trans ?_
  exact (sum_congr rfl fun β _ => (congrArg _ (unit_T_is_indicator ..)).trans (mul_comm ..)).trans (sum_indicator_eq_at_symm_indexed_norm_entropy_fiber ..)

theorem shift_loc_property (s : ℝ) (τ : weighted_family A) :
    (τ.shift !₂[0, s]).Loc (coproduct_filter_object (delta_family A) (disjoint_sum_with_coupling s τ (delta_family A) fun β α => finset_sum_zf (β = α))) := by
  refine Loc.Loc_criterion_via_finite_decomposition (P := fun _ => A × ∀ l, τ.X l)
    (fun ω p => Sum.rec (fun _ => ω) (Sum.rec p.2 fun _ => p.1)) (fun _ p => τ.T p.1 p.2) (fun ω x => ?_)
    (K := fun x x' => finset_sum_zf ((x' (.inr (.inr ())) : A) = x' (.inl ())) * finset_sum_zf ((fun l => x' (.inr (.inl l))) = x))
    (kernel_submonoid_mul_closed (kernel_well_defined_on_fiber.mem_2 (z := 0) fun _ _ _ _ _ h => by rw [h (.inr (.inr ())) rfl, h (.inl ()) rfl])
      (conjunctive_kernel_mem (τ.shift !₂[0, s]).d (fun l x x' => x' (.inr (.inl l)) = x l)
        (fun l _ _ _ _ h h' => by simp only [h l rfl, h' (.inr (.inl l)) rfl]) fun _ _ => funext_iff))
    (fun ω x => ?_) fun ω x p _ h => ?_
  · refine (congrArg₂ (· * ·) (unit_T_is_indicator ω fun l => x (.inl l)) (T_shift_diagonal_identity s τ fun l => x (.inr l))).trans ?_
    refine (congrArg _ (sum_indicator_eq_at_indexed_norm_entropy_fiber (J := A × ∀ l, τ.X l) (x (.inr (.inr ())), fun l => x (.inr (.inl l)))
      fun p => τ.T p.1 p.2).symm).trans ((mul_sum ..).trans (sum_congr rfl fun p _ => (mul_assoc ..).symm.trans ?_))
    refine congrArg (· * _) ((prop_indicator_and_mul ..).symm.trans (congrArg finset_sum_zf (propext ⟨fun h => funext ?_, ?_⟩)))
    · obtain ⟨rfl, rfl⟩ := h
      rintro (l | l | l) <;> rfl
    · rintro rfl
      exact ⟨rfl, rfl⟩
  · refine (sum_indicator_eq_at_indexed_norm_entropy_fiber (J := A × ∀ l, τ.X l) (ω, x) fun p => τ.T p.1 p.2).symm.trans (sum_congr rfl fun p _ => ?_)
    exact congrArg (· * _) ((congrArg finset_sum_zf (propext Prod.ext_iff)).trans (prop_indicator_and_mul ..))
  · obtain rfl : p.2 = x := prop_indicator_ne_zero_iff.1 (right_ne_zero_of_mul h)
    refine Eq.ge ((coproduct_evaluation_decomposition ..).trans ((congrArg₂ (· + ·) (of_zero_is_zero _) (sum_selection_value ..)).trans ?_))
    exact (zero_add _).trans ((congrArg _ (of_zero_is_zero _)).trans (add_zero _))

theorem ex_add_split (s s' : ℝ) (t u : weighted_family A) :
    (computable_pair_computable_function_closure_5_2 (s + s') t u).structure_dominance_transitive_closure ((computable_pair_computable_function_closure_5_2 s (delta_family A) u).mul ((computable_pair_computable_function_closure_5_2 s' t (delta_family A)).shift !₂[0, s])) := by
  have h₁ (k) : disjoint_sum_with_coupling (s + s') t u k = disjoint_sum_with_coupling s (t.shift !₂[0, s']) u k := by
    refine congrArg (fun y => (disjoint_sum_with_coupling s t u k).flat_set_fields y (disjoint_sum_with_coupling s t u k).wt (disjoint_sum_with_coupling s t u k).kronecker_delta_index) (funext ?_)
    rintro (l | l)
    · change t.d l + !₂[0, s + s'] = t.d l + !₂[0, s'] + !₂[0, s]
      ext i
      fin_cases i <;> simp [add_assoc, add_comm]
    · rfl
  have h₂ (a b : flat_instance_indexed_norm_entropy_fiber) (c c' : ℝ) (p : euclidean_plane) : (a.up c).mul ((b.up c').shift p) = (a.mul (b.shift p)).up (c + c') :=
    congrArg (fun w => { a.mul (b.shift p) with kronecker_delta_index := w }) (add_add_add_comm ..)
  rw [J_integral_formula, J_integral_formula, J_integral_formula, h₁, h₂, add_mul, neg_add]
  exact ((preserved_under_loc (shift_loc_property s' t) (Loc.Le_refl u) _).mapped_sub.trans (shift_mul_compatibility ..)).up _

theorem exists_spectral_decomp (τ : weighted_family A) (hR : 0 ≤ R) (hτ : ∀ l, ‖τ.d l‖ ≤ R) : ∃ Y : flat_instance_indexed_norm_entropy_fiber, Y.T ≠ 0 ∧ Y.flat_energy F = τ.power_param F ∧
    (∀ v, ‖Y.y v‖ ≤ R) ∧ τ.structure_dominance_transitive_closure (coproduct_filter_object (delta_family A) Y) := by
  have h0 : (!₂[0, 0] : euclidean_plane) = 0 := by
    ext i
    fin_cases i <;> rfl
  by_cases h : (disjoint_sum_with_coupling 0 τ (delta_family A) fun β α => finset_sum_zf (β = α)).T = 0
  ·
    have g_nonzero_tau (ω x) : τ.T ω x = 0 := (T_shift_diagonal_identity 0 τ (Sum.rec x fun _ => ω)).symm.trans (congrFun h _)
    refine ⟨(flat_instance_indexed_norm_entropy_fiber.stdBasis_2 Unit τ.d).up (τ.power_param F), Function.ne_iff.2 ⟨fun _ => (), ?_⟩, ?_, hτ,
      Loc.mapped_sub ⟨_, constant_mem_kernel_submonoid 0, fun ω x => ?_, fun _ _ _ _ h => absurd rfl h⟩ fun l => Or.inr ⟨.inr l, rfl⟩⟩
    · exact (ite_eq_left fun _ _ => rfl).trans_ne one_ne_zero
    · simp [flat_instance_indexed_norm_entropy_fiber.weight_shift_by_up, flat_instance_indexed_norm_entropy_fiber.weight_of_constant_assignment]
    · simp [g_nonzero_tau]
  · have e := shift_loc_property 0 τ
    rw [show τ.shift !₂[0, 0] = τ by simp only [weighted_family.shift, h0, add_zero]] at e
    refine ⟨_, h, ?_, ?_, e.mapped_sub fun l => Or.inr ⟨.inr (.inl l), ?_⟩⟩
    · rw [weighted_family.power_param, J_integral_formula, flat_instance_indexed_norm_entropy_fiber.weight_shift_by_up, zero_mul, neg_zero, add_zero]
    · rintro (l | l)
      · exact (congrArg norm ((congrArg _ h0).trans (add_zero _))).trans_le (hτ l)
      · exact norm_zero.trans_le hR
    · exact (congrArg _ h0).trans (add_zero _)

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.fiber_product_tensor_decomposition
