module

public import Proofs.tensor_product_pairing_ex

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.fiber_product_tensor_decomposition
open weighted_family
variable {A B : Type} (F : Flat) {R : ℝ}

def end_base_change_alg_hom (Y : flat_instance_indexed_norm_entropy_fiber) : weighted_family Unit :=
  { L := Y.V, X := Y.X, T := fun _ => Y.T, d := Y.y, wt := Y.wt, w_is_grade_zero := Y.w_is_grade_zero }

def coproduct_filter_object (e : weighted_family A) (Y : flat_instance_indexed_norm_entropy_fiber) : weighted_family A := (e.mul (end_base_change_alg_hom Y)).preimage_2 (·, ())

theorem evaluation_sum_decomposition_fiber_product_tensor_decomposition (e : weighted_family A) (Y : flat_instance_indexed_norm_entropy_fiber) (z) :
    (coproduct_filter_object e Y).step_integral z = e.step_integral (fun l => z (.inl l)) + Y.step_integral fun v => z (.inr v) := by
  simp only [coproduct_filter_object, weighted_family.step_integral, weighted_family.mul, weighted_family.preimage_2, end_base_change_alg_hom, flat_instance_indexed_norm_entropy_fiber.step_integral]; erw [Fintype.sum_sum_type]
  exact add_add_add_comm _ _ _ _

theorem up_commutes_with_combination (e : weighted_family A) (Y : flat_instance_indexed_norm_entropy_fiber) (c : ℝ) : (coproduct_filter_object e Y).up c = coproduct_filter_object (e.up c) Y := by
  simp only [coproduct_filter_object, weighted_family.up, weighted_family.mul, weighted_family.preimage_2]; congr 1; ring

variable [Fintype A] [Fintype B]

theorem mul_apply_eq_apply_mul_right (e : weighted_family A) (Y : flat_instance_indexed_norm_entropy_fiber) (f : weighted_family B) :
    ((coproduct_filter_object e Y).mul f).structure_dominance_transitive_closure (coproduct_filter_object (e.mul f) Y) := by
  refine structure_dominance_transitive_closure.of_factorization
    (fun | .inl (.inl l) => .inl (.inl l) | .inl (.inr l) => .inr l | .inr v => .inl (.inr v))
    (by rintro ((l | l) | v) <;> rfl)
    (by rintro ((l | v) | l)
        exacts [.inr ⟨.inl (.inl l), rfl⟩, .inr ⟨.inr v, rfl⟩, .inr ⟨.inl (.inr l), rfl⟩])
    (fun _ _ => 1) (fun l x => by rcases l with (l | l) | v <;> exact x) (fun ω z => ?_)
    (fun ω z _ => le_of_eq ?_) <;>
    simp only [coproduct_filter_object, weighted_family.step_integral, weighted_family.mul, weighted_family.preimage_2, end_base_change_alg_hom, prod_const_one, one_mul] <;>
    repeat erw [Fintype.sum_sum_type]
  all_goals ring

theorem mul_apply_eq_apply_mul_left (f : weighted_family B) (e : weighted_family A) (Y : flat_instance_indexed_norm_entropy_fiber) :
    (f.mul (coproduct_filter_object e Y)).structure_dominance_transitive_closure (coproduct_filter_object (f.mul e) Y) := by
  refine structure_dominance_transitive_closure.of_factorization
    (fun | .inl (.inl l) => .inl l | .inl (.inr l) => .inr (.inl l) | .inr v => .inr (.inr v))
    (by rintro ((l | l) | v) <;> rfl)
    (by rintro (l | l | v)
        exacts [.inr ⟨.inl (.inl l), rfl⟩, .inr ⟨.inl (.inr l), rfl⟩, .inr ⟨.inr v, rfl⟩])
    (fun _ _ => 1) (fun l x => by rcases l with (l | l) | v <;> exact x) (fun ω z => ?_)
    (fun ω z _ => le_of_eq ?_) <;>
    simp only [coproduct_filter_object, weighted_family.step_integral, weighted_family.mul, weighted_family.preimage_2, end_base_change_alg_hom, prod_const_one, one_mul] <;>
    repeat erw [Fintype.sum_sum_type]
  all_goals ring

theorem apply_respects_equality {e e' : weighted_family A} (h : e.structure_dominance_transitive_closure e') (Y : flat_instance_indexed_norm_entropy_fiber) : (coproduct_filter_object e Y).structure_dominance_transitive_closure (coproduct_filter_object e' Y) :=
  (h.mul (structure_dominance_transitive_closure.identity_2 _)).preimage_2 _

theorem shift_mul_apply_compat (s : ℝ) (t : weighted_family B) (Y : flat_instance_indexed_norm_entropy_fiber) (u : weighted_family A) (k : B → A → ℚ) :
    (opaque_ext_implies_bound s (coproduct_filter_object t Y) u k).structure_dominance_transitive_closure ((opaque_ext_implies_bound s t u k).mul (Y.shift !₂[0, s])) := by
  refine flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.of_factorization
    (fun | .inl (.inl l) => .inl (.inl l) | .inl (.inr l) => .inr l | .inr v => .inl (.inr v))
    (by rintro ((l | l) | v) <;> rfl)
    (fun _ _ => 1) (fun l x => by rcases l with (l | l) | v <;> exact x) (fun z => ?_)
    (fun z _ => le_of_eq ?_)
  · simp [opaque_ext_implies_bound, flat_instance_indexed_norm_entropy_fiber.mul, flat_instance_indexed_norm_entropy_fiber.shift, flat_instance_indexed_norm_entropy_fiber.update_fields, coproduct_filter_object, weighted_family.mul, weighted_family.preimage_2, end_base_change_alg_hom, Finset.sum_mul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · simp only [opaque_ext_implies_bound, flat_instance_indexed_norm_entropy_fiber.step_integral, flat_instance_indexed_norm_entropy_fiber.mul, flat_instance_indexed_norm_entropy_fiber.shift, flat_instance_indexed_norm_entropy_fiber.update_fields, coproduct_filter_object, weighted_family.mul, weighted_family.preimage_2, end_base_change_alg_hom]
    repeat erw [Fintype.sum_sum_type]
    exact (fun a b c p q r => by ring : ∀ a b c p q r : ℝ,
      a + b + c + (p + q + r) = a + c + b + (p + r + q)) _ _ _ _ _ _

theorem unit_T_eq_indicator (ω : A) (z) : (pair_bounded A).T ω z = Z_F_family (z () = ω) := rfl

theorem trivial_is_zero (z) : (pair_bounded A).step_integral z = 0 := by simp [weighted_family.step_integral, pair_bounded]

theorem shift_trivial_T_decomposition (s : ℝ) (τ : weighted_family A) (z) : (opaque_ext_implies_bound s τ (pair_bounded A) fun β α => Z_F_family (β = α)).T z =
    τ.T (z (.inr ())) fun l => z (.inl l) := by
  simp only [opaque_ext_implies_bound, unit_T_eq_indicator, mul_assoc, sum_indicator_singleton_left]
  exact (Fintype.sum_eq_single (α := A) (z (.inr ())) fun β h => by
    rw [indicator_false_eq_zero_indexed_norm_entropy_fiber fun e => h e.symm, mul_zero]).trans
    ((congrArg (_ * ·) (indicator_true_eq_one_indexed_norm_entropy_fiber rfl)).trans (mul_one _))

theorem shift_loc_of_trivial_bilinear (s : ℝ) (τ : weighted_family A) :
    (τ.shift !₂[0, s]).Loc (coproduct_filter_object (pair_bounded A) (opaque_ext_implies_bound s τ (pair_bounded A) fun β α => Z_F_family (β = α))) := by
  let n : A → (A × ∀ l, τ.X l) → ∀ l,
      (coproduct_filter_object (pair_bounded A) (opaque_ext_implies_bound s τ (pair_bounded A) fun β α => Z_F_family (β = α))).X l :=
    fun ω p l => match l with
      | Sum.inl () => ω | Sum.inr (Sum.inl l) => p.2 l | Sum.inr (Sum.inr ()) => p.1
  refine Loc.matrix_property_by_entrywise_induction (P := fun _ => A × ∀ l, τ.X l) n (fun _ p => τ.T p.1 p.2) (fun ω x' => ?_)
    (K := fun x x' => Z_F_family (x' (Sum.inl ()) = x' (Sum.inr (Sum.inr ())) ∧
      ∀ l, x' (Sum.inr (Sum.inl l)) = x l)) ?_ (fun ω x => ?_) ?_
  · have hn : ∀ p, x' = n ω p ↔ x' (Sum.inl ()) = ω ∧
        p = (x' (Sum.inr (Sum.inr ())), fun l => x' (Sum.inr (Sum.inl l))) := by
      refine fun p => ⟨by rintro rfl; exact ⟨rfl, rfl⟩, fun ⟨h, hp⟩ => ?_⟩
      subst hp; funext v; rcases v with ⟨⟩ | l | ⟨⟩
      exacts [h, rfl, rfl]
    rw [Fintype.sum_eq_single ((x' (Sum.inr (Sum.inr ())), fun l => x' (Sum.inr (Sum.inl l))) :
      A × ∀ l, τ.X l) fun p hp => by rw [indicator_false_eq_zero_indexed_norm_entropy_fiber fun h => hp ((hn p).1 h).2, zero_mul]]
    simp only [hn]
    exact congrArg₂ (· * ·) (congrArg Z_F_family (propext (and_iff_left rfl))).symm
      (shift_trivial_T_decomposition s τ fun v => x' (Sum.inr v))
  · refine kernel_contains_indicator_of_intersection (J := Option τ.L) (fun | none => 0 | some l => τ.d l + !₂[0, s])
      (X' := (coproduct_filter_object (pair_bounded A) (opaque_ext_implies_bound s τ (pair_bounded A) fun β α => Z_F_family (β = α))).X)
      (fun j x x' => match j with
        | none => x' (Sum.inl ()) = x' (Sum.inr (Sum.inr ()))
        | some l => x' (Sum.inr (Sum.inl l)) = x l)
      (fun j => ?_) (fun x x' => ?_)
    · rcases j with _ | l <;> intro x₁ x₂ x₁' x₂' h h'
      · simp only [h' (Sum.inl ()) rfl, h' (Sum.inr (Sum.inr ())) rfl]
      · simp only [h' (Sum.inr (Sum.inl l)) rfl, h l rfl]
    · simp [Option.forall]
  · erw [Fintype.sum_eq_single (ω, x) fun p hp => ?_]
    · show τ.T ω x = Z_F_family (ω = ω ∧ ∀ l, x l = x l) * τ.T ω x
      rw [indicator_true_eq_one_indexed_norm_entropy_fiber (show ω = ω ∧ ∀ l, x l = x l from ⟨rfl, fun _ => rfl⟩), one_mul]
    · exact mul_eq_zero_of_left (indicator_false_eq_zero_indexed_norm_entropy_fiber fun h => hp (Prod.ext h.1.symm (funext h.2))) _
  · rintro ω x ⟨p1, p2⟩ - hK
    obtain ⟨rfl, h⟩ : ω = p1 ∧ ∀ l, p2 l = x l := indicator_nonzero_iff.1 hK
    obtain rfl := funext h
    refine le_of_eq ?_
    rw [evaluation_sum_decomposition_fiber_product_tensor_decomposition]
    simp only [flat_instance_indexed_norm_entropy_fiber.step_integral, opaque_ext_implies_bound, weighted_family.step_integral, weighted_family.shift, pair_bounded]; erw [Fintype.sum_sum_type]
    simp [n]; rfl

theorem add_composition_decompose (s s' : ℝ) (t u : weighted_family A) :
    (pair_height_add (s + s') t u).structure_dominance_transitive_closure ((pair_height_add s (pair_bounded A) u).mul ((pair_height_add s' t (pair_bounded A)).shift !₂[0, s])) := by
  have hl : (opaque_ext_implies_bound (s + s') t u fun β α => Z_F_family (β = α)) =
      opaque_ext_implies_bound s (t.shift !₂[0, s']) u fun β α => Z_F_family (β = α) := by
    have : !₂[0, s + s'] = !₂[0, s'] + !₂[0, s] := by ext i; fin_cases i <;> simp [add_comm]
    simp only [opaque_ext_implies_bound, weighted_family.shift, this, add_assoc]; rfl
  have h := (((pair_loc_respects_loc (shift_loc_of_trivial_bilinear s' t) (Loc.identity_2 u) fun β α => Z_F_family (β = α)).g_S_bound).trans
    (shift_mul_apply_compat s (pair_bounded A) _ u _)).up (-((s + s') * Real.log (Fintype.card A)))
  rw [← hl] at h
  rw [delta_equals_jacobian, delta_equals_jacobian, delta_equals_jacobian]
  convert h using 1
  simp only [flat_instance_indexed_norm_entropy_fiber.mul, flat_instance_indexed_norm_entropy_fiber.up, flat_instance_indexed_norm_entropy_fiber.shift, flat_instance_indexed_norm_entropy_fiber.update_fields]; congr 1; ring

theorem exists_approximation_with_small_disagreement (τ : weighted_family A) (hR : 0 ≤ R) (hτ : ∀ l, ‖τ.d l‖ ≤ R) :
    ∃ Y : flat_instance_indexed_norm_entropy_fiber, Y.T ≠ 0 ∧ Y.int_to_real_add_hom F = τ.power_param F ∧
    (∀ v, ‖Y.y v‖ ≤ R) ∧ τ.structure_dominance_transitive_closure (coproduct_filter_object (pair_bounded A) Y) := by
  have h0 : (!₂[0, 0] : grid_pair) = 0 := by ext i; fin_cases i <;> simp
  by_cases hT : (opaque_ext_implies_bound 0 τ (pair_bounded A) fun β α => Z_F_family (β = α)).T = 0
  · have reindexed_eq_t : ∀ ω x, τ.T ω x = 0 := fun ω x => by
      simpa [shift_trivial_T_decomposition] using congrFun hT (fun | Sum.inl l => x l | Sum.inr () => ω)
    refine ⟨(flat_instance_indexed_norm_entropy_fiber.lift_mul_invariance Unit τ.d).up (τ.power_param F), ?_, ?_, hτ,
      Loc.g_S_bound ?_ fun l => .inr ⟨.inr l, rfl⟩⟩
    · intro h; have := congrFun h fun _ => (); simp [flat_instance_indexed_norm_entropy_fiber.lift_mul_invariance, flat_instance_indexed_norm_entropy_fiber.up] at this
      exact one_ne_zero this
    · rw [flat_instance_indexed_norm_entropy_fiber.up_shifts, flat_instance_indexed_norm_entropy_fiber.constant_map_entropy_formula]; simp
    · exact ⟨_, constant_mem_kernel_submonoid 0, fun ω x => by simp [reindexed_eq_t], fun _ _ _ _ h => absurd rfl h⟩
  · refine ⟨_, hT, by simp [weighted_family.power_param, delta_equals_jacobian, flat_instance_indexed_norm_entropy_fiber.up_shifts], ?_, ?_⟩
    · rintro (l | ⟨⟩)
      · simpa [opaque_ext_implies_bound, h0] using hτ l
      · show ‖(0 : grid_pair)‖ ≤ R; simpa using hR
    · have hs : τ.shift !₂[0, 0] = τ := by cases τ; simp [weighted_family.shift, h0]
      exact (hs ▸ shift_loc_of_trivial_bilinear 0 τ).g_S_bound fun  l =>
        .inr ⟨.inr (.inl l), show τ.d l + !₂[0, 0] = τ.d l by rw [h0, add_zero]⟩

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.fiber_product_tensor_decomposition
