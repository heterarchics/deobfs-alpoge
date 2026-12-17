module

public import Proofs.coproduct_object_construction

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.flat_instance_coproduct_construction.cost_structure
open Flat (eval_subst_valuation)
variable {H : weighted_labeling_data} {K K' K'' : Type} [Fintype K] [Fintype K'] [Fintype K''] (F : Flat)
  {h s G R : ℝ}

def exp_pi_r_log2_over_g (R G : ℝ) : ℝ := Real.exp (Real.pi * R * Real.log 2 / G)

theorem bound_RG_positive (R G : ℝ) : 0 < exp_pi_r_log2_over_g R G := Real.exp_pos _

theorem exp_sum_bound_flat_instance_combinatorics {Q : Type} [Fintype Q] (q : Q → euclidean_plane) (hG : 0 < G) (hh : 0 ≤ h)
    (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R ∨ q p = !₂[0, h]) :
    Real.exp ((eval_subst_valuation (Sum.elim (fun v : label_set H.L => H.pair_equiv_fin_mul h s v) q) -
      eval_subst_valuation fun v : label_set H.L => H.pair_equiv_fin_mul h s v) * Real.log (Fintype.card Bool) / G) ≤
      exp_pi_r_log2_over_g R G := by
  have hV := length_bound_via_segments (Sum.elim (fun v : label_set H.L => H.pair_equiv_fin_mul h s v) q) hh hR (by
    rintro (⟨v, boolean_component_weight⟩ | p)
    · simp only [label_set, mem_insert, mem_singleton] at boolean_component_weight
      rcases boolean_component_weight with rfl | rfl
      · exact .inl (by simpa [weighted_labeling_data.pair_equiv_fin_mul] using hR)
      · exact .inr ⟨h, ⟨hh, le_rfl⟩, rfl⟩
    · exact (hq p).imp id fun e => ⟨h, ⟨hh, le_rfl⟩, e⟩)
  have := H.h_le_sup_norm_eval hh s
  rw [exp_pi_r_log2_over_g, Fintype.card_bool, Nat.cast_ofNat]
  gcongr
  linarith

def transformed_pair_def (P : cost_structure H K') (Z : cost_structure H K) (h s : ℝ) : flat_instance_indexed_norm_entropy_fiber :=
  ((delta_object H K ⊞ Z).flat_instance_construction h s).add_vertex_weight .o fun x => (bool_case_object P h (approximation_step_frobenius_approximation_convergence (delta_object H K) Z h s .o x)).flat_energy F

theorem component_T_nonzero {P : cost_structure H K'} (hP : (P.flat_instance_construction h h).T ≠ 0) : ∀ m, (bool_case_object P h m).T ≠ 0
  | false => trivial_object_nonzero
  | true => hP

private theorem ex_nonneg_flat_instance_combinatorics (a : flat_instance_indexed_norm_entropy_fiber) : 0 ≤ flat_instance_indexed_norm_entropy_fiber.ex F G a := by
  unfold flat_instance_indexed_norm_entropy_fiber.ex; split_ifs <;> positivity

theorem ex_add_le_product_bound {P : cost_structure H K'} (hP : (P.flat_instance_construction h h).T ≠ 0) (Z : cost_structure H K) (hG : 0 < G)
    (hh : 0 ≤ h) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) :
    (P.extend_by_finite_type K ⊞ Z).ex F h s G ≤ (transformed_pair_def F P Z h s).ex F G * exp_pi_r_log2_over_g R G := by
  have h1 : ((P.extend_by_finite_type K ⊞ Z).flat_instance_construction h s).structure_dominance_transitive_closure (combined_object_right P Z h s) := flat_instance_indexed_norm_entropy_fiber.extend_dominates_original _ _ _ _
  refine ((h1.trans (mutual_flat_instance_combinatorics_3 P Z h s).1).dominates_ex_le F hG).trans ?_
  refine (flat_instance_indexed_norm_entropy_fiber.substitution_exponential_lower_bound F _ _ _ (sum_eval_property (delta_object H K) Z h s) (v₀ := .o) (by simp [label_set])
    (bool_case_object P h) (component_T_nonzero hP) hG).trans (mul_le_mul_of_nonneg_left ?_ (ex_nonneg_flat_instance_combinatorics F _))
  refine exp_sum_bound_flat_instance_combinatorics _ hG hh hR ?_
  rintro ⟨_ | _, v⟩
  · exact Empty.elim v
  · cases v with
    | o => exact .inl (by simpa [bool_case_object, weighted_labeling_data.pair_equiv_fin_mul] using hR)
    | fiber_product_construction l => exact .inl (hd l)
    | _ => exact .inr rfl

theorem product_bound_le_ex_add {P : cost_structure H K'} (hP : (P.flat_instance_construction h h).T ≠ 0) (Z : cost_structure H K) (hG : 0 < G)
    (hh : 0 ≤ h) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) :
    (transformed_pair_def F P Z h s).ex F G ≤ (P.extend_by_finite_type K ⊞ Z).ex F h s G * exp_pi_r_log2_over_g R G := by
  refine (flat_instance_indexed_norm_entropy_fiber.fiber_entropy_le_substitution F ((delta_object H K ⊞ Z).flat_instance_construction h s) .o (approximation_step_frobenius_approximation_convergence (delta_object H K) Z h s .o) (bool_case_object P h)
    (component_T_nonzero hP) hG).trans (((mutual_flat_instance_combinatorics_3 P Z h s).2.dominates_ex_le F hG).trans ?_)
  exact (flat_instance_indexed_norm_entropy_fiber.extend_exponential_upper_bound F _ _ _ (sum_eval_property (P.extend_by_finite_type K) Z h s) (v₀ := .o) (by simp [label_set]) H.d
    hG).trans (mul_le_mul_of_nonneg_left (exp_sum_bound_flat_instance_combinatorics _ hG hh hR fun l => .inl (hd l))
      (ex_nonneg_flat_instance_combinatorics F _))

theorem monotone_in_P {P : cost_structure H K'} {P' : cost_structure H K''} (boolean_component_weight : (P.flat_instance_construction h h).flat_energy F ≤ (P'.flat_instance_construction h h).flat_energy F)
    (Z : cost_structure H K) : (transformed_pair_def F P Z h s).structure_dominance_transitive_closure (transformed_pair_def F P' Z h s) := by
  refine height_order_morphism id (fun _ _ _ e => e _ rfl) (fun _ => rfl) fun x _ => ?_
  have key : ∀ b, (bool_case_object P h b).flat_energy F ≤ (bool_case_object P' h b).flat_energy F
    | false => le_rfl
    | true => boolean_component_weight
  simp only [transformed_pair_def, flat_instance_indexed_norm_entropy_fiber.step_integral, flat_instance_indexed_norm_entropy_fiber.add_vertex_weight, flat_instance_indexed_norm_entropy_fiber.update_fields, id]
  refine add_le_add (sum_le_sum fun v _ => add_le_add le_rfl ?_) le_rfl
  split_ifs
  exacts [key _, le_rfl]

theorem error_bound_with_derivative_comparison {P : cost_structure H K'} {P' : cost_structure H K''} (hP : (P.flat_instance_construction h h).T ≠ 0)
    (boolean_component_weight : P.ex F h h h ≤ P'.ex F h h h) (hG : 0 < G) (hh : 0 < h) (hR : 0 ≤ R)
    (hd : ∀ l, ‖H.d l‖ ≤ R) : Le F h s G (exp_pi_r_log2_over_g R G ^ 2) (P.extend_by_finite_type K) (P'.extend_by_finite_type K) := by
  have hP' : (P'.flat_instance_construction h h).T ≠ 0 := fun e =>
    lt_irrefl 0 (((flat_instance_indexed_norm_entropy_fiber.ex_sub_one_add_one F h hP).trans_le boolean_component_weight).trans_eq (ite_eq_left e : flat_instance_indexed_norm_entropy_fiber.ex F h _ = 0))
  have hrv : (P.flat_instance_construction h h).flat_energy F ≤ (P'.flat_instance_construction h h).flat_energy F := by
    rw [cost_structure.ex, cost_structure.ex] at boolean_component_weight
    simpa [flat_instance_indexed_norm_entropy_fiber.ex, hP, hP', div_le_div_iff_of_pos_right hh] using boolean_component_weight
  intro Z
  calc _ ≤ _ := ex_add_le_product_bound F hP Z hG hh.le hR hd
    _ ≤ _ := mul_le_mul_of_nonneg_right (((monotone_in_P F hrv Z).dominates_ex_le F hG).trans
      (product_bound_le_ex_add F hP' Z hG hh.le hR hd)) (bound_RG_positive R G).le
    _ = _ := by ring

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.flat_instance_coproduct_construction.cost_structure
