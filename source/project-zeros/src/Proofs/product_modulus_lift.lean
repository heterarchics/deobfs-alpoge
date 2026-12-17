module

public import Proofs.basis_repr_zmod_quotient
public import Proofs.renaming_dependent_functions
public import Proofs.independent_rename_partition

@[expose] public section


noncomputable section
open scoped BigOperators
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

namespace product_modulus_lift_construction

variable {ι : Type} [Fintype ι] [DecidableEq ι] {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

def combine_V0_Y0_mod_DH2 (h n : ι → ℕ) (V₀ : product_finite_type → ∀ α, vec_mod_q D (h α ^ 2)) (Y₀ : product_finite_type → ∀ α, vec_mod_q D (n α)) :
    product_finite_type → ∀ α, vec_mod_q D (n α * h α ^ 2) :=
  fun ω α j => (((V₀ ω α j).val * n α + (Y₀ ω α j).val : ℕ) : ZMod (n α * h α ^ 2))

def combine_H_L_Y0_mod_HD (h n : ι → ℕ) (H : product_finite_type → ∀ α, vec_mod_q D (h α)) (L : product_finite_type → ∀ α, vec_mod_q D (n α))
    (Y₀ : product_finite_type → ∀ α, vec_mod_q D (n α)) : product_finite_type → ∀ α, vec_mod_q D (h α * n α) :=
  fun ω α j => (((H ω α j).val * n α + (L ω α j).val : ℕ) : ZMod (h α * n α)) -
    (((Y₀ ω α j).val : ℕ) : ZMod (h α * n α))

def adjust_X_mod_q (b : Module.Basis D ℤ O) (q exponent_bound h n : ι → ℕ) (π : ι → O) (X : product_finite_type → ∀ α, vec_mod_q D (q α))
    (U : product_finite_type → ∀ α, vec_mod_q D (exponent_bound α)) (divisibility_witness : product_finite_type → ∀ α, vec_mod_q D (n α * h α ^ 2)) : product_finite_type → ∀ α, vec_mod_q D (q α) :=
  fun ω α => X ω α + basis_repr_to_zmod b (q α) (π α * lift_vec_to_O b (divisibility_witness ω α)) - basis_repr_to_zmod b (q α) (lift_vec_to_O b (U ω α))

def adjust_Z_mod_q (b : Module.Basis D ℤ O) (q exponent_bound h n : ι → ℕ) (π : ι → O) (Z : product_finite_type → ∀ α, vec_mod_q D (q α))
    (U : product_finite_type → ∀ α, vec_mod_q D (exponent_bound α)) (V₀ : product_finite_type → ∀ α, vec_mod_q D (h α ^ 2)) : product_finite_type → ∀ α, vec_mod_q D (q α) :=
  fun ω α => Z ω α + basis_repr_to_zmod b (q α) (lift_vec_to_O b (U ω α)) - basis_repr_to_zmod b (q α) (π α * (n α • lift_vec_to_O b (V₀ ω α)))

def add_W_to_mod_DH2 (h n : ι → ℕ) (divisibility_witness : product_finite_type → ∀ α, vec_mod_q D (n α * h α ^ 2)) (W : product_finite_type → ∀ α, vec_mod_q D (h α * n α)) :
    product_finite_type → ∀ α, vec_mod_q D (n α * h α ^ 2) :=
  fun ω α j => divisibility_witness ω α j + (((W ω α j).val : ℕ) : ZMod (n α * h α ^ 2))

theorem lift_product_modulus_val (h n : ι → ℕ) [∀ α, NeZero (h α)] [∀ α, NeZero (n α)]
    (V₀ : product_finite_type → ∀ α, vec_mod_q D (h α ^ 2)) (Y₀ : product_finite_type → ∀ α, vec_mod_q D (n α)) (ω : product_finite_type) (α : ι) (j : D) :
    (combine_V0_Y0_mod_DH2 h n V₀ Y₀ ω α j).val = (V₀ ω α j).val * n α + (Y₀ ω α j).val := by
  unfold combine_V0_Y0_mod_DH2
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
  have h1 := ZMod.val_lt (V₀ ω α j)
  have h2 := ZMod.val_lt (Y₀ ω α j)
  have h3 : (V₀ ω α j).val + 1 ≤ h α ^ 2 := h1
  calc (V₀ ω α j).val * n α + (Y₀ ω α j).val < (V₀ ω α j).val * n α + n α := by omega
    _ = ((V₀ ω α j).val + 1) * n α := by ring
    _ ≤ h α ^ 2 * n α := Nat.mul_le_mul_right _ h3
    _ = n α * h α ^ 2 := by ring

theorem lift_product_modulus_basis_image (b : Module.Basis D ℤ O) (h n : ι → ℕ) [∀ α, NeZero (h α)] [∀ α, NeZero (n α)]
    (V₀ : product_finite_type → ∀ α, vec_mod_q D (h α ^ 2)) (Y₀ : product_finite_type → ∀ α, vec_mod_q D (n α)) (ω : product_finite_type) (α : ι) :
    lift_vec_to_O b (combine_V0_Y0_mod_DH2 h n V₀ Y₀ ω α) = n α • lift_vec_to_O b (V₀ ω α) + lift_vec_to_O b (Y₀ ω α) := by
  unfold lift_vec_to_O
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [lift_product_modulus_val]
  push_cast
  rw [add_smul, mul_comm, mul_smul, natCast_zsmul]

theorem encode_additive (b : Module.Basis D ℤ O) (q : ℕ) (s t : O) : basis_repr_to_zmod b q (s + t) = basis_repr_to_zmod b q s + basis_repr_to_zmod b q t := by
  funext j
  simp [basis_repr_to_zmod, map_add]

def combined_crt_construction (h n : ι → ℕ) {exponent_bound : ι → ℕ}
    (p : ((∀ α, vec_mod_q D (exponent_bound α)) × (∀ α, vec_mod_q D (h α ^ 2)) × (∀ α, vec_mod_q D (h α)) × (∀ α, vec_mod_q D (n α))) ×
      (∀ α, vec_mod_q D (n α))) :
    (∀ α, vec_mod_q D (exponent_bound α)) × (∀ α, vec_mod_q D (n α * h α ^ 2)) × (∀ α, vec_mod_q D (h α * n α)) :=
  (p.1.1, fun α j => (((p.1.2.1 α j).val * n α + (p.2 α j).val : ℕ) : ZMod (n α * h α ^ 2)),
    fun α j => (((p.1.2.2.1 α j).val * n α + (p.1.2.2.2 α j).val : ℕ) : ZMod (h α * n α)) -
      (((p.2 α j).val : ℕ) : ZMod (h α * n α)))

theorem bijective_construction_h_n (h n : ι → ℕ) (exponent_bound : ι → ℕ) [∀ α, NeZero (exponent_bound α)] [∀ α, NeZero (h α)]
    [∀ α, NeZero (n α)] : Function.Bijective (combined_crt_construction (D := D) h n (exponent_bound := exponent_bound)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro ⟨⟨u, v, hh, l⟩, y⟩ ⟨⟨u', v', hh', l'⟩, y'⟩ heq
    simp only [combined_crt_construction, Prod.mk.injEq] at heq
    obtain ⟨hu, hyv, hw⟩ := heq
    have key : ∀ α j, v α j = v' α j ∧ y α j = y' α j := by
      intro α j
      have e := congrArg ZMod.val (congrFun (congrFun hyv α) j)
      have choice_a_n1_bound := ZMod.val_lt (y α j)
      have padic_valuation_prop := ZMod.val_lt (y' α j)
      have lt : ∀ (a : ZMod (h α ^ 2)) (c : ZMod (n α)), a.val * n α + c.val < n α * h α ^ 2 := by
        intro a c
        have := ZMod.val_lt a
        have := ZMod.val_lt c
        have h3 : a.val + 1 ≤ h α ^ 2 := by omega
        calc a.val * n α + c.val < a.val * n α + n α := by omega
          _ = (a.val + 1) * n α := by ring
          _ ≤ h α ^ 2 * n α := Nat.mul_le_mul_right _ h3
          _ = n α * h α ^ 2 := by ring
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (lt _ _), Nat.mod_eq_of_lt (lt _ _)] at e
      have hD : 0 < n α := Nat.pos_of_ne_zero (NeZero.ne _)
      have eval_mv_poly_map : (y α j).val = (y' α j).val := by
        have := congrArg (· % n α) e
        simpa only [Nat.mul_add_mod_self_right, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt choice_a_n1_bound,
          Nat.mod_eq_of_lt padic_valuation_prop] using this
      have ev : (v α j).val = (v' α j).val := by
        rw [eval_mv_poly_map] at e
        exact Nat.eq_of_mul_eq_mul_right hD (Nat.add_right_cancel e)
      exact ⟨ZMod.val_injective _ ev, ZMod.val_injective _ eval_mv_poly_map⟩
    have boolean_component_weight : v = v' := funext fun α => funext fun j => (key α j).1
    have hy : y = y' := funext fun α => funext fun j => (key α j).2
    subst boolean_component_weight hy
    have graded_eigenvector_fixed : ∀ α j, hh α j = hh' α j ∧ l α j = l' α j := by
      intro α j
      have e0 := congrFun (congrFun hw α) j
      have e := congrArg ZMod.val (sub_left_injective e0)
      have lt : ∀ (a : ZMod (h α)) (c : ZMod (n α)), a.val * n α + c.val < h α * n α := by
        intro a c
        have := ZMod.val_lt a
        have := ZMod.val_lt c
        have h3 : a.val + 1 ≤ h α := by omega
        calc a.val * n α + c.val < a.val * n α + n α := by omega
          _ = (a.val + 1) * n α := by ring
          _ ≤ h α * n α := Nat.mul_le_mul_right _ h3
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (lt _ _), Nat.mod_eq_of_lt (lt _ _)] at e
      have hD : 0 < n α := Nat.pos_of_ne_zero (NeZero.ne _)
      have choice_a_n1_bound := ZMod.val_lt (l α j)
      have padic_valuation_prop := ZMod.val_lt (l' α j)
      have el : (l α j).val = (l' α j).val := by
        have := congrArg (· % n α) e
        simpa only [Nat.mul_add_mod_self_right, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt choice_a_n1_bound,
          Nat.mod_eq_of_lt padic_valuation_prop] using this
      have extract_a_component_from_tuple : (hh α j).val = (hh' α j).val := by
        rw [el] at e
        exact Nat.eq_of_mul_eq_mul_right hD (Nat.add_right_cancel e)
      exact ⟨ZMod.val_injective _ extract_a_component_from_tuple, ZMod.val_injective _ el⟩
    have h_infimum : hh = hh' := funext fun α => funext fun j => (graded_eigenvector_fixed α j).1
    have linear_le_tower : l = l' := funext fun α => funext fun j => (graded_eigenvector_fixed α j).2
    subst hu h_infimum linear_le_tower
    rfl
  · simp only [vec_mod_q, Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
      mul_pow, Finset.prod_mul_distrib, Finset.prod_pow]
    ring

end product_modulus_lift_construction

open product_modulus_lift_construction in
theorem main_existence_theorem_field_valuation_galois {ι : Type} [Fintype ι] [DecidableEq ι] {O : Type} [CommRing O] {D : Type} [Fintype D]
    [DecidableEq D] (b : Module.Basis D ℤ O) (q exponent_bound h n : ι → ℕ) [∀ α, NeZero (q α)] [∀ α, NeZero (exponent_bound α)]
    [∀ α, NeZero (h α)] [∀ α, NeZero (n α)] {Γ : ι → Type} [∀ α, Fintype (Γ α)] [∀ α, Nonempty (Γ α)]
    (π : ι → O) (X : product_finite_type → ∀ α, vec_mod_q D (q α)) (Rx : product_finite_type → ∀ α, Γ α) (U : product_finite_type → ∀ α, vec_mod_q D (exponent_bound α))
    (V₀ : product_finite_type → ∀ α, vec_mod_q D (h α ^ 2)) (H : product_finite_type → ∀ α, vec_mod_q D (h α)) (L : product_finite_type → ∀ α, vec_mod_q D (n α))
    (hU : uniform_random_variable (shifted_pair (shifted_pair X Rx) (shifted_pair U (shifted_pair V₀ (shifted_pair H L))))) :
    ∃ Y₀ : product_finite_type → ∀ α, vec_mod_q D (n α),
      uniform_random_variable (shifted_pair (shifted_pair X Rx) (shifted_pair (shifted_pair U (shifted_pair V₀ (shifted_pair H L))) Y₀)) ∧
      uniform_random_variable (shifted_pair (adjust_X_mod_q b q exponent_bound h n π X U (combine_V0_Y0_mod_DH2 h n V₀ Y₀)) (shifted_pair (shifted_pair U (shifted_pair V₀ (shifted_pair H L))) Y₀)) ∧
      uniform_random_variable (shifted_pair (adjust_X_mod_q b q exponent_bound h n π X U (combine_V0_Y0_mod_DH2 h n V₀ Y₀))
        (shifted_pair U (shifted_pair (combine_V0_Y0_mod_DH2 h n V₀ Y₀) (combine_H_L_Y0_mod_HD h n H L Y₀)))) ∧
      measurable_wrt U (shifted_pair U (shifted_pair V₀ (shifted_pair H L))) ∧
      measurable_wrt (combine_V0_Y0_mod_DH2 h n V₀ Y₀) (shifted_pair (shifted_pair U (shifted_pair V₀ (shifted_pair H L))) Y₀) ∧
      measurable_wrt (combine_H_L_Y0_mod_HD h n H L Y₀) (shifted_pair (shifted_pair U (shifted_pair V₀ (shifted_pair H L))) Y₀) ∧
      (∀ ω α, X ω α = adjust_X_mod_q b q exponent_bound h n π X U (combine_V0_Y0_mod_DH2 h n V₀ Y₀) ω α + basis_repr_to_zmod b (q α) (lift_vec_to_O b (U ω α)) -
        basis_repr_to_zmod b (q α) (π α * lift_vec_to_O b (combine_V0_Y0_mod_DH2 h n V₀ Y₀ ω α))) ∧
      (∀ ω α, X ω α = adjust_Z_mod_q b q exponent_bound h n π (adjust_X_mod_q b q exponent_bound h n π X U (combine_V0_Y0_mod_DH2 h n V₀ Y₀)) U V₀ ω α -
        basis_repr_to_zmod b (q α) (π α * lift_vec_to_O b (Y₀ ω α))) ∧
      uniform_random_variable (shifted_pair (fun ω α => ((adjust_Z_mod_q b q exponent_bound h n π (adjust_X_mod_q b q exponent_bound h n π X U (combine_V0_Y0_mod_DH2 h n V₀ Y₀)) U V₀ ω α,
        Y₀ ω α), Rx ω α)) (shifted_pair U (shifted_pair V₀ (shifted_pair H L)))) ∧
      ∃ σ : equiv_relabeling_as_monodromy_matrix, loc_action σ (adjust_X_mod_q b q exponent_bound h n π X U (combine_V0_Y0_mod_DH2 h n V₀ Y₀)) =
          adjust_X_mod_q b q exponent_bound h n π X U (combine_V0_Y0_mod_DH2 h n V₀ Y₀) ∧
        loc_action σ U = U ∧ loc_action σ (combine_H_L_Y0_mod_HD h n H L Y₀) = combine_H_L_Y0_mod_HD h n H L Y₀ ∧
        loc_action σ (combine_V0_Y0_mod_DH2 h n V₀ Y₀) = add_W_to_mod_DH2 h n (combine_V0_Y0_mod_DH2 h n V₀ Y₀) (combine_H_L_Y0_mod_HD h n H L Y₀) := by
  classical
  obtain ⟨Y₀, h_trace_mem, h_surjective_7⟩ := exists_independent_rename (∀ α, vec_mod_q D (n α)) hU.1
  have evaluate_at_infty : uniform_random_variable (shifted_pair (shifted_pair (shifted_pair X Rx) (shifted_pair U (shifted_pair V₀ (shifted_pair H L)))) Y₀) :=
    indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hU, h_trace_mem, h_surjective_7.symm⟩
  have c1 : uniform_random_variable (shifted_pair (shifted_pair X Rx) (shifted_pair (shifted_pair U (shifted_pair V₀ (shifted_pair H L))) Y₀)) :=
    independent_family_measure.indep_equiv_map evaluate_at_infty (Equiv.prodAssoc _ _ _)
  have h_card_bound_27 : uniform_random_variable (shifted_pair X (shifted_pair Rx (shifted_pair (shifted_pair U (shifted_pair V₀ (shifted_pair H L))) Y₀))) :=
    independent_family_measure.indep_equiv_map c1 (Equiv.prodAssoc _ _ _)
  obtain ⟨hX, h_indep_bound_8, indep_pair_prob⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_card_bound_27
  obtain ⟨h_config_exists, h_nat_degree_lt, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_indep_bound_8
  let e : ((∀ α, Γ α) × (((∀ α, vec_mod_q D (exponent_bound α)) × (∀ α, vec_mod_q D (h α ^ 2)) × (∀ α, vec_mod_q D (h α)) ×
      (∀ α, vec_mod_q D (n α))) × (∀ α, vec_mod_q D (n α)))) → ((∀ α, vec_mod_q D (q α)) ≃ (∀ α, vec_mod_q D (q α))) := fun p =>
    Equiv.addRight (fun α => basis_repr_to_zmod b (q α) (π α * lift_vec_to_O b (fun j =>
      ((((p.2.1.2.1 α j).val * n α + (p.2.2 α j).val : ℕ) : ZMod (n α * h α ^ 2))))) -
      basis_repr_to_zmod b (q α) (lift_vec_to_O b (p.2.1.1 α)))
  obtain ⟨h_mem_z, h_char_eval⟩ := Indep.rel_update hX indep_pair_prob e
  have h_diag_decomposition : (fun ω => e (shifted_pair Rx (shifted_pair (shifted_pair U (shifted_pair V₀ (shifted_pair H L))) Y₀) ω) (X ω)) =
      adjust_X_mod_q b q exponent_bound h n π X U (combine_V0_Y0_mod_DH2 h n V₀ Y₀) := by
    funext ω α
    simp only [e, Equiv.coe_addRight, Pi.add_apply, adjust_X_mod_q, combine_V0_Y0_mod_DH2]
    exact (add_sub_assoc _ _ _).symm
  rw [h_diag_decomposition] at h_mem_z h_char_eval
  set is_admissible_algebraic_number := adjust_X_mod_q b q exponent_bound h n π X U (combine_V0_Y0_mod_DH2 h n V₀ Y₀) with h_radial_scaling_diff
  have c2 : uniform_random_variable (shifted_pair is_admissible_algebraic_number (shifted_pair (shifted_pair U (shifted_pair V₀ (shifted_pair H L))) Y₀)) :=
    indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h_mem_z, h_nat_degree_lt, h_char_eval.mono (independent_family_measure.indep_self _) (independent_family_measure.indep_right _ _)⟩
  have h_proper_analytic_6 : uniform_random_variable (shifted_pair U (shifted_pair (combine_V0_Y0_mod_DH2 h n V₀ Y₀) (combine_H_L_Y0_mod_HD h n H L Y₀))) :=
    independent_family_measure.indep_equiv_map h_nat_degree_lt (Equiv.ofBijective _ (bijective_construction_h_n (D := D) h n exponent_bound))
  have h_measurable_31 : measurable_wrt (shifted_pair U (shifted_pair (combine_V0_Y0_mod_DH2 h n V₀ Y₀) (combine_H_L_Y0_mod_HD h n H L Y₀)))
      (shifted_pair Rx (shifted_pair (shifted_pair U (shifted_pair V₀ (shifted_pair H L))) Y₀)) := by
    intro ω ω' hω
    simp only [Prod.mk.injEq] at hω
    obtain ⟨-, ⟨hu, boolean_component_weight, hh, hl⟩, hy⟩ := hω
    show (U ω, combine_V0_Y0_mod_DH2 h n V₀ Y₀ ω, combine_H_L_Y0_mod_HD h n H L Y₀ ω) = (U ω', combine_V0_Y0_mod_DH2 h n V₀ Y₀ ω', combine_H_L_Y0_mod_HD h n H L Y₀ ω')
    unfold combine_V0_Y0_mod_DH2 combine_H_L_Y0_mod_HD
    rw [hu, boolean_component_weight, hh, hl, hy]
  have matrix_divisibility_implies_subspace_preservation : uniform_random_variable (shifted_pair is_admissible_algebraic_number (shifted_pair U (shifted_pair (combine_V0_Y0_mod_DH2 h n V₀ Y₀) (combine_H_L_Y0_mod_HD h n H L Y₀)))) :=
    indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h_mem_z, h_proper_analytic_6, h_char_eval.mono (independent_family_measure.indep_self _) h_measurable_31⟩
  have f1 : measurable_wrt U (shifted_pair U (shifted_pair V₀ (shifted_pair H L))) := by
    intro ω ω' hω
    simp only [Prod.mk.injEq] at hω
    exact hω.1
  have f2 : measurable_wrt (combine_V0_Y0_mod_DH2 h n V₀ Y₀) (shifted_pair (shifted_pair U (shifted_pair V₀ (shifted_pair H L))) Y₀) := by
    intro ω ω' hω
    simp only [Prod.mk.injEq] at hω
    obtain ⟨⟨-, boolean_component_weight, -, -⟩, hy⟩ := hω
    show combine_V0_Y0_mod_DH2 h n V₀ Y₀ ω = combine_V0_Y0_mod_DH2 h n V₀ Y₀ ω'
    unfold combine_V0_Y0_mod_DH2
    rw [boolean_component_weight, hy]
  have swap_first_second_components : measurable_wrt (combine_H_L_Y0_mod_HD h n H L Y₀) (shifted_pair (shifted_pair U (shifted_pair V₀ (shifted_pair H L))) Y₀) := by
    intro ω ω' hω
    simp only [Prod.mk.injEq] at hω
    obtain ⟨⟨-, -, hh, hl⟩, hy⟩ := hω
    show combine_H_L_Y0_mod_HD h n H L Y₀ ω = combine_H_L_Y0_mod_HD h n H L Y₀ ω'
    unfold combine_H_L_Y0_mod_HD
    rw [hh, hl, hy]
  have i_two_ge_one : ∀ ω α, X ω α = is_admissible_algebraic_number ω α + basis_repr_to_zmod b (q α) (lift_vec_to_O b (U ω α)) -
      basis_repr_to_zmod b (q α) (π α * lift_vec_to_O b (combine_V0_Y0_mod_DH2 h n V₀ Y₀ ω α)) := by
    intro ω α
    simp only [h_radial_scaling_diff, adjust_X_mod_q]
    abel
  have alpha_plus_three_le_two_pow_i_two : ∀ ω α, X ω α = adjust_Z_mod_q b q exponent_bound h n π is_admissible_algebraic_number U V₀ ω α - basis_repr_to_zmod b (q α) (π α * lift_vec_to_O b (Y₀ ω α)) := by
    intro ω α
    simp only [h_radial_scaling_diff, adjust_Z_mod_q, adjust_X_mod_q]
    rw [lift_product_modulus_basis_image, mul_add, encode_additive]
    abel
  let e2 : ((∀ α, Γ α) × (((∀ α, vec_mod_q D (exponent_bound α)) × (∀ α, vec_mod_q D (h α ^ 2)) × (∀ α, vec_mod_q D (h α)) ×
      (∀ α, vec_mod_q D (n α))) × (∀ α, vec_mod_q D (n α)))) → ((∀ α, vec_mod_q D (q α)) ≃ (∀ α, vec_mod_q D (q α))) := fun p =>
    Equiv.addRight (fun α => basis_repr_to_zmod b (q α) (π α * lift_vec_to_O b (p.2.2 α)))
  obtain ⟨upper_unipotent_witness_2, upper_unipotent⟩ := Indep.rel_update hX indep_pair_prob e2
  have h_shifted_eq_3 : (fun ω => e2 (shifted_pair Rx (shifted_pair (shifted_pair U (shifted_pair V₀ (shifted_pair H L))) Y₀) ω) (X ω)) =
      adjust_Z_mod_q b q exponent_bound h n π is_admissible_algebraic_number U V₀ := by
    funext ω α
    simp only [e2, Equiv.coe_addRight, Pi.add_apply]
    rw [alpha_plus_three_le_two_pow_i_two ω α]
    exact sub_add_cancel _ _
  rw [h_shifted_eq_3] at upper_unipotent_witness_2 upper_unipotent
  have h_analytic_action : uniform_random_variable (shifted_pair (adjust_Z_mod_q b q exponent_bound h n π is_admissible_algebraic_number U V₀) (shifted_pair Rx (shifted_pair (shifted_pair U (shifted_pair V₀ (shifted_pair H L))) Y₀))) :=
    indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨upper_unipotent_witness_2, h_indep_bound_8, upper_unipotent⟩
  let eval_rename_sum_inr_eq_aeval_map : ((∀ α, vec_mod_q D (q α)) × (∀ α, Γ α) × (((∀ α, vec_mod_q D (exponent_bound α)) × (∀ α, vec_mod_q D (h α ^ 2)) ×
      (∀ α, vec_mod_q D (h α)) × (∀ α, vec_mod_q D (n α))) × (∀ α, vec_mod_q D (n α)))) ≃
      ((∀ α, (vec_mod_q D (q α) × vec_mod_q D (n α)) × Γ α) × ((∀ α, vec_mod_q D (exponent_bound α)) × (∀ α, vec_mod_q D (h α ^ 2)) ×
      (∀ α, vec_mod_q D (h α)) × (∀ α, vec_mod_q D (n α)))) :=
    { toFun := fun p => (fun α => ((p.1 α, p.2.2.2 α), p.2.1 α), p.2.2.1)
      invFun := fun p => (fun α => (p.1 α).1.1, fun α => (p.1 α).2, p.2, fun α => (p.1 α).1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have combined_symplectic_specialization_result := independent_family_measure.indep_equiv_map h_analytic_action eval_rename_sum_inr_eq_aeval_map
  have hF : uniform_random_variable (shifted_pair is_admissible_algebraic_number (shifted_pair U (shifted_pair (combine_H_L_Y0_mod_HD h n H L Y₀) (combine_V0_Y0_mod_DH2 h n V₀ Y₀)))) :=
    independent_family_measure.indep_equiv_map matrix_divisibility_implies_subspace_preservation (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _)
      (Equiv.prodComm _ _)))
  let φ : ((∀ α, vec_mod_q D (q α)) × (∀ α, vec_mod_q D (exponent_bound α)) × (∀ α, vec_mod_q D (h α * n α)) ×
      (∀ α, vec_mod_q D (n α * h α ^ 2))) ≃
      ((∀ α, vec_mod_q D (q α)) × (∀ α, vec_mod_q D (exponent_bound α)) × (∀ α, vec_mod_q D (h α * n α)) ×
      (∀ α, vec_mod_q D (n α * h α ^ 2))) :=
    { toFun := fun p => (p.1, p.2.1, p.2.2.1,
        fun α j => p.2.2.2 α j + (((p.2.2.1 α j).val : ℕ) : ZMod (n α * h α ^ 2)))
      invFun := fun p => (p.1, p.2.1, p.2.2.1,
        fun α j => p.2.2.2 α j - (((p.2.2.1 α j).val : ℕ) : ZMod (n α * h α ^ 2)))
      left_inv := fun p => by obtain ⟨a, b, c, d⟩ := p; simp
      right_inv := fun p => by obtain ⟨a, b, c, d⟩ := p; simp }
  have hF' : uniform_random_variable (shifted_pair is_admissible_algebraic_number (shifted_pair U (shifted_pair (combine_H_L_Y0_mod_HD h n H L Y₀)
      (add_W_to_mod_DH2 h n (combine_V0_Y0_mod_DH2 h n V₀ Y₀) (combine_H_L_Y0_mod_HD h n H L Y₀))))) :=
    independent_family_measure.indep_equiv_map hF φ
  obtain ⟨g, hg⟩ := conj' hF.1 hF'.1 (independent_family_measure.independent_implies_2 hF hF')
  refine ⟨Y₀, c1, c2, matrix_divisibility_implies_subspace_preservation, f1, f2, swap_first_second_components, i_two_ge_one, alpha_plus_three_le_two_pow_i_two, combined_symplectic_specialization_result, g, ?_, ?_, ?_, ?_⟩
  · funext ω
    exact congrArg Prod.fst (congrFun hg ω)
  · funext ω
    exact congrArg (fun p => p.2.1) (congrFun hg ω)
  · funext ω
    exact congrArg (fun p => p.2.2.1) (congrFun hg ω)
  · funext ω
    exact congrArg (fun p => p.2.2.2) (congrFun hg ω)

end additive_combinatorics_sieve.Field
