module
public import Proofs.fiber_counting_field_sieve
public import Proofs.projection_contraction_props
public import Proofs.reduction_modulo_prime_power
public import Proofs.repr_coefficient_house_bound
public import Proofs.measure_lift_carry_bounds
public import Proofs.additive_comb_sieve
public import Proofs.outer_measure_properties
public import Proofs.event_probability_bounds

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem field_reduction_single (w : main_construction_data_additive_combinatorics_sieve L) {q : ℕ} [NeZero q] {β : L ≃ₐ[ℚ] L} {X : product_finite_type → vec_mod_q w.D q} (hX : uniform_random_variable X)
    {Δ : Type} {Z : product_finite_type → Δ} (hXZ : Indep X Z) (infinite_place_coefficient_data : Δ → 𝓞 L) {b : ℝ}
    (hκ : ∀ c, (Fintype.card w.D : ℝ) * (basis_repr_max_nat_abs (w.basis_poly_term β) (infinite_place_coefficient_data c) : ℝ) ≤ b) {P : Nat.Primes} (hP : P ∈ w.multiplicative_submultiplicative)
    (n : ℕ) [NeZero ((P : ℕ) ^ n)] :
    ∃ E : product_finite_type → ZMod ((P : ℕ) ^ n), uniform_random_variable E ∧ Indep E Z ∧
      probability_x (fun o => E o ≠ w.sieve_map_definition P n (w.twisted_module_map β X o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q ∧
      probability_x (fun o => E o + w.sieve_map_definition P n (infinite_place_coefficient_data (Z o)) ≠ w.sieve_map_definition P n (w.twisted_module_map β (w.elementary_row_map β X (infinite_place_coefficient_data ∘ Z)) o)) ≤
        (((P : ℕ) ^ n : ℕ) : ℝ) / q + b / q := by
  obtain ⟨E₀, h_disjoint_surj_4⟩ := main_construction_data_additive_combinatorics_sieve.v_mod_p_reduction w hP (n := n) (β := β) hX
  obtain ⟨E, trunc_error_bound, h_eisenstein_data, h_coord_pair⟩ := sieve_projection_bounds.exists_uniform_disagreeing (V := fun o => w.sieve_map_definition P n (w.twisted_module_map β X o)) hXZ
    (fun ω ω' h => by simp only [main_construction_data_additive_combinatorics_sieve.twisted_module_map, h]) h_disjoint_surj_4.1
  have h_indep_29 : Indep E Z := modular_update_probability.indep_of_measurable_right (Y := E) h_eisenstein_data (fun ω ω' h => congrArg Prod.fst h)
  have hE : probability_x (fun o => E o ≠ w.sieve_map_definition P n (w.twisted_module_map β X o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q := le_trans h_coord_pair h_disjoint_surj_4.2
  refine ⟨E, trunc_error_bound, h_indep_29, hE, ?_⟩
  obtain ⟨orthogonal_pair_l⟩ : Nonempty product_finite_type := inferInstance
  have hd : (0 : ℝ) < Fintype.card w.D := by exact_mod_cast w.card_D_pos
  have hb : 0 ≤ b := le_trans (by positivity) (hκ (Z orthogonal_pair_l))
  have hB : ∀ o, basis_repr_max_nat_abs (w.basis_poly_term β) ((infinite_place_coefficient_data ∘ Z) o) ≤ ⌊b / Fintype.card w.D⌋₊ := fun o =>
    Nat.le_floor (by rw [le_div_iff₀ hd, mul_comm]; exact hκ (Z o))
  have d_le_b : (Fintype.card w.D : ℝ) * (⌊b / Fintype.card w.D⌋₊ : ℕ) ≤ b := by
    have h1 := Nat.floor_le (div_nonneg hb hd.le)
    calc (Fintype.card w.D : ℝ) * (⌊b / Fintype.card w.D⌋₊ : ℕ) ≤ Fintype.card w.D * (b / Fintype.card w.D) :=
          mul_le_mul_of_nonneg_left h1 hd.le
      _ = b := by field_simp
  have hw := lift_carry_failure_bound (w.basis_poly_term β) hX (t := infinite_place_coefficient_data ∘ Z)
    (modular_update_probability.indep_of_measurable_left (Y := infinite_place_coefficient_data ∘ Z) hXZ (fun ω ω' h => by simp only [Function.comp_apply, h])) hB
  have hw' := le_trans hw (div_le_div_of_nonneg_right d_le_b (Nat.cast_nonneg q))
  refine le_trans (modular_update_probability.measure_subadditivity_union (B := fun o => E o ≠ w.sieve_map_definition P n (w.twisted_module_map β X o))
    (C := fun o => lift_vec_to_O (w.basis_poly_term β) (add_basis_repr_to_zmod (w.basis_poly_term β) (X o) ((infinite_place_coefficient_data ∘ Z) o)) ≠ lift_vec_to_O (w.basis_poly_term β) (X o) + (infinite_place_coefficient_data ∘ Z) o) ?_)
    (add_le_add hE hw')
  intro o hB' hC hA
  apply hA
  push_neg at hB' hC
  simp only [main_construction_data_additive_combinatorics_sieve.twisted_module_map, main_construction_data_additive_combinatorics_sieve.elementary_row_map, Function.comp_apply] at hB' hC ⊢
  rw [hC, hB']
  simp only [w.sieve_map_unfold hP, map_add]

theorem field_reduction_pair (w : main_construction_data_additive_combinatorics_sieve L) {q q' : ℕ} [NeZero q] [NeZero q'] {β : L ≃ₐ[ℚ] L}
    {X : product_finite_type → vec_mod_q w.D q} {Y' : product_finite_type → vec_mod_q w.D q'} (hXY : uniform_random_variable (shifted_pair X Y')) {P : Nat.Primes} (hP : P ∈ w.multiplicative_submultiplicative)
    (n : ℕ) [NeZero ((P : ℕ) ^ n)] :
    ∃ E h_field_reduction : product_finite_type → ZMod ((P : ℕ) ^ n), uniform_random_variable (shifted_pair E h_field_reduction) ∧
      probability_x (fun o => E o ≠ w.sieve_map_definition P n (w.twisted_module_map β X o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q ∧
      probability_x (fun o => h_field_reduction o ≠ w.sieve_map_definition P n (w.twisted_module_map β Y' o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q' ∧
      probability_x (fun o => E o + h_field_reduction o ≠ w.sieve_map_definition P n (w.twisted_module_map β (w.elementary_row_map β X (w.twisted_module_map β Y')) o)) ≤
        (((P : ℕ) ^ n : ℕ) : ℝ) / q + (((P : ℕ) ^ n : ℕ) : ℝ) / q' + (Fintype.card w.D : ℝ) * q' / q := by
  obtain ⟨hX, hY, h_prob_indep⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hXY
  obtain ⟨F₀, hF₀⟩ := main_construction_data_additive_combinatorics_sieve.v_mod_p_reduction w hP (n := n) (β := β) hY
  obtain ⟨h_field_reduction, h_prob_bound_11, h_fourth_component_2, equidistributed_minimizing⟩ := sieve_projection_bounds.exists_uniform_disagreeing (V := fun o => w.sieve_map_definition P n (w.twisted_module_map β Y' o))
    h_prob_indep.symm (fun ω ω' h => by simp only [main_construction_data_additive_combinatorics_sieve.twisted_module_map, h]) hF₀.1
  obtain ⟨E₀, h_disjoint_surj_4⟩ := main_construction_data_additive_combinatorics_sieve.v_mod_p_reduction w hP (n := n) (β := β) hX
  obtain ⟨E, trunc_error_bound, h_eisenstein_data, h_coord_pair⟩ := sieve_projection_bounds.exists_uniform_disagreeing (V := fun o => w.sieve_map_definition P n (w.twisted_module_map β X o))
    h_fourth_component_2.symm (fun ω ω' h => by simp only [main_construction_data_additive_combinatorics_sieve.twisted_module_map, h]) h_disjoint_surj_4.1
  have hind : Indep E h_field_reduction :=
    modular_update_probability.indep_of_measurable_left (Y := h_field_reduction) (modular_update_probability.indep_of_measurable_right (Y := E) h_eisenstein_data (fun ω ω' h => congrArg Prod.fst h))
      (fun ω ω' h => congrArg Prod.fst h)
  have hE : probability_x (fun o => E o ≠ w.sieve_map_definition P n (w.twisted_module_map β X o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q := le_trans h_coord_pair h_disjoint_surj_4.2
  have h_winding_integral : probability_x (fun o => h_field_reduction o ≠ w.sieve_map_definition P n (w.twisted_module_map β Y' o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q' :=
    le_trans equidistributed_minimizing hF₀.2
  refine ⟨E, h_field_reduction, indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨trunc_error_bound, h_prob_bound_11, hind⟩, hE, h_winding_integral, ?_⟩
  have hw := lift_carry_failure_bound (w.basis_poly_term β) hX (t := w.twisted_module_map β Y')
    (modular_update_probability.indep_of_measurable_left (Y := w.twisted_module_map β Y') h_prob_indep (fun ω ω' h => by simp only [main_construction_data_additive_combinatorics_sieve.twisted_module_map, h]))
    (B := q') (fun o => w.norm_bound_by_q β (Y' o))
  have h2 : probability_x (fun o => h_field_reduction o ≠ w.sieve_map_definition P n (w.twisted_module_map β Y' o) ∨
      lift_vec_to_O (w.basis_poly_term β) (add_basis_repr_to_zmod (w.basis_poly_term β) (X o) (w.twisted_module_map β Y' o)) ≠ lift_vec_to_O (w.basis_poly_term β) (X o) + w.twisted_module_map β Y' o) ≤
      (((P : ℕ) ^ n : ℕ) : ℝ) / q' + (Fintype.card w.D : ℝ) * q' / q :=
    le_trans (modular_update_probability.measure_subadditivity_union (fun o h1 h2 h => h.elim h1 h2)) (add_le_add h_winding_integral hw)
  refine le_trans (modular_update_probability.measure_subadditivity_union (B := fun o => E o ≠ w.sieve_map_definition P n (w.twisted_module_map β X o))
    (C := fun o => h_field_reduction o ≠ w.sieve_map_definition P n (w.twisted_module_map β Y' o) ∨
      lift_vec_to_O (w.basis_poly_term β) (add_basis_repr_to_zmod (w.basis_poly_term β) (X o) (w.twisted_module_map β Y' o)) ≠ lift_vec_to_O (w.basis_poly_term β) (X o) + w.twisted_module_map β Y' o) ?_) ?_
  · intro o hB hC hA
    apply hA
    push_neg at hB hC
    simp only [main_construction_data_additive_combinatorics_sieve.twisted_module_map, main_construction_data_additive_combinatorics_sieve.elementary_row_map] at hB hC ⊢
    rw [hC.2, hB, hC.1]
    simp only [w.sieve_map_unfold hP, map_add]
  · linarith

end additive_combinatorics_sieve.Field.field_galois_approximation
