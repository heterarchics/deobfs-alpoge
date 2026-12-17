module
public import Proofs.field_extension_transfer

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.Field
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module
open Fintype (card)

section Bounds
variable {G : ℕ → ℕ}

private lemma frame_growth_lower_bound (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b + 2 ≤ G b :=
  calc b + 2 = (b + 2) ^ 1 := (pow_one _).symm
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

private lemma iterate_succ_le (hG : good_function_structure_probabilistic_independence_bounds G) (i b : ℕ) : G^[i] b ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  have := frame_growth_lower_bound hG (G^[i] b)
  omega

private lemma iterate_monotone_in_exponent_height_bounds_transfer (hG : good_function_structure_probabilistic_independence_bounds G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : G^[i] b ≤ G^[j] b' :=
  ((hG.1.iterate i) hb).trans (monotone_nat_of_le_succ (fun k => iterate_succ_le hG k b') hij)

private lemma iterate_G_closure_under_ops (hG : good_function_structure_probabilistic_independence_bounds G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b ∧ x ^ y ≤ G^[i + 1] b ∧ G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  set m := G^[i] b
  have house_pow_le_pow_house : x ^ y ≤ G m := calc
    x ^ y ≤ (m + 2) ^ y := Nat.pow_le_pow_left (by omega) y
    _ ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G m := hG.2 m
  have hsq : (m + 2) * (m + 2) ≤ G m := calc
    (m + 2) * (m + 2) = (m + 2) ^ 2 := (sq _).symm
    _ ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G m := hG.2 m
  exact ⟨by nlinarith, (Nat.mul_le_mul hx hy).trans (by nlinarith), house_pow_le_pow_house, hG.1 hx⟩

private lemma le_pow_two_mono (hG : good_function_structure_probabilistic_independence_bounds G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j) : x ≤ G^[j] b :=
  hx.trans (iterate_monotone_in_exponent_height_bounds_transfer hG hij le_rfl)

end Bounds

section approximation_condition_weighted_triple_approximation

private lemma integrality_degree_monotone_polynomial_homogenization_lift {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : main_estimates_and_descent g P) (hg : g ≤ g') :
    main_estimates_and_descent g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private lemma approximation_monotone_in_degree_approximation_ring_operations {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : bounded_dependence_with_constant g y x)
    (hg : g ≤ g') : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, h0, hb, hH⟩ := h
  exact ⟨H, h0, integrality_degree_monotone_polynomial_homogenization_lift hb hg, hH⟩

private lemma monotone_finite_field_bound {τ K : Type} [Field K] {y : τ → K} {S : Finset K} {g g' : ℕ} (h : bounded_family_operations g y S) (hg : g ≤ g') :
    bounded_family_operations g' y S :=
  ⟨h.1.trans hg, fun x hx => approximation_monotone_in_degree_approximation_ring_operations (h.2 x hx) hg⟩

private lemma generating_set_subset {τ K : Type} [Field K] {y : τ → K} {S T : Finset K} {g : ℕ} (h : bounded_family_operations g y S) (hT : T ⊆ S) :
    bounded_family_operations g y T :=
  ⟨(Finset.card_le_card hT).trans h.1, fun x hx => h.2 x (hT hx)⟩

private lemma generating_set_union_parametrized_height_bounds_3 {τ K : Type} [Field K] [DecidableEq K] {y : τ → K} {S T : Finset K} {g g' : ℕ}
    (hS : bounded_family_operations g y S) (hT : bounded_family_operations g' y T) : bounded_family_operations (g + g') y (S ∪ T) := by
  refine ⟨(Finset.card_union_le _ _).trans (Nat.add_le_add hS.1 hT.1), fun x hx => ?_⟩
  rcases Finset.mem_union.1 hx with h | h
  exacts [approximation_monotone_in_degree_approximation_ring_operations (hS.2 x h) (Nat.le_add_right _ _), approximation_monotone_in_degree_approximation_ring_operations (hT.2 x h) (Nat.le_add_left _ _)]

private lemma sat_mono_in_g {g g' : ℕ} {X : transcendence_data_diophantine_approximation_framework_2} {τ γ ι : Type} [Fintype τ] [Fintype γ] [Fintype ι] {y : τ → X.K}
    {c : γ → X.K} {w : ι → X.K} (h : basis_structure g X y c w) (hg : g ≤ g') : basis_structure g' X y c w :=
  ⟨h.indep, h.base, h.top, h.card_le.trans hg, fun j => approximation_monotone_in_degree_approximation_ring_operations (h.size.1 j) hg,
    fun l => approximation_monotone_in_degree_approximation_ring_operations (h.size.2.1 l) hg, fun i => approximation_monotone_in_degree_approximation_ring_operations (h.size.2.2 i) hg⟩

private lemma bounded_monotone_params {σ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r : ℝ} {t : σ → F}
    (h : height_bound_exists_diophantine_approximation_framework_2 e r t) (he : e ≤ e') : height_bound_exists_diophantine_approximation_framework_2 e' r t := by
  obtain ⟨H, h0, hd, hc, hH⟩ := h
  exact ⟨H, h0, hd.trans he, hc, hH⟩

end approximation_condition_weighted_triple_approximation

section Values
variable {K F : Type} [Field K] [Field F]

private lemma val_agrees_with_phi_valuation_filtration_derivatives (z : valuation_data_diophantine_approximation_framework_2 K F) {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  unfold valuation_data_diophantine_approximation_framework_2.val; simp [h]

private lemma valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations (z : valuation_data_diophantine_approximation_framework_2 K F) : z.val 0 = 0 := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives z (zero_mem _)]; exact map_zero z.φ

private lemma valuation_maps_one_to_one_valuation_ring_hom_and_derivations (z : valuation_data_diophantine_approximation_framework_2 K F) : z.val 1 = 1 := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives z (one_mem _)]; exact map_one z.φ

private lemma val_ne_zero_2 (z : valuation_data_diophantine_approximation_framework_2 K F) {y : K} (hy : y ≠ 0) (h : y ∈ z.A) (h' : y⁻¹ ∈ z.A) : z.val y ≠ 0 := by
  have key : z.φ ⟨y, h⟩ * z.φ ⟨y⁻¹, h'⟩ = 1 := by
    rw [← map_mul, ← map_one z.φ]; congr 1; exact Subtype.ext (mul_inv_cancel₀ hy)
  rw [val_agrees_with_phi_valuation_filtration_derivatives z h]; exact left_ne_zero_of_mul_eq_one key

end Values

private lemma nonzero_vector_implies_nonzero_component_parametrized_height_bounds_3 {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    {d : ι → Derivation ℚ K K} {v : ι → K} (h : wronskian_determinant_diophantine_approximation_framework_2_2 d v ≠ 0) (i : ι) : v i ≠ 0 := by
  intro hi
  apply h
  unfold wronskian_determinant_diophantine_approximation_framework_2_2
  exact Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [hi]

private lemma height_nonneg_height_reduction_main_theorem {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma log_abs_discriminant_nonneg_iterate_growth_and_height_nonneg (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero (K := F)))

private lemma auxiliary_finiteness_and_height_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (gate : field_diophantine_bound G) {g : ℕ} {X : transcendence_data_diophantine_approximation_framework_2} {τ γ μ : Type}
    [Fintype τ] [Fintype γ] [Fintype μ] {y : τ → X.K} {c : γ → X.K} {w : μ → X.K} (hS : basis_structure g X y c w)
    (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K) (hB : card B ≤ g) (hξ : ∀ β i, bounded_dependence_with_constant g y (ξ β i))
    (kernel_nonzero : ∀ β, wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ξ β) ≠ 0) :
    ∃ 𝒢 : Finset X.K, bounded_family_operations (G g) y 𝒢 ∧ ∀ (g₁ : ℕ) (δ C : ℝ), g ≤ g₁ → 1 ≤ g₁ * δ → C ≤ g₁ →
      ∀ (F : Type) [Field F] [NumberField F] (g₂ : ℕ) (r : ℝ), g₁ + finrank ℚ F ≤ g₂ → 1 ≤ g₂ * r →
        ∀ (z : valuation_data_diophantine_approximation_framework_2 X.K F) (J : ℝ), (∀ f ∈ 𝒢, f ∈ z.A) → G g₂ * (1 + Real.log |(discr F : ℝ)|) ≤ J →
          (∀ j, G g₂ * ht (z.val (c j)) ≤ J) → (∀ f ∈ 𝒢, ht (z.val f) ≤ C * J) → ∀ a b,
          δ * finrank ℚ F * J ≤ height_sum_diophantine_approximation_framework_2_2 (fun β => z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
          height_bound_exists_diophantine_approximation_framework_2 (G g₁) (r * J) fun i => z.val (X.T i) := by
  rcases Nat.eq_zero_or_pos X.s with hs | hs
  · refine ⟨∅, ⟨by simp, by simp⟩, ?_⟩
    intro g₁ δ C _ hδ _ F _ _ g₂ r _ _ z J _ left_kernel_of_one_minus_eps _ _ a b hle
    have : IsEmpty (Fin X.s) := by rw [hs]; infer_instance
    have h1 : (fun β => z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ξ β))) = fun _ => 1 := by
      funext β; rw [wronskian_determinant_diophantine_approximation_framework_2_2, Matrix.det_isEmpty, valuation_maps_one_to_one_valuation_ring_hom_and_derivations]
    have h0 : height_sum_diophantine_approximation_framework_2_2 (fun _ : B => (1 : F)) (fun β i => z.val (ξ β i)) a b = 0 := by simp [height_sum_diophantine_approximation_framework_2_2]
    rw [h1, h0] at hle
    have hg₁ : (0 : ℝ) ≤ g₁ := Nat.cast_nonneg _
    have h_delta_nonneg : 0 < δ := by
      by_contra h
      have := mul_nonpos_of_nonneg_of_nonpos hg₁ (not_lt.1 h)
      linarith
    have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have term_wzxwjk : (2 : ℝ) ≤ G g₂ := by exact_mod_cast (by omega : 2 ≤ g₂ + 2).trans (frame_growth_lower_bound hG g₂)
    have j_squared_eq_neg_one : 0 < J := lt_of_lt_of_le (mul_pos (by linarith) (by linarith [log_abs_discriminant_nonneg_iterate_growth_and_height_nonneg F])) left_kernel_of_one_minus_eps
    have := mul_pos (mul_pos h_delta_nonneg hd) j_squared_eq_neg_one
    linarith
  · exact gate g X τ γ μ y c w hS hs B ξ hB hξ kernel_nonzero

private lemma inf_step_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (g : ℕ) :
    (G g + G g * G (G g) * (g + 1)) * (2 * (g + 1)) ≤ G^[6] g ∧
    G g + G (G g) + G (g + g * (g + 1) ^ g) + G (G (g + g * (g + 1) ^ g)) + (2 * (g * g + g) + G g) ≤ G^[8] g ∧
    g + g * (g + 1) ^ g + 2 * (g + 1) + G (G (g + g * (g + 1) ^ g)) * (g + 1) ≤ G^[8] g := by
  have relative_measure_of_cell_submodule : ∀ k, g ≤ G^[k] g := fun k => le_pow_two_mono hG (i := 0) (le_refl g) (Nat.zero_le k)
  have l1 : g + 1 ≤ G^[1] g := by have := frame_growth_lower_bound hG g; exact (by omega : g + 1 ≤ g + 2).trans this
  have l_sq_le_g : ∀ k, 1 ≤ k → G g ≤ G^[k] g := fun k hk => le_pow_two_mono hG (i := 1) (le_refl (G g)) hk
  have q_times_H1_times_exp_le_H1_pi : G (G g) ≤ G^[2] g := le_rfl
  have H1_pi_plus_terms_le_exp_T : g + g * (g + 1) ^ g ≤ G^[4] g :=
    (iterate_G_closure_under_ops hG (relative_measure_of_cell_submodule 3) (iterate_G_closure_under_ops hG (relative_measure_of_cell_submodule 2) (iterate_G_closure_under_ops hG l1 (relative_measure_of_cell_submodule 1)).2.2.1).2.1).1
  have cp_log_q_times_H1_pi_le_q_times : G (G (g + g * (g + 1) ^ g)) ≤ G^[6] g := (iterate_G_closure_under_ops hG (iterate_G_closure_under_ops hG H1_pi_plus_terms_le_exp_T H1_pi_plus_terms_le_exp_T).2.2.2 (iterate_G_closure_under_ops hG H1_pi_plus_terms_le_exp_T H1_pi_plus_terms_le_exp_T).2.2.2).2.2.2
  refine ⟨?_, ?_, ?_⟩
  · have a2 := (iterate_G_closure_under_ops hG (iterate_G_closure_under_ops hG (l_sq_le_g 2 (by omega)) q_times_H1_times_exp_le_H1_pi).2.1 (le_pow_two_mono hG l1 (by omega : 1 ≤ 3))).2.1
    have a3 := (iterate_G_closure_under_ops hG (l_sq_le_g 4 (by omega)) a2).1
    have a_le_t_minus_invR_times_J_with_Q := (iterate_G_closure_under_ops hG (le_pow_two_mono hG l1 (by omega : 1 ≤ 4)) (le_pow_two_mono hG l1 (by omega : 1 ≤ 4))).1
    have ackermann_bound_by_A := (iterate_G_closure_under_ops hG a3 a_le_t_minus_invR_times_J_with_Q).2.1
    convert ackermann_bound_by_A using 2; ring
  · have a1 := (iterate_G_closure_under_ops hG (l_sq_le_g 2 (by omega)) q_times_H1_times_exp_le_H1_pi).1
    have a3 := (iterate_G_closure_under_ops hG (le_pow_two_mono hG a1 (by omega : 3 ≤ 5)) (iterate_G_closure_under_ops hG H1_pi_plus_terms_le_exp_T H1_pi_plus_terms_le_exp_T).2.2.2).1
    have a_le_t_minus_invR_times_J_with_Q := (iterate_G_closure_under_ops hG a3 cp_log_q_times_H1_pi_le_q_times).1
    have product_le_exponential := (iterate_G_closure_under_ops hG (iterate_G_closure_under_ops hG (relative_measure_of_cell_submodule 1) (relative_measure_of_cell_submodule 1)).2.1 (relative_measure_of_cell_submodule 2)).1
    have complex_expression_le_bound := (iterate_G_closure_under_ops hG (iterate_G_closure_under_ops hG product_le_exponential product_le_exponential).1 (l_sq_le_g 4 (by omega))).1
    have c1 := (iterate_G_closure_under_ops hG a_le_t_minus_invR_times_J_with_Q (le_pow_two_mono hG complex_expression_le_bound (by omega : 5 ≤ 7))).1
    convert c1 using 2; ring
  · have a2 := (iterate_G_closure_under_ops hG (le_pow_two_mono hG H1_pi_plus_terms_le_exp_T (by omega : 4 ≤ 6)) (le_pow_two_mono hG (iterate_G_closure_under_ops hG l1 l1).1 (by omega : 2 ≤ 6))).1
    have a3 := (iterate_G_closure_under_ops hG cp_log_q_times_H1_pi_le_q_times (le_pow_two_mono hG l1 (by omega : 1 ≤ 6))).2.1
    have a_le_t_minus_invR_times_J_with_Q := (iterate_G_closure_under_ops hG a2 a3).1
    convert a_le_t_minus_invR_times_J_with_Q using 2; ring

theorem field_prop_lift_preserves_field_extension_transfer_11 : field_prop_lift_preserves_field_extension_transfer_9 := by
  intro compare G G' hL intro_hypothesis_2 bounded_degree_polynomial_representation_height_integrality_etal contraction gate g X τ γ μ _ _ _ y c w hS K₀ _ _ hfg ι n shift_deriv T₀ hT B _ u
    hnB hu hj
  classical
  have hG := hL.1
  have hcard := hS.card_le
  have h_g_dominates : g + 2 ≤ G^[1] g := frame_growth_lower_bound hG g
  let E : alg_indep_data_algebraic_independence_bounding := { K := X.K, τ := τ, y := y, indep := hS.indep }
  obtain ⟨ψ, S, h_psi_prop_4, hFc, h_subset, h_cover_4, hcon⟩ := contraction g X τ γ μ y c w hS K₀ hfg ι n shift_deriv T₀ hT B u hnB hu hj
  have formally_smooth : bounded_family_operations (G g) y S := generating_set_subset hFc h_cover_4
  obtain ⟨h_representation_2, spectrum_map_composition_2, hR1⟩ := bounded_degree_polynomial_representation_height_integrality_etal E (G g) γ c S
    ⟨by change card τ ≤ G^[1] g; omega, by change card γ ≤ G^[1] g; omega,
      fun j => approximation_monotone_in_degree_approximation_ring_operations (hS.size.1 j) (by change g ≤ G^[1] g; omega)⟩ formally_smooth
    (fun f hf => hS.base ▸ h_subset f hf)
  let B' := {p : B × (Fin X.s → Fin n) // wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ι ∘ u p.1 ∘ p.2) ≠ 0}
  let ξ : B' → Fin X.s → X.K := fun p => ι ∘ u p.1.1 ∘ p.1.2
  have h_pos_zero_two := inf_step_bound hG g
  set g_at_base := g + g * (g + 1) ^ g
  have h_norm_ne_zero_5 : g ≤ g_at_base := Nat.le_add_right _ _
  have hB' : card B' ≤ g_at_base := by
    refine (Fintype.card_subtype_le _).trans ?_
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have h1 : n ^ X.s ≤ (g + 1) ^ g := (Nat.pow_le_pow_left (by omega) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
    have h2 : card B ≤ g := by omega
    calc card B * n ^ X.s ≤ g * (g + 1) ^ g := Nat.mul_le_mul h2 h1
      _ ≤ g_at_base := Nat.le_add_left _ _
  obtain ⟨h_height_bound_25, hFg, hgate⟩ := auxiliary_finiteness_and_height_bound hG gate (sat_mono_in_g hS h_norm_ne_zero_5) B' ξ hB'
    (fun β i => approximation_monotone_in_degree_approximation_ring_operations (hu _ _) h_norm_ne_zero_5) (fun β => β.2)
  have g_at_base_le : g_at_base ≤ G g_at_base := by have := frame_growth_lower_bound hG g_at_base; omega
  obtain ⟨bounded_degree_representation, zmod_two_2, valuation_compat⟩ := bounded_degree_polynomial_representation_height_integrality_etal E (G g_at_base) (γ ⊕ μ) (Sum.elim c w) h_height_bound_25
    ⟨by change card τ ≤ G g_at_base; omega, by rw [Fintype.card_sum]; omega, fun l => by
      rcases l with j | l
      exacts [approximation_monotone_in_degree_approximation_ring_operations (hS.size.1 j) (by omega), approximation_monotone_in_degree_approximation_ring_operations (hS.size.2.1 l) (by omega)]⟩ hFg
    (fun f _ => by rw [hS.top]; exact IntermediateField.mem_top)
  let V : Finset X.K := Finset.univ.image (fun q : B × Fin n => ι (u q.1 q.2)) ∪
    Finset.univ.image (fun a => ι (wronskian_determinant_diophantine_approximation_framework_2_2 shift_deriv (u a)))
  have deriv_u_eq_one : ∀ a i, ι (u a i) ∈ V := fun a i => Finset.mem_union_left _
    (Finset.mem_image_of_mem (fun q : B × Fin n => ι (u q.1 q.2)) (Finset.mem_univ (a, i)))
  have h_pullback_ideal : ∀ a, ι (wronskian_determinant_diophantine_approximation_framework_2_2 shift_deriv (u a)) ∈ V := fun a => Finset.mem_union_right _
    (Finset.mem_image_of_mem (fun a => ι (wronskian_determinant_diophantine_approximation_framework_2_2 shift_deriv (u a))) (Finset.mem_univ a))
  have main_result_instance_witt_vector_weight_filtration : ∀ x ∈ V, bounded_dependence_with_constant g y x := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h <;> obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 h
    exacts [hu q.1 q.2, (hj q).2]
  have hVc : V.card ≤ g * g + g := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_image_le).trans ?_)
      ((Finset.card_image_le).trans ?_))
    · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      exact Nat.mul_le_mul (by omega) (by omega)
    · rw [Finset.card_univ]; omega
  have h_main_7 : bounded_family_operations (2 * (g * g + g) + G g) y (V ∪ V.image (·⁻¹)) := by
    refine ⟨(Finset.card_union_le _ _).trans (by have := Finset.card_image_le (s := V) (f := (·⁻¹)); omega),
      fun x hx => ?_⟩
    rcases Finset.mem_union.1 hx with h | h
    · exact approximation_monotone_in_degree_approximation_ring_operations (main_result_instance_witt_vector_weight_filtration x h) (by omega)
    · obtain ⟨x, hxV, rfl⟩ := Finset.mem_image.1 h
      exact approximation_monotone_in_degree_approximation_ring_operations (intro_hypothesis_2.1 E g x x (main_result_instance_witt_vector_weight_filtration x hxV) (main_result_instance_witt_vector_weight_filtration x hxV)).2.2.2.1 (by omega)
  set g₁ := g_at_base + 2 * (g + 1) + G (G g_at_base) * (g + 1)
  have h_extra_24 : G g + G (G g) + G g_at_base + G (G g_at_base) + (2 * (g * g + g) + G g) ≤ G' g :=
    h_pos_zero_two.2.1.trans ((iterate_monotone_in_exponent_height_bounds_transfer hG (by omega : 8 ≤ 99) le_rfl).trans (hL.2 g))
  have counting_function_upper_bound_choice_cardinality_bounds : g₁ ≤ G^[8] g := h_pos_zero_two.2.2
  have hG₁ : G g₁ ≤ G' g :=
    ((iterate_G_closure_under_ops hG counting_function_upper_bound_choice_cardinality_bounds counting_function_upper_bound_choice_cardinality_bounds).2.2.2).trans ((iterate_monotone_in_exponent_height_bounds_transfer hG (by omega : 9 ≤ 99) le_rfl).trans (hL.2 g))
  refine ⟨h_psi_prop_4 ∪ h_representation_2 ∪ h_height_bound_25 ∪ bounded_degree_representation ∪ (V ∪ V.image (·⁻¹)),
    monotone_finite_field_bound (generating_set_union_parametrized_height_bounds_3 (generating_set_union_parametrized_height_bounds_3 (generating_set_union_parametrized_height_bounds_3 (generating_set_union_parametrized_height_bounds_3 hFc spectrum_map_composition_2) hFg) zmod_two_2) h_main_7) h_extra_24, ?_⟩
  intro F _ _ g' r hg' hr z J hz left_kernel_of_one_minus_eps h_extra_7 h_pos_weight a b hab
  have coeff_complex_height_bound : ∀ f ∈ h_psi_prop_4, f ∈ z.A := fun f h => hz f (by simp [h])
  have coordinate_satisfies_H : ∀ f ∈ h_representation_2, f ∈ z.A := fun f h => hz f (by simp [h])
  have h_z_pow_mem : ∀ f ∈ h_height_bound_25, f ∈ z.A := fun f h => hz f (by simp [h])
  have hz2 : ∀ f ∈ bounded_degree_representation, f ∈ z.A := fun f h => hz f (by simp [h])
  have hzV : ∀ x ∈ V, x ∈ z.A ∧ x⁻¹ ∈ z.A := fun x hx =>
    ⟨hz x (Finset.mem_union_right _ (Finset.mem_union_left _ hx)),
      hz _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)))⟩
  have hgg' : g ≤ g' := by omega
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have nonvanishing_log_representation := log_abs_discriminant_nonneg_iterate_growth_and_height_nonneg F
  have hM2 : 2 ≤ G' g' := by
    have := frame_growth_lower_bound hG g'
    exact (by omega : 2 ≤ g' + 2).trans (this.trans ((iterate_monotone_in_exponent_height_bounds_transfer hG (by omega : 1 ≤ 99) le_rfl).trans (hL.2 g')))
  set M : ℝ := (G' g' : ℝ) with hM
  have hM1 : (1 : ℝ) ≤ M := by rw [hM]; exact_mod_cast (by omega : 1 ≤ G' g')
  have h_main_3 : M ≤ J := calc
    M = M * 1 := (mul_one M).symm
    _ ≤ M * (1 + Real.log |(discr F : ℝ)|) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    _ ≤ J := left_kernel_of_one_minus_eps
  have hJ1 : 1 ≤ J := hM1.trans h_main_3
  have h_ht_bound : ∀ j, ht (z.val (c j)) ≤ J := fun j =>
    (le_mul_of_one_le_left (height_nonneg_height_reduction_main_theorem _) hM1).trans (h_extra_7 j)
  have height_sum_bound_4 : M * ∑ j, ht (z.val (c j)) ≤ g * J := by
    rw [Finset.mul_sum]
    calc ∑ j, M * ht (z.val (c j)) ≤ ∑ _j : γ, J := Finset.sum_le_sum fun j _ => h_extra_7 j
      _ = card γ * J := by simp
      _ ≤ g * J := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : card γ ≤ g)) (by linarith)
  have one_le_h : (0 : ℝ) ≤ G (G g) := Nat.cast_nonneg _
  have hRS : ∀ f ∈ S, M * ht (z.val f) ≤ G (G g) * (g + 1) * J := fun f hf => by
    have h := hR1 F z coordinate_satisfies_H f hf
    calc M * ht (z.val f) ≤ M * (G (G g) * (1 + ∑ j, ht (z.val (c j)))) :=
          mul_le_mul_of_nonneg_left h (by linarith)
      _ = G (G g) * (M + M * ∑ j, ht (z.val (c j))) := by ring
      _ ≤ G (G g) * (J + g * J) := mul_le_mul_of_nonneg_left (by linarith) one_le_h
      _ = G (G g) * (g + 1) * J := by ring
  have base_sieve_def : M * ∑ k : S, ht (z.val k) ≤ G g * (G (G g) * (g + 1) * J) := by
    rw [Finset.mul_sum]
    calc ∑ k : S, M * ht (z.val k) ≤ ∑ _k : S, G (G g) * (g + 1) * J :=
          Finset.sum_le_sum fun k _ => hRS k k.2
      _ = S.card * (G (G g) * (g + 1) * J) := by simp
      _ ≤ G g * (G (G g) * (g + 1) * J) := mul_le_mul_of_nonneg_right (by exact_mod_cast formally_smooth.1) (by positivity)
  have h_poly_bound : ((G g + G g * G (G g) * (g + 1)) * (2 * (g + 1)) : ℝ) ≤ M := by
    rw [hM]; exact_mod_cast h_pos_zero_two.1.trans ((iterate_monotone_in_exponent_height_bounds_transfer hG (by omega : 6 ≤ 99) hgg').trans (hL.2 g'))
  have h_j_bound_2 : (G g + ∑ k : S, ht (z.val k)) * (2 * (g + 1)) ≤ J := by
    have hN : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
    have h1 : M * ((G g + ∑ k : S, ht (z.val k)) * (2 * (g + 1))) ≤ M * J := by
      calc M * ((G g + ∑ k : S, ht (z.val k)) * (2 * (g + 1)))
          = (M * G g + M * ∑ k : S, ht (z.val k)) * (2 * (g + 1)) := by ring
        _ ≤ (G g * J + G g * (G (G g) * (g + 1) * J)) * (2 * (g + 1)) := by
          have e1 : M * G g ≤ G g * J := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left h_main_3 hN
          exact mul_le_mul_of_nonneg_right (add_le_add e1 base_sieve_def) (by positivity)
        _ = (G g + G g * G (G g) * (g + 1)) * (2 * (g + 1)) * J := by ring
        _ ≤ M * J := mul_le_mul_of_nonneg_right h_poly_bound (by linarith)
    exact le_of_mul_le_mul_left h1 (by linarith)
  obtain ⟨a', b', hab'⟩ := compare F B B' (Fin n) (Fin X.s) S (fun β => z.val (ι (wronskian_determinant_diophantine_approximation_framework_2_2 shift_deriv (u β))))
    (fun β i => z.val (ι (u β i))) (fun β => z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ξ β))) (fun β i => z.val (ξ β i))
    (fun k => z.val k) (z.val ψ) (G g) (hcon F z coeff_complex_height_bound).1
    (fun β => val_ne_zero_2 z ((map_ne_zero ι).mpr (hj β).1) (hzV _ (h_pullback_ideal β)).1 (hzV _ (h_pullback_ideal β)).2)
    (fun β i => val_ne_zero_2 z ((map_ne_zero ι).mpr (nonzero_vector_implies_nonzero_component_parametrized_height_bounds_3 (hj β).1 i)) (hzV _ (deriv_u_eq_one β i)).1
      (hzV _ (deriv_u_eq_one β i)).2)
    (fun v m hm hk β => by
      obtain ⟨e, kernel_nonzero, h1, h2⟩ := (hcon F z coeff_complex_height_bound).2 v m hm (fun x hx => hk ⟨x, hx⟩) β
      exact ⟨⟨(β, e), fun h0 => kernel_nonzero (by rw [show wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ι ∘ u β ∘ e) = 0 from h0, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations])⟩,
        fun i' => ⟨e i', rfl⟩, h1, h2⟩) a b
  set local_growth_bound_nonsingular_jacobian := height_sum_diophantine_approximation_framework_2_2 (fun β => z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ξ β))) (fun β i => z.val (ξ β i)) a' b'
  have bilinear_form_sub_left : 1 / (2 * ((g : ℝ) + 1)) * finrank ℚ F * J ≤ local_growth_bound_nonsingular_jacobian := by
    have hg1 : (0 : ℝ) ≤ g + 1 := by positivity
    have h1 := mul_le_mul_of_nonneg_left hab' hg1
    have h2 := mul_le_mul_of_nonneg_left h_j_bound_2 hd.le
    have h3 : (finrank ℚ F : ℝ) * J ≤ 2 * (g + 1) * local_growth_bound_nonsingular_jacobian := by linear_combination 2 * hab + 2 * h1 + h2
    rw [show 1 / (2 * ((g : ℝ) + 1)) * finrank ℚ F * J = finrank ℚ F * J / (2 * (g + 1)) by ring,
      div_le_iff₀ (by positivity)]
    linarith
  have hG₂ : G (g₁ + g') ≤ G' g' := by
    have a1 := (iterate_G_closure_under_ops hG (counting_function_upper_bound_choice_cardinality_bounds.trans (iterate_monotone_in_exponent_height_bounds_transfer hG le_rfl hgg')) (le_pow_two_mono hG (le_refl g') (by omega : 0 ≤ 8))).1
    exact (iterate_G_closure_under_ops hG a1 a1).2.2.2.trans ((iterate_monotone_in_exponent_height_bounds_transfer hG (by omega : 10 ≤ 99) le_rfl).trans (hL.2 g'))
  have h_g_bounded : (G (g₁ + g') : ℝ) ≤ M := by rw [hM]; exact_mod_cast hG₂
  have hr0 : 0 < r := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g' : (0 : ℝ) ≤ g') (not_lt.1 h)
    linarith
  have hrel := hgate g₁ (1 / (2 * ((g : ℝ) + 1))) ((G (G g_at_base) * (g + 1) : ℕ) : ℝ) (by omega)
    (by
      rw [mul_one_div, le_div_iff₀ (by positivity), one_mul]
      exact_mod_cast (by omega : 2 * (g + 1) ≤ g₁))
    (by exact_mod_cast (by omega : G (G g_at_base) * (g + 1) ≤ g₁))
    F (g₁ + g') r (by omega)
    (by push_cast; rw [add_mul]; linarith [mul_nonneg (Nat.cast_nonneg g₁ : (0 : ℝ) ≤ g₁) hr0.le])
    z J h_z_pow_mem
    (le_trans (mul_le_mul_of_nonneg_right h_g_bounded (by linarith)) left_kernel_of_one_minus_eps)
    (fun j => le_trans (mul_le_mul_of_nonneg_right h_g_bounded (height_nonneg_height_reduction_main_theorem _)) (h_extra_7 j))
    (fun f hf => by
      have h := valuation_compat F z hz2 f hf
      rw [Fintype.sum_sum_type] at h
      simp only [Sum.elim_inl, Sum.elim_inr] at h
      have eval2_homogeneous_scaling_compatible_embedding_lifting : ∑ j, ht (z.val (c j)) ≤ card γ * J := by
        calc ∑ j, ht (z.val (c j)) ≤ ∑ _j : γ, J := Finset.sum_le_sum fun j _ => h_ht_bound j
          _ = card γ * J := by simp
      have theta_series_eq : ∑ l, ht (z.val (w l)) ≤ card μ * J := by
        calc ∑ l, ht (z.val (w l)) ≤ ∑ _l : μ, J := Finset.sum_le_sum fun l _ => h_pos_weight l
          _ = card μ * J := by simp
      have h_card_sum_le_g : (card γ : ℝ) + card μ ≤ g := by exact_mod_cast (by omega : card γ + card μ ≤ g)
      have hH : (0 : ℝ) ≤ G (G g_at_base) := Nat.cast_nonneg _
      push_cast
      calc ht (z.val f) ≤ G (G g_at_base) * (1 + (∑ j, ht (z.val (c j)) + ∑ l, ht (z.val (w l)))) := h
        _ ≤ G (G g_at_base) * ((g + 1) * J) := by
          have h4 : ((card γ : ℝ) + card μ) * J ≤ g * J := mul_le_mul_of_nonneg_right h_card_sum_le_g (by linarith)
          exact mul_le_mul_of_nonneg_left (by linarith) hH
        _ = G (G g_at_base) * (g + 1) * J := by ring)
    a' b' bilinear_form_sub_left
  exact bounded_monotone_params hrel hG₁

end bounded_height_framework.V.algebraic_independence_bounding.Field
