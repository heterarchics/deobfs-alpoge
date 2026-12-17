module
public import Proofs.teichmuller_lift_construction
public import Proofs.height_log_values
public import Proofs.pos_log_height_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions NumberField Module diophantine_approximation_height_bounds Height bounded_height_framework.V.height_bound_assembly
open bounded_height_framework.height_bound_implications.Core (presentation_data_descent_data_frobenius_lifting)
open Fintype (card)

private theorem cubic_lower_bound_on_G {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : (b + 1) ^ 3 ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · norm_num
  · calc (b + 1) ^ 3 ≤ (b + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem g_dominates_identity_bounded_complexity_framework {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b ≤ G b :=
  (Nat.le_succ b).trans ((Nat.le_self_pow (by norm_num) _).trans (cubic_lower_bound_on_G hG b))

private theorem constant_lower_bound_on_G {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : 4 ≤ G b :=
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

private theorem iterate_le_lift_bound {G G' : ℕ → ℕ} (h : Lift G G') {i : ℕ} (hi : i ≤ 99) (b : ℕ) :
    G^[i] b ≤ G' b :=
  (Function.monotone_iterate_of_id_le (fun x => g_dominates_identity_bounded_complexity_framework h.1 x) hi b).trans (h.2 b)

private theorem mono_algebraic_independence_bounding_2 {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ}
    (hP : main_estimates_and_descent g P) : main_estimates_and_descent g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem poly_of_mvpoly_bound_monotone {σ : Type} {g g' : ℕ} (h : g ≤ g')
    {q : Polynomial (MvPolynomial σ ℤ)} (hq : bounded_univariate_poly_of_mv g q) : bounded_univariate_poly_of_mv g' q :=
  ⟨hq.1.trans h, fun k => mono_algebraic_independence_bounding_2 h (hq.2 k)⟩

private theorem structure_bound_monotone {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ}
    {𝓜 : presentation_data_descent_data_frobenius_lifting γ s Φ B} {g g' : ℕ} (h : g ≤ g') (hM : system_size_bound g 𝓜) : system_size_bound g' 𝓜 :=
  ⟨hM.1.trans h, mono_algebraic_independence_bounding_2 h hM.2.1, poly_of_mvpoly_bound_monotone h hM.2.2.1,
    fun f => poly_of_mvpoly_bound_monotone h (hM.2.2.2.1 f), fun β => mono_algebraic_independence_bounding_2 h (hM.2.2.2.2 β)⟩

private theorem algebra_bound_monotone {γ ι ζ φ : Type} {𝒜 : implicit_function_data_main_multivariable_approximation γ ι ζ φ} {g g' : ℕ} (h : g ≤ g')
    (hA : is_good_parameter g 𝒜) : is_good_parameter g' 𝒜 :=
  ⟨mono_algebraic_independence_bounding_2 h hA.1, poly_of_mvpoly_bound_monotone h hA.2.1, fun f i => poly_of_mvpoly_bound_monotone h (hA.2.2.1 f i),
    fun f => poly_of_mvpoly_bound_monotone h (hA.2.2.2 f)⟩

private theorem quadratic_lower_bound_teichmuller_lift_construction {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : 2 * (b * b) + 3 * b + 1 ≤ G b := by
  refine le_trans ?_ (cubic_lower_bound_on_G hG b)
  have : 0 ≤ b * b * b := Nat.zero_le _
  nlinarith

theorem lift_preserves_property_c_teichmuller_lift_construction_3 : iterate_bound_monotonicity := by
  intro G G' hG family cover count product γ Φ B _ _ _ s 𝓜 I n k g C germ_weighted_count hcomp homogeneous_poly_eval_bound_galois_valuation_analytic_structure hn hnk strong_kernel_prop
  have energy_function_graded_submodule_complex_bounds := hG.1
  have mono := energy_function_graded_submodule_complex_bounds.1
  have homogeneous_component_id := g_dominates_identity_bounded_complexity_framework energy_function_graded_submodule_complex_bounds
  have h_poly_ineq := cubic_lower_bound_on_G energy_function_graded_submodule_complex_bounds
  have log_height_upper_bound_height_bounds_and_monotonicity := homogeneous_poly_eval_bound_galois_valuation_analytic_structure.1
  obtain ⟨D', h_stalk_bound, hD'⟩ := family γ Φ B s 𝓜 I g germ_weighted_count hcomp homogeneous_poly_eval_bound_galois_valuation_analytic_structure n hn
  set power_2 : ℕ := D' * card Φ * g + 1 with h_power_def
  obtain ⟨e, e_exists, he⟩ := hD' k power_2
  have hgm : g ≤ G (G g) := (homogeneous_component_id g).trans (homogeneous_component_id _)
  have h_d_le_g : D' ≤ G (G g) := by
    refine h_stalk_bound.trans (mono ?_)
    have := quadratic_lower_bound_teichmuller_lift_construction energy_function_graded_submodule_complex_bounds g
    have : 0 ≤ g * g := Nat.zero_le _
    omega
  have h_power_le_g3 : power_2 ≤ G (G (G g)) := by
    have h1 : card Φ ≤ G (G g) := by omega
    have h2 := h_poly_ineq (G (G g))
    have h3 : D' * card Φ * g ≤ G (G g) * G (G g) * G (G g) := by gcongr
    nlinarith
  have h_e_sq_le_iterate : e ≤ G (G (G (G (G g)))) := by
    refine e_exists.trans (mono ?_)
    have h1 := quadratic_lower_bound_teichmuller_lift_construction energy_function_graded_submodule_complex_bounds (G (G (G g)))
    have h2 : g ≤ G (G (G g)) := hgm.trans (homogeneous_component_id _)
    have : 0 ≤ G (G (G g)) * G (G (G g)) := Nat.zero_le _
    omega
  refine ⟨e, h_e_sq_le_iterate.trans (iterate_le_lift_bound hG (by norm_num : 5 ≤ 99) g), ?_⟩
  intro 𝒞 l D p₀ d g' C' r hg' hC' hr hsize h_bound_72
  have hgg' : g ≤ g' := by omega
  obtain ⟨hfin, hcard⟩ := count Φ B s g' (by omega)
  have : Fintype 𝒞 := (hfin.subset fun κ hκ => hsize κ hκ).fintype
  have h_card_le_bound : card 𝒞 ≤ G g' := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact (Set.ncard_le_ncard (fun κ hκ => hsize κ hκ) hfin).trans hcard
  set b := G (G (G g')) with b_def_2
  have h_growth_bound_17 : g' ≤ b := (homogeneous_component_id g').trans ((homogeneous_component_id _).trans (homogeneous_component_id _))
  have power_le_b : power_2 ≤ b := h_power_le_g3.trans (mono (mono (mono hgg')))
  have d_le_iterate_bound_3 : D' ≤ b := h_d_le_g.trans ((mono (mono hgg')).trans (homogeneous_component_id _))
  have hcb : card 𝒞 ≤ b := h_card_le_bound.trans (mono ((homogeneous_component_id g').trans (homogeneous_component_id _)))
  have hb1 := h_poly_ineq b
  have h_sum_log_bound : power_2 * l + (power_2 * D + D') + card 𝒞 ≤ G b := by
    have h1 : power_2 * l ≤ b * b := Nat.mul_le_mul power_le_b (by omega)
    have h2 : power_2 * D ≤ b * b := Nat.mul_le_mul power_le_b (by omega)
    nlinarith
  have aeval_gen_zero : ∀ f : 𝒞, bounded_coefficient_property_teichmuller_lift_construction (G b) { f.1 with N := power_2 * f.1.N } := by
    intro f
    obtain ⟨h1, h2⟩ := hsize f.1 f.2
    refine ⟨fun i => (h1 i).trans (h_growth_bound_17.trans (homogeneous_component_id b)), ?_⟩
    have h3 : power_2 * f.1.N ≤ b * b := Nat.mul_le_mul power_le_b (by omega)
    change f.1.ε + power_2 * f.1.N ≤ G b
    nlinarith
  obtain ⟨𝒜, h_cover_prop_2, jacobian_nondegenerate, height_with_unity_prepended, h_bound_42⟩ := cover γ Φ B s 𝓜 𝒞 (fun f => { f.1 with N := power_2 * f.1.N })
    (power_2 * l) (power_2 * D + D') (G b) (structure_bound_monotone (hgg'.trans (h_growth_bound_17.trans (homogeneous_component_id b))) homogeneous_poly_eval_bound_galois_valuation_analytic_structure) h_sum_log_bound
    aeval_gen_zero
  have has_fderiv_series : 𝒜.frobenius_splitting_condition I n (max e p₀) e := by
    intro p _ hp c hc
    obtain ⟨Q₀, prod_monic, h_q0_bound, hR₀⟩ := h_bound_72 p (lt_of_le_of_lt (le_max_right _ _) hp) c hc
    obtain ⟨m, Q, A, h, hh, total_coeff_degree, scaled_eval_bound, hA⟩ :=
      he p (lt_of_le_of_lt (le_max_left _ _) hp) c hc Q₀ prod_monic h_q0_bound
    have hR : ∀ (i : Fin m) (f : 𝒞), ∃ R, R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 e ∧
        combinatorial_data_structure.witt_vector_height_bounds 𝓜 { f.1 with N := power_2 * f.1.N } (power_2 * l) (power_2 * D + D') p n c (Q i) R := by
      intro i f
      obtain ⟨R₀, h_radius_bound_2, hr0_property⟩ := hR₀ f.1 f.2
      exact (hA i).2 f.1 l D R₀ h_radius_bound_2 hr0_property
    choose R r_expression h_mem_span_9 using hR
    refine ⟨m, Q, A, R, h, hh, total_coeff_degree, scaled_eval_bound, fun i => ⟨membership_monotone_in_upper_bound (hA i).1 ?_,
      fun f => ⟨membership_monotone_in_upper_bound (r_expression i f) ?_, height_with_unity_prepended p n c f (Q i) (R i f) (h_mem_span_9 i f)⟩⟩⟩ <;>
      exact Nat.cast_le.2 (le_max_left _ _)
  set g₂ := G (G b) with def_g2
  have h_group_action_le : b ≤ g₂ := (homogeneous_component_id b).trans (homogeneous_component_id _)
  have h_e_le_g2 : e ≤ g₂ := h_e_sq_le_iterate.trans (mono (mono (mono (mono (mono hgg')))))
  have h_g_two_lower : 4 ≤ g₂ := constant_lower_bound_on_G energy_function_graded_submodule_complex_bounds _
  have g2_exceeds_bound : g₂ ≤ G g₂ := homogeneous_component_id g₂
  have log_absnorm_sum : n + max e p₀ + e + d + card γ + card (Fin s) + card Bool + card (dynamical_system_data Φ s) +
      card 𝒞 ≤ G g₂ := by
    simp only [dynamical_system_data, Fintype.card_sum, Fintype.card_option, Fintype.card_fin, Fintype.card_bool]
    have h1 := quadratic_lower_bound_teichmuller_lift_construction energy_function_graded_submodule_complex_bounds g₂
    have h2 : max e p₀ ≤ e + p₀ := max_le (by omega) (by omega)
    have h3 : 4 * g₂ ≤ g₂ * g₂ := Nat.mul_le_mul_right g₂ h_g_two_lower
    omega
  have h_g_le_n_2 : (g : ℝ) ≤ G g₂ := by exact_mod_cast hgg'.trans (h_growth_bound_17.trans (h_group_action_le.trans g2_exceeds_bound))
  have h_valuation_cond_3 : (g' : ℝ) ≤ G g₂ := by exact_mod_cast h_growth_bound_17.trans (h_group_action_le.trans g2_exceeds_bound)
  have hr0 : 0 < r := pos_of_mul_pos_right (by linarith) (Nat.cast_nonneg g')
  obtain ⟨ρ, hρ, h_product_result⟩ := product γ (Fin s) Bool (dynamical_system_data Φ s) 𝒞 𝒜 I n (max e p₀) e d (G g₂) 1
    (max (max C C') 0) r trivial hn (jacobian_nondegenerate I germ_weighted_count) has_fderiv_series log_absnorm_sum (algebra_bound_monotone g2_exceeds_bound h_cover_prop_2)
    (by rw [mul_one]; exact_mod_cast (h_g_two_lower.trans g2_exceeds_bound).trans' (by norm_num))
    (max_le (max_le (strong_kernel_prop.trans h_g_le_n_2) (hC'.trans h_valuation_cond_3)) (Nat.cast_nonneg _))
    (hr.trans (mul_le_mul_of_nonneg_right h_valuation_cond_3 hr0.le))
  have rho_pos : 0 < ρ :=
    pos_of_mul_pos_right (by linarith) (Nat.cast_nonneg (G (G g₂)))
  have h_derivation_bounds : (G (G g₂) : ℝ) ≤ G' g' := by
    exact_mod_cast iterate_le_lift_bound hG (by norm_num : 7 ≤ 99) g'
  refine ⟨ρ, hρ.trans (mul_le_mul_of_nonneg_right h_derivation_bounds rho_pos.le), ?_⟩
  intro F _ _ hd J c t ϑ v u a₀ b₀ hdisc hc hcg h_threshold_pos fatou_component hu hdl hW slope_eq_lambda ha hb horder
  have left_kernel_of_one_minus_eps : 0 ≤ J := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero (K := F))
    have h2 : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg h1
    exact (pos_of_mul_pos_right (by linarith : 0 < ρ * J) rho_pos.le).le
  have moller_character_formula : (0 : ℝ) < d := by rw [← hd]; exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ F)
  obtain ⟨-, hinv, bounded_integral_power_and_root, -, -⟩ := germ_weighted_count F c t ϑ v hc (isUnit_iff_ne_zero.2 hdl) hW slope_eq_lambda
  have cons_le_sum_pairs : ∀ g, v g ≠ 0 := fun g h0 => by
    have h1 := hinv g
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have h_defect_nonzero : ∀ (κ : combinatorial_data_structure Φ B s) (l₀ D₀ : ℕ), κ.modified_energy_functional 𝓜 l₀ D₀ v u ≠ 0 := fun κ l₀ D₀ =>
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (cons_le_sum_pairs _)) (pow_ne_zero _ (cons_le_sum_pairs _))) (Units.ne_zero _)
  obtain ⟨hD0, h_w_nonneg, hz, hβ⟩ := h_bound_42 F c t ϑ v u hdl hW slope_eq_lambda
  have hle : ∀ x : ℝ, x ≤ max (max C C') 0 → x * J ≤ max (max C C') 0 * J := fun x hx =>
    mul_le_mul_of_nonneg_right hx left_kernel_of_one_minus_eps
  let a' : InfinitePlace F → 𝒞 := fun w => ⟨a₀ w, (ha w).1⟩
  let b' : FinitePlace F → 𝒞 := fun w => ⟨b₀ w, (hb w).1⟩
  have h_sum_elim_eq : (fun f : 𝒞 => poly_eval_via_split_hom c (Sum.elim t fun j => (u j : F)) ϑ (𝒜.β f) /
      ring_hom_from_pq c (Sum.elim t fun j => (u j : F)) 𝒜.D) =
      fun f : 𝒞 => f.1.modified_energy_functional 𝓜 l D v u ^ power_2 * v f.1.top ^ D' := by
    funext f
    rw [hβ f]
    simp only [combinatorial_data_structure.modified_energy_functional, Units.val_pow_eq_pow_val]
    ring
  have hsum := height_mul_additivity (fun f : 𝒞 => f.1.modified_energy_functional 𝓜 l D v u) (fun f : 𝒞 => v f.1.top)
    (fun f => h_defect_nonzero _ _ _) (fun f => cons_le_sum_pairs _) power_2 D' a' b'
  have hS : logarithmic_height_sum_diophantine_approximation_framework_2 (fun f : 𝒞 => f.1.modified_energy_functional 𝓜 l D v u) a' b' =
      logarithmic_height_sum_diophantine_approximation_framework_2 (fun κ : combinatorial_data_structure Φ B s => κ.modified_energy_functional 𝓜 l D v u) a₀ b₀ := rfl
  have hT : -(∑ g, logHeight₁ (v g)) ≤ logarithmic_height_sum_diophantine_approximation_framework_2 (fun f : 𝒞 => v f.1.top) a' b' := by
    have := height_upper_bound_height_bound_assembly height_bound_by_places_height_bound_assembly_3 v cons_le_sum_pairs (fun w => (a₀ w).top) (fun w => (b₀ w).top)
    change -(∑ g, logHeight₁ (v g)) ≤ -(∑ w : InfinitePlace F, (w.mult : ℝ) *
      Real.log (w (v (a₀ w).top)) + ∑ᶠ w : FinitePlace F, Real.log (w (v (b₀ w).top)))
    linarith
  have hH : ∑ g, logHeight₁ (v g) ≤ card Φ * (d * (max C 0 * J)) := by
    have hg : ∀ g, logHeight₁ (v g) ≤ d * (max C 0 * J) := fun g => by
      have h1 := fatou_component g
      rw [diophantine_approximation_height_bounds.ht, hd, div_le_iff₀ moller_character_formula] at h1
      have h2 : C * J ≤ max C 0 * J := mul_le_mul_of_nonneg_right (le_max_left _ _) left_kernel_of_one_minus_eps
      calc logHeight₁ (v g) ≤ C * J * d := h1
        _ ≤ max C 0 * J * d := mul_le_mul_of_nonneg_right h2 moller_character_formula.le
        _ = d * (max C 0 * J) := by ring
    calc ∑ g, logHeight₁ (v g) ≤ ∑ _g : Φ, (d : ℝ) * (max C 0 * J) :=
          Finset.sum_le_sum fun g _ => hg g
      _ = card Φ * (d * (max C 0 * J)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_submodule_pow_le : (D' : ℝ) * card Φ * max C 0 + 1 ≤ power_2 := by
    have index_membership : max C 0 ≤ (g : ℝ) := max_le strong_kernel_prop (Nat.cast_nonneg g)
    rw [h_power_def]
    push_cast
    gcongr
  have add_order_eq_n : 1 * J ≤ logarithmic_height_sum_diophantine_approximation_framework_2 (fun f : 𝒞 => poly_eval_via_split_hom c (Sum.elim t fun j => (u j : F)) ϑ (𝒜.β f) /
      ring_hom_from_pq c (Sum.elim t fun j => (u j : F)) 𝒜.D) a' b' := by
    rw [h_sum_elim_eq, hsum, hS]
    have nonneg_product_2 : 0 ≤ (d : ℝ) * J := mul_nonneg moller_character_formula.le left_kernel_of_one_minus_eps
    have h1 : (power_2 : ℝ) * (d * J) ≤ power_2 * logarithmic_height_sum_diophantine_approximation_framework_2 (fun κ : combinatorial_data_structure Φ B s => κ.modified_energy_functional 𝓜 l D v u) a₀ b₀ :=
      mul_le_mul_of_nonneg_left horder (Nat.cast_nonneg _)
    have h2 : (D' : ℝ) * -(∑ g, logHeight₁ (v g)) ≤ D' * logarithmic_height_sum_diophantine_approximation_framework_2 (fun f : 𝒞 => v f.1.top) a' b' :=
      mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg _)
    have h3 : (D' : ℝ) * ∑ g, logHeight₁ (v g) ≤ D' * (card Φ * (d * (max C 0 * J))) :=
      mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg _)
    have h4 : ((D' : ℝ) * card Φ * max C 0 + 1) * (d * J) ≤ power_2 * (d * J) :=
      mul_le_mul_of_nonneg_right h_submodule_pow_le nonneg_product_2
    have moller_column_decomposition : (1 : ℝ) ≤ d := by
      have : 0 < d := by exact_mod_cast moller_character_formula
      exact_mod_cast this
    have h5 : J ≤ d * J := le_mul_of_one_le_left left_kernel_of_one_minus_eps moller_column_decomposition
    linarith
  have weight_bound : C ≤ max (max C C') 0 := (le_max_left C C').trans (le_max_left _ 0)
  exact h_product_result F hd J c (Sum.elim t fun j => (u j : F)) ϑ a' b' hdisc hc hcg
    (fun i => match i with
      | .inl i => by
        change ht (t i) ≤ _
        rw [← bounded_integral_power_and_root i]
        exact (fatou_component _).trans (hle _ weight_bound)
      | .inr j => (hu j).trans (hle _ ((le_max_right C C').trans (le_max_left _ 0))))
    (h_threshold_pos.trans (hle _ weight_bound)) hD0 h_w_nonneg
    (fun f h0 => h_defect_nonzero _ _ _ (by rw [← hβ f, h0, zero_div]))
    (fun w i => by rw [hz (b' w) i]; exact (hb w).2 i)
    (fun w i => by rw [hz (a' w) i]; exact (ha w).2 i) add_order_eq_n

end bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
