import Proofs.height_bound_quadratic_forms_3
import Proofs.rational_solution_lift_forms
import Proofs.quadratic_form_divisibility

namespace matrix_quadratic_forms_2

open galois_stabilizer_spec Height Module NumberField

def explicit_height_bound_formula_matrix_quadratic_forms (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (g k N n : ℕ) : ℕ :=
  let d := auxiliary_factorial_bound g k N n
  let c := height_bound_with_sums e C g k N (auxiliary_nat_function_g_N_def g N) d * (n + 1)
  (c + (1 + c) * height_bound_computation g N d (1 + c * 2 + 4 ^ g * d) ^ 2 + 1) * d

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} {g k N n c c' : ℕ} {p : ℤ → Prop}

theorem bounded_degree_extension_existence_matrix_quadratic_forms.mono (h : bounded_degree_extension_existence_matrix_quadratic_forms g k N n c p) (hc : c ≤ c') : bounded_degree_extension_existence_matrix_quadratic_forms g k N n c' p :=
  fun K _ A σ m X P z η a b d f q => by
    obtain ⟨L, f₁, f₂, i, y, r, deg, le⟩ := h K A σ m X P z η a b d f q
    have : 0 < c * η := by linarith [logHeight_nonneg y]
    exact ⟨L, f₁, f₂, i, y, r, deg.trans hc, le.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hc)
      (pos_of_mul_pos_right this c.cast_nonneg).le)⟩

theorem height_bound_from_log_height_estimate (level : valid_parameters_condition g N) (h : ∀ (K : field_structure_def) [NumberField K] (L : Type) [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] (o : diophantine_approximation_data_matrix_quadratic_forms g N L) η, finrank ℚ L ≤ auxiliary_factorial_bound g k N n →
      p (discr K) → o.subquadratic_height_growth η → (∀ e C c, elimination_height_bounds.determinant_height_bound_statement e C → height_inequality_property_matrix_quadratic_forms g N c → logHeight (o.y 0) ≤
        height_bound_with_sums e C g k N c (auxiliary_factorial_bound g k N n) * (η + 1 + Real.log |(discr K : ℝ)|)) →
      1 + logHeight (o.y 0) ≤ c * η) : bounded_degree_extension_existence_matrix_quadratic_forms g k N n ((c + 1) * auxiliary_factorial_bound g k N n) p := by
  intro K _ A σ m X P z η hK hp dense hz function_growth_bounds
  have N₀ : N ≠ 0 := (lt_of_lt_of_le (by unfold def_factorial_power_bound; positivity) level.2.1).ne'
  have even : Even N := even_iff_two_dvd.2 (.trans (by decide) level.2.2)
  obtain ⟨L, f₁, f₂, _, _, Y, deg, sym_implies, -, rfl⟩ := X.galois_extension_construction N₀ (.trans (by decide) level.2.2) hK dense hz
  obtain ⟨o, D, e₁, e₂, -, density_zero_filter, value, triple_from_pair⟩ := Y.main_construction_with_trace N₀ even
  replace density_zero_filter := density_zero_filter η function_growth_bounds
  have h_complexity_nn : 0 ≤ η := nonneg_of_mul_nonneg_right density_zero_filter.nonneg_s (Nat.cast_pos.2 finrank_pos)
  refine ⟨L, f₁, f₂, o.i, o.y 0, by rw [← sym_implies, ← e₁, ← o.xi_zero_at_zero]; exact o.polarization_condition_dual_rational_subgroup 0,
    deg.trans (Nat.le_mul_of_pos_left _ c.succ_pos), (h K L o _ deg hp density_zero_filter fun e C c gauss_norm modified_energy_functional =>
      o.log_height_upper_bound_matrix_quadratic_forms_3 gauss_norm modified_energy_functional N₀ even Y.ne_zero deg e₁ e₂ D value triple_from_pair density_zero_filter).trans ?_⟩
  rw [Nat.cast_mul, ← mul_assoc]
  gcongr
  · exact c.le_succ
  · exact (Nat.le_mul_of_pos_left _ finrank_pos).trans ((finrank_mul_finrank ℚ K L).trans_le deg)

theorem explicit_height_bound_realization (gauss_norm : elimination_height_bounds.determinant_height_bound_statement e C) (level : valid_parameters_condition g N) (k n : ℕ) :
    bounded_degree_extension_existence_matrix_quadratic_forms g k N n (explicit_height_bound_formula_matrix_quadratic_forms e C g k N n) (·.natAbs ≤ n) :=
  height_bound_from_log_height_estimate level fun K _ L _ _ _ _ o η deg hp density_zero_filter h => density_zero_filter.log_height_iterative_bound level.1
    (lt_of_lt_of_le (by unfold def_factorial_power_bound; positivity) level.2.1).ne'
    (even_iff_two_dvd.2 (.trans (by decide) level.2.2)) deg
    ((h e C _ gauss_norm (divisibility_bound_matrix_quadratic_forms level.2.1 (.trans (by decide) level.2.2))).trans (by
      have : Real.log |(discr K : ℝ)| ≤ n := (Real.log_le_self (abs_nonneg _)).trans (by
        rw [← Int.cast_abs, ← Nat.cast_natAbs]
        exact Nat.cast_le.2 hp)
      rw [Nat.cast_mul, mul_assoc, Nat.cast_succ]
      gcongr
      nlinarith [mul_nonneg n.cast_nonneg density_zero_filter.nonneg_s]))

open multivariable_power_series_bounds in
private theorem is_computable_matrix_quadratic_forms_4 : Computable₂ auxiliary_nat_function_g_N_def := by
  have h₁ : Computable explicit_nonzero_constant := by
    unfold explicit_nonzero_constant
    fun_prop
  have h₂ : ∀ g N : ℕ × ℕ → ℕ, Computable g → Computable N →
      Computable fun p => complexity_bound_gN (g p) (N p) := fun g N _ _ => by
    have add := fun {u v : ℕ × ℕ → ℕ} (hu : Computable u) (ratio_le_sum_cross : Computable v) =>
      show Computable fun p => u p + v p by fun_prop
    unfold complexity_bound_gN
    generalize explicit_nonzero_constant = R at h₁
    refine add (add (add (add (add ?_ ?_) ?_) ?_) ?_) ?_ <;> fun_prop
  have h₃ : ∀ A g : ℕ × ℕ → ℕ, Computable A → Computable g →
      Computable fun p => exponential_bound_multivariable_power_series_bounds (A p) 8 (4 * (g p + 1)) (4 ^ g p) := fun A g _ _ => by
    unfold exponential_bound_multivariable_power_series_bounds
    fun_prop
  exact computability_instance.comp (h₃ _ _ (h₂ _ _ .fst .snd) .fst)

attribute [local irreducible] Computable in
theorem height_bound_formula_is_computable (he : Computable e) (hC : Computable₂ C) {α : Type} [Primcodable α] {g k N t : α → ℕ}
    (hg : Computable g) (hk : Computable k) (hN : Computable N) (ht : Computable t) :
    Computable fun x => explicit_height_bound_formula_matrix_quadratic_forms e C (g x) (k x) (N x) (t x) := by
  have name {f : α → ℕ} (h : Computable f) : ∃ u : α → ℕ, Computable u ∧ ∀ x, f x = u x := ⟨f, h, fun _ => rfl⟩
  obtain ⟨d, hd, finset_product_norm_ratio⟩ := name (f := fun x => auxiliary_factorial_bound (g x) (k x) (N x) (t x))
    (by unfold auxiliary_factorial_bound; fun_prop)
  obtain ⟨n, hn, en⟩ := name (f := fun x => effective_bound_formula (g x) (k x) (N x) (d x))
    (by unfold effective_bound_formula tower_exponent_bound_matrix_quadratic_forms; fun_prop)
  obtain ⟨s, hs, e_operator_linear_combination⟩ := name (f := fun x => polynomial_n_r_bound (n x)) (by unfold polynomial_n_r_bound; fun_prop)
  obtain ⟨b, hb, b_prime_decomposition⟩ := name (f := fun x => effective_bound_composition e (n x) (s x * d x + 1))
    ((schmidt_evertse_ferretti_toolkit.bound_computable he).comp (by fun_prop))
  obtain ⟨u, hu, exists_derivative_operator⟩ := name (f := fun x => ∑ t ∈ Finset.range (d x + 1), ∑ m ∈ Finset.range (b x), C m t)
    (show Computable fun x => ((List.range (d x + 1)).map fun t => ((List.range (b x)).map (C · t)).sum).sum from
      number_field_discriminant_height_bounds.prime_ideal_containment_set.computable_nat_list_sum (number_field_discriminant_height_bounds.prime_ideal_containment_set.map (by fun_prop) (number_field_discriminant_height_bounds.prime_ideal_containment_set.computable_nat_list_sum (number_field_discriminant_height_bounds.prime_ideal_containment_set.map (number_field_discriminant_height_bounds.prime_ideal_containment_set.computable_list_range_computable_function_closure_5 (hb.comp .fst))
        (hC.comp .snd (Computable.snd.comp .fst))))))
  obtain ⟨w, hw, embed_torsion⟩ := name (is_computable_matrix_quadratic_forms_4.comp hg hN)
  obtain ⟨m, hm, em⟩ := name (f := fun x => vanishing_bound_threshold (g x) (2 * k x) ((b x + n x * n x) * (d x * N x ^ 2)))
    (by unfold vanishing_bound_threshold; fun_prop)
  obtain ⟨c, hc, aeval_tower_composition_algebra_tower_analytic_eval⟩ := name (f := fun x => height_bound_with_sums e C (g x) (k x) (N x) (w x) (d x) * (t x + 1)) (by
    simp only [height_bound_with_sums, height_bound_formula_matrix_quadratic_forms_2, degree_bound_formula_matrix_quadratic_forms_2, secondary_bound_formula, en, e_operator_linear_combination, b_prime_decomposition, exists_derivative_operator, em]
    fun_prop)
  obtain ⟨z, hz, int_mv_polynomial_eval⟩ := name (number_field_discriminant_height_bounds.prime_ideal_containment_set.computable_nat_list_sum (number_field_discriminant_height_bounds.prime_ideal_containment_set.map (computability_bounded_lists_params.comp
    (g := fun x => 3 ^ (1 + c x * 2 + 4 ^ g x * d x + d x)) (by fun_prop)) (h := fun _ => List.length)
      (Computable.list_length.comp .snd)))
  simp only [explicit_height_bound_formula_matrix_quadratic_forms, height_bound_computation, vanishing_bound_threshold, finset_product_norm_ratio, embed_torsion, aeval_tower_composition_algebra_tower_analytic_eval, int_mv_polynomial_eval]
  fun_prop

theorem main_conjunction_of_results_matrix_quadratic_forms_3 : main_conjunction_of_results_matrix_quadratic_forms_2 := by
  refine ⟨fun ⟨_, _, h⟩ g k N n level => ⟨_, explicit_height_bound_realization h level k n⟩, fun ⟨e, C, he, hC, h⟩ => ?_,
    fun h g k N d level => ?_⟩
  · have sum {α : Type} [Primcodable α] {f : α × ℕ → ℕ} {t : α → ℕ} (hf : Computable f) (ht : Computable t) :
        Computable fun x => ((List.range (t x + 1)).map fun i => f (x, i)).sum :=
      number_field_discriminant_height_bounds.prime_ideal_containment_set.computable_nat_list_sum (number_field_discriminant_height_bounds.prime_ideal_containment_set.map (by fun_prop) hf)
    refine ⟨_, sum (sum (sum (height_bound_formula_is_computable he hC (g := (·.1.1.2)) (k := (·.1.2)) (t := (·.1.1.1))
      (by fun_prop) (by fun_prop) .snd (by fun_prop)) (Computable.fst.comp .fst)) .fst) .id,
      fun g k N n le level => (explicit_height_bound_realization h level k n).mono ?_⟩
    refine le_trans ?_ (le_sum_range_map_matrix_quadratic_forms_2 _ (show g ≤ n by omega))
    refine le_trans ?_ (le_sum_range_map_matrix_quadratic_forms_2 _ (show k ≤ n by omega))
    exact le_sum_range_map_matrix_quadratic_forms_2 (explicit_height_bound_formula_matrix_quadratic_forms e C g k · n) (show N ≤ n by omega)
  · obtain ⟨c, hc⟩ := (trivial_implication_for_height_bound g N _ level.1 level.2.1 (.trans (by decide) level.2.2)).1 h
    exact ⟨_, height_bound_from_log_height_estimate level fun _ _ L _ _ _ _ o η deg _ density_zero_filter _ => hc L o η deg trivial density_zero_filter⟩

end matrix_quadratic_forms_2
