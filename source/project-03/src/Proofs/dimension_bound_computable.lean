module
public import Proofs.gaussian_theta_degree_bound
import Proofs.log_height_absolute_value

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial NumberField Height Module height_absolute_value_bounds

private def two_times_cube (N r : ℕ) : ℕ := 2 * N + r + 1

private def dim_bound_p_scaled (N p r : ℕ) : ℕ := p * (N * N + 2 * two_times_cube N r)

private def dim_bound_linear_scaled (N p r : ℕ) : ℕ := (1 + N) * dim_bound_p_scaled N p r + N

private def dim_bound_exponential (N p r : ℕ) : ℕ := N * (N + 1) ^ (2 * N) + N * (2 * N * dim_bound_linear_scaled N p r)

private def dim_bound_p_combined (N p r : ℕ) : ℕ := p * (N * dim_bound_exponential N p r + 2 * two_times_cube N r)

private def dim_bound_b_combined (N p b r : ℕ) : ℕ :=
  b * (N * (dim_bound_p_combined N p r + dim_bound_exponential N p r) + 2 * two_times_cube N r)

private def dim_bound_total (N m p b r : ℕ) : ℕ :=
  m * (0 + 2 * two_times_cube N r) + dim_bound_p_scaled N p r + dim_bound_linear_scaled N p r + dim_bound_p_combined N p r +
    dim_bound_b_combined N p b r

section Computability

variable {α : Type} [Primcodable α] {f g : α → ℕ}

private lemma computable_add_gaussian_theta_transformations_3 (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private lemma computable_mul_gaussian_theta_transformations_3 (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private lemma computable_pow_gaussian_theta_transformations_3 (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg

variable {N m p b r : α → ℕ}

private lemma computable_binary_composition_gaussian_theta_transformations (hN : Computable N) (hr : Computable r) :
    Computable fun a => two_times_cube (N a) (r a) := by
  unfold two_times_cube
  exact computable_add_gaussian_theta_transformations_3 (computable_add_gaussian_theta_transformations_3 (computable_mul_gaussian_theta_transformations_3 (Computable.const 2) hN) hr)
    (Computable.const 1)

private lemma computable_ternary_composition_gaussian_theta_transformations (hN : Computable N) (hp : Computable p) (hr : Computable r) :
    Computable fun a => dim_bound_p_scaled (N a) (p a) (r a) := by
  unfold dim_bound_p_scaled
  exact computable_mul_gaussian_theta_transformations_3 hp (computable_add_gaussian_theta_transformations_3 (computable_mul_gaussian_theta_transformations_3 hN hN)
    (computable_mul_gaussian_theta_transformations_3 (Computable.const 2) (computable_binary_composition_gaussian_theta_transformations hN hr)))

private lemma computability_of_ternary_op_q (hN : Computable N) (hp : Computable p) (hr : Computable r) :
    Computable fun a => dim_bound_linear_scaled (N a) (p a) (r a) := by
  unfold dim_bound_linear_scaled
  exact computable_add_gaussian_theta_transformations_3 (computable_mul_gaussian_theta_transformations_3 (computable_add_gaussian_theta_transformations_3 (Computable.const 1) hN)
    (computable_ternary_composition_gaussian_theta_transformations hN hp hr)) hN

private lemma computability_of_ternary_op_r (hN : Computable N) (hp : Computable p) (hr : Computable r) :
    Computable fun a => dim_bound_exponential (N a) (p a) (r a) := by
  unfold dim_bound_exponential
  exact computable_add_gaussian_theta_transformations_3 (computable_mul_gaussian_theta_transformations_3 hN (computable_pow_gaussian_theta_transformations_3
    (computable_add_gaussian_theta_transformations_3 hN (Computable.const 1)) (computable_mul_gaussian_theta_transformations_3 (Computable.const 2) hN)))
    (computable_mul_gaussian_theta_transformations_3 hN (computable_mul_gaussian_theta_transformations_3 (computable_mul_gaussian_theta_transformations_3 (Computable.const 2) hN)
      (computability_of_ternary_op_q hN hp hr)))

private lemma computability_of_ternary_op_s (hN : Computable N) (hp : Computable p)
    (hr : Computable r) : Computable fun a => dim_bound_p_combined (N a) (p a) (r a) := by
  unfold dim_bound_p_combined
  exact computable_mul_gaussian_theta_transformations_3 hp (computable_add_gaussian_theta_transformations_3
    (computable_mul_gaussian_theta_transformations_3 hN (computability_of_ternary_op_r hN hp hr))
    (computable_mul_gaussian_theta_transformations_3 (Computable.const 2) (computable_binary_composition_gaussian_theta_transformations hN hr)))

private lemma computability_of_quaternary_op (hN : Computable N) (hp : Computable p) (hb : Computable b)
    (hr : Computable r) : Computable fun a => dim_bound_b_combined (N a) (p a) (b a) (r a) := by
  unfold dim_bound_b_combined
  exact computable_mul_gaussian_theta_transformations_3 hb (computable_add_gaussian_theta_transformations_3 (computable_mul_gaussian_theta_transformations_3 hN (computable_add_gaussian_theta_transformations_3
    (computability_of_ternary_op_s hN hp hr) (computability_of_ternary_op_r hN hp hr)))
    (computable_mul_gaussian_theta_transformations_3 (Computable.const 2) (computable_binary_composition_gaussian_theta_transformations hN hr)))

private lemma computability_of_quinary_op (hN : Computable N) (hm : Computable m)
    (hp : Computable p) (hb : Computable b) (hr : Computable r) :
    Computable fun a => dim_bound_total (N a) (m a) (p a) (b a) (r a) := by
  unfold dim_bound_total
  exact computable_add_gaussian_theta_transformations_3 (computable_add_gaussian_theta_transformations_3 (computable_add_gaussian_theta_transformations_3 (computable_add_gaussian_theta_transformations_3
    (computable_mul_gaussian_theta_transformations_3 hm (computable_add_gaussian_theta_transformations_3 (Computable.const 0)
      (computable_mul_gaussian_theta_transformations_3 (Computable.const 2) (computable_binary_composition_gaussian_theta_transformations hN hr))))
    (computable_ternary_composition_gaussian_theta_transformations hN hp hr)) (computability_of_ternary_op_q hN hp hr))
    (computability_of_ternary_op_s hN hp hr)) (computability_of_quaternary_op hN hp hb hr)

end Computability

private lemma cone_approximation_main {c₀ symplectic_orbit_axioms_bundle FP frobenius_lift_theta_axioms_bundle FS solution_constraints : ℕ → ℕ}
    (h_primitive_element : primitive_element_with_index_bound c₀ symplectic_orbit_axioms_bundle) (h_scaling_control : integral_scaling_with_prime_control FP)
    (bezout_height_bound_2 : bezout_with_height_bound frobenius_lift_theta_axioms_bundle) (cone_ext_bound : cone_extension_bound_gaussian_theta_transformations FS)
    (discriminant_bound_prop : discriminant_bound_property_gaussian_theta_transformations solution_constraints) {𝒞 : Cone} {N g d K C₀ : ℕ} (a₀ : 𝒞.θ) (α : 𝒞.A)
    (hsize : 𝒞.bounded_size_condition N) (hg : g ≤ N) (hd : d ≤ N) (hK : K ≤ N) (hC₀ : C₀ ≤ N)
    {E e_bound approximable_set_matroid_filtration_valuation computable_function_closure_3 idempotent_decomposition_properties algebraic_height_bounds_3 CA C : ℝ} (hE : E = 2 * N + solution_constraints N + 1)
    (h_coeff_map : e_bound = |(symplectic_orbit_axioms_bundle N : ℝ)| * (0 + 2 * E)) (h_span_ideal : approximable_set_matroid_filtration_valuation = |(FP N : ℝ)| * (N * N + 2 * E))
    (h_aeval_eq_3 : computable_function_closure_3 = (1 + N) * approximable_set_matroid_filtration_valuation + N)
    (solution_bundle_eq : idempotent_decomposition_properties = ((N * (N + 1) ^ (2 * N) : ℕ) : ℝ) + N * (2 * N * computable_function_closure_3))
    (hCs : algebraic_height_bounds_3 = |(FP N : ℝ)| * (N * idempotent_decomposition_properties + 2 * E))
    (hCA : CA = |(frobenius_lift_theta_axioms_bundle N : ℝ)| * (N * (algebraic_height_bounds_3 + idempotent_decomposition_properties) + 2 * E)) (hC : e_bound + approximable_set_matroid_filtration_valuation + computable_function_closure_3 + algebraic_height_bounds_3 + CA ≤ C) :
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D : table_data 𝒞 L L') (n : ℤ) (S : Finset ℕ),
      𝒞.cone_satisfaction d K a₀ α t y → D.moment_condition g t y → D.height_bound_condition_cone_data_arithmetic_conditions C₀ t y →
      (∀ v, logHeight ![(1 : L'), D.lift_to_away_den t y v] / finrank ℚ L' ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1)) →
      (∀ q ∈ S, q.Prime) → D.good_outside_finset S n t y →
      ∑ q ∈ S, Real.log q ≤ C₀ * (normalized_log_height_gaussian_theta_transformations_2 t + 1) →
      ∃ nonvanishing_product_condition_index_type : table_data 𝒞 L L', nonvanishing_product_condition_index_type.moment_condition g t y ∧ nonvanishing_product_condition_index_type.good_reduction_condition_cone_data_arithmetic_conditions S (c₀ N) t y ∧
        logHeight ![(1 : L'), nonvanishing_product_condition_index_type.l_prime] / finrank ℚ L' ≤ C * (normalized_log_height_gaussian_theta_transformations_2 t + 1) ∧
        logHeight ![(1 : L), nonvanishing_product_condition_index_type.sc_nnreal] / finrank ℚ L ≤ C * (normalized_log_height_gaussian_theta_transformations_2 t + 1) ∧
        logHeight ![(1 : L), nonvanishing_product_condition_index_type.s / D.s] / finrank ℚ L ≤ C * (normalized_log_height_gaussian_theta_transformations_2 t + 1) ∧
        (∀ v, logHeight ![(1 : L'), nonvanishing_product_condition_index_type.lift_to_away_den t y v] / finrank ℚ L' ≤ C * (normalized_log_height_gaussian_theta_transformations_2 t + 1)) ∧
        logHeight ![(1 : L'), nonvanishing_product_condition_index_type.G] / finrank ℚ L' ≤ C * (normalized_log_height_gaussian_theta_transformations_2 t + 1) ∧
        ∀ f, logHeight ![(1 : L'), nonvanishing_product_condition_index_type.A f] / finrank ℚ L' ≤ C * (normalized_log_height_gaussian_theta_transformations_2 t + 1) := by
  have h_extend_scalars_2 := (h_primitive_element N d hd).2
  have hD := discriminant_bound_prop 𝒞 N d hsize hd
  have h_finrank_le_s := cone_ext_bound 𝒞 N hsize
  obtain ⟨-, -, -, -, -, -, theta_s_le_theta, h_size_component, h_size_comp, -, h_size_bound_2, -, h_size_component_2, -, -⟩ := hsize
  have h_eval_zero_3 := h_scaling_control N d 𝒞.θ hd theta_s_le_theta
  have h_result_22 := h_scaling_control N d 𝒞.Φ hd h_size_comp
  have hB := bezout_height_bound_2 N d g 𝒞.Φ hd hg h_size_comp
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h_c0_le_n : (C₀ : ℝ) ≤ N := by exact_mod_cast hC₀
  have h_c0_nonneg : (0 : ℝ) ≤ C₀ := Nat.cast_nonneg C₀
  have h_card_le_n_3 : (Fintype.card 𝒞.θ : ℝ) ≤ N := by exact_mod_cast theta_s_le_theta
  have h_card_le_n_4 : (Fintype.card 𝒞.Φ : ℝ) ≤ N := by exact_mod_cast h_size_comp
  have h_weight_cond_2 : Fintype.card (𝒞.θ ⊕ 𝒞.η) ≤ 2 * N := by rw [Fintype.card_sum]; omega
  have eval_eq_value : (Fintype.card (𝒞.θ ⊕ 𝒞.η) : ℝ) ≤ 2 * N := by exact_mod_cast h_weight_cond_2
  have h_e_eq_zero : 0 ≤ E := by rw [hE]; positivity
  have nonneg_2 : 0 ≤ e_bound := by rw [h_coeff_map]; exact mul_nonneg (abs_nonneg _) (by linarith)
  have subring_nonneg : 0 ≤ approximable_set_matroid_filtration_valuation := by
    rw [h_span_ideal]; exact mul_nonneg (abs_nonneg _) (add_nonneg (mul_nonneg valuation_bound_submodule_2 valuation_bound_submodule_2) (by linarith))
  have closure_nonneg : 0 ≤ computable_function_closure_3 := by rw [h_aeval_eq_3]; exact add_nonneg (mul_nonneg (by linarith) subring_nonneg) valuation_bound_submodule_2
  have cast_nonneg_2 : (0 : ℝ) ≤ ((N * (N + 1) ^ (2 * N) : ℕ) : ℝ) := Nat.cast_nonneg _
  have solution_bundle_nonneg : 0 ≤ idempotent_decomposition_properties := by
    rw [solution_bundle_eq]; exact add_nonneg cast_nonneg_2 (mul_nonneg valuation_bound_submodule_2 (mul_nonneg (by linarith) closure_nonneg))
  have term_tixnex : 0 ≤ algebraic_height_bounds_3 := by
    rw [hCs]; exact mul_nonneg (abs_nonneg _) (add_nonneg (mul_nonneg valuation_bound_submodule_2 solution_bundle_nonneg) (by linarith))
  have h_ca_nonneg : 0 ≤ CA := by
    rw [hCA]
    exact mul_nonneg (abs_nonneg _)
      (add_nonneg (mul_nonneg valuation_bound_submodule_2 (add_nonneg term_tixnex solution_bundle_nonneg)) (by linarith))
  have energy_eq : (K : ℝ) + |(solution_constraints N : ℝ)| ≤ E := by
    have hKN : (K : ℝ) ≤ N := by exact_mod_cast hK
    rw [abs_of_nonneg (Nat.cast_nonneg _), hE]
    linarith
  have e_le_c : (C₀ : ℝ) + 1 ≤ E := by
    rw [hE]
    linarith [(Nat.cast_nonneg (solution_constraints N) : (0 : ℝ) ≤ solution_constraints N)]
  intro L L' _ _ _ _ _ t y D n S cone_satisfaction_2 hvalid _ existence_special_eigenvector hSp _ h_finite_support_3
  obtain ⟨total_coeff_degree, hgen, hrel, -, height_of_finite_family_nonneg, ⟨f₀, hf₀⟩, hdisc⟩ := cone_satisfaction_2
  obtain ⟨-, -, hDs, -, -⟩ := hvalid
  have left_kernel_of_one_minus_eps : 0 ≤ normalized_log_height_gaussian_theta_transformations_2 t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, normalized_log_height_gaussian_theta_transformations_2 t + 1 = Λ := ⟨_, rfl⟩
  rw [hΛ] at existence_special_eigenvector h_finite_support_3 hdisc ⊢
  have one_le_lambda : 1 ≤ Λ := by linarith
  have h_norm_nonzero : 0 ≤ Λ := by linarith
  have _ : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  have hfin : finrank ℚ L * finrank L L' = finrank ℚ L' := Module.finrank_mul_finrank ℚ L L'
  have he : 1 ≤ finrank L L' := Module.finrank_pos
  have h_discriminant_bound : finrank ℚ L ≤ d :=
    le_trans (by rw [← hfin]; exact Nat.le_mul_of_pos_right _ he) total_coeff_degree
  have tower_degree_lower_bound : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have h_finrank_pos_6 : (0 : ℝ) < finrank ℚ L' := by exact_mod_cast Module.finrank_pos
  have h_log_disc_nonneg := log_abs_discriminant_nonneg_integral_point_heights_3 L
  have h_log_discr_nonneg := log_abs_discriminant_nonneg_integral_point_heights_3 L'
  have h_etale_field : Real.log |(discr L : ℝ)| / finrank ℚ L ≤ E * Λ :=
    hdisc.trans (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (solution_constraints N : ℝ)]) h_norm_nonzero)
  have h_intro_71 : ∑ q ∈ S, Real.log (q : ℝ) + 1 ≤ E * Λ := by
    have h2 := mul_le_mul_of_nonneg_right e_le_c h_norm_nonzero
    nlinarith
  have h_log_disc_bound : Real.log |(discr L' : ℝ)| / finrank ℚ L' ≤ E * Λ := by
    have h := hD L L' total_coeff_degree t y hgen hrel
    have hlt : logHeight t + finrank ℚ L = finrank ℚ L * Λ := by
      rw [← hΛ]
      unfold normalized_log_height_gaussian_theta_transformations_2
      field_simp
    have h_frobenius_2 : (finrank ℚ L' : ℝ) = finrank ℚ L * finrank L L' := by exact_mod_cast hfin.symm
    have coroot_commutes_with_other_e : (1 : ℝ) ≤ finrank L L' := by exact_mod_cast he
    have P : 0 ≤ finrank ℚ L * Λ := mul_nonneg tower_degree_lower_bound.le h_norm_nonzero
    have he0 : (0 : ℝ) ≤ finrank L L' := by linarith
    have A1 := mul_le_mul_of_nonneg_left ((div_le_iff₀ tower_degree_lower_bound).mp hdisc) he0
    have A2 := mul_le_mul_of_nonneg_right (le_abs_self (solution_constraints N : ℝ)) P
    have coeff_map_ideal_image := le_mul_of_one_le_right (mul_nonneg (abs_nonneg (solution_constraints N : ℝ)) P) coroot_commutes_with_other_e
    have homogeneous_ideal_membership := mul_le_mul_of_nonneg_right energy_eq (mul_nonneg P he0)
    rw [hlt] at h
    rw [div_le_iff₀ h_finrank_pos_6, h_frobenius_2]
    linarith
  obtain ⟨S', hS'⟩ : ∃ S' : Finset Nat.Primes, S' = S.subtype Nat.Prime := ⟨_, rfl⟩
  have log_sum_bound_2 : ∑ q ∈ S', Real.log ((q : ℕ) : ℝ) = ∑ q ∈ S, Real.log (q : ℝ) := by
    subst hS'
    exact sum_log_primes_subtype_eq_height_absolute_value_bounds_3 S hSp
  have primes_subset : ∀ q (hq : q ∈ S), (⟨q, hSp q hq⟩ : Nat.Primes) ∈ S' := fun q hq => by
    subst hS'
    exact Finset.mem_subtype.mpr hq
  have h_z_nonneg : 0 ≤ ∑ q ∈ S, Real.log (q : ℝ) + 1 :=
    add_nonneg (Finset.sum_nonneg fun q _ => Real.log_natCast_nonneg q) zero_le_one
  obtain ⟨θ, theta_property, -, h_prime_bound_3, integral_generator⟩ := h_extend_scalars_2 L h_discriminant_bound S'
  obtain ⟨θ', h_theta_exists, -, h_theta_prime, h_theta_result⟩ := h_extend_scalars_2 L' total_coeff_degree S'
  rw [log_sum_bound_2] at integral_generator h_theta_result
  have hu : (fun a => D.s * t a) ≠ 0 := fun h => (mul_ne_zero hDs height_of_finite_family_nonneg) (congr_fun h a₀)
  obtain ⟨l, h_last_bound, h_l_property_2, h_l_bound_2, hlh⟩ := h_eval_zero_3 L h_discriminant_bound (fun a => D.s * t a) hu S'
  rw [log_sum_bound_2] at hlh
  have hsS : ∀ a, IsIntegral ℤ (l * D.s * t a) := fun a => by
    simpa only [mul_assoc] using h_l_property_2 a
  set x := 𝒞.cone_eval_map (l * D.s) t y with hx
  have hWx : (fun f => aeval x (𝒞.W f)) ≠ 0 := by
    intro h
    apply hf₀
    have := congr_fun h f₀
    simp only [hx, aeval_cone_decomposition, Pi.zero_apply] at this
    exact (mul_eq_zero.mp this).resolve_left
      (pow_ne_zero _ ((map_ne_zero _).mpr (mul_ne_zero h_last_bound hDs)))
  obtain ⟨σ, h_sigma_exists_2, h_sigma_12, h_coeff_degree_3, h_total_coeff_3⟩ := h_result_22 L' total_coeff_degree _ hWx S'
  rw [log_sum_bound_2] at h_total_coeff_3
  have hω : (fun f => σ * aeval x (𝒞.W f)) ≠ 0 := by
    intro h
    apply hWx
    funext f
    have := congr_fun h f
    simpa [h_sigma_exists_2] using this
  obtain ⟨A, h_a_exists, hAint, h_remaining_9⟩ := hB L' total_coeff_degree _ S' hω h_sigma_12 h_coeff_degree_3
  rw [log_sum_bound_2] at h_remaining_9
  have h_large_prime : logHeight ![(1 : L), l] / finrank ℚ L ≤ approximable_set_matroid_filtration_valuation * Λ := by
    have hb : ∀ a, logHeight ![(1 : L), D.s * t a] / finrank ℚ L ≤ C₀ * Λ := fun a => by
      rw [← logHeight_algebraMap_finrank_ratio (L' := L')]
      exact existence_special_eigenvector (Sum.inl a)
    have hX := sum_div_bound_by_card hb
    have h_card_bound_37 : (Fintype.card 𝒞.θ : ℝ) * (C₀ * Λ) ≤ N * N * Λ := by
      have h1 : (Fintype.card 𝒞.θ : ℝ) * C₀ ≤ N * N := mul_le_mul h_card_le_n_3 h_c0_le_n h_c0_nonneg valuation_bound_submodule_2
      have := mul_le_mul_of_nonneg_right h1 h_norm_nonzero
      linarith
    have h := bound_h_over_d_height_absolute_value_bounds_3 tower_degree_lower_bound (Finset.sum_nonneg fun a _ => logHeight_nonneg _) h_log_disc_nonneg
      h_z_nonneg hlh (a := N * N) (hX.trans h_card_bound_37) h_etale_field h_intro_71
    rw [h_span_ideal]
    exact h
  have h_log_height_bound_2 : logHeight ![(1 : L'), algebraMap L L' l] / finrank ℚ L' ≤ approximable_set_matroid_filtration_valuation * Λ := by
    rw [logHeight_algebraMap_finrank_ratio]
    exact h_large_prime
  have h_log_height_bound : ∀ v, logHeight ![(1 : L'), x v] / finrank ℚ L' ≤ computable_function_closure_3 * Λ := fun v => by
    have e : x v = algebraMap L L' l ^ 𝒞.action_2 v * D.lift_to_away_den t y v := by
      rcases v with a | j <;>
        simp [hx, Cone.cone_eval_map, table_data.lift_to_away_den, Cone.action_2, mul_pow, mul_assoc]
    have hw : (𝒞.action_2 v : ℝ) ≤ 1 + N := by
      rcases v with a | j
      · simp only [Cone.action_2, Sum.elim_inl, Nat.cast_one]
        linarith
      · simp only [Cone.action_2, Sum.elim_inr]
        have := (Nat.cast_le (α := ℝ)).mpr (h_size_bound_2 j)
        linarith
    have h1 := logHeight_mul_le_add (algebraMap L L' l ^ 𝒞.action_2 v) (D.lift_to_away_den t y v)
    rw [logHeight_pow_eq_mul] at h1
    have h2 := (div_le_iff₀ h_finrank_pos_6).mp (existence_special_eigenvector v)
    have weighted_summable_submodule := mul_le_mul_of_nonneg_left ((div_le_iff₀ h_finrank_pos_6).mp h_log_height_bound_2)
      (Nat.cast_nonneg (𝒞.action_2 v))
    have zmod_two := mul_le_mul_of_nonneg_right hw (mul_nonneg (mul_nonneg subring_nonneg h_norm_nonzero) h_finrank_pos_6.le)
    have binary_cubic_form := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_c0_le_n h_norm_nonzero) h_finrank_pos_6.le
    rw [e, div_le_iff₀ h_finrank_pos_6, h_aeval_eq_3]
    linarith
  have hW : ∀ f, logHeight ![(1 : L'), aeval x (𝒞.W f)] / finrank ℚ L' ≤ idempotent_decomposition_properties * Λ := fun f => by
    have h := logHeight_aeval_bound_height_absolute_value_bounds_3 (𝒞.W f) L' x
    have hBf := log_coeff_sum_bound_height_absolute_value_bounds_3 (𝒞.W f) N (h_size_component_2 f).1 (h_size_component_2 f).2 h_weight_cond_2
    have hs : (∑ v, logHeight ![(1 : L'), x v]) ≤
        Fintype.card (𝒞.θ ⊕ 𝒞.η) * (computable_function_closure_3 * Λ) * finrank ℚ L' := by
      have := sum_div_bound_by_card (d := (finrank ℚ L' : ℝ)) h_log_height_bound
      rwa [div_le_iff₀ h_finrank_pos_6] at this
    have hs' := mul_le_mul_of_nonneg_right eval_eq_value (mul_nonneg (mul_nonneg closure_nonneg h_norm_nonzero) h_finrank_pos_6.le)
    have total_degree_le_n : ((𝒞.W f).totalDegree : ℝ) ≤ N := by exact_mod_cast (h_size_component_2 f).1
    have wronskian_valuation_bounds : ((𝒞.W f).totalDegree : ℝ) * (∑ v, logHeight ![(1 : L'), x v]) ≤
        N * (2 * N * (computable_function_closure_3 * Λ * finrank ℚ L')) :=
      mul_le_mul total_degree_le_n (by linarith) (Finset.sum_nonneg fun v _ => logHeight_nonneg _) valuation_bound_submodule_2
    have G2 : (finrank ℚ L' : ℝ) * Real.log (1 + ∑ d ∈ (𝒞.W f).support, |((𝒞.W f).coeff d : ℝ)|) ≤
        finrank ℚ L' * (((N * (N + 1) ^ (2 * N) : ℕ) : ℝ) * Λ) :=
      mul_le_mul_of_nonneg_left (hBf.trans (le_mul_of_one_le_right cast_nonneg_2 one_le_lambda)) h_finrank_pos_6.le
    rw [div_le_iff₀ h_finrank_pos_6, solution_bundle_eq]
    linarith
  have h_sigma_in_s : logHeight ![(1 : L'), σ] / finrank ℚ L' ≤ algebraic_height_bounds_3 * Λ := by
    have hX := sum_div_bound_by_card hW
    have card_bound_9 : (Fintype.card 𝒞.Φ : ℝ) * (idempotent_decomposition_properties * Λ) ≤ N * idempotent_decomposition_properties * Λ := by
      have := mul_le_mul_of_nonneg_right h_card_le_n_4 (mul_nonneg solution_bundle_nonneg h_norm_nonzero)
      linarith
    have h := bound_h_over_d_height_absolute_value_bounds_3 h_finrank_pos_6 (Finset.sum_nonneg fun f _ => logHeight_nonneg _) h_log_discr_nonneg
      h_z_nonneg h_total_coeff_3 (a := N * idempotent_decomposition_properties) (hX.trans card_bound_9) h_log_disc_bound h_intro_71
    rw [hCs]
    exact h
  have trace_decomp_witness : ∀ f, logHeight ![(1 : L'), σ * aeval x (𝒞.W f)] /
      finrank ℚ L' ≤ (algebraic_height_bounds_3 + idempotent_decomposition_properties) * Λ := fun f => by
    have h1 := logHeight_mul_le_add σ (aeval x (𝒞.W f))
    have h2 := h_sigma_in_s
    have h3 := hW f
    rw [div_le_iff₀ h_finrank_pos_6] at h2 h3 ⊢
    linarith
  have analytic_bound : ∀ f, logHeight ![(1 : L'), A f] / finrank ℚ L' ≤ CA * Λ := fun f => by
    have hX := sum_div_bound_by_card trace_decomp_witness
    have card_bound_9 : (Fintype.card 𝒞.Φ : ℝ) * ((algebraic_height_bounds_3 + idempotent_decomposition_properties) * Λ) ≤ N * (algebraic_height_bounds_3 + idempotent_decomposition_properties) * Λ := by
      have := mul_le_mul_of_nonneg_right h_card_le_n_4 (mul_nonneg (add_nonneg term_tixnex solution_bundle_nonneg) h_norm_nonzero)
      linarith
    have h := bound_h_over_d_height_absolute_value_bounds_3 h_finrank_pos_6 (Finset.sum_nonneg fun f _ => logHeight_nonneg _) h_log_discr_nonneg
      h_z_nonneg (h_remaining_9 f) (a := N * (algebraic_height_bounds_3 + idempotent_decomposition_properties)) (hX.trans card_bound_9) h_log_disc_bound h_intro_71
    rw [hCA]
    exact h
  have hle : ∀ {c : ℝ}, c ≤ e_bound + approximable_set_matroid_filtration_valuation + computable_function_closure_3 + algebraic_height_bounds_3 + CA → c * Λ ≤ C * Λ :=
    fun hc => mul_le_mul_of_nonneg_right (hc.trans hC) h_norm_nonzero
  refine ⟨⟨θ', θ, l * D.s, σ⁻¹, A⟩, ⟨h_theta_exists, theta_property, mul_ne_zero h_last_bound hDs, inv_ne_zero h_sigma_exists_2, ?_⟩,
    ⟨⟨θ, rfl, fun q hq => h_prime_bound_3 _ (primes_subset q hq)⟩, ⟨θ', rfl, fun q hq => h_theta_prime _ (primes_subset q hq)⟩,
      fun q hq => ⟨?_, ?_, ?_, ?_⟩⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ∑ f, A f * aeval x (𝒞.W f) ^ g = σ⁻¹ ^ g
    rw [inv_pow]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← h_a_exists, Finset.sum_mul]
    exact Finset.sum_congr rfl fun f _ => by simp only [mul_pow]; ring
  · intro w hw
    refine ⟨fun a => integral_element_valuation_bounded_gaussian_theta_transformations w ((hsS a).algebraMap), ?_⟩
    exact valuation_transfer_algebra_map (hSp q hq) (fun a => l * D.s * t a) hsS
      (fun w hw => (h_l_bound_2 _ (primes_subset q hq) w hw).imp fun a ha => by simpa only [mul_assoc] using ha)
      w hw
  · intro j w _
    exact integral_element_valuation_bounded_gaussian_theta_transformations w ((h_finrank_le_s L L' t y hrel).1 (l * D.s) hsS j)
  · intro f w hw
    exact hAint f _ (primes_subset q hq) w hw
  · intro w hw
    have h_norm_bound_3 : ∀ f, (⟨θ', θ, l * D.s, σ⁻¹, A⟩ : table_data 𝒞 L L').omega t y f =
        σ * aeval x (𝒞.W f) := fun f => by
      simp only [hx, table_data.omega, table_data.lift_to_away_den, div_inv_eq_mul, mul_comm]
    simp only [h_norm_bound_3]
    exact ⟨fun f => integral_element_valuation_bounded_gaussian_theta_transformations w (h_sigma_12 f), h_coeff_degree_3 _ (primes_subset q hq) w hw⟩
  · have h := bound_h_over_d_height_absolute_value_bounds_3 h_finrank_pos_6 le_rfl h_log_discr_nonneg h_z_nonneg (X := 0) (C := symplectic_orbit_axioms_bundle N) (a := 0)
      (show logHeight ![(1 : L'), (θ' : L')] ≤ (symplectic_orbit_axioms_bundle N : ℝ) * (0 + Real.log |(discr L' : ℝ)| +
        finrank ℚ L' * (∑ q ∈ S, Real.log (q : ℝ) + 1)) by rw [zero_add]; exact h_theta_result)
      (by simp) h_log_disc_bound h_intro_71
    rw [← h_coeff_map] at h
    exact h.trans (hle (by linarith))
  · have h := bound_h_over_d_height_absolute_value_bounds_3 tower_degree_lower_bound le_rfl h_log_disc_nonneg h_z_nonneg (X := 0) (C := symplectic_orbit_axioms_bundle N) (a := 0)
      (show logHeight ![(1 : L), (θ : L)] ≤ (symplectic_orbit_axioms_bundle N : ℝ) * (0 + Real.log |(discr L : ℝ)| +
        finrank ℚ L * (∑ q ∈ S, Real.log (q : ℝ) + 1)) by rw [zero_add]; exact integral_generator)
      (by simp) h_etale_field h_intro_71
    rw [← h_coeff_map] at h
    exact h.trans (hle (by linarith))
  · change logHeight ![(1 : L), l * D.s / D.s] / finrank ℚ L ≤ _
    rw [mul_div_cancel_right₀ _ hDs]
    exact h_large_prime.trans (hle (by linarith))
  · exact fun v => (h_log_height_bound v).trans (hle (by linarith))
  · change logHeight ![(1 : L'), σ⁻¹] / finrank ℚ L' ≤ _
    rw [logHeight_inv_eq]
    exact h_sigma_in_s.trans (hle (by linarith))
  · exact fun f => (analytic_bound f).trans (hle (by linarith))

theorem main_result_109 : implies_exists_computable_pair_bound := by
  rintro ⟨c₀, symplectic_orbit_axioms_bundle, term_bsvlhr, h_axiom_2, h_primitive_element⟩ ⟨FP, h_axiom, h_scaling_control⟩ ⟨frobenius_lift_theta_axioms_bundle, h_frobenius_lift_3, bezout_height_bound_2⟩ ⟨FS, -, cone_ext_bound⟩ ⟨solution_constraints, h_solution_constraints, discriminant_bound_prop⟩
  refine ⟨c₀, fun N => dim_bound_total N (symplectic_orbit_axioms_bundle N) (FP N) (frobenius_lift_theta_axioms_bundle N) (solution_constraints N), term_bsvlhr,
    computability_of_quinary_op Computable.id h_axiom_2 h_axiom h_frobenius_lift_3 h_solution_constraints, ?_⟩
  intro 𝒞 N g d K C₀ a₀ α hsize hg hd hK hC₀
  have abs_fp_eq_fp : |(FP N : ℝ)| = FP N := abs_of_nonneg (Nat.cast_nonneg _)
  have h_witness_70 : |(frobenius_lift_theta_axioms_bundle N : ℝ)| = frobenius_lift_theta_axioms_bundle N := abs_of_nonneg (Nat.cast_nonneg _)
  have h_norm_bound_4 : |(symplectic_orbit_axioms_bundle N : ℝ)| = symplectic_orbit_axioms_bundle N := abs_of_nonneg (Nat.cast_nonneg _)
  refine ⟨(h_primitive_element N d hd).1, cone_approximation_main h_primitive_element h_scaling_control bezout_height_bound_2 cone_ext_bound discriminant_bound_prop a₀ α hsize hg hd
    hK hC₀ (E := two_times_cube N (solution_constraints N)) (approximable_set_matroid_filtration_valuation := dim_bound_p_scaled N (FP N) (solution_constraints N))
    (computable_function_closure_3 := dim_bound_linear_scaled N (FP N) (solution_constraints N)) (idempotent_decomposition_properties := dim_bound_exponential N (FP N) (solution_constraints N))
    (algebraic_height_bounds_3 := dim_bound_p_combined N (FP N) (solution_constraints N)) (CA := dim_bound_b_combined N (FP N) (frobenius_lift_theta_axioms_bundle N) (solution_constraints N))
    (by unfold two_times_cube; push_cast; ring) rfl
    (by rw [abs_fp_eq_fp]; unfold dim_bound_p_scaled; push_cast; ring) (by unfold dim_bound_linear_scaled; push_cast; ring)
    (by unfold dim_bound_exponential; push_cast; ring) (by rw [abs_fp_eq_fp]; unfold dim_bound_p_combined; push_cast; ring)
    (by rw [h_witness_70]; unfold dim_bound_b_combined; push_cast; ring)
    (le_of_eq (by rw [h_norm_bound_4]; unfold dim_bound_total; push_cast; ring))⟩

end bounded_height_framework.gaussian_theta_transformations
