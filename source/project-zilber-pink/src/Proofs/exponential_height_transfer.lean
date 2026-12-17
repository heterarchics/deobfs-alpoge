import Proofs.exponential_bound_arithmetic

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.smoothness_elimination_density.H.X
open MvPolynomial W V K
open algebraic_closure_elimination (combined_structural_conditions_analytic_coordinate_subalgebra)
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C)

abbrev data_structure_height_bounds_and_theta_series_approximation {e : ℕ} (B : ℝ) (k : ℕ) (a : ℂ) (t : Fin e → ℂ) : Prop :=
  structure_ambient_group_axioms (Set.univ : Set Unit) B k (fun _ => a) fun _ => (Fin.cons 1 t : Fin (e + 1) → ℂ)
abbrev integral_matrix {e : ℕ} (k : ℕ) (a : ℂ) (t : Fin e → ℂ) : Prop :=
  Int (Set.univ : Set Unit) algebraic_closure_Q_in_C k (fun _ => a) fun _ => (Fin.cons 1 t : Fin (e + 1) → ℂ)
def local_data_structure_local_embedding_approximation_2 (e : ℕ) (c : ℝ) : Prop := ∀ (t : Fin e → ℂ) (k : ℕ) (B : ℝ) (a : ℂ), AlgebraicIndependent ℚ t → integral_matrix k a t →
  (∀ O, matrix_determinant_diophantine_approximation.is_p_adic_valuation_cond t O → a ∈ O) → weight_exception_sum_bound t 2 (Real.exp B) a → data_structure_height_bounds_and_theta_series_approximation (B + c * k) k a t
def finite_generation_bound (c : ℕ) : Prop := ∀ (κ : Type) (t : κ → ℂ) (x : Fin 2 → ℂ) Q f, (∀ i, triangular_group_structure Q t (x i)) → triangular_group_structure Q x f → triangular_group_structure ((Q + 2) ^ c) t f
variable {c₃ h_witness_32 r r' Q Q' Q₂ w w' ν μ : ℕ} {B a₁ a₂ c₄ : ℝ} {d d' : ℂ}
theorem index_type_constructor {e e' m m' : ℕ} (h : e' = e) (pt : complex_structure_data e c₃) (cl : local_data_structure_local_embedding_approximation_2 e c₄) (rk : finite_generation_bound h_witness_32) {t : Fin e' → ℂ} {x : Fin e → ℂ} {δ} {b : Fin r → ℂ}
    {F : Subfield ℂ} {E : IntermediateField F ℂ} {q} {u G G' K A : ℂ} (du : Dual t δ) (hF : F = main_structure_holds t ⊔ .closure (.range b))
    (hb : ∀ i, triangular_group_structure Q t (b i)) (fd : FiniteDimensional F E) (ga : IsGalois F E) (dvd_map : Module.finrank F E ∣ ν)
    (hx : ∀ j, x j ∈ E ∧ int_weight_to_lie x (q j) ≠ 0 ∧ (q j).totalDegree ≤ Q ∧ ∀ i, j < i → (q j).degreeOf i = 0) (hu : u ∈ E)
    (theta_log_map : auxiliary_structure_hypotheses_transcendence_flatness_framework q x B w (d * (u / G))) (d0 : d ≠ 0 ∧ bounded_integral_element_conjecture_hypothesis_coercions B d) (h_finrank_nonneg_2 : d' ≠ 0 ∧ bounded_integral_element_conjecture_hypothesis_coercions B d') (cone_membership_divisibility : data_structure_height_bounds_and_theta_series_approximation B m (d * G) x) (h_dist_le_one : data_structure_height_bounds_and_theta_series_approximation B m' (d' * G') t)
    (K0 : K ≠ 0) (hK : K = ((Matrix.of fun i j => δ i (x (Fin.cast h j))).det ^ w / G) ^ w' * G' ^ w) (Q_nonneg_diagonal : 0 < Q₂)
    (r1 : ∀ j y, y = K * (Fin.cons 1 x : Fin (e + 1) → ℂ) j → IsIntegral (main_structure_holds t) y → triangular_group_structure Q₂ t y)
    (hμ : μ = (ν * Q.factorial ^ (r + 1)) ^ (e * w)) (x1 : exp_bound_exponential_bounds_separability_subfields a₁ μ) (c0_prime_bound : exp_bound_exponential_bounds_separability_subfields a₂ ((Q + (Q₂ + 2) ^ h_witness_32 + 2) ^ (c₃ * w)))
    (hA : A = (μ * d) ^ w' * d' ^ w * (K * u ^ w')) (r2 : IsIntegral (main_structure_holds t) A → integral_matrix w A t) :
    data_structure_height_bounds_and_theta_series_approximation (w' * (a₁ + (B + a₂)) + w * B + c₄ * w) w A t := by
  subst h
  replace hK : K = ((Matrix.of fun i j => δ i (x j)).det ^ w / G) ^ w' * G' ^ w := hK
  have tsum_power_series := fun j => tuple_range_le_generated_subfield (tuple_element_in_range (t := t) j)
  have FS : F ≤ LT_condition_structure t := hF ▸ sup_le tuple_range_le_generated_subfield (Subfield.closure_le.2 (Set.range_subset_iff.2 fun i =>
    let ⟨_, a, _, c, z⟩ := hb i; root_of_poly_with_integral_coeffs_in_subfield a (fun m => (c m).2) tsum_power_series z))
  have lie_algebra_polynomial_separation : ∀ y ∈ E, y ∈ LT_condition_structure t := fun y k => integral_over_subfield_stays_in_generated FS ((IsIntegral.of_finite F (⟨y, k⟩ : E)).map E.val)
  have valid_pair_predicate := fun j => lie_algebra_polynomial_separation _ (hx j).1
  have product_distribution_via_fin : (Matrix.of fun i j => δ i (x j)).det ∈ LT_condition_structure t := by
    rw [Matrix.det_apply']
    exact sum_mem fun σ _ => mul_mem (intCast_mem _ _) (prod_mem fun j _ =>
      dual_derivations_and_valuations.lift_matrix_invariance _ (fun a k => ⟨tuple_range_le_generated_subfield k, tuple_range_le_generated_subfield (dual_derivations_and_valuations.dual_deriv_preserves_fraction_ring du _ a k)⟩) (valid_pair_predicate j) (membership_iff_integral_over_tuple.1 (valid_pair_predicate j)))
  have quaternion_lie_algebra_lift : K ∈ LT_condition_structure t := hK ▸ mul_mem (pow_mem (div_mem (pow_mem product_distribution_via_fin _)
    (scaled_function_membership cone_membership_divisibility (Set.mem_univ ()) d0 (Fin.cases (one_mem _) valid_pair_predicate))) _) (pow_mem (scaled_function_membership h_dist_le_one (Set.mem_univ ()) h_finrank_nonneg_2 (Fin.cases (one_mem _) tsum_power_series)) _)
  obtain ⟨p1, p2⟩ := pt r Q _ w ν B t x δ b F E q _ du hF hb fd ga dvd_map (fun j => ⟨(hx j).1, rk _ t ![K * x j, K] Q₂ _ (Fin.forall_fin_two.2
    ⟨r1 j.succ _ rfl (membership_iff_integral_over_tuple.1 (mul_mem quaternion_lie_algebra_lift (valid_pair_predicate j))), r1 0 _ (mul_one K).symm (membership_iff_integral_over_tuple.1 quaternion_lie_algebra_lift)⟩) (single_generator_satisfies_condition 0 1 K0 (by simp) Q_nonneg_diagonal), (hx j).2⟩) theta_log_map
  have i := r2 (membership_iff_integral_over_tuple.1 (hA ▸ mul_mem (mul_mem (pow_mem (mul_mem (natCast_mem _ _) (algebraic_closure_in_generated_subfield (map_int_to_rat d0.2.1))) _) (pow_mem (algebraic_closure_in_generated_subfield (map_int_to_rat h_finrank_nonneg_2.2.1)) _))
    (mul_mem quaternion_lie_algebra_lift (pow_mem (lie_algebra_polynomial_separation _ hu) _))))
  rw [← hμ] at p1
  have eA : A = (μ * (d * (u / G) * (Matrix.of fun i j => δ i (x j)).det ^ w)) ^ w' * (d' * G') ^ w := by rw [hA, hK]; ring
  obtain ⟨l1, choice_q_H_pi_bound⟩ := le_pointwise_from_family h_dist_le_one (Set.mem_univ ())
  have h_flat_case_cond : ∀ O, matrix_determinant_diophantine_approximation.is_p_adic_valuation_cond t O → ∀ j, 1 * t j ∈ O := fun O o j => by
    simpa using (dual_derivations_and_valuations.commutation_with o (X j) 1).2 fun μ => by rw [coeff_X]; split_ifs <;> simp
  generalize d * (u / G) * (Matrix.of fun i j => δ i (x j)).det ^ w = g at *
  refine cl t w _ A ((derivations_and_chain_rules.lift_equiv du).restrictScalars (algebraMap ℚ algebraic_closure_Q_in_C).injective) i (fun O o => eA ▸ mul_mem (pow_mem (p1 O o) _)
    (pow_mem (by simpa using l1 O 1 (Fin.cases (by simp) (h_flat_case_cond O o))) _)) fun σ => (p2 σ).imp fun S => And.imp_right fun k φ a b c => ?_
  have matrix_right_inverse : ‖φ g‖ ≤ Real.exp (B + a₂) := (k φ a b c).trans (by
    rw [Real.exp_add]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast c0_prime_bound.2) (Real.exp_pos _).le)
  have matrix_left_inverse : ‖φ (d' * G')‖ ≤ Real.exp B := (choice_q_H_pi_bound φ).trans (mul_le_of_le_one_right (Real.exp_pos _).le (pow_le_one₀ (norm_nonneg _)
    ((pi_norm_le_iff_of_nonneg zero_le_one).2 (Fin.cases (by simp) fun j => (norm_le_pi_norm (φ ∘ t) j).trans b))))
  have unit_shift_lemma := x1.2
  rw [eA, map_mul, map_pow, map_pow, map_mul φ (μ : ℂ), map_natCast, norm_mul, norm_pow, norm_pow, norm_mul, Complex.norm_natCast, Real.exp_add,
    Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_add]
  gcongr

theorem integral_scalar_integer {A : Type} {Y : Set A} {e k : ℕ} {G : A → ℂ} {s : A → Fin (e + 1) → ℂ} {y} (h : structure_ambient_group_axioms Y B k (fun y => d * G y) s) (m : y ∈ Y)
    (n : s y 0 ≠ 0) : data_structure_height_bounds_and_theta_series_approximation B k (d * (G y / s y 0 ^ k)) (ratio_sequence (s y)) :=
  singleton_index_property h m (s y 0)⁻¹ (by ring) fun j => (normalize_first_entry n j).trans (div_eq_inv_mul _ _)
theorem generalized_height_transfer {e e' k : ℕ} (h : e' = e) (pt : complex_structure_data e c₃) (cl : local_data_structure_local_embedding_approximation_2 e c₄) (rk : finite_generation_bound h_witness_32) {z : Fin r → ℂ} {z' : Fin r' → ℂ}
    {A : Fin (e + 1) → Fin r → ℂ} {A' : Fin (e' + 1) → Fin r' → ℂ} {s s'} (a : ∀ j i, A j i ∈ algebraic_closure_Q_in_C) (a' : ∀ j i, A' j i ∈ algebraic_closure_Q_in_C)
    (u : ∀ j, s j = ∑ i, A j i * z i) (u' : ∀ j, s' j = ∑ i, A' j i * z' i) (s0 : s 0 ≠ 0) (h_coefficient_update : s' 0 ≠ 0) {J W W' l l' : ℂ}
    (ξ : Fin e' → Derivation ℚ ℂ ℂ) (eisenstein_lambert_series : J ≠ 0) (g_at_base : l * W ^ w ≠ 0) (h_g_exists_2 : l' * W' ^ (k + 1) ≠ 0)
    (v : log_ratio_expr (fun j => s (j.cast (congrArg (· + 1) h))) (fun j a => ξ a (s (j.cast (congrArg (· + 1) h)))) = J * W)
    (v' : log_ratio_expr s' (fun j a => ξ a (s' j)) = W') (co : ∃ E : IntermediateField (apply_group_element_at_index z') ℂ, FiniteDimensional (apply_group_element_at_index z') E ∧ IsGalois (apply_group_element_at_index z') E ∧
      Module.finrank (apply_group_element_at_index z') E ∣ ν ∧ apply_group_element_at_index z ≤ E.toSubfield) (hb : ∀ i, triangular_group_structure Q' (ratio_sequence s') (z' i / s' 0)) {q} (q0 : ∀ j, int_weight_to_lie (ratio_sequence s) (q j) ≠ 0)
    (three_way_shifted_sum : ∀ j, (q j).totalDegree ≤ Q ∧ ∀ i, j < i → (q j).degreeOf i = 0) {i}
    (theta_log_map : auxiliary_structure_hypotheses_transcendence_flatness_framework q (ratio_sequence s) B w (d * (z i * s 0 ^ (w * (e + 1)) / (l * W ^ w)))) (d0 : d ≠ 0 ∧ bounded_integral_element_conjecture_hypothesis_coercions B d) (h_finrank_nonneg_2 : d' ≠ 0 ∧ bounded_integral_element_conjecture_hypothesis_coercions B d')
    (cone_membership_divisibility : data_structure_height_bounds_and_theta_series_approximation B (w * (e + 1) + 1) (d * (l * W ^ w / s 0 ^ (w * (e + 1) + 1))) (ratio_sequence s))
    (h_dist_le_one : data_structure_height_bounds_and_theta_series_approximation B ((k + 1) * (e' + 1) + 1) (d' * (l' * W' ^ (k + 1) / s' 0 ^ ((k + 1) * (e' + 1) + 1))) (ratio_sequence s')) (Q_nonneg_diagonal : 0 < Q₂)
    (r1 : ∀ j f, f = l' ^ w / l ^ (k + 1) * ((J ^ w * s 0) ^ k * (J ^ w * s j)) / s' 0 ^ w → IsIntegral (main_structure_holds (ratio_sequence s')) f → triangular_group_structure Q₂ (ratio_sequence s') f)
    (hμ : μ = (ν * (Q + Q').factorial ^ (r' + 1)) ^ (e * w)) (x1 : exp_bound_exponential_bounds_separability_subfields a₁ μ) (c0_prime_bound : exp_bound_exponential_bounds_separability_subfields a₂ ((Q + Q' + (Q₂ + 2) ^ h_witness_32 + 2) ^ (c₃ * w))) {f : ℂ}
    (hf : f = (μ * d) ^ (k + 1) * d' ^ w * (l' ^ w / l ^ (k + 1) * (J ^ w * z i) ^ (k + 1)))
    (r2 : IsIntegral (main_structure_holds (ratio_sequence s')) (f / s' 0 ^ w) → integral_matrix w (f / s' 0 ^ w) (ratio_sequence s')) :
    structure_ambient_group_axioms (Set.univ : Set Unit) ((k + 1 : ℕ) * (a₁ + (B + a₂)) + w * B + c₄ * w) w (fun _ => f) fun _ => s' := by
  obtain ⟨F, fd, ga, nu, le⟩ := co
  obtain ⟨δ, du, hK⟩ := dual_rep (l' := l') (w' := k + 1) h ξ s0 h_coefficient_update v v' g_at_base (ne_zero_pow k.succ_ne_zero (right_ne_zero_of_mul h_g_exists_2))
  obtain ⟨a1, a2, -⟩ := eq_integer_lift a z u s0
  have p_adic_prime_nonzero := left_ne_zero_of_mul g_at_base
  have h_l_exists_4 := left_ne_zero_of_mul h_g_exists_2
  rw [show z i * s 0 ^ (w * (e + 1)) / (l * W ^ w) = z i / s 0 / (l * W ^ w / s 0 ^ (w * (e + 1) + 1)) by
    rw [div_div_div_eq, pow_succ', mul_left_comm, mul_div_mul_left _ _ s0]] at theta_log_map
  exact singleton_index_property (index_type_constructor h pt cl rk du (eq_integer_lift a' z' u' h_coefficient_update).2.2 (fun i => transform_preserves_nonvanishing_and_bounds_height (hb i) (Nat.le_add_left Q' Q)) fd ga nu
    (fun j => ⟨le (a2 j), q0 j, (three_way_shifted_sum j).1.trans (Nat.le_add_right Q Q'), (three_way_shifted_sum j).2⟩) (le (a1 i)) theta_log_map d0 h_finrank_nonneg_2 cone_membership_divisibility h_dist_le_one (by
      simp [eisenstein_lambert_series, p_adic_prime_nonzero, h_l_exists_4, s0, h_coefficient_update]) hK Q_nonneg_diagonal (fun j f u => r1 j f (by rw [u, normalize_first_entry s0]; field_simp; ring)) hμ x1 c0_prime_bound (by
      rw [hf, mul_div_assoc, div_mul_eq_mul_div (_ * _), mul_assoc (_ / _), ← mul_pow, mul_assoc (J ^ w), mul_div_cancel₀ _ s0]) r2)
    (Set.mem_univ ()) (s' 0) (mul_div_cancel₀ _ (pow_ne_zero _ h_coefficient_update)).symm fun j => by rw [normalize_first_entry h_coefficient_update, mul_div_cancel₀ _ h_coefficient_update]
variable {D D' : data_bundle_almost_complex_lattice_automorphic} {M M' M'' L Δ : ℕ} {z : vec_2 D.n ℝ → Fin r → ℂ} {z' : vec_2 D'.n ℝ → Fin r' → ℂ} {β : Fin (derivation_as_end D) → vec_2 D.n ℂ}
  {β' : Fin (derivation_as_end D') → vec_2 D'.n ℂ} {lam h_poly_witness : ℂ}
theorem option_elim_preserves_property {κ : Type} {a} {s : _ → κ → ℂ} (h : D.smooth_decay_condition a) (h' : ∀ j, D.smooth_decay_condition (s · j)) (o : Option κ) : D.smooth_decay_condition fun x => o.elim (a x) (s x) := by
  cases o
  exacts [h, h' _]
theorem sum_elim_preserves_property {κ κ' : Type} {s : _ → κ → ℂ} {s' : _ → κ' → ℂ} (h : ∀ j, D.smooth_decay_condition (s · j)) (h' : ∀ j, D.smooth_decay_condition (s' · j)) (o) :
    D.smooth_decay_condition fun x => Sum.elim (s x) (s' x) o := by
  cases o
  exacts [h _, h' _]
theorem scaled_option_elim_property {cd} (lam : ℂ) (A) (c : local_chart_structure_nonvanishing_interpolation D β cd) (E : embedding_data_automorphic_transfer_framework D M w z Δ) (o : Option (Fin r)) :
    D.smooth_decay_condition fun x => o.elim (lam * taylor_determinant D β (sc_from_ack_two z A) x ^ w) (z x) :=
  option_elim_preserves_property ((theta_submodule D).mul_mem ((theta_submodule D).algebraMap_mem lam) ((theta_submodule D).pow_mem (c.composition_integrability fun j => (linear_map_component_symplectic_property E A j).1.1) w)) (fun i => (E.theta_specialization i).1.1) o
theorem derivation_wronskian_identity_exponential_bounds_separability_subfields {s : vec_2 D.n ℝ → Fin (derivation_as_end D + 1) → ℂ} {y} {ξ : Fin (derivation_as_end D) → Derivation ℚ ℂ ℂ} (h : ∀ a j, ξ a (s y j) = prime_span_is_prime D (β a) (s · j) y) :
    log_ratio_expr (s y) (fun j a => ξ a (s y j)) = taylor_determinant D β s y := congrArg (log_ratio_expr _) (funext₂ fun j a => h a j)
theorem self_add_zero_implies_zero {cd h_cont_diff_4 A A' q q' π J} (standard_derivative_on_ratfunc : derivations_extend_to_transcendence_basis) (c : local_chart_structure_nonvanishing_interpolation D β cd) (c' : local_chart_structure_nonvanishing_interpolation D' β' h_cont_diff_4) (E : embedding_data_automorphic_transfer_framework D M w z Δ) (E' : embedding_data_automorphic_transfer_framework D' M' w' z' Δ)
    (pt : complex_structure_data (derivation_as_end D) c₃) (cl : local_data_structure_local_embedding_approximation_2 (derivation_as_end D) c₄) (rk : finite_generation_bound h_witness_32) (l : structure_approximation_data D w z (fun y => lam * taylor_determinant D β (sc_from_ack_two z A) y ^ w) Q B A q d)
    (l' : structure_approximation_data D' w' z' (fun y => h_poly_witness * taylor_determinant D' β' (sc_from_ack_two z' A') y ^ w') Q' B A' q' d') (dvd_map : M * L ∣ M'') (Q_nonneg_diagonal : 0 < Q₂)
    (scaling_factor_existence : ∀ a y, D'.symplectic_change_of_basis M'' (w' * w) a → vector_entries_in_subalgebra D'.X (fun x (o : Option _) => o.elim (a x) (sc_from_ack_two z' A' x)) y → ∀ f, f = a y / sc_from_ack_two z' A' y 0 ^ w →
      IsIntegral (main_structure_holds (ratio_sequence (sc_from_ack_two z' A' y))) f → triangular_group_structure Q₂ (ratio_sequence (sc_from_ack_two z' A' y)) f ∧ integral_matrix w f (ratio_sequence (sc_from_ack_two z' A' y)))
    (hμ : μ = (ν * (Q + Q').factorial ^ (r' + 1)) ^ (derivation_as_end D * w)) (x1 : exp_bound_exponential_bounds_separability_subfields a₁ μ) (c0_prime_bound : exp_bound_exponential_bounds_separability_subfields a₂ ((Q + Q' + (Q₂ + 2) ^ h_witness_32 + 2) ^ (c₃ * w)))
    (T : structure_morphism_data D D' β β' π J L) (co : weight_pair_condition D'.X (fun y => z (π y)) z' ν) (i : Fin r) :
    structure_ambient_group_axioms D'.X (w' * (a₁ + (B + a₂)) + w * B + c₄ * w + w * B) w
      (fun y => (μ * d) ^ w' * d' ^ w * (h_poly_witness ^ w / lam ^ w' * (J y ^ w * z (π y) i) ^ w')) z' := by
  obtain ⟨h, hw⟩ := T.wr
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero E'.pos.2.2.2.1.ne'
  have fs := linear_map_component_symplectic_property E A
  have hs' := fun j => (linear_map_component_symplectic_property E' A' j).1.1
  have hG := scaled_option_elim_property lam A c E
  have hG' := scaled_option_elim_property h_poly_witness A' c' E'
  obtain ⟨d0, ⟨-, a, -⟩, downward_map, three_way_shifted_sum, theta_log_map⟩ := l
  obtain ⟨h_finrank_nonneg_2, ⟨-, a', combine_tori⟩, h_exists_15, -, log_cubed_bound⟩ := l'
  have u : ∀ x j, sc_from_ack_two z A x j = ∑ i, A j i * z x i := fun _ _ => rfl
  have u' : ∀ x j, sc_from_ack_two z' A' x j = ∑ i, A' j i * z' x i := fun _ _ => rfl
  generalize sc_from_ack_two z A = s at *
  generalize sc_from_ack_two z' A' = s' at *
  have hs := sum_elim_preserves_property (s := fun x => s (π x)) (fun j => T.jet_implies.2.2 _ (fs j).1.1) hs'
  have f_i_nonzero := bounded_fn_smul ((μ * d) ^ (k + 1) * d' ^ w) (bounded_fn_smul (h_poly_witness ^ w / lam ^ (k + 1)) (power_of_bounded_function_q_submodule_and_formal_series (bound_monotone_in_modulus (T.theta_specialization _ _ _ (E.theta_specialization i)) dvd_map) (k + 1)))
  have f1 := fun j => bound_monotone_in_modulus (bounded_fn_smul (h_poly_witness ^ w / lam ^ (k + 1)) (bounded_fn_mul (power_of_bounded_function_q_submodule_and_formal_series (T.theta_specialization _ _ _ (fs 0)) k) (T.theta_specialization _ _ _ (fs j)))) dvd_map
  rw [← add_one_mul] at f1
  have hp : ∀ p : Fin r × Fin r', D'.smooth_decay_condition fun x => z (π x) p.1 * z' x p.2 := fun p =>
    (theta_submodule D').mul_mem (T.jet_implies.2.2 _ (E.theta_specialization _).1.1) (E'.theta_specialization _).1.1
  obtain ⟨y, ⟨v1, v2⟩, ⟨v3, bound_g_by_beta_J⟩, height_one_spectrum_at_five, v6⟩ := (((separable_from_vanishing fun o => T.jet_implies.2.2 _ (hG o)).tower_le_prod (separable_from_vanishing hG')).tower_le_prod
    (((separable_from_vanishing (option_elim_preserves_property f_i_nonzero.1.1 hs')).tower_le_prod (separable_from_vanishing_family fun j => option_elim_preserves_property (f1 j).1.1 hs')).tower_le_prod ((separable_from_vanishing hs).tower_le_prod (separable_from_vanishing hp)))).ex c'
  have m := v2.1
  obtain ⟨g_at_base, s0, q0, theta_log_map⟩ := theta_log_map _ (surj_on_preserves_algebraic_independence T.on v1)
  obtain ⟨h_g_exists_2, h_coefficient_update, -, log_cubed_bound⟩ := log_cubed_bound _ v2
  choose ξ hξ using shift_deriv standard_derivative_on_ratfunc c' hs height_one_spectrum_at_five
  have bound_iterated := (derivation_wronskian_identity_exponential_bounds_separability_subfields (s := fun x j => s (π x) (j.cast (congrArg (· + 1) h))) fun a j => hξ a (.inl _)).trans
    (hw s (fun j => (fs j).1.1) y m)
  have k_leq_R_bound := derivation_wronskian_identity_exponential_bounds_separability_subfields (s := s') fun a j => hξ a (.inr j)
  have card_le_two_pow_T := integral_scalar_integer downward_map (T.on.1 m) s0
  have block_matrix_assembly := integral_scalar_integer h_exists_15 m h_coefficient_update
  have le_two_pow_T := fun j f u v => (scaling_factor_existence _ y (f1 j) (bound_g_by_beta_J j) f u v).1
  have poly_struct_invariance := fun v => (scaling_factor_existence _ y f_i_nonzero v3 _ rfl v).2
  have := generalized_height_transfer h pt cl rk a a' (u (π y)) (u' y) s0 h_coefficient_update ξ (T.jet_implies.1 y m) g_at_base h_g_exists_2 bound_iterated k_leq_R_bound (co.2 y m (subset_of_algebraic_indep_closure v6)) (fun i => (log_cubed_bound i).1) q0 three_way_shifted_sum
    (theta_log_map i).2 ⟨d0.1, d0.2.1⟩ ⟨h_finrank_nonneg_2.1, h_finrank_nonneg_2.2.1⟩ card_le_two_pow_T block_matrix_assembly Q_nonneg_diagonal le_two_pow_T hμ x1 c0_prime_bound rfl poly_struct_invariance
  simpa only [mul_one] using (algebraic_closure_elimination.algebraic_closure_main_theorem _ _ _ _ _ B _ 1 _ _ z' one_pos (extend_property_to_index_set v3 this)).1 combine_tori
def bound_iterated (e : ℕ) (Y : ℝ) : ℝ := e * Y * (Y + (Y + 1) * ((Y + Y) * (Y + Y)))
def k_leq_R_bound (c₂ c₃ h_witness_32 : ℕ) (Y : ℝ) : ℝ := c₃ * Y * (Y + Y + h_witness_32 * (c₂ * (Y + (Y + (Y + Y)) + 1 + Y + 1 + 2 + 1) + 2 + 1) + 1 + 2 + 1)
def card_le_two_pow_T (a₁ a₂ c Y : ℝ) : ℝ := Y * (a₁ + (Y + a₂)) + Y * Y + c * Y + Y * Y
theorem lambda_bounded_by_D (h : transfer_structure_linear_algebra_transfer D M w z β lam Q B) (l : Q' ≤ Q) : transfer_structure_linear_algebra_transfer D M w z β lam Q' B :=
  let ⟨a, b, S, c, d⟩ := h; ⟨a, b, S, ⟨c.1, fun k u => c.2 k (u.trans l)⟩, d⟩
theorem unit_factor_two (lie_main_result : m_def_5) (standard_derivative_on_ratfunc : derivations_extend_to_transcendence_basis) (cl : matrix_determinant_diophantine_approximation.schanuel_type_statement) (main_implies_auxiliary_integral_condition : auxiliary_integral_condition) (pt : ∀ e, ∃ c, complex_structure_data e c) (p_lifts_to_ring : compactness_implies_independence) : diophantine_approximation_transfer_polynomial_coefficient_bounds_approximation := fun n => by
  choose c₃ pt using pt
  choose c₄ cl using cl
  obtain ⟨h_witness_32, rk⟩ := submodule_span_and_algebraicity.algebraic_degree_composition_submodule_span_and_algebraicity 2
  obtain ⟨c₁, p_lifts_to_ring⟩ := p_lifts_to_ring n
  obtain ⟨c₂, scaling_factor_existence⟩ := main_implies_auxiliary_integral_condition n
  obtain ⟨c, hc⟩ := equiv_extension_preserves_injectivity (P := fun e c => c₁ ≤ c ∧ ∀ x : ℝ, x ≥ 0 → |card_le_two_pow_T (bound_iterated e ((x + 2) ^ c₁ + x)) (k_leq_R_bound c₂ (c₃ e) h_witness_32 ((x + 2) ^ c₁ + x)) |c₄ e|
      ((x + 2) ^ c₁ + x)| ≤ (x + 2) ^ c) (fun e => (Filter.eventually_ge_atTop c₁).and (show transcendental_witness _ by
    simp only [bound_iterated, k_leq_R_bound, card_le_two_pow_T]
    with_reducible_and_instances repeat' first | exact transcendental_witness.identity_is_polynomial_growth | exact transcendental_witness.const _ | apply transcendental_witness.add | apply transcendental_witness.mul | apply transcendental_witness.pow)) n
  refine ⟨c, fun D D' r r' M M' w w' z z' Δ β β' lam h_poly_witness B L ν hn hn' hM hM' e_base_sequence h_zero_smul weight_bound_mul E E' la la' => ?_⟩
  obtain ⟨h1, h2⟩ := hc (derivation_as_end D) (((Nat.div_le_self _ _).trans (Matrix.rank_le_width _)).trans hn)
  obtain ⟨Q, A, q, d, l⟩ := p_lifts_to_ring D r M w z Δ hn hM E β lam B e_base_sequence (lambda_bounded_by_D la (Nat.pow_le_pow_right (by omega) h1))
  obtain ⟨Q', A', q', d', l'⟩ := p_lifts_to_ring D' r' M' w' z' Δ hn' hM' E' β' h_poly_witness B e_base_sequence (lambda_bounded_by_D la' (Nat.pow_le_pow_right (by omega) h1))
  obtain ⟨cd, k⟩ := ex lie_main_result la.1
  obtain ⟨h_cont_diff_4, k'⟩ := ex lie_main_result la'.1
  have p0 : 0 ≤ Real.log (L * ν) := by exact_mod_cast Real.log_natCast_nonneg (L * ν)
  have p1 : ((L * ν : ℕ) : ℝ) = Real.exp (Real.log (L * ν)) := by rw [Real.exp_log (by positivity), Nat.cast_mul]
  generalize Real.log (L * ν) = u at *
  have zero_pos_def : (0 : ℝ) ≤ Δ := Δ.cast_nonneg
  have p2 : (Δ + B + 2) ^ c₁ ≤ (Δ + B + u + 2) ^ c₁ := pow_le_pow_left₀ (by positivity) (by linarith) _
  have two_pow_le_ack_three : 0 ≤ (Δ + B + 2) ^ c₁ := by positivity
  replace h2 := (le_abs_self _).trans (h2 (Δ + B + u) (by positivity))
  generalize (Δ + B + 2) ^ c₁ = B₁ at *
  obtain ⟨one_le_y_x, y2, h_zero_set_cover⟩ : B₁ ≤ (Δ + B + u + 2) ^ c₁ + (Δ + B + u) ∧ Δ ≤ (Δ + B + u + 2) ^ c₁ + (Δ + B + u) ∧
    u ≤ (Δ + B + u + 2) ^ c₁ + (Δ + B + u) := ⟨by linarith, by linarith, by linarith⟩
  generalize (Δ + B + u + 2) ^ c₁ + (Δ + B + u) = Y at *
  have def_delta_weighted_term : ∀ {a : ℕ}, a ≤ Δ → (a : ℝ) ≤ Y := fun h => (Nat.cast_le.2 h).trans y2
  have h_self_of_nhds_2 : exp_bound_exponential_bounds_separability_subfields Y (L * ν) := ⟨p0.trans h_zero_set_cover, p1.trans_le (Real.exp_le_exp.2 h_zero_set_cover)⟩
  have h_pred : ((Q + Q' : ℕ) : ℝ) ≤ Y + Y := (Nat.cast_add _ _).trans_le (add_le_add (l.d0.2.2.trans one_le_y_x) (l'.d0.2.2.trans one_le_y_x))
  have linearized_direction_value := def_delta_weighted_term (le_self_add.trans E.pos.2.2.2.2)
  have delta_weighted_term := def_delta_weighted_term (le_self_add.trans E'.pos.2.2.2.2)
  have h_growth_bound_9 : ∀ a : ℕ, ((a * w : ℕ) : ℝ) ≤ a * Y := fun a => (Nat.cast_mul _ _).trans_le (mul_le_mul_of_nonneg_left linearized_direction_value a.cast_nonneg)
  have x1 : exp_bound_exponential_bounds_separability_subfields (bound_iterated (derivation_as_end D) Y) _ := ((h_self_of_nhds_2.le (Nat.le_mul_of_pos_left ν h_zero_smul)).mul ((exp_bound_exponential_bounds_separability_subfields.bounded_factorial_instance h_pred).pow ((Nat.cast_succ r').trans_le
    (add_le_add_left (def_delta_weighted_term (le_add_self.trans E'.pos.2.2.2.2)) 1)))).pow (h_growth_bound_9 _)
  have c0_prime_bound : exp_bound_exponential_bounds_separability_subfields (k_leq_R_bound c₂ (c₃ (derivation_as_end D)) h_witness_32 Y) _ := ((exp_bound_exponential_bounds_separability_subfields.of_exists_and_bound h_pred).add (((((exp_bound_exponential_bounds_separability_subfields.of_exists_and_bound y2).add ((exp_bound_exponential_bounds_separability_subfields.of_exists_and_bound (def_delta_weighted_term hM')).mul ((exp_bound_exponential_bounds_separability_subfields.of_exists_and_bound (def_delta_weighted_term hM)).mul
    (h_self_of_nhds_2.le (Nat.le_mul_of_pos_right L weight_bound_mul))))).add (.of_exists_and_bound linearized_direction_value)).iterate_R_ge_two.pow le_rfl).iterate_R_ge_two.pow le_rfl)).iterate_R_ge_two.pow (h_growth_bound_9 _)
  have integer_matrix_one := x1.1
  have total_scale := c0_prime_bound.1
  have power_p_minus_one_in_closure := h_self_of_nhds_2.1
  have four_vector_interleave := abs_nonneg (c₄ (derivation_as_end D))
  refine ⟨_, ?_, matrix_determinant_and_nullspace.mono (matrix_determinant_and_nullspace.mul (matrix_determinant_and_nullspace.pow (matrix_determinant_and_nullspace.mul x1.integer_bounded_by_99 l.d0.2.1) w') (matrix_determinant_and_nullspace.pow l'.d0.2.1 w)) (.trans ?_ h2), fun π J T co i =>
    monotonicity_in_bound (self_add_zero_implies_zero standard_derivative_on_ratfunc k k' E E' (pt _) (cl _) rk l l' (dvd_mul_left _ M') (Nat.pow_pos (Nat.succ_pos _)) (fun a y f v _ e => e ▸
      (scaling_factor_existence D' r' M' w' z' Δ hn' hM' E' A' _ w a y l'.lin.1 (Nat.mul_pos E'.pos.2.1 (Nat.mul_pos E.pos.2.1 h_zero_smul)) (dvd_mul_right _ _) f v).2.2)
      rfl x1 c0_prime_bound T co i) (.trans ?_ h2)⟩
  · exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (Nat.cast_ne_zero.2 (Nat.pow_pos (Nat.mul_pos weight_bound_mul (Nat.pow_pos (Nat.factorial_pos _)))).ne')
      l.d0.1)) (pow_ne_zero _ l'.d0.1)
  · exact (add_le_add (mul_le_mul delta_weighted_term (by linarith) (by linarith) power_p_minus_one_in_closure) (mul_le_mul linearized_direction_value one_le_y_x two_pow_le_ack_three power_p_minus_one_in_closure)).trans
      ((le_add_of_nonneg_right (mul_nonneg four_vector_interleave power_p_minus_one_in_closure)).trans (le_add_of_nonneg_right (mul_nonneg power_p_minus_one_in_closure power_p_minus_one_in_closure)))
  · exact add_le_add (add_le_add (add_le_add (mul_le_mul delta_weighted_term (by linarith) (by linarith) power_p_minus_one_in_closure) (mul_le_mul linearized_direction_value one_le_y_x two_pow_le_ack_three power_p_minus_one_in_closure))
      (mul_le_mul (le_abs_self _) linearized_direction_value w.cast_nonneg four_vector_interleave)) (mul_le_mul linearized_direction_value one_le_y_x two_pow_le_ack_three power_p_minus_one_in_closure)

end almost_complex_lattice_automorphic.smoothness_elimination_density.H.X
