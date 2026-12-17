import Proofs.abelian_variety_torsion
import Proofs.discriminant_log_bounds_2
import Proofs.theta_matrix_quadratic_forms

namespace discriminant_bound_number_field

open galois_stabilizer_arithmetic axiom_bundle group_action_lifting.T ring_automorphism_lifting.K vanishing_ideal_cone_geometry generic_point_structure Matrix Module lattice_reindexing_linear_maps lattice_reindexing_linear_maps.finite_cover_structure NumberField

def power_tower_base (n : ℕ) : ℕ :=
  ((2 * n ^ 2) ^ (2 * (8 * n))).factorial * (((8 * n) ^ (2 * n)).factorial * (n * (2 * n ^ 2))) + n

theorem number_field_extension_with_bounded_degree_number_field_discriminant_bounds_3 {K M : field_structure_def} [NumberField K] [NumberField M] {A : galois_stabilizer_spec.proper_integral_group_object_galois_stabilizer_arithmetic K} {n R : ℕ}
    (hK : finrank ℚ K ≤ n) (hA : galois_stabilizer_spec.dim A ≤ n) (hR : R ≠ 0) (h_integrally_closed : R ≤ n) (eight_dvd_r : 8 ∣ R)
    {S : Finset (galois_stabilizer_spec.rule_entry K)} (good : ∀ w ∉ S, galois_stabilizer_spec.ramification_condition_ramification_uniformization A w) {e ε} {X : Ab M e ε (Fin (galois_stabilizer_spec.dim A))}
    {π} {g l m : ℕ} {ι : Type} [Fintype ι] {W : Matrix (Fin g) (Fin g) ℂ} {φ : ι → _}
    (z : good_data_structure_galois_lattice_torsion (A := embed_real_vector A) X π W φ l) (hg : g ≤ 8 * n) (hm : m ≠ 0) (hmn : m ≤ n)
    (lift : ∀ γ : stabilizer_of_intermediate_field K, γ.1 (ε (1 / 8)) = ε (1 / 8) →
      (∀ P : axiom_bundle.main_structure_unitary_approximation_setup (embed_real_vector A), (8 * m) • P = 0 → γ • P = P) → morphism_data_spectral_diophantine_framework ε π φ γ) :
    ∃ (L : field_structure_def) (_ : NumberField L) (y : matrix_quadratic_forms_2.theta_data_structure g R L), y.Ω = W ∧ finrank ℚ L ≤ power_tower_base n ∧
      K ≤ L ∧ ∀ w ∉ S, ¬ galois_stabilizer_spec.derivation_structure_standard_etale_charts w (power_tower_base n).factorial → ∀ γ, galois_stabilizer_spec.galois_ramification_condition w γ → ∀ x ∈ L, γ.1 x = x := by
  have hε := X.ex_mem_degree_sum.ex
  have hR' : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hR
  have house_one_le_one_house_function_and_theta_polynomials : ε (1 / R ^ 2) ^ (2 * R ^ 2) = 1 := e.injective (by
    rw [map_pow, hε, map_one, ex, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    field_simp)
  have height : ε (1 / 8) = ε (1 / R ^ 2) ^ (R * (R / 8)) := e.injective (by
    rw [map_pow, hε, hε, ex, ex, ← Complex.exp_nat_mul, Nat.cast_mul, Nat.cast_div_charZero eight_dvd_r]
    congr 1
    push_cast
    field_simp)
  have hN : 2 * R ^ 2 ≠ 0 := by positivity
  have h_n_inl : 2 * R ^ 2 ≤ 2 * n ^ 2 := by gcongr
  obtain ⟨K₁, _, le₁, hζ, neg_log_V1_weight, spec_map_compat⟩ := root_of_unity_extension (K := K) hN house_one_le_one_house_function_and_theta_polynomials
  have z_sub_x_ne_zero : 8 * m ≠ 0 := by omega
  have fin := lie_adjugation_intertwining.nsmul_hom_kernel_is_finite vanishing_ideal_cone_geometry.summand_weight (embed_real_vector A) z_sub_x_ne_zero
  obtain ⟨K₂, _, le₂, neg_log_V2_weight, h_spec_map_comp⟩ := torsion_extension_criterion
    ((DistribMulAction.toAddMonoidEnd (stabilizer_of_intermediate_field K) (axiom_bundle.main_structure_unitary_approximation_setup (embed_real_vector A))).comp (galois_stabilizer_arithmetic.project_x le₁)) fin
    ((vanishing_ideal_cone_geometry.summand_weight _ (embed_real_vector A) _ z_sub_x_ne_zero).2.le.trans ((Nat.pow_le_pow_right z_sub_x_ne_zero.bot_lt
      (Nat.mul_le_mul_left 2 hA)).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left 8 hmn) _)))
    ((lie_adjugation_intertwining.finite_set_fixed_point_via_finset fin).imp fun S k γ => k (galois_stabilizer_arithmetic.project_x le₁ γ))
  obtain ⟨Y, rfl, hY⟩ := exists_tate_curve_reduced z (le₁.trans le₂) fun γ =>
    lift _ (γ.2 _ (le₂ (by rw [height]; exact pow_mem hζ _))) ((h_spec_map_comp (galois_stabilizer_arithmetic.project_x le₂ γ)).1 γ.2)
  obtain ⟨L, _, h_le_scaled, h_torsion_bound_3, torsion_ext_bound⟩ := torsion_extension_criterion Y.Φ (torsion_subgroup_finiteness_and_card_bound hN).1 (((torsion_subgroup_finiteness_and_card_bound hN).2.trans (Nat.pow_le_pow_right hN.bot_lt
    (Nat.mul_le_mul_left 2 hg))).trans (Nat.pow_le_pow_left h_n_inl _)) (Y.to_algebra_object.cont _ hN)
  have mem (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) R) : Y.θ (project_to_tail b) ∈ L := fixed_point_in_subfield fun γ =>
    fixed_point_from_double_square Y.to_algebra_object (g := galois_stabilizer_arithmetic.project_x h_le_scaled γ) hR ((torsion_ext_bound _).1 γ.2) (integer_valued_sequences.smul_representative_mem hR b)
  have deg : finrank ℚ L ≤ power_tower_base n := (h_torsion_bound_3.trans (Nat.mul_le_mul_left _ (neg_log_V2_weight.trans
    (Nat.mul_le_mul_left _ (neg_log_V1_weight.trans (Nat.mul_le_mul hK h_n_inl)))))).trans (Nat.le_add_right _ n)
  have hn : n ≤ power_tower_base n := Nat.le_add_left n _
  generalize power_tower_base n = D at deg hn
  refine ⟨L, inferInstance, ⟨Y.Ω, e.comp (algebraMap _ _), fun b => ⟨_, mem b⟩, z.sg,
    ⟨⟨_, h_le_scaled (le₂ hζ)⟩, (hε _).trans (by simp)⟩, Y.c, (nonvanishing_bilinear_form Y.ex_mem_degree_sum 0).elim fun _ => left_ne_zero_of_mul,
    funext fun b => ?_⟩, rfl, deg,
    (le₁.trans le₂).trans h_le_scaled, fun w hw hf γ h => ?_⟩
  · rw [matrix_quadratic_forms_2.evaluate_quadratic_form, show scaled_y0 b = replace_form (project_to_tail b) by ext <;> simp [scaled_y0, replace_form, project_to_tail], Y.ex_mem_degree_sum.coefficient_true_branch]
    rfl
  obtain ⟨F, h⟩ := h
  let E : padic_data w := ⟨F.p, F.e, F.above⟩
  have hp := E.prime.out
  have h_det_norm_lower_bound {a : ℕ} (ha : a ≠ 0) (han : a ≤ n) : ¬ E.p ∣ a := fun c => hf ((E.divisibility_iff_dvd _).2
    (Int.natCast_dvd_natCast.2 (c.trans (Nat.dvd_factorial ha.bot_lt (han.trans hn)))))
  have h_has_fderiv_5 := h_det_norm_lower_bound hR h_integrally_closed
  have h_prime_contains : ¬ E.p ∣ 2 * R ^ 2 := fun c => h_has_fderiv_5 ((hp.dvd_mul.1 c).elim
    (fun c => c.trans (.trans (by norm_num) eight_dvd_r)) hp.dvd_of_dvd_pow)
  have h_forall_k_j {a : ℕ} (c : derivation_structure_standard_etale_charts w a) : E.p ∣ a := Int.natCast_dvd_natCast.1 ((E.divisibility_iff_dvd _).1 c)
  have unit_product_from_list (a : ℕ) (P : axiom_bundle.main_structure_unitary_approximation_setup (embed_real_vector A)) (c : ¬ E.p ∣ a) : a • P = 0 → (⟨γ.1, γ.2⟩ : stabilizer_of_intermediate_field K) • P = P :=
    good w hw γ ⟨F, h⟩ a P (mt h_forall_k_j c)
  have h₁ := spec_map_compat γ (grid_pair.frobenius_fixed_point_root_unity E (mt h_forall_k_j h_prime_contains) h house_one_le_one_house_function_and_theta_polynomials)
  have h₂ := (h_spec_map_comp ⟨γ.1, h₁⟩).2 fun P => unit_product_from_list _ P fun c =>
    (hp.dvd_mul.1 c).elim (fun c => h_has_fderiv_5 (c.trans eight_dvd_r)) (h_det_norm_lower_bound hm hmn)
  exact (torsion_ext_bound ⟨γ.1, h₂⟩).2 (hY ⟨γ.1, h₂⟩ _ hp unit_product_from_list _ h_prime_contains)

theorem number_field_extension_with_discriminant_bound {K M : field_structure_def} [NumberField K] [NumberField M] {A : galois_stabilizer_spec.proper_integral_group_object_galois_stabilizer_arithmetic K} {n R : ℕ}
    (hK : finrank ℚ K ≤ n) (hA : galois_stabilizer_spec.dim A ≤ n) (hR : R ≠ 0) (h_integrally_closed : R ≤ n) (eight_dvd_r : 8 ∣ R)
    {S : Finset (galois_stabilizer_spec.rule_entry K)} (good : ∀ w ∉ S, galois_stabilizer_spec.ramification_condition_ramification_uniformization A w) {e ε} {X : Ab M e ε (Fin (galois_stabilizer_spec.dim A))}
    {π} {g l m : ℕ} {ι : Type} [Fintype ι] {W : Matrix (Fin g) (Fin g) ℂ} {φ : ι → _}
    (z : good_data_structure_galois_lattice_torsion (A := embed_real_vector A) X π W φ l) (hg : g ≤ 8 * n) (hm : m ≠ 0) (hmn : m ≤ n)
    (lift : ∀ γ : stabilizer_of_intermediate_field K, γ.1 (ε (1 / 8)) = ε (1 / 8) →
      (∀ P : axiom_bundle.main_structure_unitary_approximation_setup (embed_real_vector A), (8 * m) • P = 0 → γ • P = P) → morphism_data_spectral_diophantine_framework ε π φ γ) :
    ∃ (L : field_structure_def) (_ : NumberField L) (y : matrix_quadratic_forms_2.theta_data_structure g R L), y.Ω = W ∧ finrank ℚ L ≤ power_tower_base n ∧
      Real.log |(discr L : ℝ)| ≤ discriminant_log_bound_coefficient (power_tower_base n) *
        (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)| + 1) := by
  obtain ⟨L, _, y, h₁, h₂, -, h₃⟩ := number_field_extension_with_bounded_degree_number_field_discriminant_bounds_3 hK hA hR h_integrally_closed eight_dvd_r good z hg hm hmn lift
  exact ⟨L, _, y, h₁, h₂, discriminant_log_upper_bound h₂ S h₃⟩

end discriminant_bound_number_field
