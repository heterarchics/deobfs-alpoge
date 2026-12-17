import Proofs.hilbert_property_descent_3
import Proofs.uniform_span_approximation

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework.Ab
open Matrix Complex almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P almost_complex_lattice_automorphic.descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity
open W (commutant_of_lie_element over_morphism_component_properties integrality_conditions_main irreducibility_and_nonzero theta_functoriality denominators_bounded_by root_system_parameters section_data multiplicative_submultiplicative symplectic_structure height_growth_structure nonvanishing_up_to_scalar bounded_integral_element_conjecture_hypothesis_coercions)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level image_density_property)
open matrix_quadratic_form_bounds (triplet_structure matrix_over)

def matrix_degree_bounded (g M : ℕ) : Prop := ∀ D₀ n q p b c₁, irreducibility_and_nonzero D₀ → growth_param_conditions D₀ → 0 < b → 0 < p → theta_transformation_determinant_condition g M b → ∃ c : ℕ,
  ∀ D ι r τ B 𝒥 Γ d k, irreducibility_and_nonzero D → D.n ≤ n → theta_functoriality D₀ D ι B B → transfer_structure_embedding_tower_proportionality (g := g) D 1 r τ B q → section_retraction_structure D 1 τ p b 𝒥 → filtration_pair D Γ B → d ≤ B →
    good_element_structure_valuation_integral_closure_convergence D 1 τ (fun _ => Γ) D.X d → embedding_data_multivariate_system_framework D τ M p b 𝒥 Γ B c₁ → analytic_set_structure D τ M p b 𝒥 Γ B c 1 k
def inductive_hypothesis_condition (g M : ℕ) : Prop := ∀ q p b c₁, 0 < b → theta_transformation_determinant_condition g M b → simplified_uniform_bound fun c D B _ t => ∀ r τ 𝒥 Γ k,
  transfer_structure_embedding_tower_proportionality (g := g) D 1 r τ B q → section_retraction_structure D 1 τ p b 𝒥 → filtration_pair D Γ B → embedding_data_multivariate_system_framework D τ M p b 𝒥 Γ B c₁ →
  (∀ i B' l, morphism_data_spectral_diophantine_framework D B' (t i) l → analytic_set_structure D τ M p b 𝒥 Γ (B + B') c₁ l k) → analytic_set_structure D τ M p b 𝒥 Γ B c 1 k
def diophantine_approximation_property_diophantine_bounds_and_eigenspaces (n g N : ℕ) : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) l r τ B q (p b : ℕ) 𝒥, D.n ≤ n → irreducibility_and_nonzero D → transfer_structure_embedding_tower_proportionality (g := g) D l r τ B q →
  (∃ H φ z, algebra_homomorphism_data D l H φ z) → approx_pair_polynomial_approximation_bounds_2 b p D l τ 𝒥 → section_retraction_structure D l τ (N * p) (N * b) (𝒥 ^ N)
variable {D₀ : data_bundle_almost_complex_lattice_automorphic} {y₀ : vec_2 D₀.n ℝ} {t₀ : Fin 2 → sq_matrix D₀.n ℚ} (W : structure_equiv_lift D₀ t₀)
def good_parameters_condition {g : ℕ} {D : data_bundle_almost_complex_lattice_automorphic} (i : Fin 2) (α : Matrix (Fin D.n) (Fin D₀.n) ℚ) (l : sq_matrix D.n ℚ) (τ : vec_2 D.n ℝ → triplet_structure g) (X c : ℕ) : Prop :=
  ∀ H φ ι' s B' j l', algebra_homomorphism_data D l H φ (integrality_conditions_main α (W.c i)) → denominators_bounded_by 1 φ → φ * ι' = α * W.φ i → theta_functoriality (W.H i) H ι' B' B' → root_system_parameters H ι' (W.s i) s →
    morphism_data_spectral_diophantine_framework H B' (s j) l' → ∃ d ≤ (X + B' + 2) ^ c, good_element_structure_valuation_integral_closure_convergence D l τ D.tag_of ((fun x => integrality_conditions_main φ x + integrality_conditions_main α (W.c i)) '' symplectic_structure H (over_morphism_component_properties l')) d

variable (main_result_48 : lattice_reduction_property_descent_approximation_framework) (holds_cone_pullback_descent : padic_prop_statement) (opaque_quadratic_form_transfer_conclusion : quadratic_form_transfer) (C : involutive_structure D₀ y₀ t₀) (n : ℕ)
include main_result_48 holds_cone_pullback_descent opaque_quadratic_form_transfer_conclusion C
theorem one_2 (i : Fin 2) : ∃ π > 0, ∀ g M N q a b c, matrix_degree_bounded g M → inductive_hypothesis_condition g M → diophantine_approximation_property_diophantine_bounds_and_eigenspaces n g N → 0 < N → 0 < a → 0 < b → theta_transformation_determinant_condition g M (N * b) → ∃ e,
    ∀ D ι X (t : Fin 2 → _) α l r τ 𝒥 M' k, irreducibility_and_nonzero D → D.n ≤ n → theta_functoriality D₀ D ι X X → root_system_parameters D ι t₀ t → admissible_automorphism D X α → l * α = α * t i → 0 < M' →
      M' ≤ X → base_change_data (g := g) M N b c (π * a) q D l r τ 𝒥 (D.tag_of M') X → good_parameters_condition W i (α * ι) l τ X c →
        analytic_set_structure D τ M (N * (π * a)) (N * b) (𝒥 ^ N) (D.tag_of M') X e l k := by
  obtain ⟨u₀, C', u₁⟩ := W.ok i
  obtain ⟨q₁, p₁, p₁', one_le_I_one, one_le_two_pow_nat, d1⟩ := teichmuller_downward main_result_48 holds_cone_pullback_descent opaque_quadratic_form_transfer_conclusion C.exists_decomposition.1 (C.inv i).1 (C.inv i).2.1 u₀ n
  choose H₀ φ₀ z₀ u₁ using u₁
  choose q₂ p₂ p₂' positive_definite_preserved_by k_times_Co_le d2 using fun j => teichmuller_downward main_result_48 holds_cone_pullback_descent opaque_quadratic_form_transfer_conclusion C'.exists_decomposition.1 (C'.inv j).1 (C'.inv j).2.1 (u₁ j) n
  have pp := Finset.prod_pos fun j (_ : j ∈ Finset.univ) => positive_definite_preserved_by j
  refine ⟨p₁ * ∏ j, p₂ j, mul_pos one_le_I_one pp, fun g M N q a b c product_height property_downward cartan_element_bracket_action triangular_action_conditions a0 index_three graded_alg_hom_iterated => ?_⟩
  choose a₂ idempotent_commutes_with_a using fun j => (((Finset.dvd_prod_of_mem p₂ (Finset.mem_univ j)).mul_right a).mul_left p₁')
  have a1 : ∀ j, 0 < a₂ j := fun j => Nat.pos_of_mul_pos_left (idempotent_commutes_with_a j ▸ mul_pos one_le_two_pow_nat (mul_pos pp a0))
  obtain ⟨e₁, d1⟩ := d1 g q c
  choose e₂ d2 using fun j => d2 j g (q * q₁) e₁
  choose m product_height using fun j => product_height (H₀ j) n (q * q₁ * q₂ j) (N * (p₂' j * a₂ j)) (N * b) (e₂ j) (u₁ j).hom.1 (tower_one_lower_bound C'.exists_decomposition.1 C'.exists_decomposition.2.1 (u₁ j))
    (mul_pos triangular_action_conditions index_three) (mul_pos triangular_action_conditions (mul_pos (k_times_Co_le j) (a1 j))) graded_alg_hom_iterated
  obtain ⟨v, boolean_component_weight⟩ := trace_bound_odd_powers (.X + (2 * .X + 2) ^ c * .X)
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat] at boolean_component_weight
  obtain ⟨e₃, _, -, property_downward⟩ := property_downward (q * q₁) (N * (p₁' * ((∏ j, p₂ j) * a))) (N * b) (e₁ + ∑ j, (v + 2) * ((e₂ j + 2) * m j)) (mul_pos triangular_action_conditions index_three)
    graded_alg_hom_iterated _ _ _ C' n
  refine ⟨(e₁ + 2) * e₃, fun D ι X t α l r τ 𝒥 M' k s bounded_of_succ quarter_min ex ia la M0 MX o property_embedding_monotone_in_R => ?_⟩
  rw [mul_assoc p₁] at o ⊢
  obtain ⟨H, φ, ι', r', h_j_2, Γ', u, f1, f2, hn, x1, h_ceil_bound_6, -, o', g1, up⟩ :=
    d1 M N b _ D ι X _ α l l r τ 𝒥 _ s bounded_of_succ quarter_min (fun _ => ex i) ia la (.inl rfl) o
  generalize (X + 2) ^ e₁ = Y at *
  obtain ⟨t', ex'⟩ := commuting_element_extension_main _ H ι' _ _ (W.s i) C'.exists_decomposition.1 u.hom.1 h_ceil_bound_6 fun j => (C'.inv j).2.2.1
  refine up k e₃ (property_downward H ι' Y t' u.hom.1 hn h_ceil_bound_6 ex' r' _ _ Γ' k o'.matrix_map_subtype (cartan_element_bracket_action H 1 r' _ _ _ _ _ _ hn u.hom.1 o'.matrix_map_subtype ⟨_, _, _, product_property_transfer u.hom.1⟩ o'.fiber_norm_scaling)
    o'.lv (o'.mono le_rfl (Nat.le_add_right _ _)).lifted_char_poly_eval fun j B l' p_lifts_to_ring => ?_)
  obtain ⟨d, dl, d0, property_embedding_monotone_in_R⟩ := property_embedding_monotone_in_R H φ ι' t' (Y + B) j l' u f1 f2 (monotone_pair_relation_in_Y h_ceil_bound_6 (by omega)) ex' (l_component_monotone p_lifts_to_ring (by omega))
  have h1 := boolean_component_weight (Y + B)
  have h2 : d * M' ≤ (2 * (Y + B) + 2) ^ c * (Y + B) := Nat.mul_le_mul (dl.trans (Nat.pow_le_pow_left (by omega) _)) (by omega)
  obtain ⟨α', h_alpha_prime, la'⟩ := l_component_monotone p_lifts_to_ring (show B ≤ (Y + B + 2) ^ v by omega)
  rw [idempotent_commutes_with_a j] at o' ⊢
  obtain ⟨G, χ, ι₂, r₂, h_group_action, Γ₂, w, -, -, combined_gauge_map, c0_prime_bound, beta_prop, rel_index_multiplicative_formula, o₂, g2, h_interleave⟩ := d2 j M N b _ H ι' _ _ α' l' 1 r' _ h_j_2 Γ' u.hom.1 hn
    (monotone_pair_relation_in_Y h_ceil_bound_6 (by omega)) (fun _ => ex' j) h_alpha_prime la' (.inr rfl) (o'.mono (by omega) le_rfl)
  refine growth_condition_monotone_hilbert_property_descent (h_interleave k _ (product_height j G ι₂ r₂ _ _ _ Γ₂ (d * M') k w.hom.1 combined_gauge_map beta_prop o₂.matrix_map_subtype (cartan_element_bracket_action G 1 r₂ _ _ _ _ _ _ combined_gauge_map w.hom.1 o₂.matrix_map_subtype
    ⟨_, _, _, product_property_transfer w.hom.1⟩ o₂.fiber_norm_scaling) o₂.lv (by omega) ⟨mul_pos d0 M0, fun K K0 base_case_prop x hx x' hx' δ cg e => ?_⟩ o₂.lifted_char_poly_eval)) le_rfl
      ((Finset.single_le_sum (f := fun j => (v + 2) * ((e₂ j + 2) * m j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
        (Nat.le_add_left _ _))
  have fx := fun x hx => w.g_S_bound.le ⟨x, hx, rfl⟩
  obtain ⟨γ, m1, c1, a1, a2, a3⟩ := property_embedding_monotone_in_R (M' * K) (mul_pos M0 K0) (base_case_prop.mul_left _) _ ⟨_, fx x hx, rfl⟩ _ ⟨_, fx x' hx', rfl⟩ δ
    (mul_assoc d M' K ▸ cg) e
  obtain ⟨γ', double_poly_map, bound_iterated⟩ := g1 γ (set_antitone_in_M (dvd_mul_right _ _) m1) c1
  have inj : ∀ {D H : data_bundle_almost_complex_lattice_automorphic} {l φ z}, algebra_homomorphism_data D l H φ z → Function.Injective fun x => integrality_conditions_main φ x + z := fun u =>
    let ⟨_, k⟩ := height_inv_inv_le u; Function.LeftInverse.injective (g := fun x => integrality_conditions_main _ x + _) k
  obtain ⟨γ₂, ad_J_is_idempotent_cubed, k_leq_R_bound⟩ := g2 γ' double_poly_map (mapped_G_satisfies_condition u.hom.1 rel_index_multiplicative_formula.1 rel_index_multiplicative_formula.2 (o'.lv.1 double_poly_map) ((inj u).image_injective (by
    rw [← a1, Set.image_image, Set.image_image]; simp only [bound_iterated])) (fx x hx))
  refine ⟨γ₂, ad_J_is_idempotent_cubed, by rw [mul_one, one_mul], (gamma_in_level3_implies_L_property (o₂.lv.1 ad_J_is_idempotent_cubed)).2, inj w (inj u ?_), fun y hy => ?_⟩
  · exact (congrArg (integrality_conditions_main φ · + _) (k_leq_R_bound x)).trans ((bound_iterated _).trans a2)
  · exact (congrArg τ ((congrArg (integrality_conditions_main φ · + _) (k_leq_R_bound y)).trans (bound_iterated _))).trans (a3 _ (u.g_S_bound.le ⟨_, (fx y hy.1).1, rfl⟩))

theorem gen (cn : image_density_property) (mu : symmetric_nonempty_conjecture) (property_downward : joint_property_prop) (theta_norm_determinant_power_holds_unconditionally : theta_norm_determinant_power_relation) (main_result_86 : jacobian_power_bound) (domain_regular_implies_nonvanishing_scalar : nonvanishing_scalar_existence) (secondary_implication_chain_diophantine_approximation_bounds_7_2 : galois_conjugate_height_transfer) (product_height : U.uniform_span_bound) (inr : inductive_span_step)
    (c g : ℕ) (q : ℚ) : ∃ w > 0, ∃ e : ℕ, ∀ η D ι X t B (α : Fin 2 → sq_matrix D.n ℚ → sq_matrix D.n ℚ) (r : Fin 2 → sq_matrix D.n ℚ → Fin D.n → matrix_over g ℚ)
      (τ : Fin 2 → sq_matrix D.n ℚ → vec_2 D.n ℝ → triplet_structure g) M k T, irreducibility_and_nonzero D → D.n ≤ n → theta_functoriality D₀ D ι X X → root_system_parameters D ι t₀ t → 0 < M → 3 ∣ M →
      (∀ l T x, (∀ i, morphism_data_spectral_diophantine_framework D B (t i) (l i)) → contraction_condition_matrix_determinant_diophantine_approximation D (integrality_conditions_main ι y₀) t η T l x → ∃ φ, delta_approximation_relation ((X + B + T + 2) ^ c) (τ 0 (l 0) x) (τ 1 (l 1) x) φ) →
      (∀ i l, morphism_data_spectral_diophantine_framework D B (t i) l → admissible_automorphism D B (α i l) ∧ l * α i l = α i l * t i ∧ transfer_structure_embedding_tower_proportionality D l (r i l) (τ i l) ((X + B + 2) ^ c) q ∧
        (∀ γ ∈ D.tag_of 3, ∀ T y, integrality_conditions_main l y = y → section_data D T y → ∃ φ, delta_approximation_relation ((X + B + T + 2) ^ c) (τ i l y)
          (τ i (map_int_to_rat γ * l * map_int_to_rat γ⁻¹) (multiplicative_action_instance γ y)) φ) ∧ good_parameters_condition W i (α i l * ι) l (τ i l) (X + B) c) →
      ∀ β : ℝ, ((X + M + k + B + T + 2 : ℕ) : ℝ) ^ e ≤ β → ∃ F, compatible_family_truncated_gauge_approximation D (integrality_conditions_main ι y₀) t η (D.tag_of M) B T (w * k) β F := by
  choose π pi_ne_zero_3 one using one_2 W main_result_48 holds_cone_pullback_descent opaque_quadratic_form_transfer_conclusion C n
  obtain ⟨M₀, m0, h⟩ := and_of_null_sets (and_of_null_sets (mu g) (secondary_implication_chain_diophantine_approximation_bounds_7_2 g)) (and_of_null_sets (product_height g) (inr g))
  obtain ⟨⟨⟨⟨b₁, bound_iterated, graded_alg_hom_iterated⟩, -⟩, secondary_implication_chain_diophantine_approximation_bounds_7_2⟩, product_height, inr⟩ := h M₀ m0 dvd_rfl
  obtain ⟨p₀, b₀, p0, index_three, theta_norm_determinant_power_holds_unconditionally⟩ := theta_norm_determinant_power_holds_unconditionally n g q
  obtain ⟨N, triangular_action_conditions, main_result_86⟩ := main_result_86 n g
  replace main_result_86 : diophantine_approximation_property_diophantine_bounds_and_eigenspaces n g N := fun D l r τ B q p b 𝒥 a s h u ⟨v, C, C0, e⟩ => main_result_86 D l r τ B q p b 𝒥 C a s h v u C0 e
  have pp := mul_pos bound_iterated (Finset.prod_pos fun j (_ : j ∈ Finset.univ) => pi_ne_zero_3 j)
  choose a idempotent_commutes_with_a using fun j => (((Finset.dvd_prod_of_mem π (Finset.mem_univ j)).mul_left b₁).mul_left p₀)
  replace graded_alg_hom_iterated : theta_transformation_determinant_condition g M₀ (N * (b₀ * (b₁ * ∏ j, π j))) := fun δ s τ u v w => by
    rw [show N * (b₀ * (b₁ * ∏ j, π j)) = b₁ * (N * b₀ * ∏ j, π j) by ring, ← mul_assoc, pow_mul, graded_alg_hom_iterated δ s τ u v w, ← pow_mul]
  generalize b₁ * ∏ j, π j = ε at *
  have p1 := mul_pos p0 pp
  obtain ⟨c₁, domain_regular_implies_nonvanishing_scalar⟩ := domain_regular_implies_nonvanishing_scalar (N * (p₀ * ε)) (N * (b₀ * ε)) n g q
  obtain ⟨c₂, secondary_implication_chain_diophantine_approximation_bounds_7_2⟩ := secondary_implication_chain_diophantine_approximation_bounds_7_2 n q (N * (p₀ * ε)) (N * (b₀ * ε)) c₁
  choose e one using fun i => one i g M₀ N q (a i) (b₀ * ε) ((c + 2) * c₂ + c) product_height inr main_result_86 triangular_action_conditions (Nat.pos_of_mul_pos_left (idempotent_commutes_with_a i ▸ p1))
    (mul_pos index_three pp) graded_alg_hom_iterated
  simp only [← idempotent_commutes_with_a] at one
  obtain ⟨u, hu⟩ := trace_bound_odd_powers (.X + .X ^ n ^ 2 + (.X + 2) ^ c)
  obtain ⟨v, boolean_component_weight⟩ := trace_bound_odd_powers ((.X + 1) * ((.X + 2) ^ u + .X + 2) ^ ((c + 2) * c₂ + c + ∑ i, e i))
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat,
    Polynomial.eval_one] at hu boolean_component_weight
  refine ⟨_, mul_pos triangular_action_conditions p1, v, fun η D ι X t B α r τ M k T s bounded_of_succ quarter_min ex M0 block_matrix_type trace_norm_lt_one_implies_x_small pl β hβ => ?_⟩
  obtain ⟨Y, x1, c0_prime_bound, n0_times_c0_cubed_bound, delta_le_v0_times_two_pow_T⟩ : ∃ Y, X + M + B ≤ Y ∧ M ^ D.n ^ 2 ≤ Y ∧ (X + B + 2) ^ c ≤ Y ∧
      ∀ j ≤ k + 1, ∀ f ≤ (c + 2) * c₂ + c + ∑ i, e i, (j : ℝ) * ((Y : ℝ) + T + k + 2) ^ f ≤ β := by
    have := hu (X + M + B)
    refine ⟨(X + M + B + 2) ^ u, by omega, le_trans (by gcongr <;> omega) (show (X + M + B) ^ n ^ 2 ≤ _ by omega),
      le_trans (by gcongr; omega) (show (X + M + B + 2) ^ c ≤ _ by omega), fun j a f b => le_trans ?_ hβ⟩
    have : (X + M + B + 2) ^ u ≤ (X + M + k + B + T + 2) ^ u := Nat.pow_le_pow_left (by omega) _
    exact_mod_cast le_trans (by gcongr ?_ * ?_ ^ ?_ <;> omega) (boolean_component_weight (X + M + k + B + T))
  obtain ⟨B₀, fr⟩ := param_matrix (D := D)
  have matrix_map_subtype := fun i l h => monotonicity_in_bound_parameter (pl i l h).2.2.1 n0_times_c0_cubed_bound
  have h_ceil_bound_6 := monotone_pair_relation_in_Y quarter_min (show X ≤ Y by omega)
  have : ∀ i l, morphism_data_spectral_diophantine_framework D B (t i) l → ∃ 𝒥, approx_pair_polynomial_approximation_bounds_2 (b₀ * ε) (p₀ * ε) D l (τ i l) 𝒥 ∧ (∀ y ∈ symplectic_structure D (over_morphism_component_properties l), (𝒥 ^ N) y ≠ 0) ∧
      ∀ T y, integrality_conditions_main l y = y → multiplicative_submultiplicative D T y → ∀ T' ≥ (Y + T + 2) ^ c₁,
        height_bound_sum_elim D (τ i l) B₀ (N * (p₀ * ε)) (N * (b₀ * ε)) (𝒥 ^ N) y T' ((T' + 2) ^ c₁) := fun i l h => by
    obtain ⟨𝒥, delta_x_expansion_sum, delta_eq_difference⟩ := theta_norm_determinant_power_holds_unconditionally D l _ _ _ bounded_of_succ s (matrix_map_subtype i l h)
    obtain ⟨_, _, ld⟩ := main_result_48 D₀ _ _ _ _ C.exists_decomposition.1 (C.inv i).1 (C.inv i).2.1 (W.ok i).1 n
    obtain ⟨H, φ, -, u, -⟩ := ld D ι X _ B _ l s bounded_of_succ quarter_min (fun _ => ex i) (pl i l h).1 (pl i l h).2.1
    have fiber_norm_scaling : ∀ ζ : ℂ, ζ ≠ 0 → approx_pair_polynomial_approximation_bounds_2 (b₀ * ε) (p₀ * ε) D l (τ i l) fun x => ζ * 𝒥 x ^ ε := fun ζ z =>
      ⟨mul_pow_diophantine_bounds_and_eigenspaces ((symplectic_family_condition D).algebraMap_mem ζ).1 delta_x_expansion_sum ε, ‖ζ‖ ^ 2, by positivity, fun y m => by
        rw [pow_mul, pow_mul, ← delta_eq_difference y m, norm_mul, norm_pow]; ring⟩
    obtain ⟨σ, h_prime_order, monomial_eval_polynomial_representation_degree⟩ := domain_regular_implies_nonvanishing_scalar D l _ _ Y bounded_of_succ s h_ceil_bound_6.2.2.2.2.1 (matrix_map_subtype i l h) _ B₀ fr (main_result_86 D l _ _ _ _ _ _ _ bounded_of_succ s (matrix_map_subtype i l h) ⟨H, φ, _, u⟩
      (fiber_norm_scaling 1 one_ne_zero))
    obtain ⟨ζ, rfl⟩ := IsAlgClosed.exists_pow_nat_eq σ triangular_action_conditions
    have z := ne_zero_pow triangular_action_conditions.ne' h_prime_order
    obtain ⟨_, _, -, -, sg⟩ := (matrix_map_subtype i l h).exists_commute
    refine ⟨_, fiber_norm_scaling ζ z, fun y m => pow_ne_zero N (mul_ne_zero z (pow_ne_zero _ fun o => (pow_pos (sg y m).1.2.det_pos b₀).ne (by
      rw [← delta_eq_difference y m, o]; simp))), ?_⟩
    simpa only [Pi.pow_def, mul_pow, one_mul] using monomial_eval_polynomial_representation_degree
  choose! 𝒥 fiber_norm_scaling ring_int_embedding monomial_eval_polynomial_representation_degree using this
  have existence_of_nonzero_scalar_j : ∀ i i' l l' γ T y φ, morphism_data_spectral_diophantine_framework D B (t i) l → morphism_data_spectral_diophantine_framework D B (t i') l' → γ ∈ D.tag_of 3 → integrality_conditions_main l y = y → integrality_conditions_main l' (multiplicative_action_instance γ y) = multiplicative_action_instance γ y → multiplicative_submultiplicative D T y →
      delta_approximation_relation ((X + B + T + 2) ^ c) (τ i l y) (τ i' l' (multiplicative_action_instance γ y)) φ → nonvanishing_up_to_scalar ((Y + T + 2) ^ ((c + 2) * c₂ + c)) (Sum.elim
        (trace_sequence D (τ i' l') M₀ (N * (b₀ * ε)) (𝒥 i' l' ^ N) (multiplicative_action_instance γ y)) (D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ (N * (p₀ * ε)) •
          trace_sequence D (τ i l) M₀ (N * (b₀ * ε)) (𝒥 i l ^ N) y)) := fun i i' l l' γ T y φ h h' m f f' sp is => by
    have o : (X + B + T + 2) ^ c ≤ (X + B + T + 2) ^ c + (Y + T) := Nat.le_add_right _ _
    refine bounded_family_scalar_rescaling (secondary_implication_chain_diophantine_approximation_bounds_7_2 D l l' _ _ _ _ ((X + B + T + 2) ^ c + (Y + T)) B₀ _ _ γ φ y bounded_of_succ s (monotone_pair_relation_in_Y h_ceil_bound_6 (by omega)).2.2.2.2.1 fr
      (monotonicity_in_bound_parameter (matrix_map_subtype i l h) (by omega)) (monotonicity_in_bound_parameter (matrix_map_subtype i' l' h') (by omega)) m f f' (approximation_level_monotone sp (by omega)) ⟨is.1, is.2.1.imp fun _ a =>
        ⟨a.1, a.2.1.trans o, a.2.2⟩, is.2.2.1.trans (Nat.cast_le.2 o), is.2.2.2⟩ (ring_int_embedding i l h y ⟨sp.1.1, f⟩)
      (ring_int_embedding i' l' h' _ ⟨(level3_preserves_B_predicate m sp).1.1, f'⟩) fun T' a => ?_) ?_ one_ne_zero one_ne_zero fun _ => rfl
    · replace a := (Nat.pow_le_pow_left (show Y + T + 2 ≤ _ by omega) c₁).trans a
      exact ⟨monomial_eval_polynomial_representation_degree i l h T y f sp T' a, monomial_eval_polynomial_representation_degree i' l' h' T _ f' (level3_preserves_B_predicate m sp) T' a⟩
    · exact_mod_cast weight_function_sieve_bilinear_intersection_axioms (t := Y + T) (Nat.pow_le_pow_left (show X + B + T + 2 ≤ _ by omega) c) (Nat.zero_le _) le_rfl (Nat.le_add_right _ c)
  have m_divisible_by_three := set_antitone_in_M (D := D) block_matrix_type
  have ok : ∀ i l, morphism_data_spectral_diophantine_framework D B (t i) l → base_change_data M₀ N (b₀ * ε) ((c + 2) * c₂ + c) (p₀ * ε) q D l (r i l) (τ i l) (𝒥 i l) (D.tag_of M) Y :=
    fun i l h => ⟨matrix_map_subtype i l h, fiber_norm_scaling i l h, (compatible_structure_canonical_family M0 block_matrix_type).imp_right (.imp_right (le_trans' c0_prime_bound)), fun γ m a T y f sp => by
      obtain ⟨φ, is⟩ := (pl i l h).2.2.2.1 γ (m_divisible_by_three m) T y f sp.1
      have := (level3_conjugation_preserves_set (m_divisible_by_three m) ⟨sp.1.1, f⟩).2
      rw [conjugation_map_apply a] at is this
      exact existence_of_nonzero_scalar_j i i l l γ T y φ h h (m_divisible_by_three m) f this sp is⟩
  choose conditional_select existence_trivial_level_one using fun x : matrix_quadratic_form_bounds.separating_model_data g M₀ → ℂ => show ∃ a, x ≠ 0 → a ≠ 0 ∧ ∃ j, a = x j from
    (em (x = 0)).elim (fun o => ⟨0, absurd o⟩) fun o => (Function.ne_iff.1 o).elim fun j h => ⟨_, fun _ => ⟨h, j, rfl⟩⟩
  replace existence_trivial_level_one := fun i l h y f (sp : multiplicative_submultiplicative D T y) => existence_trivial_level_one (trace_sequence D (τ i l) M₀ (N * (b₀ * ε)) (𝒥 i l ^ N) y) fun o =>
    ((ok i l h).fr 1 (one_mem _) (by simp [map_int_to_rat]) T y f sp).1 (by
    rw [matrix_entrywise_analytic_complex_structure_analytic_matrices.P.gl_rep_one, o]; simp)
  have n_is_positive_choice_cardinality_bounds := (mul_le_mul_of_nonneg_left (power_inequality_shifted (by positivity) (le_add_of_nonneg_right k.cast_nonneg) le_rfl) k.cast_nonneg).trans
    (delta_le_v0_times_two_pow_T k (by omega) _ (Nat.le_add_right _ _))
  refine ⟨fun i l y => conditional_select (trace_sequence D (τ i l) M₀ (N * (b₀ * ε)) (𝒥 i l ^ N) y) ^ k, fun l x h kt => ?_, fun i l h => ?_⟩
  · obtain ⟨φ, is⟩ := trace_norm_lt_one_implies_x_small l T x h kt
    have := existence_of_nonzero_scalar_j 0 1 _ _ 1 T x φ (h 0) (h 1) (one_mem _) (kt.2.1 0) (by rw [matrix_entrywise_analytic_complex_structure_analytic_matrices.P.gl_rep_one, kt.2.1]) kt.1 (by rwa [matrix_entrywise_analytic_complex_structure_analytic_matrices.P.gl_rep_one])
    rw [matrix_entrywise_analytic_complex_structure_analytic_matrices.P.gl_rep_one, show integer_cast_bound_at_level D 1 = 1 from gl_int_to_matrix_R_one, unit_element_one cn kt.1.1.1, one_pow, one_smul] at this
    have o := fun i => existence_trivial_level_one i _ (h i) x (kt.2.1 i) kt.1
    exact bounded_family_power_scaling this k n_is_positive_choice_cardinality_bounds (Function.ne_iff.2 ⟨0, pow_ne_zero _ (o 0).1⟩) (Fin.forall_fin_two.2
      ⟨(o 0).2.elim fun j a => ⟨.inr j, congrArg (· ^ k) a⟩, (o 1).2.elim fun j a => ⟨.inl j, congrArg (· ^ k) a⟩⟩)
  obtain ⟨i_two_ge_one, inv_gamma_mul_eq_one, -, iterate_three_eq_compose, iterate_four_eq_compose⟩ := pl i l h
  obtain ⟨m, o, φ, sp, hφ⟩ := one i D ι Y t _ l _ _ _ M k s bounded_of_succ h_ceil_bound_6 ex ⟨i_two_ge_one.1, i_two_ge_one.2.1, denominator_bound_monotone i_two_ge_one.2.2 (by omega)⟩ inv_gamma_mul_eq_one M0 (by omega) (ok i l h)
    fun H φ ι' s B' j l' a b d e f h => (iterate_four_eq_compose H φ ι' s B' j l' a b d e f h).imp fun _ => .imp_left (le_trans' (by gcongr <;> omega))
  have n_le_T_choice_cardinality_bounds_3 := delta_le_v0_times_two_pow_T 1 (by omega) _ ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (Nat.le_add_left _ _))
  refine ⟨m, φ, le_trans (by exact_mod_cast o.trans (by rw [one_mul]; gcongr; omega)) n_le_T_choice_cardinality_bounds_3, sp, fun y f s' => ?_⟩
  obtain ⟨n1, j, a⟩ := existence_trivial_level_one i l h y f s'
  refine ⟨pow_ne_zero _ n1, bounded_family_power_scaling (hφ T y f s') 1 n_le_T_choice_cardinality_bounds_3 (Function.ne_iff.2 ⟨none, pow_ne_zero _ n1⟩) ?_, fun γ m => ?_⟩
  · rintro (_ | j')
    exacts [⟨.inl j, (congrArg (· ^ k) a).trans (pow_one _).symm⟩, ⟨.inr j', (pow_one _).symm⟩]
  obtain ⟨ψ, is⟩ := iterate_three_eq_compose γ (m_divisible_by_three m) T y f s'.1
  have h' := level3_conjugation_preserves A.beta_characterization_via_ring_hom property_downward s (m_divisible_by_three m) h
  have f' := (level3_conjugation_preserves_set (m_divisible_by_three m) ⟨s'.1.1, f⟩).2
  obtain ⟨shift_two, j', a'⟩ := existence_trivial_level_one i _ h' _ f' (level3_preserves_B_predicate (m_divisible_by_three m) s')
  exact bounded_family_power_scaling (existence_of_nonzero_scalar_j i i _ _ γ T y ψ h h' (m_divisible_by_three m) f f' s' is) k n_is_positive_choice_cardinality_bounds (Function.ne_iff.2 ⟨0, pow_ne_zero _ shift_two⟩) (Fin.forall_fin_two.2
    ⟨⟨.inl j', congrArg (· ^ k) a'⟩, .inr j, (congrArg₂ (· * · ^ k) (pow_mul _ _ _) a).trans (mul_pow _ _ _).symm⟩)

omit C in
theorem main_existence_from_ten_hypotheses (cn : image_density_property) (mu : symmetric_nonempty_conjecture) (property_downward : joint_property_prop) (opaque_main_existence_conclusion : main_existence_statement_descent_approximation_framework) (theta_norm_determinant_power_holds_unconditionally : theta_norm_determinant_power_relation) (main_result_86 : jacobian_power_bound) (domain_regular_implies_nonvanishing_scalar : nonvanishing_scalar_existence) (secondary_implication_chain_diophantine_approximation_bounds_7_2 : galois_conjugate_height_transfer) (product_height : U.uniform_span_bound)
    (inr : inductive_span_step) : existence_of_galois_span_family := fun D₀ y₀ t₀ cr n => by
  obtain ⟨W, opaque_main_existence_conclusion⟩ := opaque_main_existence_conclusion D₀ y₀ t₀ cr
  obtain ⟨c, q, η, eta_pos, opaque_main_existence_conclusion⟩ := opaque_main_existence_conclusion n
  obtain ⟨_, _, _, _, _, _, C⟩ := cr
  choose w w_is_grade_zero e h using fun g => gen W main_result_48 holds_cone_pullback_descent opaque_quadratic_form_transfer_conclusion C.cut n cn mu property_downward theta_norm_determinant_power_holds_unconditionally main_result_86 domain_regular_implies_nonvanishing_scalar secondary_implication_chain_diophantine_approximation_bounds_7_2 product_height inr c g q
  have p := Finset.prod_pos fun g (_ : g ∈ Finset.range (c + 1)) => w_is_grade_zero g
  refine ⟨(∏ g ∈ Finset.range (c + 1), w g + 1 + 2) * ∑ g ∈ Finset.range (c + 1), e g, ⟨_, η⟩, ⟨p, eta_pos⟩,
    fun D ι X t s bounded_of_succ quarter_min ex M k B T M0 block_matrix_type => ?_⟩
  obtain ⟨g, gc, α, r, τ, trace_norm_lt_one_implies_x_small, pl⟩ := opaque_main_existence_conclusion D ι X t B s bounded_of_succ quarter_min ex
  replace gc := Finset.mem_range_succ_iff.2 gc
  obtain ⟨u, hu⟩ := Finset.dvd_prod_of_mem w gc
  have l : u ≤ ∏ g ∈ Finset.range (c + 1), w g := Nat.le_of_dvd p (Dvd.intro_left _ hu.symm)
  have := weight_function_sieve_bilinear_intersection_axioms (x := u * k) (t := X + M + k + B + T) (by
    rw [pow_succ]; exact Nat.mul_le_mul (l.trans (power_ge_self _ _)) (by omega)) (Nat.zero_le _) le_rfl (Nat.mul_le_mul_left _
      (Finset.single_le_sum (f := e) (fun _ _ => Nat.zero_le _) gc))
  refine (congrArg (fun a => ∃ F, compatible_family_truncated_gauge_approximation D _ t η _ B T a _ F) ((congrArg (· * k) hu).trans (mul_assoc _ _ _))).mpr
    (h g η D ι X t B α r τ M (u * k) T s bounded_of_succ quarter_min ex M0 block_matrix_type trace_norm_lt_one_implies_x_small pl _ (le_trans ?_ (this.trans_eq (by push_cast; rfl))))
  exact_mod_cast Nat.pow_le_pow_left (by omega) _

end almost_complex_lattice_automorphic.descent_approximation_framework.Ab
