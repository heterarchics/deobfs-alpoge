import Proofs.analytic_group_actions
import Proofs.galois_span_factorization

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.Z.transcendental_witness
open Matrix Complex MvPolynomial Filter Topology Metric almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.H almost_complex_lattice_automorphic.Z.OpSubgroupStructure
open matrix_quadratic_form_bounds.F (proportional_entries_from)
open almost_complex_lattice_automorphic.group_action_analytic_solution (chart_data_structure)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (uniformly_expressible_family inner_product_of_Z_up image_density_property)
variable {s : ℕ} {w : algebraic_element s} {D : data_bundle_almost_complex_lattice_automorphic} {c : chart_data_structure D} {z : algebraic_element s → algebraic_element c.N} {κ : Type} [Fintype κ] {θ : vec_2 D.n ℝ → κ → ℂ}
  {𝒯 : Finset (Finset κ)} {k i ρ ρ' : ℕ} {g : Fin ρ → sq_matrix D.n ℂ} {P : Fin ρ' → MvPolynomial (Fin c.N) ℂ} {σ : matrix_entries_in_subring_factorization_bound_matrix_iterates s i ≃ Fin ρ ⊕ Fin ρ'}
  {T : Finset κ} {c₁ : κ} {p y : vec_2 D.n ℝ} {W : Set (vec_2 D.n ℝ)}

lemma stabilizer_is_valid {a t x g E V C C' X X' : ℝ} {τ k e₀ e e' : ℕ} (t0 : 0 ≤ t) (ta : t ≤ a) (x0 : 0 ≤ x) (idempotent_commutes_with_ad : x ≤ E * a ^ τ) (g_at_base : 0 ≤ g)
    (g1 : g ≤ 1) (mu_prime_at_base : 0 ≤ E) (schwarz_form_and_metric_smoothness : 0 ≤ X) (span_of_bilinear_pair : 0 ≤ X') (bound_iterated : V ^ 2 ≤ C * g * X' ^ e)
    (k_leq_R_bound : E * X' ^ (e * (k * (1 + 2 * τ) + e₀)) ≤ C' * X ^ e') : t * x ^ 2 * V ^ (2 * (k * (1 + 2 * τ) + e₀)) ≤
      |C| ^ (k * (1 + 2 * τ) + e₀) * |C'| * X ^ e' * (E * (1 + a ^ 2 * g ^ k) ^ (1 + 2 * τ)) * g ^ e₀ := by
  have a0 := t0.trans ta
  have h1 : V ^ (2 * (k * (1 + 2 * τ) + e₀)) ≤ (|C| * g * X' ^ e) ^ (k * (1 + 2 * τ) + e₀) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (sq_nonneg V) (bound_iterated.trans (by gcongr; exact le_abs_self C)) _
  have h2 : a * g ^ k ≤ 1 + a ^ 2 * g ^ k := by
    nlinarith [pow_le_one₀ (n := k) g_at_base g1, mul_nonneg (pow_nonneg g_at_base k) (sq_nonneg (a - 1)), mul_nonneg (pow_nonneg g_at_base k) a0]
  have h3 := k_leq_R_bound.trans (mul_le_mul_of_nonneg_right (le_abs_self C') (pow_nonneg schwarz_form_and_metric_smoothness e'))
  calc _ ≤ a * (E * a ^ τ) ^ 2 * (|C| * g * X' ^ e) ^ (k * (1 + 2 * τ) + e₀) :=
        mul_le_mul (by gcongr) h1 (by rw [pow_mul]; positivity) (by positivity)
    _ = |C| ^ (k * (1 + 2 * τ) + e₀) * (E * X' ^ (e * (k * (1 + 2 * τ) + e₀))) * (E * (a * g ^ k) ^ (1 + 2 * τ)) * g ^ e₀ := by ring
    _ ≤ |C| ^ (k * (1 + 2 * τ) + e₀) * (|C'| * X ^ e') * (E * (1 + a ^ 2 * g ^ k) ^ (1 + 2 * τ)) * g ^ e₀ := by gcongr
    _ = _ := by ring
variable (θ g P σ T c₁) in
def combined_map_def (n : ℕ) (z : algebraic_element s → algebraic_element c.N) (w : algebraic_element s) : ℂ :=
  θ (c.pt (z w)) c₁ * (∏ j ∈ T, θ (c.pt (z w)) j) ^ 2 * taylor_determinant (constant_direction_field s) (row_at_label c g P σ z) w ^ n
variable (θ 𝒯 k) in
def approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition (n : ℕ) (y : vec_2 D.n ℝ) : ℝ := product_norm_ratio_sum D θ 𝒯 y * (1 + ‖θ y‖ ^ 2 * inner_product_of_Z_up D y ^ k) ^ n
lemma weight_function_nonneg_analytic_sections_and_group_actions (n : ℕ) : 0 ≤ approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition θ 𝒯 k n y := mul_nonneg covering_condition_weight_decomposition_proximity.finset_product_norm_ratio_nonneg (by unfold matrix_entrywise_analytic_complex_structure_analytic_matrices.inner_product_of_Z_up; positivity)
lemma weight_function_invariance_analytic_sections_and_group_actions (cn : image_density_property) (b : D.Base 3 θ 𝒯) (theta_specialization : ∀ i, D.symplectic_change_of_basis 3 k fun y => θ y i) {γ} (h : γ ∈ D.tag_of 3) (m : y ∈ D.X) (n : ℕ) :
    approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition θ 𝒯 k n (multiplicative_action_instance γ y) = approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition θ 𝒯 k n y := by
  rw [approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition, approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition, ultraproduct_germs_and_hyperfilter.H_invariance_under_gamma b m h, covering_condition_weight_decomposition_proximity.theta_eq_smul theta_specialization h m, ← (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.vector_x cn (covering_condition_weight_decomposition_proximity.gamma_in_level3_implies_L_property h) m).2.2, norm_smul, norm_pow]
  congr 3; ring
lemma theta_product_local_constancy (n : ℕ) (z z' : algebraic_element s → algebraic_element c.N) (w : algebraic_element s) (e : z =ᶠ[𝓝 w] z') : combined_map_def θ g P σ T c₁ n z w = combined_map_def θ g P σ T c₁ n z' w := by
  rw [combined_map_def, combined_map_def, e.self_of_nhds, sum_family_eventually_eq fun μ => e.mono fun w' h => ?_]
  unfold row_at_label
  cases σ μ <;> simp only [Sum.elim_inl, Sum.elim_inr, h]
lemma analytic_composition_with_chart (product_height : group_action_analytic_solution.m_property) {f : vec_2 D.n ℝ → ℂ} (h : f ∈ D.tempered_analytic_functions) (a : AnalyticAt ℂ z w) (m : z w ∈ c.Ω) :
    AnalyticAt ℂ (fun w => f (c.pt (z w))) w := (product_height D c).elim fun _ q => ((q.2.2.2 f).1 h.1 _ m).comp a
lemma analytic_at_section_map_analytic_sections_and_group_actions (product_height : group_action_analytic_solution.m_property) (cn : image_density_property) (a : AnalyticAt ℂ z w) (m : z w ∈ c.Ω) (μ : matrix_entries_in_subring_factorization_bound_matrix_iterates s i) : AnalyticAt ℂ (row_at_label c g P σ z μ) w := by
  unfold row_at_label
  cases σ μ
  exacts [analytic_composition_with_chart product_height (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.evaluation_map_well_defined cn _) a m, AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.1 a) _]
lemma analytic_at_truncated_series (product_height : group_action_analytic_solution.m_property) (cn : image_density_property) (b : D.Base 3 θ 𝒯) (n : ℕ) (z : algebraic_element s → algebraic_element c.N) (w : algebraic_element s) (a : AnalyticAt ℂ z w)
    (m : z w ∈ c.Ω) : AnalyticAt ℂ (combined_map_def θ g P σ T c₁ n z) w :=
  ((analytic_composition_with_chart product_height (b.jet_implies c₁) a m).mul ((Finset.analyticAt_fun_prod T fun j _ => analytic_composition_with_chart product_height (b.jet_implies j) a m).pow 2)).mul
    ((sum_family_analytic_at analyticAt_const (analytic_at_section_map_analytic_sections_and_group_actions product_height cn a m)).pow n)
variable (θ i c₁ W) in
def adjoin_set_from_b (F : (algebraic_element s → algebraic_element c.N) → algebraic_element s → ℂ) (q m e : ℕ) (Ψ : vec_2 D.n ℝ → ℝ) : Prop := ∀ z w, AnalyticAt ℂ z w → z w ∈ c.Ω →
  (∀ᶠ w' in 𝓝 w, c.pt (z w') ∈ W) → ∃ α i₀, character_span_and_polynomial_separation D q α ∧ (∀ j, ‖proportional_entries_from θ i₀ (map_submodule_by_linear D α (c.pt (z w))) j‖ ≤ 1) ∧ ∀ A (x : ℝ),
    AnalyticAt ℂ A w → 1 ≤ x → (∀ j, iterated_derivative_norm_bound A i (fun w' => proportional_entries_from θ i₀ (map_submodule_by_linear D α (c.pt (z w'))) j) w x) →
      ∀ j, ‖(of (A w)).det ^ m * F z w * proportional_entries_from θ c₁ (c.pt (z w)) j‖ ≤ x ^ e * Ψ (c.pt (z w))
lemma bound_composed (determinant_power_analytic_identity_instance : determinant_power_analytic_identity) (product_height : group_action_analytic_solution.m_property) (cn : image_density_property) (analytic_det_one_holds : analytic_det_one) (cons_vector_def : equivalence_invariance_statement) (b : D.Base 3 θ 𝒯) (theta_specialization : ∀ i, D.symplectic_change_of_basis 3 k fun y => θ y i)
    (hp : p ∈ D.X) (hT : T ∈ 𝒯) {C : ℝ} {e : ℕ} (tb : ∀ y ∈ W, ∃ t, uniformly_expressible_family D t ∧ t * t = 1 ∧ t *ᵥ p = y ∧ ∀ z w A (x : ℝ),
      AnalyticAt ℂ z w → AnalyticAt ℂ A w → z w = c.cd y → (∀ᶠ w' in 𝓝 w, c.pt (z w') ∈ W) → 1 ≤ x →
      (∀ j, iterated_derivative_norm_bound A i (fun w' => c.cd (t *ᵥ c.pt (z w')) j - c.cd p j) w x) → ‖taylor_determinant A (row_at_label c g P σ z) w‖ ^ 2 ≤ C * inner_product_of_Z_up D y * x ^ e)
    (e₀ : ℕ) : ∃ (n q m e' : ℕ) (C₀ : ℝ), 0 < q ∧ 0 ≤ C₀ ∧
      adjoin_set_from_b θ i c₁ W (combined_map_def θ g P σ T c₁ n) q m e' fun y => C₀ * approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition θ 𝒯 k (1 + 2 * T.card) y * inner_product_of_Z_up D y ^ e₀ := by
  obtain ⟨m, hm⟩ := determinant_power_analytic_identity_instance s i
  obtain ⟨p1, p2, -⟩ := c.bij.2 p hp
  obtain ⟨q, e', C', q0, hj⟩ := cons_vector_def D κ θ 𝒯 k b theta_specialization c _ p1 i (e * (k * (1 + 2 * T.card) + e₀))
  obtain ⟨_, _, to_onnf_abbrev, -⟩ := (cn D).2.2.2.2
  refine ⟨2 * (k * (1 + 2 * T.card) + e₀), q, m * (2 * (k * (1 + 2 * T.card) + e₀)), e',
    |C| ^ (k * (1 + 2 * T.card) + e₀) * |C'|, q0, by positivity, fun z w a h v => ?_⟩
  obtain ⟨t, r, tt, ty, tb⟩ := tb _ v.self_of_nhds
  obtain ⟨α, i₀, dq, le, hj⟩ := hj t r
  rw [p2, ty] at le hj
  refine ⟨α, i₀, dq, le, fun A x A_monotone_in_k_bounded_matrix_rational_approximation x1 symplectic_block_from_XZ j => ?_⟩
  obtain ⟨x', h_measure_of_cell, triangle_ineq_3, extract_witness_from_existential_bounded_field_degree_framework⟩ := hj s A (fun w' => c.cd (t *ᵥ c.pt (z w'))) w x A_monotone_in_k_bounded_matrix_rational_approximation ((analytic_det_one_holds D c t r _ h).1.comp a)
    (by rw [← ty, mulVec_mulVec, tt, one_mulVec]) x1 fun j => (symplectic_block_from_XZ j).congr
      ((a.continuousAt.eventually (c.op.1.mem_nhds h)).mono fun w' h' => by
        simp only [(c.bij.2 _ (r.2 _ (pt_maps_omega_to_X h'))).2.1, mulVec_mulVec, tt, one_mulVec])
  have e1 := hm A (fun _ => 1) _ w A_monotone_in_k_bounded_matrix_rational_approximation analyticAt_const (analytic_at_section_map_analytic_sections_and_group_actions (g := g) (P := P) (σ := σ) product_height cn a h)
  simp only [one_mul, one_pow, mul_one] at e1
  have n0 := pow_pos (norm_pos_iff.2 (b.model.ne _ (pt_maps_omega_to_X h))) T.card
  have := stabilizer_is_valid (a := ‖θ (c.pt (z w))‖) (norm_nonneg (θ (c.pt (z w)) c₁ * proportional_entries_from θ c₁ (c.pt (z w)) j)) (by
      by_cases c : θ (c.pt (z w)) c₁ = 0
      · simp [c]
      · rw [proportional_entries_from, mul_div_cancel₀ _ c]; exact norm_le_pi_norm _ j)
    (norm_nonneg (∏ j ∈ T, θ (c.pt (z w)) j)) ((div_le_iff₀ n0).1 ((Finset.single_le_sum (f := fun T =>
      ‖∏ j ∈ T, θ (c.pt (z w)) j‖ / ‖θ (c.pt (z w))‖ ^ T.card) (fun _ _ => by positivity) hT).trans_eq covering_condition_weight_decomposition_proximity.finset_product_norm_ratio_alt_form.symm))
    (to_onnf_abbrev _ (pt_maps_omega_to_X h)).1.le (to_onnf_abbrev _ (pt_maps_omega_to_X h)).2.1 covering_condition_weight_decomposition_proximity.finset_product_norm_ratio_nonneg (zero_le_one.trans x1) (zero_le_one.trans h_measure_of_cell)
    (tb z w A x' a A_monotone_in_k_bounded_matrix_rational_approximation (c.bij.1 _ h).2.symm v h_measure_of_cell triangle_ineq_3) extract_witness_from_existential_bounded_field_degree_framework
  refine (Eq.trans_le ?_ this).trans_eq (by unfold approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition; change _ * (product_norm_ratio_sum D θ 𝒯 _ * _) * _ = _; ring)
  rw [← norm_pow, ← norm_pow, ← norm_mul, ← norm_mul, show taylor_determinant A (row_at_label c g P σ z) w = _ from e1, combined_map_def, mul_pow, ← pow_mul]
  congr 1; ring

variable {C : D.galois_descent_data_approximation_admissibility} {M a : ℕ} {𝒜 : Fin (a + 1) → sq_matrix D.n ℚ} {c₀ : Fin (C.r M)}
  {β : algebraic_element s → Fin (C.r M) ⊕ Fin (a + 1) × Fin (C.r 3) × Fin (C.r 3) → ℂ}
lemma embedding_composition_identity_analytic_sections_and_group_actions (h : 𝒜 0 = 1) (c₁ : Fin (C.r 3)) (y : vec_2 D.n ℝ) :
    (inv_sq C M 𝒜 c₀ y ∘ fun j => .inr (0, c₁, j)) = proportional_entries_from (C.θ 3) c₁ y :=
  congrArg (proportional_entries_from (C.θ 3) c₁) ((congrArg (map_submodule_by_linear D · y) h).trans (one_one_id y))
lemma slice_u {c₁ : Fin (C.r 3)} {F : (algebraic_element s → algebraic_element c.N) → algebraic_element s → ℂ} {q m e : ℕ} {Ψ : vec_2 D.n ℝ → ℝ} (K : adjoin_set_from_b (C.θ 3) i c₁ W F q m e Ψ)
    (h_psi_ne_zero_2 : ∀ y, 0 ≤ Ψ y) (L : filtration_pair M 𝒜) (mem_A_zero_iff : 𝒜 0 = 1) (block_to_move_alt : ∀ α, character_span_and_polynomial_separation D q α → ∃ i, ∃ δ ∈ D.tag_of 3, α = int_vec_to_rat δ * 𝒜 i)
    (h : morphism_data_spectral_diophantine_framework c z 𝒜 c₀ β w) {A} {x : ℝ} (A_monotone_in_k_bounded_matrix_rational_approximation : AnalyticAt ℂ A w) (x1 : 1 ≤ x) (symplectic_block_from_XZ : ∀ j, ‖β w j‖ ≤ 1 → iterated_derivative_norm_bound A i (fun w => β w j) w x)
    (j : Fin (C.r 3)) {γ} (hγ : γ ∈ D.tag_of M) :
    ‖(of (A w)).det ^ m * cutoff_function_def c W F (lift_vector_action c γ z) w * β w (.inr (0, c₁, j))‖ ≤ x ^ e * Ψ (multiplicative_action_instance γ (c.pt (z w))) := by
  rw [← (lifted_action_preserves_omega hγ h.self_of_nhds.2.1).2]
  replace h := h.map_submodule_by_linear L hγ
  generalize lift_vector_action c γ z = z at h ⊢
  obtain ⟨a1, a2, -, a_le_t_minus_invR_times_J_with_Q⟩ := h.self_of_nhds
  unfold cutoff_function_def
  split_ifs with v
  · obtain ⟨α, i₀, dq, le, extract_witness_from_existential_bounded_field_degree_framework⟩ := K z w a1 a2 v
    obtain ⟨l, δ, d, rfl⟩ := block_to_move_alt α dq
    have e := fun j => h.mono fun w' k => (congrFun k.2.2.2 (.inr (l, i₀, j))).symm.trans (matrix_entry_invariance_under_scaling (lift_map_ring_equiv_compat L l) d (pt_maps_omega_to_X k.2.1) i₀ j).symm
    rw [← a_le_t_minus_invR_times_J_with_Q, show inv_sq C M 𝒜 c₀ _ _ = _ from congrFun (embedding_composition_identity_analytic_sections_and_group_actions mem_A_zero_iff c₁ _) j]
    exact extract_witness_from_existential_bounded_field_degree_framework A x A_monotone_in_k_bounded_matrix_rational_approximation x1 (fun j => (symplectic_block_from_XZ _ ((congrArg norm (e j).self_of_nhds).trans_le (le j))).congr (e j)) j
  · rw [mul_zero, zero_mul, norm_zero]
    exact mul_nonneg (by positivity) (h_psi_ne_zero_2 _)
variable (c c₁ θ p) in
def special_point_condition (I : Fin s → κ) (z : algebraic_element s → algebraic_element c.N) : Prop := AnalyticAt ℂ z (proportional_entries_from θ c₁ p ∘ I) ∧ z (proportional_entries_from θ c₁ p ∘ I) = c.cd p ∧
  poly_degree_bound_structure (proportional_entries_from θ c₁ p) I (fun w => proportional_entries_from θ c₁ (c.pt (z w))) (proportional_entries_from θ c₁ p ∘ I)
lemma section_local_uniqueness (sec : def_covering_existence) (complement_mul_mu : strong_lift_property) (b : D.Base 3 θ 𝒯) (hp : p ∈ D.X) (n : θ p c₁ ≠ 0) {I : Fin s → κ} (bas : analytic_set_structure (proportional_entries_from θ c₁ p) I)
    {z' : algebraic_element s → algebraic_element c.N} (h : special_point_condition c θ c₁ p I z) (h' : special_point_condition c θ c₁ p I z') : z' =ᶠ[𝓝 (proportional_entries_from θ c₁ p ∘ I)] z := by
  obtain ⟨f, f_i_nonzero, hf⟩ := sec s κ _ I bas
  obtain ⟨β, -, u, -⟩ := hf _ eta_in_zariski_closure f_i_nonzero
  obtain ⟨p1, p2, -⟩ := c.bij.2 p hp
  exact is_lift_unique complement_mul_mu three_pos dvd_rfl b h.1 h'.1 (h.2.1 ▸ p1) (by rwa [h.2.1, p2]) (h'.2.1.trans h.2.1.symm)
    ((h'.2.2.is_lift_unique (β' := β) (by simpa only [h'.2.1, p2] using u)).trans (h.2.2.is_lift_unique (by simpa only [h.2.1, p2] using u)).symm)
lemma section_fderiv_injective (product_height : group_action_analytic_solution.m_property) (b : D.Base 3 θ 𝒯) (hp : p ∈ D.X) (n : θ p c₁ ≠ 0) {I : Fin s → κ} (h : special_point_condition c θ c₁ p I z) :
    Function.Injective (fderiv ℂ z (proportional_entries_from θ c₁ p ∘ I)) := by
  obtain ⟨p1, p2, -⟩ := c.bij.2 p hp
  have a : AnalyticAt ℂ (fun v => proportional_entries_from θ c₁ (c.pt v) ∘ I) (z (proportional_entries_from θ c₁ p ∘ I)) := by
    rw [h.2.1]
    exact analyticAt_pi_iff.2 fun j => (analytic_composition_with_chart product_height (b.jet_implies _) analyticAt_id p1).div (analytic_composition_with_chart product_height (b.jet_implies _) analyticAt_id p1)
      (p2.symm ▸ n :)
  have := (a.differentiableAt.hasFDerivAt.comp _ h.1.differentiableAt.hasFDerivAt).unique
    ((hasFDerivAt_id _).congr_of_eventuallyEq (h.2.2.2.mono fun _ k => k.2))
  exact Function.LeftInverse.injective (g := fderiv ℂ (fun v => proportional_entries_from θ c₁ (c.pt v) ∘ I) _) fun v => DFunLike.congr_fun this v
lemma section_existence_from_embedding (complement_mul_mu : strong_lift_property) (tag_of : subring_containment_property) (L : filtration_pair M 𝒜) (mem_A_zero_iff : 𝒜 0 = 1) (hp : p ∈ D.X) (p0 : C.θ M p c₀ ≠ 0) {c₁ : Fin (C.r 3)}
    {I : Fin s → Fin (C.r 3)} (h : poly_degree_bound_structure (inv_sq C M 𝒜 c₀ p) (fun b => .inr (0, c₁, I b)) β w) (e : β w = inv_sq C M 𝒜 c₀ p) :
    w = proportional_entries_from (C.θ 3) c₁ p ∘ I ∧ ∃ z, morphism_data_spectral_diophantine_framework c z 𝒜 c₀ β w ∧ special_point_condition c (C.θ 3) c₁ p I z := by
  obtain rfl : w = proportional_entries_from (C.θ 3) c₁ p ∘ I := by rw [← h.2.self_of_nhds.2, e, ← embedding_composition_identity_analytic_sections_and_group_actions (c₀ := c₀) mem_A_zero_iff]; rfl
  obtain ⟨T, hT, t0⟩ := (base_instance_from_chart L C).model.Z_F_family p hp
  obtain ⟨z, l, z0⟩ := lift (c := c) L complement_mul_mu tag_of hp p0 hT h (e ▸ Finset.prod_ne_zero_iff.2 fun j hj =>
    div_ne_zero (Finset.prod_ne_zero_iff.1 t0 j hj) p0) hp p0 e.symm
  have := poly_degree_bound_structure.comp (fun j => Sum.inr (0, c₁, j)) (I' := I) h
  rw [embedding_composition_identity_analytic_sections_and_group_actions mem_A_zero_iff] at this
  exact ⟨rfl, z, l, l.self_of_nhds.1, z0, this.congr (l.mono fun w' k => by simp only [← k.2.2.2, embedding_composition_identity_analytic_sections_and_group_actions mem_A_zero_iff])⟩

end almost_complex_lattice_automorphic.Z.transcendental_witness
