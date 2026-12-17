import Proofs.sl2_complexification_structure

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.LT.A
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.Lie Complex
variable {n r : ℕ} {L : structure_alt_jac n} {E : IntermediateField ℚ ℂ} {A : Matrix (Fin r) (Fin r) ℤ} {J : vec_2 n ℝ}

theorem real_part_via_conjugate (cm : matrix_entrywise_bounded_analytic E) (σ : fixed_weight_structure) {a : ℂ} (m : a ∈ E) (s : star a = a) : ((σ a).re : ℂ) = σ a :=
  conj_eq_iff_re.1 ((cm.2.2 σ a m).2.symm.trans (congrArg σ s))
theorem membership_transitivity_in_order {y z : vec_2 n ℝ} (a : y ∈ affine_set L J) (b : z ∈ affine_set L y) : z ∈ affine_set L J := (connectedComponentIn_eq a).ge b

theorem compose_power_map {e f : Fin r → vec_2 n ℂ} {c : Fin r → ℂ} (t : principal_element_conditions L E A e f c) (cm : matrix_entrywise_bounded_analytic E) {i : Fin r} (Ne : nilpotent_triple L (e i))
    (Nf : nilpotent_triple L (f i)) {x l : ℂ} (x1 : x ∈ E) (c0_prime_bound : star x = x) (l1 : l ∈ E) (choice_q_H_pi_bound : star l = l) (hl : l * (1 - c i * x ^ 2) = 1) :
    ∃ (g : vec_2 n ℂ →ₗ[ℂ] vec_2 n ℂ) (c' : Fin r → ℂ), principal_element_conditions L E A (g ∘ e) (g ∘ f) c' ∧ (∀ u v, g (B L u v) = B L (g u) (g v)) ∧
      (∀ v ∈ vanishing_propagation L e f, g v ∈ vanishing_propagation L e f) ∧ vanishing_propagation L e f ≤ vanishing_propagation L (g ∘ e) (g ∘ f) ∧
      g (B L (e i) (f i)) = (2 * l - 1) • B L (e i) (f i) - (2 * (x * l)) • (e i - c i • f i) ∧
      ∀ (σ : fixed_weight_structure) z v (a : ℂ), B L z (S σ (e i)) = 0 → B L z (S σ (f i)) = 0 → B L z (S σ v) = a • S σ v →
        B L z (S σ (g v)) = a • S σ (g v) := by
  have hf : B L (B L (e i) (f i)) (f i) = -(2 : ℂ) • f i := by rw [t.unit_factor_of_two, t.two]; simp
  obtain ⟨g, hg⟩ : ∃ g : vec_2 n ℂ →ₗ[ℂ] vec_2 n ℂ, ∀ v, g v = X L ((c i * x) • f i) (X L ((x * l) • e i) v) :=
    ⟨X L _ ∘ₗ X L _, fun _ => rfl⟩
  have block_count_with_ceil : ∀ u v, g (B L u v) = B L (g u) (g v) := fun u v => by rw [hg, hg, hg, X_preserves_bracket_under_nilpotency (Ne.smul _), X_preserves_bracket_under_nilpotency (Nf.smul _)]
  have h_nat_sum_eq : ∀ v, monotone_predicate_le E v → monotone_predicate_le E (g v) := fun v a =>
    by rw [hg]; exact mem_submodule_smul ((t.auxiliary_complex_matrix_G_result i).smul (mul_mem (t.c_i_in_E i cm) x1)) (mem_submodule_smul ((t.spectral_sum_mul_e i).smul (mul_mem x1 l1)) a)
  have inj : ∀ w v, nilpotent_triple L w → X L w v = 0 → v = 0 := fun w v N z => by
    have := X_neg_inverse (N.smul (-1)) v
    rwa [neg_one_smul, neg_neg, z, map_zero, eq_comm] at this
  have : ∀ j, ∃ s : ℂ, S matrix_conjugate (g (e j)) = s • g (f j) := fun j => by
    obtain ⟨s, hs⟩ : ∃ s : ℂ, X L (x • e i) (X L ((x * l * c i) • f i) (f j)) = s • g (f j) := by
      rw [hg]
      obtain rfl | d := eq_or_ne i j
      exacts [⟨_, (graded_eigenvector_fixed rfl hf hl (t.ad_B_E_L_identity i)).1⟩, cross_product_proportionality rfl hf hl Nf (t.eval_shifted i j d) (t.unit_factor_of_two j i)]
    refine ⟨c j * s, ?_⟩
    rw [hg (e j), S_commutes_with_X, S_commutes_with_X, s_smul_compat, s_smul_compat, t.property_embedding_monotone_in_R, t.property_embedding_monotone_in_R, t.sf, star_aut_is_star, star_aut_is_star, star_mul', star_mul', c0_prime_bound, choice_q_H_pi_bound, t.construct_H_from_e, smul_smul, smul_smul,
      mul_right_comm, mul_inv_cancel₀ (t.c_i_nonzero i), one_mul, map_smul, map_smul, hs, smul_smul]
  choose c' hc using this
  have spectral_sum_mul_e := fun a : ℂ => (vanishing_propagation L e f).smul_mem a (e_i_in_minimal_lie_sub i)
  have auxiliary_complex_matrix_G_result := fun a : ℂ => (vanishing_propagation L e f).smul_mem a (f_i_in_minimal_lie_sub i)
  refine ⟨g, c', ⟨t.two, fun j z => t.e0 j (inj _ _ (Ne.smul _) (inj _ _ (Nf.smul _) ((hg _).symm.trans z))), fun j => h_nat_sum_eq _ (t.spectral_sum_mul_e j),
    fun j => h_nat_sum_eq _ (t.auxiliary_complex_matrix_G_result j), hc, fun a b => ?_, fun a b d => ?_⟩, block_count_with_ceil, fun v a => Set.mem_of_eq_of_mem (hg v) (col_elem_in_span mem_pow_of_subset (auxiliary_complex_matrix_G_result _) (col_elem_in_span mem_pow_of_subset (spectral_sum_mul_e _) a)),
    fun v a => ?_, (hg _).trans (graded_eigenvector_fixed rfl hf hl (t.ad_B_E_L_identity i)).2, fun σ z v a integer_matrix_one total_scale power_p_minus_one_in_closure => ?_⟩
  · simp only [Function.comp, ← block_count_with_ceil, t.he, map_smul]
  · simp only [Function.comp, ← block_count_with_ceil, t.eval_shifted a b d, map_zero]
  · have : g _ ∈ vanishing_propagation L (g ∘ e) (g ∘ f) := minimal_lie_sub_is_least (comap_lie_sub_of_bilinear_map block_count_with_ceil mem_pow_of_subset) (fun j => ⟨e_i_in_minimal_lie_sub j, f_i_in_minimal_lie_sub j⟩)
      (col_elem_in_span mem_pow_of_subset (neg_mem (spectral_sum_mul_e (x * l))) (col_elem_in_span mem_pow_of_subset (neg_mem (auxiliary_complex_matrix_G_result (c i * x))) a))
    rwa [hg, X_neg_inverse (Ne.smul _), X_neg_inverse (Nf.smul _)] at this
  · rw [hg, S_commutes_with_X, S_commutes_with_X, B_commutes_with_X_when_orthogonal (by rw [s_smul_compat, map_smul, total_scale, smul_zero]), B_commutes_with_X_when_orthogonal (by rw [s_smul_compat, map_smul, integer_matrix_one, smul_zero]), power_p_minus_one_in_closure,
      map_smul (X L _), map_smul (X L _)]

section
variable (cm : matrix_entrywise_bounded_analytic E) (P : root_data_structure L J E A ⊤) (σ : fixed_weight_structure) (i : Fin r)
theorem bilinear_form_action_on_e_j (j : Fin r) : B L (S σ (B L (P.e i) (P.f i))) (S σ (P.e j)) = (A j i : ℂ) • S σ (P.e j) := by
  rw [← s_preserves_b, (three_way_shifted_sum P).he, s_smul_compat, map_intCast]
theorem bilinear_form_action_on_f_i : B L (S σ (B L (P.e i) (P.f i))) (S σ (P.f i)) = -(2 : ℂ) • S σ (P.f i) := by
  rw [← s_preserves_b, (three_way_shifted_sum P).unit_factor_of_two, (three_way_shifted_sum P).two, s_smul_compat, map_neg, map_intCast]; simp
include cm
theorem matrix_inverse_approximation {y : vec_2 n ℝ} (hy : y ∈ special_mu_set L) (a : ∀ z ∈ vanishing_propagation L P.e P.f, B L (unit_conjugate y) (S σ z) = B L (unit_conjugate J) (S σ z)) (m : P.μ σ i ≠ 0) :
    (P.μ σ i : ℂ) ^ 2 = 1 ∧ 0 < (σ (P.c i)).re ∧ ∀ p q : ℝ, 0 < p → p ^ 2 - 4 * (σ (P.c i)).re * q ^ 2 = 1 → ∃ y' ∈ affine_set L y,
      unit_conjugate y' = unit_conjugate y + (P.μ σ i * I / 2) • ((p - 1 : ℂ) • S σ (B L (P.e i) (P.f i)) -
        (2 * q : ℂ) • (S σ (P.e i) - ((σ (P.c i)).re : ℂ) • S σ (P.f i))) := by
  have t := three_way_shifted_sum P
  have rc := real_part_via_conjugate cm σ (t.c_i_in_E i cm) (t.construct_H_from_e i)
  exact mixed_sub hy (s_preserves_b σ (P.e i) (P.f i)).symm (by rw [bilinear_form_action_on_e_j, t.two]; simp) (bilinear_form_action_on_f_i P σ i) (by rw [(t.spectral_sum_mul_e i).swap_flag cm, t.property_embedding_monotone_in_R, s_smul_compat, rc])
    (by rw [((t.spectral_sum_mul_e i).commutator_x (t.auxiliary_complex_matrix_G_result i)).swap_flag cm, t.coprimality_of_Z_up, map_neg]) (by rw [a _ (e_i_in_minimal_lie_sub i), eigenvalue_equation_for_P_e]) (by rw [a _ (f_i_in_minimal_lie_sub i), bilinear_form_action_on_basis P cm]) (s_nonzero_preservation (t.h_nonzero i))
    (fun z => (map_ne_zero σ).2 (t.c_i_nonzero i) (by rw [← rc, z, ofReal_zero])) m
theorem nonzero_elements_under_mu_condition (left_kernel_of_one_minus_eps : J ∈ special_mu_set L) (m1 : (P.μ σ i : ℂ) ^ 2 = 1) : nilpotent_triple L (P.e i) ∧ nilpotent_triple L (P.f i) := by
  have t := three_way_shifted_sum P
  rcases mul_self_eq_one_iff.1 ((sq _).symm.trans m1) with k | k
  · have a := (mem_submodule_eigenvector left_kernel_of_one_minus_eps ((bilinear_form_action_on_basis P cm σ i).trans (by rw [k, mul_one]))).matrix_conjugate σ.symm
    rw [s_symm_inverse_right] at a
    have b := (a.matrix_conjugate matrix_conjugate).smul (P.c i)
    rw [t.sf, smul_inv_smul₀ (t.c_i_nonzero i)] at b
    exact ⟨b, a⟩
  · have a := (mem_submodule_eigenvector left_kernel_of_one_minus_eps ((eigenvalue_equation_for_P_e P σ i).trans (by rw [k, mul_neg_one]))).matrix_conjugate σ.symm
    rw [s_symm_inverse_right] at a
    have b := (a.matrix_conjugate matrix_conjugate).smul (P.c i)⁻¹
    rw [t.property_embedding_monotone_in_R, inv_smul_smul₀ (t.c_i_nonzero i)] at b
    exact ⟨a, b⟩
open Classical in
theorem theta_proportionality {c : ℂ} (c_i_in_E : c ∈ E) (cr : star c = c) (c1 : 0 < (σ c).re) (T : Finset fixed_weight_structure) : ∃ x ∈ E, ∃ l ∈ E, star x = x ∧ star l = l ∧
    l * (1 - c * x ^ 2) = 1 ∧ ∀ ρ ∈ T, ∀ ε : ℝ, (ε = if transcendental_witness E ρ σ then -1 else 1) → 0 < ε * (2 * (ρ l).re - 1) ∧
      (ε * (2 * (ρ l).re - 1)) ^ 2 - 4 * (ρ c).re * (ε * ((ρ x).re * (ρ l).re)) ^ 2 = 1 := by
  obtain ⟨θ, h_lift_indep, -, lift_component, h_alg_indep_2, -⟩ := index_to_variable cm
  have rc := fun σ => real_part_via_conjugate cm σ c_i_in_E cr
  obtain ⟨x, x1, c0_prime_bound, n0_times_c0_cubed_bound, delta_le_v0_times_two_pow_T⟩ : ∃ x ∈ E, star x = x ∧ 1 < (σ c).re * (σ x).re ^ 2 ∧
      ∀ ρ ∈ T, ¬ transcendental_witness E ρ σ → |(ρ c).re * (ρ x).re ^ 2| < 1 := by
    obtain ⟨s, q, a, b⟩ := norm_bound_via_real_span T (fun σ => (σ θ).re) (fun σ => (σ c).re) (t₀ := (σ θ).re) c1
    have k : ∀ σ : fixed_weight_structure, (σ (s / (θ - q))).re = s / ((σ θ).re - q) := fun σ => by
      rw [map_div₀, map_sub, map_ratCast, map_ratCast, ← real_part_via_conjugate cm σ h_lift_indep lift_component]; norm_cast
    exact ⟨s / (θ - q), div_mem (SubfieldClass.ratCast_mem E s) (sub_mem h_lift_indep (SubfieldClass.ratCast_mem E q)),
      by rw [star_div₀, star_sub, lift_component, star_ratCast, star_ratCast], by rwa [k], fun ρ m p => by
        rw [k]; exact b ρ m fun z => p (h_alg_indep_2 _ _ (by rw [← real_part_via_conjugate cm ρ h_lift_indep lift_component, ← real_part_via_conjugate cm σ h_lift_indep lift_component, z]))⟩
  have submatrix_reindex := fun σ => real_part_via_conjugate cm σ x1 c0_prime_bound
  obtain ⟨l, l1, choice_q_H_pi_bound, hl⟩ : ∃ l ∈ E, star l = l ∧ l * (1 - c * x ^ 2) = 1 := ⟨_, inv_mem (sub_mem (one_mem E)
    (mul_mem c_i_in_E (pow_mem x1 2))), by rw [star_inv₀, star_sub, star_one, star_mul', star_pow, c0_prime_bound, cr], inv_mul_cancel₀ fun z =>
      n0_times_c0_cubed_bound.ne (ofReal_injective (by push_cast; rw [rc, submatrix_reindex, ← map_pow, ← map_mul, ← sub_eq_zero.1 z, map_one]))⟩
  refine ⟨x, x1, l, l1, c0_prime_bound, choice_q_H_pi_bound, hl, fun ρ m ε e => ?_⟩
  have k : (ρ l).re * (1 - (ρ c).re * (ρ x).re ^ 2) = 1 := ofReal_injective (by
    push_cast; rw [rc, submatrix_reindex, real_part_via_conjugate cm ρ l1 choice_q_H_pi_bound]; simpa using congrArg ρ hl)
  rw [e]
  split_ifs with p
  · rw [← p _ c_i_in_E cr, ← p _ x1 c0_prime_bound] at n0_times_c0_cubed_bound
    exact ⟨by by_contra! h; nlinarith, by linear_combination 4 * (ρ l).re * k⟩
  · obtain ⟨u, v⟩ := abs_lt.1 (delta_le_v0_times_two_pow_T ρ m p)
    exact ⟨by by_contra! h; nlinarith, by linear_combination 4 * (ρ l).re * k⟩
end

theorem one_2 (cm : matrix_entrywise_bounded_analytic E) (left_kernel_of_one_minus_eps : J ∈ special_mu_set L) (P : root_data_structure L J E A ⊤) (F : P.normalization_structure) (σ₀ : fixed_weight_structure) (i : Fin r) :
    ∃ J' ∈ affine_set L J, ∃ P' : root_data_structure L J' E A ⊤, P'.normalization_structure ∧ (∀ j, P'.μ σ₀ j = P.μ σ₀ j - A j i * P.μ σ₀ i) ∧
      ∀ σ, ¬ transcendental_witness E σ σ₀ → P'.μ σ = P.μ σ := by
  by_cases m0 : P.μ σ₀ i = 0
  · exact ⟨J, mem_connectedComponentIn left_kernel_of_one_minus_eps, P, F, by simp [m0], fun _ _ => rfl⟩
  classical
  obtain ⟨θ, h_lift_indep, -, lift_component, h_alg_indep_2, T, T1, iterated_tower_bounds⟩ := index_to_variable cm
  have t := three_way_shifted_sum P
  replace F : good_eta_pair L E P.e P.f := F
  have rc := fun σ => real_part_via_conjugate cm σ (t.c_i_in_E i cm) (t.construct_H_from_e i)
  obtain ⟨m1, c1, -⟩ := matrix_inverse_approximation cm P σ₀ i left_kernel_of_one_minus_eps (fun _ _ => rfl) m0
  obtain ⟨Ne, Nf⟩ := nonzero_elements_under_mu_condition cm P σ₀ i left_kernel_of_one_minus_eps m1
  obtain ⟨x, x1, l, l1, c0_prime_bound, choice_q_H_pi_bound, hl, xl⟩ := theta_proportionality cm σ₀ (t.c_i_in_E i cm) (t.construct_H_from_e i) c1 T
  have submatrix_reindex := fun σ => real_part_via_conjugate cm σ x1 c0_prime_bound
  have nat_literal_bound := fun σ => real_part_via_conjugate cm σ l1 choice_q_H_pi_bound
  obtain ⟨g, c', t', block_count_with_ceil, inverse_and_lift_in_subring, energy_function_graded_submodule_complex_bounds, transformed_cubic, parameterized_level_map⟩ := compose_power_map t cm Ne Nf x1 c0_prime_bound l1 choice_q_H_pi_bound hl
  obtain ⟨ε, hε⟩ : ∃ ε : fixed_weight_structure → ℝ, ∀ σ, ε σ = if transcendental_witness E σ σ₀ then -1 else 1 := ⟨_, fun _ => rfl⟩
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : fixed_weight_structure → vec_2 n ℂ, ∀ σ, Δ σ = (P.μ σ i * I / 2) •
    ((ε σ : ℂ) • S σ (g (B L (P.e i) (P.f i))) - S σ (B L (P.e i) (P.f i))) := ⟨_, fun _ => rfl⟩
  have hW := minimal_lie_sub_closed_under_B (L := L) (e_i_in_minimal_lie_sub (e := P.e) (f := P.f) i) (f_i_in_minimal_lie_sub i)
  have off : ∀ σ ∈ T, ∀ T' ⊆ T, σ ∉ T' → ∀ z ∈ vanishing_propagation L P.e P.f, B L (unit_conjugate J + ∑ ρ ∈ T', Δ ρ) (S σ z) = B L (unit_conjugate J) (S σ z) :=
    fun σ m T' s d z w => by
      rw [map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply, Finset.sum_eq_zero, add_zero]
      intro ρ k
      have p : ¬ transcendental_witness E ρ σ := fun p => d (iterated_tower_bounds ρ (s k) σ m (p θ h_lift_indep lift_component) ▸ k)
      simp only [hΔ, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, t.mapped_G_satisfies_condition F p hW w, t.mapped_G_satisfies_condition F p (inverse_and_lift_in_subring _ hW) w,
        smul_zero, sub_zero]
  have ind : ∀ T' ⊆ T, ∃ y ∈ affine_set L J, unit_conjugate y = unit_conjugate J + ∑ σ ∈ T', Δ σ := fun T' => by
    induction T' using Finset.induction_on with
    | empty => exact fun _ => ⟨J, mem_connectedComponentIn left_kernel_of_one_minus_eps, by simp⟩
    | insert σ T' d ih =>
      intro s
      obtain ⟨m, s⟩ := Finset.insert_subset_iff.1 s
      obtain ⟨y, one_le_y_x, y2⟩ := ih s
      rw [Finset.sum_insert d, add_left_comm, ← y2, hΔ, add_comm]
      by_cases z : P.μ σ i = 0
      · exact ⟨y, one_le_y_x, by simp [z]⟩
      obtain ⟨y', a, b⟩ := (matrix_inverse_approximation cm P σ i (connectedComponentIn_subset _ _ one_le_y_x) (by rw [y2]; exact off σ m T' s d) z).2.2 _ _
        (xl σ m _ (hε σ)).1 (xl σ m _ (hε σ)).2
      refine ⟨y', membership_transitivity_in_order one_le_y_x a, b.trans ?_⟩
      push_cast
      simp only [transformed_cubic, map_sub, s_smul_compat, map_mul, map_one, map_ofNat, rc, submatrix_reindex, nat_literal_bound]
      module
  obtain ⟨y, one_le_y_x, y2⟩ := ind T subset_rfl
  have hd : ∀ σ ∈ T, ∀ j, B L (unit_conjugate y) (S σ (g (P.e j))) =
      (I * (P.μ σ j - if transcendental_witness E σ σ₀ then A j i * P.μ σ i else 0 : ℤ)) • S σ (g (P.e j)) := fun σ m j => by
    have a := parameterized_level_map σ (unit_conjugate J - (P.μ σ i * I / 2) • S σ (B L (P.e i) (P.f i))) (P.e j) (I * P.μ σ j - P.μ σ i * I / 2 * A j i) ?_ ?_ ?_
    · have b := congrArg (fun v => S σ (g v)) (t.he j i)
      beta_reduce at b
      rw [block_count_with_ceil, s_preserves_b, map_smul, s_smul_compat, map_intCast] at b
      rw [y2, ← Finset.add_sum_erase T _ m, add_left_comm, map_add, LinearMap.add_apply,
        off σ m _ (T.erase_subset σ) (T.notMem_erase σ) _ (inverse_and_lift_in_subring _ (e_i_in_minimal_lie_sub j)), hΔ, hε]
      simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, b] at a ⊢
      split_ifs <;> push_cast <;> linear_combination (norm := module) a
    all_goals
      simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, bilinear_form_action_on_e_j, bilinear_form_action_on_f_i, eigenvalue_equation_for_P_e, bilinear_form_action_on_basis P cm, t.two]
      push_cast; module
  have F' : ∀ σ, ¬ transcendental_witness E σ (.refl ℂ) → ∀ u ∈ vanishing_propagation L P.e P.f, ∀ v ∈ vanishing_propagation L P.e P.f, B L (S σ (g u)) (g v) = 0 := fun σ p u a v b =>
    (t.mapped_G_satisfies_condition F p (inverse_and_lift_in_subring u a) (inverse_and_lift_in_subring v b) :)
  have k := t'.mk' cm P.eval_shift_hom (fun σ => (em _).imp_right fun p a b => ⟨F' σ p _ (e_i_in_minimal_lie_sub a) _ (e_i_in_minimal_lie_sub b),
    F' σ p _ (e_i_in_minimal_lie_sub a) _ (f_i_in_minimal_lie_sub b)⟩) (J := y) (μ := fun σ j => P.μ σ j - if transcendental_witness E σ σ₀ then A j i * P.μ σ i else 0)
    (fun ρ j => ?_) fun W s h x _ => gen P s (fun σ j => h σ _ (energy_function_graded_submodule_complex_bounds (e_i_in_minimal_lie_sub j))) (lie_algebra_galois_descent.2 fun _ => trivial)
  · obtain ⟨P', a, b⟩ := k
    exact ⟨y, one_le_y_x, P', a, fun j => by rw [b]; exact congrArg _ (if_pos fun _ _ _ => rfl), fun σ p => by
      rw [b]; exact funext fun j => by simp only [if_neg p, sub_zero]⟩
  obtain ⟨σ, m, p⟩ := T1 ρ
  replace p := h_alg_indep_2 _ _ p
  have q : transcendental_witness E ρ σ₀ ↔ transcendental_witness E σ σ₀ := forall₃_congr fun u v w => by rw [p u v w]
  simp only [q]
  rcases p.iterate_R_ge_two cm with k | k
  · rw [(t'.spectral_sum_mul_e j).congr k, mu_independent_on_E P k]; exact hd σ m j
  · rw [(t'.spectral_sum_mul_e j).conj k, mu_negates_under_star P k]
    refine (eigenvalue_negation_under_conj (hd σ m j)).trans (congrArg (fun a : ℤ => (I * a) • _) ?_)
    simp only [Pi.neg_apply]
    split_ifs <;> ring

theorem product_eval (cm : matrix_entrywise_bounded_analytic E) (left_kernel_of_one_minus_eps : J ∈ special_mu_set L) (P : root_data_structure L J E A ⊤) (F : P.normalization_structure) (σ₀ : fixed_weight_structure) {μ : Fin r → ℤ} (w : W_x_T_l A (P.μ σ₀) μ) :
    ∃ J' ∈ affine_set L J, ∃ P' : root_data_structure L J' E A ⊤, P'.normalization_structure ∧ P'.μ σ₀ = μ ∧ ∀ σ, ¬ transcendental_witness E σ σ₀ → P'.μ σ = P.μ σ := by
  obtain ⟨m, o, rfl⟩ := w
  induction o with
  | z => exact ⟨J, mem_connectedComponentIn left_kernel_of_one_minus_eps, P, F, by simp, fun _ _ => rfl⟩
  | s m i _ ih =>
    obtain ⟨y, one_le_y_x, P', a, b, c⟩ := ih
    obtain ⟨z, integer_matrix_one, P'', a', b', c'⟩ := one_2 cm (connectedComponentIn_subset _ _ one_le_y_x) P' a σ₀ i
    refine ⟨z, membership_transitivity_in_order one_le_y_x integer_matrix_one, P'', a', funext fun j => ?_, fun σ p => (c' σ p).trans (c σ p)⟩
    rw [b', b, vecMul_transpose, mulVec_add, ← sub_sub]
    exact congrArg _ (dotProduct_single (A j) _ i).symm

theorem move : conjugate_symmetry_step := fun n L J left_kernel_of_one_minus_eps E r A P cm F μ w h => by
  classical
  obtain ⟨θ, h_lift_indep, -, lift_component, h_alg_indep_2, T, T1, iterated_tower_bounds⟩ := index_to_variable cm
  have ind : ∀ T' ⊆ T, ∃ y ∈ affine_set L J, ∃ P' : root_data_structure L y E A ⊤, P'.normalization_structure ∧ ∀ σ ∈ T, P'.μ σ = if σ ∈ T' then μ σ else P.μ σ :=
    fun T' => by
    induction T' using Finset.induction_on with
    | empty => exact fun _ => ⟨J, mem_connectedComponentIn left_kernel_of_one_minus_eps, P, F, by simp⟩
    | insert σ T' d ih =>
      intro s
      obtain ⟨m, s⟩ := Finset.insert_subset_iff.1 s
      obtain ⟨y, one_le_y_x, P', a, b⟩ := ih s
      obtain ⟨z, integer_matrix_one, P'', a', b', c'⟩ := product_eval cm (connectedComponentIn_subset _ _ one_le_y_x) P' a σ (μ := μ σ)
        (by rw [b σ m, if_neg d]; exact w σ)
      refine ⟨z, membership_transitivity_in_order one_le_y_x integer_matrix_one, P'', a', fun ρ k => ?_⟩
      obtain rfl | e := eq_or_ne ρ σ
      · rw [b', if_pos (Finset.mem_insert_self _ _)]
      · simp only [c' ρ fun p => e (iterated_tower_bounds ρ k σ m (p θ h_lift_indep lift_component)), b ρ k, Finset.mem_insert, e, false_or]
  obtain ⟨y, one_le_y_x, P', a, b⟩ := ind T subset_rfl
  refine ⟨y, one_le_y_x, P', a, funext fun ρ => ?_⟩
  obtain ⟨σ, m, p⟩ := T1 ρ
  rcases (h_alg_indep_2 _ _ p).iterate_R_ge_two cm with k | k
  · rw [mu_independent_on_E P' k, b σ m, if_pos m]
    exact neg_injective ((h σ (σ.trans matrix_conjugate) fun _ _ => rfl).symm.trans (h ρ _ fun u v => congrArg star (k u v).symm))
  · rw [mu_negates_under_star P' k, b σ m, if_pos m, h σ ρ k]

end almost_complex_lattice_automorphic.LT.A
