import Proofs.bilinear_form_preservation_2

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.LT.A
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.Lie Complex
variable {n r : ℕ} {L : structure_alt_jac n} {E : IntermediateField ℚ ℂ} {A : Matrix (Fin r) (Fin r) ℤ} {J : vec_2 n ℝ}

theorem existence_of_polarization {e f : Fin r → vec_2 n ℂ} {c : Fin r → ℂ} (t : principal_element_conditions L E A e f c) (cm : matrix_entrywise_bounded_analytic E) (eval_shift_hom : finite_type_cartan_matrix A ∧ 0 < r) (F : good_eta_pair L E e f) {J : vec_2 n ℝ} {μ : fixed_weight_structure → Fin r → ℤ}
    (h : ∀ σ i, B L (unit_conjugate J) (S σ (e i)) = (I * μ σ i) • S σ (e i))
    (g : ∀ W, Lie.Sub L W → (∀ σ, ∀ x ∈ vanishing_propagation L e f, S σ x ∈ W) → ⊤ ≤ W) : ∃ P : root_data_structure L J E A ⊤, P.normalization_structure ∧ P.μ = μ ∧ P.e = e ∧ P.f = f := by
  have top_level_sigma_equals_base : ∀ x, x ∈ cons_bit (⊤ : nat_le_mul_class n) := fun x => lie_algebra_galois_descent.2 fun _ => trivial
  refine ⟨⟨e, f, c, μ, eval_shift_hom, fun i => ⟨t.e0 i, fun k => ⟨t.spectral_sum_mul_e i k, t.auxiliary_complex_matrix_G_result i k⟩, t.property_embedding_monotone_in_R i⟩, fun i j =>
    ⟨(t.he i j).trans (Int.cast_smul_eq_zsmul ℂ _ _), t.eval_shifted i j⟩, h, fun σ i j => ?_, ⟨⟨fun _ _ _ _ => top_level_sigma_equals_base _, fun _ _ => top_level_sigma_equals_base _⟩,
    fun W w => le_top.trans (g W w.1 fun σ x a => symmetry_maps_minimal_into_sub w.1 (fun i => ⟨w.2 σ i, by
      rw [t.bounded_moment_condition]; exact W.smul_mem _ (w.2 _ i)⟩) a)⟩, fun W w_of_EE_identity w_of_WEx_identity σ i j => (F σ).elim
    (fun p => minimal_lie_sub_is_least w_of_EE_identity w_of_WEx_identity (minimal_lie_sub_closed_under_B (t.S_sigma_preserves_span_e_f cm p (e_i_in_minimal_lie_sub i)) (e_i_in_minimal_lie_sub j))) fun p => Set.mem_of_eq_of_mem (p i j).1 W.zero_mem⟩, F, rfl, rfl, rfl⟩
  show B L (S σ (B L (e i) (f i))) (B L (e j) (f j)) = 0
  by_cases p : transcendental_witness E σ (.refl ℂ)
  · rcases transcendental_witness.iterate_R_ge_two cm p.symm with k | k
    · rw [((t.spectral_sum_mul_e i).commutator_x (t.auxiliary_complex_matrix_G_result i)).congr k]; exact t.h_lift_zmod i j
    · rw [((t.spectral_sum_mul_e i).commutator_x (t.auxiliary_complex_matrix_G_result i)).conj k, show S matrix_conjugate (S (.refl ℂ) (B L (e i) (f i))) = _ from t.coprimality_of_Z_up i, map_neg, LinearMap.neg_apply, t.h_lift_zmod, neg_zero]
  · exact t.mapped_G_satisfies_condition F p (minimal_lie_sub_closed_under_B (e_i_in_minimal_lie_sub i) (f_i_in_minimal_lie_sub i)) (minimal_lie_sub_closed_under_B (e_i_in_minimal_lie_sub j) (f_i_in_minimal_lie_sub j))
theorem conjugation_preserves_structure {e f : Fin r → vec_2 n ℂ} {c : Fin r → ℂ} (t : principal_element_conditions L E A e f c) (cm : matrix_entrywise_bounded_analytic E) {i : Fin r} (Ne : nilpotent_triple L (e i))
    (Nf : nilpotent_triple L (f i)) {x l : ℂ} (x1 : x ∈ E) (c0_prime_bound : star x = x) (l1 : l ∈ E) (choice_q_H_pi_bound : star l = l) (hl : l * (1 - c i * x ^ 2) = 1) :
    ∃ (g : vec_2 n ℂ →ₗ[ℂ] vec_2 n ℂ) (c' : Fin r → ℂ), (∀ v, g v = X L ((c i * x) • f i) (X L ((x * l) • e i) v)) ∧
      principal_element_conditions L E A (g ∘ e) (g ∘ f) c' ∧ (∀ u v, g (B L u v) = B L (g u) (g v)) ∧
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
  refine ⟨g, c', hg, ⟨t.two, fun j z => t.e0 j (inj _ _ (Ne.smul _) (inj _ _ (Nf.smul _) ((hg _).symm.trans z))), fun j => h_nat_sum_eq _ (t.spectral_sum_mul_e j),
    fun j => h_nat_sum_eq _ (t.auxiliary_complex_matrix_G_result j), hc, fun a b => ?_, fun a b d => ?_⟩, block_count_with_ceil, fun v a => Set.mem_of_eq_of_mem (hg v) (col_elem_in_span mem_pow_of_subset (auxiliary_complex_matrix_G_result _) (col_elem_in_span mem_pow_of_subset (spectral_sum_mul_e _) a)),
    fun v a => ?_, (hg _).trans (graded_eigenvector_fixed rfl hf hl (t.ad_B_E_L_identity i)).2, fun σ z v a integer_matrix_one total_scale power_p_minus_one_in_closure => ?_⟩
  · simp only [Function.comp, ← block_count_with_ceil, t.he, map_smul]
  · simp only [Function.comp, ← block_count_with_ceil, t.eval_shifted a b d, map_zero]
  · have : g _ ∈ vanishing_propagation L (g ∘ e) (g ∘ f) := minimal_lie_sub_is_least (comap_lie_sub_of_bilinear_map block_count_with_ceil mem_pow_of_subset) (fun j => ⟨e_i_in_minimal_lie_sub j, f_i_in_minimal_lie_sub j⟩)
      (col_elem_in_span mem_pow_of_subset (neg_mem (spectral_sum_mul_e (x * l))) (col_elem_in_span mem_pow_of_subset (neg_mem (auxiliary_complex_matrix_G_result (c i * x))) a))
    rwa [hg, X_neg_inverse (Ne.smul _), X_neg_inverse (Nf.smul _)] at this
  · rw [hg, S_commutes_with_X, S_commutes_with_X, B_commutes_with_X_when_orthogonal (by rw [s_smul_compat, map_smul, total_scale, smul_zero]), B_commutes_with_X_when_orthogonal (by rw [s_smul_compat, map_smul, integer_matrix_one, smul_zero]), power_p_minus_one_in_closure,
      map_smul (X L _), map_smul (X L _)]
open Classical in
theorem existence_of_invertible_element (cm : matrix_entrywise_bounded_analytic E) (σ : fixed_weight_structure) {c x : ℂ} (c_i_in_E : c ∈ E) (cr : star c = c) (x1 : x ∈ E) (c0_prime_bound : star x = x) (n0_times_c0_cubed_bound : 1 < (σ c).re * (σ x).re ^ 2)
    (delta_le_v0_times_two_pow_T : ∀ ρ, ¬ transcendental_witness E ρ σ → |(ρ c).re * (ρ x).re ^ 2| < 1) (T : Finset fixed_weight_structure) : ∃ l ∈ E, star l = l ∧
    l * (1 - c * x ^ 2) = 1 ∧ ∀ ρ ∈ T, ∀ ε : ℝ, (ε = if transcendental_witness E ρ σ then -1 else 1) → 0 < ε * (2 * (ρ l).re - 1) ∧
      (ε * (2 * (ρ l).re - 1)) ^ 2 - 4 * (ρ c).re * (ε * ((ρ x).re * (ρ l).re)) ^ 2 = 1 := by
  have rc := fun σ => real_part_via_conjugate cm σ c_i_in_E cr
  have submatrix_reindex := fun σ => real_part_via_conjugate cm σ x1 c0_prime_bound
  obtain ⟨l, l1, choice_q_H_pi_bound, hl⟩ : ∃ l ∈ E, star l = l ∧ l * (1 - c * x ^ 2) = 1 := ⟨_, inv_mem (sub_mem (one_mem E)
    (mul_mem c_i_in_E (pow_mem x1 2))), by rw [star_inv₀, star_sub, star_one, star_mul', star_pow, c0_prime_bound, cr], inv_mul_cancel₀ fun z =>
      n0_times_c0_cubed_bound.ne (ofReal_injective (by push_cast; rw [rc, submatrix_reindex, ← map_pow, ← map_mul, ← sub_eq_zero.1 z, map_one]))⟩
  refine ⟨l, l1, choice_q_H_pi_bound, hl, fun ρ _ ε e => ?_⟩
  have k : (ρ l).re * (1 - (ρ c).re * (ρ x).re ^ 2) = 1 := ofReal_injective (by
    push_cast; rw [rc, submatrix_reindex, real_part_via_conjugate cm ρ l1 choice_q_H_pi_bound]; simpa using congrArg ρ hl)
  rw [e]
  split_ifs with p
  · rw [← p _ c_i_in_E cr, ← p _ x1 c0_prime_bound] at n0_times_c0_cubed_bound
    exact ⟨by by_contra! h; nlinarith, by linear_combination 4 * (ρ l).re * k⟩
  · obtain ⟨u, v⟩ := abs_lt.1 (delta_le_v0_times_two_pow_T ρ p)
    exact ⟨by by_contra! h; nlinarith, by linear_combination 4 * (ρ l).re * k⟩
theorem weight_modification_step (cm : matrix_entrywise_bounded_analytic E) (left_kernel_of_one_minus_eps : J ∈ special_mu_set L) (P : root_data_structure L J E A ⊤) (F : P.normalization_structure) (σ₀ : fixed_weight_structure) (i : Fin r) {x : ℂ} (x1 : x ∈ E)
    (c0_prime_bound : star x = x) (n0_times_c0_cubed_bound : 0 < (σ₀ (P.c i)).re → 1 < (σ₀ (P.c i)).re * (σ₀ x).re ^ 2)
    (delta_le_v0_times_two_pow_T : ∀ ρ, ¬ transcendental_witness E ρ σ₀ → |(ρ (P.c i)).re * (ρ x).re ^ 2| < 1) {Q Q' : vec_2 n ℂ → Prop} (q0 : ∀ j, Q (P.e j) ∧ Q (P.f j))
    (q_bracket_bound : ∀ v, Q v → Q' v ∧ Q' (X L ((P.c i * x) • P.f i) (X L ((x * (1 - P.c i * x ^ 2)⁻¹) • P.e i) v))) :
    ∃ J' ∈ affine_set L J, ∃ P' : root_data_structure L J' E A ⊤, P'.normalization_structure ∧ (∀ j, Q' (P'.e j) ∧ Q' (P'.f j)) ∧ (∀ j, P'.μ σ₀ j = P.μ σ₀ j - A j i * P.μ σ₀ i) ∧
      ∀ σ, ¬ transcendental_witness E σ σ₀ → P'.μ σ = P.μ σ := by
  by_cases m0 : P.μ σ₀ i = 0
  · exact ⟨J, mem_connectedComponentIn left_kernel_of_one_minus_eps, P, F, fun j => ⟨(q_bracket_bound _ (q0 j).1).1, (q_bracket_bound _ (q0 j).2).1⟩, by simp [m0], fun _ _ => rfl⟩
  classical
  obtain ⟨θ, h_lift_indep, -, lift_component, h_alg_indep_2, T, T1, iterated_tower_bounds⟩ := index_to_variable cm
  have t := three_way_shifted_sum P
  replace F : good_eta_pair L E P.e P.f := F
  have rc := fun σ => real_part_via_conjugate cm σ (t.c_i_in_E i cm) (t.construct_H_from_e i)
  obtain ⟨m1, c1, -⟩ := matrix_inverse_approximation cm P σ₀ i left_kernel_of_one_minus_eps (fun _ _ => rfl) m0
  obtain ⟨Ne, Nf⟩ := nonzero_elements_under_mu_condition cm P σ₀ i left_kernel_of_one_minus_eps m1
  obtain ⟨l, l1, choice_q_H_pi_bound, hl, xl⟩ := existence_of_invertible_element cm σ₀ (t.c_i_in_E i cm) (t.construct_H_from_e i) x1 c0_prime_bound (n0_times_c0_cubed_bound c1) delta_le_v0_times_two_pow_T T
  rw [← eq_inv_of_mul_eq_one_left hl] at q_bracket_bound
  have submatrix_reindex := fun σ => real_part_via_conjugate cm σ x1 c0_prime_bound
  have nat_literal_bound := fun σ => real_part_via_conjugate cm σ l1 choice_q_H_pi_bound
  obtain ⟨g, c', hg, t', block_count_with_ceil, inverse_and_lift_in_subring, energy_function_graded_submodule_complex_bounds, transformed_cubic, parameterized_level_map⟩ := conjugation_preserves_structure t cm Ne Nf x1 c0_prime_bound l1 choice_q_H_pi_bound hl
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
  have k := existence_of_polarization t' cm P.eval_shift_hom (fun σ => (em _).imp_right fun p a b => ⟨F' σ p _ (e_i_in_minimal_lie_sub a) _ (e_i_in_minimal_lie_sub b),
    F' σ p _ (e_i_in_minimal_lie_sub a) _ (f_i_in_minimal_lie_sub b)⟩) (J := y) (μ := fun σ j => P.μ σ j - if transcendental_witness E σ σ₀ then A j i * P.μ σ i else 0)
    (fun ρ j => ?_) fun W s h x _ => gen P s (fun σ j => h σ _ (energy_function_graded_submodule_complex_bounds (e_i_in_minimal_lie_sub j))) (lie_algebra_galois_descent.2 fun _ => trivial)
  · obtain ⟨P', a, b, e1, e2⟩ := k
    exact ⟨y, one_le_y_x, P', a, fun j => by rw [e1, e2, Function.comp, Function.comp, hg, hg]; exact ⟨(q_bracket_bound _ (q0 j).1).2, (q_bracket_bound _ (q0 j).2).2⟩, fun j => by rw [b]; exact congrArg _ (if_pos fun _ _ _ => rfl), fun σ p => by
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
end almost_complex_lattice_automorphic.LT.A
