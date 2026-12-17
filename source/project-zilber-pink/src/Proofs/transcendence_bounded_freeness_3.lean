import Proofs.finite_basis_decomposition

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.Q
open Matrix hiding inv_zpow
open almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.K Filter
open MvPolynomial hiding funext
open frobenius_lift_framework (rule_entry Eqv map_int_to_rat complex_structure_matrix trace_JAJA integrated)
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (symplectic_family_condition)
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p d M k κ j : ℕ} {α β : sq_matrix D.n ℚ} {f : vec_2 D.n ℝ → ℂ} {x : vec_2 D.n ℝ}

theorem main_result_Q (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (sl : transfer_structure_congruence.SL) (witt_trunc_lift : transcendence_flatness_framework.monic_polynomial_separation) (main_bounded_result : approximate_eigenvector_condition) : function_space_approximation_property := by
  intro D C p v k M w m h3
  have b := (C.base M m h3).1
  obtain ⟨k', kappa_injective, w'⟩ := b.full
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 v.hp.1.ne_zero
  have sc : ∀ κ f, D.symplectic_change_of_basis M (k * κ) f → ∀ᶠ j : ℕ in atTop, complex_structure_matrix C v M κ ((p : ℂ) ^ j • f) := fun κ f a =>
    (bounded_on v cn sl witt_trunc_lift w m a).mono fun j h => (bound_characterization_via_valuation v (coordinate_projection_preserves_bound w) h3).2 ⟨⟨(symplectic_family_condition D).smul_mem a.1 _, fun γ c y q => by
      simp only [Pi.smul_apply, a.2 γ c y q, smul_eq_mul]; ring⟩, fun y q => by
        rw [Pi.smul_apply, smul_eq_mul, map_mul, map_pow, v.hp.2, inv_pow, inv_mul_le_iff₀
          (pow_pos (Nat.cast_pos.2 v.hp.1.pos) j)]
        exact h y q⟩
  refine ⟨fun κ f => ⟨fun a => ((bound_characterization_via_valuation v (coordinate_projection_preserves_bound w) h3).1 a).1, fun a => (sc κ f a).exists.elim fun j h =>
    ⟨_, pow_ne_zero j p0, h⟩⟩, fun y q => ?_, fun S c y q n => ?_, fun u κ f i hu a => ⟨fun y c => (hu _).2 ?_,
      fun y₀ q n => ?_⟩⟩
  · obtain ⟨i, e⟩ := Function.ne_iff.1 (b.model.ne y q)
    obtain ⟨j, h⟩ := (eventually_all.2 fun a => sc k' _ ((congrArg (D.symplectic_change_of_basis M · _) (by
      rw [← Nat.mul_succ, Nat.succ_pred_eq_of_pos w.1, mul_comm])).mp
        (bounded_fn_mul (power_of_bounded_function_q_submodule_and_formal_series (coordinate_projection_preserves_bound ⟨kappa_injective, w'⟩ i) k.pred) (coordinate_projection_preserves_bound ⟨kappa_injective, w'⟩ a)))).exists
    exact ⟨k', fun x => p ^ j * C.θ M x i ^ k.pred, mul_ne_zero (pow_ne_zero j p0) (pow_ne_zero _ e), fun a =>
      (congrArg _ (funext fun x => (mul_assoc _ _ _).symm)).mp (h a)⟩
  · obtain ⟨T, t, rfl⟩ := (main_bounded_result D M _ _ _ m h3 b S).2 c
    obtain ⟨f, a, e⟩ : ∃ f ∈ T, f y ≠ 0 := by
      by_contra! z
      exact n ⟨q, z⟩
    obtain ⟨i, P, h, -, rfl⟩ := t a
    obtain ⟨j, h⟩ := (sc (k' * i) _ (mul_comm _ k ▸ power_of_bounded_function_q_submodule_and_formal_series ((w' i _).2 ⟨P, h, fun _ _ => rfl⟩) k)).exists
    exact ⟨_, _, h, mul_ne_zero (pow_ne_zero j p0) (pow_ne_zero _ e), fun x z =>
      mul_eq_zero_of_right _ ((congrArg (· ^ k) (z.2 _ a)).trans (zero_pow w.1.ne'))⟩
  · have z := v.ν.pos c.2.1
    obtain ⟨-, l, e⟩ := sup_valuation_norm_pos (C := C) v c.1
    rw [map_div₀, map_pow, div_le_one (pow_pos z κ)]
    exact (a.2.1 y c.1).trans (pow_le_pow_left₀ (sup_valuation_norm_pos v c.1).1.le (e.trans_le ((div_le_one z).1
      ((map_div₀ v.ν _ _).symm.trans_le ((hu _).1 (c.2.2.1 l))))) κ)
  have t := bound_monotone_in_modulus (coordinate_projection_preserves_bound w i) h3
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero kappa_injective.ne'
  obtain ⟨P, p1, p2⟩ := (w' (k * κ) _).1 ((congrArg (D.symplectic_change_of_basis M · _) (by rw [Nat.succ_eq_add_one]; ring)).mp
    (bounded_fn_mul ((bound_characterization_via_valuation v (coordinate_projection_preserves_bound w) h3).1 a).1 (power_of_bounded_function_q_submodule_and_formal_series t (κ * l))))
  obtain ⟨Q, q_bracket_bound, pm_identity⟩ := (w' (k * κ) _).1 ((congrArg (D.symplectic_change_of_basis M · _) (by rw [Nat.succ_eq_add_one]; ring)).mp
    (power_of_bounded_function_q_submodule_and_formal_series t (κ + κ * l)))
  exact ⟨_, P, Q, p1, q_bracket_bound, (pm_identity y₀ q).symm.trans_ne (pow_ne_zero _ n), fun y c z => by
    rw [← p2 y c, ← pm_identity y c]
    simp only [pow_add]
    rw [← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ z)]⟩

theorem corollary_Q (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (sl : transfer_structure_congruence.SL) : main_implication_chain_field_extension_approximation_2 := fun fiber_norm_scaling cs D C _ _ => ⟨1, one_pos, fun p _ e _ _ j => by
  generalize e.v = v
  obtain ⟨k, w⟩ := (C.base 3 three_pos dvd_rfl).1.full
  obtain ⟨T, t⟩ := (cs D (p ^ j) 3 three_pos).1
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 v.hp.1.one_lt
  obtain ⟨a, h⟩ := ((eventually_all_finset T).2 fun β _ => (eventually_imp_distrib_left (p := multiplier_structure D D (p ^ j) β)).2 fun b =>
    eventually_all.2 fun i => (show ∀ᶠ a : ℕ in atTop, ∀ y ∈ D.X, v.ν (e_is_idempotent k β (C.θ 3 · i) y) ≤ p ^ a * trace_JAJA C v y by
      obtain ⟨M, m, s⟩ := (sl D _ (scaled_hom_implies_lattice_hom b)).1 3 three_pos
      obtain ⟨c, c0, h⟩ := ((fiber_norm_scaling D C p v k (M * 3) w (by omega) (dvd_mul_left _ _)).1 1 (e_is_idempotent k β (C.θ 3 · i))).2
        (by rw [mul_one]; exact bound_monotone_in_modulus (s k _ (coordinate_projection_preserves_bound w i)) (dvd_mul_right _ _))
      refine ((tendsto_pow_atTop_atTop_of_one_lt p1).eventually_ge_atTop (v.ν c)⁻¹).mono fun a q y z => le_trans ?_
        (mul_le_mul_of_nonneg_right q (sup_valuation_norm_pos v z).1.le)
      rw [le_inv_mul_iff₀ (v.ν.pos c0), ← map_mul, ← pow_one (trace_JAJA C v y)]
      exact h.2.1 y z)).exists
  have u : ∀ α, multiplier_structure D D (p ^ j) α → ∀ y ∈ D.X, trace_JAJA C v (transpose_2 α y) ≤ p ^ a * trace_JAJA C v y * v.ν (D.twisted_determinant (le_pow_base_bound α) y) ^ k := fun α b y z => by
    obtain ⟨β, c, γ, g, e⟩ := t α b
    have b' : multiplier_structure D D (p ^ j) β := by
      have := mul_integral_extension_automorphism_3 (unit_for (inv_mem g)) b
      rwa [e, ← mul_assoc, show int_vec_to_rat γ⁻¹ * int_vec_to_rat γ = 1 from (L.gl_int_to_matrix_R_inv γ).2, one_mul, one_mul] at this
    obtain ⟨-, i, q⟩ := sup_valuation_norm_pos (C := C) v (x := transpose_2 α y) (b.2.1.2 y z)
    have := h β c b' i y z
    rwa [← twist_valuation_invariance cn (coordinate_projection_preserves_bound w i) g b' z, ← e, e_is_idempotent, map_div₀, map_pow, div_le_iff₀ (pow_pos (v.ν.pos (nonvanishing_and_multiplicativity cn b z).1) k),
      ← q] at this
  refine ⟨a + a, k, coordinate_projection_preserves_bound w, fun α b y z y' z' => ?_⟩
  have double_submodule_via_product := u _ (inv_integral_extension_automorphism b) (transpose_2 α y') (b.2.1.2 y' z')
  have c := congrArg (v.ν · ^ k) ((nonvanishing_and_multiplicativity cn b z').2 α⁻¹)
  simp only [left_inv_2 b, one_integral_extension_automorphism, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.unit_element_one cn z', map_one, one_pow, map_mul, mul_pow] at c
  rw [← hom_composition_action, left_inv_2 b, hom_identity_action] at double_submodule_via_product
  have n1 := (sup_valuation_norm_pos (C := C) v z).1
  have shift_two := (sup_valuation_norm_pos (C := C) v z').1
  refine (mul_le_mul (u α b y z) (mul_le_mul_of_nonneg_left double_submodule_via_product (by positivity)) (by positivity) (by positivity)).trans_eq ?_
  linear_combination (-(p : ℝ) ^ (a + a) * (trace_JAJA C v (transpose_2 α y') * (v.ν (D.twisted_determinant (le_pow_base_bound α) y) ^ k * trace_JAJA C v y))) * c⟩

theorem scaled_hom_integer_matrix_exists (hp : p.Prime) (h : multiplier_structure D D (p ^ j) α) {q} : norm_bounded_by_p_adic_valuation_galois_2 q 1 (semiconj_map p α) := by
  simpa only [Nat.cast_pow, norm_pow, p_is_nonunit hp, one_pow, inv_one] using det_is_unit_in_completion (q := q) h
theorem has_sum_mul_pair (hp : p.Prime) {γ δ : gl_int D.n} {k : sq_matrix D.n (contraction_like_map p)} (h : α ∈ lattice_reindexing_linear_maps D j M k) (g : γ ∈ D.tag_of M) (g' : δ ∈ D.tag_of M) :
    int_vec_to_rat γ * α * int_vec_to_rat δ ∈ lattice_reindexing_linear_maps D j M k :=
  ⟨by simpa only [one_mul, mul_one] using mul_integral_extension_automorphism_3 (mul_integral_extension_automorphism_3 (unit_for g) h.1) (unit_for g'), equiv_iff_valuation.2 fun q => by
    simpa only [one_mul, mul_one, map_preserves_multiplication_p_adic_valuation_galois_2] using ((equiv_iff_valuation.1 (embed_det_is_unit g hp) q).sandwich_mul_distrib (equiv_iff_valuation.1 h.2 q) (norm_nonneg _) (base_element_satisfies_condition γ)
      ((equiv_iff_valuation.1 h.2 q).symm.integral_of_close_and_integral (nat_le_pow_T q M) (scaled_hom_integer_matrix_exists hp h.1))).sandwich_mul_distrib (equiv_iff_valuation.1 (embed_det_is_unit g' hp) q) (norm_nonneg _)
        ((base_element_satisfies_condition γ).hasDeriv_mul_eventuallyEq (scaled_hom_integer_matrix_exists hp h.1)) rho_identity_quotient_lift_trivial⟩

theorem prod_card_bound (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (sl : transfer_structure_congruence.SL) (ho : good_tuple_structure_polynomial_representation_and_determinant_solvers.automorphic_function_algebra) : direct_sum_construction := by
  rintro D C p _ v j a M κ f u ⟨m, h3, cp⟩ ⟨k, w, hb⟩ F ⟨α, hα⟩
  classical
  obtain ⟨T, t1, t2, sum_bounded_by_next_growth⟩ := (finite_basis_unique_decomposition_holds D 1 M m).2 p j u cp
  obtain ⟨f1, f2⟩ := (bound_characterization_via_valuation v w h3).1 F
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 v.hp.1.one_lt
  have p0 : (0 : ℝ) < p := one_pos.trans p1
  have y0_in_domain_X : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have p_is_nonunit := fun x q => (sup_valuation_norm_pos (C := C) v (x := x) q).1
  have max_bound_bounded_arithmetic_instances_3_2 : ∀ β ∈ lattice_reindexing_linear_maps D j M u, ∀ y ∈ D.X, transpose_2 β y ∈ D.X := fun β b => b.1.2.1.2
  obtain ⟨R, hR⟩ : ∃ R : sq_matrix D.n ℚ → vec_2 D.n ℝ → ℝ, ∀ β y, R β y = trace_JAJA C v (transpose_2 β y) / (v.ν (D.twisted_determinant (le_pow_base_bound β) y) ^ k * trace_JAJA C v y) :=
    ⟨_, fun _ _ => rfl⟩
  have dp : ∀ β ∈ lattice_reindexing_linear_maps D j M u, ∀ y ∈ D.X, 0 < v.ν (D.twisted_determinant (le_pow_base_bound β) y) ^ k * trace_JAJA C v y := fun β b y q =>
    mul_pos (pow_pos (v.ν.pos (nonvanishing_and_multiplicativity cn b.1 q).1) k) (p_is_nonunit y q)
  have sc : ∀ β ∈ lattice_reindexing_linear_maps D j M u, ∃ c : ℂ, ∀ y ∈ D.X, v.ν c * R β y ≤ 1 ∧ 1 ≤ p ^ (a + 1) * (v.ν c * R β y) := fun β b => by
    have o : ∀ y ∈ D.X, ∀ y' ∈ D.X, R β y ≤ p ^ a * R β y' := fun y q y' q' => by
      rw [hR, hR, ← mul_div_assoc, div_le_div_iff₀ (dp β b y q) (dp β b y' q'), mul_assoc ((p : ℝ) ^ a)]
      exact hb β b.1 y q y' q'
    have u := fun y q => le_csSup ⟨_, Set.forall_mem_image.2 fun y q => o y q _ y0_in_domain_X⟩ (Set.mem_image_of_mem (R β) (x := y) q)
    obtain ⟨n, n1, shift_two⟩ := exists_mem_Ioc_zpow ((hR β _ ▸ div_pos (p_is_nonunit _ (max_bound_bounded_arithmetic_instances_3_2 β b _ y0_in_domain_X)) (dp β b _ y0_in_domain_X)).trans_le (u _ y0_in_domain_X)) p1
    refine ⟨(p : ℂ) ^ (n + 1), fun y q => ?_⟩
    rw [map_zpow₀, v.hp.2, inv_zpow, inv_mul_le_one₀ (zpow_pos p0 _), mul_left_comm, one_le_inv_mul₀ (zpow_pos p0 _),
      zpow_add_one₀ p0.ne', pow_succ, mul_right_comm]
    exact ⟨(u y q).trans (zpow_add_one₀ p0.ne' n ▸ shift_two), mul_le_mul_of_nonneg_right (n1.le.trans (csSup_le
      ⟨_, _, y0_in_domain_X, rfl⟩ (Set.forall_mem_image.2 fun y' q' => o y' q' y q))) p0.le⟩
  choose! c hc using sc
  choose! ρ r1 r2 using sum_bounded_by_next_growth
  have s0 : ∀ y ∈ D.X, 0 ≤ weight_function_sieve_bilinear_intersection_axioms C v κ f y ∧ weight_function_sieve_bilinear_intersection_axioms C v κ f y ≤ 1 := fun y q =>
    ⟨div_nonneg (v.ν.nonneg _) (pow_pos (p_is_nonunit y q) κ).le, (div_le_one (pow_pos (p_is_nonunit y q) κ)).2 (f2 y q)⟩
  have s1 : ∀ β ∈ lattice_reindexing_linear_maps D j M u, ∀ y ∈ D.X, e_is_idempotent (k * κ) (ρ β) f y = e_is_idempotent (k * κ) β f y := fun β b y q => by
    obtain ⟨h, γ, g, e⟩ := r1 β b
    rw [← twist_valuation_invariance cn f1 g (t2 h).1 q, ← e]
  have s2 : ∀ β ∈ lattice_reindexing_linear_maps D j M u, ∀ y ∈ D.X, weight_function_sieve_bilinear_intersection_axioms C v κ f (transpose_2 (ρ β) y) = weight_function_sieve_bilinear_intersection_axioms C v κ f (transpose_2 β y) := fun β b y q => by
    obtain ⟨h, γ, g, e⟩ := r1 β b
    have z := max_bound_bounded_arithmetic_instances_3_2 _ (t2 h) y q
    have n0 := pow_ne_zero (k * κ) (v.ν.pos (eq_int_cast_map γ ▸ (nonvanishing_and_multiplicativity cn (unit_for g) z).1)).ne'
    rw [congrArg (transpose_2 · y) e, hom_composition_action, hom_group_action_equiv, weight_function_sieve_bilinear_intersection_axioms, weight_function_sieve_bilinear_intersection_axioms, f1.2 γ g _ z, show trace_JAJA C v (multiplicative_action_instance γ _) = _ * trace_JAJA C v _ from
      (iSup_congr fun i => (congrArg v.ν ((w i).2 γ (set_antitone_in_M h3 g) _ z)).trans (map_mul _ _ _)).trans
        (Real.mul_iSup_of_nonneg (v.ν.nonneg _) _).symm, map_mul, map_pow, map_pow, mul_pow, ← pow_mul, mul_div_mul_left _ _ n0]
  have product_height : ∀ β ∈ T, (fun y => c β ^ κ * e_is_idempotent (k * κ) β f y) ∈ symplectic_family_condition D := fun β b =>
    (symplectic_family_condition D).smul_mem (((sl D _ (scaled_hom_implies_lattice_hom (t2 b).1)).1 M m).choose_spec.2 _ f f1).1 _
  have e : ∀ y ∈ D.X, weight_function_sieve_bilinear_intersection_axioms C v (T.card * κ) (fun y => ∏ β ∈ T, c β ^ κ * e_is_idempotent (k * κ) β f y) y =
      ∏ β ∈ T, (v.ν (c β) * R β y) ^ κ * weight_function_sieve_bilinear_intersection_axioms C v κ f (transpose_2 β y) := fun y q => by
    rw [weight_function_sieve_bilinear_intersection_axioms, map_prod, mul_comm T.card, pow_mul, ← Finset.prod_const, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun β b => ?_
    have := (p_is_nonunit _ (max_bound_bounded_arithmetic_instances_3_2 β (t2 b) y q)).ne'
    simp only [hR, e_is_idempotent, weight_function_sieve_bilinear_intersection_axioms, map_mul, map_pow, map_div₀, mul_pow, div_pow, pow_mul]
    field_simp
  have n0 : ∀ β ∈ T, ∀ y ∈ D.X, 0 ≤ v.ν (c β) * R β y := fun β b y q =>
    pos_of_mul_pos_right (one_pos.trans_le (hc β (t2 b) y q).2) (pow_pos p0 _).le |>.le
  have l1 : ∀ y ∈ D.X, ∀ β ∈ T, _ ≤ weight_function_sieve_bilinear_intersection_axioms C v κ f (transpose_2 β y) := fun y q β b => (e y q).trans_le (by
    have u := fun β b => mul_le_of_le_one_left (s0 _ (max_bound_bounded_arithmetic_instances_3_2 β (t2 b) y q)).1 (pow_le_one₀ (n := κ) (n0 β b y q) (hc β (t2 b) y q).1)
    have u0 := fun β b => mul_nonneg (pow_nonneg (n0 β b y q) κ) (s0 _ (max_bound_bounded_arithmetic_instances_3_2 β (t2 b) y q)).1
    rw [← Finset.mul_prod_erase T _ b]
    exact (mul_le_of_le_one_right (u0 β b) (Finset.prod_le_one₀ (fun β b => u0 β (Finset.mem_of_mem_erase b)) fun β b =>
      (u β (Finset.mem_of_mem_erase b)).trans (s0 _ (max_bound_bounded_arithmetic_instances_3_2 β (t2 (Finset.mem_of_mem_erase b)) y q)).2)).trans (u β b))
  have ne : T.Nonempty := ⟨_, (r1 α hα).1⟩
  refine ⟨T.card, fun y => ∏ β ∈ T, c β ^ κ * e_is_idempotent (k * κ) β f y, ne.card_pos, t1, (bound_characterization_via_valuation v w h3).2 ⟨⟨(congrArg (· ∈ symplectic_family_condition D)
    (Finset.prod_fn T _)).mp ((symplectic_family_condition D).prod_mem product_height), fun γ g y q => ?_⟩, fun y q => (div_le_one (pow_pos (p_is_nonunit y q) _)).1 ((l1 y q _ ne.choose_spec).trans
      (s0 _ (max_bound_bounded_arithmetic_instances_3_2 _ (t2 ne.choose_spec) y q)).2)⟩, fun y q => ⟨fun β b => ⟨s2 β b y q ▸ l1 y q _ (r1 β b).1, fun n o => ?_⟩, ?_⟩⟩
  · have h : ∀ β ∈ T, β * int_vec_to_rat γ ∈ lattice_reindexing_linear_maps D j M u := fun β b => by
      simpa only [show int_vec_to_rat (1 : gl_int D.n) = 1 from L.gl_int_to_matrix_R_one, one_mul] using has_sum_mul_pair v.hp.1 (t2 b) (one_mem _) g
    have i : Set.InjOn (fun β => ρ (β * int_vec_to_rat γ)) T := fun β b β' b' z => by
      obtain ⟨-, δ, c, e⟩ := r1 _ (h β b)
      obtain ⟨-, δ', c', e'⟩ := r1 _ (h β' b')
      refine (r2 β (t2 b) β ⟨b, 1, one_mem _, by rw [show int_vec_to_rat 1 = 1 from L.gl_int_to_matrix_R_one, one_mul]⟩).trans (r2 β (t2 b) β'
        ⟨b', δ * δ'⁻¹, mul_mem c (inv_mem c'), (IsUnit.of_mul_eq_one (M := sq_matrix D.n ℚ) _ (L.gl_int_to_matrix_R_inv γ).1).mul_right_cancel ?_⟩).symm
      refine e.trans (Eq.symm ((mul_assoc _ _ _).trans ((congrArg _ e').trans ?_)))
      rw [← mul_assoc, ← character_mul_homomorphism, inv_mul_cancel_right]
      exact congrArg _ z.symm
    simp only [← hom_group_action_equiv, normalized_evaluation_scaling_identity cn (unit_for g) q, Finset.prod_mul_distrib, Finset.prod_const, eq_int_cast_map]
    rw [Finset.prod_nbij (f := fun β => e_is_idempotent (k * κ) (β * int_vec_to_rat γ) f y) (g := fun β => e_is_idempotent (k * κ) β f y) _ (fun β b => (r1 _ (h β b)).1) i (Finset.surjOn_of_injOn_of_card_le _ (fun β b => (r1 _ (h β b)).1) i le_rfl)
      fun β b => (s1 _ (h β b) y q).symm]
    ring
  · have matrix_entry_bound_conjTranspose := fun f h => ((ho D).2.1 f h).1 y q
    have c1 : ContinuousWithinAt (fun x => c (ρ β) ^ κ / D.twisted_determinant (le_pow_base_bound β) x ^ (k * κ) *
        ∏ β ∈ T.erase (ρ β), c β ^ κ * e_is_idempotent (k * κ) β f x) D.X y := (continuousWithinAt_const.div
      ((matrix_entry_bound_conjTranspose _ ((ho D).1 _)).pow _) (pow_ne_zero _ (nonvanishing_and_multiplicativity cn b.1 q).1)).mul (tendsto_finsetProd _ fun β b =>
        matrix_entry_bound_conjTranspose _ (product_height β (Finset.mem_of_mem_erase b)).1)
    have c2 := (o.comp_tendsto (((continuous_const.matrix_mulVec continuous_id).continuousWithinAt (x := y)).tendsto_nhdsWithin
      (max_bound_bounded_arithmetic_instances_3_2 β b))).trans ((((LinearMap.toContinuousLinearMap (map_to_real_x β).mulVecLin).isBigO_sub _ y).congr_left
        fun x => mulVec_sub (map_to_real_x β) x y).norm_norm.pow n)
    refine ((c1.tendsto.isBigO_one ℝ).mul c2).congr' (eventually_nhdsWithin_of_forall fun x z => ?_)
      (.of_forall fun x => one_mul _)
    simp only [← Finset.mul_prod_erase T _ (r1 β b).1, s1 β b x z]
    rw [e_is_idempotent, mul_right_comm, div_mul_eq_mul_div, mul_div_assoc]
    rfl
  obtain ⟨β, b, h⟩ := T.exists_min_image (fun β => weight_function_sieve_bilinear_intersection_axioms C v κ f (transpose_2 β y)) ne
  refine ⟨β, t2 b, ?_⟩
  rw [e y q, pow_mul _ _ T.card, ← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ => (s0 _ (max_bound_bounded_arithmetic_instances_3_2 β (t2 b) y q)).1) fun β' b' => (h β' b').trans ?_
  rw [← mul_assoc, pow_mul, ← mul_pow]
  exact le_mul_of_one_le_left (s0 _ (max_bound_bounded_arithmetic_instances_3_2 β' (t2 b') y q)).1 (one_le_pow₀ (hc β' (t2 b') y q).2)

end almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.Q
