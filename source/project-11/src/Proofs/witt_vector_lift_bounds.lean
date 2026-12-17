import Proofs.weighted_sum_change_vars
import Proofs.witt_vector_renaming
import Proofs.finsupp_weight_coefficient_bounds

open MvPolynomial
noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
open bounded_height_framework entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open bounded_height_framework.weighted_degree_support (bound_r_m_N)

private theorem four_xy_le_sum_sq (x y : ℕ) : 4 * (x * y) ≤ (x + y) ^ 2 := by
  zify
  nlinarith [sq_nonneg ((x : ℤ) - y)]

private theorem witt_poly_bound {a s m k : ℕ} (h : s + (m + 1) ≤ a) :
    bound_r_m_N (s + 1) m ((m + 1) * k + 1) + 2 * (s + 1) * (m + 1) ≤ tower_growth_function_number_field_approximation_and_witt_vectors a k := by
  obtain ⟨A, hA⟩ : ∃ A, A = a + k + 2 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = (s + 1) * m := ⟨_, rfl⟩
  have hA2 : 2 ≤ A := by omega
  have hr : s + 1 ≤ a := by omega
  have hm : m + 1 ≤ a := by omega
  have hsq : a * a + 2 ≤ A ^ 2 := by
    have : a * a + 2 ≤ (a + k + 2) ^ 2 := by nlinarith
    rwa [← hA] at this
  have hak : a * k + 2 ≤ A ^ 2 := by
    have : a * k + 2 ≤ (a + k + 2) ^ 2 := by nlinarith
    rwa [← hA] at this
  have h1 : (s + 1) * (m + 1) + 2 ≤ A ^ 2 :=
    (Nat.add_le_add_right (Nat.mul_le_mul hr hm) 2).trans hsq
  have main_conjunction_third_group_holds : (m + 1) * k ≤ a * k := Nat.mul_le_mul_right k hm
  have h2 : (m + 1) * k + 1 ≤ A ^ 2 := by omega
  have h4 : (m + 1) * k + 1 + 1 ≤ A ^ 2 := by omega
  have htA : t ≤ A ^ 2 := by
    have : t ≤ a * a := ht ▸ Nat.mul_le_mul hr (by omega)
    omega
  have h3 : t.factorial ≤ (A ^ 2) ^ t := (Nat.factorial_le_pow t).trans (Nat.pow_le_pow_left htA t)
  have h5 : ((m + 1) * k + 1 + 1) ^ t ≤ (A ^ 2) ^ t := Nat.pow_le_pow_left h4 t
  have H_product_rule : bound_r_m_N (s + 1) m ((m + 1) * k + 1) ≤ A ^ (4 + 4 * t) := by
    unfold bound_r_m_N
    rw [← ht]
    calc ((s + 1) * (m + 1) + 2) * ((m + 1) * k + 1) * t.factorial * ((m + 1) * k + 1 + 1) ^ t
        ≤ A ^ 2 * A ^ 2 * (A ^ 2) ^ t * (A ^ 2) ^ t :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h5
      _ = A ^ (4 + 4 * t) := by ring
  have bound_add_diophantine_approximation_bounds_7 : 2 * (s + 1) * (m + 1) ≤ A ^ (4 + 4 * t) := by
    have reduction_coordinate_height_dichotomy : A ^ 4 ≤ A ^ (4 + 4 * t) := Nat.pow_le_pow_right (by omega) (by omega)
    have h7 : 2 * A ^ 2 ≤ A ^ 2 * A ^ 2 := Nat.mul_le_mul_right _ (by omega)
    have z_sub_x_ne_zero : 2 * (s + 1) * (m + 1) ≤ 2 * A ^ 2 := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left 2 (by omega)
    calc 2 * (s + 1) * (m + 1) ≤ A ^ 2 * A ^ 2 := z_sub_x_ne_zero.trans h7
      _ = A ^ 4 := by ring
      _ ≤ A ^ (4 + 4 * t) := reduction_coordinate_height_dichotomy
  have exp_nilpotent_intertiner : 5 + 4 * t ≤ (a + 10) ^ 2 := by
    have h_sub_ne_zero := four_xy_le_sum_sq (s + 1) m
    have eval_sum_result : (s + 1 + m) ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hd_one_one : a ^ 2 + 5 ≤ (a + 10) ^ 2 := by nlinarith
    rw [ht]
    omega
  calc bound_r_m_N (s + 1) m ((m + 1) * k + 1) + 2 * (s + 1) * (m + 1)
      ≤ 2 * A ^ (4 + 4 * t) := by omega
    _ ≤ A * A ^ (4 + 4 * t) := Nat.mul_le_mul_right _ hA2
    _ = A ^ (5 + 4 * t) := by ring
    _ ≤ A ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) exp_nilpotent_intertiner
    _ = tower_growth_function_number_field_approximation_and_witt_vectors a k := by rw [hA]; rfl

private theorem iterate_bound_number_field_approximation_and_witt_vectors {a : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) (b : ℕ) : G b ≤ G^[9] b := by
  have fiber_product_construction : id ≤ G := fun x => by
    have h1 : a + x + 2 ≤ (a + x + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _
    have h2 : tower_growth_function_number_field_approximation_and_witt_vectors a x ≤ G x := hG.2 x
    unfold tower_growth_function_number_field_approximation_and_witt_vectors at h2
    change x ≤ G x
    omega
  rw [Function.iterate_succ_apply]
  exact Function.id_le_iterate_of_id_le fiber_product_construction 8 (G b)

private theorem rename_preserves_weighted_homogeneous_membership {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {σ ι : Type}
    {e : σ → ι} (he : Function.Injective e) {γ : ℝ} {A : number_field_height_closure.witt_polynomial_ring K n σ} (hA : A ∈ weight_eq_submodule
        p _ K 1 γ) :
    rename (witt_vector_filtered_ring.reindex_family_witt_vector_filtration_and_weighted_graded n e) A ∈ weight_eq_submodule p _ K 1 γ := by
  refine mem_valuation_set_iff_val_eq.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := witt_vector_filtered_ring.rename_support_factorization_witt_vector_filtered_ring he hb
  rw [witt_vector_filtered_ring.weight_compatibility_with_rename, Pi.one_comp]
  exact mem_valuation_set_iff_val_eq.1 hA a ha

private theorem rename_preserves_relation_witt_vector_approximation_2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {σ ι : Type}
    {e : σ → ι} (he : Function.Injective e) {c : ℝ} {A R : number_field_height_closure.witt_polynomial_ring K n σ} (hR : R ∈
        ideal_from_degree_bound p c A) :
    number_field_height_closure.witt_poly_algebra_map p K n e R ∈ ideal_from_degree_bound p c (number_field_height_closure.witt_poly_algebra_map p K n e A) := by
  have hle : ideal_from_degree_bound p c A ≤ (ideal_from_degree_bound p c (number_field_height_closure.witt_poly_algebra_map p K n e A)).comap (number_field_height_closure.witt_poly_algebra_map p K n
      e).toRingHom := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨I, hI, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      witt_vector_filtered_ring.wick_commutes_with_derivative p K he]
    refine Ideal.subset_span ⟨_, ?_, rfl⟩
    rw [witt_vector_filtered_ring.weight_compatibility_with_rename, Pi.one_comp]
    exact hI
  exact hle hR

theorem universal_lift_property_main : universal_lift_implication_prop := by
  intro clear elim a G G' reduce_polynomial_identity_to_S s n k hsn hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set κ := bound_r_m_N (s + 1) m ((m + 1) * k + 1) with kappa_def
  refine ⟨κ + 2 * (s + 1) * (m + 1),
    (witt_poly_bound hsn).trans
      ((reduce_polynomial_identity_to_S.1.2 k).trans ((iterate_bound_number_field_approximation_and_witt_vectors reduce_polynomial_identity_to_S.1 k).trans (reduce_polynomial_identity_to_S.2 k))),
    fun p _ hp K _ _ _ Q h_log_height_nonneg_2 h_top_le_preimage => ?_⟩
  classical
  obtain ⟨Qs, nonvanishing, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ := clear p K (Fin s) (m + 1) k Q hn h_top_le_preimage
  have h_alg_indep_ext : ev K _ (hensel_lifting_filtration.witt_map_option_elim p K s (m + 1)) Qs = Q := by
    have h1 := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat (number_field_height_closure.witt_polynomial_ring K (m + 1) (Fin s)) 1 (teichm_ller_lift p _ K)
    simp only [mul_one, WittVector.one_coeff_zero, one_pow, one_mul, ev_teichmuller_id] at h1
    exact h1
  have h_qs_ne_zero : Qs ≠ 0 := fun h => h_log_height_nonneg_2 (by rw [← h_alg_indep_ext, h, map_zero])
  have he : Function.Injective (finSuccEquiv s).symm := (finSuccEquiv s).symm.injective
  have coroot_commutes_with_other_e : Function.Injective (finSuccEquiv s) := (finSuccEquiv s).injective
  have h_rk_apply :
      number_field_height_closure.witt_poly_algebra_map p K (m + 1) (finSuccEquiv s) (number_field_height_closure.witt_poly_algebra_map p K (m + 1) (finSuccEquiv
          s).symm Qs) = Qs := by
    rw [witt_vector_filtered_ring.is_rename, witt_vector_filtered_ring.is_rename, rename_rename]
    convert rename_id_apply Qs
    funext v
    exact Subtype.ext (Prod.ext (by simp [witt_vector_filtered_ring.reindex_family_witt_vector_filtration_and_weighted_graded]) rfl)
  have h_q_prime_pos : number_field_height_closure.witt_poly_algebra_map p K (m + 1) (finSuccEquiv s).symm Qs ≠ 0 := fun h0 =>
    h_qs_ne_zero (by rw [← h_rk_apply, h0, map_zero])
  have h_pull_weight_eq : number_field_height_closure.witt_poly_algebra_map p K (m + 1) (finSuccEquiv s).symm Qs ∈ weight_eq_submodule p _ K 1 (((m + 1) * k :
      ℕ) : ℝ) := by
    rw [witt_vector_filtered_ring.is_rename]
    exact rename_preserves_weighted_homogeneous_membership he nonvanishing
  obtain ⟨h', δ, q_power_ne_zero, elimination_gap, height_discriminant, h_elim⟩ := elim p K (s + 1) m ((m + 1) * k + 1)
    (number_field_height_closure.witt_poly_algebra_map p K (m + 1) (finSuccEquiv s).symm Qs) (((m + 1) * k : ℕ) : ℝ) (by omega)
    (lt_of_le_of_lt (Nat.le_add_right _ _) hp) h_q_prime_pos h_pull_weight_eq (by push_cast; linarith)
  set h := rename (finSuccEquiv s) h' with h_sum_eq_5
  have height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0 := fun h0 =>
    q_power_ne_zero ((rename_injective _ coroot_commutes_with_other_e).eq_iff.1 (h0.trans (map_zero _).symm))
  have hhom : h.IsHomogeneous δ := elimination_gap.rename_isHomogeneous
  have h_mem_ideal_2 : map_stab p (fun _ : Option (Fin s) => m + 1) K h ∈
      ideal_from_degree_bound p (((2 * ((s + 1) * m) + 1 + (s + 1) : ℕ) : ℝ)) Qs := by
    have h1 := rename_preserves_relation_witt_vector_approximation_2 (p := p) (K := K) (n := m + 1) coroot_commutes_with_other_e h_elim
    rw [h_rk_apply, witt_vector_filtered_ring.wick_commutes_with_homogeneous_component] at h1
    convert h1 using 2
    push_cast
    ring
  have h_deformation := filtration_membership_span_decomposition nonvanishing (algebra_map_homogeneous_degree_bound (fun _ => hn) hhom) h_mem_ideal_2
  obtain ⟨gaussian_summability_and_fourier_approximation, hG⟩ : ∃ gaussian_summability_and_fourier_approximation : Set (number_field_height_closure.witt_polynomial_ring K (m + 1) (Fin s)), gaussian_summability_and_fourier_approximation = {x | ∃ J : grid_index_type
      fun _ : Fin s => m + 1,
      field_extension_degree p 1 J ≤ ((2 * (s + 1) * (m + 1) : ℕ) : ℝ) ∧
      ∃ A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin s => m + 1) K 1 ((κ + 2 * (s + 1) * (m + 1) : ℕ) : ℝ),
        x = A * D p K J Q} :=
    ⟨_, rfl⟩
  set c := 2 * ((s + 1) * m) + 1 + (s + 1) with hc
  have hc0 : c ≤ 2 * (s + 1) * (m + 1) := by rw [hc]; nlinarith
  have key : ∀ I : grid_index_type fun _ : Option (Fin s) => m + 1, field_extension_degree p 1 I ≤ ((c : ℕ) : ℝ) →
      ∀ A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Option (Fin s) => m + 1) K 1 (δ : ℝ),
      ev K _ (hensel_lifting_filtration.witt_map_option_elim p K s (m + 1)) (D p K I Qs * A) ∈ Submodule.span K
          gaussian_summability_and_fourier_approximation := by
    intro I hI A hA
    have hw := hensel_lifting_filtration.weight_bound_from_coeff_sum (p := p) hn hI
    obtain ⟨t, cf, exp_nilpotent_intertiner, hcf⟩ := hensel_lifting_filtration.witt_vector_evaluation_decomposition_hensel_lifting_filtration (k := k) nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat I
    rw [map_mul, exp_nilpotent_intertiner, Finset.sum_mul]
    refine Submodule.sum_mem _ fun J _ => ?_
    by_cases h_extra_2 : cf J = 0
    · rw [h_extra_2, zero_mul, zero_mul]
      exact zero_mem _
    obtain ⟨hJI, hcF⟩ := hcf J h_extra_2
    have hA' : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (κ : ℝ) :=
      mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hA a ha).trans (by exact_mod_cast height_discriminant)
    have h1 : cf J ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 ((c : ℕ) : ℝ) := hensel_lifting_filtration.filtration_membership_from_weight_bound hn hcF
        (hJI.trans hw)
    have h2 := mul_mem_valuation_set_graded_ideal_witt_constructions_2 h1 (hensel_lifting_filtration.ev_preserves_ghost_component hn hA')
    refine Submodule.subset_span ?_
    rw [hG]
    refine ⟨J, (hensel_lifting_filtration.coeff_sum_bound_from_weight hn (hJI.trans hw)).trans
        (by exact_mod_cast hc0),
      cf J * ev K _ (hensel_lifting_filtration.witt_map_option_elim p K s (m + 1)) A,
      mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 h2 a ha).trans ?_, by ring⟩
    have : c + κ ≤ κ + 2 * (s + 1) * (m + 1) := by omega
    exact_mod_cast this
  have hσ : ev K _ (hensel_lifting_filtration.witt_map_option_elim p K s (m + 1)) (map_stab p
      (fun _ : Option (Fin s) => m + 1) K h) ∈
      Submodule.span K gaussian_summability_and_fourier_approximation := by
    refine (Submodule.span_le
      (p := (Submodule.span K gaussian_summability_and_fourier_approximation).comap (ev K _ (hensel_lifting_filtration.witt_map_option_elim p K s (m +
          1))).toLinearMap)).2 ?_ h_deformation
    rintro _ ⟨I, hI, A, hA, rfl⟩
    exact key I hI A hA
  rw [hensel_lifting_filtration.ev_commutes_with_artin_schreier hn] at hσ
  subst hG
  obtain ⟨r, f, g, hfg⟩ := Submodule.mem_span_set'.1 hσ
  have hg : ∀ i, ∃ J : grid_index_type fun _ : Fin s => m + 1, field_extension_degree p 1 J ≤ ((2 * (s + 1) * (m + 1) : ℕ) : ℝ) ∧
      ∃ A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin s => m + 1) K 1 ((κ + 2 * (s + 1) * (m + 1) : ℕ) : ℝ),
        (g i : number_field_height_closure.witt_polynomial_ring K (m + 1) (Fin s)) = A * D p K J Q := fun i => (g i).2
  choose J left_kernel_of_one_minus_eps A hA hgA using hg
  refine ⟨r, J,
      fun i => f i • A i, hensel_lifting_filtration.alg_hom_option_elim K s h,
          hensel_lifting_filtration.homogeneous_nonzero_dehomogenization hhom height_bound_with_discriminant_height_and_lattice_definitions,
    (hensel_lifting_filtration.dehomogenization_totalDegree_bound hhom).trans (height_discriminant.trans (Nat.le_add_right _ _)),
        ?_,
    fun i => ⟨left_kernel_of_one_minus_eps i, Submodule.smul_mem _ _ (hA i)⟩⟩
  rw [← hfg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hgA i]
  exact (smul_mul_assoc _ _ _).symm

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
