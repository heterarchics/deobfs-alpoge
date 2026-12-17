import Proofs.iterated_map_growth
import Proofs.affine_witt_filtration
import Proofs.witt_poly_reindex_coeff
import Proofs.scaled_weight_function
import Proofs.sieve_tower_construction

open MvPolynomial
noncomputable section
namespace bounded_height_framework.V.four_distinct_indices
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V.graded_valuation_witt_vectors.mv_polynomial_weighted_filtration bounded_height_framework.V.graded_valuation_witt_vectors.Affine
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial pull)
open bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring (finsupp_map_domain_reindex)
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

private theorem rename_preserves_membership_number_field_approximation_and_witt_vectors {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {σ ι : Type}
    {e : σ → ι} (he : Function.Injective e) {γ : ℝ} {A : witt_mv_polynomial K n σ} (hA : A ∈ weight_eq_submodule p _ K 1 γ) :
    rename (finsupp_map_domain_reindex n e) A ∈ weight_eq_submodule p _ K 1 γ := by
  refine mem_valuation_set_iff_val_eq.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring.support_rename_factorization_witt_vector_filtration_and_weighted_graded he hb
  rw [bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring.mapDomain_compat, Pi.one_comp]
  exact mem_valuation_set_iff_val_eq.1 hA a ha

private theorem pull_preserves_membership {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {σ ι : Type}
    {e : σ → ι} (he : Function.Injective e) {c : ℝ} {A R : witt_mv_polynomial K n σ} (hR : R ∈ ideal_from_degree_bound p c A) :
    pull p K n e R ∈ ideal_from_degree_bound p c (pull p K n e A) := by
  have hle : ideal_from_degree_bound p c A ≤ (ideal_from_degree_bound p c (pull p K n e A)).comap (pull p K n e).toRingHom := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨I, hI, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring.pull_commutes_with_derivative p K he]
    refine Ideal.subset_span ⟨_, ?_, rfl⟩
    rw [bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring.mapDomain_compat, Pi.one_comp]
    exact hI
  exact hle hR

theorem main_hypotheses_bundle_inhabited : hypotheses_bundle_implies_property := by
  intro clear elim a G G' reduce_polynomial_identity_to_S s n k hsn hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set κ := bound_r_m_N (s + 1) m ((m + 1) * k + 1) with kappa_def
  refine ⟨κ + 2 * (s + 1) * (m + 1),
    (witt_poly_bound hsn).trans
      ((reduce_polynomial_identity_to_S.1.2 k).trans ((iterate_bound_number_field_approximation_and_witt_vectors reduce_polynomial_identity_to_S.1 k).trans (reduce_polynomial_identity_to_S.2 k))),
    fun p _ hp K _ _ _ Q h_log_height_nonneg_2 h_top_le_preimage => ?_⟩
  classical
  obtain ⟨Qs, nonvanishing, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ := clear p K (Fin s) (m + 1) k Q hn h_top_le_preimage
  have h_alg_indep_ext : ev K _ (affine_embedding_option_fin p K s (m + 1)) Qs = Q := by
    have h1 := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat (witt_mv_polynomial K (m + 1) (Fin s)) 1 (teichm_ller_lift p _ K)
    simp only [mul_one, WittVector.one_coeff_zero, one_pow, one_mul, ev_teichmuller_id] at h1
    exact h1
  have h_qs_ne_zero : Qs ≠ 0 := fun h => h_log_height_nonneg_2 (by rw [← h_alg_indep_ext, h, map_zero])
  have he : Function.Injective (finSuccEquiv s).symm := (finSuccEquiv s).symm.injective
  have coroot_commutes_with_other_e : Function.Injective (finSuccEquiv s) := (finSuccEquiv s).injective
  have h_rk_apply :
      pull p K (m + 1) (finSuccEquiv s) (pull p K (m + 1) (finSuccEquiv s).symm Qs) = Qs := by
    rw [bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring.pull_eq_rename, bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring.pull_eq_rename, rename_rename]
    convert rename_id_apply Qs
    funext v
    exact Subtype.ext (Prod.ext (by simp [finsupp_map_domain_reindex]) rfl)
  have h_q_prime_pos : pull p K (m + 1) (finSuccEquiv s).symm Qs ≠ 0 := fun h0 =>
    h_qs_ne_zero (by rw [← h_rk_apply, h0, map_zero])
  have h_pull_weight_eq : pull p K (m + 1) (finSuccEquiv s).symm Qs ∈ weight_eq_submodule p _ K 1 (((m + 1) * k : ℕ) : ℝ) := by
    rw [bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring.pull_eq_rename]
    exact rename_preserves_membership_number_field_approximation_and_witt_vectors he nonvanishing
  obtain ⟨h', δ, q_power_ne_zero, elimination_gap, height_discriminant, h_elim⟩ := elim p K (s + 1) m ((m + 1) * k + 1)
    (pull p K (m + 1) (finSuccEquiv s).symm Qs) (((m + 1) * k : ℕ) : ℝ) (by omega)
    (lt_of_le_of_lt (Nat.le_add_right _ _) hp) h_q_prime_pos h_pull_weight_eq (by push_cast; linarith)
  set h := rename (finSuccEquiv s) h' with h_sum_eq_6
  have height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0 := fun h0 =>
    q_power_ne_zero ((rename_injective _ coroot_commutes_with_other_e).eq_iff.1 (h0.trans (map_zero _).symm))
  have hhom : h.IsHomogeneous δ := elimination_gap.rename_isHomogeneous
  have h_mem_ideal_3 : map_stab p (fun _ : Option (Fin s) => m + 1) K h ∈
      ideal_from_degree_bound p (((2 * ((s + 1) * m) + 1 + (s + 1) : ℕ) : ℝ)) Qs := by
    have h1 := pull_preserves_membership (p := p) (K := K) (n := m + 1) coroot_commutes_with_other_e h_elim
    rw [h_rk_apply, bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring.pull_commutes_with_witt_polynomial] at h1
    convert h1 using 2
    push_cast
    ring
  have h_deformation := filtration_membership_span_decomposition nonvanishing (algebra_map_homogeneous_degree_bound (fun _ => hn) hhom) h_mem_ideal_3
  obtain ⟨gaussian_summability_and_fourier_approximation, hG⟩ : ∃ gaussian_summability_and_fourier_approximation : Set (witt_mv_polynomial K (m + 1) (Fin s)), gaussian_summability_and_fourier_approximation = {x | ∃ J : grid_index_type fun _ : Fin s => m + 1,
      degree_2 p 1 J ≤ ((2 * (s + 1) * (m + 1) : ℕ) : ℝ) ∧
      ∃ A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin s => m + 1) K 1 ((κ + 2 * (s + 1) * (m + 1) : ℕ) : ℝ),
        x = A * D p K J Q} :=
    ⟨_, rfl⟩
  set c := 2 * ((s + 1) * m) + 1 + (s + 1) with hc
  have hc0 : c ≤ 2 * (s + 1) * (m + 1) := by rw [hc]; nlinarith
  have key : ∀ I : grid_index_type fun _ : Option (Fin s) => m + 1, degree_2 p 1 I ≤ ((c : ℕ) : ℝ) →
      ∀ A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Option (Fin s) => m + 1) K 1 (δ : ℝ),
      ev K _ (affine_embedding_option_fin p K s (m + 1)) (D p K I Qs * A) ∈ Submodule.span K gaussian_summability_and_fourier_approximation := by
    intro I hI A hA
    have hw := weight_bound_from_coeff (p := p) hn hI
    obtain ⟨t, cf, exp_nilpotent_intertiner, hcf⟩ := witt_vector_evaluation_decomposition_affine_witt_filtration (k := k) (N := c * p ^ (m + 1 - 1) + 1)
      (Nat.succ_pos _) nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat I (by push_cast at hw ⊢; linarith)
    rw [map_mul, exp_nilpotent_intertiner, Finset.sum_mul]
    refine Submodule.sum_mem _ fun J _ => ?_
    by_cases h_extra_3 : cf J = 0
    · rw [h_extra_3, zero_mul, zero_mul]
      exact zero_mem _
    obtain ⟨hJI, hcF⟩ := hcf J h_extra_3
    have hA' : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (κ : ℝ) :=
      mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hA a ha).trans (by exact_mod_cast height_discriminant)
    have h1 : cf J ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 ((c : ℕ) : ℝ) := filtration_membership_from_weight hn hcF (hJI.trans hw)
    have h2 := mul_mem_valuation_set_graded_ideal_witt_constructions_2 h1 (ev_preserves_filtration_level_affine_witt_filtration_3 hn hA')
    refine Submodule.subset_span ?_
    rw [hG]
    refine ⟨J, (weight_bound_implies_coefficient_bound hn (hJI.trans hw)).trans (by exact_mod_cast hc0),
      cf J * ev K _ (affine_embedding_option_fin p K s (m + 1)) A,
      mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 h2 a ha).trans ?_, by ring⟩
    have : c + κ ≤ κ + 2 * (s + 1) * (m + 1) := by omega
    exact_mod_cast this
  have hσ : ev K _ (affine_embedding_option_fin p K s (m + 1)) (map_stab p (fun _ : Option (Fin s) => m + 1) K h) ∈
      Submodule.span K gaussian_summability_and_fourier_approximation := by
    refine (Submodule.span_le
      (p := (Submodule.span K gaussian_summability_and_fourier_approximation).comap (ev K _ (affine_embedding_option_fin p K s (m + 1))).toLinearMap)).2 ?_ h_deformation
    rintro _ ⟨I, hI, A, hA, rfl⟩
    exact key I hI A hA
  rw [ev_commutes_with_option_elim hn] at hσ
  subst hG
  obtain ⟨r, f, g, hfg⟩ := Submodule.mem_span_set'.1 hσ
  have hg : ∀ i, ∃ J : grid_index_type fun _ : Fin s => m + 1, degree_2 p 1 J ≤ ((2 * (s + 1) * (m + 1) : ℕ) : ℝ) ∧
      ∃ A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin s => m + 1) K 1 ((κ + 2 * (s + 1) * (m + 1) : ℕ) : ℝ),
        (g i : witt_mv_polynomial K (m + 1) (Fin s)) = A * D p K J Q := fun i => (g i).2
  choose J left_kernel_of_one_minus_eps A hA hgA using hg
  refine ⟨r, J, fun i => f i • A i, specialized_aeval K s h, dehomogenization_nonzero hhom height_bound_with_discriminant_height_and_lattice_definitions,
    (dehomogenization_total_degree_bound hhom).trans (height_discriminant.trans (Nat.le_add_right _ _)), ?_,
    fun i => ⟨left_kernel_of_one_minus_eps i, Submodule.smul_mem _ _ (hA i)⟩⟩
  rw [← hfg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hgA i]
  exact (smul_mul_assoc _ _ _).symm

end bounded_height_framework.V.four_distinct_indices
