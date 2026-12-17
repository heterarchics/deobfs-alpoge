import Proofs.witt_vector_monomial_evaluation_2
import Proofs.unit_ball_coefficient_bounds

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
open bounded_height_framework bounded_height_framework.V entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.V.algebraic_independence_bounding
  witt_vector_height_assembly.step_finite_decomposition.unit_ball_coefficient_bounds
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

section Main

private theorem ideal_bound_monotone {g g' : ℕ} (hg : g ≤ g') {γ Φ : Type} [Fintype γ] [Fintype Φ] {s : ℕ}
    {𝓜 : number_field_height_closure.recursive_system_structure γ s Φ Unit} {I : Ideal (MvPolynomial γ ℤ)} (h : is_basis_x g 𝓜 I) : is_basis_x
        g' 𝓜 I := by
  unfold is_basis_x height_bound_main.height_bounded_system bounded_univariate_poly_of_mv main_estimates_and_descent at *
  obtain ⟨h1, h2, hb1, hb2, ⟨h_growth_bound_5, h_vanishing_lift⟩, w_lower_bound, h_last_component_3⟩ := h
  have hp : 2 ^ g ≤ 2 ^ g' := Nat.pow_le_pow_right two_pos hg
  exact ⟨h1, h2, hb1.trans hg, ⟨hb2.1.trans hg, hb2.2.trans hp⟩,
    ⟨h_growth_bound_5.trans hg, fun k => ⟨(h_vanishing_lift k).1.trans hg, (h_vanishing_lift k).2.trans hp⟩⟩,
    fun f => ⟨(w_lower_bound f).1.trans hg, fun k => ⟨((w_lower_bound f).2 k).1.trans hg, ((w_lower_bound f).2 k).2.trans hp⟩⟩,
    fun β => ⟨(h_last_component_3 β).1.trans hg, (h_last_component_3 β).2.trans hp⟩⟩

private theorem growth_function_lower_bound_number_field_approximation_and_witt_vectors_6 {a : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) (x : ℕ) :
    (x + 2) ^ 4 ≤ G x := by
  refine le_trans ?_ (hG.2 x)
  unfold tower_growth_function_number_field_approximation_and_witt_vectors
  have h4 : 4 ≤ (a + 10) ^ 2 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ a + 10) 2)
  calc (x + 2) ^ 4 ≤ (a + x + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    _ ≤ (a + x + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h4

private theorem growth_function_product_bounds {a : ℕ} {G G' : ℕ → ℕ} (reduce_polynomial_identity_to_S : field_lifting_and_implicit_function a G G') {g d E : ℕ}
    (main_theorem_assembly_3 : d ≤ g) (hE : E ≤ G (2 * g)) :
    d * G (2 * g) ≤ G' g ∧ E * g + d * G (2 * g) + d * (E * g + g) ≤ G' g := by
  have hG := reduce_polynomial_identity_to_S.1
  have h_x_le_shift : ∀ x, x ≤ (x + 2) ^ 4 := fun x =>
    le_trans (Nat.le_add_right x 2) (Nat.le_self_pow (by norm_num) _)
  have hle : ∀ x, x ≤ G x := fun x => (h_x_le_shift x).trans (growth_function_lower_bound_number_field_approximation_and_witt_vectors_6 hG x)
  have h2g : 2 * g ≤ G g := by
    refine le_trans ?_ (growth_function_lower_bound_number_field_approximation_and_witt_vectors_6 hG g)
    calc 2 * g ≤ (g + 2) * (g + 2) := by nlinarith
      _ = (g + 2) ^ 2 := by ring
      _ ≤ (g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hby : G (2 * g) ≤ G (G g) := hG.1 h2g
  have hgy : g ≤ G (G g) := (hle g).trans (hle _)
  have hF : G (G (G g)) ≤ G' g := by
    have hmono : Monotone fun k => G^[k] g := monotone_nat_of_le_succ fun k => by
      simp only [Function.iterate_succ_apply']
      exact hle _
    have h3 : G^[3] g = G (G (G g)) := rfl
    rw [← h3]
    exact (hmono (by norm_num : 3 ≤ 9)).trans (reduce_polynomial_identity_to_S.2 g)
  generalize G (G g) = y at hby hgy hF
  generalize G (2 * g) = b at hby hE ⊢
  have h_y_in_ball : y * y + y * y + y * (y * y + y) ≤ (y + 2) ^ 4 := by
    have : (y + 2) ^ 4 = y * y * y * y + 8 * (y * y * y) + 24 * (y * y) + 32 * y + 16 := by ring
    rw [this]
    nlinarith [Nat.zero_le (y * y * y * y)]
  have h_g_exists_2 := growth_function_lower_bound_number_field_approximation_and_witt_vectors_6 hG y
  have h1 : E * g ≤ y * y := Nat.mul_le_mul (hE.trans hby) hgy
  have h2 : d * b ≤ y * y := Nat.mul_le_mul (main_theorem_assembly_3.trans hgy) hby
  have h3 : d * (E * g + g) ≤ y * (y * y + y) :=
    Nat.mul_le_mul (main_theorem_assembly_3.trans hgy) (Nat.add_le_add h1 hgy)
  constructor <;> omega

theorem witt_vector_main_result_placeholder : unit_ball_coefficient_bounds := by
  intro a G G' reduce_polynomial_identity_to_S hJC γ Φ _ _ s 𝓜 I n g hV hn hna p _ c hc P hP hgen
  classical
  have hV2 : is_basis_x (2 * g) 𝓜 I := ideal_bound_monotone (by omega) hV
  obtain ⟨hM, hv_bound, hB⟩ := hV
  unfold height_bound_main.height_bounded_system bounded_univariate_poly_of_mv main_estimates_and_descent at hB
  obtain ⟨E, hE, left_kernel_of_one_minus_eps⟩ := hJC γ Φ s 𝓜 I n (2 * g) hV2 hn hna
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm1 : 0 < m + 1 := Nat.succ_pos m
  set d := 𝓜.W.natDegree with hd
  have main_theorem_assembly_3 : d ≤ g := hB.2.2.1.1
  have hdl : 𝓜.dl.totalDegree ≤ g := hB.2.1.1
  obtain ⟨h_sc_reaches, hPb⟩ := growth_function_product_bounds reduce_polynomial_identity_to_S main_theorem_assembly_3 hE
  set b := G (2 * g) with hb
  set w : ℝ := (p : ℝ) / (p : ℝ) ^ (m + 1) with hw
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hw0 : 0 ≤ w := by positivity
  have hw1 : w ≤ 1 := by
    rw [hw, div_le_one (by positivity)]
    calc (p : ℝ) = (p : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (p : ℝ) ^ (m + 1) := pow_le_pow_right₀ hp1 (by omega)
  have hX : ∀ {ι : Type} (i : ι),
      (X (unit_ball_coefficient_bounds.zero_index_embedding hm1 i) : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => m + 1) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 w :=
    fun i => by
      rw [hw, ← unit_ball_coefficient_bounds.single_var_weight_formula (p := p) hm1 i]
      exact unit_ball_coefficient_bounds.monomial_in_weighted_set_height_and_lattice_definitions _
  obtain ⟨a₁, a₂, b₁, e₁, hK⟩ := hv_bound
  set main_hyp_bundle : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Φ => m + 1) :=
    X (unit_ball_coefficient_bounds.zero_index_embedding hm1 a₁) - X (unit_ball_coefficient_bounds.zero_index_embedding hm1 a₂) with theta_le_j
  have h_gaussian_diff : main_hyp_bundle ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 w := Submodule.sub_mem _ (hX a₁) (hX a₂)
  have hQ : ∀ i : Fin d,
      P * main_hyp_bundle ^ (i : ℕ) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Φ => m + 1) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((2 * g : ℕ) : ℝ) := fun i => by
    refine unit_ball_coefficient_bounds.set_membership_monotonicity ?_ (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hP (pow_mem_valuation_set_graded_ideal_witt_constructions_2 h_gaussian_diff i))
    have hi : ((i : ℕ) : ℝ) ≤ g := by exact_mod_cast (i.2.le.trans main_theorem_assembly_3)
    have : ((i : ℕ) : ℝ) * w ≤ g := (mul_le_of_le_one_right (by positivity) hw1).trans hi
    push_cast
    linarith
  choose M h_det_eq_2 norm_sum_eq_m using fun i : Fin d => left_kernel_of_one_minus_eps p c hc (P * main_hyp_bundle ^ (i : ℕ)) (hQ i)
  simp only [Nat.add_sub_cancel] at norm_sum_eq_m
  obtain ⟨symplectic_family_condition, m_le_m_sq⟩ : ∃ symplectic_family_condition : Matrix (Fin d) (Fin d) (computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin s => m + 1),
      ∀ i j, M i j = symplectic_family_condition i j :=
    ⟨Matrix.of M, fun _ _ => rfl⟩
  simp only [m_le_m_sq] at h_det_eq_2 norm_sum_eq_m
  let pull : (computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin s => m + 1) →ₐ[algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Φ => m + 1 :=
    aeval fun u => X (unit_ball_coefficient_bounds.reindex_degree (𝓜.fr 𝓜.root) u)
  have h_point_eq : ∀ (S : Type) [CommRing S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (T : witt_vector_family p (Fin s) S)
      (Θ : WittVector p S) (v : witt_vector_family p Φ S), jacobi_tree_truncation 𝓜 p c T Θ v →
      (∀ Q, ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ v (pull Q) = ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ T Q) ∧ ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ v main_hyp_bundle = Θ.coeff 0 := by
    intro S _ _ T Θ v existence_special_eigenvector
    have h_t_mem_invariant : ideal_vanishes_at_point_multivariate_polynomial_homogeneous I fun g => WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c g) :=
      unit_ball_coefficient_bounds.ideal_membership_preserved_under_ring_hom_unit_ball_coefficient_bounds_2 (WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S)) hc
    have hH := hM (WittVector p S) _ T Θ v h_t_mem_invariant existence_special_eigenvector.1 existence_special_eigenvector.2.1 existence_special_eigenvector.2.2
    have hK' := hK (WittVector p S) _ T Θ v h_t_mem_invariant existence_special_eigenvector.1 existence_special_eigenvector.2.1 existence_special_eigenvector.2.2
    refine ⟨fun Q => ?_, ?_⟩
    · have h : (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Φ => m + 1) v).comp pull = ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ T :=
        MvPolynomial.algHom_ext fun u => by
          simp only [AlgHom.comp_apply, pull, aeval_X]
          rw [ev_witt_X_is_coeff, ev_witt_X_is_coeff]
          exact congrArg (fun z => WittVector.coeff z u.1.2) (hH.2.2.1 u.1.1)
      exact DFunLike.congr_fun h Q
    · rw [theta_le_j, map_sub, ev_witt_X_is_coeff, ev_witt_X_is_coeff, ← hK'.1, ← WittVector.constantCoeff_apply, map_sub]
      rfl
  set δ := unit_ball_coefficient_bounds.lift_to_power_ring p (m + 1) hm1 c 𝓜.dl with hδ
  have h_witt_vector_prop : ∀ (S : Type) [CommRing S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (T : witt_vector_family p (Fin s) S) (Θ : WittVector p S)
      (v : witt_vector_family p Φ S), jacobi_tree_truncation 𝓜 p c T Θ v → IsUnit (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ T δ) := fun S _ _ T Θ v existence_special_eigenvector => by
    rw [hδ, unit_ball_coefficient_bounds.lift_eval_equals_aeval]
    exact existence_special_eigenvector.1.map (WittVector.constantCoeff (p := p) (R := S))
  by_cases h_delta_nonneg : δ = 0
  · refine ⟨1, unit_ball_coefficient_bounds.set_membership_monotonicity
      (by positivity) unit_ball_coefficient_bounds.one_in_filtered_module_at_zero, 0, Submodule.zero_mem _, one_ne_zero, ?_⟩
    intro S _ _ T Θ v existence_special_eigenvector
    have hu := h_witt_vector_prop S T Θ v existence_special_eigenvector
    rw [h_delta_nonneg, map_zero] at hu
    have : Subsingleton S := subsingleton_of_zero_eq_one (isUnit_zero_iff.1 hu)
    exact Subsingleton.elim _ _
  set χ := symplectic_family_condition.charpoly with hχ
  have chi_differentiable_at : ∀ k, χ.coeff k ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 ((d : ℝ) * b) :=
    unit_ball_coefficient_bounds.charpoly_coeff_bound_unit_ball_coefficient_bounds_3 symplectic_family_condition (Nat.cast_nonneg _) fun i j => h_det_eq_2 i j
  have h_delta_pow_le_bound : δ ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 ((g : ℝ) * w) := by
    have h_exp_eq : δ = eval₂ (Int.castRingHom _)
        (Sum.elim
            (fun g => C ((c g).coeff 0)) fun i => X (unit_ball_coefficient_bounds.zero_index_embedding hm1 i)) 𝓜.dl := rfl
    have h := unit_ball_coefficient_bounds.int_mv_poly_eval_bound (p := p) 𝓜.dl
      (Sum.elim
          (fun g => C ((c g).coeff 0)) fun i => X (unit_ball_coefficient_bounds.zero_index_embedding hm1 i)) hw0 fun i => by
        cases i with
        | inl g => exact unit_ball_coefficient_bounds.set_membership_monotonicity hw0 (unit_ball_coefficient_bounds.constant_in_valuation_filter _)
        | inr i => exact hX i
    rw [h_exp_eq]
    exact unit_ball_coefficient_bounds.set_membership_monotonicity (mul_le_mul_of_nonneg_right (by exact_mod_cast hdl) hw0) h
  have hpd : ∀ {x : ℝ} {Q : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin s => m + 1}, Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 x →
      pull Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Φ => m + 1) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 x := fun hQ =>
    unit_ball_coefficient_bounds.aeval_in_valued_set _
        (fun u => by rw [← unit_ball_coefficient_bounds.weight_invariant_under_reindex (𝓜.fr 𝓜.root) u]; exact unit_ball_coefficient_bounds.monomial_in_weighted_set_height_and_lattice_definitions _) hQ
  set approximation_admissibility := pull δ ^ (E * p ^ m) with h_diff_det
  have witness_in_submodule : approximation_admissibility ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 ((E : ℝ) * g) := by
    refine unit_ball_coefficient_bounds.set_membership_monotonicity (le_of_eq ?_) (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (hpd h_delta_pow_le_bound) (E * p ^ m))
    have hp0 : (p : ℝ) ≠ 0 := by positivity
    rw [hw]
    field_simp
    push_cast
    ring
  set P' := -(approximation_admissibility * ∑ k ∈ Finset.range d, pull (χ.coeff (k + 1)) * (approximation_admissibility * P) ^ k) with hP'
  have coeff_d_eq_one : P' ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 ((E : ℝ) * g + ((d : ℝ) * b + d * (E * g + g))) := by
    refine Submodule.neg_mem _ (mul_mem_valuation_set_graded_ideal_witt_constructions_2 witness_in_submodule (Submodule.sum_mem _ fun k hk => ?_))
    have hk : (k : ℝ) ≤ d := by exact_mod_cast (Finset.mem_range.1 hk).le
    refine unit_ball_coefficient_bounds.set_membership_monotonicity ?_ (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (hpd (chi_differentiable_at (k + 1))) (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (mul_mem_valuation_set_graded_ideal_witt_constructions_2 witness_in_submodule hP) k))
    have : (0 : ℝ) ≤ E * g + g := by positivity
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hk this)
  refine ⟨χ.coeff 0, unit_ball_coefficient_bounds.set_membership_monotonicity (by exact_mod_cast h_sc_reaches) (chi_differentiable_at 0), P',
    unit_ball_coefficient_bounds.set_membership_monotonicity (by exact_mod_cast (le_of_eq_of_le (by ring) hPb)) coeff_d_eq_one, ?_, ?_⟩
  · have det_bound_divisibility : symplectic_family_condition.det ≠ 0 := by
      obtain ⟨flow_relation, h_witt_vector_3, valuation_one_iff_unit, h_valuation_prop, h_mem_filter, hensel_iteration_witness⟩ := unit_ball_coefficient_bounds.existence_of_witt_vector_solution_unit_ball_coefficient_bounds_2 𝓜 hm1 c hM hc
      have : IsDomain (Localization.Away δ) :=
        IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors h_delta_nonneg)
      have hpu := h_point_eq _ flow_relation h_witt_vector_3 valuation_one_iff_unit h_valuation_prop
      have height_bound_bilinear : ∀ i : Fin d, ((mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (fun g => WittVector.map
          (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (AdjoinRoot (unit_ball_coefficient_bounds.minimal_polynomial_lift 𝓜 hm1 c))) (c g)) flow_relation 𝓜.dl).coeff 0
              ^
            (E * p ^ m) *
            ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ valuation_one_iff_unit P) * AdjoinRoot.root _ ^ (i : ℕ) =
          ∑ j : Fin d, algebraMap (Localization.Away δ) _ (algebraMap _ _ (symplectic_family_condition i j)) *
            AdjoinRoot.root _ ^ (j : ℕ) := fun i => by
        have h := norm_sum_eq_m i _ flow_relation h_witt_vector_3 valuation_one_iff_unit h_valuation_prop
        rw [map_mul, map_pow, hpu.2, hensel_iteration_witness] at h
        simp only [h_mem_filter] at h
        rw [mul_assoc]
        exact h
      generalize h_y_le_u_sq : ((mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (fun g => WittVector.map
          (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (AdjoinRoot (unit_ball_coefficient_bounds.minimal_polynomial_lift 𝓜 hm1 c))) (c g)) flow_relation 𝓜.dl).coeff 0
              ^
            (E * p ^ m) *
            ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ valuation_one_iff_unit P) = h_eventual_log_bound at height_bound_bilinear
      have h_nat_degree_bound := unit_ball_coefficient_bounds.monic_polynomial_from_witt_is_monic 𝓜 hm1 c
      have hdim : (AdjoinRoot.powerBasis' h_nat_degree_bound).dim = d := by
        rw [AdjoinRoot.powerBasis'_dim, unit_ball_coefficient_bounds.minimal_polynomial_lift, (𝓜.monic.1.map _).natDegree_map,
          𝓜.monic.1.natDegree_map]
      let bs := (AdjoinRoot.powerBasis' h_nat_degree_bound).basis.reindex (finCongr hdim)
      have hbs : ∀ k : Fin d, bs k = AdjoinRoot.root _ ^ (k : ℕ) := fun k => by
        simp [bs, Module.Basis.reindex_apply, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen]
      have h_matrix_def : Algebra.leftMulMatrix bs h_eventual_log_bound =
          (symplectic_family_condition.map (algebraMap _ (Localization.Away δ))).transpose := by
        ext k j
        rw [Algebra.leftMulMatrix_eq_repr_mul, hbs j, height_bound_bilinear j]
        have : ∑ l : Fin d, algebraMap (Localization.Away δ) (AdjoinRoot (unit_ball_coefficient_bounds.minimal_polynomial_lift 𝓜
            hm1 c))
              (algebraMap _ _ (symplectic_family_condition j l)) * AdjoinRoot.root _ ^ (l : ℕ) =
            ∑ l, (algebraMap _ (Localization.Away δ) (symplectic_family_condition j l)) • bs l := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [hbs l, Algebra.smul_def]
        rw [this, Module.Basis.repr_sum_self]
        rfl
      have hnorm :
          Algebra.norm (Localization.Away δ) h_eventual_log_bound = algebraMap _ (Localization.Away δ) symplectic_family_condition.det := by
        rw [Algebra.norm_eq_matrix_det bs, h_matrix_def, Matrix.det_transpose, RingHom.map_det]
        rfl
      have kernel_nonzero := unit_ball_coefficient_bounds.algebra_norm_nonzero_via_injective_eval 𝓜 hm1 c h_delta_nonneg flow_relation h_mem_filter h_eventual_log_bound fun Ω _ _ ψ hinj => by
        have is_unit_preserved_under_ring_map := unit_ball_coefficient_bounds.solution_property_preserved_under_ring_hom 𝓜 (WittVector.map (ψ : _ →+* Ω)) h_valuation_prop
        have hc' : (fun g => WittVector.map (ψ : _ →+* Ω)
            (WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (AdjoinRoot (unit_ball_coefficient_bounds.minimal_polynomial_lift 𝓜 hm1 c))) (c
                g))) =
            fun g => WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω) (c g) := by
          funext g
          ext j
          simp only [WittVector.map_coeff, RingHom.coe_coe, AlgHom.commutes]
        rw [hc'] at is_unit_preserved_under_ring_map
        have hP0 := hgen Ω _ _ _ is_unit_preserved_under_ring_map hinj
        have h1 : ψ (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ flow_relation δ) =
            ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun i => WittVector.map (ψ : _ →+* Ω) (flow_relation i)) δ :=
          ev_map_commute ψ flow_relation δ
        rw [hδ, unit_ball_coefficient_bounds.lift_eval_equals_aeval, unit_ball_coefficient_bounds.lift_eval_equals_aeval] at h1
        rw [← h_y_le_u_sq, map_mul, map_pow, h1, ev_map_commute]
        have hu := is_unit_preserved_under_ring_map.1.map (WittVector.constantCoeff (p := p) (R := Ω))
        exact mul_ne_zero (pow_ne_zero _ hu.ne_zero) hP0
      intro h0
      apply kernel_nonzero
      rw [hnorm, h0, map_zero]
    intro h0
    apply det_bound_divisibility
    rw [Matrix.det_eq_sign_charpoly_coeff, ← hχ, h0, mul_zero]
  · intro S _ _ T Θ v existence_special_eigenvector
    obtain ⟨pullback_pos_def_instance, aeval_eq_theta⟩ := h_point_eq S T Θ v existence_special_eigenvector
    have h_singleton_seq : ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ v approximation_admissibility =
        (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (fun g => WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c g)) T 𝓜.dl).coeff 0 ^
          (E * p ^ m) := by
      rw [h_diff_det, map_pow, pullback_pos_def_instance, hδ, unit_ball_coefficient_bounds.lift_eval_equals_aeval]
    have height_bound_bilinear : ∀ i : Fin d, ∑ j, ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ T (symplectic_family_condition i j) * Θ.coeff 0 ^ (j : ℕ) =
        ((mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (fun g => WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c g)) T 𝓜.dl).coeff 0 ^
          (E * p ^ m) *
          ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ v P) * Θ.coeff 0 ^ (i : ℕ) := fun i => by
      rw [← norm_sum_eq_m i S T Θ v existence_special_eigenvector, map_mul, map_pow, aeval_eq_theta]
      ring
    generalize (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous
        (fun g => WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c g)) T 𝓜.dl).coeff 0 ^
        (E * p ^ m) = D
      at height_bound_bilinear h_singleton_seq
    rcases Nat.eq_zero_or_pos d with moller_character_formula | finrank_pos_2
    · have implies_sum_bounds : 𝓜.W = 1 := (Polynomial.Monic.natDegree_eq_zero 𝓜.monic.1).1 moller_character_formula
      have h1 := congrArg (fun z : WittVector p S => z.coeff 0) existence_special_eigenvector.2.1
      simp only [implies_sum_bounds, polynomial_eval_via_hom, Polynomial.eval₂_one, WittVector.one_coeff_zero,
        WittVector.zero_coeff] at h1
      have : Subsingleton S := subsingleton_of_zero_eq_one h1.symm
      exact Subsingleton.elim _ _
    set w' : Fin d → S := fun j => Θ.coeff 0 ^ (j : ℕ) with hw'
    have discrete_gaussian_lattice : (symplectic_family_condition.map (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin s => m + 1) T).toRingHom).mulVec w' =
        (D * ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ v P) • w' := by
      funext i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hw']
      exact height_bound_bilinear i
    have h_charpoly_eval := unit_ball_coefficient_bounds.aeval_eigenvector_scalar _ w' _ discrete_gaussian_lattice
      (symplectic_family_condition.map (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin s => m + 1) T).toRingHom).charpoly
    rw [Matrix.aeval_self_charpoly, Matrix.zero_mulVec, Matrix.charpoly_map] at h_charpoly_eval
    have h0 := congrFun h_charpoly_eval ⟨0, finrank_pos_2⟩
    have hlt : (χ.map (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin s => m + 1) T).toRingHom).natDegree < d + 1 :=
      lt_of_le_of_lt Polynomial.natDegree_map_le
        (by rw [hχ, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; omega)
    rw [← hχ] at h0
    simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul, hw', pow_zero, mul_one] at h0
    rw [Polynomial.eval_eq_sum_range' hlt, Finset.sum_range_succ'] at h0
    simp only [Polynomial.coeff_map, pow_zero, mul_one, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe] at h0
    have hs : ∑ k ∈ Finset.range d,
        ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ T (χ.coeff (k + 1)) * (D * ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ v P) ^ (k + 1) =
        (D * ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ v P) *
          ∑ k ∈ Finset.range d, ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ T (χ.coeff (k + 1)) * (D * ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ v P) ^ k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hP']
    simp only [map_neg, map_mul, map_sum, map_pow, pullback_pos_def_instance, h_singleton_seq]
    linear_combination (-1 : S) * h0 - hs

end Main

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
