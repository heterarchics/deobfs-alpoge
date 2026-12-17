module
public import Proofs.rational_function_persistence
public import Proofs.filter_ideal_witt_vector
public import Proofs.graded_valuation_witt
public import Proofs.witt_hensel_lifting

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.four_distinct_indices
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.V bounded_height_framework.V.height_bound_assembly bounded_height_framework.V.graded_valuation_witt_vectors
  bounded_height_framework.V.graded_valuation_witt_vectors.witt_vector_hensel_filtration bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
open bounded_height_framework.height_bound_implications.Core (presentation_data_descent_data_frobenius_lifting matrix_system_scalar)
open bounded_height_framework.height_bound_implications.rational_point_def (local_chart_data_theta_series_lie_algebra)

private theorem lifting_approximation_theorem (hfix : ode_fixed_point_lipschitz) (hlift : root_existence_lift)
    {γ Φ B : Type} [Fintype Φ] {s : ℕ} (𝓜 : presentation_data_descent_data_frobenius_lifting γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (hH : implicit_function_property 𝓜 I) (hC : nondegeneracy_property 𝓜 I) (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [CharP K p] (n t : ℕ) (c : γ → WittVector p K) (hn : 0 < n) (hc : ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I c) :
    ∃ ρ : triplet_structure p Φ (main_hypotheses_bundle_automorphic_transfer_framework_2 (local_chart_data_theta_series_lie_algebra K n Φ) fun _ : Fin s => n),
      (∀ f, ∀ j < n, ((ρ f).coeff j).coeff 0 = 0 ∧
        ∀ J, ((ρ f).coeff j).coeff J ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (evaluation_bound_witt_vector_hensel_filtration 𝓜 * degree_2 p 1 J)) ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (T ε : triplet_structure p (Fin s) A) (Θ : WittVector p A)
        (v : triplet_structure p Φ A), cone_good_point 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) T Θ v →
        (∀ J : spanning_communicator_condition fun _ : Fin s => n, t ≤ degree_2 p 1 J → ev K _ ε (monomial J 1) = 0) →
        ∃ (tiling_type : WittVector p A) (v' : triplet_structure p Φ A),
          cone_good_point 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) (T + ε) tiling_type v' ∧
          ∀ f, matrix_system_scalar n (v' f) (v f * (1 + WittVector.map
            (eval₂Hom (ev K _ v).toRingHom fun x => (ε x.1.1).coeff x.1.2) (ρ f))) := by
  obtain ⟨fa, fa', fb, algebraic_extension_formally_etale, hC⟩ := hC
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  classical
  set graded_ideal_gen := graded_ideal_generator p (fun _ : Φ => m + 1) K (m + 1) Finset.univ
  have h_nat_degree_le_2 : Monotone graded_ideal_gen.F := valuation_weight_filtration.weighted_flag_monotone _
  set v₀ : triplet_structure p Φ (local_chart_data_theta_series_lie_algebra K (m + 1) Φ) := teichm_ller_lift p (fun _ : Φ => m + 1) K
  set c₀ : γ → WittVector p (local_chart_data_theta_series_lie_algebra K (m + 1) Φ) :=
    fun g => WittVector.map (algebraMap K (local_chart_data_theta_series_lie_algebra K (m + 1) Φ)) (c g) with witt_vector_map
  have hv₀ : ∀ f, v₀ f ∈ (filter_ideal_of_ideal graded_ideal_gen m).F 1 := fun f =>
    (valuation_on_basis_polynomial (p := p) (dep := fun _ : Φ => m + 1) (K := K) (n := m + 1) Finset.univ f m).of_equality
      (by simp)
  have hc₀ : ∀ g, c₀ g ∈ (filter_ideal_of_ideal graded_ideal_gen m).F 1 := fun g =>
    filter_ideal_of_ideal_monotone h_nat_degree_le_2 m zero_le_one (valuation_weight_filtration.coeff_in_filter_scaled.ring_hom_agreement_on_vanishing_elements (S := local_chart_data_theta_series_lie_algebra K (m + 1) Φ) (fun x => by
      rw [MvPolynomial.algebraMap_eq]; exact valuation_weight_filtration.constant_in_flag_zero _ x) (c g))
  have hT₀ : ∀ i, v₀ (𝓜.fr 𝓜.root i) ∈ (filter_ideal_of_ideal graded_ideal_gen m).F 1 := fun i => hv₀ _
  have h_diff_in_ideal : v₀ fa - v₀ fa' ∈ (filter_ideal_of_ideal graded_ideal_gen m).F 1 := sub_mem (hv₀ fa) (hv₀ fa')
  have h_deg : ∀ N : MvPolynomial (Unit ⊕ Fin s) (WittVector p (local_chart_data_theta_series_lie_algebra K (m + 1) Φ)),
      N ∈ (filter_ideal_mv_poly (filter_ideal_of_ideal graded_ideal_gen m) (fun _ : Unit ⊕ Fin s => 0) 0).F (degree_bound_witt_vector_hensel_filtration 𝓜) →
        ∀ a, valuation_weight_filtration.coeff_in_filter_scaled graded_ideal_gen (degree_bound_witt_vector_hensel_filtration 𝓜) m (N.coeff a) := fun N hN a => by
    have := (graded_valuation_membership_iff _ _ _ N).1 hN a
    rwa [zero_mul, add_zero] at this
  obtain ⟨η, hη⟩ := hfix p (local_chart_data_theta_series_lie_algebra K (m + 1) Φ) Unit (Fin s) graded_ideal_gen m (degree_bound_witt_vector_hensel_filtration 𝓜) t
    (fun _ => witness_polynomial_witt_vector_hensel_filtration 𝓜 c₀ (fun i => v₀ (𝓜.fr 𝓜.root i)) (v₀ fa - v₀ fa') (v₀ algebraic_extension_formally_etale)) h_nat_degree_le_2
    (fun _ => h_deg _ (witness_in_filtered_subring 𝓜 (filter_ideal_of_ideal graded_ideal_gen m) (filter_ideal_of_ideal_monotone h_nat_degree_le_2 m) hc₀ hT₀ h_diff_in_ideal
      (hv₀ algebraic_extension_formally_etale)))
    (fun _ a ha => witness_polynomial_membership 𝓜 _ _ _ _ a ha)
  obtain ⟨η', eta_bound⟩ := hfix p (local_chart_data_theta_series_lie_algebra K (m + 1) Φ) Unit (Fin s) graded_ideal_gen m (degree_bound_witt_vector_hensel_filtration 𝓜) t
    (fun _ => derivative_witness_polynomial 𝓜 c₀ (fun i => v₀ (𝓜.fr 𝓜.root i)) (v₀ fb)) h_nat_degree_le_2
    (fun _ => h_deg _ (derivative_witness_in_filtered_subring 𝓜 (filter_ideal_of_ideal graded_ideal_gen m) (filter_ideal_of_ideal_monotone h_nat_degree_le_2 m) hc₀ hT₀ (hv₀ fb)))
    (fun _ a ha => derivative_witness_membership 𝓜 _ _ _ a ha)
  set witt_vec_eq_test := teichm_ller_lift p (fun _ : Fin s => m + 1) (local_chart_data_theta_series_lie_algebra K (m + 1) Φ) with h_witt_equality
  set ring_hom_point_map : WittVector p (local_chart_data_theta_series_lie_algebra K (m + 1) Φ) →+*
      WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 (local_chart_data_theta_series_lie_algebra K (m + 1) Φ) fun _ : Fin s => m + 1) :=
    WittVector.map C with h_rewrite_3
  set ρ : triplet_structure p Φ (main_hypotheses_bundle_automorphic_transfer_framework_2 (local_chart_data_theta_series_lie_algebra K (m + 1) Φ) fun _ : Fin s => m + 1) := fun f => t_pow_r_eq 𝓜 (ring_hom_point_map ∘ c₀)
    (fun i => ring_hom_point_map (v₀ (𝓜.fr 𝓜.root i))) (ring_hom_point_map (v₀ fa - v₀ fa')) (ring_hom_point_map (v₀ fb)) (ring_hom_point_map ∘ v₀) witt_vec_eq_test
    (η ()) (η' ()) f
    with rho_def_2
  refine ⟨ρ, ?_, ?_⟩
  · set Ψ := filter_ideal_mv_poly graded_ideal_gen (finsupp_p_weight p : tree_node_tree_pullback_submodule (fun _ : Fin s => m + 1) → ℕ) (2 * (degree_bound_witt_vector_hensel_filtration 𝓜 : ℤ))
    have hΨ : Monotone Ψ.F := graded_valuation_monotone h_nat_degree_le_2 _ _
    have hC' : ∀ {w γ'}, w ∈ (filter_ideal_of_ideal graded_ideal_gen m).F γ' → ring_hom_point_map w ∈ (filter_ideal_of_ideal Ψ m).F γ' := fun hw j hj => by
      change (ring_hom_point_map _).coeff j ∈ Ψ.F _
      rw [h_rewrite_3, WittVector.map_coeff]; exact constant_in_filtered_subring _ _ (hw j hj)
    have h_filter_ideal_zero : ∀ i, witt_vec_eq_test i ∈ (filter_ideal_of_ideal Ψ m).F 0 := fun i j hj => by
      have h : (witt_vec_eq_test i).coeff j = X ⟨(i, j), Nat.lt_succ_of_le hj⟩ := by simp [h_witt_equality, teichm_ller_lift, hj]
      change (witt_vec_eq_test i).coeff j ∈ Ψ.F _
      rw [h, zero_mul]
      exact var_in_filtration_level h_nat_degree_le_2 _ (by positivity) _
    have h_valuation_cond_3 : ∀ ζ : triplet_structure p Unit (main_hypotheses_bundle_automorphic_transfer_framework_2 (local_chart_data_theta_series_lie_algebra K (m + 1) Φ) fun _ : Fin s => m + 1), (∀ j ≤ m, ∀ J,
        ((ζ ()).coeff j).coeff J ∈ graded_ideal_gen.F (2 * (degree_bound_witt_vector_hensel_filtration 𝓜 : ℤ) * ∑ k, (iterated_power_tower_bounded_height_finiteness p J k : ℤ))) →
          ζ () ∈ (filter_ideal_of_ideal Ψ m).F 0 := fun ζ h j hj J => by
      have hs : (∑ k, (iterated_power_tower_bounded_height_finiteness p J k : ℤ)) = (Finsupp.weight (finsupp_p_weight p) J : ℤ) := by
        rw [← weighted_sum_times_p_identity, Nat.cast_sum]
      have := h j hj J
      rw [hs] at this
      simpa using this
    have h_filter_mem : ∀ f, ρ f ∈ (filter_ideal_of_ideal Ψ m).F (1 + (weighted_degree_witt_vector_hensel_filtration (𝓜.el f) + 1)) := fun f =>
      evaluation_term_filtration_bound 𝓜 (filter_ideal_of_ideal Ψ m) (filter_ideal_of_ideal_monotone hΨ m) (fun g => hC' (hc₀ g)) (fun i => hC' (hT₀ i))
        (hC' h_diff_in_ideal)
        (hC' (hv₀ fb)) (fun f => hC' (hv₀ f)) h_filter_ideal_zero (h_valuation_cond_3 η fun j hj => (hη () j hj).2.1)
        (h_valuation_cond_3 η' fun j hj => (eta_bound () j hj).2.1) f
    set G := neg_p_valuation_filtered p (local_chart_data_theta_series_lie_algebra K (m + 1) Φ) (Fin s) (m + 1) with h_indicator_def
    have htop : ∀ w, w ∈ (filter_ideal_of_ideal (p := p) G m).F 0 := fun w j _ => by
      simpa using poly_in_neg_valuation_filter_zero (w.coeff j)
    set filter_level_ideal_2 := filter_level_ideal (filter_ideal_of_ideal G m) htop (-1)
    have h_u_3 : ∀ i, witt_vec_eq_test i ∈ filter_level_ideal_2 := fun i j hj => coeff_in_neg_valuation_filter i hj
    have h_valuation_ring : ∀ ζ : triplet_structure p Unit (main_hypotheses_bundle_automorphic_transfer_framework_2 (local_chart_data_theta_series_lie_algebra K (m + 1) Φ) fun _ : Fin s => m + 1), (∀ j ≤ m,
        (ζ ()).coeff j ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin s => m + 1) (local_chart_data_theta_series_lie_algebra K (m + 1) Φ) 1 ((p : ℝ) ^ j / p ^ m)) →
          ζ () ∈ filter_level_ideal_2 := fun ζ h j hj => poly_in_neg_valuation_filter_p_pow (h j hj)
    have h_monic_nonvanishing : ∀ f, ρ f ∈ filter_level_ideal_2 := fun f => evaluation_term_in_ideal 𝓜 filter_level_ideal_2 _ _ _ _ _ h_u_3
      (h_valuation_ring η fun j hj => (hη () j hj).1) (h_valuation_ring η' fun j hj => (eta_bound () j hj).1) f
    intro f j hj
    have hj' : j ≤ m := Nat.le_of_lt_succ hj
    have hG : ∀ a ∈ ((ρ f).coeff j).support, p ^ j ≤ Finsupp.weight (finsupp_p_weight p) a := by
      have h1 := h_monic_nonvanishing f j hj'
      have h2 : (ρ f).coeff j ∈ (valuation_weight_filtration.weight_filtration_valuation_weight_filtration (local_chart_data_theta_series_lie_algebra K (m + 1) Φ) fun v : tree_node_tree_pullback_submodule (fun _ : Fin s => m + 1) =>
          -(finsupp_p_weight p v : ℤ)).F (-((p ^ j : ℕ) : ℤ)) := by simpa [h_indicator_def, neg_p_valuation_filtered] using h1
      exact (valuation_weight_filtration.mem_filter_iff_neg_val).1 h2
    have hpj : 0 < p ^ j := pow_pos (Fact.out : p.Prime).pos j
    refine ⟨?_, fun J => ?_⟩
    · by_contra h0
      have := hG 0 (mem_support_iff.2 h0)
      rw [map_zero] at this
      omega
    · by_cases left_kernel_of_one_minus_eps : J ∈ ((ρ f).coeff j).support
      swap
      · rw [notMem_support_iff.1 left_kernel_of_one_minus_eps]; exact zero_mem _
      have hw : ((p ^ j : ℕ) : ℤ) ≤ (Finsupp.weight (finsupp_p_weight p) J : ℤ) := by
        exact_mod_cast hG J left_kernel_of_one_minus_eps
      have h_j_def : (weighted_degree_witt_vector_hensel_filtration (𝓜.el f) : ℤ) ≤
          (Finset.univ.sup fun f => weighted_degree_witt_vector_hensel_filtration (𝓜.el f) : ℕ) := by
        exact_mod_cast Finset.le_sup (f := fun f => weighted_degree_witt_vector_hensel_filtration (𝓜.el f)) (Finset.mem_univ f)
      have hmem : ((ρ f).coeff j).coeff J ∈
          graded_ideal_gen.F ((evaluation_bound_witt_vector_hensel_filtration 𝓜 * Finsupp.weight (finsupp_p_weight p) J : ℕ) : ℤ) := by
        refine h_nat_degree_le_2 ?_ (h_filter_mem f j hj' J)
        push_cast at hw ⊢
        simp only [evaluation_bound_witt_vector_hensel_filtration]
        push_cast
        have e1 := mul_le_mul_of_nonneg_left hw
          (by positivity : (0 : ℤ) ≤ (weighted_degree_witt_vector_hensel_filtration (𝓜.el f) : ℤ) + 2)
        have e2 := mul_le_mul_of_nonneg_right (by linarith : (weighted_degree_witt_vector_hensel_filtration (𝓜.el f) : ℤ) + 2 ≤
          ((Finset.univ.sup fun f => weighted_degree_witt_vector_hensel_filtration (𝓜.el f) : ℕ) : ℤ) + 2)
          (by positivity : (0 : ℤ) ≤ (Finsupp.weight (finsupp_p_weight p) J : ℤ))
        nlinarith
      have h_bound_70 := (valuation_weight_filtration.mem_filter_iff_nat_val (w := indicator_nonneg_real p (m + 1) (Finset.univ : Finset Φ))).1 hmem
      rw [weight_le_submodule_graded_ideal_witt_constructions_2, mem_restrictSupport_iff]
      intro a ha
      have h1 := h_bound_70 a (Finset.mem_coe.1 ha)
      have h2 := weight_function_finsupp_weight (p := p) (dep := fun _ : Φ => m + 1) (n := m + 1) (fun _ => le_rfl)
        Finset.univ a
      have h3 := times_p_eq_weight (p := p) J
      have hind : coefficients_small_mod_p (Finset.univ : Finset Φ) = 1 := funext fun l => by simp [coefficients_small_mod_p]
      rw [hind] at h2
      change degree_2 p 1 a ≤ (evaluation_bound_witt_vector_hensel_filtration 𝓜 : ℝ) * degree_2 p 1 J
      have hpn : (0 : ℝ) < (p : ℝ) ^ (m + 1) := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
      have h4 : (Finsupp.weight (indicator_nonneg_real p (m + 1) (Finset.univ : Finset Φ)) a : ℝ) ≤
          evaluation_bound_witt_vector_hensel_filtration 𝓜 * (Finsupp.weight (finsupp_p_weight p) J : ℝ) := by exact_mod_cast h1
      have h5 : degree_2 p 1 a * (p : ℝ) ^ (m + 1) ≤
          ((evaluation_bound_witt_vector_hensel_filtration 𝓜 : ℝ) * degree_2 p 1 J) * (p : ℝ) ^ (m + 1) := by
        rw [← h2, mul_assoc, h3]
        have : (0 : ℝ) ≤ p := Nat.cast_nonneg p
        nlinarith
      exact le_of_mul_le_mul_right h5 hpn
  · intro A _ _ T ε Θ v hP hε
    rcases subsingleton_or_nontrivial A with hA | hA
    · have : Subsingleton (WittVector p A) :=
        ⟨fun x y => WittVector.ext fun _ => Subsingleton.elim _ _⟩
      exact ⟨Θ, v,
        ⟨isUnit_of_subsingleton _, Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩,
        fun _ _ _ => Subsingleton.elim _ _⟩
    have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
    set combined_param : γ → WittVector p A := fun g => WittVector.map (algebraMap K A) (c g) with hermitian_matrix_eq
    set eval2_hom_fst_eq_aeval : local_chart_data_theta_series_lie_algebra K (m + 1) Φ →+* A := (ev K (fun _ : Φ => m + 1) v).toRingHom with h_analytic_eval_2
    set E : (main_hypotheses_bundle_automorphic_transfer_framework_2 (local_chart_data_theta_series_lie_algebra K (m + 1) Φ) fun _ : Fin s => m + 1) →+* A :=
      eval₂Hom eval2_hom_fst_eq_aeval fun x => (ε x.1.1).coeff x.1.2 with hE
    set tr : WittVector p A →+* TruncatedWittVector p (m + 1) A := WittVector.truncate (m + 1)
    have h_t_mem_invariant : ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I combined_param := fun q hq => by
      have h := congrArg (WittVector.map (algebraMap K A)) (hc q hq)
      rw [map_zero] at h
      rw [← h, aeval_eq_eval₂Hom, aeval_eq_eval₂Hom, ← RingHom.comp_apply, comp_eval₂Hom,
        RingHom.ext_int ((WittVector.map (algebraMap K A)).comp (algebraMap ℤ _)) (algebraMap ℤ _)]
    obtain ⟨-, hinv, bounded_integral_power_and_root, -, -⟩ := hH (WittVector p A) combined_param T Θ v h_t_mem_invariant hP.1 hP.2.1 hP.2.2
    obtain ⟨combined_param_result, hb, he⟩ := hC (WittVector p A) combined_param T Θ v h_t_mem_invariant hP.1 hP.2.1 hP.2.2
    have s1 : ∀ w, WittVector.map E (ring_hom_point_map w) = WittVector.map eval2_hom_fst_eq_aeval w := fun w =>
      WittVector.ext fun j => by simp [hE, h_rewrite_3, WittVector.map_coeff]
    have s2 : ∀ g, WittVector.map eval2_hom_fst_eq_aeval (c₀ g) = combined_param g := fun g =>
      WittVector.ext fun j => by simp [witt_vector_map, hermitian_matrix_eq, h_analytic_eval_2, WittVector.map_coeff]
    have cancellation_mod_three : ∀ f, tr (WittVector.map eval2_hom_fst_eq_aeval (v₀ f)) = tr (v f) := fun f =>
      truncate_map_ev (K := K) (dep := fun _ : Φ => m + 1) v f
    have existence_bound_nat_param : ∀ i, tr (WittVector.map E (witt_vec_eq_test i)) = tr (ε i) := fun i =>
      map_witt_truncate_eq_truncate_eps eval2_hom_fst_eq_aeval ε i
    have e6_weight_finset : tr (v fa) - tr (v fa') = tr Θ := by rw [← map_sub, combined_param_result]
    have h_forall_b_y : ∀ P ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin s => m + 1) (local_chart_data_theta_series_lie_algebra K (m + 1) Φ) 1 t, E P = 0 :=
        fun P hP => by
      rw [P.as_sum, map_sum]
      refine Finset.sum_eq_zero fun J left_kernel_of_one_minus_eps => ?_
      have total_coeff_degree : (t : ℝ) ≤ degree_2 p 1 J := ((mem_restrictSupport_iff _).1 hP) (Finset.mem_coe.2 left_kernel_of_one_minus_eps)
      have h0 := hε J total_coeff_degree
      simp only [ev, aeval_monomial, map_one, one_mul] at h0
      rw [hE, eval₂Hom_monomial, h0, mul_zero]
    have h_house_sum_bound : ∀ x : tree_node_tree_pullback_submodule (fun _ : Fin s => m + 1), IsNilpotent ((ε x.1.1).coeff x.1.2) :=
      coeff_is_nilpotent_under_ev_bound (K := K) ε hε
    have h_support_nonzero : ∀ P : main_hypotheses_bundle_automorphic_transfer_framework_2 (local_chart_data_theta_series_lie_algebra K (m + 1) Φ) (fun _ : Fin s => m + 1), (∀ a ∈ P.support, a ≠ 0) →
        IsNilpotent (E P) := fun P hP => by
      have h_deformation : P ∈ Ideal.span (X '' Set.univ) := mem_ideal_span_X_image.2 fun a ha => by
        obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 (hP a ha)
        exact ⟨i, Set.mem_univ _, by simpa using hi⟩
      have hle : Ideal.span (X '' Set.univ) ≤ (nilradical A).comap E :=
          Ideal.span_le.2 fun _ ⟨x, _, hx⟩ => by
        rw [← hx]
        change E (X x) ∈ nilradical A
        rw [hE, eval₂Hom_X']
        exact mem_nilradical.2 (h_house_sum_bound x)
      exact mem_nilradical.1 (hle h_deformation)
    have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have h_eta_nonneg_2 : IsNilpotent ((WittVector.map E (η ())).coeff 0) := by
      rw [WittVector.map_coeff]
      refine h_support_nonzero _ fun a ha h0 => ?_
      have h := ((mem_restrictSupport_iff _).1 (hη () 0 (Nat.zero_le m)).1) (Finset.mem_coe.2 ha)
      subst h0
      have moller_character_formula : degree_2 p 1 (0 : spanning_communicator_condition fun _ : Fin s => m + 1) = 0 := by simp [degree_2]
      have : (0 : ℝ) < (p : ℝ) ^ 0 / p ^ m := div_pos (by simp) (pow_pos hp0 m)
      simp only [Set.mem_ofPred_eq, moller_character_formula] at h
      linarith
    have valuation_ring_prop : ∀ (ζ : triplet_structure p Unit (main_hypotheses_bundle_automorphic_transfer_framework_2 (local_chart_data_theta_series_lie_algebra K (m + 1) Φ) fun _ : Fin s => m + 1))
        (N : MvPolynomial (Unit ⊕ Fin s) (WittVector p (local_chart_data_theta_series_lie_algebra K (m + 1) Φ))),
        (∀ j ≤ m, (ζ () - eval₂ ring_hom_point_map (Sum.elim ζ witt_vec_eq_test) N).coeff j ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p _ (local_chart_data_theta_series_lie_algebra K (m + 1) Φ) 1 t) →
          tr (WittVector.map E (ζ ())) =
            eval₂Hom ((tr.comp (WittVector.map E)).comp ring_hom_point_map)
              (fun i => (tr.comp (WittVector.map E)) (Sum.elim ζ witt_vec_eq_test i)) N :=
      fun ζ N h => by
        have h1 : tr (WittVector.map E (ζ () - eval₂ ring_hom_point_map (Sum.elim ζ witt_vec_eq_test) N)) = tr 0 :=
          valuation_weight_filtration.witt_truncate_eq_iff.2 fun j hj => by
            rw [WittVector.map_coeff, WittVector.zero_coeff]; exact h_forall_b_y _ (h j hj)
        rw [map_sub, map_sub, map_zero, sub_eq_zero] at h1
        rw [h1, ← comp_eval₂Hom]
        rfl
    have h_trace_eq_2 : tr (WittVector.map E (η ())) = tr (-v algebraic_extension_formally_etale * (poly_eval_via_split_hom combined_param (fun i => T i + ε i)
        (Θ + WittVector.map E (η ())) 𝓜.W - poly_eval_via_split_hom combined_param T Θ 𝓜.W -
        poly_eval_via_split_hom combined_param T Θ (Polynomial.derivative 𝓜.W) * WittVector.map E (η ()))) := by
      rw [valuation_ring_prop η _ fun j hj => (hη () j hj).2.2, witness_eval2_hom_formula]
      simp only [map_mul, map_neg, map_sub, map_add, map_aeval_poly_commutes, Function.comp_def,
        RingHom.comp_apply, Sum.elim_inl, Sum.elim_inr, s1, s2, cancellation_mod_three, existence_bound_nat_param, bounded_integral_power_and_root, e6_weight_finset]
    have tr_witt_map : tr (WittVector.map E (η' ())) = tr (-v fb * (eval_at_derivation combined_param (fun i => T i + ε i) 𝓜.dl -
        eval_at_derivation combined_param T 𝓜.dl) * (v fb + WittVector.map E (η' ()))) := by
      rw [valuation_ring_prop η' _ fun j hj => (eta_bound () j hj).2.2, derivative_witness_eval2_hom_formula]
      simp only [map_mul, map_neg, map_sub, map_add, aeval_map_eval, Function.comp_def,
        RingHom.comp_apply, Sum.elim_inl, Sum.elim_inr, s1, s2, cancellation_mod_three, existence_bound_nat_param, bounded_integral_power_and_root]
    have h_rho_eval_nonzero : ∀ f, tr (WittVector.map E (ρ f)) = tr (t_pow_r_eq 𝓜 combined_param T Θ (v fb) v ε
        (WittVector.map E (η ())) (WittVector.map E (η' ())) f) := fun f => by
      simp only [rho_def_2, evaluation_term_ring_hom_commutes, Function.comp_def, s1, s2, cancellation_mod_three, existence_bound_nat_param, bounded_integral_power_and_root, map_sub, e6_weight_finset]
    obtain ⟨tiling_type, v', hP', q_exists⟩ := hensel_lemma_witt_vector 𝓜 hlift m fb algebraic_extension_formally_etale hP hinv hb he
      (fun i => h_house_sum_bound ⟨(i, 0), Nat.succ_pos m⟩) h_eta_nonneg_2 h_trace_eq_2 tr_witt_map
    refine ⟨tiling_type, v', hP', fun f => ?_⟩
    have h := q_exists f
    rw [equiv_truncate_iff] at h ⊢
    rw [h, map_mul, map_mul, map_add, map_add, map_one, h_rho_eval_nonzero]

private theorem degree_bound_under_condition {σ : Type} {g : ℕ} {a : Polynomial (MvPolynomial σ ℤ)}
    (h : bounded_univariate_poly_of_mv g a) : weighted_degree_witt_vector_hensel_filtration a ≤ 2 * g :=
  Finset.sup_le fun k hk => by
    have h1 := (h.2 k).1
    have h2 := Polynomial.le_natDegree_of_mem_supp k hk
    have h3 := h.1
    omega

private theorem derivative_degree_bound_number_field_approximation_and_witt_vectors {σ : Type} {g : ℕ}
    {a : Polynomial (MvPolynomial σ ℤ)} (h : bounded_univariate_poly_of_mv g a) :
    weighted_degree_witt_vector_hensel_filtration (Polynomial.derivative a) ≤ 2 * g :=
  Finset.sup_le fun k hk => by
    have kernel_nonzero : a.coeff (k + 1) ≠ 0 := fun h0 => by
      simp [Polynomial.mem_support_iff, Polynomial.coeff_derivative, h0] at hk
    have h1 : ((Polynomial.derivative a).coeff k).totalDegree ≤ g := by
      rw [Polynomial.coeff_derivative]
      refine (totalDegree_mul _ _).trans ?_
      have : ((k : MvPolynomial σ ℤ) + 1) = C ((k : ℤ) + 1) := by simp
      rw [this, totalDegree_C, add_zero]
      exact (h.2 (k + 1)).1
    have h2 := Polynomial.le_natDegree_of_ne_zero kernel_nonzero
    have h3 := h.1
    omega

private theorem system_complexity_bound {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s g : ℕ}
    {𝓜 : presentation_data_descent_data_frobenius_lifting γ s Φ B} (h : system_size_bound g 𝓜) : evaluation_bound_witt_vector_hensel_filtration 𝓜 ≤ 6 * g + 6 := by
  obtain ⟨-, hdl, hW, slope_eq_lambda, -⟩ := h
  have he : Finset.univ.sup (fun f => weighted_degree_witt_vector_hensel_filtration (𝓜.el f)) ≤ 2 * g :=
    Finset.sup_le fun f _ => degree_bound_under_condition (slope_eq_lambda f)
  have hf : degree_bound_witt_vector_hensel_filtration 𝓜 ≤ 2 * g + 2 := by
    have := degree_bound_under_condition hW
    have := derivative_degree_bound_number_field_approximation_and_witt_vectors hW
    have := hdl.1
    simp only [degree_bound_witt_vector_hensel_filtration]
    omega
  simp only [evaluation_bound_witt_vector_hensel_filtration]
  omega

private theorem growth_function_lower_bound_number_field_approximation_and_witt_vectors_2 {a : ℕ} {G G' : ℕ → ℕ} (hG : matrix_reduction_relation a G G') (g : ℕ) :
    6 * g + 6 ≤ G' g := by
  obtain ⟨⟨hmono, h_growth_axioms⟩, is_match_at⟩ := hG
  have h_poly_ineq_2 : ∀ b, (b + 2) ^ 3 ≤ G b := fun b => by
    refine le_trans ?_ (h_growth_axioms b)
    have h3 : 3 ≤ (a + 10) ^ 2 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (a + 10))
    calc (b + 2) ^ 3 ≤ (a + b + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h3
  have hle : ∀ b, b ≤ G b := fun b =>
    (le_trans (by omega) (Nat.le_self_pow (by norm_num) (b + 2))).trans (h_poly_ineq_2 b)
  have h_g_le_g_prime_2 : G^[1] g ≤ G^[9] g := hmono.monotone_iterate_of_le_map (hle g) (by norm_num)
  have coefficients_realizable_as_mvpolynomials : 6 * g + 6 ≤ (g + 2) ^ 3 := by
    ring_nf; nlinarith [Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2)]
  calc 6 * g + 6 ≤ (g + 2) ^ 3 := coefficients_realizable_as_mvpolynomials
    _ ≤ G g := h_poly_ineq_2 g
    _ = G^[1] g := rfl
    _ ≤ G^[9] g := h_g_le_g_prime_2
    _ ≤ G' g := is_match_at g

theorem hypothesis_bundle_number_field_approximation_and_witt_vectors.auxiliary_polynomial_vanishing_implies_perturbation_approximation : torus_chart_compatibility perturbation_approximation_property_teichmuller_lift_construction := by
  intro a G G' hG γ Φ B _ _ _ s 𝓜 I g hH hC hB
  exact ⟨evaluation_bound_witt_vector_hensel_filtration 𝓜, (system_complexity_bound hB).trans (growth_function_lower_bound_number_field_approximation_and_witt_vectors_2 hG g),
    lifting_approximation_theorem main_result_instance_graded_valuation_witt_vectors root_existence_lift.witt_vector_hensel_lemma_witt_vector_hensel_iteration 𝓜 I hH hC⟩

end bounded_height_framework.V.four_distinct_indices
