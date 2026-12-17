import Proofs.teichmuller_lift_bounds
import Proofs.growth_function_bounds
import Proofs.witt_vector_filtration_6

noncomputable section
namespace multivariate_polynomial_homogeneous.height_bound_main

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial hensel_lifting_filtration number_field_height_closure

theorem approximation_extension_with_coefficient_control (hfix : lifting_coefficient_bound)
    {γ Φ B : Type} [Fintype Φ] {s : ℕ} (𝓜 : recursive_system_structure γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (hH : root_system_properties_multivariate_polynomial_homogeneous 𝓜 I) (hC : existence_of_special_elements_multivariate_polynomial_homogeneous 𝓜 I) (p : ℕ) [Fact p.Prime] (K : Type)
    [Field K] [CharP K p] (n t : ℕ) (c : γ → WittVector p K) (hn : 0 < n)
    (hc : ideal_vanishes_at_point_multivariate_polynomial_homogeneous I c) :
    ∃ ρ : witt_vector_family p Φ (computable_with_exp_bound (witt_polynomial_ring K n Φ) fun _ : Fin s => n),
      (∀ f, ∀ j < n, ((ρ f).coeff j).coeff 0 = 0 ∧
        ∀ J, ((ρ f).coeff j).coeff J ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (evaluation_bound_witt_vector_hensel_filtration 𝓜 * field_extension_degree p 1 J)) ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (T ε : witt_vector_family p (Fin s) A) (Θ : WittVector p A)
        (v : witt_vector_family p Φ A), is_solution_def 𝓜
            (fun g => WittVector.map (algebraMap K A) (c g)) T Θ v →
        (∀ J : grid_index_type fun _ : Fin s => n, t ≤ field_extension_degree p 1 J → ev K _ ε (monomial J 1) = 0) →
        ∃ (tiling_type : WittVector p A) (v' : witt_vector_family p Φ A),
          is_solution_def 𝓜
              (fun g => WittVector.map (algebraMap K A) (c g)) (T + ε) tiling_type v' ∧
          ∀ f, witt_vector_prefix_eq n (v' f) (v f * (1 + WittVector.map
            (eval₂Hom (ev K _ v).toRingHom fun x => (ε x.1.1).coeff x.1.2) (ρ f))) := by
  obtain ⟨fa, fa', fb, algebraic_extension_formally_etale, hC⟩ := hC
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  classical
  set graded_ideal_gen := graded_ideal_generator p (fun _ : Φ => m + 1) K (m + 1) Finset.univ
  have h_nat_degree_le : Monotone graded_ideal_gen.F := valuation_weight_filtration.weight_filtration_monotone _
  set v₀ : witt_vector_family p Φ (witt_polynomial_ring K (m + 1) Φ) := teichm_ller_lift p (fun _ : Φ => m + 1) K
  set c₀ : γ → WittVector p (witt_polynomial_ring K (m + 1) Φ) :=
    fun g => WittVector.map (algebraMap K (witt_polynomial_ring K (m + 1) Φ)) (c g) with witt_vector_map
  have hv₀ : ∀ f, v₀ f ∈ (filter_ideal_of_ideal graded_ideal_gen m).F 1 := fun f =>
    (graded_ideal_coefficient_property (p := p) (dep := fun _ : Φ => m + 1) (K := K) (n := m + 1) Finset.univ f m).approx_eq_gamma
      (by simp)
  have hc₀ : ∀ g, c₀ g ∈ (filter_ideal_of_ideal graded_ideal_gen m).F 1 := fun g =>
    filter_ideal_of_ideal_monotone h_nat_degree_le m zero_le_one (valuation_weight_filtration.coeff_in_filter_scaled.card_le_pow_self (S := witt_polynomial_ring K (m + 1) Φ) (fun x => by
      rw [MvPolynomial.algebraMap_eq]; exact valuation_weight_filtration.constant_in_weight_filtration_zero _ x) (c g))
  have hT₀ : ∀ i, v₀ (𝓜.fr 𝓜.root i) ∈ (filter_ideal_of_ideal graded_ideal_gen m).F 1 := fun i => hv₀ _
  have h_diff_in_ideal : v₀ fa - v₀ fa' ∈ (filter_ideal_of_ideal graded_ideal_gen m).F 1 := sub_mem (hv₀ fa) (hv₀ fa')
  have h_deg : ∀ N : MvPolynomial (Unit ⊕ Fin s) (WittVector p (witt_polynomial_ring K (m + 1) Φ)),
      N ∈ (filtration_from_ball (filter_ideal_of_ideal graded_ideal_gen m) 0).F (filtration_degree_bound 𝓜) →
        ∀ a, valuation_weight_filtration.coeff_in_filter_scaled graded_ideal_gen (filtration_degree_bound 𝓜) m (N.coeff a) := fun N hN a => by
    have := graded_valuation_membership_iff.1 hN a
    rwa [AddMonoidHom.zero_apply, add_zero] at this
  obtain ⟨η, hη⟩ := hfix p (witt_polynomial_ring K (m + 1) Φ) Unit (Fin s) graded_ideal_gen m (filtration_degree_bound 𝓜) t
    (fun _ => w_error_term 𝓜 c₀ (fun i => v₀ (𝓜.fr 𝓜.root i)) (v₀ fa - v₀ fa') (v₀ algebraic_extension_formally_etale)) h_nat_degree_le
    (fun _ => h_deg _ (w_error_term_filtration_bound 𝓜 (filter_ideal_of_ideal graded_ideal_gen m) (filter_ideal_of_ideal_monotone h_nat_degree_le m) hc₀ hT₀ h_diff_in_ideal
      (hv₀ algebraic_extension_formally_etale)))
    (fun _ a ha => w_error_term_in_ideal 𝓜 _ _ _ _ a ha)
  obtain ⟨η', eta_bound⟩ := hfix p (witt_polynomial_ring K (m + 1) Φ) Unit (Fin s) graded_ideal_gen m (filtration_degree_bound 𝓜) t
    (fun _ => dl_error_term 𝓜 c₀ (fun i => v₀ (𝓜.fr 𝓜.root i)) (v₀ fb)) h_nat_degree_le
    (fun _ => h_deg _ (dl_error_term_filtration_bound 𝓜 (filter_ideal_of_ideal graded_ideal_gen m) (filter_ideal_of_ideal_monotone h_nat_degree_le m) hc₀ hT₀
      (hv₀ fb)))
    (fun _ a ha => dl_error_term_in_ideal 𝓜 _ _ _ a ha)
  set witt_vec_eq_test := teichm_ller_lift p (fun _ : Fin s => m + 1) (witt_polynomial_ring K (m + 1) Φ) with h_witt_equality
  set ring_hom_point_map : WittVector p (witt_polynomial_ring K (m + 1) Φ) →+*
      WittVector p (computable_with_exp_bound (witt_polynomial_ring K (m + 1) Φ) fun _ : Fin s => m + 1) :=
    WittVector.map C with h_rewrite
  set ρ : witt_vector_family p Φ (computable_with_exp_bound (witt_polynomial_ring K (m + 1) Φ) fun _ : Fin s => m + 1) := fun f =>
    density_x 𝓜 (ring_hom_point_map ∘ c₀) (fun i => ring_hom_point_map (v₀ (𝓜.fr 𝓜.root i))) (ring_hom_point_map (v₀ fa - v₀ fa'))
      (ring_hom_point_map (v₀ fb)) (ring_hom_point_map ∘ v₀) witt_vec_eq_test (η ()) (η' ()) f with rho_def
  refine ⟨ρ, ?_, ?_⟩
  · set Ψ := filtration_from_ball graded_ideal_gen ((2 * (filtration_degree_bound 𝓜 : ℤ)) •
      Finsupp.weight (weight_of_element p : tree_node_tree_pullback_submodule (fun _ : Fin s => m + 1) → ℤ))
    have hΨ : Monotone Ψ.F := transformed_filter_monotone h_nat_degree_le _
    have hC' : ∀ {w γ'}, w ∈ (filter_ideal_of_ideal graded_ideal_gen m).F γ' → ring_hom_point_map w ∈ (filter_ideal_of_ideal Ψ m).F γ' :=
        fun hw j hj => by
      change (ring_hom_point_map _).coeff j ∈ Ψ.F _
      rw [h_rewrite, WittVector.map_coeff]; exact transformed_filter_membership _ (hw j hj)
    have h_filter_ideal_zero : ∀ i, witt_vec_eq_test i ∈ (filter_ideal_of_ideal Ψ m).F 0 := fun i j hj => by
      have h : (witt_vec_eq_test i).coeff j = X ⟨(i, j), Nat.lt_succ_of_le hj⟩ := by simp [h_witt_equality, teichm_ller_lift, hj]
      change (witt_vec_eq_test i).coeff j ∈ Ψ.F _
      rw [h, zero_mul]
      refine hΨ (neg_nonpos.2 ?_) (transformed_filter_contains_scaled_element _ (neg_add_cancel _))
      rw [AddMonoidHom.smul_apply, smul_eq_mul]
      exact mul_nonneg (by positivity) (p_weight_nonneg _)
    have h_valuation_cond_2 : ∀ ζ : witt_vector_family p Unit (computable_with_exp_bound (witt_polynomial_ring K (m + 1) Φ) fun _ : Fin s => m + 1),
        (∀ j ≤ m, ∀ J,
          ((ζ ()).coeff j).coeff J ∈ graded_ideal_gen.F (2 * (filtration_degree_bound 𝓜 : ℤ) * ∑ k, (level_weight p J k : ℤ))) →
          ζ () ∈ (filter_ideal_of_ideal Ψ m).F 0 := fun ζ h j hj J => by
      have hs : (∑ k, (level_weight p J k : ℤ)) = Finsupp.weight (weight_of_element p) J :=
        (weight_eq_sum_coeff J).symm
      have := h j hj J
      rw [hs] at this
      simpa using this
    have h_filter_mem : ∀ f, ρ f ∈ (filter_ideal_of_ideal Ψ m).F (1 + (weighted_degree_witt_vector_hensel_filtration (𝓜.el f) + 1)) := fun f =>
      combined_error_filtration_bound 𝓜 (filter_ideal_of_ideal Ψ m) (filter_ideal_of_ideal_monotone hΨ m) (fun g => hC' (hc₀ g))
        (fun i => hC' (hT₀ i)) (hC' h_diff_in_ideal) (hC' (hv₀ fb)) (fun f => hC' (hv₀ f)) h_filter_ideal_zero
        (h_valuation_cond_2 η fun j hj => (hη () j hj).2.1) (h_valuation_cond_2 η' fun j hj => (eta_bound () j hj).2.1) f
    set G := neg_weighted_filtration p (witt_polynomial_ring K (m + 1) Φ) (Fin s) (m + 1) with h_indicator_def
    have htop : ∀ w, w ∈ (filter_ideal_of_ideal (p := p) G m).F 0 := fun w j _ => by
      simpa using witt_vector_in_zero_filtration (w.coeff j)
    set filter_level_ideal_2 := filter_level_ideal (filter_ideal_of_ideal G m) htop (-1)
    have h_u : ∀ i, witt_vec_eq_test i ∈ filter_level_ideal_2 := fun i j hj => ghost_component_in_filtration i hj
    have h_valuation_ring : ∀ ζ : witt_vector_family p Unit (computable_with_exp_bound (witt_polynomial_ring K (m + 1) Φ) fun _ : Fin s => m + 1),
        (∀ j ≤ m, (ζ ()).coeff j ∈
          weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin s => m + 1) (witt_polynomial_ring K (m + 1) Φ) 1 ((p : ℝ) ^ j / p ^ m)) →
          ζ () ∈ filter_level_ideal_2 := fun ζ h j hj => witt_vector_in_filtration_from_height_bound (h j hj)
    have h_monic_nonvanishing : ∀ f, ρ f ∈ filter_level_ideal_2 := fun f => combined_error_in_ideal 𝓜 filter_level_ideal_2 _ _ _ _ _ h_u
      (h_valuation_ring η fun j hj => (hη () j hj).1) (h_valuation_ring η' fun j hj => (eta_bound () j hj).1) f
    intro f j hj
    have hj' : j ≤ m := Nat.le_of_lt_succ hj
    have hG : ∀ a ∈ ((ρ f).coeff j).support,
        ((p ^ j : ℕ) : ℤ) ≤ Finsupp.weight (weight_of_element p) a := by
      have h1 := h_monic_nonvanishing f j hj'
      have h2 : (ρ f).coeff j ∈ (valuation_weight_filtration.weight_filtration_valuation_weight_filtration (witt_polynomial_ring K (m + 1) Φ)
          fun v : tree_node_tree_pullback_submodule (fun _ : Fin s => m + 1) => -weight_of_element p v).F (-((p ^ j : ℕ) : ℤ)) := by
        simpa [h_indicator_def, neg_weighted_filtration] using h1
      intro a ha
      have h3 := valuation_weight_filtration.weight_filtration_mem_iff.1 h2 a ha
      simp only [Finsupp.weight_apply, Finsupp.sum, smul_neg, Finset.sum_neg_distrib,
        neg_le_neg_iff] at h3
      simpa [Finsupp.weight_apply, Finsupp.sum] using h3
    have hpj : 0 < p ^ j := pow_pos (Fact.out : p.Prime).pos j
    refine ⟨?_, fun J => ?_⟩
    · by_contra h0
      have := hG 0 (mem_support_iff.2 h0)
      rw [map_zero] at this
      omega
    · by_cases left_kernel_of_one_minus_eps : J ∈ ((ρ f).coeff j).support
      swap
      · rw [notMem_support_iff.1 left_kernel_of_one_minus_eps]; exact zero_mem _
      have hw : ((p ^ j : ℕ) : ℤ) ≤ Finsupp.weight (weight_of_element p) J := hG J left_kernel_of_one_minus_eps
      have h_j_def : (weighted_degree_witt_vector_hensel_filtration (𝓜.el f) : ℤ) ≤
          (Finset.univ.sup fun f => weighted_degree_witt_vector_hensel_filtration (𝓜.el f) : ℕ) := by
        exact_mod_cast Finset.le_sup (f := fun f => weighted_degree_witt_vector_hensel_filtration (𝓜.el f)) (Finset.mem_univ f)
      have hmem : ((ρ f).coeff j).coeff J ∈
          graded_ideal_gen.F ((evaluation_bound_witt_vector_hensel_filtration 𝓜 : ℤ) * Finsupp.weight (weight_of_element p) J) := by
        refine h_nat_degree_le ?_ (h_filter_mem f j hj' J)
        push_cast at hw ⊢
        simp only [evaluation_bound_witt_vector_hensel_filtration, Pi.smul_apply, smul_eq_mul]
        push_cast
        have e1 := mul_le_mul_of_nonneg_left hw
          (by positivity : (0 : ℤ) ≤ (weighted_degree_witt_vector_hensel_filtration (𝓜.el f) : ℤ) + 2)
        have e2 := mul_le_mul_of_nonneg_right
          (by linarith : (weighted_degree_witt_vector_hensel_filtration (𝓜.el f) : ℤ) + 2 ≤
          ((Finset.univ.sup fun f => weighted_degree_witt_vector_hensel_filtration (𝓜.el f) : ℕ) : ℤ) + 2)
          (p_weight_nonneg (p := p) J)
        nlinarith
      have h_bound_30 := valuation_weight_filtration.weight_filtration_mem_iff.1 hmem
      rw [weight_le_submodule_graded_ideal_witt_constructions_2, mem_restrictSupport_iff]
      intro a ha
      have h1 : (Finsupp.weight (weight_exponent_function p (m + 1) (Finset.univ : Finset Φ)) a : ℝ) ≤
          evaluation_bound_witt_vector_hensel_filtration 𝓜 * (Finsupp.weight (weight_of_element p) J : ℝ) := by
        have hc : Finsupp.weight (fun v => (weight_exponent_function p (m + 1) (Finset.univ : Finset Φ) v : ℤ)) a =
            (Finsupp.weight (weight_exponent_function p (m + 1) (Finset.univ : Finset Φ)) a : ℤ) := by
          simp [Finsupp.weight_apply, Finsupp.sum]
        exact_mod_cast hc.symm.le.trans (h_bound_30 a (Finset.mem_coe.1 ha))
      have h2 := weight_finsupp_identity (p := p) (dep := fun _ : Φ => m + 1) (n := m + 1) (fun _ => le_rfl)
        Finset.univ a
      rw [show indicator_function_graded_ideal_witt_constructions (Finset.univ : Finset Φ) = 1 from funext fun l => by simp [indicator_function_graded_ideal_witt_constructions]] at h2
      change field_extension_degree p 1 a ≤ (evaluation_bound_witt_vector_hensel_filtration 𝓜 : ℝ) * field_extension_degree p 1 J
      refine le_of_mul_le_mul_right ?_ (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) (m + 1))
      rw [← h2, mul_assoc, p_pow_relation, mul_comm (p : ℝ), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg p)
  · intro A _ _ T ε Θ v hP hε
    rcases subsingleton_or_nontrivial A with hA | hA
    · have : Subsingleton (WittVector p A) :=
        ⟨fun x y => WittVector.ext fun _ => Subsingleton.elim _ _⟩
      exact ⟨Θ, v,
        ⟨isUnit_of_subsingleton _, Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩,
        fun _ _ _ => Subsingleton.elim _ _⟩
    have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
    set derived_natural_number : γ → WittVector p A := fun g => WittVector.map (algebraMap K A) (c g) with hermitian_matrix_eq
    set analytic_on_eval : witt_polynomial_ring K (m + 1) Φ →+* A := (ev K (fun _ : Φ => m + 1) v).toRingHom with h_analytic_eval
    set E : (computable_with_exp_bound (witt_polynomial_ring K (m + 1) Φ) fun _ : Fin s => m + 1) →+* A :=
      eval₂Hom analytic_on_eval fun x => (ε x.1.1).coeff x.1.2 with hE
    set tr : WittVector p A →+* TruncatedWittVector p (m + 1) A := WittVector.truncate (m + 1)
    have h_t_mem_invariant : ideal_vanishes_at_point_multivariate_polynomial_homogeneous I derived_natural_number := fun q hq => by
      have h := congrArg (WittVector.map (algebraMap K A)) (hc q hq)
      rw [map_zero] at h
      rw [← h, aeval_eq_eval₂Hom, aeval_eq_eval₂Hom, ← RingHom.comp_apply, comp_eval₂Hom,
        RingHom.ext_int ((WittVector.map (algebraMap K A)).comp (algebraMap ℤ _)) (algebraMap ℤ _)]
    obtain ⟨-, hinv, bounded_integral_power_and_root, -, -⟩ := hH (WittVector p A) derived_natural_number T Θ v h_t_mem_invariant hP.1 hP.2.1 hP.2.2
    obtain ⟨combined_param_result, hb, he⟩ := hC (WittVector p A) derived_natural_number T Θ v h_t_mem_invariant hP.1 hP.2.1 hP.2.2
    have s1 : ∀ w, WittVector.map E (ring_hom_point_map w) = WittVector.map analytic_on_eval w := fun w =>
      WittVector.ext fun j => by simp [hE, h_rewrite, WittVector.map_coeff]
    have s2 : ∀ g, WittVector.map analytic_on_eval (c₀ g) = derived_natural_number g := fun g =>
      WittVector.ext fun j => by simp [witt_vector_map, hermitian_matrix_eq, h_analytic_eval, WittVector.map_coeff]
    have main_theorem_chain_2_main_implication_chains : ∀ f, tr (WittVector.map analytic_on_eval (v₀ f)) = tr (v f) := fun f =>
      truncate_map_ev_teichmuller (K := K) (dep := fun _ : Φ => m + 1) v f
    have main_theorem_chain_3_main_implication_chains : ∀ i, tr (WittVector.map E (witt_vec_eq_test i)) = tr (ε i) := fun i =>
      truncate_map_witt_polynomial_eq_truncate_eval analytic_on_eval ε i
    have hypotheses_implication_chain : tr (v fa) - tr (v fa') = tr Θ := by rw [← map_sub, combined_param_result]
    have h_forall_b_y : ∀ P ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin s => m + 1) (witt_polynomial_ring K (m + 1) Φ) 1 t, E P = 0 :=
        fun P hP => by
      rw [P.as_sum, map_sum]
      refine Finset.sum_eq_zero fun J left_kernel_of_one_minus_eps => ?_
      have total_coeff_degree : (t : ℝ) ≤ field_extension_degree p 1 J := ((mem_restrictSupport_iff _).1 hP) (Finset.mem_coe.2 left_kernel_of_one_minus_eps)
      have h0 := hε J total_coeff_degree
      simp only [ev, aeval_monomial, map_one, one_mul] at h0
      rw [hE, eval₂Hom_monomial, h0, mul_zero]
    have h_house_sum_bound : ∀ x : tree_node_tree_pullback_submodule (fun _ : Fin s => m + 1), IsNilpotent ((ε x.1.1).coeff x.1.2) :=
      coeff_is_nilpotent_under_height_condition (K := K) ε hε
    have h_support_nonzero : ∀ P : computable_with_exp_bound (witt_polynomial_ring K (m + 1) Φ) (fun _ : Fin s => m + 1),
        (∀ a ∈ P.support, a ≠ 0) → IsNilpotent (E P) := fun P hP => by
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
      have moller_character_formula : field_extension_degree p 1 (0 : grid_index_type fun _ : Fin s => m + 1) = 0 := by simp [field_extension_degree]
      have : (0 : ℝ) < (p : ℝ) ^ 0 / p ^ m := div_pos (by simp) (pow_pos hp0 m)
      simp only [Set.mem_ofPred_eq, moller_character_formula] at h
      linarith
    have valuation_ring_prop : ∀ (ζ : witt_vector_family p Unit (computable_with_exp_bound (witt_polynomial_ring K (m + 1) Φ) fun _ : Fin s => m + 1))
        (N : MvPolynomial (Unit ⊕ Fin s) (WittVector p (witt_polynomial_ring K (m + 1) Φ))),
        (∀ j ≤ m,
          (ζ () - eval₂ ring_hom_point_map (Sum.elim ζ witt_vec_eq_test) N).coeff j ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p _ (witt_polynomial_ring K (m + 1) Φ) 1 t) →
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
    have h_trace_eq : tr (WittVector.map E (η ())) = tr (-v algebraic_extension_formally_etale *
        (polynomial_eval_via_hom derived_natural_number (fun i => T i + ε i) (Θ + WittVector.map E (η ())) 𝓜.W -
          polynomial_eval_via_hom derived_natural_number T Θ 𝓜.W -
          polynomial_eval_via_hom derived_natural_number T Θ (Polynomial.derivative 𝓜.W) * WittVector.map E (η ()))) := by
      rw [valuation_ring_prop η _ fun j hj => (hη () j hj).2.2, w_error_term_eval2_formula]
      simp only [map_mul, map_neg, map_sub, map_add, map_aeval_eq_aeval, Function.comp_def,
        RingHom.comp_apply, Sum.elim_inl, Sum.elim_inr, s1, s2, main_theorem_chain_2_main_implication_chains, main_theorem_chain_3_main_implication_chains, bounded_integral_power_and_root, hypotheses_implication_chain]
    have tr_witt_map : tr (WittVector.map E (η' ())) = tr (-v fb *
        (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous derived_natural_number (fun i => T i + ε i) 𝓜.dl - mv_polynomial_eval_hom_multivariate_polynomial_homogeneous derived_natural_number T 𝓜.dl) *
          (v fb + WittVector.map E (η' ()))) := by
      rw [valuation_ring_prop η' _ fun j hj => (eta_bound () j hj).2.2, dl_error_term_eval2_formula]
      simp only [map_mul, map_neg, map_sub, map_add, map_rename_eq_rename_map, Function.comp_def,
        RingHom.comp_apply, Sum.elim_inl, Sum.elim_inr, s1, s2, main_theorem_chain_2_main_implication_chains, main_theorem_chain_3_main_implication_chains, bounded_integral_power_and_root]
    have h_rho_eval_nonzero : ∀ f, tr (WittVector.map E (ρ f)) = tr (density_x 𝓜 derived_natural_number T Θ (v fb) v ε
        (WittVector.map E (η ())) (WittVector.map E (η' ())) f) := fun f => by
      simp only [rho_def, combined_error_ring_hom_commutes, Function.comp_def, s1, s2, main_theorem_chain_2_main_implication_chains, main_theorem_chain_3_main_implication_chains, bounded_integral_power_and_root, map_sub, hypotheses_implication_chain]
    obtain ⟨tiling_type, v', hP', q_exists⟩ := witt_vector_deformation_existence 𝓜 m fb algebraic_extension_formally_etale hP hinv hb he
      (fun i => h_house_sum_bound ⟨(i, 0), Nat.succ_pos m⟩) h_eta_nonneg_2 h_trace_eq tr_witt_map
    refine ⟨tiling_type, v', hP', fun f => ?_⟩
    have h := q_exists f
    rw [witt_vector_equiv_truncate] at h ⊢
    rw [h, map_mul, map_mul, map_add, map_add, map_one, h_rho_eval_nonzero]

private theorem degree_bound_of_polynomial {σ : Type} {g : ℕ}
    {a : Polynomial (MvPolynomial σ ℤ)} (h : bounded_height_framework.V.algebraic_independence_bounding.bounded_univariate_poly_of_mv g a) :
    weighted_degree_witt_vector_hensel_filtration a ≤ 2 * g :=
  Finset.sup_le fun k hk => by
    have h1 := (h.2 k).1
    have h2 := Polynomial.le_natDegree_of_mem_supp k hk
    have h3 := h.1
    omega

private theorem derivative_degree_bound_height_bound_main_2 {σ : Type} {g : ℕ}
    {a : Polynomial (MvPolynomial σ ℤ)} (h : bounded_height_framework.V.algebraic_independence_bounding.bounded_univariate_poly_of_mv g a) :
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

theorem complexity_bound_of_system {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s g : ℕ}
    {𝓜 : recursive_system_structure γ s Φ B} (h : height_bounded_system g 𝓜) :
    evaluation_bound_witt_vector_hensel_filtration 𝓜 ≤ 6 * g + 6 := by
  obtain ⟨-, hdl, hW, slope_eq_lambda, -⟩ := h
  have he : Finset.univ.sup (fun f => weighted_degree_witt_vector_hensel_filtration (𝓜.el f)) ≤ 2 * g :=
    Finset.sup_le fun f _ => degree_bound_of_polynomial (slope_eq_lambda f)
  have hf : filtration_degree_bound 𝓜 ≤ 2 * g + 2 := by
    have := degree_bound_of_polynomial hW
    have := derivative_degree_bound_height_bound_main_2 hW
    have := hdl.1
    simp only [filtration_degree_bound]
    omega
  simp only [evaluation_bound_witt_vector_hensel_filtration]
  omega

private theorem lift_growth_lower_bound_height_bound_main_2 {G G' : ℕ → ℕ} (hG : bounded_height_framework.V.algebraic_independence_bounding.Lift G G') (g : ℕ) :
    6 * g + 6 ≤ G' g := by
  have h1 := growth_lower_bounds.g_lower_bound_quadratic hG.1 g
  have h2 := growth_lower_bounds.g_lower_bound_quadratic hG.1 (G g)
  have h3 := growth_lower_bounds.iterate_monotone_in_index hG.1 g (by norm_num : 2 ≤ 99)
  nlinarith [hG.2 g, show G^[2] g = G (G g) from rfl]

theorem main_result_6 : lift_preserves_property_d_height_bound_main_2 := by
  intro hfix _ G G' hG γ Φ B _ _ _ s 𝓜 I g hH hC hB
  exact ⟨evaluation_bound_witt_vector_hensel_filtration 𝓜, (complexity_bound_of_system hB).trans (lift_growth_lower_bound_height_bound_main_2 hG g),
    approximation_extension_with_coefficient_control hfix 𝓜 I hH hC⟩

end multivariate_polynomial_homogeneous.height_bound_main
