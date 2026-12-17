module
public import Proofs.gaussian_theta_index_types

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

section h_section_26

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem witt_vector_decompose_teu_vers (t : WittVector p S) :
    t = WittVector.teichmuller p (t.coeff 0) +
      WittVector.verschiebung (WittVector.mk p fun n => t.coeff (n + 1)) := by
  ext n
  rw [WittVector.coeff_add_of_disjoint]
  · rcases n with _ | n
    · simp [WittVector.teichmuller_coeff_zero]
    · rw [WittVector.teichmuller_coeff_pos _ _ _ (Nat.succ_pos n),
        WittVector.verschiebung_coeff_succ]
      simp
  · intro n
    rcases n with _ | n
    · right; simp
    · left; exact WittVector.teichmuller_coeff_pos _ _ _ (Nat.succ_pos n)

private theorem witt_vector_add_vers_coeff_one (t z : WittVector p S) :
    (t + WittVector.verschiebung z).coeff 1 = t.coeff 1 + z.coeff 0 := by
  have h : t + WittVector.verschiebung z = WittVector.teichmuller p (t.coeff 0) +
      WittVector.verschiebung ((WittVector.mk p fun n => t.coeff (n + 1)) + z) := by
    conv_lhs => rw [witt_vector_decompose_teu_vers t]
    rw [map_add, add_assoc]
  rw [h, WittVector.coeff_add_of_disjoint]
  · rw [WittVector.teichmuller_coeff_pos _ _ _ one_pos, WittVector.verschiebung_coeff_succ,
      WittVector.add_coeff_zero]
    simp
  · intro n
    rcases n with _ | n
    · right; exact WittVector.verschiebung_coeff_zero _
    · left; exact WittVector.teichmuller_coeff_pos _ _ _ (Nat.succ_pos n)

private theorem eval_coeff_zero_eq_map_coeff (h : Polynomial (WittVector p S)) (t : WittVector p S) :
    (h.eval t).coeff 0 = (h.map WittVector.constantCoeff).eval (t.coeff 0) := by
  rw [Polynomial.eval_map, ← WittVector.constantCoeff_apply, ← WittVector.constantCoeff_apply]
  change WittVector.constantCoeff (h.eval₂ (RingHom.id _) t) = _
  rw [Polynomial.hom_eval₂, RingHom.comp_id]

private theorem witt_eval_coeff_zero_dep_only_const (h : Polynomial (WittVector p S)) {t t' : WittVector p S}
    (ht : t.coeff 0 = t'.coeff 0) : (h.eval t).coeff 0 = (h.eval t').coeff 0 := by
  rw [eval_coeff_zero_eq_map_coeff, eval_coeff_zero_eq_map_coeff, ht]

private theorem witt_eval_coeff_one_formula [CharP S p] (h : Polynomial (WittVector p S)) (t : WittVector p S) :
    (h.eval t).coeff 1 = (h.eval (WittVector.teichmuller p (t.coeff 0))).coeff 1 +
      ((Polynomial.derivative h).eval t).coeff 0 ^ p * t.coeff 1 := by
  set u := WittVector.teichmuller p (t.coeff 0)
  set s : WittVector p S := WittVector.mk p fun n => t.coeff (n + 1) with hs
  have ht : t = u + WittVector.verschiebung s := witt_vector_decompose_teu_vers t
  have hu0 : u.coeff 0 = t.coeff 0 := WittVector.teichmuller_coeff_zero _ _
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion h u (WittVector.verschiebung s)
  have hsq : k * WittVector.verschiebung s ^ 2 = WittVector.verschiebung
      (WittVector.verschiebung (WittVector.frobenius (s * s)) * WittVector.frobenius k) := by
    have h1 : WittVector.verschiebung s * WittVector.verschiebung s =
        WittVector.verschiebung (WittVector.verschiebung (WittVector.frobenius (s * s))) := by
      rw [← WittVector.verschiebung_mul_frobenius, WittVector.frobenius_verschiebung,
        WittVector.verschiebung_frobenius, mul_assoc]
    rw [sq, h1, WittVector.verschiebung_mul_frobenius]
    exact mul_comm _ _
  have h_linear_map_3 : (Polynomial.derivative h).eval u * WittVector.verschiebung s =
      WittVector.verschiebung (s * WittVector.frobenius ((Polynomial.derivative h).eval u)) := by
    rw [WittVector.verschiebung_mul_frobenius, mul_comm]
  have hsum : h.eval t = h.eval u + WittVector.verschiebung
      (s * WittVector.frobenius ((Polynomial.derivative h).eval u) +
        WittVector.verschiebung (WittVector.frobenius (s * s)) * WittVector.frobenius k) := by
    conv_lhs => rw [ht]
    rw [hk, h_linear_map_3, hsq, map_add, add_assoc]
  have hd : ((Polynomial.derivative h).eval u).coeff 0 =
      ((Polynomial.derivative h).eval t).coeff 0 := witt_eval_coeff_zero_dep_only_const _ hu0
  rw [hsum, witt_vector_add_vers_coeff_one, WittVector.add_coeff_zero, WittVector.mul_coeff_zero,
    WittVector.mul_coeff_zero, WittVector.verschiebung_coeff_zero, zero_mul, add_zero,
    WittVector.coeff_frobenius_charP, hd]
  simp [hs, mul_comm]

end h_section_26

section h_section_42

variable {ι : Type} (T : ι → Prop) [DecidablePred T]

private theorem substitution_fixes_supported {s : Set ι} {n : ι} {E : MvPolynomial ι ℤ}
    (hE : E ∈ supported ℤ s) (hT : ∀ i ∈ s, ¬ T i) : shift_degree_to_sup_n T n E = E := by
  have vars_subset_s : ↑E.vars ⊆ s := mem_supported.mp hE
  have hpd : ∀ m ∈ E.support, weighted_sum_of_finsupp_gaussian_theta_transformations T m = 0 := by
    intro m hm
    unfold weighted_sum_of_finsupp_gaussian_theta_transformations Finsupp.sum
    refine Finset.sum_eq_zero fun i hi => ?_
    have : ¬ T i := hT i (vars_subset_s ((mem_vars_iff_mem_support i).mpr ⟨m, hm, hi⟩))
    simp [this]
  have hsup : E.support.sup (weighted_sum_of_finsupp_gaussian_theta_transformations T) = 0 := by
    exact Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => (hpd m hm).le)
  unfold shift_degree_to_sup_n
  conv_rhs => rw [← E.support_sum_monomial_coeff]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [hsup, hpd m hm]
  simp

private theorem substitution_preserves_support {s : Set ι} {n : ι} {E : MvPolynomial ι ℤ}
    (hE : E ∈ supported ℤ s) : shift_degree_to_sup_n T n E ∈ supported ℤ (insert n s) := by
  have vars_subset_s : ↑E.vars ⊆ s := mem_supported.mp hE
  unfold shift_degree_to_sup_n
  refine Subalgebra.sum_mem _ fun m hm => ?_
  rw [monomial_add_single]
  refine Subalgebra.mul_mem _ ?_
    (Subalgebra.pow_mem _ ((X_mem_supported).mpr (Set.mem_insert _ _)) _)
  refine supported_mono (Set.subset_insert _ _) (mem_supported.mpr ?_)
  rw [vars_monomial (mem_support_iff.mp hm)]
  intro i hi
  exact vars_subset_s ((mem_vars_iff_mem_support i).mpr ⟨m, hm, hi⟩)

private theorem monomial_prod_unit_substitution {R : Type} [CommRing R] (x : ι → R) (u : R) (hu : IsUnit u)
    (m : ι →₀ ℕ) :
    m.prod (fun i k => x i ^ k) =
      m.prod (fun i k => (if T i then x i * Ring.inverse u else x i) ^ k) *
        u ^ weighted_sum_of_finsupp_gaussian_theta_transformations T m := by
  unfold weighted_sum_of_finsupp_gaussian_theta_transformations Finsupp.prod Finsupp.sum
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : T i
  · simp only [hi, ite_true]
    rw [← mul_pow, mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one]
  · simp [hi]

private theorem aeval_shifted_variable_identity {R : Type} [CommRing R] (x : ι → R) {n : ι} (hu : IsUnit (x n))
    (E : MvPolynomial ι ℤ) :
    aeval x (shift_degree_to_sup_n T n E) = x n ^ (E.support.sup (weighted_sum_of_finsupp_gaussian_theta_transformations T)) *
      aeval (fun i => if T i then x i * Ring.inverse (x n) else x i) E := by
  have hE : aeval (fun i => if T i then x i * Ring.inverse (x n) else x i) E =
      ∑ m ∈ E.support, aeval (fun i => if T i then x i * Ring.inverse (x n) else x i)
        (monomial m (E.coeff m)) := by
    conv_lhs => rw [← E.support_sum_monomial_coeff]
    rw [map_sum]
  unfold shift_degree_to_sup_n
  rw [hE, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : weighted_sum_of_finsupp_gaussian_theta_transformations T m ≤ E.support.sup (weighted_sum_of_finsupp_gaussian_theta_transformations T) := Finset.le_sup hm
  rw [monomial_add_single, map_mul, map_pow, aeval_X, aeval_monomial, aeval_monomial,
    monomial_prod_unit_substitution T x (x n) hu m]
  conv_rhs => rw [← Nat.sub_add_cancel hle, pow_add]
  ring

end h_section_42

section tower_function_monotonicity

variable {𝒞 : Cone} {d₀ d' : ℕ}

open height_bound_roth_theorem

private theorem bool_label_unique {c c' : Bool} {t : height_bound_roth_theorem 𝒞 d₀ d'} (h : matches_bool_inl c t)
    (h' : matches_bool_inl c' t) : c = c' := by
  rcases t with ⟨c₁, _ | _⟩ | _ <;> simp_all [matches_bool_inl]

private theorem labeled_not_den {c : Bool} {t : height_bound_roth_theorem 𝒞 d₀ d'} (h : matches_bool_inl c t) :
    ¬ is_fin_dprime_subcase t := by
  rcases t with ⟨c₁, _ | _⟩ | (_ | _) | _ <;> simp_all [matches_bool_inl, is_fin_dprime_subcase]

private theorem den_not_labeled (c c' : Bool) :
    ¬ matches_bool_inl c (den c' : height_bound_roth_theorem 𝒞 d₀ d') := by
  simp [matches_bool_inl, den]

private theorem char_poly_monic_gaussian_theta_transformations (c : Bool) : (monic_polynomial_degree_dprime (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic :=
  Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

private theorem witt_poly_degree_bound_gaussian_theta_transformations (c : Bool) :
    (monic_polynomial_degree_dprime (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).degree ≤ d' :=
  (Polynomial.degree_add_le _ _).trans
    (max_le (Polynomial.degree_X_pow_le _) (Polynomial.degree_sum_fin_lt _).le)

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem aeval_labeled_exists_power_unit (c : Bool) {E : base_ring_multivariate_polynomial 𝒞 d₀ d'}
    (hE : E ∈ supported ℤ {t | matches_bool_inl c t}) (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S)
    (hu : IsUnit (x (den c))) : ∃ N : ℕ, aeval x (lift_element_gaussian_theta_transformations E) = x (den c) ^ N * eval_ring_hom_to_witt x E := by
  have vars_subset_s : (E.vars : Set (height_bound_roth_theorem 𝒞 d₀ d')) ⊆ {t | matches_bool_inl c t} :=
    mem_supported.mp hE
  have h_shift_degree_eq : shift_degree_to_sup_n is_fin_dprime_subcase inject_unit E = E :=
    substitution_fixes_supported _ hE fun i hi => labeled_not_den hi
  have complex_sign_to_zmod2 : aeval (fun i => if matches_bool_inl c i then x i * Ring.inverse (x (den c)) else x i) E =
      eval_ring_hom_to_witt x E := by
    rw [eval_ring_hom_to_witt, coe_eval₂Hom, aeval_def, algebraMap_int_eq]
    apply eval₂_congr
    intro i m hi hm
    have hci : matches_bool_inl c i :=
      vars_subset_s ((mem_vars_iff_mem_support i).mpr ⟨m, mem_support_iff.mpr hm, hi⟩)
    cases c
    · have hnt : ¬ matches_bool_inl true i := fun h => absurd (bool_label_unique hci h) (by decide)
      simp [normalized_coefficient_map, hci, hnt]
    · simp [normalized_coefficient_map, hci]
  unfold lift_element_gaussian_theta_transformations
  rw [h_shift_degree_eq]
  cases c
  · have hmem := substitution_preserves_support (matches_bool_inl false) (n := den false) hE
    rw [substitution_fixes_supported (matches_bool_inl true) hmem, aeval_shifted_variable_identity _ x hu]
    · exact ⟨_, by rw [complex_sign_to_zmod2]⟩
    · rintro i (rfl | hi)
      · exact den_not_labeled _ _
      · exact fun h => absurd (bool_label_unique hi h) (by decide)
  · rw [substitution_fixes_supported (matches_bool_inl false) hE, aeval_shifted_variable_identity _ x hu]
    · exact ⟨_, by rw [complex_sign_to_zmod2]⟩
    · exact fun i hi h => absurd (bool_label_unique hi h) (by decide)

private theorem inl_element_supported_in_fiber (g : ℕ) (c : Bool) (k : Fin d') :
    gen_family_A (𝒞 := 𝒞) (d₀ := d₀) g c (Sum.inl k) ∈
      supported ℤ {t : height_bound_roth_theorem 𝒞 d₀ d' | matches_bool_inl c t} := by
  set B := supported ℤ {t : height_bound_roth_theorem 𝒞 d₀ d' | matches_bool_inl c t}
  have hX : ∀ t : height_bound_roth_theorem 𝒞 d₀ d', matches_bool_inl c t → (X t : base_ring_multivariate_polynomial 𝒞 d₀ d') ∈ B :=
    fun t ht => X_mem_supported.mpr ht
  let int_matrix_to_complex_matrix : Polynomial B := Polynomial.X ^ d₀ + ∑ k : Fin d₀,
    Polynomial.C ⟨X (index_d0_inj c k), hX _ (by simp [matches_bool_inl, index_d0_inj])⟩ *
      Polynomial.X ^ (k : ℕ)
  let mc' : Polynomial B := Polynomial.X ^ d' + ∑ k : Fin d',
    Polynomial.C ⟨X (index_d1_inj c k), hX _ (by simp [matches_bool_inl, index_d1_inj])⟩ *
      Polynomial.X ^ (k : ℕ)
  let perm_cond_apply : Polynomial B := ∑ k : Fin d',
    Polynomial.C ⟨X (index_d2_inj c k), hX _ (by simp [matches_bool_inl, index_d2_inj])⟩ *
      Polynomial.X ^ (k : ℕ)
  have unitary_inverse_product : int_matrix_to_complex_matrix.map (algebraMap B (base_ring_multivariate_polynomial 𝒞 d₀ d')) = monic_polynomial_degree_d0 c := by
    simp [int_matrix_to_complex_matrix, monic_polynomial_degree_d0, Polynomial.map_sum]
  have monic_map_eq : mc'.map (algebraMap B (base_ring_multivariate_polynomial 𝒞 d₀ d')) = monic_polynomial_degree_dprime c := by
    simp [mc', monic_polynomial_degree_dprime, Polynomial.map_sum]
  have hpe : perm_cond_apply.map (algebraMap B (base_ring_multivariate_polynomial 𝒞 d₀ d')) = poly_from_X_values c := by
    simp [perm_cond_apply, poly_from_X_values, poly_from_coefficients_gaussian_theta_transformations, Polynomial.map_sum]
  have h_nat_degree_bound_3 : mc'.Monic := Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)
  have heq : gen_family_A (𝒞 := 𝒞) (d₀ := d₀) g c (Sum.inl k) =
      (((int_matrix_to_complex_matrix.comp perm_cond_apply) %ₘ mc').map (algebraMap B (base_ring_multivariate_polynomial 𝒞 d₀ d'))).coeff k := by
    rw [Polynomial.map_modByMonic _ h_nat_degree_bound_3, Polynomial.map_comp, unitary_inverse_product, monic_map_eq, hpe]
    rfl
  rw [heq, Polynomial.coeff_map]
  exact SetLike.coe_mem _

end tower_function_monotonicity

section Roots

variable {𝒞 : Cone} {d₀ d' : ℕ} {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

open height_bound_roth_theorem Polynomial

private theorem iterated_polynomial_vanishing {g : ℕ} {c : Bool}
    {x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S}
    (aeval_gen_zero : ∀ i, aeval x (lift_element_gaussian_theta_transformations (gen_family_A (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i)) = 0)
    (hu : IsUnit (x (den c))) {ρ : WittVector p S}
    (hρ : ((monic_polynomial_degree_dprime (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (eval_ring_hom_to_witt x)).eval ρ = 0) :
    ((monic_polynomial_degree_d0 c).map (eval_ring_hom_to_witt x)).eval (((poly_from_X_values c).map (eval_ring_hom_to_witt x)).eval ρ) = 0 := by
  have hk : ∀ k : Fin d',
      eval_ring_hom_to_witt x (gen_family_A (𝒞 := 𝒞) (d₀ := d₀) g c (Sum.inl k)) = 0 := by
    intro k
    obtain ⟨N, hN⟩ := aeval_labeled_exists_power_unit c (inl_element_supported_in_fiber g c k) x hu
    have h := aeval_gen_zero (Sum.inl k)
    rw [hN] at h
    exact (hu.pow N).mul_right_eq_zero.mp h
  have h_nat_degree_bound_3 := char_poly_monic_gaussian_theta_transformations (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c
  have hr : ((monic_polynomial_degree_d0 c).comp (poly_from_X_values c) %ₘ monic_polynomial_degree_dprime c).map (eval_ring_hom_to_witt x) = 0 := by
    refine Polynomial.ext fun n => ?_
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    by_cases hn : n < d'
    · exact hk ⟨n, hn⟩
    · rw [Polynomial.coeff_eq_zero_of_degree_lt, map_zero]
      exact lt_of_lt_of_le (Polynomial.degree_modByMonic_lt _ h_nat_degree_bound_3)
        ((witt_poly_degree_bound_gaussian_theta_transformations c).trans (by exact_mod_cast not_lt.mp hn))
  rw [map_modByMonic _ h_nat_degree_bound_3, modByMonic_eq_zero_iff_dvd (h_nat_degree_bound_3.map _)] at hr
  obtain ⟨q, hq⟩ := hr
  have h := congrArg (eval ρ) hq
  rwa [Polynomial.eval_mul, hρ, zero_mul, Polynomial.map_comp, Polynomial.eval_comp] at h

end Roots

section Evaluation

variable {p : ℕ} {ι : Type} {dep : ι → ℕ} {K S : Type} [CommRing K] [CommRing S] [Algebra K S]

private theorem ev_truncate_congruence (y y' : tree_truncation_data p ι S) (F : computable_with_exp_bound K dep)
    (h : ∀ m ∈ F.support, ∀ v ∈ m.support, (y v.1.1).coeff v.1.2 = (y' v.1.1).coeff v.1.2) :
    ev K dep y F = ev K dep y' F := by
  change aeval _ F = aeval _ F
  rw [aeval_def, aeval_def]
  apply eval₂_congr
  intro i m hi hm
  exact h m (mem_support_iff.mpr hm) i hi

end Evaluation

open height_bound_roth_theorem in
public theorem main_result_placeholder_gaussian_theta_transformations_6 : witt_vector_uniqueness_proposition := by
  intro 𝒞 d₀ d' g e a b a₀ c p _ P hP S _ _ x ρ ρ' aeval_gen_zero hu hρ h_one_le_rho h0
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S).injective p
  have hu' : IsUnit (x (den c)) := WittVector.isUnit_of_coeff_zero_ne_zero _ hu.ne_zero
  have h_coefficient_nonneg : (((poly_from_X_values c).map (eval_ring_hom_to_witt x)).eval ρ).coeff 0 =
      (((poly_from_X_values c).map (eval_ring_hom_to_witt x)).eval ρ').coeff 0 := witt_eval_coeff_zero_dep_only_const _ h0
  have hD : (((Polynomial.derivative (monic_polynomial_degree_d0 c)).map (eval_ring_hom_to_witt x)).eval
      (((poly_from_X_values c).map (eval_ring_hom_to_witt x)).eval ρ)).coeff 0 =
      (((Polynomial.derivative (monic_polynomial_degree_d0 c)).map (eval_ring_hom_to_witt x)).eval
        (((poly_from_X_values c).map (eval_ring_hom_to_witt x)).eval ρ')).coeff 0 := witt_eval_coeff_zero_dep_only_const _ h_coefficient_nonneg
  have hy0 : ∀ v, (mapped_evaluation c x ρ v).coeff 0 = (mapped_evaluation c x ρ' v).coeff 0 :=
    fun v => witt_eval_coeff_zero_dep_only_const _ h0
  have hB0 : ∀ f, (((poly_from_phi c f).map (eval_ring_hom_to_witt x)).eval ρ).coeff 0 =
      (((poly_from_phi c f).map (eval_ring_hom_to_witt x)).eval ρ').coeff 0 := fun f => witt_eval_coeff_zero_dep_only_const _ h0
  have eval_depth_eq : (∀ f, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 𝒞.depth (mapped_evaluation c x ρ) (P f) =
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 𝒞.depth (mapped_evaluation c x ρ') (P f)) →
      key_scalar_expression g a b a₀ c P x ρ = key_scalar_expression g a b a₀ c P x ρ' := by
    intro homogeneous_form_eval_diophantine_approximation_main_2
    simp only [key_scalar_expression, hD, hB0, homogeneous_form_eval_diophantine_approximation_main_2, hy0]
  by_cases hD0 : (((Polynomial.derivative (monic_polynomial_degree_d0 c)).map (eval_ring_hom_to_witt x)).eval
      (((poly_from_X_values c).map (eval_ring_hom_to_witt x)).eval ρ)).coeff 0 = 0
  · by_cases hg : g = 0
    · refine eval_depth_eq fun f => ev_truncate_congruence _ _ _ fun m hm v boolean_component_weight => ?_
      have hw : Finsupp.weight (fun v : module_map_teichmuller.graded_ideal_witt_constructions.tree_node_tree_pullback_submodule 𝒞.depth => v.1.2) m = 0 :=
        Nat.eq_zero_of_le_zero ((le_weightedTotalDegree _ hm).trans (hg ▸ (hP.1 f).2.2))
      rw [Finsupp.weight_apply, Finsupp.sum, Finset.sum_eq_zero_iff] at hw
      have alg_hom_result : m v ≠ 0 := Finsupp.mem_support_iff.mp boolean_component_weight
      have h_snd_eq_zero : v.1.2 = 0 := by
        have := hw v boolean_component_weight
        simp only [smul_eq_mul, mul_eq_zero] at this
        exact this.resolve_left alg_hom_result
      rw [h_snd_eq_zero]
      exact hy0 _
    · by_cases ha : a = 0
      · simp only [key_scalar_expression, ha, hy0, mul_zero, pow_zero, zero_mul, Nat.sub_zero]
      · have h_prod_ne_zero_2 : p * g * a ≠ 0 :=
          mul_ne_zero (mul_ne_zero (Fact.out : p.Prime).ne_zero hg) ha
        simp only [key_scalar_expression, ← hD, hD0, zero_pow h_prod_ne_zero_2, zero_mul]
  · have hC := iterated_polynomial_vanishing aeval_gen_zero hu' hρ
    have hC' := iterated_polynomial_vanishing aeval_gen_zero hu' h_one_le_rho
    have e1 := witt_eval_coeff_one_formula ((monic_polynomial_degree_d0 c).map (eval_ring_hom_to_witt x))
      (((poly_from_X_values c).map (eval_ring_hom_to_witt x)).eval ρ)
    have e2 := witt_eval_coeff_one_formula ((monic_polynomial_degree_d0 c).map (eval_ring_hom_to_witt x))
      (((poly_from_X_values c).map (eval_ring_hom_to_witt x)).eval ρ')
    rw [hC, Polynomial.derivative_map] at e1
    rw [hC', Polynomial.derivative_map, ← h_coefficient_nonneg, ← hD] at e2
    have coeff_one_eq : (((poly_from_X_values c).map (eval_ring_hom_to_witt x)).eval ρ).coeff 1 =
        (((poly_from_X_values c).map (eval_ring_hom_to_witt x)).eval ρ').coeff 1 := by
      refine mul_left_cancel₀ (pow_ne_zero p hD0) ?_
      rw [WittVector.zero_coeff] at e1 e2
      linear_combination e2 - e1
    have ideal_restriction_norm_bound : ∀ (a' : 𝒞.θ) (r : WittVector p S), mapped_evaluation c x r (Sum.inl a') =
        (∑ k : Fin d₀, Polynomial.C (eval_ring_hom_to_witt x (X (inject_theta_fin_d0 c a' k))) * Polynomial.X ^ (k : ℕ)).eval
          (((poly_from_X_values c).map (eval_ring_hom_to_witt x)).eval r) := by
      intro a' r
      simp [mapped_evaluation, evaluation_pair, poly_eval_in_base, Polynomial.map_sum, Polynomial.eval_finsetSum]
    refine eval_depth_eq fun f => ev_truncate_congruence _ _ _ fun m _ v _ => ?_
    obtain ⟨⟨l, n⟩, hn⟩ := v
    rcases l with a' | j
    · change n < 2 at hn
      interval_cases n
      · exact hy0 _
      · change (mapped_evaluation c x ρ (Sum.inl a')).coeff 1 = (mapped_evaluation c x ρ' (Sum.inl a')).coeff 1
        rw [ideal_restriction_norm_bound, ideal_restriction_norm_bound]
        conv_lhs => rw [witt_eval_coeff_one_formula]
        conv_rhs => rw [witt_eval_coeff_one_formula]
        rw [← h_coefficient_nonneg, coeff_one_eq, witt_eval_coeff_zero_dep_only_const (Polynomial.derivative _) h_coefficient_nonneg]
    · change n < 1 at hn
      obtain rfl : n = 0 := by omega
      exact hy0 _

end bounded_height_framework.gaussian_theta_transformations
