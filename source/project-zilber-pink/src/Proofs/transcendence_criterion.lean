module
public import Proofs.schwarz_lemma_bound
public import Proofs.frame_theta_evaluation
public import Proofs.shifted_index_quadratic_theta
public import Proofs.vanishing_frame_bounds

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.additive_to_multiplicative_transfer_data

open Matrix Complex MvPolynomial

variable {g M : ℕ}

private theorem card_fintype_eq_formula (g : ℕ) : Fintype.card (upper_triangle_indices g) = normalized_eval_ratio g := by
  rw [normalized_eval_ratio, ← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card, Fintype.card_fin,
    Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

private def scale_none_coeff {σ : Type} (c : ℤ) (P : MvPolynomial (Option σ) ℤ) : MvPolynomial (Option σ) ℤ :=
  ∑ m ∈ P.support, monomial m (c ^ m none * P.coeff m)

private theorem scale_none_coeff_spec {σ : Type} (c : ℤ) (P : MvPolynomial (Option σ) ℤ) (m : Option σ →₀ ℕ) :
    (scale_none_coeff c P).coeff m = c ^ m none * P.coeff m := by
  classical
  rw [scale_none_coeff, coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.mp h, mul_zero]

private theorem scale_none_coeff_aeval {σ : Type} [Fintype σ] (c : ℤ) (P : MvPolynomial (Option σ) ℤ)
    (z : Option σ → ℂ) :
    aeval z (scale_none_coeff c P) = aeval (fun o => Option.elim o ((c : ℂ) * z none) fun i => z (some i)) P := by
  conv_rhs => rw [P.as_sum]
  rw [scale_none_coeff, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _,
    Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fintype.prod_option, Fintype.prod_option]
  simp only [Option.elim_none, Option.elim_some, algebraMap_int_eq, eq_intCast, Int.cast_mul, Int.cast_pow,
    mul_pow]
  ring

private theorem support_exponent_le_total_degree_frame_existence_vanishing_bounds {σ : Type} {P : MvPolynomial σ ℤ} {a : σ →₀ ℕ}
    (ha : a ∈ P.support) (s : σ) : a s ≤ P.totalDegree :=
  (Finsupp.le_degree s a).trans (le_totalDegree ha)

theorem main_transcendence_criterion_frame_existence_vanishing_bounds (hM : 0 < M) {k H E C δ : ℕ} (h_homogeneous_in_set : vanishing_implies_zero_frame_existence_vanishing_bounds g M C) (hC : 1 ≤ C)
    (hk : 1 ≤ k) (hH : 2 ^ g ≤ H) (hδ : 0 < δ) (u : Matrix (Fin g) (Fin g) ℂ → ℂ) (U : localized_ring_gaussian_theta_transformations g)
    (V : data_tuple_type g M → localized_ring_gaussian_theta_transformations g) (hU : U ∈ generated_subalgebra_closure g M)
    (opens_eq : ∀ x : invertible_matrix_opens g, U.1 x = x.1 none ^ k * u (matrix_from_extended_function x.1))
    (hV : ∀ Γ : automorphism_data_structure g M, Γ.comap_alg_hom (V Γ.gamma_to_reduced_data) = (δ : ℂ) • U)
    (h_vanishing_bounds : ∀ κ, bounded_coefficient_representation_frame_existence_vanishing_bounds M k H E (V κ)) : frame_dependent_vanishing (aux_sum_bound g M k H E C δ) M k u := by
  classical
  intro f
  let X : Option (Option (upper_triangle_indices g)) → localized_ring_gaussian_theta_transformations g :=
    fun o => Option.elim o ((δ : ℂ) • U) fun i => scaled_matrix_function M (f i)
  let Y : data_tuple_type g M → Option (Option (upper_triangle_indices g)) → localized_ring_gaussian_theta_transformations g :=
    fun κ o => Option.elim o (V κ) fun i => frame_element_to_function κ (f i)
  let w : Option (Option (upper_triangle_indices g)) → ℕ := fun o => Option.elim o k fun _ => 1
  have hcard : Fintype.card (Option (Option (upper_triangle_indices g))) = normalized_eval_ratio g + 2 := by
    rw [Fintype.card_option, Fintype.card_option, card_fintype_eq_formula]
  have hX : ∀ o, X o ∈ generated_subalgebra_closure g M ∧ is_polynomial_of_degree (w o) (X o) := by
    rintro (_ | i)
    · refine ⟨?_, is_polynomial_of_degree.smul ⟨u, opens_eq⟩ _⟩
      change (δ : ℂ) • U ∈ generated_subalgebra_closure g M
      rw [Nat.cast_smul_eq_nsmul]
      exact nsmul_mem hU δ
    · exact ⟨eisenstein_series_in_lattice M (f i), degree_of_generator M (f i)⟩
  have hY : ∀ (Γ : automorphism_data_structure g M) o, Γ.comap_alg_hom (Y Γ.gamma_to_reduced_data o) = X o := by
    rintro Γ (_ | i)
    · exact hV Γ
    · exact character_evaluation_recovers_lattice hM Γ (f i)
  have h_admissible_representability : ∀ κ o, bounded_coefficient_representation_frame_existence_vanishing_bounds M (w o) H E (Y κ o) := by
    rintro κ (_ | i)
    · exact h_vanishing_bounds κ
    · exact ((main_bound_d1 hM (κ.1 (f i))).mono hH (Nat.zero_le E)).bound_predicate_pow_M hM _
  have hw : ∀ o, 1 ≤ w o ∧ w o ≤ k := by
    rintro (_ | _)
    · exact ⟨hk, le_rfl⟩
    · exact ⟨le_rfl, hk⟩
  obtain ⟨P, hP0, hPdeg, h_product_factorization, gauss_theta_witness⟩ := schwarz_lemma_main_frame_existence_vanishing_bounds hM X Y w (some none) hcard.ge rfl hw
    (Nat.one_le_two_pow.trans hH) hC hX hY h_admissible_representability h_homogeneous_in_set
  rw [hcard] at hPdeg h_product_factorization
  have hij_result : (δ : ℤ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hsub : (scale_none_coeff (δ : ℤ) P).support ⊆ P.support := fun m hm => by
    rw [mem_support_iff, scale_none_coeff_spec] at hm
    exact mem_support_iff.mpr (right_ne_zero_of_mul hm)
  refine ⟨scale_none_coeff (δ : ℤ) P, ?_, ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨m, hm⟩ := ne_zero_iff.mp hP0
    intro h
    have h' := congrArg (fun q => q.coeff m) h
    rw [scale_none_coeff_spec] at h'
    have h'' : (δ : ℤ) ^ m none * P.coeff m = 0 := h'
    exact hm ((mul_eq_zero.mp h'').resolve_left (pow_ne_zero _ hij_result))
  · refine ((totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)).trans
      (hPdeg.trans (Nat.le_add_right _ _))
    exact (totalDegree_monomial_le _ _).trans (le_totalDegree hm)
  · refine le_trans ?_ Nat.lt_two_pow_self.le
    calc ∑ a ∈ (scale_none_coeff (δ : ℤ) P).support, ((scale_none_coeff (δ : ℤ) P).coeff a).natAbs
        ≤ ∑ a ∈ P.support, ((scale_none_coeff (δ : ℤ) P).coeff a).natAbs :=
          Finset.sum_le_sum_of_subset hsub
      _ = ∑ a ∈ P.support, δ ^ a none * (P.coeff a).natAbs := by
          simp only [scale_none_coeff_spec, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      _ ≤ ∑ a ∈ P.support, δ ^ exponent_count_frame_existence_vanishing_bounds g M (normalized_eval_ratio g + 2) k C * (P.coeff a).natAbs :=
          Finset.sum_le_sum fun a ha => Nat.mul_le_mul_right _
            (Nat.pow_le_pow_right hδ ((support_exponent_le_total_degree_frame_existence_vanishing_bounds ha none).trans hPdeg))
      _ = δ ^ exponent_count_frame_existence_vanishing_bounds g M (normalized_eval_ratio g + 2) k C * ∑ a ∈ P.support, (P.coeff a).natAbs :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ δ ^ exponent_count_frame_existence_vanishing_bounds g M (normalized_eval_ratio g + 2) k C * aux_product_bound g M (normalized_eval_ratio g + 2) k H E C :=
          Nat.mul_le_mul_left _ h_product_factorization
      _ ≤ aux_sum_bound g M k H E C δ := by
          rw [aux_sum_bound, mul_comm]
          exact Nat.le_add_left _ _
  · rintro ⟨μ, τ⟩ hτ
    obtain ⟨x, h_decomposition_12, hx_mem⟩ := extend_invertible_matrix hτ μ
    have complex_sign_to_zmod2 : aeval (fun o => (X o).1 x) P = 0 := by
      have h := comp_aeval_apply (f := X) ((bounded_height_framework.ring_localization_derivation.smooth_function_subalgebra_ring_localization_derivation.tensor_table_evaluate x).restrictScalars ℤ) P
      rw [gauss_theta_witness, map_zero] at h
      exact h.symm
    rw [scale_none_coeff_aeval]
    refine (congrArg (fun z => aeval z P) (funext fun o => ?_)).trans complex_sign_to_zmod2
    rcases o with _ | i
    · change ((δ : ℤ) : ℂ) * (μ ^ k * u τ) = bounded_height_framework.ring_localization_derivation.smooth_function_subalgebra_ring_localization_derivation.tensor_table_evaluate x ((δ : ℂ) • U)
      rw [map_smul, smul_eq_mul]
      change _ = _ * U.1 x
      rw [opens_eq, h_decomposition_12, hx_mem, Int.cast_natCast]
    · change μ * theta_series_zero_linear_term M τ (f i) = (scaled_matrix_function M (f i)).1 x
      rw [eval_of_single_coefficient, h_decomposition_12, hx_mem]

end bounded_height_framework.gaussian_theta_transformations.additive_to_multiplicative_transfer_data
