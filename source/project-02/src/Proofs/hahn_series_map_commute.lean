import Proofs.seminorm_closure_implications
import Proofs.aeval_surjectivity_transfer
import Proofs.ex_iterate_growth_bounds
import Proofs.coprime_valuation_curve_bounds
import Proofs.hahn_series_base_change_3
import Proofs.bounded_coefficient_sum
import Proofs.iterated_exp_seminorm

noncomputable section

open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.hahn_series_coefficient_bounds
open coefficient_bundle
open HahnSeries (single)
open bounded_coefficient_sum iterated_exp_seminorm_bounds

variable {g : ℕ}


section Maps

variable {A A' A'' : Type} [CommRing A] [CommRing A'] [CommRing A'']

private theorem hahn_map_composition (C : step_function_structure_matrix_step_filtration_foundations A g) (ρ : A →+* A') (ρ' : A' →+* A'') :
    (C.map ρ).map ρ' = C.map (ρ'.comp ρ) := rfl

private theorem map_commutes_with_evaluation (C : step_function_structure_matrix_step_filtration_foundations A g) (ρ : A →+* A') {a : ℕ} (b : Fin a → A) :
    (C.map ρ).snd_via_image (ρ ∘ b) = (C.snd_via_image b).map ρ := by
  ext n
  simp [step_function_structure_matrix_step_filtration_foundations.snd_via_image, step_function_structure_matrix_step_filtration_foundations.map, HahnSeries.coeff_sum, HahnSeries.coeff_smul, map_sum]

private theorem curve_map_commutes_with_evaluation {N : ℕ} (C : step_function_structure_matrix_step_filtration_foundations A g) (ρ : A →+* A') (co : Fin N → ℕ × ℤ) (p : Fin N) :
    (C.map ρ).pad_with_one co p = ρ (C.pad_with_one co p) := rfl

private theorem automorphism_commutes_with_map_hahn_series_coefficient_bounds (height_with_iff : main_structure_prop) (ρ : A →+* A') {a : ℕ} (ha : 0 < a) (hu : IsUnit (a : A))
    {y : A⸨X⸩} (hy : leading_term_at_k a y) {Φ : A⸨X⸩ ≃ₐ[A] A⸨X⸩} (hΦ : graded_automorphism 1 Φ)
    (phi_x_none_eq : Φ y = single (-(a : ℤ)) 1) {Ψ : A'⸨X⸩ ≃ₐ[A'] A'⸨X⸩} (hΨ : graded_automorphism 1 Ψ)
    (h_psi_y : Ψ (y.map ρ) = single (-(a : ℤ)) 1) : ∀ z, Ψ (z.map ρ) = (Φ z).map ρ := by
  obtain ⟨Φ', diagonalize_cover_result, hcomm⟩ := (((height_with_iff.jacobian_groupoid_props A).2 1).2 Φ hΦ).2.2.1 A' ρ
  rw [map_one] at diagonalize_cover_result
  have h_nat_degree_bound_3 : leading_term_at_k a (y.map ρ) :=
    ⟨by simp [HahnSeries.map_coeff, hy.1], fun n hn => by simp [HahnSeries.map_coeff, hy.2 n hn]⟩
  have hu' : IsUnit (a : A') := by simpa using hu.map ρ
  have h1 : Φ' (y.map ρ) = single (-(a : ℤ)) 1 := by
    rw [hcomm, phi_x_none_eq, BaseChange.hahn_series_map_single, map_one]
  have := (height_with_iff.root A' a (y.map ρ) ha hu' h_nat_degree_bound_3).unique ⟨hΨ, h_psi_y⟩ ⟨diagonalize_cover_result, h1⟩
  intro z
  rw [this, hcomm]

private theorem map_commutes_with_truncation (C : step_function_structure_matrix_step_filtration_foundations A g) (ρ : A →+* A') {Φ : A⸨X⸩ → A⸨X⸩} {Ψ : A'⸨X⸩ → A'⸨X⸩}
    (h : ∀ z, Ψ (z.map ρ) = (Φ z).map ρ) (S : Finset ℕ) :
    (C.map ρ).unnamed_integral_covering_and_lifting Ψ S = ρ (C.unnamed_integral_covering_and_lifting Φ S) := by
  unfold step_function_structure_matrix_step_filtration_foundations.unnamed_integral_covering_and_lifting
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp [step_function_structure_matrix_step_filtration_foundations.map, h, RingHom.mapMatrix_apply, HahnSeries.map_coeff]

private theorem aeval_rename_commutes_with_ring_hom {κ V R : Type} [CommRing R] (γ : κ → A) (e : κ → V) (v : V → R)
    (φ : A →+* R) (h : ∀ k, φ (γ k) = v (e k)) (Q : MvPolynomial κ ℤ) :
    aeval v (rename e Q) = φ (aeval γ Q) := by
  rw [aeval_rename]
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, aeval_X, Function.comp_apply, hp, h]

private theorem left_inverse_unique_hahn_series_coefficient_bounds {a x y : A} (hx : a * x = 1) (hy : a * y = 1) : x = y := by
  calc x = x * (a * y) := by rw [hy, mul_one]
    _ = (a * x) * y := by ring
    _ = y := by rw [hx, one_mul]

private theorem two_g_is_unit_hahn_series_coefficient_bounds (hg : 0 < g) {t : A} (ht : (small g : A) * t = 1) :
    IsUnit ((2 * g : ℕ) : A) := by
  have hle : 2 * g ≤ (4 * g + 2) ^ 4 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (4 * g + 2))
  obtain ⟨k, hk⟩ := Nat.dvd_factorial (by omega : 0 < 2 * g) hle
  have hu : IsUnit ((small g : ℕ) : A) := ⟨⟨_, t, ht, by rw [mul_comm]; exact ht⟩, rfl⟩
  rw [small, hk, Nat.cast_mul] at hu
  exact isUnit_of_mul_isUnit_left hu

private theorem finset_sup_lt_two_g (hg : 0 < g) {S : Finset ℕ} (hS : schwarz_condition g S) : S.sup id < 2 * g :=
  (Finset.sup_lt_iff (by simp; omega)).2 fun i hi => (hS.2 i hi).2

private theorem surjective_aeval_localization {σ V L : Type} [CommRing L] [Algebra A L] {δ : σ → A} (m : A)
    [IsLocalization.Away m L] (h : Function.Surjective (aeval δ : MvPolynomial σ ℤ → A)) (γ : V → L) (e : σ → V)
    (i : V) (he : ∀ k, γ (e k) = algebraMap A L (δ k)) (hi : γ i = IsLocalization.Away.invSelf m) :
    Function.Surjective (aeval γ : MvPolynomial V ℤ → L) := by
  have key : ∀ q : MvPolynomial σ ℤ, aeval (γ ∘ e) q = algebraMap A L (aeval δ q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p k hp => simp only [map_mul, aeval_X, Function.comp_apply, hp, he]
  intro z
  obtain ⟨n, a, hz⟩ := IsLocalization.Away.surj m z
  obtain ⟨q, rfl⟩ := h a
  refine ⟨rename e q * X i ^ n, ?_⟩
  rw [map_mul, map_pow, aeval_rename, aeval_X, hi, key, ← hz]
  try simp only [map_pow]
  rw [mul_assoc, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, mul_one]

end Maps

theorem compound_implication_8_hahn_series_coefficient_bounds_3 : compound_implication_8_hahn_series_coefficient_bounds_2 := by
  intro cells main_representation computable_height_bound_3 compound_implication compound_implication_three_2 compound_four g N S₀ co hg h_regulator_bound co_intertwining hrange S hS
  obtain ⟨U, _, t, orbit_closure_and_subspace_codimension, ht, h_unit_cofactor, h_poly_bound, hsurj, huniv, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ := compound_implication g N S₀ co hg h_regulator_bound hrange
  have height_with_iff := cells.height_with_iff
  let ιB : U →+* MvPolynomial (Fin (2 * g)) U := MvPolynomial.C
  let box_bound_combined := orbit_closure_and_subspace_codimension.map ιB
  have hCB : box_bound_combined.good_hypotheses := BaseChange.map_preserves_surjectivity ιB h_unit_cofactor
  have h_teichmuller_zero : (small g : MvPolynomial (Fin (2 * g)) U) * ιB t = 1 := by
    rw [← map_natCast ιB, ← map_mul, ht, map_one]
  have h_finite_support : leading_term_at_k (2 * g) (box_bound_combined.snd_via_image (X : Fin (2 * g) → MvPolynomial (Fin (2 * g)) U)) :=
    valuation_bounds_and_coprime_identities.valuation_bound_of_C_eval hCB le_rfl _
  obtain ⟨root_existence, ⟨h_hom_nonzero, h_root_result⟩, -⟩ := height_with_iff.root _ (2 * g) (box_bound_combined.snd_via_image X) (by omega) (two_g_is_unit_hahn_series_coefficient_bounds hg h_teichmuller_zero) h_finite_support
  obtain ⟨m0, hm0⟩ : ∃ m, m = box_bound_combined.unnamed_integral_covering_and_lifting root_existence S := ⟨_, rfl⟩
  let lam : MvPolynomial (Fin (2 * g)) U →+* Localization.Away m0 := algebraMap _ _
  let group_action_orbit_separation := box_bound_combined.map lam
  have orbit_separation : group_action_orbit_separation.good_hypotheses := BaseChange.map_preserves_surjectivity lam hCB
  have h_intro_45 : (small g : Localization.Away m0) * lam (ιB t) = 1 := by
    rw [← map_natCast lam, ← map_mul, h_teichmuller_zero, map_one]
  have lift_seq_eq_2 : group_action_orbit_separation.snd_via_image (lam ∘ X) = (box_bound_combined.snd_via_image X).map lam := map_commutes_with_evaluation box_bound_combined lam X
  obtain ⟨h_root_3, ⟨lift_seq_exists, h_root_exists_2⟩, -⟩ := height_with_iff.root _ (2 * g) (group_action_orbit_separation.snd_via_image (lam ∘ X)) (by omega)
    (two_g_is_unit_hahn_series_coefficient_bounds hg h_intro_45) (valuation_bounds_and_coprime_identities.valuation_bound_of_C_eval orbit_separation le_rfl _)
  have h_map_commute : ∀ z, h_root_3 (z.map lam) = (root_existence z).map lam :=
    automorphism_commutes_with_map_hahn_series_coefficient_bounds height_with_iff lam (by omega) (two_g_is_unit_hahn_series_coefficient_bounds hg h_teichmuller_zero) h_finite_support h_hom_nonzero h_root_result lift_seq_exists (by rw [← lift_seq_eq_2]; exact h_root_exists_2)
  have det_eq_one_2 : group_action_orbit_separation.unnamed_integral_covering_and_lifting h_root_3 S = lam m0 := by
    rw [map_commutes_with_truncation box_bound_combined lam h_map_commute S]
    congr 1
    exact hm0.symm
  obtain ⟨C', hC', h_bound_94, orbit_sep_result⟩ := (height_with_iff.move _ g group_action_orbit_separation 1 h_root_3 S orbit_separation lift_seq_exists hS).1
    (by rw [det_eq_one_2]; exact IsLocalization.Away.algebraMap_isUnit m0)
  let γ₀ : Fin N ⊕ Fin (2 * g) ⊕ Fin 1 → MvPolynomial (Fin (2 * g)) U :=
    Sum.elim (fun p => ιB (orbit_closure_and_subspace_codimension.pad_with_one co p)) (Sum.elim X fun _ => ιB t)
  have surjective_aeval : Function.Surjective (aeval γ₀ : MvPolynomial _ ℤ → MvPolynomial (Fin (2 * g)) U) := by
    refine aeval_surjectivity.surjective_aeval_reindex γ₀
      (Sum.elim (fun o : Option (Fin N) => o.elim (Sum.inr (Sum.inr 0)) Sum.inl) fun h => Sum.inr (Sum.inl h)) ?_
      (aeval_surjectivity.surjective_aeval_extend_vars (W := Fin (2 * g)) hsurj)
    funext x
    rcases x with (_ | p) | h <;> rfl
  let γ₁ : Fin N ⊕ Fin (2 * g) ⊕ Fin 2 → Localization.Away m0 :=
    Sum.elim (fun p => lam (ιB (orbit_closure_and_subspace_codimension.pad_with_one co p)))
      (Sum.elim (fun h => lam (X h)) ![lam (ιB t), IsLocalization.Away.invSelf (S := Localization.Away m0) m0])
  have surj_aeval := surjective_aeval_localization (L := Localization.Away m0) m0 surjective_aeval γ₁
    (Sum.elim Sum.inl (Sum.elim (fun h => Sum.inr (Sum.inl h)) fun _ => Sum.inr (Sum.inr 0)) :
      Fin N ⊕ Fin (2 * g) ⊕ Fin 1 → Fin N ⊕ Fin (2 * g) ⊕ Fin 2) (Sum.inr (Sum.inr 1))
    (fun k => by
      rcases k with p | h | i
      · rfl
      · rfl
      · rw [Fin.fin_one_eq_zero i]; rfl) rfl
  obtain ⟨w_measure, error_nonzero, bdd_above_cond, norm_result⟩ := main_representation.1 _ _ γ₀ surjective_aeval
  obtain ⟨ν₁, hν₁, h_symplectic, w_scaling_root⟩ := main_representation.1 _ _ γ₁ surj_aeval
  have hfB := homogeneous_poly_eval_bound_galois_valuation_analytic_structure _ ιB w_measure error_nonzero (bdd_above_cond (Sum.inr (Sum.inr 0))) (fun p => bdd_above_cond (Sum.inl p))
  have h_diff_det_2 : ∀ j, bounded_by_m ν₁ (ex^[20 * (g + j + 1)] g) (group_action_orbit_separation.f j) :=
    homogeneous_poly_eval_bound_galois_valuation_analytic_structure _ (lam.comp ιB) ν₁ hν₁ (h_symplectic (Sum.inr (Sum.inr 0))) (fun p => h_symplectic (Sum.inl p))
  obtain ⟨eval_linear_map, seminorm_bound_4, h_witness_exists_3⟩ := norm_result m0 _ (hm0 ▸ seminorm_finite_set_bound computable_height_bound_3 compound_implication_three_2 w_measure error_nonzero hg hCB h_teichmuller_zero
    (bdd_above_cond (Sum.inr (Sum.inr 0))) X (fun h => bdd_above_cond (Sum.inr (Sum.inl h))) hfB h_hom_nonzero h_root_result S)
  have hw : group_action_orbit_separation.unnamed_integral_covering_and_lifting h_root_3 C'.cardinality_delta_norm_bounds * IsLocalization.Away.invSelf (S := Localization.Away m0) m0 = 1 := by
    rw [h_bound_94, det_eq_one_2, IsLocalization.Away.mul_invSelf]
  obtain ⟨det_ratio_eq, hcoeff⟩ := coefficient_double_exponential_bound computable_height_bound_3 compound_implication_three_2 compound_four ν₁ hν₁ hg orbit_separation hC' h_intro_45
    (h_symplectic (Sum.inr (Sum.inr 0))) (lam ∘ X) (fun h => h_symplectic (Sum.inr (Sum.inl h))) h_diff_det_2 lift_seq_exists h_root_exists_2 orbit_sep_result hw
    (h_symplectic (Sum.inr (Sum.inr 1)))
  obtain ⟨good_poly, h_second_component_16, h_good_pair⟩ := w_scaling_root _ _ det_ratio_eq
  have htop : C'.top < 2 * g := by
    simpa [step_function_structure_matrix_step_filtration_foundations.top, h_bound_94] using finset_sup_lt_two_g hg hS
  choose h_minimal_poly h_choose_14 hQe using fun h : Fin (2 * g) =>
    w_scaling_root ((C'.f (C'.top + 2 * g - h)).coeff (-(C'.top : ℤ))) _ (hcoeff _ (by omega) _ (by
      have : (0 : ℤ) ≤ ((4 * g + 2) ^ 2 : ℤ) := by positivity
      omega))
  have height_product_bound_height_invariance_and_dependence : ∀ p, co p ∈ full_index_range g := fun p => by
    have : co p ∈ Set.range co := ⟨p, rfl⟩
    rw [hrange] at this
    exact this
  choose restricted_subring_def restricted_subring_prop hQz using fun p : Fin N =>
    w_scaling_root (C'.pad_with_one co p) _ (by
      have hp := height_product_bound_height_invariance_and_dependence p
      simp only [full_index_range, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp
      exact hcoeff _ (by omega) _ (by omega))
  let index_embedding_x : Fin 3 → Fin N ⊕ Fin N ⊕ Fin (2 * g + 3) := fun k => Sum.inr (Sum.inr (Fin.natAdd (2 * g) k))
  let vanishing_ideal_sum : Fin (2 * g) → Fin N ⊕ Fin N ⊕ Fin (2 * g + 3) := fun h => Sum.inr (Sum.inr (Fin.castAdd 3 h))
  let e₀ : Fin N ⊕ Fin (2 * g) ⊕ Fin 1 → Fin N ⊕ Fin N ⊕ Fin (2 * g + 3) :=
    Sum.elim Sum.inl (Sum.elim vanishing_ideal_sum fun _ => index_embedding_x 0)
  let e₁ : Fin N ⊕ Fin (2 * g) ⊕ Fin 2 → Fin N ⊕ Fin N ⊕ Fin (2 * g + 3) :=
    Sum.elim Sum.inl (Sum.elim vanishing_ideal_sum fun i => index_embedding_x (Fin.castSucc i))
  have he₀ : Function.Injective e₀ := by
    rintro (p | h | i) (p' | h' | i') hh <;> simp [e₀, vanishing_ideal_sum, index_embedding_x, Fin.ext_iff] at hh ⊢ <;> omega
  have he₁ : Function.Injective e₁ := by
    rintro (p | h | i) (p' | h' | i') hh <;> simp [e₁, vanishing_ideal_sum, index_embedding_x, Fin.ext_iff] at hh ⊢ <;> omega
  let E : Fin 3 ⊕ Fin (2 * g) ⊕ Fin (2 * g) ⊕ Fin N → MvPolynomial (Fin N ⊕ Fin N ⊕ Fin (2 * g + 3)) ℤ :=
    Sum.elim ![((small g : ℕ) : MvPolynomial _ ℤ) * X (index_embedding_x 0) - 1, rename e₀ eval_linear_map * X (index_embedding_x 1) - 1,
        rename e₁ good_poly * X (index_embedding_x 2) - 1]
      (Sum.elim (fun h => if h.1 ∈ S₀ then X (vanishing_ideal_sum h) else 0)
        (Sum.elim (fun h => if h.1 ∉ S then rename e₁ (h_minimal_poly h) else 0)
          fun p => X (Sum.inr (Sum.inl p)) - rename e₁ (restricted_subring_def p)))
  have hL2 : 2 ≤ ex^[109 * g + 68] g :=
    le_trans (by omega) (ex_iterate_growth_bounds.iterate_ex_growth_bound g (k := 109 * g + 68) (by omega))
  have h_j_bound_5 : small g ≤ 2 ^ (ex^[109 * g + 68] g + 1) := by
    have h1 := ex_iterate_growth_bounds.iterate_ex_doubling_bound g (k := 2) le_rfl
    have h2 : ex^[2] g ≤ ex^[109 * g + 68] g := ex_iterate_growth_bounds.iterate_ex_monotone_hahn_series_coefficients_and_embeddings_3 g (by omega)
    have h3 : 2 ^ ex^[2] g ≤ 2 ^ (ex^[109 * g + 68] g + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h_sum_elim_comp : ∀ j, bounded_height_number_field_structure (ex^[109 * g + 68] g + 3) (E j) := by
    rintro (k | h | h | p)
    · fin_cases k
      · exact bounded_coefficient_sum_nat_mul_X_sub_one h_j_bound_5 _
      · exact coeff_natabs_bound_mul_X_sub_one (height_rename_injective_number_field_approximation_and_witt_vectors he₀ seminorm_bound_4) _
      · exact coeff_natabs_bound_mul_X_sub_one (height_rename_injective_number_field_approximation_and_witt_vectors he₁ h_second_component_16) _
    · show bounded_height_number_field_structure _ (if h.1 ∈ S₀ then X (vanishing_ideal_sum h) else 0)
      split_ifs
      · exact degree_of_variable (by omega) _
      · exact zero_polynomial_satisfies_property _
    · show bounded_height_number_field_structure _ (if h.1 ∉ S then rename e₁ (h_minimal_poly h) else 0)
      split_ifs
      all_goals first
        | exact zero_polynomial_satisfies_property _
        | exact poly_degree_monotone_algebraic_independence_bounding (s := ex^[109 * g + 68] g + 1) (by omega) (height_rename_injective_number_field_approximation_and_witt_vectors he₁ (h_choose_14 h))
    · exact poly_degree_monotone_algebraic_independence_bounding (by omega) (bounded_coefficient_sum_X_sub (height_rename_injective_number_field_approximation_and_witt_vectors he₁ (restricted_subring_prop p)) _)
  have h_aux_7 : ex^[109 * g + 68] g + 3 ≤ tower_exponential_bound_integral_covering_and_lifting g := by
    have h1 := ex_iterate_growth_bounds.linear_le_ex (ex^[109 * g + 68] g)
    have h2 : ex (ex^[109 * g + 68] g) = ex^[109 * g + 69] g := (Function.iterate_succ_apply' ex _ g).symm
    have h3 := ex_iterate_growth_bounds.iterate_ex_bounded_by_target_ex_iterate_growth_bounds (g := g) (k := 109 * g + 69) (by omega)
    omega
  obtain ⟨P, hPb, hP⟩ := small_height_reindex (cardinality_bound_via_injective_coding co co_intertwining hrange) E h_sum_elim_comp
  refine ⟨P, fun i => poly_degree_monotone_algebraic_independence_bounding h_aux_7 (hPb i), ?_⟩
  intro L R _ _ _ ρ C hC z b
  have hvu : ∀ (u : Fin 3 → R) (k : Fin 3), Sum.elim (ρ ∘ C.pad_with_one co) (Sum.elim z (Fin.append b u)) (index_embedding_x k) = u k :=
    fun u k => by simp [index_embedding_x]
  have hvb : ∀ (u : Fin 3 → R) (h : Fin (2 * g)),
      Sum.elim (ρ ∘ C.pad_with_one co) (Sum.elim z (Fin.append b u)) (vanishing_ideal_sum h) = b h := fun u h => by simp [vanishing_ideal_sum]
  have hE : ∀ u : Fin 3 → R, (∀ j, aeval (Sum.elim (ρ ∘ C.pad_with_one co) (Sum.elim z (Fin.append b u))) (E j) = 0) ↔
      ((small g : R) * u 0 = 1 ∧
        aeval (Sum.elim (ρ ∘ C.pad_with_one co) (Sum.elim z (Fin.append b u))) (rename e₀ eval_linear_map) * u 1 = 1 ∧
        aeval (Sum.elim (ρ ∘ C.pad_with_one co) (Sum.elim z (Fin.append b u))) (rename e₁ good_poly) * u 2 = 1) ∧
      (∀ h : Fin (2 * g), h.1 ∈ S₀ → b h = 0) ∧
      (∀ h : Fin (2 * g), h.1 ∉ S →
        aeval (Sum.elim (ρ ∘ C.pad_with_one co) (Sum.elim z (Fin.append b u))) (rename e₁ (h_minimal_poly h)) = 0) ∧
      ∀ p, z p = aeval (Sum.elim (ρ ∘ C.pad_with_one co) (Sum.elim z (Fin.append b u))) (rename e₁ (restricted_subring_def p)) := by
    intro u
    constructor
    · intro H
      refine ⟨⟨?_, ?_, ?_⟩, fun h hh => ?_, fun h hh => ?_, fun p => ?_⟩
      · have := H (Sum.inl 0)
        simpa [E, hvu, sub_eq_zero] using this
      · have := H (Sum.inl 1)
        simpa [E, hvu, sub_eq_zero] using this
      · have := H (Sum.inl 2)
        simpa [E, hvu, sub_eq_zero] using this
      · have := H (Sum.inr (Sum.inl h))
        simpa [E, hh, hvb] using this
      · have := H (Sum.inr (Sum.inr (Sum.inl h)))
        simpa [E, hh] using this
      · have := H (Sum.inr (Sum.inr (Sum.inr p)))
        simpa [E, sub_eq_zero] using this
    · rintro ⟨⟨h0, h1, h2⟩, corollary_Q, heq, hz⟩ (k | h | h | p)
      · fin_cases k
        · simp [E, hvu, h0]
        · simp [E, hvu, h1]
        · simp [E, hvu, h2]
      · by_cases hh : h.1 ∈ S₀
        · simp [E, hh, hvb, corollary_Q h hh]
        · simp [E, hh]
      · by_cases hh : h.1 ∈ S
        · simp [E, hh]
        · simp [E, hh, heq h hh]
      · simp [E, ← hz p]
  obtain ⟨σ, hσ⟩ := huniv L C (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) hC.1 hC.2.2.1 hC.2.2.2
  let h_mem_adj : MvPolynomial (Fin (2 * g)) U →+* R := MvPolynomial.eval₂Hom (ρ.comp σ) b
  have phi_eq_f_2 : ∀ a, h_mem_adj (ιB a) = ρ (σ a) := fun a => MvPolynomial.eval₂Hom_C _ _ _
  have h_phi_coeff_eq : ∀ h, h_mem_adj (X h) = b h := fun h => MvPolynomial.eval₂Hom_X' _ _ _
  have g_rho_sigma_t_eq_one : (small g : R) * ρ (σ t) = 1 := by
    rw [← map_natCast ρ, ← map_mul, ← map_natCast σ, ← map_mul, ht, map_one, map_one]
  have h_is_unit_3 : IsUnit (small g : R) := ⟨⟨_, _, g_rho_sigma_t_eq_one, by rw [mul_comm]; exact g_rho_sigma_t_eq_one⟩, rfl⟩
  have cone_element_from_finset : C.map ρ = box_bound_combined.map h_mem_adj := by
    rw [← hσ, hahn_map_composition, hahn_map_composition]
    congr 1
    exact RingHom.ext fun a => (phi_eq_f_2 a).symm
  have map_good_hyp : (C.map ρ).good_hypotheses := BaseChange.map_preserves_surjectivity ρ hC.1
  have cardinality_delta_eq : (C.map ρ).cardinality_delta_norm_bounds = S₀ := hC.2.2.2
  have h_forall_u : ∀ u : Fin 3 → R, u 0 = ρ (σ t) →
      ∀ k, h_mem_adj (γ₀ k) = Sum.elim (ρ ∘ C.pad_with_one co) (Sum.elim z (Fin.append b u)) (e₀ k) := by
    intro u hu
    rintro (p | h | i)
    · show h_mem_adj (ιB _) = ρ (C.pad_with_one co p)
      rw [phi_eq_f_2, ← hσ, curve_map_commutes_with_evaluation]
    · show h_mem_adj (X h) = Sum.elim (ρ ∘ C.pad_with_one co) (Sum.elim z (Fin.append b u)) (vanishing_ideal_sum h)
      rw [h_phi_coeff_eq, hvb]
    · show h_mem_adj (ιB t) = Sum.elim (ρ ∘ C.pad_with_one co) (Sum.elim z (Fin.append b u)) (index_embedding_x 0)
      rw [phi_eq_f_2, hvu, hu]
  have unit_mul_x : ∀ u : Fin 3 → R, u 0 = ρ (σ t) → ∀ hm : IsUnit (h_mem_adj m0), h_mem_adj m0 * u 1 = 1 →
      ∀ k, IsLocalization.Away.lift m0 hm (γ₁ k) =
        Sum.elim (ρ ∘ C.pad_with_one co) (Sum.elim z (Fin.append b u)) (e₁ k) := by
    intro u hu hm h1
    have hψ : ∀ a, IsLocalization.Away.lift m0 hm (lam a) = h_mem_adj a := IsLocalization.Away.lift_eq m0 hm
    rintro (p | h | i)
    · show IsLocalization.Away.lift m0 hm (lam (ιB _)) = ρ (C.pad_with_one co p)
      rw [hψ, phi_eq_f_2, ← hσ, curve_map_commutes_with_evaluation]
    · show IsLocalization.Away.lift m0 hm (lam (X h)) =
        Sum.elim (ρ ∘ C.pad_with_one co) (Sum.elim z (Fin.append b u)) (vanishing_ideal_sum h)
      rw [hψ, h_phi_coeff_eq, hvb]
    · fin_cases i
      · show IsLocalization.Away.lift m0 hm (lam (ιB t)) =
          Sum.elim (ρ ∘ C.pad_with_one co) (Sum.elim z (Fin.append b u)) (index_embedding_x 0)
        rw [hψ, phi_eq_f_2, hvu, hu]
      · show IsLocalization.Away.lift m0 hm (IsLocalization.Away.invSelf (S := Localization.Away m0) m0) =
          Sum.elim (ρ ∘ C.pad_with_one co) (Sum.elim z (Fin.append b u)) (index_embedding_x 1)
        rw [hvu]
        refine left_inverse_unique_hahn_series_coefficient_bounds (a := h_mem_adj m0) ?_ (by simpa using h1)
        rw [← hψ m0, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  have h_unit_implies_zero : ∀ hm : IsUnit (h_mem_adj m0), (∀ h : Fin (2 * g), h.1 ∈ S₀ → b h = 0) →
      (C.map ρ).transition_condition S b (C'.map (IsLocalization.Away.lift m0 hm)) := by
    intro hm corollary_Q
    have h_map_eq_lift : C.map ρ = group_action_orbit_separation.map (IsLocalization.Away.lift m0 hm) := by
      rw [cone_element_from_finset, hahn_map_composition]
      exact congrArg box_bound_combined.map (IsLocalization.Away.lift_comp (S := Localization.Away m0) m0 hm).symm
    have h_height_bound_5 : b = IsLocalization.Away.lift m0 hm ∘ (lam ∘ X) := funext fun h => by
      simp only [Function.comp_apply]
      rw [IsLocalization.Away.lift_eq, h_phi_coeff_eq]
    obtain ⟨Φ', diagonalize_cover_result, hcomm⟩ := (((height_with_iff.jacobian_groupoid_props _).2 1).2 h_root_3 lift_seq_exists).2.2.1 R (IsLocalization.Away.lift m0 hm)
    have hiso := BaseChange.equivalence_base_change (IsLocalization.Away.lift m0 hm) orbit_sep_result diagonalize_cover_result hcomm
    rw [map_one] at diagonalize_cover_result hiso
    refine ⟨fun h hh => corollary_Q h (cardinality_delta_eq ▸ hh), BaseChange.map_preserves_surjectivity _ hC', h_bound_94, Φ', by rw [h_map_eq_lift]; exact hiso, ?_⟩
    rw [h_map_eq_lift, h_height_bound_5, map_commutes_with_evaluation, hcomm, h_root_exists_2, BaseChange.hahn_series_map_single, map_one]
  have normal : ∀ hm : IsUnit (h_mem_adj m0), (∀ h : Fin (2 * g), h.1 ∈ S₀ → b h = 0) →
      (∀ h : Fin (2 * g), h.1 ∉ S →
        IsLocalization.Away.lift m0 hm ((C'.f (C'.top + 2 * g - h)).coeff (-(C'.top : ℤ))) = 0) →
      (C'.map (IsLocalization.Away.lift m0 hm)).sub_equiv_mapped_inductive := by
    intro hm corollary_Q heq
    refine ⟨((cells.unique_lift_x R g (C.map ρ) hg h_is_unit_3 map_good_hyp).1 S b _ (h_unit_implies_zero hm corollary_Q)).1, fun h hh hnot => ?_⟩
    exact heq ⟨h, hh⟩ (by simpa [step_function_structure_matrix_step_filtration_foundations.map, h_bound_94] using hnot)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨D, hD, hDz⟩
    have corollary_Q : ∀ h : Fin (2 * g), h.1 ∈ S₀ → b h = 0 := fun h hh => hD.1.1 h (cardinality_delta_eq.symm ▸ hh)
    obtain ⟨-, h_etale_chart_2, h_valuation_bound_4, h_disc_bound, h_last_22, h_last_component_6⟩ := hD.1
    obtain ⟨weight_data_hypothesis, h_eval_sum_endo, eval_sum_result⟩ := (((height_with_iff.jacobian_groupoid_props _).2 1).2 root_existence h_hom_nonzero).2.2.1 R h_mem_adj
    rw [map_one] at h_eval_sum_endo
    have lift_seq_commutes : (C.map ρ).snd_via_image b = (box_bound_combined.snd_via_image X).map h_mem_adj := by
      rw [cone_element_from_finset, ← map_commutes_with_evaluation]
      congr 1
      exact funext fun h => (h_phi_coeff_eq h).symm
    have h_monomial_eq : leading_term_at_k (2 * g) ((C.map ρ).snd_via_image b) := valuation_bounds_and_coprime_identities.valuation_bound_of_C_eval map_good_hyp le_rfl b
    have h_isometric_emb : h_disc_bound = weight_data_hypothesis := (height_with_iff.root R (2 * g) _ (by omega) (two_g_is_unit_hahn_series_coefficient_bounds hg g_rho_sigma_t_eq_one) h_monomial_eq).unique
      ⟨h_last_22.1, h_last_component_6⟩ ⟨h_eval_sum_endo, by rw [lift_seq_commutes, eval_sum_result, h_root_result, BaseChange.hahn_series_map_single, map_one]⟩
    have hm : IsUnit (h_mem_adj m0) := by
      have hu := (height_with_iff.move R g (C.map ρ) 1 h_disc_bound S map_good_hyp h_last_22.1 hS).2 ⟨D, h_etale_chart_2, h_valuation_bound_4, h_last_22⟩
      rw [h_isometric_emb, cone_element_from_finset, map_commutes_with_truncation box_bound_combined h_mem_adj eval_sum_result S, ← hm0] at hu
      exact hu
    have h_integrality_5 : D = C'.map (IsLocalization.Away.lift m0 hm) :=
      ((cells.unique_lift_x R g (C.map ρ) hg h_is_unit_3 map_good_hyp).1 S b _ (h_unit_implies_zero hm corollary_Q)).2.1 D hD.1
    let u : Fin 3 → R := ![ρ (σ t), ↑hm.unit⁻¹, ↑hD.2.2.unit⁻¹]
    have hu0 : u 0 = ρ (σ t) := rfl
    have h1 : h_mem_adj m0 * u 1 = 1 := hm.mul_val_inv
    refine ⟨u, fun i => ?_⟩
    revert i
    rw [hP R]
    refine (hE u).2 ⟨⟨g_rho_sigma_t_eq_one, ?_, ?_⟩, corollary_Q, fun h hh => ?_, fun p => ?_⟩
    · rw [aeval_rename_commutes_with_ring_hom γ₀ e₀ _ h_mem_adj (h_forall_u u hu0) eval_linear_map, h_witness_exists_3]
      exact h1
    · rw [aeval_rename_commutes_with_ring_hom γ₁ e₁ _ _ (unit_mul_x u hu0 hm h1) good_poly, h_good_pair, ← BaseChange.wronskian_ring_hom_compat, ← h_integrality_5]
      exact hD.2.2.mul_val_inv
    · rw [aeval_rename_commutes_with_ring_hom γ₁ e₁ _ _ (unit_mul_x u hu0 hm h1) (h_minimal_poly h), hQe h]
      have := hD.2.1.2 h.1 h.2 (by rw [h_valuation_bound_4]; exact hh)
      rw [h_integrality_5] at this
      exact this
    · rw [aeval_rename_commutes_with_ring_hom γ₁ e₁ _ _ (unit_mul_x u hu0 hm h1) (restricted_subring_def p), hQz p, ← curve_map_commutes_with_evaluation, ← h_integrality_5, hDz]
  · rintro ⟨u, hu⟩
    rw [hP R] at hu
    obtain ⟨⟨h0, h1, h2⟩, corollary_Q, heq, hz⟩ := (hE u).1 hu
    have hu0 : u 0 = ρ (σ t) := left_inverse_unique_hahn_series_coefficient_bounds h0 g_rho_sigma_t_eq_one
    rw [aeval_rename_commutes_with_ring_hom γ₀ e₀ _ h_mem_adj (h_forall_u u hu0) eval_linear_map, h_witness_exists_3] at h1
    have hm : IsUnit (h_mem_adj m0) := ⟨⟨_, _, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
    rw [aeval_rename_commutes_with_ring_hom γ₁ e₁ _ _ (unit_mul_x u hu0 hm h1) good_poly, h_good_pair] at h2
    refine ⟨C'.map (IsLocalization.Away.lift m0 hm), ⟨h_unit_implies_zero hm corollary_Q, normal hm corollary_Q fun h hh => ?_, ?_⟩, ?_⟩
    · have := heq h hh
      rwa [aeval_rename_commutes_with_ring_hom γ₁ e₁ _ _ (unit_mul_x u hu0 hm h1) (h_minimal_poly h), hQe h] at this
    · rw [BaseChange.wronskian_ring_hom_compat]
      exact ⟨⟨_, _, h2, by rw [mul_comm]; exact h2⟩, rfl⟩
    · funext p
      rw [curve_map_commutes_with_evaluation, ← hQz p, ← aeval_rename_commutes_with_ring_hom γ₁ e₁ _ _ (unit_mul_x u hu0 hm h1) (restricted_subring_def p), ← hz p]
  · intro u hu u' hu'
    simp only [Set.mem_ofPred_eq] at hu hu'
    rw [hP R] at hu hu'
    obtain ⟨⟨h0, h1, h2⟩, -⟩ := (hE u).1 hu
    obtain ⟨⟨k_nonneg, h_coeff_eq_15, h2'⟩, -⟩ := (hE u').1 hu'
    have hu0 : u 0 = ρ (σ t) := left_inverse_unique_hahn_series_coefficient_bounds h0 g_rho_sigma_t_eq_one
    have h_eval_ne_zero_10 : u' 0 = ρ (σ t) := left_inverse_unique_hahn_series_coefficient_bounds k_nonneg g_rho_sigma_t_eq_one
    rw [aeval_rename_commutes_with_ring_hom γ₀ e₀ _ h_mem_adj (h_forall_u u hu0) eval_linear_map, h_witness_exists_3] at h1
    rw [aeval_rename_commutes_with_ring_hom γ₀ e₀ _ h_mem_adj (h_forall_u u' h_eval_ne_zero_10) eval_linear_map, h_witness_exists_3] at h_coeff_eq_15
    have hm : IsUnit (h_mem_adj m0) := ⟨⟨_, _, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
    rw [aeval_rename_commutes_with_ring_hom γ₁ e₁ _ _ (unit_mul_x u hu0 hm h1) good_poly, h_good_pair] at h2
    rw [aeval_rename_commutes_with_ring_hom γ₁ e₁ _ _ (unit_mul_x u' h_eval_ne_zero_10 hm h_coeff_eq_15) good_poly, h_good_pair] at h2'
    funext k
    fin_cases k
    · exact hu0.trans h_eval_ne_zero_10.symm
    · exact left_inverse_unique_hahn_series_coefficient_bounds h1 h_coeff_eq_15
    · exact left_inverse_unique_hahn_series_coefficient_bounds h2 h2'

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.hahn_series_coefficient_bounds
