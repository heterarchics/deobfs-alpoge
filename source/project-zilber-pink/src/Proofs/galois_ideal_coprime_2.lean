import Mathlib
import Proofs.hecke_character_lseries
import Proofs.hecke_frobenius_ideals
import Proofs.ideal_congruence_mod
import Proofs.cyclic_group_character
import Proofs.frobenius_splitting_compatibility
import Proofs.field_ramification_frobenius
import Proofs.galois_ideal_coprime
import Proofs.norm_preserves_congruence
import Proofs.galois_frobenius_lift
import Proofs.artin_l_function

namespace invariant_function_structure

namespace artin_l_frobenius

open NumberField NumberField.InfinitePlace

noncomputable section

private lemma primitive_root_power_eq_iff_zmod {L' : Type} [Field L'] [NumberField L'] {Q : ℕ} {ζ : 𝓞 L'}
    (hζ : IsPrimitiveRoot ζ Q) (hQ : 0 < Q) (a b : ℕ) : ζ ^ a = ζ ^ b ↔ ((a : ZMod Q) = b) := by
  have hfin : IsOfFinOrder ζ := isOfFinOrder_iff_pow_eq_one.mpr ⟨Q, hQ, hζ.pow_eq_one⟩
  rw [ZMod.natCast_eq_natCast_iff, hζ.eq_orderOf]
  exact hfin.pow_eq_pow_iff_modEq

private lemma maximal_ideal_coprime {R : Type} [CommRing R] (P A : Ideal R) (hP : P.IsMaximal)
    (h : ¬ A ≤ P) : IsCoprime P A := by
  rw [Ideal.isCoprime_iff_sup_eq]
  by_contra kernel_nonzero
  exact h (le_sup_right.trans (hP.eq_of_le kernel_nonzero le_sup_left).ge)

private lemma product_nonzero_ideals_nonzero {R : Type} [CommRing R] [IsDomain R] (I J : Ideal R) (hI : I ≠ ⊥)
    (left_kernel_of_one_minus_eps : J ≠ ⊥) : I * J ≠ ⊥ := by
  rw [← Ideal.zero_eq_bot] at hI left_kernel_of_one_minus_eps ⊢
  exact mul_ne_zero hI left_kernel_of_one_minus_eps

private lemma power_nonzero_ideal_nonzero {R : Type} [CommRing R] [IsDomain R] (I : Ideal R) (n : ℕ)
    (hI : I ≠ ⊥) : I ^ n ≠ ⊥ := by
  rw [← Ideal.zero_eq_bot] at hI ⊢
  exact pow_ne_zero n hI

theorem galois_ideal_coprime_relation (hH : Hecke_functional_equation_and_growth) (h₁ : conductor_degree_bound_exists) (h₂ : class_count_degree_bound)
    {K L L' : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field L'] [NumberField L'] [Algebra K L] [Algebra L L'] [Algebra K L'] [IsScalarTower K L L']
    [IsGalois K L] [IsGalois K L'] (ψ : Gal(L/K) →* ℂˣ) (hψ : Function.Injective ψ) {Q : ℕ}
    (hQ : Q.Prime) (card_lower_bound_3 : 2 < Q) {ζ : 𝓞 L'} (hζ : IsPrimitiveRoot ζ Q)
    (h_faithful_smul : ∀ g : Gal(L'/K), (∀ x : L, g (algebraMap L L' x) = algebraMap L L' x) → g • ζ = ζ →
      g = 1)
    (hunr : ∀ p : Ideal (𝓞 K), p.IsMaximal → (Q : 𝓞 K) ∉ p → ¬ has_ramification_above K L p →
      ¬ has_ramification_above K L' p)
    (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (h_max_ideal_bound : ∀ p : Ideal (𝓞 K), p.IsMaximal → has_ramification_above K L p → m ≤ p)
    {x y : Ideal (𝓞 K)} (hx : x.IsMaximal) (hy : y.IsMaximal) (hxm : IsCoprime x m)
    (integrality_result : IsCoprime y m) (hxQ : (Q : 𝓞 K) ∉ x) (ih_witness : (Q : 𝓞 K) ∉ y) (c : ℕ)
    (hσ : main_conclusion_under_induction K L x = main_conclusion_under_induction K L y ^ c)
    (ht : ((Ideal.absNorm x : ℕ) : ZMod Q) = ((Ideal.absNorm y : ℕ) : ZMod Q) ^ c)
    (add_order_eq_n_2 : orderOf (main_conclusion_under_induction K L y) ∣ orderOf ((Ideal.absNorm y : ℕ) : ZMod Q)) :
    equiv_ideal_relation K L m x (y ^ c) := by
  classical
  have hab : ∀ a b : Gal(L/K), a * b = b * a := fun a b => hψ (by rw [map_mul, map_mul, mul_comm])
  have h_log_height_nonneg_2 : 0 < Q := hQ.pos
  have : NeZero Q := ⟨hQ.ne_zero⟩
  have h_gal_action_exponent : ∀ g : Gal(L'/K), ∃ a : ℕ, g • ζ = ζ ^ a := by
    intro g
    have h1 : (g • ζ) ^ Q = 1 := by rw [← smul_pow', hζ.pow_eq_one, smul_one]
    obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one h1
    exact ⟨i, hi.symm⟩
  have hab' : ∀ a b : Gal(L'/K), a * b = b * a := by
    intro a b
    obtain ⟨i, hi⟩ := h_gal_action_exponent a
    obtain ⟨j, hj⟩ := h_gal_action_exponent b
    refine galois_injectivity_from_primitive_root hζ h_faithful_smul ?_ ?_
    · change AlgEquiv.restrictNormalHom L (a * b) = AlgEquiv.restrictNormalHom L (b * a)
      rw [map_mul, map_mul, hab]
    · rw [mul_smul, mul_smul, hi, hj, smul_pow', smul_pow', hi, hj, ← pow_mul, ← pow_mul, mul_comm]
  have hnr : ∀ p : Ideal (𝓞 K), p.IsMaximal → IsCoprime p m → ¬ has_ramification_above K L p := by
    intro p hp pm_intertwining hr
    have hle := h_max_ideal_bound p hp hr
    rw [Ideal.isCoprime_iff_sup_eq, sup_eq_left.mpr hle] at pm_intertwining
    exact hp.ne_top pm_intertwining
  have hxL := hnr x hx hxm
  have hyL := hnr y hy integrality_result
  have h_le_x := hunr x hx hxQ hxL
  have hunr_applied := hunr y hy ih_witness hyL
  obtain ⟨hxr, hxz⟩ := frobenius_frobenius_splitting_compatibility hζ h_faithful_smul hab hab' hx hxQ hxL h_le_x
  obtain ⟨hyr, hyz⟩ := frobenius_frobenius_splitting_compatibility hζ h_faithful_smul hab hab' hy ih_witness hyL hunr_applied
  have h_martingale_symmetry_2 : ∀ k : ℕ, main_conclusion_under_induction K L' y ^ k • ζ = ζ ^ (Ideal.absNorm y) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_smul, hyz, smul_pow', ih, ← pow_mul, ← pow_succ]
  have hres : ∀ k : ℕ, (main_conclusion_under_induction K L' y ^ k).restrictNormal L = main_conclusion_under_induction K L y ^ k := by
    intro k
    change AlgEquiv.restrictNormalHom L (main_conclusion_under_induction K L' y ^ k) = _
    rw [map_pow]
    exact congrArg (· ^ k) hyr
  have hxy : main_conclusion_under_induction K L' x = main_conclusion_under_induction K L' y ^ c := by
    refine galois_injectivity_from_primitive_root hζ h_faithful_smul ?_ ?_
    · rw [hxr, hres, hσ]
    · rw [hxz, h_martingale_symmetry_2, primitive_root_power_eq_iff_zmod hζ h_log_height_nonneg_2, ht, Nat.cast_pow]
  set H : Subgroup Gal(L'/K) := Subgroup.zpowers (main_conclusion_under_induction K L' y) with h_height_def
  set E := IntermediateField.fixedField H with h_e_def_2
  have hfix : IntermediateField.fixingSubgroup E = H := IntermediateField.fixingSubgroup_fixedField H
  have h_sum_elim_mem : ∀ g : Gal(L'/E), g.restrictScalars K ∈ H := by
    intro g
    rw [← hfix, IntermediateField.mem_fixingSubgroup_iff]
    intro z hz
    exact g.commutes ⟨z, hz⟩
  have h_restrict_pow : ∀ (g : Gal(L'/E)) (n : ℕ), (g ^ n).restrictScalars K = (g.restrictScalars K) ^ n :=
    fun g n => map_pow (AlgEquiv.restrictScalarsHom K : Gal(L'/E) →* Gal(L'/K)) g n
  have h_gal_action_zeta : ∀ g : Gal(L'/E), g • ζ = (g.restrictScalars K) • ζ := fun g => rfl
  have h_martingale_symmetry : main_conclusion_under_induction K L' x ∈ H := by rw [hxy]; exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) c
  have h_in_zpowers : main_conclusion_under_induction K L' y ∈ H := Subgroup.mem_zpowers _
  obtain ⟨sc_extended_class, hPx, h_maximal_ideal_2⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L') x
  obtain ⟨transcendence_period_bounds, h_deriv_approx, maximal_ideal_lies_over⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L') y
  have h_under_eq_x : sc_extended_class.under (𝓞 K) = x := ((Ideal.liesOver_iff _ _).mp h_maximal_ideal_2).symm
  have h_under_eq : transcendence_period_bounds.under (𝓞 K) = y := ((Ideal.liesOver_iff _ _).mp maximal_ideal_lies_over).symm
  obtain ⟨h_n_plus_one_x_lt_one, x_le_shift, h_last_mul_zero⟩ := abelian_frobenius_relative_norm hab' H hx h_le_x h_martingale_symmetry sc_extended_class h_under_eq_x
  obtain ⟨h_strict_witness, h_exp_neg_small_2, finite_set_x⟩ := abelian_frobenius_relative_norm hab' H hy hunr_applied h_in_zpowers transcendence_period_bounds h_under_eq
  have gal_gen_is_power : ∀ g : Gal(L'/E), ∃ n : ℕ, g = main_conclusion_under_induction E L' (transcendence_period_bounds.under (𝓞 E)) ^ n := by
    intro g
    obtain ⟨n, hn⟩ := (mem_powers_iff_mem_zpowers).mpr (h_sum_elim_mem g)
    refine ⟨n, AlgEquiv.restrictScalars_injective K ?_⟩
    rw [h_restrict_pow, finite_set_x]
    exact hn.symm
  have h_gal_action_fixes : ∀ g : Gal(L'/E), g • ζ = ζ → g = 1 := by
    intro g hg
    obtain ⟨n, rfl⟩ := gal_gen_is_power g
    rw [h_gal_action_zeta, h_restrict_pow, finite_set_x] at hg
    have h2 : ζ ^ (Ideal.absNorm y) ^ n = ζ ^ 1 := by rw [pow_one, ← h_martingale_symmetry_2]; exact hg
    have h3 := (primitive_root_power_eq_iff_zmod hζ h_log_height_nonneg_2 _ _).mp h2
    rw [Nat.cast_pow, Nat.cast_one] at h3
    have h5 : main_conclusion_under_induction K L y ^ n = 1 := orderOf_dvd_iff_pow_eq_one.mp (add_order_eq_n_2.trans (orderOf_dvd_of_pow_eq_one h3))
    have reduction_coordinate_height_dichotomy : main_conclusion_under_induction K L' y ^ n = 1 := by
      refine galois_injectivity_from_primitive_root hζ h_faithful_smul ?_ ?_
      · rw [hres, h5]
        change (1 : Gal(L/K)) = AlgEquiv.restrictNormalHom L 1
        rw [map_one]
      · rw [hg, one_smul]
    refine AlgEquiv.restrictScalars_injective K ?_
    rw [h_restrict_pow, finite_set_x, reduction_coordinate_height_dichotomy]
    rfl
  have : IsCyclic Gal(L'/E) := ⟨⟨main_conclusion_under_induction E L' (transcendence_period_bounds.under (𝓞 E)), fun g => by
    obtain ⟨n, rfl⟩ := gal_gen_is_power g
    exact ⟨n, by simp⟩⟩⟩
  obtain ⟨hypothesis_ref_4, h_etale_presentation⟩ := cyclic_implies_injective_char (G := Gal(L'/E))
  obtain ⟨m₀, hm₀, det_differentiability, existence_of_differentiable_determinant_function⟩ :=
    galois_ideal_coprime_gauss_sum_condition hH h₁ h₂ hypothesis_ref_4 h_etale_presentation hQ card_lower_bound_3 hζ h_gal_action_fixes
  set X := sc_extended_class.under (𝓞 E) with h_ratio_quantity_eq
  set Y := transcendence_period_bounds.under (𝓞 E) with h_y_def_4
  have h_key_result_8 : X.IsMaximal := Ideal.IsMaximal.under _ _
  have h_y_is_maximal : Y.IsMaximal := Ideal.IsMaximal.under _ _
  have hx0 : x ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hx (NumberField.RingOfIntegers.not_isField K)
  have hy0 : y ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hy (NumberField.RingOfIntegers.not_isField K)
  have h_log_height_nonneg_3 : X ≠ ⊥ := fun h => hx0 (by rw [← h_n_plus_one_x_lt_one, h, Ideal.relNorm_bot])
  have log_height_nonneg_2 : Y ≠ ⊥ := fun h => hy0 (by rw [← h_strict_witness, h, Ideal.relNorm_bot])
  have h_det_unit : X.under (𝓞 K) = x := by rw [h_ratio_quantity_eq, Ideal.under_under]; exact h_under_eq_x
  have h_det_is_unit_3 : Y.under (𝓞 K) = y := by rw [h_y_def_4, Ideal.under_under]; exact h_under_eq
  set E_in_algebra : Ideal (𝓞 E) := m₀ * Ideal.span {(Q : 𝓞 E)} * m.map (algebraMap (𝓞 K) (𝓞 E)) with h_e_in_algebra
  have sym_alg_map_eq : (Q : 𝓞 E) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne_zero
  have h_mem_filter_9 : E_in_algebra ≠ ⊥ := product_nonzero_ideals_nonzero _ _ (product_nonzero_ideals_nonzero _ _ hm₀ (by rwa [Ne, Ideal.span_singleton_eq_bot]))
    (Ideal.map_ne_bot_of_ne_bot hm)
  have h_ideal_le_2 : E_in_algebra ≤ m₀ := Ideal.mul_le_left.trans Ideal.mul_le_left
  have h_e_in_algebra_2 : E_in_algebra ≤ Ideal.span {(Q : 𝓞 E)} := Ideal.mul_le_left.trans Ideal.mul_le_right
  have ideal_mul_le_right : E_in_algebra ≤ m.map (algebraMap (𝓞 K) (𝓞 E)) := Ideal.mul_le_right
  have maximal_ideal_property : ∀ (P : Ideal (𝓞 E)) (p : Ideal (𝓞 K)), P.IsMaximal → p.IsMaximal →
      P.under (𝓞 K) = p → (Q : 𝓞 K) ∉ p → IsCoprime p m → ¬ has_ramification_above E L' P →
      IsCoprime P E_in_algebra := by
    intro P p hP hp hPp hpQ pm_intertwining h_t_2
    refine IsCoprime.mul_right (IsCoprime.mul_right ?_ ?_) ?_
    · exact maximal_ideal_coprime P _ hP (fun h => h_t_2 ((det_differentiability P hP).mp h))
    · refine maximal_ideal_coprime P _ hP (fun h => hpQ ?_)
      rw [← hPp]
      show algebraMap (𝓞 K) (𝓞 E) (Q : 𝓞 K) ∈ P
      rw [map_natCast]
      exact h (Ideal.mem_span_singleton_self _)
    · refine maximal_ideal_coprime P _ hP (fun h => ?_)
      have hle : m ≤ p := by rw [← hPp]; exact Ideal.map_le_iff_le_comap.mp h
      rw [Ideal.isCoprime_iff_sup_eq, sup_eq_left.mpr hle] at pm_intertwining
      exact hp.ne_top pm_intertwining
  have h_analytic_at_3 : IsCoprime X E_in_algebra := maximal_ideal_property X x h_key_result_8 hx h_det_unit hxQ hxm x_le_shift
  have h_continuous_ext : IsCoprime Y E_in_algebra := maximal_ideal_property Y y h_y_is_maximal hy h_det_is_unit_3 ih_witness integrality_result h_exp_neg_small_2
  have martingale_sym_eq : main_conclusion_under_induction E L' X = main_conclusion_under_induction E L' Y ^ c :=
    AlgEquiv.restrictScalars_injective K (by rw [h_last_mul_zero, h_restrict_pow, finite_set_x, hxy])
  have sym_order_eq_one : main_conclusion_under_induction E L' Y ^ orderOf (main_conclusion_under_induction K L' y) = 1 :=
    AlgEquiv.restrictScalars_injective K (by rw [h_restrict_pow, finite_set_x, pow_orderOf_eq_one]; rfl)
  have partial_product_eq : ∀ n : ℕ, L_function_partial_product E L' hypothesis_ref_4 (Y ^ n) = ((hypothesis_ref_4 (main_conclusion_under_induction E L' Y ^ n) : ℂˣ) : ℂ) := by
    intro n
    induction n with
    | zero => rw [pow_zero, pow_zero, map_one, Units.val_one, Ideal.one_eq_top, artin_l_trivial_ideal]
    | succ n ih =>
      rw [pow_succ, artin_l_multiplicative hypothesis_ref_4 (power_nonzero_ideal_nonzero _ _ log_height_nonneg_2) log_height_nonneg_2, ih,
        frobenius_artin_reciprolog_compatibility hypothesis_ref_4 h_y_is_maximal log_height_nonneg_2, pow_succ, map_mul, Units.val_mul]
  have hr : 0 < orderOf (main_conclusion_under_induction K L' y) := orderOf_pos _
  have h_basis_ext : c + c * (orderOf (main_conclusion_under_induction K L' y) - 1) = orderOf (main_conclusion_under_induction K L' y) * c := by
    obtain ⟨s, hs⟩ : ∃ s, orderOf (main_conclusion_under_induction K L' y) = s + 1 := ⟨orderOf (main_conclusion_under_induction K L' y) - 1, by omega⟩
    rw [hs, Nat.add_sub_cancel]
    ring
  have v_le_bound_expr : ∀ I : Ideal (𝓞 E), I ≠ ⊥ → IsCoprime I E_in_algebra →
      L_function_partial_product E L' hypothesis_ref_4 I = ((hypothesis_ref_4 (main_conclusion_under_induction E L' Y ^ c) : ℂˣ) : ℂ) →
      equiv_ideal_relation E L' E_in_algebra (I * Y ^ (c * (orderOf (main_conclusion_under_induction K L' y) - 1))) ⊤ := by
    intro I hI hIc hi_prop
    refine (existence_of_differentiable_determinant_function E_in_algebra h_mem_filter_9 h_ideal_le_2 h_e_in_algebra_2 _ (product_nonzero_ideals_nonzero _ _ hI (power_nonzero_ideal_nonzero _ _ log_height_nonneg_2))
      (IsCoprime.mul_left hIc (IsCoprime.pow_left h_continuous_ext))).mp ?_
    rw [artin_l_multiplicative hypothesis_ref_4 hI (power_nonzero_ideal_nonzero _ _ log_height_nonneg_2), hi_prop, partial_product_eq, ← Units.val_mul, ← map_mul,
      ← pow_add, h_basis_ext, pow_mul, sym_order_eq_one, one_pow, map_one, Units.val_one]
  have hN1 := v_le_bound_expr X h_log_height_nonneg_3 h_analytic_at_3 (by rw [frobenius_artin_reciprolog_compatibility hypothesis_ref_4 h_key_result_8 h_log_height_nonneg_3, martingale_sym_eq])
  have hN2 := v_le_bound_expr (Y ^ c) (power_nonzero_ideal_nonzero _ _ log_height_nonneg_2) (IsCoprime.pow_left h_continuous_ext) (partial_product_eq c)
  have hXY : equiv_ideal_relation E L' E_in_algebra X (Y ^ c) :=
    sign_maps_zeta_bounds.ideal_congruent_cancel_mul (power_nonzero_ideal_nonzero _ _ log_height_nonneg_2)
      (sign_maps_zeta_bounds.ideal_congruent_trans hN1 (sign_maps_zeta_bounds.ideal_congruent_symm hN2))
  have hfin := rel_norm_preserves_relation (K := K) (E := E) (L := L) (L' := L')
    (primitive_root_implies_complex_place_artin_l_frobenius card_lower_bound_3 hζ) m ideal_mul_le_right hXY
  rwa [map_pow, h_n_plus_one_x_lt_one, h_strict_witness] at hfin

end

end artin_l_frobenius

end invariant_function_structure
