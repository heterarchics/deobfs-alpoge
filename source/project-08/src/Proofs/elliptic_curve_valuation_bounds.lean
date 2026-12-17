module
public import Proofs.weierstrass_torsion_height_bounds

@[expose] public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.weierstrass_torsion_height_bounds

open NumberField WeierstrassCurve
open scoped Classical

namespace bounded_height_chain

lemma nonsingular_point_transport_across_curve_eq {F : Type} [Field F] {W₁ W₂ : WeierstrassCurve.Affine F} (e : W₁ = W₂) {x y : F}
    (h : W₁.Nonsingular x y) (m : ℕ) (hm : m • (.some x y h : W₁.Point) = 0) :
    ∃ h' : W₂.Nonsingular x y, m • (.some x y h' : W₂.Point) = 0 := by
  subst e
  exact ⟨h, hm⟩

lemma torsion_preserved_under_complex_embedding {K : Type} [Field K] (σ : K →+* ℂ) (c₄ c₆ x y : K)
    (h : (weierstrass_curve_from_c4_c6 c₄ c₆).toAffine.Nonsingular x y) (m : ℕ)
    (hm : m • (.some x y h : (weierstrass_curve_from_c4_c6 c₄ c₆).toAffine.Point) = 0) :
    ∃ h' : (weierstrass_curve_from_c4_c6 (σ c₄) (σ c₆)).toAffine.Nonsingular (σ x) (σ y),
      m • (.some (σ x) (σ y) h' : (weierstrass_curve_from_c4_c6 (σ c₄) (σ c₆)).toAffine.Point) = 0 := by
  let _ : Algebra K ℂ := σ.toAlgebra
  have e₁ : (weierstrass_curve_from_c4_c6 c₄ c₆).toAffine = (weierstrass_curve_from_c4_c6 c₄ c₆).toAffine.baseChange K := by
    simp [WeierstrassCurve.Affine.baseChange, WeierstrassCurve.baseChange, Algebra.algebraMap_self]
  have e₂ : (weierstrass_curve_from_c4_c6 c₄ c₆).toAffine.baseChange ℂ = (weierstrass_curve_from_c4_c6 (σ c₄) (σ c₆)).toAffine := by
    ext <;> simp [WeierstrassCurve.Affine.baseChange, WeierstrassCurve.baseChange, weierstrass_curve_from_c4_c6,
      RingHom.algebraMap_toAlgebra, map_ofNat]
  obtain ⟨h₁, hm₁⟩ := nonsingular_point_transport_across_curve_eq e₁ h m hm
  have is_unit_preserved_under_ring_map := congrArg (WeierstrassCurve.Affine.Point.map (Algebra.ofId K ℂ)) hm₁
  rw [map_nsmul, WeierstrassCurve.Affine.Point.map_some, map_zero] at is_unit_preserved_under_ring_map
  exact nonsingular_point_transport_across_curve_eq e₂ _ m is_unit_preserved_under_ring_map

lemma nonsingular_point_satisfies_curve_equation {K : Type} [Field K] {c₄ c₆ x y : K} (h : (weierstrass_curve_from_c4_c6 c₄ c₆).toAffine.Nonsingular x y) :
    y ^ 2 = x ^ 3 - 27 * c₄ * x - 54 * c₆ := by
  have := (WeierstrassCurve.Affine.equation_iff x y).1 h.1
  simp only [weierstrass_curve_from_c4_c6] at this
  linear_combination this

lemma period_pair_c4_c6_discriminant_identity {M : IntermediateField ℚ integral_log_derivative} (Λ : PeriodPair) (c₄ c₆ : M)
    (hΔ : Λ.g₂ ^ 3 - 27 * Λ.g₃ ^ 2 = 6 ^ 12) (h₄ : ((c₄ : integral_log_derivative) : ℂ) = Λ.g₂ / 108)
    (h₆ : ((c₆ : integral_log_derivative) : ℂ) = Λ.g₃ / 216) : c₄ ^ 3 - c₆ ^ 2 = 1728 := by
  let φ : M →+* ℂ := ((algebraicClosure ℚ ℂ).val.comp M.val).toRingHom
  have phi_c4_eq : φ c₄ = Λ.g₂ / 108 := h₄
  have h_phi_c6_eq : φ c₆ = Λ.g₃ / 216 := h₆
  apply φ.injective
  rw [map_sub, map_pow, map_pow, map_ofNat, phi_c4_eq, h_phi_c6_eq]
  linear_combination hΔ / 108 ^ 3

lemma height_bound_from_curve_inequality {X Y C₄ C₆ m : ℝ} (h_log_height_nonneg_2 : 0 ≤ X) (log_height_nonneg_2 : 0 ≤ Y) (h_transfer_bound : 0 ≤ C₄) (h_coord_height_2 : 0 ≤ C₆)
    (hm : 1 ≤ m) (hX : X ≤ 10 ^ 9 * m ^ 2 * max 1 C₄) (hY : Y ^ 2 ≤ X ^ 3 + 27 * C₄ * X + 54 * C₆)
    (reduction_coordinate_height_dichotomy : C₆ ^ 2 ≤ C₄ ^ 3 + 1728) :
    X ≤ 10 ^ 16 * m ^ 3 * max 1 C₄ ^ 2 ∧ 2 * Y ≤ 10 ^ 16 * m ^ 3 * max 1 C₄ ^ 2 := by
  set K := max 1 C₄ with h_k_def_2
  have hK : 1 ≤ K := le_max_left _ _
  have hCK : C₄ ≤ K := le_max_right _ _
  have hK2 : K ≤ K ^ 2 := by nlinarith
  have h_one_le_pow : K ^ 2 ≤ K ^ 3 := by nlinarith
  have residue_ring_hom : K ^ 3 ≤ K ^ 4 := by nlinarith
  have exponential_inverse_for_level_two : m ≤ m ^ 2 := by nlinarith
  have m_ge_three : m ^ 2 ≤ m ^ 3 := by nlinarith
  have h_one_le_pow_7 : m ^ 3 ≤ m ^ 6 := by nlinarith [pow_le_pow_right₀ hm (show 3 ≤ 6 by norm_num)]
  have hm1 : 1 ≤ m ^ 2 := by nlinarith
  have h_c6_bound : C₆ ≤ 42 * K ^ 2 := by
    refine (pow_le_pow_iff_left₀ h_coord_height_2 (by positivity) two_ne_zero).1 ?_
    have : C₄ ^ 3 ≤ K ^ 3 := pow_le_pow_left₀ h_transfer_bound hCK 3
    nlinarith
  have h_x_cubed_le : X ^ 3 ≤ (10 ^ 9 * m ^ 2 * K) ^ 3 := pow_le_pow_left₀ h_log_height_nonneg_2 hX 3
  have hKX : C₄ * X ≤ K * (10 ^ 9 * m ^ 2 * K) := mul_le_mul hCK hX h_log_height_nonneg_2 (by linarith)
  refine ⟨?_, ?_⟩
  · have : 10 ^ 9 * m ^ 2 * K ≤ 10 ^ 16 * m ^ 3 * K ^ 2 := by
      have := mul_le_mul m_ge_three hK2 (by linarith) (by positivity)
      nlinarith
    linarith
  · refine (pow_le_pow_iff_left₀ (by linarith) (by positivity) two_ne_zero).1 ?_
    have e1 : (10 ^ 9 * m ^ 2 * K) ^ 3 ≤ 10 ^ 27 * (m ^ 6 * K ^ 4) := by
      have : (10 ^ 9 * m ^ 2 * K) ^ 3 = 10 ^ 27 * (m ^ 6 * K ^ 3) := by ring
      rw [this]
      have := mul_le_mul_of_nonneg_left residue_ring_hom (show (0:ℝ) ≤ m ^ 6 by positivity)
      nlinarith
    have e2 : K * (10 ^ 9 * m ^ 2 * K) ≤ 10 ^ 9 * (m ^ 6 * K ^ 4) := by
      have h_pos_anti : m ^ 2 ≤ m ^ 6 := le_trans m_ge_three h_one_le_pow_7
      have h_sq_le_pow4 : K ^ 2 ≤ K ^ 4 := le_trans h_one_le_pow residue_ring_hom
      have := mul_le_mul h_pos_anti h_sq_le_pow4 (by positivity) (by positivity)
      nlinarith
    have eval_rename_sum_inr_eq_aeval_map : K ^ 2 ≤ m ^ 6 * K ^ 4 := by
      have pow_k_eq_16 : 1 ≤ m ^ 6 := le_trans hm1 (le_trans m_ge_three h_one_le_pow_7)
      have h_sq_le_pow4 : K ^ 2 ≤ K ^ 4 := le_trans h_one_le_pow residue_ring_hom
      have := mul_le_mul pow_k_eq_16 h_sq_le_pow4 (by positivity) (by positivity)
      nlinarith
    have hpos : 0 ≤ m ^ 6 * K ^ 4 := by positivity
    have : (10 ^ 16 * m ^ 3 * K ^ 2) ^ 2 = 10 ^ 32 * (m ^ 6 * K ^ 4) := by ring
    rw [this]
    nlinarith

lemma finite_place_natural_number_bound {K : Type} [Field K] (v : AbsoluteValue K ℝ) (boolean_component_weight : IsNonarchimedean v) (n : ℕ) :
    v (n : K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (boolean_component_weight _ _).trans (max_le ih (by simp))

lemma nonarchimedean_absval_sub_le_max {K : Type} [Field K] (v : AbsoluteValue K ℝ) (boolean_component_weight : IsNonarchimedean v) (a b : K) :
    v (a - b) ≤ max (v a) (v b) := by
  rw [sub_eq_add_neg, ← AbsoluteValue.map_neg v b]
  exact boolean_component_weight _ _

lemma elliptic_curve_val_bound {K : Type} [Field K] [CharZero K] (v : AbsoluteValue K ℝ) (boolean_component_weight : IsNonarchimedean v)
    {c₄ c₆ x y : K} {m : ℕ} (hm : 1 ≤ m) (hc : c₄ ^ 3 - c₆ ^ 2 = 1728)
    (heq : y ^ 2 = x ^ 3 - 27 * c₄ * x - 54 * c₆) (hx : v ((m : K) ^ 2 * x) ≤ max 1 (v c₄)) :
    v x ≤ (v (m : K))⁻¹ ^ 3 * max 1 (v c₄) ^ 2 ∧
      v (2 * y) ≤ (v (m : K))⁻¹ ^ 3 * max 1 (v c₄) ^ 2 := by
  set K₀ := max 1 (v c₄) with hK₀
  have hK : 1 ≤ K₀ := le_max_left _ _
  have h_alg_map_in_e : v c₄ ≤ K₀ := le_max_right _ _
  have floor_log_pos : 0 < v (m : K) := v.pos (Nat.cast_ne_zero.2 (by omega))
  have hm1 : v (m : K) ≤ 1 := finite_place_natural_number_bound v boolean_component_weight m
  set u := (v (m : K))⁻¹ with hu
  have hu1 : 1 ≤ u := one_le_inv₀ floor_log_pos |>.2 hm1
  have hx2 : v x ≤ u ^ 2 * K₀ := by
    rw [map_mul, map_pow] at hx
    have : v x = u ^ 2 * (v (m : K) ^ 2 * v x) := by
      rw [hu]; field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  have h_log_height_nonneg_2 : 0 ≤ v x := v.nonneg _
  have hK2 : K₀ ≤ K₀ ^ 2 := by nlinarith
  have h_cube_le_fourth : K₀ ^ 3 ≤ K₀ ^ 4 := by nlinarith [pow_pos (by linarith : (0:ℝ) < K₀) 3]
  have h_pow_le_5 : u ^ 2 ≤ u ^ 6 := pow_le_pow_right₀ hu1 (by norm_num)
  have is_unit_36 : 1 ≤ u ^ 6 := one_le_pow₀ hu1
  have hu3 : 1 ≤ u ^ 3 := one_le_pow₀ hu1
  have u_sq_le_u_cube : u ^ 2 ≤ u ^ 3 := pow_le_pow_right₀ hu1 (by norm_num)
  have h_c6_eq : v c₆ ≤ K₀ ^ 2 := by
    have e : c₆ ^ 2 = c₄ ^ 3 - ((1728 : ℕ) : K) := by push_cast; linear_combination -hc
    have h1 : v c₆ ^ 2 ≤ K₀ ^ 3 := by
      rw [← map_pow, e]
      refine (nonarchimedean_absval_sub_le_max v boolean_component_weight _ _).trans (max_le ?_ ((finite_place_natural_number_bound v boolean_component_weight _).trans (one_le_pow₀ hK)))
      rw [map_pow]
      exact pow_le_pow_left₀ (v.nonneg _) h_alg_map_in_e 3
    refine (pow_le_pow_iff_left₀ (v.nonneg _) (by positivity) two_ne_zero).1 ?_
    nlinarith
  have hy : v y ≤ u ^ 3 * K₀ ^ 2 := by
    refine (pow_le_pow_iff_left₀ (v.nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [← map_pow, heq]
    have root_decomposition_last : v (54 * c₆) ≤ K₀ ^ 2 := by
      rw [map_mul]
      have := finite_place_natural_number_bound v boolean_component_weight 54
      push_cast at this
      nlinarith [v.nonneg c₆, v.nonneg (54 : K)]
    have h_exp_lower_bound : v (27 * c₄ * x) ≤ K₀ * (u ^ 2 * K₀) := by
      rw [map_mul, map_mul]
      have := finite_place_natural_number_bound v boolean_component_weight 27
      push_cast at this
      have h1 : v 27 * v c₄ ≤ K₀ := by nlinarith [v.nonneg c₄, v.nonneg (27 : K)]
      exact mul_le_mul h1 hx2 h_log_height_nonneg_2 (by linarith)
    have hx3 : v (x ^ 3) ≤ (u ^ 2 * K₀) ^ 3 := by
      rw [map_pow]; exact pow_le_pow_left₀ h_log_height_nonneg_2 hx2 3
    have h_pow_le_4 : K₀ ^ 2 ≤ K₀ ^ 4 := pow_le_pow_right₀ hK (by norm_num)
    rw [show (u ^ 3 * K₀ ^ 2) ^ 2 = u ^ 6 * K₀ ^ 4 by ring]
    refine (nonarchimedean_absval_sub_le_max v boolean_component_weight _ _).trans (max_le ((nonarchimedean_absval_sub_le_max v boolean_component_weight _ _).trans (max_le ?_ ?_)) ?_)
    · refine hx3.trans ?_
      rw [show (u ^ 2 * K₀) ^ 3 = u ^ 6 * K₀ ^ 3 by ring]
      exact mul_le_mul_of_nonneg_left h_cube_le_fourth (by positivity)
    · refine h_exp_lower_bound.trans ?_
      rw [show K₀ * (u ^ 2 * K₀) = u ^ 2 * K₀ ^ 2 by ring]
      exact mul_le_mul h_pow_le_5 h_pow_le_4 (by positivity) (by positivity)
    · refine root_decomposition_last.trans ?_
      simpa using mul_le_mul is_unit_36 h_pow_le_4 (by positivity) (by positivity)
  refine ⟨hx2.trans ?_, ?_⟩
  · exact mul_le_mul u_sq_le_u_cube hK2 (by linarith) (by positivity)
  · rw [map_mul]
    have := finite_place_natural_number_bound v boolean_component_weight 2
    push_cast at this
    nlinarith [v.nonneg y, v.nonneg (2 : K)]

end bounded_height_chain

open bounded_height_chain in
theorem bounded_height_chain_main : bounded_height_chain := by
  intro h_divisor h_meet_step h_analyticity p _ L _ j Λ A hp hG
  obtain ⟨M, hM, c₄, c₆, h_extend_scalars_2, hc₄, c6_ne_zero, h_cone_admissibility⟩ := h_divisor p L j Λ A hp hG
  have hc : c₄ ^ 3 - c₆ ^ 2 = 1728 := period_pair_c4_c6_discriminant_identity Λ c₄ c₆ hG.1 hc₄ c6_ne_zero
  choose! X Y hP hX hY hT using h_cone_admissibility
  let φ : M →+* ℂ := ((algebraicClosure ℚ ℂ).val.comp M.val).toRingHom
  have hφ : ∀ t : M, ((t : integral_log_derivative) : ℂ) = φ t := fun _ => rfl
  have hm : 1 ≤ 2 * p := by omega
  have h_c6_eq : c₆ ^ 2 = c₄ ^ 3 - 1728 := by linear_combination -hc
  set S := Finset.univ.filter
    (fun q : (Fin 2 → ZMod 2) × (Fin 2 → ZMod p) => sum_of_two_lattice_shifts Λ q.1 q.2 ∉ Λ.lattice) with hS
  have image_in_v : ∀ h a, sum_of_two_lattice_shifts Λ h a ∉ Λ.lattice → (h, a) ∈ S := fun h a hn => by simp [hS, hn]
  refine ⟨M, hM, c₄, insert (54 * c₄) (insert 0 (S.image (fun q => X q.1 q.2) ∪
    S.image (fun q => 2 * Y q.1 q.2))), h_extend_scalars_2, hc₄, ?_, ?_, ?_⟩
  · rintro w (rfl | ⟨h, a, hw | hw⟩)
    · refine ⟨54 * c₄, by simp, ?_⟩
      rw [hφ, map_mul, map_ofNat, ← hφ, hc₄]
      ring
    · by_cases hn : sum_of_two_lattice_shifts Λ h a ∈ Λ.lattice
      · refine ⟨0, by simp, ?_⟩
        rw [hw]
        simpa using (Λ.weierstrassP_coe ⟨_, hn⟩).symm
      · refine ⟨X h a, ?_, by rw [hw]; exact hX h a hn⟩
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_image.2 ⟨(h, a), image_in_v h a hn, rfl⟩)))
    · by_cases hn : sum_of_two_lattice_shifts Λ h a ∈ Λ.lattice
      · refine ⟨0, by simp, ?_⟩
        rw [hw]
        simpa using (Λ.derivWeierstrassP_coe ⟨_, hn⟩).symm
      · refine ⟨2 * Y h a, ?_, ?_⟩
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_image.2 ⟨(h, a), image_in_v h a hn, rfl⟩)))
        · rw [hw, hφ, map_mul, map_ofNat, ← hφ, hY h a hn]
          ring
  · intro b hb v
    rw [← InfinitePlace.norm_embedding_eq v b, ← InfinitePlace.norm_embedding_eq v c₄]
    set σ := v.embedding
    have hm1 : (1 : ℝ) ≤ 2 * p := by
      have : (3 : ℝ) ≤ p := by exact_mod_cast hp
      linarith
    have reduction_coordinate_height_dichotomy : ‖σ c₆‖ ^ 2 ≤ ‖σ c₄‖ ^ 3 + 1728 := by
      rw [← norm_pow, ← map_pow, h_c6_eq, map_sub, map_pow, map_ofNat]
      refine (norm_sub_le _ _).trans ?_
      simp
    have key : ∀ h a, sum_of_two_lattice_shifts Λ h a ∉ Λ.lattice →
        ‖σ (X h a)‖ ≤ 10 ^ 16 * (2 * p) ^ 3 * max 1 ‖σ c₄‖ ^ 2 ∧
          ‖σ (2 * Y h a)‖ ≤ 10 ^ 16 * (2 * p) ^ 3 * max 1 ‖σ c₄‖ ^ 2 := by
      intro h a hn
      obtain ⟨h', ht'⟩ := torsion_preserved_under_complex_embedding σ c₄ c₆ _ _ (hP h a hn) (2 * p) (by convert hT h a hn)
      have hdisc : σ c₄ ^ 3 - σ c₆ ^ 2 = 1728 := by
        rw [← map_pow, ← map_pow, ← map_sub, hc, map_ofNat]
      have hx := h_analyticity (σ c₄) (σ c₆) (σ (X h a)) (σ (Y h a)) (2 * p) h' hdisc hm ht'
      push_cast at hx
      have heq := congrArg σ (nonsingular_point_satisfies_curve_equation (hP h a hn))
      have h_kappa_prop : ‖σ (Y h a)‖ ^ 2 ≤ ‖σ (X h a)‖ ^ 3 + 27 * ‖σ c₄‖ * ‖σ (X h a)‖ + 54 * ‖σ c₆‖ := by
        rw [← norm_pow, ← map_pow, heq, map_sub, map_sub, map_mul, map_mul, map_mul, map_pow,
          map_ofNat, map_ofNat]
        refine (norm_sub_le _ _).trans ?_
        refine (add_le_add (norm_sub_le _ _) le_rfl).trans ?_
        simp [norm_pow]
      obtain ⟨r₁, r₂⟩ := height_bound_from_curve_inequality (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
        (norm_nonneg _) hm1 hx h_kappa_prop reduction_coordinate_height_dichotomy
      refine ⟨r₁, ?_⟩
      rw [map_mul, map_ofNat, norm_mul]
      simpa using r₂
    have hK : 1 ≤ max 1 ‖σ c₄‖ := le_max_left _ _
    have hB : max 1 ‖σ c₄‖ ≤ max 1 ‖σ c₄‖ ^ 2 := by nlinarith
    have hp3 : (1 : ℝ) ≤ (2 * p) ^ 3 := one_le_pow₀ hm1
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hb
    rcases hb with rfl | rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · rw [map_mul, map_ofNat, norm_mul]
      have : ‖σ c₄‖ ≤ max 1 ‖σ c₄‖ := le_max_right _ _
      have : max 1 ‖σ c₄‖ ^ 2 ≤ (2 * p) ^ 3 * max 1 ‖σ c₄‖ ^ 2 := by nlinarith
      norm_num
      nlinarith
    · simp only [map_zero, norm_zero]
      positivity
    · exact (key q.1 q.2 (Finset.mem_filter.1 hq).2).1
    · exact (key q.1 q.2 (Finset.mem_filter.1 hq).2).2
  · intro b hb v
    have boolean_component_weight : IsNonarchimedean v.val := fun x y => FinitePlace.add_le v x y
    have key : ∀ h a, sum_of_two_lattice_shifts Λ h a ∉ Λ.lattice →
        v (X h a) ≤ (v ((2 * p : ℕ) : M))⁻¹ ^ 3 * max 1 (v c₄) ^ 2 ∧
          v (2 * Y h a) ≤ (v ((2 * p : ℕ) : M))⁻¹ ^ 3 * max 1 (v c₄) ^ 2 := by
      intro h a hn
      have hx := h_meet_step M v.val c₄ c₆ (X h a) (Y h a) (2 * p) (hP h a hn) boolean_component_weight hc hm (by convert hT h a hn)
      exact elliptic_curve_val_bound v.val boolean_component_weight hm hc (nonsingular_point_satisfies_curve_equation (hP h a hn)) hx
    have hK : 1 ≤ max 1 (v c₄) := le_max_left _ _
    have hu : 1 ≤ (v ((2 * p : ℕ) : M))⁻¹ ^ 3 := by
      refine one_le_pow₀ (one_le_inv₀ (v.pos_iff.2 (Nat.cast_ne_zero.2 (by omega))) |>.2 ?_)
      exact finite_place_natural_number_bound v.val boolean_component_weight _
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hb
    rcases hb with rfl | rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · have root_decomposition_last : v (54 : M) ≤ 1 := by exact_mod_cast finite_place_natural_number_bound v.val boolean_component_weight 54
      rw [map_mul]
      have : v c₄ ≤ max 1 (v c₄) := le_max_right _ _
      have h0 : 0 ≤ v c₄ := apply_nonneg   v c₄
      have : max 1 (v c₄) ≤ max 1 (v c₄)   ^ 2 := by nlinarith
      nlinarith [apply_nonneg v (54 : M)]
    · rw [map_zero]
      positivity
    · exact (key q.1 q.2 (Finset.mem_filter.1 hq).2).1
    · exact (key q.1 q.2 (Finset.mem_filter.1 hq).2).2

end valuation_height_bounds_4.main_result_and_hypothesis_chain.weierstrass_torsion_height_bounds
