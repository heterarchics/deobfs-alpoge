module
public import Proofs.eisenstein_nonvanishing
import Proofs.lifted_character_properties

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical
open valuation_height_bounds_4.weil_representations_characters

variable {p : ℕ} [Fact p.Prime]

private def tower_double_exponential_valuation_height_bounds_5_4 (k : ℕ) : ℕ := 2 ^ 2 ^ k

private lemma equals_tower_160 : security_parameter_bound = tower_double_exponential_valuation_height_bounds_5_4 160 := rfl

private lemma tower_at_least_100 (k : ℕ) (hk : 3 ≤ k) : 100 ≤ tower_double_exponential_valuation_height_bounds_5_4 k := by
  unfold tower_double_exponential_valuation_height_bounds_5_4
  have h1 : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have h2 : 2 ^ 2 ^ 3 ≤ 2 ^ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h1
  calc 100 ≤ 2 ^ 2 ^ 3 := by norm_num
    _ ≤ 2 ^ 2 ^ k := h2

omit [Fact p.Prime] in
private lemma prime_at_least_100 (h : security_parameter_bound ≤ p) : 100 ≤ p := by
  rw [equals_tower_160] at h
  have := tower_at_least_100 160 (by norm_num)
  omega

private lemma discriminant_modular_form_identity {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F)
    (φ : F →+* ℂ) (τ : ℍ) (μ : ℂ) (h : is_scaled_eisenstein_pair (φ W.c₄) (φ W.c₆) τ μ) :
    φ (j_invariant_variant W) * ModularForm.discriminant τ = ModularForm.E₄ τ ^ 3 := by
  obtain ⟨hμ, h4, reduction_coordinate_height_dichotomy⟩ := h
  have hrel := congrArg φ W.c_relation
  simp only [map_mul, map_sub, map_pow, map_ofNat] at hrel
  rw [h4, reduction_coordinate_height_dichotomy] at hrel
  have hD := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq τ
  have moller_character_formula : ModularForm.discriminant τ ≠ 0 := ModularForm.discriminant_ne_zero τ
  have h_phi_ne_zero : φ W.Δ = μ ^ 12 * ModularForm.discriminant τ := by
    rw [hD]; linear_combination hrel / 1728
  unfold j_invariant_variant
  rw [map_div₀, map_pow, h_phi_ne_zero, h4]
  field_simp

private def reduced_representative_condition (g : SL(2, ZMod p)) : Prop :=
  (g 1 0).val < (-g 1 0).val ∨ g 1 0 = 0 ∧ (g 0 0).val < (-g 0 0).val

private noncomputable def reduced_finite_set (J : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    Finset SL(2, ZMod p) :=
  (stabilizer_orbit_set J).filter reduced_representative_condition

private lemma val_antisymmetry_zmod {t : ZMod p} (hp : 3 ≤ p) (ht : t ≠ 0) :
    t.val < (-t).val ↔ ¬ (-t).val < t.val := by
  have : NeZero t := ⟨ht⟩
  have boolean_component_weight : (-t).val = p - t.val := ZMod.val_neg_of_ne_zero t
  have hlt : t.val < p := ZMod.val_lt t
  have hpos : 0 < t.val := by
    rcases Nat.eq_zero_or_pos t.val with h | h
    · exact absurd ((ZMod.val_eq_zero t).mp h) ht
    · exact h
  have hodd : p % 2 = 1 := by
    rcases (Fact.out : p.Prime).eq_two_or_odd with h | h
    · omega
    · exact h
  rw [boolean_component_weight]
  omega

private lemma neg_g_reduced_iff (hp : 3 ≤ p) (g : SL(2, ZMod p)) :
    reduced_representative_condition (-g) ↔ ¬ reduced_representative_condition g := by
  have hneg : ∀ i j, (-g) i j = -(g i j) := fun i j => by
    simp [SpecialLinearGroup.coe_neg]
  unfold reduced_representative_condition
  rw [hneg, hneg, neg_neg, neg_neg]
  by_cases eval_sum_result : g 1 0 = 0
  · have h_val_bound_9 : g 0 0 ≠ 0 := by
      intro h0
      have hd := g.2
      rw [Matrix.det_fin_two] at hd
      have : (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 = 0 := h0
      have h' : (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 = 0 := eval_sum_result
      rw [this, h'] at hd
      simp at hd
    simp only [eval_sum_result, neg_zero, lt_self_iff_false, false_or, true_and]
    have := val_antisymmetry_zmod hp h_val_bound_9
    tauto
  · have := val_antisymmetry_zmod hp eval_sum_result
    have hn : -g 1 0 ≠ 0 := neg_ne_zero.mpr eval_sum_result
    simp only [eval_sum_result, hn, false_and, or_false]
    tauto

private lemma neg_mem_set_J {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {g : SL(2, ZMod p)}
    (hg : g ∈ stabilizer_orbit_set J) : -g ∈ stabilizer_orbit_set J := by
  unfold stabilizer_orbit_set at hg ⊢
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
  rw [SpecialLinearGroup.coe_neg]
  rcases hg with h | h
  · left
    rw [Matrix.neg_mul, Matrix.mul_neg, h]
  · right
    rw [Matrix.neg_mul, Matrix.mul_neg, h]

private lemma operator_J_as_sum (hp : 3 ≤ p) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (f : (Fin 3 → ZMod p) → ℂ)
    (hf : weil_tensor_action ρ (-1) f = f) :
    orbit_sum_weil_action ρ J f = 2 • ∑ g ∈ reduced_finite_set J, weil_tensor_action ρ g f := by
  have hF : ∀ g : SL(2, ZMod p), weil_tensor_action ρ (-g) f = weil_tensor_action ρ g f := fun g => by
    rw [← mul_neg_one, operator_composition, hf]
  unfold orbit_sum_weil_action reduced_finite_set
  rw [← Finset.sum_filter_add_sum_filter_not (stabilizer_orbit_set J) reduced_representative_condition, two_nsmul]
  congr 1
  refine Finset.sum_nbij' (fun g => -g) (fun g => -g) ?_ ?_ ?_ ?_ ?_
  · intro g hg
    simp only [Finset.mem_filter] at hg ⊢
    exact ⟨neg_mem_set_J hg.1, (neg_g_reduced_iff hp g).mpr hg.2⟩
  · intro g hg
    simp only [Finset.mem_filter] at hg ⊢
    refine ⟨neg_mem_set_J hg.1, ?_⟩
    rw [neg_g_reduced_iff hp]
    exact not_not.mpr hg.2
  · intro g _
    simp
  · intro g _
    simp
  · intro g _
    exact (hF g).symm

private lemma neg_one_fixes_theta (alt_path_symplectic : theta_series_modular_transformation_valuation_height_bounds_5) {n s k : ℕ} {κ : (Fin 3 → ℤ) → ℤ}
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hp : 20 ≤ p) (hT : is_admissible_triple_valuation_height_bounds_5 p n s k)
    (hκ : is_valid_theta_kernel n κ) (hρ : is_valid_weil_representation ρ) (τ : ℍ) :
    weil_tensor_action ρ (-1) (theta_series_mod_p κ τ) = theta_series_mod_p κ τ := by
  have hk : Even k := by
    rcases hT with ⟨_, _, ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩⟩ <;> decide
  have is_unit_preserved_under_ring_map : SpecialLinearGroup.map (Int.castRingHom (ZMod p)) (-1 : SL(2, ℤ)) = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have he : ModularForm.eta (τ : ℂ) ^ s ≠ 0 := pow_ne_zero _ (ModularForm.eta_ne_zero τ.im_pos)
  funext x
  have h := (alt_path_symplectic p n s k κ ρ hp hT hκ hρ).1 (-1) τ x
  rw [ModularForm.SL_slash_apply, is_unit_preserved_under_ring_map, ModularGroup.SL_neg_smul, one_smul] at h
  have hden : UpperHalfPlane.denom (SpecialLinearGroup.toGL
      ((SpecialLinearGroup.map (Int.castRingHom ℝ)) (-1 : SL(2, ℤ)))) (τ : ℂ) = -1 := by
    simp [UpperHalfPlane.denom]
  have hz : ((-1 : ℂ)) ^ (-(k : ℤ)) = 1 := Even.neg_one_zpow ((Int.even_coe_nat k).2 hk).neg
  rw [hden, hz, mul_one] at h
  simp only [eta_power_theta_series, weil_tensor_action] at h ⊢
  have h' : (∑ y, (∏ i, ρ (-1) (x i) (y i)) * theta_series_mod_p κ τ y) * ModularForm.eta τ ^ s =
      theta_series_mod_p κ τ x * ModularForm.eta τ ^ s := by
    rw [Finset.sum_mul, h]
    exact Finset.sum_congr rfl fun y _ => by ring
  exact mul_right_cancel₀ he h'

private lemma nonvanishing_of_u (h_exists_9 : nonvanishing_character_sum_valuation_height_bounds_5_4) {n s k : ℕ} {κ : (Fin 3 → ℤ) → ℤ}
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {a b : Fin 2 → ZMod p} {c : ZMod p} (hp : security_parameter_bound ≤ p) (hT : is_admissible_triple_valuation_height_bounds_5 p n s k)
    (hκ : is_valid_theta_kernel n κ) (hρ : is_valid_weil_representation ρ) (hc : c ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (haJ : a ᵥ* J = c • a) (h_left_kernel_3 : b ᵥ* J = -c • b) (γ : SL(2, ZMod p))
    (hγ : ((γ⁻¹ : SL(2, ZMod p)).1 * J * γ.1) 1 0 ≠ 0) (K : Type) [Field K]
    (χ : cyclotomic_subring p →+* K) (u : (Fin 3 → ZMod p) → cyclotomic_subring p) (hχ : χ p ≠ 0)
    (hu : ∀ z, (u z : ℂ) = p ^ 6 *
      ∑ g ∈ reduced_finite_set J, weil_tensor_action ρ (g * γ) (fun y => (fibonacci_sum_mod_p n κ y : ℂ)) z) :
    ∃ z, χ (u z) ≠ 0 := by
  classical
  have hypothesis_x := prime_at_least_100 hp
  have hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19 := hT.1
  have h_n_le_19 : n ≤ 19 := by omega
  have h_four_le_b_pow : (48 : ZMod p) ≠ 0 := by
    exact_mod_cast nat_cast_nonzero_mod_p_weil_representations_characters (p := p) (m := 48) (by omega) (by omega)
  have hp_w : (p : K) ≠ 0 := by simpa using hχ
  obtain ⟨pred_trace, det_bound_divisibility⟩ := eigenvector_implies_trace_det (by omega) hc ha hb haJ h_left_kernel_3
  have h_bound_9 : γ.1 * (γ⁻¹ : SL(2, ZMod p)).1 = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  have inv_mul_self : (γ⁻¹ : SL(2, ZMod p)).1 * γ.1 = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  set J' : Matrix (Fin 2) (Fin 2) (ZMod p) := (γ⁻¹ : SL(2, ZMod p)).1 * J * γ.1 with hJ'
  have h_trace_eq_rank : J'.trace = 0 := by
    rw [hJ', Matrix.trace_mul_comm, ← Matrix.mul_assoc, h_bound_9, Matrix.one_mul, pred_trace]
  have hdet' : J'.det = -c ^ 2 := by
    rw [hJ', Matrix.det_mul, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe,
      Matrix.SpecialLinearGroup.det_coe, det_bound_divisibility]
    ring
  have hsplit : has_split_eigenvalues J' :=
    ⟨h_trace_eq_rank, by rw [hdet']; exact neg_ne_zero.2 (pow_ne_zero 2 hc), c, by rw [hdet']; ring⟩
  have h_stabilizer_orbit : ∀ g ∈ stabilizer_orbit_set J,
      (γ⁻¹ * g * γ : SL(2, ZMod p)) ∈ stabilizer_orbit_set J' := fun g hg =>
    conjugation_preserves_stabilizer γ hg
  set R' : Finset SL(2, ZMod p) := (reduced_finite_set J).image fun g => γ⁻¹ * g * γ with hR'
  have h_r_in_sub : R' ⊆ stabilizer_orbit_set J' := fun g hg => by
    obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.1 hg
    exact h_stabilizer_orbit g₀ (Finset.mem_filter.1 hg₀).1
  have stabilizer_in_r : ∀ g ∈ stabilizer_orbit_set J', g ∈ R' ∨ -g ∈ R' := by
    intro g hg
    have h0 := conjugation_preserves_stabilizer γ⁻¹ hg
    have h_period_domain_exists : ((γ⁻¹ : SL(2, ZMod p))⁻¹ : SL(2, ZMod p)).1 * J' * (γ⁻¹ : SL(2, ZMod p)).1 = J := by
      rw [inv_inv, hJ']
      rw [show γ.1 * ((γ⁻¹ : SL(2, ZMod p)).1 * J * γ.1) * (γ⁻¹ : SL(2, ZMod p)).1 =
        (γ.1 * (γ⁻¹ : SL(2, ZMod p)).1) * J * (γ.1 * (γ⁻¹ : SL(2, ZMod p)).1) by
          simp only [Matrix.mul_assoc], h_bound_9, Matrix.one_mul, Matrix.mul_one]
    rw [h_period_domain_exists, inv_inv] at h0
    by_cases hf : reduced_representative_condition (γ * g * γ⁻¹)
    · left
      refine Finset.mem_image.2 ⟨γ * g * γ⁻¹, Finset.mem_filter.2 ⟨h0, hf⟩, ?_⟩
      simp [mul_assoc]
    · right
      have hf' : reduced_representative_condition (-(γ * g * γ⁻¹)) := (neg_g_reduced_iff (by omega) _).2 hf
      refine Finset.mem_image.2 ⟨-(γ * g * γ⁻¹),
        Finset.mem_filter.2 ⟨neg_mem_set_J h0, hf'⟩, ?_⟩
      simp [mul_assoc]
  have neg_not_in_r : ∀ g ∈ R', -g ∉ R' := by
    intro g hg hng
    obtain ⟨g₁, hg₁, rfl⟩ := Finset.mem_image.1 hg
    obtain ⟨g₂, hg₂, he₂⟩ := Finset.mem_image.1 hng
    have h12 : g₂ = -g₁ := by
      have h' : γ⁻¹ * g₂ * γ = γ⁻¹ * (-g₁) * γ := by rw [he₂]; simp
      exact mul_left_cancel (mul_right_cancel h')
    rw [h12] at hg₂
    exact ((neg_g_reduced_iff (by omega) g₁).1 (Finset.mem_filter.1 hg₂).2)
      (Finset.mem_filter.1 hg₁).2
  set e : (Fin 3 → ZMod p) → ℂ := fun y => ((fibonacci_sum_mod_p n κ y : ℤ) : ℂ) with he
  set V : Finset (Fin 3 → ZMod p) := (bounded_integer_vectors_sum_sq_eq_2n n).image fun w i => (w i : ZMod p) with hV
  have e_in_finite_type : ∀ x, e x ∈ cyclotomic_subring p := fun x => intCast_mem _ _
  have h_ext_zero : ∀ x ∉ V, e x = 0 := fun x hx => by
    simp only [he, weight_function_as_sum_over_solutions h_n_le_19 hκ x, Int.cast_eq_zero]
    exact Finset.sum_eq_zero fun w hw =>
      ite_eq_right_iff.2 fun hwx => absurd (Finset.mem_image.2 ⟨w, hw, hwx⟩) hx
  have h_exists_preimage : ∀ x ∈ V, character_on_modular_form χ (e x) ≠ 0 := fun x hx => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hx
    have complex_sign_to_zmod2 : fibonacci_sum_mod_p n κ (fun i => (w i : ZMod p)) = κ w := by
      rw [weight_function_as_sum_over_solutions h_n_le_19 hκ, Finset.sum_eq_single w]
      · simp
      · intro w' hw' kernel_nonzero
        exact ite_eq_right_iff.2 fun hc' => absurd (weight_mod_p_injective (by omega) hw' hw hc') kernel_nonzero
      · intro hw'
        exact absurd hw hw'
    simp only [he, complex_sign_to_zmod2, lift_char_int_cast]
    rcases kappa_values_are_unit hκ hw with h1 | h1 <;> simp [h1]
  have h_tsum_eq : V.card ≤ 36 := Finset.card_image_le.trans (card_bound_for_special_n hn).1
  have h_cover_4 : V.Nonempty := (Finset.card_pos.1 (card_bound_for_special_n hn).2).image _
  set ν : ZMod p := 2 * n with delta_ratio_def
  have norm_eq_nu : ∀ y ∈ V, y ⬝ᵥ y = ν := fun y hy => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hy
    have h1 := congrArg (Int.cast : ℤ → ZMod p) (mem_bounded_integer_vectors_iff.1 hw).2.1
    push_cast at h1
    simp only [dotProduct, Fin.sum_univ_three]
    exact h1
  have hν : ν ≠ 0 := by
    have h1 := nat_cast_nonzero_mod_p_weil_representations_characters (p := p) (m := 2 * n) (by omega) (by omega)
    push_cast at h1
    exact h1
  let ψ : AddChar (ZMod p) K :=
    { toFun := fun t => character_on_modular_form χ (scaled_additive_character t)
      map_zero_eq_one' := by simp only [mul_char_zero, lift_char_one]
      map_add_eq_mul' := fun a b => by
        simp only [mul_char_homomorphism, lift_char_multiplicative χ (mul_char_mem_roots a) (mul_char_mem_roots b)] }
  have psi_eq_residue_map : ∀ t, ψ t = character_on_modular_form χ (scaled_additive_character t) := fun t => rfl
  have hψ : ψ ≠ 1 := by
    intro h1
    have cubic_diophantine_bound_for_helper_fn : ∀ t : ZMod p, character_on_modular_form χ (scaled_additive_character t) = 1 := fun t => by
      rw [← psi_eq_residue_map, h1, AddChar.one_apply]
    have hsum := congrArg (character_on_modular_form χ) (sum_mul_char_eq_zero h_four_le_b_pow)
    rw [lift_char_finset_sum χ _ _ fun t _ => mul_char_mem_roots t, lift_char_zero] at hsum
    simp only [cubic_diophantine_bound_for_helper_fn, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one] at hsum
    exact hp_w hsum
  have h_dual_valuation_nonzero : ∀ t : ZMod p, character_on_modular_form χ (scaled_additive_character t) ≠ 0 := fun t h0 => by
    have h : character_on_modular_form χ (scaled_additive_character t * scaled_additive_character (-t)) = character_on_modular_form χ 1 := by rw [mul_char_inv]
    rw [lift_char_multiplicative χ (mul_char_mem_roots t) (mul_char_mem_roots (-t)), h0, zero_mul, lift_char_one] at h
    exact zero_ne_one h
  have hE : ∀ g x y, (p : ℂ) ^ 2 * ρ g x y ∈ cyclotomic_subring p := hρ.2.1
  have h_eq_identity : ∀ g : SL(2, ZMod p), g 1 0 ≠ 0 → character_on_modular_form χ ((p : ℂ) ^ 2 * ρ g 0 0) ≠ 0 :=
    fun g hg h0 => by
    have hc' := unitarity_diagonal_entry hρ hg
    have hm : ((p : ℂ) ^ 2 * ρ g 0 0) * ((p : ℂ) ^ 2 * starRingEnd ℂ (ρ g 0 0)) =
        ((p ^ 3 : ℕ) : ℂ) := by
      push_cast
      linear_combination (p : ℂ) ^ 3 * hc'
    have pair_in_set : (p : ℂ) ^ 2 * starRingEnd ℂ (ρ g 0 0) ∈ cyclotomic_subring p := by
      have := star_mem_roots (hE g 0 0)
      simpa using this
    have h := congrArg (character_on_modular_form χ) hm
    rw [lift_char_multiplicative χ (hE g 0 0) pair_in_set, h0, zero_mul, lift_char_nat_cast] at h
    push_cast at h
    exact pow_ne_zero 3 hp_w h.symm
  set s' := R'.filter fun g => g 1 0 ≠ 0 with h_sigma_over_sqrt_m
  set Z := ((R'.filter fun g => g 1 0 = 0) ×ˢ V).image fun q => (q.1 0 0)⁻¹ • q.2 with z_def_2
  have morphism_evaluation_at_points : Z.card ≤ 200 := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product]
    have h4 := degenerate_conjugators_bounded hγ h_r_in_sub
    nlinarith
  have h_nonempty_4 : s'.Nonempty := by
    obtain ⟨g, hg, hg10⟩ := trace_zero_exists_nonzero_lower_left (by omega) h_trace_eq_rank hγ
    rcases stabilizer_in_r g hg with h_g_le_n_3 | h_g_le_n_3
    · exact ⟨g, Finset.mem_filter.2 ⟨h_g_le_n_3, hg10⟩⟩
    · refine ⟨-g, Finset.mem_filter.2 ⟨h_g_le_n_3, ?_⟩⟩
      simpa [Matrix.SpecialLinearGroup.coe_neg] using hg10
  have g_nonzero_cond : ∀ g ∈ s', g 1 0 ≠ 0 ∧ -g ∉ s' := fun g hg => by
    rw [Finset.mem_filter] at hg
    exact ⟨hg.2, fun hng => neg_not_in_r g hg.1 (Finset.mem_filter.1 hng).1⟩
  have hA : ∀ g y, (p : ℂ) ^ 12 * ρ g 0 0 ^ 3 * scaled_additive_character (g 1 1 * ν / g 1 0) * e y ∈
      cyclotomic_subring p := fun g y => by
    have h : (p : ℂ) ^ 12 * ρ g 0 0 ^ 3 * scaled_additive_character (g 1 1 * ν / g 1 0) * e y =
        (p : ℂ) ^ 6 * ((p : ℂ) ^ 2 * ρ g 0 0) ^ 3 * scaled_additive_character (g 1 1 * ν / g 1 0) * e y := by ring
    rw [h]
    exact mul_mem (mul_mem (mul_mem (pow_mem (natCast_mem _ p) 6) (pow_mem (hE g 0 0) 3))
      (mul_char_mem_roots _)) (e_in_finite_type y)
  set cc : SL(2, ZMod p) → (Fin 3 → ZMod p) → K :=
    fun g y => character_on_modular_form χ ((p : ℂ) ^ 12 * ρ g 0 0 ^ 3 * scaled_additive_character (g 1 1 * ν / g 1 0) * e y)
    with h_cc_def
  have hcc : ∀ g ∈ s', ∀ y ∈ V, cc g y ≠ 0 := fun g hg y hy => by
    have hg10 := (Finset.mem_filter.1 hg).2
    have h : (p : ℂ) ^ 12 * ρ g 0 0 ^ 3 * scaled_additive_character (g 1 1 * ν / g 1 0) * e y =
        (p : ℂ) ^ 6 * ((p : ℂ) ^ 2 * ρ g 0 0) ^ 3 * scaled_additive_character (g 1 1 * ν / g 1 0) * e y := by ring
    simp only [h_cc_def, h]
    rw [lift_char_multiplicative χ (mul_mem (mul_mem (pow_mem (natCast_mem _ p) 6) (pow_mem (hE g 0 0) 3))
      (mul_char_mem_roots _)) (e_in_finite_type y), lift_char_multiplicative χ (mul_mem (pow_mem (natCast_mem _ p) 6)
      (pow_mem (hE g 0 0) 3)) (mul_char_mem_roots _), lift_char_multiplicative χ (pow_mem (natCast_mem _ p) 6)
      (pow_mem (hE g 0 0) 3)]
    have reduction_coordinate_height_dichotomy : character_on_modular_form χ ((p : ℂ) ^ 6) = (p : K) ^ 6 := by
      have := lift_char_nat_cast χ (p ^ 6)
      push_cast at this
      exact this
    have h3 : character_on_modular_form χ (((p : ℂ) ^ 2 * ρ g 0 0) ^ 3) =
        character_on_modular_form χ ((p : ℂ) ^ 2 * ρ g 0 0) ^ 3 := by
      rw [pow_succ, pow_succ, pow_one, lift_char_multiplicative χ (mul_mem (hE g 0 0) (hE g 0 0)) (hE g 0 0),
        lift_char_multiplicative χ (hE g 0 0) (hE g 0 0)]
      ring
    rw [reduction_coordinate_height_dichotomy, h3]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 6 hp_w)
      (pow_ne_zero 3 (h_eq_identity g hg10))) (h_dual_valuation_nonzero _)) (h_exists_preimage y hy)
  obtain ⟨x, h_is_integral_11, hx⟩ := h_exists_9 p K ψ J' s' V Z ν cc hψ hp hsplit hγ
    ((Finset.filter_subset _ _).trans h_r_in_sub) h_nonempty_4 g_nonzero_cond h_cover_4 h_tsum_eq hν norm_eq_nu morphism_evaluation_at_points hcc
  have h_poly_ineq_2 : ∀ g (φ : (Fin 3 → ZMod p) → ℂ), (∀ y, φ y ∈ cyclotomic_subring p) →
      ∀ x, (p : ℂ) ^ 6 * weil_tensor_action ρ g φ x ∈ cyclotomic_subring p := fun g φ hφ x => by
    unfold weil_tensor_action
    rw [Finset.mul_sum]
    refine sum_mem fun y _ => ?_
    have h : (p : ℂ) ^ 6 * ((∏ i, ρ g (x i) (y i)) * φ y) =
        (∏ i, (p : ℂ) ^ 2 * ρ g (x i) (y i)) * φ y := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring
    rw [h]
    exact mul_mem (prod_mem fun i _ => hE g _ _) (hφ y)
  set M : (Fin 3 → ZMod p) → ℂ := fun y => ∑ g ∈ R', weil_tensor_action ρ g e y with matrix_def_proof
  have h_eval_eq_zero : character_on_modular_form χ ((p : ℂ) ^ 12 * M x) ≠ 0 := by
    have h_log_sum_split : M x = ∑ g ∈ s', weil_tensor_action ρ g e x := by
      rw [matrix_def_proof, h_sigma_over_sqrt_m, Finset.sum_filter_of_ne]
      intro g hg kernel_nonzero hg10
      apply kernel_nonzero
      refine weil_rep_zero_when_degenerate hρ hg10 e x (h_ext_zero _ fun hmem => h_is_integral_11 ?_)
      have h_det_eq_5 : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
        have h1 := g.2
        rwa [Matrix.det_fin_two] at h1
      have h_val_bound_9 : g 0 0 ≠ 0 := by
        intro h0
        rw [h0, hg10] at h_det_eq_5
        simp at h_det_eq_5
      refine Finset.mem_image.2 ⟨(g, fun i => g 0 0 * x i),
        Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨hg, hg10⟩, hmem⟩, ?_⟩
      funext i
      simp [← mul_assoc, inv_mul_cancel₀ h_val_bound_9]
    have log_height_bound : ∀ g ∈ s', (p : ℂ) ^ 12 * weil_tensor_action ρ g e x = ∑ y ∈ V,
        ((p : ℂ) ^ 12 * ρ g 0 0 ^ 3 * scaled_additive_character (g 1 1 * ν / g 1 0) * e y) *
          scaled_additive_character ((g 0 0 * (x ⬝ᵥ x) - 2 * (x ⬝ᵥ y)) / g 1 0) := fun g hg => by
      rw [weil_rep_formula_nonzero_lower hρ (Finset.mem_filter.1 hg).2 V ν e h_ext_zero norm_eq_nu x, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      ring
    rw [h_log_sum_split, Finset.mul_sum, Finset.sum_congr rfl log_height_bound,
      lift_char_finset_sum χ _ _ fun g _ => sum_mem fun y _ => mul_mem (hA g y) (mul_char_mem_roots _)]
    convert hx using 1
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [lift_char_finset_sum χ _ _ fun y _ => mul_mem (hA g y) (mul_char_mem_roots _)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [lift_char_multiplicative χ (hA g y) (mul_char_mem_roots _)]
    rfl
  have h_mul_vec_zero : (p : ℂ) ^ 12 * M x =
      ∑ y, (∏ i, (p : ℂ) ^ 2 * ρ γ⁻¹ (x i) (y i)) * (u y : ℂ) := by
    have hinj : Set.InjOn (fun g : SL(2, ZMod p) => γ⁻¹ * g * γ) (reduced_finite_set J) :=
      fun g _ h _ e => by simpa using e
    set G : (Fin 3 → ZMod p) → ℂ :=
      fun y => ∑ g ∈ reduced_finite_set J, weil_tensor_action ρ (g * γ) e y with hG
    have hM' : M x = weil_tensor_action ρ γ⁻¹ G x := by
      rw [hG, weil_rep_additive_in_test_function, matrix_def_proof]
      simp only [hR']
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← operator_composition, mul_assoc]
    have hW : weil_tensor_action ρ γ⁻¹ G x = ∑ y, (∏ i, ρ γ⁻¹ (x i) (y i)) * G y := rfl
    rw [hM', hW, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hu y, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  by_contra hno
  push Not at hno
  apply h_eval_eq_zero
  rw [h_mul_vec_zero, lift_char_finset_sum χ _ _ fun y _ => mul_mem (prod_mem fun i _ => hE _ _ _) (u y).2]
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [lift_char_multiplicative χ (prod_mem fun i _ => hE _ _ _) (u y).2, lift_char_apply χ (u y).2]
  simp [hno y]

theorem main_result_auxiliary_implication_chain : auxiliary_implication_chain_valuation_height_bounds_5 := by
  intro hA h_exists_9 alt_path_symplectic p n s k _ κ ρ J a b c F _ _ W φ τ μ x y w hp hT hκ hρ _ hc ha hb haJ h_left_kernel_3 infimum_related_value
    hx hy hj hwp hwx hwy
  have lam_ge_hundred := prime_at_least_100 hp
  have half_r_s_eq := hA p n s k κ ρ (reduced_finite_set J) J a b c F φ (j_invariant_variant W) x y τ w (by omega) hT hκ hρ
    hc ha hb haJ h_left_kernel_3
    (fun γ hγ K _ χ u hχ hu => nonvanishing_of_u h_exists_9 hp hT hκ hρ hc ha hb haJ h_left_kernel_3 γ hγ K χ u hχ hu)
    (discriminant_modular_form_identity W φ τ μ infimum_related_value) hx hy hj hwp hwx hwy
  rw [operator_J_as_sum (by omega) ρ J _ (neg_one_fixes_theta alt_path_symplectic (by omega) hT hκ hρ τ)]
  intro h
  apply half_r_s_eq
  funext z
  have := congrFun h z
  simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, Nat.cast_ofNat] at this
  simpa using this

end valuation_height_bounds_4
