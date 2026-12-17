module
public import Proofs.galois_auto_order_fixed
public import Proofs.dual_valuation_lift_2
public import Proofs.dual_valuation_lift
public import Proofs.binomial_valuation_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.Dual
namespace Lift
open Module Polynomial IntermediateField
open scoped NNReal ENNReal

theorem valuation_of_nat_le_one_dual_lift_valuations {K : Type} [Field K] (w : Valuation K ℝ≥0) (n : ℕ) : w n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (w.map_add _ _).trans (max_le ih (by rw [map_one]))

theorem separable_element_valuation_property {E F : Type} [Field E] [Field F] [Algebra E F] {v : Valuation F ℝ≥0} {y : F}
    {P : E[X]} (hP : P.Monic) (total_coeff_degree : P.natDegree = finrank E F) (hpos : 0 < finrank E F) (hy : E⟮y⟯ = ⊤)
    (bounded_integral_power_and_root : aeval y P = 0) (co_intertwining : ∀ i, v (algebraMap E F (P.coeff i)) ≤ 1)
    (homogeneous_poly_deriv_at_zero : v (aeval y (derivative P)) = 1) : dual_integral_valuation_separable_condition E v y := by
  haveI : FiniteDimensional E F := Module.finite_of_finrank_pos hpos
  have hint : IsIntegral E y := .of_finite E y
  have exists_orthogonal_nilpotent_element : P = minpoly E y := by
    refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hP (minpoly.dvd E y bounded_integral_power_and_root) ?_
    rw [total_coeff_degree, ← IntermediateField.adjoin.finrank hint, hy, IntermediateField.finrank_top']
  subst exists_orthogonal_nilpotent_element
  exact ⟨hint, hy, co_intertwining, homogeneous_poly_deriv_at_zero⟩

theorem valuation_comap_preserves_v {E F : Type} [Field E] [Field F] [Algebra dual_algebraic_closure_Q E] [Algebra dual_algebraic_closure_Q F] [Algebra E F]
    [IsScalarTower dual_algebraic_closure_Q E F] {s : ultrametric_data} {u : Valuation E ℝ≥0} (hu : dual_place_compatibility s u) {w : Valuation F ℝ≥0}
    (hw : w.comap (algebraMap E F) = u) (c : dual_algebraic_closure_Q) : w (algebraMap dual_algebraic_closure_Q F c) = s.v c := by
  rw [IsScalarTower.algebraMap_apply dual_algebraic_closure_Q E F, ← hu.const, ← hw, Valuation.comap_apply]

theorem valuation_comap_algebra_map_eq {E F : Type} [Field E] [Field F] [Algebra E F] {u : Valuation E ℝ≥0}
    {w : Valuation F ℝ≥0} (hw : w.comap (algebraMap E F) = u) (e : E) : w (algebraMap E F e) = u e := by
  rw [← hw, Valuation.comap_apply]

theorem determinant_negation {L F : Type} [Field L] [Field F] [Algebra L F] {g : ℕ} (φ : F) (x : Fin g → F) :
    eval_2 L (-φ) x = -eval_2 L φ x := by
  simp [eval_2, neg_smul]

theorem alg_hom_congruence (hM : dual_wronskian_transfer_dual_space_heights_3) {E F : Type} [Field E] [Field F] [Algebra dual_algebraic_closure_Q E] [Algebra dual_algebraic_closure_Q F] [Algebra E F]
    [IsScalarTower dual_algebraic_closure_Q E F] {g : ℕ} {φ ψ : E} {x T : Fin g → E} (h : eval_2 dual_algebraic_closure_Q φ x = eval_2 dual_algebraic_closure_Q ψ T) :
    eval_2 dual_algebraic_closure_Q (algebraMap E F φ) (algebraMap E F ∘ x) = eval_2 dual_algebraic_closure_Q (algebraMap E F ψ) (algebraMap E F ∘ T) := by
  have hc : (algebraMap E F).comp (algebraMap dual_algebraic_closure_Q E) = (algebraMap dual_algebraic_closure_Q F).comp (RingHom.id dual_algebraic_closure_Q) :=
    RingHom.ext fun c => (IsScalarTower.algebraMap_apply dual_algebraic_closure_Q E F c).symm
  have h0 : ∑ j, eval_2 dual_algebraic_closure_Q (![φ, -ψ] j) (![x, T] j) = 0 := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [determinant_negation, h, add_neg_cancel]
  have h1 := (hM dual_algebraic_closure_Q E dual_algebraic_closure_Q F (RingHom.id dual_algebraic_closure_Q) (algebraMap E F) g 2 ![φ, -ψ] ![x, T] hc).1 h0
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_neg] at h1
  rw [determinant_negation, add_neg_eq_zero] at h1
  exact h1

theorem existence_valuation_extension_with_property (hM : dual_wronskian_transfer_dual_space_heights_3) (hV : valuation_extension_algebraic) (hP : dual_extension_simple) (hF : derivation_unit_ball) {E F : Type}
    [Field E] [Field F] [Algebra dual_algebraic_closure_Q E] [Algebra dual_algebraic_closure_Q F] [Algebra E F] [IsScalarTower dual_algebraic_closure_Q E F]
    [FiniteDimensional E F] {s : ultrametric_data} {v' : Valuation E ℝ≥0} {g : ℕ} {T x : Fin g → E} {φ ψ : E} {y : F}
    (hv' : dual_place_compatibility s v') (hT : base_change_fiber_data v' T) (hω : eval_2 dual_algebraic_closure_Q φ x = eval_2 dual_algebraic_closure_Q ψ T)
    (hy : ∀ v : Valuation F ℝ≥0, v.comap (algebraMap E F) = v' → dual_integral_valuation_separable_condition E v y) :
    ∃ v : Valuation F ℝ≥0, dual_form_representable s v (eval_2 dual_algebraic_closure_Q (algebraMap E F φ) (algebraMap E F ∘ x)) (v' ψ) := by
  obtain ⟨v, boolean_component_weight⟩ := hV E F v'
  have hc : v.comap (algebraMap E F) = v' := Valuation.ext boolean_component_weight
  have he := hy v hc
  have intertwining_structured_decomposition_partition_3 := (hP E F s v y (hc ▸ hv') he).1
  have hfr := hF.1 E F s v y g T (hc ▸ hv') he (hc ▸ hT)
  exact ⟨v, intertwining_structured_decomposition_partition_3, algebraMap E F ∘ T, algebraMap E F ψ, hfr, alg_hom_congruence hM hω, boolean_component_weight ψ⟩

theorem normalize_valuation_by_power {E : Type} [Field E] [Algebra dual_algebraic_closure_Q E] {s : ultrametric_data} {v : Valuation E ℝ≥0}
    (boolean_component_weight : dual_place_compatibility s v) {f : E} (hf : f ≠ 0) {n : ℕ} (hn : 0 < n) :
    ∃ k : dual_algebraic_closure_Q, k ≠ 0 ∧ v (f * (algebraMap dual_algebraic_closure_Q E k ^ n)⁻¹) = 1 := by
  obtain ⟨K, π, hS, -, hπ, -, complex_sign_to_zmod2⟩ := boolean_component_weight.level {f}
  obtain ⟨m, hm⟩ := complex_sign_to_zmod2 f (hS (Finset.mem_coe.2 (Finset.mem_singleton_self f))) hf
  obtain ⟨k, hk⟩ := IsAlgClosed.exists_pow_nat_eq (π ^ m) hn
  have transition_matrix_existence : k ≠ 0 := by
    rintro rfl
    exact zpow_ne_zero m hπ (by rw [← hk]; exact zero_pow hn.ne')
  refine ⟨k, transition_matrix_existence, ?_⟩
  rw [map_mul, map_inv₀, map_pow, boolean_component_weight.const, ← map_pow, hk, map_zpow₀, hm,
    mul_inv_cancel₀ (zpow_ne_zero _ ((Valuation.ne_zero_iff _).2 hπ))]

theorem sigma_scaling_generator_preservation {E F : Type} [Field E] [Field F] [Algebra E F] {σ : F ≃ₐ[E] F} {z c : F} {a : E}
    (ha : a ≠ 0) (hσ : σ z = c * z) (hz : E⟮z⟯ = ⊤) :
    σ (z * algebraMap E F a) = c * (z * algebraMap E F a) ∧ E⟮z * algebraMap E F a⟯ = ⊤ := by
  refine ⟨by rw [map_mul, AlgEquiv.commutes, hσ, mul_assoc], ?_⟩
  rw [eq_top_iff, ← hz, adjoin_simple_le_iff]
  have h1 : z * algebraMap E F a * algebraMap E F a⁻¹ = z := by
    rw [mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, mul_one]
  have h2 := mul_mem (mem_adjoin_simple_self E (z * algebraMap E F a))
    (IntermediateField.algebraMap_mem E⟮z * algebraMap E F a⟯ a⁻¹)
  rwa [h1] at h2

theorem exists_element_with_small_valuation_power (hC : dual_valuation_prime_power_structure) (s : ultrametric_data) {r : ℝ≥0} (hr : r < 1) (g : ℕ) :
    ∃ c : dual_algebraic_closure_Q, c ≠ 0 ∧ s.v c < 1 ∧ r < s.v c ^ g := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · obtain ⟨c, h0, h1⟩ := (hC s).2.2.1 0 zero_lt_one
    exact ⟨c, (Valuation.ne_zero_iff _).1 h0.ne', h1, by simpa using hr⟩
  · obtain ⟨c, h0, h1⟩ := (hC s).2.2.1 (r ^ ((g : ℝ)⁻¹)) (NNReal.rpow_lt_one hr (by positivity))
    refine ⟨c, (Valuation.ne_zero_iff _).1 (lt_of_le_of_lt zero_le h0).ne', h1, ?_⟩
    calc r = (r ^ ((g : ℝ)⁻¹)) ^ g := (NNReal.rpow_inv_natCast_pow r hg.ne').symm
      _ < s.v c ^ g := pow_lt_pow_left₀ h0 zero_le hg.ne'

theorem dual_lift_long_implication (hK : galois_automorphism_order) (hW : dual_lift_main_extension_dual_lift_valuations_3) (hN : dual_lift_approximation_step) (hE : valuation_binomial_bounds) :
    dual_long_implication_to_lift := by
  unfold dual_long_implication_to_lift Lift dual_universal_property_pair
  intro hB hM hV hC hP hF hX hS hD h_intro_var_50 h_tau_3 E F _ _ _ _ _ _ s l g φ x σ t hl total_coeff_degree hσ ht
  haveI : FiniteDimensional E F := Module.finite_of_finrank_pos (total_coeff_degree ▸ hl.pos)
  obtain ⟨v, t₀, hn, h_norm_sq_nonneg⟩ : ∃ (v : Valuation E ℝ≥0) (t₀ : ℝ≥0), dual_form_representable s v (eval_2 dual_algebraic_closure_Q φ x) t₀ ∧ t < t₀ := by
    simp only [dual_supremum_level, lt_iSup_iff] at ht
    obtain ⟨v, t₀, hn, h⟩ := ht
    exact ⟨v, t₀, hn, ENNReal.coe_lt_coe.1 h⟩
  obtain ⟨T, ψ, hT, hω, hψ⟩ := ((hX E s v g).2 _ _ hn).1
  have boolean_component_weight := hT.place
  have ht₀ : 0 < t₀ := lt_of_le_of_lt zero_le h_norm_sq_nonneg
  obtain ⟨ζ, z₀, hζ, hz₀, term_tmflkm, ⟨f₀, hf₀⟩, h_total_coeff_2⟩ := hK E F l σ hl total_coeff_degree hσ
  have f0_ne_zero : f₀ ≠ 0 := by
    rintro rfl
    exact hz₀ ((pow_eq_zero_iff hl.ne_zero).1 (by rw [← hf₀, map_zero]))
  obtain ⟨k, transition_matrix_existence, hf1⟩ := normalize_valuation_by_power boolean_component_weight f0_ne_zero hl.pos
  obtain ⟨h_sigma_cond, hgen⟩ := sigma_scaling_generator_preservation (σ := σ) (inv_ne_zero ((map_ne_zero (algebraMap dual_algebraic_closure_Q E)).2 transition_matrix_existence)) term_tmflkm h_total_coeff_2
  set z := z₀ * algebraMap E F (algebraMap dual_algebraic_closure_Q E k)⁻¹ with z_def
  set f := f₀ * (algebraMap dual_algebraic_closure_Q E k ^ l)⁻¹ with hf_def
  have hzf : z ^ l = algebraMap E F f := by
    rw [z_def, hf_def, mul_pow, ← hf₀, ← map_pow, ← map_mul, inv_pow]
  by_cases ring_equiv_mul_div_identity : l = s.p
  swap
  ·
    have l_ne_one : s.v l = 1 := ((hC s).2.2.2 l ζ hl hζ).2 ring_equiv_mul_div_identity
    have het : ∀ w : Valuation F ℝ≥0, w.comap (algebraMap E F) = v → dual_integral_valuation_separable_condition E w z := by
      intro w hw
      have hwz : w z = 1 := by
        have h : w z ^ l = 1 := by rw [← map_pow, hzf, valuation_comap_algebra_map_eq hw, hf1]
        exact (pow_eq_one_iff_of_nonneg zero_le hl.ne_zero).1 h
      have hwl : w (l : F) = 1 := by
        rw [← map_natCast (algebraMap dual_algebraic_closure_Q F), valuation_comap_preserves_v boolean_component_weight hw, l_ne_one]
      refine separable_element_valuation_property (monic_X_pow_sub_C f hl.ne_zero) (by rw [natDegree_X_pow_sub_C, total_coeff_degree])
        (total_coeff_degree ▸ hl.pos) hgen (by simp [hzf]) (fun i => ?_) ?_
      · rw [valuation_comap_algebra_map_eq hw, coeff_sub, coeff_X_pow, coeff_C]
        refine (v.map_sub _ _).trans (max_le ?_ ?_) <;> split_ifs <;> simp [hf1]
      · simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero, map_mul, aeval_C, map_pow,
          aeval_X, map_natCast, hwl, hwz, one_pow, mul_one]
    obtain ⟨w, hw⟩ := existence_valuation_extension_with_property hM hV hP hF boolean_component_weight hT.frame hω het
    refine ⟨w, v ψ, 1, hw, ?_, ?_, Or.inl rfl⟩
    · rw [one_pow, mul_one, hψ]; exact h_norm_sq_nonneg.le
    · rw [one_pow]; exact valuation_of_nat_le_one_dual_lift_valuations s.v l
  ·
    subst ring_equiv_mul_div_identity
    set e := s.v (ζ - 1)
    have hep : e ^ (s.p - 1) = s.v s.p := ((hC s).2.2.2 s.p ζ hl hζ).1
    have h_val_lt_one_11 : s.v s.p < 1 := s.lt
    have he0 : 0 < e := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 (sub_ne_zero.2 (hζ.ne_one hl.one_lt)))
    have h_pow_pos_3 : 0 < e ^ (s.p - 1) := pow_pos he0 _
    have he1 : e < 1 := by
      by_contra h
      exact absurd h_val_lt_one_11 (not_lt.2 (hep ▸ one_le_pow₀ (not_lt.1 h)))
    have hpp : e ^ s.p = e ^ (s.p - 1) * e := by rw [← pow_succ, Nat.sub_add_cancel hl.one_lt.le]
    obtain ⟨c, hc0, hc1, hcg⟩ := exists_element_with_small_valuation_power hC s ((div_lt_one ht₀).2 h_norm_sq_nonneg) g
    have hcpos : 0 < s.v c := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hc0)
    set R := min (e ^ s.p / s.v c) (e ^ (s.p - 1))
    have hR : e ^ s.p < R := lt_min ((lt_div_iff₀ hcpos).2 (mul_lt_of_lt_one_right (pow_pos he0 _) hc1))
      (by rw [hpp]; exact mul_lt_of_lt_one_right h_pow_pos_3 he1)
    have hR1 : R < 1 := lt_of_le_of_lt (min_le_right _ _) (hep ▸ h_val_lt_one_11)
    have h_transform_set_2 : R * s.v c ≤ e ^ s.p := (le_div_iff₀ hcpos).1 (min_le_left _ _)
    obtain ⟨h, norm_le_one_2, p_j_eq_two_false⟩ := hD E s v g T f ζ R boolean_component_weight hT.coordinate_field_transcendental_separable hf1 hζ hR
    have height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0 := by rintro rfl; simp at norm_le_one_2
    obtain ⟨sigma_scaling_gen, gen_preservation⟩ := sigma_scaling_generator_preservation (σ := σ) (inv_ne_zero height_bound_with_discriminant_height_and_lattice_definitions) h_sigma_cond hgen
    have hz₂ : (z * algebraMap E F h⁻¹) ^ s.p = algebraMap E F (f / h ^ s.p) := by
      rw [mul_pow, hzf, ← map_pow, ← map_mul, inv_pow, div_eq_mul_inv]
    have h_v_div_pow : v (f / h ^ s.p) = 1 := by rw [map_div₀, map_pow, hf1, norm_le_one_2, one_pow, div_one]
    rcases p_j_eq_two_false with h_approx_bound_6 | ⟨c', u, h1, h2, hu, hfu, hnp⟩
    ·
      have psi_zero_eq : ψ ≠ 0 := by
        rintro rfl
        rw [map_zero] at hψ
        exact (not_lt_zero' (hψ ▸ h_norm_sq_nonneg))
      obtain ⟨v', T', k', hv', hT', h_omega_ge_half, hψ', hk', box_extension_bound⟩ :=
        hN hB hC hS E s v g T ψ (f / h ^ s.p) c R hT psi_zero_eq h_approx_bound_6 hR1 hc0 hc1
      obtain ⟨-, h_scaling_2⟩ := sigma_scaling_generator_preservation (σ := σ)
        (inv_ne_zero ((map_ne_zero (algebraMap dual_algebraic_closure_Q E)).2 hk')) sigma_scaling_gen gen_preservation
      have h_z_power_eq : (z * algebraMap E F h⁻¹ * algebraMap E F (algebraMap dual_algebraic_closure_Q E k')⁻¹) ^ s.p =
          algebraMap E F (f / h ^ s.p / algebraMap dual_algebraic_closure_Q E k' ^ s.p) := by
        rw [mul_pow, hz₂, ← map_pow, ← map_mul, inv_pow, ← div_eq_mul_inv]
      have het : ∀ w : Valuation F ℝ≥0, w.comap (algebraMap E F) = v' →
          dual_integral_valuation_separable_condition E w ((z * algebraMap E F h⁻¹ * algebraMap E F (algebraMap dual_algebraic_closure_Q E k')⁻¹ - 1) /
            algebraMap dual_algebraic_closure_Q F (ζ - 1)) := by
        intro w hw
        refine hE hC E F s w ζ _ _ total_coeff_degree (valuation_comap_preserves_v hv' hw) hζ h_scaling_2 h_z_power_eq ?_
        rw [← map_one (algebraMap E F), ← map_sub, valuation_comap_algebra_map_eq hw]
        exact box_extension_bound.trans h_transform_set_2
      obtain ⟨w, hw⟩ := existence_valuation_extension_with_property hM hV hP hF hv' hT' (hω.trans h_omega_ge_half) het
      refine ⟨w, _, 1, hw, ?_, ?_, Or.inl rfl⟩
      · rw [one_pow, mul_one, map_mul, map_pow, hv'.const, hψ', hψ]
        have := (div_lt_iff₀ ht₀).1 hcg
        rw [mul_comm]; exact this.le
      · rw [one_pow]; exact h_val_lt_one_11.le
    ·
      obtain ⟨w, hw, h_sigma_prop_3⟩ := hW hB hM hC hV hX h_intro_var_50 h_tau_3 E F s g v T x φ ψ (f / h ^ s.p) u σ _ ζ c' total_coeff_degree hT hω hζ
        h1 h2 hu hnp h_v_div_pow hfu hz₂ sigma_scaling_gen
      have h_ratio_bound_5 : 0 < s.v c' := lt_of_le_of_lt zero_le h1
      refine ⟨w, _, e / s.v c', hw, ?_, ?_, Or.inr ⟨(div_lt_one h_ratio_bound_5).2 h1, fun y => ?_⟩⟩
      · rw [hψ]; exact mul_le_mul_of_nonneg_right h_norm_sq_nonneg.le zero_le
      · rw [← hep]
        exact pow_le_pow_left₀ zero_le ((le_div_iff₀ h_ratio_bound_5).2 (mul_le_of_le_one_right zero_le h2)) _
      · rw [div_mul_eq_mul_div, le_div_iff₀ h_ratio_bound_5]
        exact h_sigma_prop_3 y

end Lift

public theorem dual_long_implication_public : dual_long_implication_to_lift :=
  Lift.dual_lift_long_implication Lift.galois_auto_order_proof Lift.dual_lift_main_extension_dual_lift_valuations_2 Lift.dual_lift_main Lift.lift_main_theorem

end bounded_height_framework.gaussian_theta_transformations.Dual
