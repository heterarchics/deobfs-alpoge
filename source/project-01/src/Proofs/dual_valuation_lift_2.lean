module
public import Proofs.dual_lift_valuations

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.Dual.Lift
open Module
open scoped NNReal

private theorem identity_matrix_update_row_det {F : Type} [Field F] {g : ℕ} (i : Fin g) (r : Fin g → F) :
    ((1 : Matrix (Fin g) (Fin g) F).updateRow i r).det = r i := by
  have h := Matrix.det_updateRow_sum (1 : Matrix (Fin g) (Fin g) F) i r
  rw [Matrix.det_one, smul_eq_mul, mul_one] at h
  rw [← h]
  congr 2
  ext j
  simp [Matrix.one_apply, Finset.sum_apply]

private theorem determinant_negation {L F : Type} [Field L] [Field F] [Algebra L F] {g : ℕ} (φ : F) (x : Fin g → F) :
    eval_2 L (-φ) x = -eval_2 L φ x := by
  simp [eval_2, neg_smul]

private theorem row_substitution (hB : dual_kaehler_jacobian_transcendence) {L F : Type} [Field L] [Field F] [Algebra L F] [CharZero L] {g : ℕ}
    (T T' : Fin g → F) (i : Fin g) (r : Fin g → F) (ψ : F) (hk : ∀ k, k ≠ i → T k = T' k)
    (hi : KaehlerDifferential.D L F (T i) = ∑ j, r j • KaehlerDifferential.D L F (T' j)) :
    eval_2 L ψ T = eval_2 L (ψ * r i) T' := by
  have h := (hB L F g T').1 ψ T ((1 : Matrix (Fin g) (Fin g) F).updateRow i r) ?_
  · rwa [identity_matrix_update_row_det] at h
  intro k
  by_cases h : k = i
  · subst h
    simpa [Matrix.updateRow_self] using hi
  · rw [Matrix.updateRow_ne h, hk k h]
    simp [Matrix.one_apply, ite_smul]

public theorem dual_lift_main_extension_dual_lift_valuations_2 : dual_lift_main_extension_dual_lift_valuations_3 := by
  intro hB hM hC hV h_module_ext hP hW E F _ _ _ _ _ _ s g v T x φ ψ f u σ z ζ c hp hT group_convolution_form hζ hc hc1 hu hres hf hfu hz hσ
  classical
  have hp0 : s.p ≠ 0 := s.prime.ne_zero
  haveI : FiniteDimensional E F := Module.finite_of_finrank_pos (by rw [hp]; exact s.prime.pos)
  obtain ⟨w, hw⟩ := hV E F v
  have hcomap : w.comap (algebraMap E F) = v := by
    ext y
    rw [Valuation.comap_apply, hw]
  obtain ⟨i, hi⟩ := hP E s v g T u hT hu hres
  set T' := Function.update T i u with h_t_prime_def
  have hwc : ∀ a : dual_algebraic_closure_Q, w (algebraMap dual_algebraic_closure_Q F a) = s.v a := by
    intro a
    rw [IsScalarTower.algebraMap_apply dual_algebraic_closure_Q E F, hw]
    exact hT.place.const a
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  have hwz : w z = 1 := by
    have h1 : w z ^ s.p = 1 := by rw [← map_pow, hz, hw, hf]
    exact (pow_eq_one_iff_of_nonneg zero_le hp0).1 h1
  set main_construction_polynomial_degree_height_tower := algebraMap dual_algebraic_closure_Q F c
  have h_z_pow_eq : z ^ s.p = 1 + main_construction_polynomial_degree_height_tower ^ s.p * algebraMap E F (T' i) := by
    rw [h_t_prime_def, Function.update_self, hz, hfu]
    simp [main_construction_polynomial_degree_height_tower, IsScalarTower.algebraMap_apply dual_algebraic_closure_Q E F]
  obtain ⟨intertwining_structured_decomposition_partition_3, hfr, decomp_partition⟩ := hW E F s w g T' i z ζ c σ hp (by rw [hcomap]; exact hT.place)
    (by rw [hcomap]; exact hi) (fun t => by rw [hw]; simpa [T'] using hres t) hζ hc hc1 hwz h_z_pow_eq hσ
  obtain ⟨a, ha, algebra_map_prod⟩ := hi.span (T i) (hT.frame.mem i)
  have hE : eval_2 dual_algebraic_closure_Q ψ T = eval_2 dual_algebraic_closure_Q (ψ * a i) T' :=
    row_substitution hB T T' i a ψ (fun k hk => (Function.update_of_ne hk u T).symm) algebra_map_prod
  have hnorm : dual_form_representable s v (eval_2 dual_algebraic_closure_Q ψ T) (v ψ) := ⟨hT.place, T, ψ, hT.frame, rfl, rfl⟩
  have hle : v ψ ≤ v (ψ * a i) := ((h_module_ext E s v g).2 _ _ hnorm).2 T' (ψ * a i) hi.mem hE
  have hva : v (ψ * a i) = v ψ :=
    le_antisymm (by rw [map_mul]; exact mul_le_of_le_one_right zero_le (ha i)) hle
  have hF : eval_2 dual_algebraic_closure_Q (algebraMap E F φ) (algebraMap E F ∘ x) =
      eval_2 dual_algebraic_closure_Q (algebraMap E F (ψ * a i)) (algebraMap E F ∘ T') := by
    have h0 : ∑ j : Fin 2, eval_2 dual_algebraic_closure_Q (![φ, -(ψ * a i)] j) (![x, T'] j) = 0 := by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      rw [determinant_negation, group_convolution_form, hE, add_neg_cancel]
    have h1 := (hM dual_algebraic_closure_Q E dual_algebraic_closure_Q F (RingHom.id dual_algebraic_closure_Q) (algebraMap E F) g 2 _ _
      (by rw [RingHom.comp_id, ← IsScalarTower.algebraMap_eq])).1 h0
    rw [Fin.sum_univ_two] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_neg] at h1
    rw [determinant_negation] at h1
    exact add_neg_eq_zero.1 h1
  set y := (z - 1) / main_construction_polynomial_degree_height_tower with h_y_def_2
  have h_poly_ne_zero : main_construction_polynomial_degree_height_tower ≠ 0 := by simp [main_construction_polynomial_degree_height_tower, hc0]
  have hzy : main_construction_polynomial_degree_height_tower * y = z - 1 := by
    rw [h_y_def_2]
    field_simp
  set D := KaehlerDifferential.D dual_algebraic_closure_Q F
  have d_maps_zero : D main_construction_polynomial_degree_height_tower = 0 := Derivation.map_algebraMap _ _
  have hDz : D z = main_construction_polynomial_degree_height_tower • D y := by
    have : z = 1 + main_construction_polynomial_degree_height_tower * y := by rw [hzy]; ring
    conv_lhs => rw [this]
    rw [map_add, Derivation.map_one_eq_zero, zero_add, Derivation.leibniz, d_maps_zero, smul_zero, add_zero]
  have hu' : main_construction_polynomial_degree_height_tower ^ s.p * algebraMap E F u = z ^ s.p - 1 := by
    rw [hz, hfu]
    simp [main_construction_polynomial_degree_height_tower, IsScalarTower.algebraMap_apply dual_algebraic_closure_Q E F]
  set m : F := (main_construction_polynomial_degree_height_tower ^ s.p)⁻¹ * ((s.p : F) * z ^ (s.p - 1) * main_construction_polynomial_degree_height_tower) with h_m_def
  have h_dual_deriv_2 : D (algebraMap E F u) = m • D y := by
    have h1 := congrArg D hu'
    rw [Derivation.leibniz, Derivation.leibniz_pow, d_maps_zero] at h1
    simp only [smul_zero, add_zero] at h1
    rw [map_sub, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz_pow, hDz, ← Nat.cast_smul_eq_nsmul F,
      smul_smul, smul_smul] at h1
    rw [h_m_def, ← smul_smul, ← h1, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ h_poly_ne_zero), one_smul]
  set T'' := Function.update (algebraMap E F ∘ T') i y with h_update_def
  have zmod_two_2 : eval_2 dual_algebraic_closure_Q (algebraMap E F (ψ * a i)) (algebraMap E F ∘ T') =
      eval_2 dual_algebraic_closure_Q (algebraMap E F (ψ * a i) * (Pi.single i m : Fin g → F) i) T'' := by
    refine row_substitution hB (algebraMap E F ∘ T') T'' i (Pi.single i m : Fin g → F) _
      (fun k hk => (Function.update_of_ne hk _ _).symm) ?_
    simp only [Function.comp_apply, T', T'', Function.update_self, Pi.single_apply, ite_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact h_dual_deriv_2
  have hwp : w (s.p : F) = s.v (s.p : dual_algebraic_closure_Q) := by rw [← map_natCast (algebraMap dual_algebraic_closure_Q F), hwc]
  have h_wm_formula : w m = (s.v (ζ - 1) / s.v c) ^ (s.p - 1) := by
    have h_s_c_ne_zero : s.v c ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hc)
    rw [h_m_def, map_mul, map_inv₀, map_pow, map_mul, map_mul, map_pow, hwz, one_pow, mul_one, hwp, hwc,
      ← ((hC s).2.2.2 s.p ζ s.prime hζ).1]
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hp0
    rw [hk, Nat.succ_sub_one, div_pow, pow_succ]
    field_simp
  refine ⟨w, ⟨intertwining_structured_decomposition_partition_3, T'', _, hfr, hF.trans zmod_two_2, ?_⟩, decomp_partition⟩
  rw [Pi.single_eq_same, map_mul, hw, hva, h_wm_formula]

end bounded_height_framework_2.gaussian_theta_transformations.Dual.Lift
