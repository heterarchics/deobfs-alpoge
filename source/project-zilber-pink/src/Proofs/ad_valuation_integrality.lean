import Mathlib
import Proofs.galois_subgroup_conditions

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integrality_spectral
open Matrix NumberField Module
open L (parabolic_automorphism_structure)
open frobenius_lift_framework (rule_entry map_int_to_rat is_clearable_by_scaling OpSubgroupStructure matrix_reduction_relation)
open E (vector_field_and_frame_conditions valuation_det_bounds theta_linear_map transfer_relation_at_N arc_relation_property)
open lie_adjugation_intertwining hiding transcendental_witness field_data weight_data_structure_analytic_structural_axioms
open weight_decomposition_proximity (Val lifting_condition_integrality_embedding_bounded transcendental_witness theta_function_properties_trace_identities_and_valuation_bounds analytic_path_structure weight_space_structure)

lemma approximation_by_kernel_element_valuation_integrality_spectral {l : ℕ} [Fact l.Prime] {n : ℕ} (Φ : (Fin n → ℚ_[l]) →ₗ[ℚ_[l]] (Fin n → ℚ_[l]))
    (W : Submodule ℚ_[l] (Fin n → ℚ_[l])) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ W, ∃ v ∈ W ⊓ LinearMap.ker Φ, ‖a - v‖ ≤ C * ‖Φ a‖ := by
  obtain ⟨V', hV'⟩ := Submodule.exists_isCompl (W ⊓ LinearMap.ker Φ)
  let f := Φ.domRestrict (V' ⊓ W)
  have hf : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro u hu
    have hu0 : (u : Fin n → ℚ_[l]) ∈ (W ⊓ LinearMap.ker Φ) ⊓ V' :=
      ⟨⟨u.2.2, by simpa [f] using hu⟩, u.2.1⟩
    rw [hV'.inf_eq_bot, Submodule.mem_bot] at hu0
    exact Subtype.ext hu0
  obtain ⟨K, -, hK⟩ := f.exists_antilipschitzWith hf
  refine ⟨K, K.2, fun a ha => ?_⟩
  have hs : a ∈ (W ⊓ LinearMap.ker Φ) ⊔ V' := by rw [hV'.sup_eq_top]; trivial
  obtain ⟨v, boolean_component_weight, v', hv', rfl⟩ := Submodule.mem_sup.mp hs
  refine ⟨v, boolean_component_weight, ?_⟩
  have v_not_in_span : v' ∈ W := by
    have := W.sub_mem ha boolean_component_weight.1
    simpa using this
  have hb := ZeroHomClass.bound_of_antilipschitz f hK ⟨v', hv', v_not_in_span⟩
  have orthogonality_sum_2 : Φ v = 0 := boolean_component_weight.2
  have hfe : f ⟨v', hv', v_not_in_span⟩ = Φ (v + v') := by simp [f, orthogonality_sum_2]
  rw [hfe] at hb
  simpa using hb

lemma matrix_vector_norm_bound_valuation_integrality_spectral {l : ℕ} [Fact l.Prime] {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ_[l]) (x : Fin n → ℚ_[l])
    (c : ℝ) (hc : 0 ≤ c) (hM : ∀ i j, ‖M i j‖ ≤ c) : ‖M *ᵥ x‖ ≤ n * c * ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  simp only [Matrix.mulVec, dotProduct]
  calc ‖∑ j, M i j * x j‖ ≤ ∑ j, ‖M i j * x j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin n, c * ‖x‖ := Finset.sum_le_sum fun j _ => by
        rw [norm_mul]; exact mul_le_mul (hM i j) (norm_le_pi_norm x j) (norm_nonneg _) hc
    _ = n * c * ‖x‖ := by simp [Finset.sum_const]; ring

lemma ad_entrywise_formula_valuation_integrality_spectral {R : Type} [CommRing R] {n : ℕ} (L : structure_alt_jac n) (x : Fin n → R) (k j : Fin n) :
    ad L R x k j = ∑ i, x i * (L.c i k j : R) := by
  simp [ad, Matrix.sum_apply]

lemma ad_subtractive_valuation_integrality_spectral {R : Type} [CommRing R] {n : ℕ} (L : structure_alt_jac n) (x y : Fin n → R) :
    ad L R (x - y) = ad L R x - ad L R y := by
  ext k j
  simp only [ad_entrywise_formula_valuation_integrality_spectral, Matrix.sub_apply, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma ad_vector_norm_bound {l : ℕ} [Fact l.Prime] {n : ℕ} (L : structure_alt_jac n) (x y : Fin n → ℚ_[l]) :
    ‖ad L ℚ_[l] x *ᵥ y‖ ≤ n * (n * ‖x‖) * ‖y‖ := by
  apply matrix_vector_norm_bound_valuation_integrality_spectral _ _ _ (by positivity)
  intro k j
  rw [ad_entrywise_formula_valuation_integrality_spectral]
  calc ‖∑ i, x i * (L.c i k j : ℚ_[l])‖ ≤ ∑ i, ‖x i * (L.c i k j : ℚ_[l])‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, ‖x‖ := Finset.sum_le_sum fun i _ => by
        rw [norm_mul]
        calc ‖x i‖ * ‖(L.c i k j : ℚ_[l])‖ ≤ ‖x‖ * 1 :=
              mul_le_mul (norm_le_pi_norm x i) (Padic.norm_int_le_one _) (norm_nonneg _) (norm_nonneg _)
          _ = ‖x‖ := mul_one _
    _ = n * ‖x‖ := by simp [Finset.sum_const]

lemma ad_int_to_padic_compatibility {l : ℕ} [Fact l.Prime] {n : ℕ} (L : structure_alt_jac n) (x y : Fin n → ℤ) (k : Fin n) :
    (((ad L ℤ x *ᵥ y) k : ℤ) : ℚ_[l]) = (ad L ℚ_[l] (fun i => (x i : ℚ_[l])) *ᵥ (fun i => (y i : ℚ_[l]))) k := by
  simp [Matrix.mulVec, dotProduct, ad_entrywise_formula_valuation_integrality_spectral]


lemma matrix_map_cast_entrywise {l : ℕ} [Fact l.Prime] {n : ℕ} (A : sq_matrix n ℤ) (i j : Fin n) :
    (E.theta_linear_map (frobenius_lift_framework.map_int_to_rat A) : sq_matrix n ℚ_[l]) i j = (A i j : ℚ_[l]) := by
  simp [E.theta_linear_map, frobenius_lift_framework.map_int_to_rat]


theorem approximation_implies_congruence_condition (D : data_bundle_almost_complex_lattice_automorphic) (l : ℕ) [Fact l.Prime] (g : sq_matrix D.n ℚ_[l]) (γ : ℕ → sq_matrix D.n ℤ) (t : vec_2 D.n ℤ)
    (hg : ∀ j : ℕ, ∀ i k, ‖(g - (γ (l ^ j)).map (Int.cast : ℤ → ℚ_[l])) i k‖ ≤ ‖(l : ℚ_[l])‖ ^ j)
    (hV : ∀ a b : Fin D.n → ℚ_[l], g *ᵥ a = a → g *ᵥ b = b →
      ad D.L ℚ_[l] (fun i => (t i : ℚ_[l])) *ᵥ a = 0 → ad D.L ℚ_[l] (fun i => (t i : ℚ_[l])) *ᵥ b = 0 →
      ad D.L ℚ_[l] a *ᵥ b = 0) :
    uniform_diophantine_structural_data.structure_morphism l γ t := by
  classical
  let T := (ad D.L ℚ_[l] (fun i => (t i : ℚ_[l]))).mulVecLin
  let Φ := (g - 1).mulVecLin
  obtain ⟨C, valuation_compat_2, hC⟩ := approximation_by_kernel_element_valuation_integrality_spectral Φ (LinearMap.ker T)
  have hl : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have hν : ‖(l : ℚ_[l])‖ = (l : ℝ)⁻¹ := Padic.norm_p
  set ν := ‖(l : ℚ_[l])‖ with delta_ratio_def
  have h_nonneg_5 : 0 < ν := by rw [hν]; positivity
  have h_one_le_nu : ν < 1 := by rw [hν]; exact inv_lt_one_of_one_lt₀ hl
  set P : ℝ := C * ((D.n : ℝ) + 1) with h_p_def_2
  have hP : 0 ≤ P := by positivity
  set K : ℝ := (D.n : ℝ) * D.n * P * (2 + P) with h_k_def_2
  have hK : 0 ≤ K := by positivity
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (K + 1) by positivity) h_one_le_nu
  have term_zufvih : K * ν ^ m ≤ 1 := by
    have h1 : ν ^ m * (K + 1) < 1 := by rwa [lt_div_iff₀ (by positivity)] at hm
    nlinarith [pow_pos h_nonneg_5 m]
  refine ⟨m, fun a b j hypotheses_imply_all_satisfying product_valuation_bound_relation_valuation_construction hfix => ?_⟩
  have hint : ∀ x : Fin D.n → ℤ, ‖(fun i => (x i : ℚ_[l]))‖ ≤ 1 := fun x =>
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => Padic.norm_int_le_one _
  have existence_of_differentiable_determinant_function : ∀ x : Fin D.n → ℤ, ad D.L ℤ t *ᵥ x = 0 → (fun i => (x i : ℚ_[l])) ∈ LinearMap.ker T := by
    intro x hx
    rw [LinearMap.mem_ker]
    funext k
    simp only [T, Matrix.mulVecLin_apply]
    rw [← ad_int_to_padic_compatibility, hx]
    simp
  have hdvd : ∀ (z : ℤ) (k : ℕ), (l : ℤ) ^ k ∣ z → ‖(z : ℚ_[l])‖ ≤ ν ^ k := by
    intro z k hz
    have := (Padic.norm_int_le_pow_iff_dvd z k).2 (by exact_mod_cast hz)
    rw [hν, inv_pow]
    rwa [_root_.zpow_neg, zpow_natCast] at this
  have hΦ : ∀ x : Fin D.n → ℤ, (∀ i, (l : ℤ) ^ (j + m) ∣ (γ (l ^ (j + m)) *ᵥ x - x) i) →
      ‖Φ (fun i => (x i : ℚ_[l]))‖ ≤ (D.n + 1) * ν ^ (j + m) := by
    intro x hx
    set X : Fin D.n → ℚ_[l] := fun i => (x i : ℚ_[l]) with hX
    set G : sq_matrix D.n ℚ_[l] := (γ (l ^ (j + m))).map (Int.cast : ℤ → ℚ_[l]) with hG
    have hsplit : Φ X = (g - G) *ᵥ X + (G *ᵥ X - X) := by
      simp only [Φ, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec]
      abel
    have h1 : ‖(g - G) *ᵥ X‖ ≤ D.n * ν ^ (j + m) * 1 :=
      (matrix_vector_norm_bound_valuation_integrality_spectral _ _ _ (by positivity) (hg (j + m))).trans
        (mul_le_mul_of_nonneg_left (hint x) (by positivity))
    have h2 : ‖G *ᵥ X - X‖ ≤ ν ^ (j + m) := by
      apply (pi_norm_le_iff_of_nonneg (by positivity)).2
      intro i
      have : (G *ᵥ X - X) i = (((γ (l ^ (j + m)) *ᵥ x - x) i : ℤ) : ℚ_[l]) := by
        simp [G, X, Matrix.mulVec, dotProduct]
      rw [this]
      exact hdvd _ _ (hx i)
    rw [hsplit]
    calc _ ≤ ‖(g - G) *ᵥ X‖ + ‖G *ᵥ X - X‖ := norm_add_le _ _
      _ ≤ D.n * ν ^ (j + m) * 1 + ν ^ (j + m) := add_le_add h1 h2
      _ = (D.n + 1) * ν ^ (j + m) := by ring
  have bilinear_form_add_left_pointwise_product_bilinear_shift : ∀ i, (l : ℤ) ^ (j + m) ∣ (γ (l ^ (j + m)) *ᵥ a - a) i := fun i => (hfix i).1
  have hfb : ∀ i, (l : ℤ) ^ (j + m) ∣ (γ (l ^ (j + m)) *ᵥ b - b) i := fun i => (hfix i).2
  set A : Fin D.n → ℚ_[l] := fun i => (a i : ℚ_[l]) with hA
  set B : Fin D.n → ℚ_[l] := fun i => (b i : ℚ_[l]) with hB
  obtain ⟨v, boolean_component_weight, hAv⟩ := hC A (existence_of_differentiable_determinant_function a hypotheses_imply_all_satisfying)
  obtain ⟨w, hw, bdd_above_witness⟩ := hC B (existence_of_differentiable_determinant_function b product_valuation_bound_relation_valuation_construction)
  have h_stabilizer_fixed_pt_10 : ∀ u ∈ LinearMap.ker T ⊓ LinearMap.ker Φ, g *ᵥ u = u := by
    intro u hu
    have h : u ∈ LinearMap.ker Φ := (Submodule.mem_inf.mp hu).2
    rw [LinearMap.mem_ker] at h
    simp only [Φ, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h
    exact h
  have w_matrix_bound : ∀ u ∈ LinearMap.ker T ⊓ LinearMap.ker Φ, ad D.L ℚ_[l] (fun i => (t i : ℚ_[l])) *ᵥ u = 0 := by
    intro u hu
    have h : u ∈ LinearMap.ker T := (Submodule.mem_inf.mp hu).1
    rw [LinearMap.mem_ker] at h
    simpa [T] using h
  have hvw := hV v w (h_stabilizer_fixed_pt_10 v boolean_component_weight) (h_stabilizer_fixed_pt_10 w hw) (w_matrix_bound v boolean_component_weight) (w_matrix_bound w hw)
  set δ := ν ^ (j + m) with hδ
  set e := P * δ with he
  have hδ1 : δ ≤ 1 := pow_le_one₀ h_nonneg_5.le h_one_le_nu.le
  have h_delta_nonneg_3 : 0 ≤ δ := by positivity
  have a_zero_eq_v_pow : ‖A - v‖ ≤ e := hAv.trans (by
    calc C * ‖Φ A‖ ≤ C * ((D.n + 1) * δ) := mul_le_mul_of_nonneg_left (hΦ a bilinear_form_add_left_pointwise_product_bilinear_shift) valuation_compat_2
      _ = e := by rw [he, h_p_def_2]; ring)
  have h_place_bound_4 : ‖B - w‖ ≤ e := bdd_above_witness.trans (by
    calc C * ‖Φ B‖ ≤ C * ((D.n + 1) * δ) := mul_le_mul_of_nonneg_left (hΦ b hfb) valuation_compat_2
      _ = e := by rw [he, h_p_def_2]; ring)
  have he0 : 0 ≤ e := by positivity
  have h_ramification_bound : e ≤ P := by rw [he]; exact mul_le_of_le_one_right hP hδ1
  have hA1 : ‖A‖ ≤ 1 := hint a
  have hB1 : ‖B‖ ≤ 1 := hint b
  have hv1 : ‖v‖ ≤ 1 + e := by
    calc ‖v‖ = ‖A - (A - v)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖A‖ + ‖A - v‖ := norm_sub_le _ _
      _ ≤ 1 + e := add_le_add hA1 a_zero_eq_v_pow
  have h_frobenius_defect_eq : ad D.L ℚ_[l] A *ᵥ B =
      ad D.L ℚ_[l] (A - v) *ᵥ B + ad D.L ℚ_[l] v *ᵥ (B - w) + ad D.L ℚ_[l] v *ᵥ w := by
    rw [ad_subtractive_valuation_integrality_spectral, Matrix.sub_mulVec, Matrix.mulVec_sub]
    abel
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ D.n := Nat.cast_nonneg _
  have hbound : ‖ad D.L ℚ_[l] A *ᵥ B‖ ≤ ν ^ j := by
    rw [h_frobenius_defect_eq, hvw, add_zero]
    have h1 : ‖ad D.L ℚ_[l] (A - v) *ᵥ B‖ ≤ D.n * (D.n * e) * 1 :=
      (ad_vector_norm_bound D.L (A - v) B).trans (by gcongr)
    have h2 : ‖ad D.L ℚ_[l] v *ᵥ (B - w)‖ ≤ D.n * (D.n * (1 + e)) * e :=
      (ad_vector_norm_bound D.L v (B - w)).trans (by gcongr)
    calc _ ≤ ‖ad D.L ℚ_[l] (A - v) *ᵥ B‖ + ‖ad D.L ℚ_[l] v *ᵥ (B - w)‖ := norm_add_le _ _
      _ ≤ D.n * (D.n * e) * 1 + D.n * (D.n * (1 + e)) * e := add_le_add h1 h2
      _ = D.n * D.n * e * (2 + e) := by ring
      _ ≤ D.n * D.n * e * (2 + P) := by gcongr
      _ = K * δ := by rw [h_k_def_2, he]; ring
      _ = (K * ν ^ m) * ν ^ j := by rw [hδ, pow_add]; ring
      _ ≤ 1 * ν ^ j := by gcongr
      _ = ν ^ j := one_mul _
  intro i
  have hc := ad_int_to_padic_compatibility (l := l) D.L a b i
  have hz : ‖(((ad D.L ℤ a *ᵥ b) i : ℤ) : ℚ_[l])‖ ≤ (l : ℝ) ^ (-(j : ℤ)) := by
    rw [hc, _root_.zpow_neg, zpow_natCast, ← inv_pow, ← hν]
    exact (norm_le_pi_norm _ i).trans hbound
  have := (Padic.norm_int_le_pow_iff_dvd _ j).1 hz
  exact_mod_cast this

lemma vector_map_cast_compatibility {l : ℕ} [Fact l.Prime] {n : ℕ} (a : Fin n → ℤ) :
    (option_elim_nat (cast_vec_int_to_rat a) : Fin n → ℚ_[l]) = fun i => (a i : ℚ_[l]) := by
  funext i; simp [option_elim_nat, cast_vec_int_to_rat]

lemma matrix_map_cast_to_padic {l : ℕ} [Fact l.Prime] {n : ℕ} (A : sq_matrix n ℤ) :
    (theta_linear_map (map_int_to_rat A) : sq_matrix n ℚ_[l]) = A.map (Int.cast : ℤ → ℚ_[l]) := by
  ext i j; simp [theta_linear_map, map_int_to_rat]

theorem adic_convergence_implies_target_property : adic_convergence_implies_property := by
  intro D l _ g γ t hg hV
  refine approximation_implies_congruence_condition D l g γ t (fun j i k => ?_) (fun a b ha hb hypotheses_imply_all_satisfying product_valuation_bound_relation_valuation_construction => ?_)
  · have h := hg j i k
    rwa [matrix_map_cast_to_padic] at h
  · have e := vector_map_cast_compatibility (l := l) t
    exact hV a b ha hb (by rw [e]; exact hypotheses_imply_all_satisfying) (by rw [e]; exact product_valuation_bound_relation_valuation_construction)
