module
public import Proofs.residue_field_derivations_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.Dual.residue_field_derivations
open Module
open scoped NNReal

variable {F : Type} [Field F]

theorem valuation_residue_well_defined_eq (v : Valuation F ℝ≥0) {x y : F} (hx : v x ≤ 1) (hy : v y ≤ 1) (h : x = y) :
    residue_map_dual_number_valuation v x hx = residue_map_dual_number_valuation v y hy := by
  subst h
  rfl

theorem extend_val_additive (v : Valuation F ℝ≥0) {x y : F} (hx : v x ≤ 1) (hy : v y ≤ 1) (h : v (x + y) ≤ 1) :
    residue_map_dual_number_valuation v (x + y) h = residue_map_dual_number_valuation v x hx + residue_map_dual_number_valuation v y hy := by
  rw [residue_map_dual_number_valuation, residue_map_dual_number_valuation, residue_map_dual_number_valuation, ← map_add]
  rfl

theorem valuation_residue_subtractive (v : Valuation F ℝ≥0) {x y : F} (hx : v x ≤ 1) (hy : v y ≤ 1) (h : v (x - y) ≤ 1) :
    residue_map_dual_number_valuation v (x - y) h = residue_map_dual_number_valuation v x hx - residue_map_dual_number_valuation v y hy := by
  rw [residue_map_dual_number_valuation, residue_map_dual_number_valuation, residue_map_dual_number_valuation, ← map_sub]
  rfl

theorem residue_mul_residue_subalgebra (v : Valuation F ℝ≥0) {x y : F} (hx : v x ≤ 1) (hy : v y ≤ 1) (h : v (x * y) ≤ 1) :
    residue_map_dual_number_valuation v (x * y) h = residue_map_dual_number_valuation v x hx * residue_map_dual_number_valuation v y hy := by
  rw [residue_map_dual_number_valuation, residue_map_dual_number_valuation, residue_map_dual_number_valuation, ← map_mul]
  rfl

theorem valuation_residue_one (v : Valuation F ℝ≥0) (h : v 1 ≤ 1) : residue_map_dual_number_valuation v 1 h = 1 :=
  map_one (IsLocalRing.residue v.valuationSubring)

theorem valuation_residue_zero (v : Valuation F ℝ≥0) (h : v 0 ≤ 1) : residue_map_dual_number_valuation v 0 h = 0 :=
  map_zero (IsLocalRing.residue v.valuationSubring)

theorem valuation_residue_surjective (v : Valuation F ℝ≥0) (y : short_element_data v) : ∃ x, ∃ hx : v x ≤ 1, residue_map_dual_number_valuation v x hx = y := by
  obtain ⟨⟨x, hx⟩, rfl⟩ := IsLocalRing.residue_surjective y
  exact ⟨x, hx, rfl⟩

theorem derivation_induces_residue_derivation (v : Valuation F ℝ≥0) {R : Type} [CommRing R] [Algebra R F] (δ : Derivation R F F)
    (hO : ∀ x, v x ≤ 1 → v (δ x) ≤ 1) (hM : ∀ x, v x < 1 → v (δ x) < 1) :
    ∃ δ' : Derivation ℤ (short_element_data v) (short_element_data v),
      ∀ x (hx : v x ≤ 1), δ' (residue_map_dual_number_valuation v x hx) = residue_map_dual_number_valuation v (δ x) (hO x hx) := by
  classical
  let lift : short_element_data v → F := fun y => (valuation_residue_surjective v y).choose
  have hlift : ∀ y, v (lift y) ≤ 1 := fun y => (valuation_residue_surjective v y).choose_spec.choose
  have hres : ∀ y, residue_map_dual_number_valuation v (lift y) (hlift y) = y := fun y => (valuation_residue_surjective v y).choose_spec.choose_spec
  let f : short_element_data v → short_element_data v := fun y => residue_map_dual_number_valuation v (δ (lift y)) (hO _ (hlift y))
  have key : ∀ x (hx : v x ≤ 1), f (residue_map_dual_number_valuation v x hx) = residue_map_dual_number_valuation v (δ x) (hO x hx) := by
    intro x hx
    have hd : v (lift (residue_map_dual_number_valuation v x hx) - x) ≤ 1 :=
      (Valuation.map_sub v _ _).trans (max_le (hlift _) hx)
    have h0 : v (lift (residue_map_dual_number_valuation v x hx) - x) < 1 := by
      rw [← valuation_trunc_eq_zero_iff_strict_lt v _ hd, valuation_residue_subtractive v (hlift _) hx, hres, sub_self]
    have hδ : v (δ (lift (residue_map_dual_number_valuation v x hx)) - δ x) ≤ 1 :=
      (Valuation.map_sub v _ _).trans (max_le (hO _ (hlift _)) (hO _ hx))
    have h1 : v (δ (lift (residue_map_dual_number_valuation v x hx)) - δ x) < 1 := by
      rw [← map_sub]
      exact hM _ h0
    rw [← sub_eq_zero, ← valuation_residue_subtractive v _ _ hδ, valuation_trunc_eq_zero_iff_strict_lt]
    exact h1
  have bound_add_diophantine_approximation_bounds_7 : ∀ a b, f (a + b) = f a + f b := by
    intro a b
    obtain ⟨x, hx, rfl⟩ := valuation_residue_surjective v a
    obtain ⟨y, hy, rfl⟩ := valuation_residue_surjective v b
    have hxy : v (x + y) ≤ 1 := (Valuation.map_add v _ _).trans (max_le hx hy)
    rw [← extend_val_additive v hx hy hxy, key, key, key, ← extend_val_additive v (hO x hx) (hO y hy)
      ((Valuation.map_add v _ _).trans (max_le (hO x hx) (hO y hy)))]
    exact valuation_residue_well_defined_eq v _ _ (map_add δ x y)
  refine ⟨Derivation.mk' (AddMonoidHom.mk' f bound_add_diophantine_approximation_bounds_7).toIntLinearMap fun a b => ?_, fun x hx => key x hx⟩
  obtain ⟨x, hx, rfl⟩ := valuation_residue_surjective v a
  obtain ⟨y, hy, rfl⟩ := valuation_residue_surjective v b
  have hxy : v (x * y) ≤ 1 := by rw [map_mul]; exact mul_le_one' hx hy
  have h1 : v (x * δ y) ≤ 1 := by rw [map_mul]; exact mul_le_one' hx (hO y hy)
  have h2 : v (y * δ x) ≤ 1 := by rw [map_mul]; exact mul_le_one' hy (hO x hx)
  have h3 : v (x * δ y + y * δ x) ≤ 1 := (Valuation.map_add v _ _).trans (max_le h1 h2)
  change f (residue_map_dual_number_valuation v x hx * residue_map_dual_number_valuation v y hy) =
    residue_map_dual_number_valuation v x hx * f (residue_map_dual_number_valuation v y hy) + residue_map_dual_number_valuation v y hy * f (residue_map_dual_number_valuation v x hx)
  rw [← residue_mul_residue_subalgebra v hx hy hxy, key, key, key, ← residue_mul_residue_subalgebra v hx (hO y hy) h1,
    ← residue_mul_residue_subalgebra v hy (hO x hx) h2, ← extend_val_additive v h1 h2 h3]
  refine valuation_residue_well_defined_eq v _ _ ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

variable [Algebra dual_algebraic_closure_Q F] {g : ℕ}

theorem derivation_strictly_decreases_on_maximal_ideal {s : ultrametric_data} {v : Valuation F ℝ≥0} (hP : dual_place_compatibility s v) (δ : Derivation dual_algebraic_closure_Q F F)
    (hO : ∀ x, v x ≤ 1 → v (δ x) ≤ 1) {x : F} (hx : v x < 1) : v (δ x) < 1 := by
  classical
  by_cases hx0 : x = 0
  · simp [hx0]
  obtain ⟨K, π, hS, -, pi_ne_zero_2, h_level_bound_2, complex_sign_to_zmod2⟩ := hP.level {x}
  obtain ⟨n, hn⟩ := complex_sign_to_zmod2 x (hS (by simp)) hx0
  have s_val_pos : 0 < s.v π := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 pi_ne_zero_2)
  have hn1 : 1 ≤ n := by
    by_contra h
    have h' : 1 ≤ s.v π ^ n := one_le_zpow_of_nonpos₀ s_val_pos h_level_bound_2.le (by omega)
    rw [← hn] at h'
    exact absurd hx (not_lt.2 h')
  have h_val_ne_zero : v (algebraMap dual_algebraic_closure_Q F π) = s.v π := hP.const π
  have h_pi_base_change : algebraMap dual_algebraic_closure_Q F π ≠ 0 := (map_ne_zero _).2 pi_ne_zero_2
  have hle : v (x / algebraMap dual_algebraic_closure_Q F π) ≤ 1 := by
    rw [map_div₀, h_val_ne_zero, hn, div_le_one₀ s_val_pos]
    calc s.v π ^ n ≤ s.v π ^ (1 : ℤ) := zpow_le_zpow_right_of_le_one₀ s_val_pos h_level_bound_2.le hn1
      _ = s.v π := zpow_one _
  have ex : algebraMap dual_algebraic_closure_Q F π * (x / algebraMap dual_algebraic_closure_Q F π) = x := by field_simp
  have e : δ x = algebraMap dual_algebraic_closure_Q F π * δ (x / algebraMap dual_algebraic_closure_Q F π) := by
    conv_lhs => rw [← ex]
    rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
  rw [e, map_mul, h_val_ne_zero]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (hO _ hle)) h_level_bound_2

public theorem dual_derivations_exist_on_residue_field_residue_field_derivations_3 : dual_derivations_exist_on_residue_field_residue_field_derivations_2 := by
  intro h_witness_70 F _ _ s v g T hT hP
  classical
  have h_alg_closure_result := h_witness_70 dual_algebraic_closure_Q F g T
  obtain ⟨D₀, hD⟩ := ((h_alg_closure_result.2.2 hT.basis).2.2)
  have hli : LinearIndependent F fun j => KaehlerDifferential.D dual_algebraic_closure_Q F (T j) := by
    by_contra h
    apply h_alg_closure_result.2.1.1 hT.basis.1
    simp only [eval_2, one_smul]
    exact AlternatingMap.map_linearDependent _ _ h
  have huniq : ∀ (f : F) (a : Fin g → F),
      KaehlerDifferential.D dual_algebraic_closure_Q F f = ∑ j, a j • KaehlerDifferential.D dual_algebraic_closure_Q F (T j) → ∀ j, D₀ j f = a j := by
    intro f a h j
    have h0 := Fintype.linearIndependent_iff.1 hli (fun k => D₀ k f - a k)
      (by simp only [sub_smul, Finset.sum_sub_distrib, ← hD, ← h, sub_self])
    exact sub_eq_zero.1 (h0 j)
  have hO : ∀ j x, v x ≤ 1 → v (D₀ j x) ≤ 1 := by
    intro j x hx
    obtain ⟨b, hb, hdx⟩ := hT.span x hx
    rw [huniq x b hdx j]
    exact hb j
  have hdesc := fun j => derivation_induces_residue_derivation v (D₀ j) (hO j) fun x hx => derivation_strictly_decreases_on_maximal_ideal hP (D₀ j) (hO j) hx
  refine ⟨fun j => (hdesc j).choose, fun i j => ?_, fun f hf a ha bilinear_form_action_on_basis j => ?_⟩
  · rw [(hdesc i).choose_spec]
    have hT' : KaehlerDifferential.D dual_algebraic_closure_Q F (T j) =
        ∑ k, (if k = j then (1 : F) else 0) • KaehlerDifferential.D dual_algebraic_closure_Q F (T k) := by
      simp
    have e := huniq (T j) _ hT' i
    split_ifs with hij
    · subst hij
      rw [valuation_residue_well_defined_eq v _ (by simp) (e.trans (if_pos rfl)), valuation_residue_one]
    · rw [valuation_residue_well_defined_eq v _ (by simp) (e.trans (if_neg hij)), valuation_residue_zero]
  · rw [(hdesc j).choose_spec]
    exact valuation_residue_well_defined_eq v _ _ (huniq f a bilinear_form_action_on_basis j)

end bounded_height_framework.gaussian_theta_transformations.Dual.residue_field_derivations
