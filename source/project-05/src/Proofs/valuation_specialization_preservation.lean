module
public import Proofs.differential_transcendence_construction
public import Proofs.projective_aeval_jacobian
public import Proofs.nonsingular_submatrix_spanning
public import Proofs.bounded_degree_poly_bounds
public import Proofs.mv_poly_coeff_linear_form
public import Proofs.iterate_domination_bound
public import Proofs.minkowski_weighted_bounds
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open NumberField Height Module MvPolynomial bounded_height_framework.V.algebraic_independence_bounding
open scoped Pointwise

namespace valuation_height_and_degree_bounds

theorem specialization_preserves_property_valuation_height_and_degree_bounds (S : number_field_setup) {ι' : Type} {σ : ι' → MvPolynomial (Fin (S.r + 1)) S.k}
    (hσ : aeval_scaling_coefficients σ) {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    {P₀ : S.G.pointed_stalk_hom K₀} {poly_family : Fin (S.r + 1) → K₀} (h₀ : P₀.compatibility_condition_extension_data_boundedness poly_family) (h_convolution : ∀ i, aeval poly_family (σ i) = 0)
    {p : S.G.pointed_stalk_hom S.E} (hp : P₀.structure_equivalence_under_substitution S.E p) : p.is_pull_family σ := by
  intro i
  obtain ⟨e, he⟩ := hσ i
  have is_unit_preserved_under_ring_map : (map (algebraMap S.k S.E) (σ i)).IsHomogeneous e := he.map _
  have hE : aeval_scaling_coefficients fun i => map (algebraMap S.k S.E) (σ i) := fun i =>
    ⟨(hσ i).choose, (hσ i).choose_spec.map _⟩
  have h1 : aeval P₀.1.rep (map (algebraMap S.k S.E) (σ i)) = 0 :=
    ((gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.membership_iff_range_subset hE h₀).2 fun j => by rw [aeval_map_algebraMap]; exact h_convolution j) i
  have h2 := hp _ e is_unit_preserved_under_ring_map h1
  rwa [aeval_map_algebraMap] at h2

section Val
variable {K F : Type} [Field K] [Field F] (zp : bounded_height_framework.V.pointed_stalk_hom K F)

theorem valuation_agrees_with_phi {a : K} (h : a ∈ zp.A) : zp.val a = zp.φ ⟨a, h⟩ := by
  simp [bounded_height_framework.V.pointed_stalk_hom.val, h]

theorem valuation_commutes_with_aeval_algebraic_independence_derivations_2 {σ : Type} (P : MvPolynomial σ ℤ) {u : σ → K} (hu : ∀ j, u j ∈ zp.A) :
    aeval u P ∈ zp.A ∧ zp.val (aeval u P) = aeval (fun j => zp.val (u j)) P := by
  let u' : σ → zp.A := fun j => ⟨u j, hu j⟩
  have h1 : aeval u P = zp.A.subtype (aeval u' P) := by
    have := MvPolynomial.comp_aeval_apply (f := u') zp.A.subtype.toIntAlgHom P
    simpa [u'] using this.symm
  refine ⟨h1 ▸ (aeval u' P).2, ?_⟩
  rw [valuation_agrees_with_phi zp (h1 ▸ (aeval u' P).2)]
  have h2 : (⟨aeval u P, h1 ▸ (aeval u' P).2⟩ : zp.A) = aeval u' P := Subtype.ext h1
  rw [h2]
  have := MvPolynomial.comp_aeval_apply (f := u') zp.φ.toIntAlgHom P
  simp only [RingHom.toIntAlgHom_apply] at this
  rw [this]
  congr 2
  funext j
  simp [u', valuation_agrees_with_phi zp (hu j)]

theorem val_additive_on_A_height_and_valuation_bounds {a b : K} (ha : a ∈ zp.A) (hb : b ∈ zp.A) : a + b ∈ zp.A ∧ zp.val (a + b) = zp.val a + zp.val b := by
  have := valuation_commutes_with_aeval_algebraic_independence_derivations_2 zp (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) (u := ![a, b]) (fun j => by fin_cases j <;> simpa)
  simpa using this

theorem valuation_preserves_multiplication_algebraic_independence_derivations_2 {a b : K} (ha : a ∈ zp.A) (hb : b ∈ zp.A) : a * b ∈ zp.A ∧ zp.val (a * b) = zp.val a * zp.val b := by
  have := valuation_commutes_with_aeval_algebraic_independence_derivations_2 zp (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) (u := ![a, b]) (fun j => by fin_cases j <;> simpa)
  simpa using this

theorem poly_val_sub {a b : K} (ha : a ∈ zp.A) (hb : b ∈ zp.A) : a - b ∈ zp.A ∧ zp.val (a - b) = zp.val a - zp.val b := by
  have := valuation_commutes_with_aeval_algebraic_independence_derivations_2 zp (X 0 - X 1 : MvPolynomial (Fin 2) ℤ) (u := ![a, b]) (fun j => by fin_cases j <;> simpa)
  simpa using this

theorem valuation_zero_maps_zero : zp.val 0 = 0 := by
  have := (valuation_commutes_with_aeval_algebraic_independence_derivations_2 zp (0 : MvPolynomial (Fin 0) ℤ) (u := Fin.elim0) (fun j => j.elim0)).2
  simpa using this

theorem valuation_preserves_one_algebraic_independence_derivations_2 : zp.val 1 = 1 := by
  have := (valuation_commutes_with_aeval_algebraic_independence_derivations_2 zp (1 : MvPolynomial (Fin 0) ℤ) (u := Fin.elim0) (fun j => j.elim0)).2
  simpa using this

theorem val_inverse_on_A {a : K} (ha : a ∈ zp.A) (hi : a⁻¹ ∈ zp.A) : zp.val a⁻¹ = (zp.val a)⁻¹ := by
  by_cases h0 : a = 0
  · simp [h0, valuation_zero_maps_zero]
  · have h := (valuation_preserves_multiplication_algebraic_independence_derivations_2 zp ha hi).2
    rw [mul_inv_cancel₀ h0, valuation_preserves_one_algebraic_independence_derivations_2] at h
    exact (eq_inv_of_mul_eq_one_right h.symm)

theorem val_sum_on_A {β : Type} (s : Finset β) (f : β → K) (hf : ∀ j ∈ s, f j ∈ zp.A) :
    ∑ j ∈ s, f j ∈ zp.A ∧ zp.val (∑ j ∈ s, f j) = ∑ j ∈ s, zp.val (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [valuation_zero_maps_zero] using zp.A.zero_mem
  | insert j s hj ih =>
    have ih' := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    have h := val_additive_on_A_height_and_valuation_bounds zp (hf j (Finset.mem_insert_self j s)) ih'.1
    exact ⟨h.1, by rw [h.2, ih'.2]⟩

theorem val_map_det {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n K) (hM : ∀ i j, M i j ∈ zp.A) :
    M.det ∈ zp.A ∧ zp.val M.det = (Matrix.of fun i j => zp.val (M i j)).det := by
  let M' : Matrix n n zp.A := fun i j => ⟨M i j, hM i j⟩
  have h1 : M.det = zp.A.subtype M'.det := by
    rw [RingHom.map_det]; rfl
  refine ⟨h1 ▸ M'.det.2, ?_⟩
  rw [valuation_agrees_with_phi zp (h1 ▸ M'.det.2)]
  have h2 : (⟨M.det, h1 ▸ M'.det.2⟩ : zp.A) = M'.det := Subtype.ext h1
  rw [h2, RingHom.map_det]
  congr 1
  ext i j
  simp only [Matrix.of_apply, valuation_agrees_with_phi zp (hM i j)]
  rfl

end Val

theorem degree_bound_X_minus_one {σ : Type} (i : σ) : bounded_height_number_field_structure 1 (X i - 1 : MvPolynomial σ ℤ) := by
  classical
  refine ⟨(totalDegree_sub _ _).trans (by simp), ?_⟩
  have hs : (X i - 1 : MvPolynomial σ ℤ).support ⊆ {Finsupp.single i 1, 0} := by
    intro a ha
    rw [MvPolynomial.mem_support_iff, coeff_sub, coeff_X', coeff_one] at ha
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra h
    push_neg at h
    simp [Ne.symm h.1, Ne.symm h.2] at ha
  rw [Finset.sum_subset hs (fun a _ ha => by rw [MvPolynomial.notMem_support_iff.1 ha, Int.natAbs_zero])]
  have kernel_nonzero : (Finsupp.single i 1 : σ →₀ ℕ) ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
  rw [Finset.sum_pair kernel_nonzero]
  simp [coeff_sub, coeff_X', coeff_one, kernel_nonzero, Ne.symm kernel_nonzero]

theorem divisibility_monotone_in_degree_divisibility_degree_wronskian_bound {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : bounded_dependence_with_constant g y x)
    (hg : g ≤ g') : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, ⟨hb.1.trans hg, hb.2.trans (Nat.pow_le_pow_right two_pos hg)⟩, hz⟩


theorem poly_variable_degree_bound {σ : Type} (i : σ) : bounded_height_number_field_structure 1 (X i : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by simp, ?_⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  simp

theorem mvpoly_bound_monotone {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : bounded_height_number_field_structure g P) (hg : g ≤ g') :
    bounded_height_number_field_structure g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

theorem divisibility_at_zero_divisibility_degree_wronskian_bound {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) : bounded_dependence_with_constant g y 0 :=
  ⟨X none, X_ne_zero _, mvpoly_bound_monotone (poly_variable_degree_bound none) hg, by simp⟩

theorem base_case_schanuel_main_existence {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) : bounded_dependence_with_constant g y 1 := by
  classical
  refine ⟨X none - 1, fun h => ?_, mvpoly_bound_monotone (degree_bound_X_minus_one none) hg, by simp⟩
  have := congrArg (eval fun _ => (0 : ℤ)) h
  simp at this

theorem valuation_preserves_lagrange_interpolation {K F : Type} [Field K] [Field F] (zp : bounded_height_framework.V.pointed_stalk_hom K F) {r : ℕ} (Λ : Finset (Fin (r + 1)))
    (b : Fin (r + 1)) (ξ cf : Fin (r + 1) → K) (D : K → K) (D₀ : F → F) (hξ : ∀ l, ξ l ∈ zp.A)
    (hb : (ξ b)⁻¹ ∈ zp.A) (hl : ∀ l ∈ Λ, (ξ l)⁻¹ ∈ zp.A) (hc : ∀ l, cf l ∈ zp.A)
    (hD : ∀ a ∈ zp.A, D a ∈ zp.A ∧ zp.val (D a) = D₀ (zp.val a)) :
    witt_derivation_formula Λ b ξ cf D ∈ zp.A ∧
      zp.val (witt_derivation_formula Λ b ξ cf D) = witt_derivation_formula Λ b (fun l => zp.val (ξ l)) (fun l => zp.val (cf l)) D₀ := by
  have hq : ∀ l, ξ l / ξ b ∈ zp.A ∧ zp.val (ξ l / ξ b) = zp.val (ξ l) / zp.val (ξ b) := fun l => by
    rw [div_eq_mul_inv, div_eq_mul_inv, ← val_inverse_on_A zp (hξ b) hb]
    exact valuation_preserves_multiplication_algebraic_independence_derivations_2 zp (hξ l) hb
  have log_height_bound : ∀ l, (if l ∈ Λ then D (ξ l / ξ b) / (ξ l / ξ b) else D (ξ l / ξ b)) ∈ zp.A ∧
      zp.val (if l ∈ Λ then D (ξ l / ξ b) / (ξ l / ξ b) else D (ξ l / ξ b)) =
        if l ∈ Λ then D₀ (zp.val (ξ l) / zp.val (ξ b)) / (zp.val (ξ l) / zp.val (ξ b))
        else D₀ (zp.val (ξ l) / zp.val (ξ b)) := fun l => by
    obtain ⟨hDA, h_etale_chart_2⟩ := hD _ (hq l).1
    split_ifs with h_witness_29
    · have hinv : (ξ l / ξ b)⁻¹ = ξ b * (ξ l)⁻¹ := by rw [inv_div, div_eq_mul_inv]
      have h_compat : (ξ l / ξ b)⁻¹ ∈ zp.A := hinv ▸ (valuation_preserves_multiplication_algebraic_independence_derivations_2 zp (hξ b) (hl l h_witness_29)).1
      rw [show D (ξ l / ξ b) / (ξ l / ξ b) = D (ξ l / ξ b) * (ξ l / ξ b)⁻¹ from div_eq_mul_inv _ _,
        show D₀ (zp.val (ξ l) / zp.val (ξ b)) / (zp.val (ξ l) / zp.val (ξ b)) =
          D₀ (zp.val (ξ l) / zp.val (ξ b)) * (zp.val (ξ l) / zp.val (ξ b))⁻¹ from div_eq_mul_inv _ _]
      refine ⟨(valuation_preserves_multiplication_algebraic_independence_derivations_2 zp hDA h_compat).1, ?_⟩
      rw [(valuation_preserves_multiplication_algebraic_independence_derivations_2 zp hDA h_compat).2, val_inverse_on_A zp (hq l).1 h_compat, h_etale_chart_2, (hq l).2]
    · exact ⟨hDA, by rw [h_etale_chart_2, (hq l).2]⟩
  unfold witt_derivation_formula
  have hs := val_sum_on_A zp Finset.univ
    (fun l => cf l * (if l ∈ Λ then D (ξ l / ξ b) / (ξ l / ξ b) else D (ξ l / ξ b)))
    (fun l _ => (valuation_preserves_multiplication_algebraic_independence_derivations_2 zp (hc l) (log_height_bound l).1).1)
  refine ⟨hs.1, hs.2.trans (Finset.sum_congr rfl fun l _ => ?_)⟩
  rw [(valuation_preserves_multiplication_algebraic_independence_derivations_2 zp (hc l) (log_height_bound l).1).2, (log_height_bound l).2]

end valuation_height_and_degree_bounds

open valuation_height_and_degree_bounds in
theorem valuation_bundle_instance : valuation_height_and_degree_bounds := by
  intro hSI G G' G'' left_kernel_of_one_minus_eps hJ' hT hr_applied h_poly_identity S g p ι' _ σ c hσ computable_expression hcard card_bound_7 hdc z P hPz h_stabilizer_comap
  classical
  obtain ⟨o, h_nonvanishing_2, h_cross_block⟩ := hPz.representative_satisfies_nonvanishing_condition
  have hz_ne_zero : z o ≠ 0 := fun h => h_cross_block (by simp [h])
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  let π : ι' ⊕ (Fin p × Fin (S.r + 1) × Fin (S.r + 1)) → MvPolynomial (Fin (S.r + 1)) S.k :=
    Sum.elim σ fun h_sigma_elim => c h_sigma_elim.1 h_sigma_elim.2.1 h_sigma_elim.2.2
  have v_d_pi_eq_mu : ∀ i, (π i).totalDegree ≤ g := by
    rintro (i | ⟨i, b, l⟩)
    · exact card_bound_7 i
    · exact hdc i b l
  let x : Fin (S.r + 1) → S.k := fun l => z l / z o
  let pi_form_sum : coeff_index_type π → S.E := fun j => algebraMap S.k S.E (coeff_value π j)
  let x_i_in_e : Fin (S.r + 1) → S.E := fun l => algebraMap S.k S.E (x l)
  have house_pow_le_pow_house : 1 ≤ (g + 2) ^ (g + 2) := Nat.one_le_pow _ _ (by omega)
  obtain ⟨m, K, K₀, _, _, _, _, W, U, T, poly_family, D, D₀, zp, hgm, measurable_g, hgen, hind, hsize, hD, hspec, h_subsolution,
      hadj, product_valuation_bound_relation_valuation_construction, h_coeff_height_bound_2, coeff_complex_height_bound, h_z_comp_eq_x, h_fixed_point, h_z_in_analytic⟩ :=
    hr_applied (Fintype.card (coeff_index_type π) + g + (g + 2) ^ (g + 2)) (coeff_index_type π) (Fin (S.r + 1)) S.E pi_form_sum x_i_in_e
      (by simp only [Fintype.card_fin]; omega)
  letI : Algebra S.k K₀ := ((algebraMap S.E K₀).comp (algebraMap S.k S.E)).toAlgebra
  haveI : IsScalarTower S.k S.E K₀ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h_bounded_3 : good_function_structure_probabilistic_independence_bounds G := left_kernel_of_one_minus_eps.1
  obtain ⟨hlt, -, -, hmono, h_growth_2, eval_sum_result, -⟩ := growth_hierarchy_axioms_holds G h_bounded_3
  have h_iterate_le_2 : m ≤ G^[25] m := by simpa using hmono 0 25 m m (by norm_num) le_rfl
  have h_complexity_bound_3 : ∀ i, W i ∈ zp.A := fun i => (h_z_in_analytic _ (divisibility_monotone_in_degree_divisibility_degree_wronskian_bound (hsize i) h_iterate_le_2)).1
  have aeval_sum_elim_eq : ∀ i, zp.val (W i) = Sum.elim (fun j => algebraMap S.E K₀ (pi_form_sum j)) poly_family i := by
    rintro (j | l)
    exacts [coeff_complex_height_bound j, h_z_comp_eq_x l]
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ h, bounded_height_number_field_structure (G^[30] m) h → aeval (Sum.elim pi_form_sum x_i_in_e) h = 0 → aeval W h = 0 :=
    fun h hb h0 => by_contra fun kernel_nonzero => h_subsolution h hb kernel_nonzero h0
  have hxE : P.compatibility_condition_extension_data_boundedness x_i_in_e := by
    have h := hPz.smul (inv_ne_zero h_cross_block)
    convert h using 1
    funext l
    simp [x_i_in_e, x, div_eq_inv_mul]
  have h_composition_eq_one : x_i_in_e o = 1 := by simp [x_i_in_e, x, hz_ne_zero]
  have d_sigma_property : ∀ i, aeval x_i_in_e (σ i) = 0 := (gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.membership_iff_range_subset hσ hxE).1 h_stabilizer_comap
  have h_degree_bound_16 : ∀ {e}, e ≤ m → e ≤ G^[30] m := fun he => he.trans (by simpa using hmono 0 30 m m (by norm_num) le_rfl)
  have place_log_norm_eq : S.r ≤ g := by omega
  have hbu : ∀ i, bounded_height_number_field_structure m (lift_poly_to_extended_vars π i) := fun i =>
    mvpoly_bound_monotone (linear_form_degree_bound_valuation_height_and_degree_bounds π v_d_pi_eq_mu i)
      ((Nat.pow_le_pow_right (by omega : g + 2 > 0) (show S.r + 2 ≤ g + 2 by omega)).trans (by omega))
  have h_inr_eq_one : W (.inr o) = 1 := by
    have h := house_zero_eq_zero_house_function_and_theta_polynomials (X (.inr o) - 1) (mvpoly_bound_monotone (degree_bound_X_minus_one _) (h_degree_bound_16 (by omega))) (by simp [h_composition_eq_one])
    simpa [sub_eq_zero] using h
  have sigma_exists : ∀ i, aeval W (lift_poly_to_extended_vars π (.inl i)) = 0 := fun i => by
    refine house_zero_eq_zero_house_function_and_theta_polynomials _ (mvpoly_bound_monotone (hbu _) (h_degree_bound_16 le_rfl)) ?_
    · rw [show Sum.elim pi_form_sum x_i_in_e = Sum.elim (fun j => algebraMap S.k S.E (coeff_value π j)) x_i_in_e from rfl,
        aeval_lift_eq_eval]
      exact d_sigma_property i
  have zp_val_aeval_eq : ∀ i, zp.val (aeval W (lift_poly_to_extended_vars π i)) = aeval poly_family (π i) := fun i => by
    rw [(valuation_commutes_with_aeval_algebraic_independence_derivations_2 zp _ h_complexity_bound_3).2, ← aeval_lift_eq_eval π i K₀ poly_family]
    congr 2
    funext j
    rcases j with j | l
    · rw [aeval_sum_elim_eq]; rfl
    · rw [aeval_sum_elim_eq]; rfl
  have h_17 : poly_family o = 1 := by rw [← h_z_comp_eq_x o, h_inr_eq_one, valuation_preserves_one_algebraic_independence_derivations_2]
  have h_convolution : ∀ i, aeval poly_family (σ i) = 0 := fun i => by
    have h := zp_val_aeval_eq (.inl i)
    rw [sigma_exists i, valuation_zero_maps_zero] at h
    exact h.symm
  obtain ⟨μ, hμ⟩ := computable_expression
  have h_e_eq_zero := hμ K₀ o poly_family h_nonvanishing_2 h_17 h_convolution
  obtain ⟨P₀, hP₀⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.common_zero_gives_projective_point S.homogeneous h_e_eq_zero.1.2.2 ⟨o, h_nonvanishing_2, by rw [h_17]; exact one_ne_zero⟩
  by_cases hst : ∃ D' : Derivation S.E K₀ K₀, D' ≠ 0 ∧
      determinant_height_bound (fun D : Derivation S.E K₀ K₀ => S.derivation_component D (P₀ : S.G.pointed_stalk_hom K₀)) D'
  · left
    obtain ⟨D', disc_ne_zero, hD'⟩ := hst
    have hinf := hSI S K₀ P₀ ⟨o, poly_family, h_e_eq_zero.1, hP₀, hadj⟩ D' disc_ne_zero hD'
    refine ⟨S.stabilizer_subgroup_transcendence_setup P₀, hinf, fun b hb => ?_⟩
    have hPl : P ∈ S.frobenius_twisted_vector P₀ := (gluing_data_structure_derivation_height_main.pointed_stalk_hom.base_change_iff_aeval_vanishing hP₀ hxE h_17 h_composition_eq_one).2 h_coeff_height_bound_2
    have h : b +ᵥ P ∈ S.frobenius_twisted_vector P₀ := by
      rw [← AddAction.mem_stabilizer_iff.1 hb]
      exact Set.vadd_mem_vadd_set hPl
    rw [add_comm]
    exact specialization_preserves_property_valuation_height_and_degree_bounds S hσ hP₀ h_convolution h
  · right
    push_neg at hst
    have h_matrix_identity_2 : ∀ t t' : T, D₀ t (poly_family t') = if t = t' then 1 else 0 := by
      intro t t'
      have h := (h_fixed_point t (W (.inr t')) (h_complexity_bound_3 _)).2
      rw [h_z_comp_eq_x, (hD t).2 t'] at h
      rw [← h]
      split_ifs
      · exact valuation_preserves_one_algebraic_independence_derivations_2 zp
      · exact valuation_zero_maps_zero zp
    have det_bound_divisibility : ∀ D' : Derivation S.E K₀ K₀, (∀ t : T, D' (poly_family t) = 0) → D' = 0 := by
      intro D' h0
      have halg := product_valuation_bound_relation_valuation_construction.isAlgebraic_field
      ext a
      rw [Derivation.zero_apply]
      exact derivation_extension_and_kernel_structure.derivation_vanishes_on_adjoin_algebraic_derivation_extension_and_kernel_structure D' (by rintro _ ⟨t, rfl⟩; exact h0 t)
        (halg.isAlgebraic a)
    let V : Fin p → Fin (S.r + 1) → K₀ := fun i l => aeval poly_family (c i o l)
    have group_convolution_form : ∀ (D' : Derivation S.E K₀ K₀) a, S.ω.gen_element_of_index_schanuel_main_existence a o poly_family D' = ∑ i, μ a i • ∑ l, V i l * D' (poly_family l) :=
      fun D' a => (h_e_eq_zero.2 D').1 a
    have h_tuple_eq_2 : ∀ (D' : Derivation S.E K₀ K₀) a,
        S.derivation_component D' (P₀ : S.G.pointed_stalk_hom K₀) a = ∑ i, μ a i • ∑ l, V i l * D' (poly_family l) :=
      fun D' a => (S.G.p_map_decomposition S.homogeneous a (D'.restrictScalars S.k) hP₀ h_e_eq_zero.1).trans (group_convolution_form D' a)
    have hinj : ∀ D' : Derivation S.E K₀ K₀, (∀ i, ∑ l, V i l * D' (poly_family l) = 0) → D' = 0 := by
      intro D' h0
      refine det_bound_divisibility D' fun t => ?_
      exact S.spanning K₀ o poly_family h_e_eq_zero.1 (D'.restrictScalars S.k) (fun a => (group_convolution_form D' a).trans (by simp [h0])) t
    have h_threshold : ∀ D' : Derivation S.E K₀ K₀, (∀ u : Derivation S.E K₀ K₀, ∃ s : Derivation S.E K₀ K₀,
        ∀ i, D' (∑ l, V i l * u (poly_family l)) = ∑ l, V i l * s (poly_family l)) → D' = 0 := by
      intro D' h
      by_contra kernel_nonzero
      refine hst D' kernel_nonzero fun u => ?_
      obtain ⟨s, hs⟩ := h u
      refine ⟨s, funext fun a => ?_⟩
      show D' (S.derivation_component u (P₀ : S.G.pointed_stalk_hom K₀) a) = S.derivation_component s (P₀ : S.G.pointed_stalk_hom K₀) a
      rw [h_tuple_eq_2, h_tuple_eq_2, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Derivation.map_smul, hs i]
    obtain ⟨J, j_squared_eq_neg_one, h_extra_51⟩ := derivation_matrix_nonsingularity (fun t : T => poly_family t) D₀ h_matrix_identity_2 det_bound_divisibility V poly_family hinj h_threshold
    let q : Fin p → Fin (S.r + 1) → Fin (S.r + 1) → MvPolynomial (coeff_index_type π ⊕ Fin (S.r + 1)) ℤ :=
      fun i b l => lift_poly_to_extended_vars π (.inr (i, b, l))
    obtain ⟨⟨h_extra_34, h_intro_var_38, -, -, -, -, -, h_theta_transform, -⟩, -⟩ := hT
    let B : alg_indep_data_algebraic_independence_bounding :=
      { K := K, τ := U ⊕ T, y := Sum.elim (fun j : U => W (.inl j)) fun t : T => W (.inr t), indep := hind }
    have hlift : ∀ {i j x : ℕ}, i ≤ j → x ≤ G^[i] m → x ≤ G^[j] m := fun hij hx =>
      hx.trans (hmono _ _ m m hij le_rfl)
    have hm1 : 1 ≤ m := by omega
    have finrank_eq_card_x : Fintype.card (U ⊕ T) ≤ m := by
      rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
      have h1 := Finset.card_le_univ U
      have h2 := Finset.card_le_univ T
      simp only [Fintype.card_fin] at h2
      omega
    let w : (coeff_index_type π ⊕ Fin (S.r + 1)) ⊕ (T × (coeff_index_type π ⊕ Fin (S.r + 1))) → K :=
      Sum.elim W fun p => D p.1 (W p.2)
    have h_preirreducible : ∀ i, bounded_rational_expression 1 w (W i) := fun i => by
      simpa [w] using evaluated_ratio_degree_bound (w := w) (poly_variable_degree_bound (Sum.inl i))
    have bounded_rat_expr_2 : ∀ (t : T) i, bounded_rational_expression 1 w (D t (W i)) := fun t i => by
      simpa [w] using evaluated_ratio_degree_bound (w := w) (poly_variable_degree_bound (Sum.inr (t, i)))
    have h_bounded_dependence_10 : ∀ j, bounded_dependence_with_constant (G m) B.y (w j) := by
      rintro (i | ⟨t, i⟩)
      · exact divisibility_monotone_in_degree_divisibility_degree_wronskian_bound (hsize i) (hlt m).le
      · refine h_theta_transform B m (D t) (W i) ⟨finrank_eq_card_x, finrank_eq_card_x, ?_⟩ (hsize i)
        rintro (j | t')
        · simp only [B, Sum.elim_inl, (hD t).1 j]
          exact divisibility_at_zero_divisibility_degree_wronskian_bound _ hm1
        · simp only [B, Sum.elim_inr, (hD t).2 t']
          split_ifs
          exacts [base_case_schanuel_main_existence _ hm1, divisibility_at_zero_divisibility_degree_wronskian_bound _ hm1]
    have h_dim_bound_8 : ∀ {i : ℕ}, i ≤ 24 → G (G^[i] m) ≤ G^[25] m := fun hi => by
      rw [← Function.iterate_succ_apply' G]
      exact hmono _ _ m m (by omega) le_rfl
    have h_intro_var_32 : ∀ e N, N ≤ G^[8] m → bounded_rational_expression N w e → bounded_dependence_with_constant (G (G^[9] m)) B.y e := fun e N hN hq =>
      (h_intro_var_38 B (G^[9] m) _).1 w e (fun j => divisibility_monotone_in_degree_divisibility_degree_wronskian_bound (h_bounded_dependence_10 j) (hlift (i := 1) (by omega) le_rfl))
        (approx_monotone_in_bound_v2 hq (hlift (i := 8) (by omega) hN))
    have hA : ∀ e, bounded_dependence_with_constant (G (G^[9] m)) B.y e → e ∈ zp.A ∧ (e ≠ 0 → zp.val e ≠ 0) := fun e he =>
      h_z_in_analytic e (divisibility_monotone_in_degree_divisibility_degree_wronskian_bound he (h_dim_bound_8 (by omega)))
    set C₁ := 2 ^ m * (m * 2 + m + 1) with hC₁
    have hN : 2 * ((S.r + 1) * (C₁ + 10)) + 1 ≤ G^[8] m := by
      have a0 : m ≤ G^[0] m := le_rfl
      have index_three : 1 ≤ G^[0] m := hm1
      have a1 : 2 ^ m ≤ G^[1] m := (h_growth_2 0 m m m a0 a0).2.2.2.1
      have h_digit_weighted : m + m ≤ G^[1] m := (h_growth_2 0 m m m a0 a0).1
      have a2 : m + m + m ≤ G^[2] m := (h_growth_2 1 m _ _ h_digit_weighted (hlift (by norm_num) a0)).1
      have a3 : m * 2 + m + 1 ≤ G^[3] m := by
        have := (h_growth_2 2 m _ 1 a2 (hlift (by norm_num) index_three)).1
        calc m * 2 + m + 1 = m + m + m + 1 := by ring
          _ ≤ _ := this
      have a_le_t_minus_invR_times_J_with_Q : C₁ ≤ G^[4] m := (h_growth_2 3 m _ _ (hlift (by norm_num) a1) a3).2.1
      have ackermann_bound_by_A : C₁ + 10 ≤ G^[5] m :=
        (h_growth_2 4 m _ _ a_le_t_minus_invR_times_J_with_Q (hlift (i := 3) (by norm_num) ((by norm_num : 10 ≤ 10 ^ 9).trans (eval_sum_result m)))).1
      have iterate_ack_four_le_ack_six : S.r + 1 ≤ G^[5] m := hlift (i := 1) (by norm_num) ((by omega : S.r + 1 ≤ m + m).trans h_digit_weighted)
      have a7 : (S.r + 1) * (C₁ + 10) ≤ G^[6] m := (h_growth_2 5 m _ _ iterate_ack_four_le_ack_six ackermann_bound_by_A).2.1
      have iterated_ackermann_bound_galois_descent_iterated_bounds : 2 * ((S.r + 1) * (C₁ + 10)) ≤ G^[7] m := by
        have := (h_growth_2 6 m _ _ a7 a7).1
        rwa [← two_mul] at this
      exact (h_growth_2 7 m _ 1 iterated_ackermann_bound_galois_descent_iterated_bounds (hlift (by norm_num) index_three)).1
    have h_bounded_height_prop : ∀ (P : MvPolynomial (coeff_index_type π ⊕ Fin (S.r + 1)) ℤ), bounded_height_number_field_structure m P →
        ∀ u : coeff_index_type π ⊕ Fin (S.r + 1) → K, (∀ j, bounded_rational_expression 2 w (u j)) → bounded_rational_expression C₁ w (aeval u P) :=
      fun P hP u hu => val_mv_poly_eval hP u hu
    have h_bounded_2 : ∀ i (t : T), bounded_rational_expression ((S.r + 1) * (C₁ + 10)) w
        (∑ l, aeval W (lift_poly_to_extended_vars π (.inr (i, o, l))) * D t (W (.inr l))) := fun i t => by
      have h := approx_sum_bound (N := C₁ + 9) Finset.univ
        (fun l => aeval W (lift_poly_to_extended_vars π (.inr (i, o, l))) * D t (W (.inr l))) fun l _ =>
          approx_monotone_in_bound_v2 (val_mul_valuation_height_and_degree_bounds (h_bounded_height_prop _ (hbu _) W fun j => approx_monotone_in_bound_v2 (h_preirreducible j) (by norm_num))
            (bounded_rat_expr_2 t _)) (by omega)
      simpa using h
    have hentry : ∀ i (t : T), (∑ l, aeval W (lift_poly_to_extended_vars π (.inr (i, o, l))) * D t (W (.inr l))) ∈ zp.A ∧
        zp.val (∑ l, aeval W (lift_poly_to_extended_vars π (.inr (i, o, l))) * D t (W (.inr l))) =
          ∑ l, V i l * D₀ t (poly_family l) := fun i t => by
      have hm : ∀ l, aeval W (lift_poly_to_extended_vars π (.inr (i, o, l))) * D t (W (.inr l)) ∈ zp.A ∧
          zp.val (aeval W (lift_poly_to_extended_vars π (.inr (i, o, l))) * D t (W (.inr l))) = V i l * D₀ t (poly_family l) := fun l => by
        have h1 := (valuation_commutes_with_aeval_algebraic_independence_derivations_2 zp (lift_poly_to_extended_vars π (.inr (i, o, l))) h_complexity_bound_3).1
        have h2 := h_fixed_point t _ (h_complexity_bound_3 (.inr l))
        refine ⟨(valuation_preserves_multiplication_algebraic_independence_derivations_2 zp h1 h2.1).1, ?_⟩
        rw [(valuation_preserves_multiplication_algebraic_independence_derivations_2 zp h1 h2.1).2, h2.2, h_z_comp_eq_x, zp_val_aeval_eq]
        rfl
      have hs := val_sum_on_A zp Finset.univ _ fun l _ => (hm l).1
      exact ⟨hs.1, hs.2.trans (Finset.sum_congr rfl fun l _ => (hm l).2)⟩
    let exponential_growth_bound_height_bound_thue_siegel : Option T → K := fun s =>
      (Matrix.of fun t t' : T => ∑ l, aeval W (lift_poly_to_extended_vars π (.inr (J s t, o, l))) * D t' (W (.inr l))).det
    let f₀ : Option T → K₀ := fun s => (Matrix.of fun t t' : T => ∑ l, V (J s t) l * D₀ t' (poly_family l)).det
    have hfA : ∀ s, exponential_growth_bound_height_bound_thue_siegel s ∈ zp.A ∧ zp.val (exponential_growth_bound_height_bound_thue_siegel s) = f₀ s := fun s => by
      have h := val_map_det zp _ fun t t' => (hentry (J s t) t').1
      refine ⟨h.1, h.2.trans ?_⟩
      congr 1
      ext t t'
      exact (hentry _ _).2
    have rational_in_zmultiples_implies_zero : exponential_growth_bound_height_bound_thue_siegel none ≠ 0 := fun h0 => j_squared_eq_neg_one ((hfA none).2.symm.trans (by rw [h0, valuation_zero_maps_zero]))
    have h_inv_f_in_a : (exponential_growth_bound_height_bound_thue_siegel none)⁻¹ ∈ zp.A := by
      have he : ∀ t t' : T, bounded_dependence_with_constant (G (G^[9] m)) B.y
          (∑ l, aeval W (lift_poly_to_extended_vars π (.inr (J none t, o, l))) * D t' (W (.inr l))) := fun t t' =>
        h_intro_var_32 _ ((S.r + 1) * (C₁ + 10)) (le_trans (by omega) hN) (h_bounded_2 _ _)
      have det_bound_divisibility := (h_intro_var_38 B (G (G^[9] m)) T).2 (Matrix.of fun t t' : T =>
        ∑ l, aeval W (lift_poly_to_extended_vars π (.inr (J none t, o, l))) * D t' (W (.inr l)))
        (by
          have h1 := Finset.card_le_univ T
          simp only [Fintype.card_fin] at h1
          have h2 : m ≤ G (G^[9] m) := by
            rw [← Function.iterate_succ_apply' G]
            exact hlift (i := 0) (Nat.zero_le _) le_rfl
          rw [Fintype.card_coe]
          omega)
        fun t t' => he t t'
      have hinv := (h_extra_34 B _ _ _ det_bound_divisibility det_bound_divisibility).2.2.2.1
      exact (h_z_in_analytic _ (divisibility_monotone_in_degree_divisibility_degree_wronskian_bound hinv (by
        rw [← Function.iterate_succ_apply' G, ← Function.iterate_succ_apply' G, ← Function.iterate_succ_apply' G]
        exact hmono _ _ m m (by omega) le_rfl))).1
    have det_ratio_eq : (Matrix.of fun s t : T => D t (exponential_growth_bound_height_bound_thue_siegel (some s) / exponential_growth_bound_height_bound_thue_siegel none)).det ≠ 0 := by
      have hq : ∀ (s t : T), D t (exponential_growth_bound_height_bound_thue_siegel (some s) / exponential_growth_bound_height_bound_thue_siegel none) ∈ zp.A ∧
          zp.val (D t (exponential_growth_bound_height_bound_thue_siegel (some s) / exponential_growth_bound_height_bound_thue_siegel none)) = D₀ t (f₀ (some s) / f₀ none) := fun s t => by
        have h1 : exponential_growth_bound_height_bound_thue_siegel (some s) / exponential_growth_bound_height_bound_thue_siegel none ∈ zp.A ∧ zp.val (exponential_growth_bound_height_bound_thue_siegel (some s) / exponential_growth_bound_height_bound_thue_siegel none) = f₀ (some s) / f₀ none := by
          rw [div_eq_mul_inv, div_eq_mul_inv, ← (hfA _).2, ← (hfA none).2, ← val_inverse_on_A zp (hfA none).1 h_inv_f_in_a]
          exact valuation_preserves_multiplication_algebraic_independence_derivations_2 zp (hfA _).1 h_inv_f_in_a
        have h2 := h_fixed_point t _ h1.1
        exact ⟨h2.1, h2.2.trans (by rw [h1.2])⟩
      intro h0
      have h2 := (val_map_det zp (Matrix.of fun s t : T => D t (exponential_growth_bound_height_bound_thue_siegel (some s) / exponential_growth_bound_height_bound_thue_siegel none)) fun s t => (hq s t).1).2
      rw [h0, valuation_zero_maps_zero] at h2
      refine h_extra_51 (Eq.trans ?_ h2.symm)
      congr 1
      ext s t
      exact ((hq s t).2).symm
    have flat_graded_quotient : ∀ b, W (.inr b) ≠ 0 → (∀ l ∈ S.ω.Λ b, W (.inr l) ≠ 0) ∧ ∀ i (t : T),
        ∑ l, aeval W (lift_poly_to_extended_vars π (.inr (i, o, l))) * D t (W (.inr l)) =
          witt_derivation_formula (S.ω.Λ b) b (fun l => W (.inr l))
            (fun l => aeval (Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b))
              (lift_poly_to_extended_vars π (.inr (i, b, l)))) (D t) := by
      intro b hb
      have corollary_Q : poly_family b ≠ 0 := by
        rw [← h_z_comp_eq_x b]
        exact (h_z_in_analytic _ (divisibility_monotone_in_degree_divisibility_degree_wronskian_bound (hsize _) h_iterate_le_2)).2 hb
      have hunit := S.ω.unit K₀ poly_family h_e_eq_zero.1.2.2 ⟨o, h_nonvanishing_2, by rw [h_17]; exact one_ne_zero⟩ b corollary_Q
      have h_last_bound : ∀ l ∈ S.ω.Λ b, W (.inr l) ≠ 0 := fun l hl h0 => hunit l hl (by rw [← h_z_comp_eq_x l, h0, valuation_zero_maps_zero])
      have inv_in_zp : ∀ j, (W (.inr j))⁻¹ ∈ zp.A := fun j =>
        (h_z_in_analytic _ (divisibility_monotone_in_degree_divisibility_degree_wronskian_bound (h_extra_34 B m _ _ (hsize (.inr j)) (hsize (.inr j))).2.2.2.1
          (hlift (i := 1) (by omega) le_rfl))).1
      refine ⟨h_last_bound, fun i t => ?_⟩
      by_contra kernel_nonzero
      have hermitian_matrix_eq : ∀ l, aeval (Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b))
          (lift_poly_to_extended_vars π (.inr (i, b, l))) ∈ zp.A ∧
          zp.val (aeval (Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b))
            (lift_poly_to_extended_vars π (.inr (i, b, l)))) = aeval (fun j => poly_family j / poly_family b) (c i b l) := fun l => by
        have hu : ∀ j, (Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b)) j ∈ zp.A ∧
            zp.val ((Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b)) j) =
              Sum.elim (fun j => algebraMap S.k K₀ (coeff_value π j)) (fun j => poly_family j / poly_family b) j := by
          rintro (j | j)
          · exact ⟨h_complexity_bound_3 _, by rw [Sum.elim_inl, coeff_complex_height_bound]; rfl⟩
          · simp only [Sum.elim_inr]
            rw [div_eq_mul_inv, div_eq_mul_inv, ← h_z_comp_eq_x, ← h_z_comp_eq_x, ← val_inverse_on_A zp (h_complexity_bound_3 _) (inv_in_zp b)]
            exact valuation_preserves_multiplication_algebraic_independence_derivations_2 zp (h_complexity_bound_3 _) (inv_in_zp b)
        have h := valuation_commutes_with_aeval_algebraic_independence_derivations_2 zp (lift_poly_to_extended_vars π (.inr (i, b, l))) (fun j => (hu j).1)
        refine ⟨h.1, h.2.trans ?_⟩
        rw [show (fun j => zp.val ((Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b)) j)) =
          Sum.elim (fun j => algebraMap S.k K₀ (coeff_value π j)) (fun j => poly_family j / poly_family b) from funext fun j => (hu j).2]
        exact aeval_lift_eq_eval π _ K₀ _
      have r_le_a_prime := valuation_preserves_lagrange_interpolation zp (S.ω.Λ b) b (fun l => W (.inr l)) _ (D t) (D₀ t) (fun l => h_complexity_bound_3 _)
        (inv_in_zp b) (fun l _ => inv_in_zp l) (fun l => (hermitian_matrix_eq l).1) (fun a ha => h_fixed_point t a ha)
      have inverse_in_a_prime := hentry i t
      have h_s_c_ne_zero : ∀ l, zp.val (aeval (Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b))
          (lift_poly_to_extended_vars π (.inr (i, b, l)))) = aeval (fun j => poly_family j / poly_family b) (c i b l) := fun l => (hermitian_matrix_eq l).2
      have complex_sign_to_zmod2 : zp.val ((∑ l, aeval W (lift_poly_to_extended_vars π (.inr (i, o, l))) * D t (W (.inr l))) -
          witt_derivation_formula (S.ω.Λ b) b (fun l => W (.inr l))
            (fun l => aeval (Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b))
              (lift_poly_to_extended_vars π (.inr (i, b, l)))) (D t)) = 0 := by
        rw [(poly_val_sub zp inverse_in_a_prime.1 r_le_a_prime.1).2, inverse_in_a_prime.2, r_le_a_prime.2]
        simp only [h_z_comp_eq_x, h_s_c_ne_zero]
        rw [sub_eq_zero]
        exact (h_e_eq_zero.2 (D₀ t)).2 i b corollary_Q
      have h_fourth_component_3 : ∀ l, bounded_rational_expression 2 w (W (.inr l) / W (.inr b)) := fun l => ratio_degree_bound (h_preirreducible _) (h_preirreducible _) hb
      have hq_remaining : ∀ l, bounded_rational_expression 7 w (D t (W (.inr l) / W (.inr b))) := fun l => by
        rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, inv_pow, ← div_eq_inv_mul]
        exact ratio_degree_bound (height_sub_bound_valuation_height_and_degree_bounds (val_mul_valuation_height_and_degree_bounds (h_preirreducible _) (bounded_rat_expr_2 t _)) (val_mul_valuation_height_and_degree_bounds (h_preirreducible _) (bounded_rat_expr_2 t _)))
          (by simpa [pow_two] using val_mul_valuation_height_and_degree_bounds (h_preirreducible (.inr b)) (h_preirreducible (.inr b))) (pow_ne_zero 2 hb)
      have h2 : bounded_rational_expression ((S.r + 1) * (C₁ + 10)) w (witt_derivation_formula (S.ω.Λ b) b (fun l => W (.inr l))
            (fun l => aeval (Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b))
              (lift_poly_to_extended_vars π (.inr (i, b, l)))) (D t)) := by
        have log_height_bound : ∀ l, bounded_rational_expression (C₁ + 9) w
            (aeval (Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b)) (lift_poly_to_extended_vars π (.inr (i, b, l))) *
              (if l ∈ S.ω.Λ b then D t (W (.inr l) / W (.inr b)) / (W (.inr l) / W (.inr b))
                else D t (W (.inr l) / W (.inr b)))) := fun l => by
          refine val_mul_valuation_height_and_degree_bounds (h_bounded_height_prop _ (hbu _) _ ?_) ?_
          · rintro (j | j)
            · exact approx_monotone_in_bound_v2 (h_preirreducible _) (by norm_num)
            · exact h_fourth_component_3 j
          · split_ifs with hl
            · exact ratio_degree_bound (hq_remaining l) (h_fourth_component_3 l) (div_ne_zero (h_last_bound l hl) hb)
            · exact approx_monotone_in_bound_v2 (hq_remaining l) (by norm_num)
        have h := approx_sum_bound Finset.univ _ fun l _ => log_height_bound l
        rw [Finset.card_univ, Fintype.card_fin] at h
        exact approx_monotone_in_bound_v2 h (le_of_eq (by ring))
      have hq := approx_monotone_in_bound_v2 (height_sub_bound_valuation_height_and_degree_bounds (h_bounded_2 i t) h2)
        (by omega : (S.r + 1) * (C₁ + 10) + (S.r + 1) * (C₁ + 10) + 1 ≤ 2 * ((S.r + 1) * (C₁ + 10)) + 1)
      exact (hA _ (h_intro_var_32 _ _ hN hq)).2 (sub_ne_zero.2 kernel_nonzero) complex_sign_to_zmod2
    have key := h_poly_identity m S.r p (coeff_index_type π) K W U T D S.ω.Λ o q J
    dsimp only at key
    obtain ⟨h, h_bounded_poly, h_log_height_eval, hbound⟩ := key (by omega) hgen hind hsize hD (fun i b l => hbu _) h_inr_eq_one flat_graded_quotient rational_in_zmultiples_implies_zero det_ratio_eq
    have hcomp : ∀ f : MvPolynomial (coeff_index_type π ⊕ Fin (S.r + 1)) ℤ,
        aeval (Sum.elim pi_form_sum x_i_in_e) f = algebraMap S.k S.E (aeval (Sum.elim (coeff_value π) x) f) := fun f => by
      have := MvPolynomial.comp_aeval_apply (f := Sum.elim (coeff_value π) x) (algebraMap S.k S.E).toIntAlgHom f
      simp only [RingHom.toIntAlgHom_apply] at this
      rw [this]
      congr 2
      funext j
      rcases j with j | l <;> rfl
    have h_structure_equiv_3 : structure_equivalence_under_substitution W (Sum.elim (coeff_value π) x) := fun f hf => by
      have h1 := hspec f hf
      rw [hcomp] at h1
      exact (map_eq_zero_iff _ (algebraMap S.k S.E).injective).1 h1
    have iterate_mono_bound : G m ≤ G^[30] m := by simpa using hmono 1 30 m m (by norm_num) le_rfl
    have h_nonvanishing_12 : aeval (Sum.elim (coeff_value π) x) h ≠ 0 := by
      intro h0
      exact h_subsolution h ⟨h_bounded_poly.1.trans iterate_mono_bound, h_bounded_poly.2.trans (Nat.pow_le_pow_right two_pos iterate_mono_bound)⟩ h_log_height_eval
        (by rw [hcomp, h0, map_zero])
    obtain ⟨V, h_approx_bound_8, hV⟩ := existence_of_bounded_finite_place_set S.ω z h_nonvanishing_2 hz_ne_zero
    have hb := hbound S.k (coeff_value π) x h_structure_equiv_3 h_nonvanishing_12 V hV
    have hz : logHeight z = logHeight x := by
      rw [show x = (z o)⁻¹ • z from funext fun l => by simp [x, div_eq_inv_mul]]
      exact (logHeight_smul_eq_logHeight z (inv_ne_zero hz_ne_zero)).symm
    have hsum : ∑ j, logHeight₁ (coeff_value π j) =
        ∑ i, polynomial_log_height (σ i) + ∑ a, ∑ b, ∑ l, polynomial_log_height (c a b l) := by
      rw [sum_log_heights_equals_sum_heights, Fintype.sum_sum_type]
      simp only [π, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type]
    obtain ⟨wronskian_valuation_bounds_2, term_rpkfem⟩ := transitive_iterate_bound (d := finrank ℚ S.k) left_kernel_of_one_minus_eps hJ' (tower_bound_arithmetic hcard (by
      have := coeff_index_fintype_card_bound π v_d_pi_eq_mu
      simpa [π, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] using this)) measurable_g
    have hch : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k, 0 ≤ polynomial_log_height q := fun q =>
      Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
    have hB : 0 ≤ ∑ i, polynomial_log_height (σ i) + ∑ a, ∑ b, ∑ l, polynomial_log_height (c a b l) :=
      add_nonneg (Finset.sum_nonneg fun _ _ => hch _)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hch _)
    have hbc := height_nonneg_derivation_height_main S.ω z
    have hd := discr_log_bound_field_extension_transfer S.k
    rw [hz, add_assoc (S.ω.restricted_log_height_good_points_derivations z)]
    refine hb.trans (add_le_add ?_ ?_)
    · rw [hsum]
      calc (G m : ℝ) * (∑ u ∈ V, Real.log (Ideal.absNorm u.maximalIdeal.asIdeal) + _)
          ≤ G m * (S.ω.restricted_log_height_good_points_derivations z + (∑ i, polynomial_log_height (σ i) + ∑ a, ∑ b, ∑ l, polynomial_log_height (c a b l))) :=
            mul_le_mul_of_nonneg_left (add_le_add h_approx_bound_8 le_rfl) (Nat.cast_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast wronskian_valuation_bounds_2) (add_nonneg hbc hB)
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast term_rpkfem) hd

end valuation_height_bounds_4.derivation_height_main
