module
public import Proofs.dual_height_implication
public import Proofs.prime_index_and_dual_height
public import Proofs.domain_integrality

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems
open Filter AlgebraicGeometry Dual

namespace is_convex_comb_tag

theorem galois_character_fixed_field_equiv (hPL : embedding_structure_sieve_bilinear_intersection_axioms) {K : Type} [Field K] {A : proper_integral_group_scheme K} {i : K →+* ℂ}
    {P : A.morphism_group i} {χ : A.function_field_adjoin →+* ℂ} (hP : prime_avoids_spec_image P χ) (σ : ℂ →+* ℂ) (h : σ.comp i = i) :
    A.morphism_group_map σ h P = P ↔ σ.comp χ = χ := by
  have h_witness_101 := ((hPL K ℂ A i).2.2.2 ℂ σ i h).2 P χ hP
  constructor
  · intro he
    rw [he] at h_witness_101
    exact ((hPL K ℂ A i).2.1 P χ hP).2 _ h_witness_101
  · intro he
    rw [he] at h_witness_101
    exact ((hPL K ℂ A i).1 χ ((hPL K ℂ A i).2.1 P χ hP).1).unique h_witness_101 hP

variable {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}

theorem scalar_mul_linearity_of (c : ℚ) (q : Fin g ⊕ Fin g → ℚ) : (c : ℂ) • affine_transform τ q = affine_transform τ fun j => c * q j := by
  simp only [affine_transform, ← Matrix.mulVec_smul]
  congr 1
  funext j
  simp

theorem additive_galois_character_theta_congruence_2 (q q' : Fin g ⊕ Fin g → ℚ) : affine_transform τ (fun j => q j + q' j) = affine_transform τ q + affine_transform τ q' := by
  simp only [affine_transform, ← Matrix.mulVec_add]
  congr 1
  funext j
  simp

theorem additive_galois_character_theta_congruence_3 {M : ℕ} {p p' : Fin g → ℂ} (h : star_analytic_gauge_data τ M p) (h' : star_analytic_gauge_data τ M p') :
    star_analytic_gauge_data τ M (p + p') := by
  obtain ⟨n, rfl⟩ := h
  obtain ⟨n', rfl⟩ := h'
  refine ⟨n + n', ?_⟩
  rw [← additive_galois_character_theta_congruence_2]
  congr 1
  funext j
  simp only [Pi.add_apply]
  push_cast
  ring

theorem divisor_2 {m M : ℕ} (hmM : m ∣ M) {p : Fin g → ℂ} (h : star_analytic_gauge_data τ M p) : star_analytic_gauge_data τ m p := by
  obtain ⟨k, rfl⟩ := hmM
  obtain ⟨n, rfl⟩ := h
  refine ⟨fun j => k * n j, ?_⟩
  congr 1
  funext j
  push_cast
  ring

theorem level_four_scaling {M : ℕ} {p : Fin g → ℂ} (h : star_analytic_gauge_data τ M p) : star_analytic_gauge_data τ 4 ((4 : ℂ) • p) := by
  obtain ⟨n, rfl⟩ := h
  refine ⟨fun j => M * n j, ?_⟩
  have := scalar_mul_linearity_of (τ := τ) 4 fun j => (M : ℚ) * n j
  push_cast at this ⊢
  rw [this]

theorem level_one_scaling (m : ℕ) {p : Fin g → ℂ} (h : star_analytic_gauge_data τ 1 p) : star_analytic_gauge_data τ m (m • p) := by
  obtain ⟨n, rfl⟩ := h
  refine ⟨n, ?_⟩
  have := scalar_mul_linearity_of (τ := τ) (m : ℚ) fun j => ((1 : ℕ) : ℚ) * n j
  rw [← Nat.cast_smul_eq_nsmul ℂ]
  push_cast at this ⊢
  rw [this]
  congr 1
  funext j
  ring

theorem level_four_to_one {w w' : Fin g → ℂ} (h : star_analytic_gauge_data τ 4 ((4 : ℂ) • w - (4 : ℂ) • w')) :
    star_analytic_gauge_data τ 1 (w - w') := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, smul_right_injective (Fin g → ℂ) (by norm_num : (4 : ℂ) ≠ 0) ?_⟩
  have := scalar_mul_linearity_of (τ := τ) 4 fun j => ((1 : ℕ) : ℚ) * n j
  simp only
  rw [smul_sub, hn]
  push_cast at this ⊢
  rw [this]
  congr 1
  funext j
  ring

variable [Algebra dual_algebraic_closure_Q ℂ]

theorem from_proportionality {M : ℕ} (kernel_nonzero : ∀ z, theta_series_with_shift_gaussian_theta_transformations_3 M τ z ≠ 0)
    (hper : ∀ z w, (∃ κ : ℂ, theta_series_with_shift_gaussian_theta_transformations_3 M τ z = κ • theta_series_with_shift_gaussian_theta_transformations_3 M τ w) ↔ star_analytic_gauge_data τ M (z - w))
    {σ : ℂ ≃ₐ[dual_algebraic_closure_Q] ℂ} {z w w' : Fin g → ℂ} (h : row_op_closed_property τ M σ z w) (h' : row_op_closed_property τ M σ z w') :
    star_analytic_gauge_data τ M (w - w') := by
  obtain ⟨κ, hκ⟩ := h
  obtain ⟨κ', hκ'⟩ := h'
  have h_nonneg_expression : κ ≠ 0 := by
    rintro rfl
    apply kernel_nonzero z
    funext c
    have := congrFun hκ c
    simp only [zero_smul, Pi.zero_apply] at this
    exact (map_eq_zero_iff σ σ.injective).1 this
  refine (hper w w').1 ⟨κ⁻¹ * κ', ?_⟩
  rw [mul_smul, ← hκ', hκ, smul_smul, inv_mul_cancel₀ h_nonneg_expression, one_smul]

theorem sigma_commutes_with_isogeny_map {M : ℕ} {K : Type} [Field K] {A : proper_integral_group_scheme K} {a : K →+* dual_algebraic_closure_Q} {m : ℕ}
    {u : (Fin g → ℂ) →+ A.morphism_group ((algebraMap dual_algebraic_closure_Q ℂ).comp a)} (hU : dense_kernel_structure A a τ m u) (hm : 0 < m)
    (hmM : m ∣ M) (h_theta_nonzero_2 : ∀ z, theta_series_with_shift_gaussian_theta_transformations_3 M τ z ≠ 0)
    (h_theta_equiv : ∀ z w, (∃ κ : ℂ, theta_series_with_shift_gaussian_theta_transformations_3 M τ z = κ • theta_series_with_shift_gaussian_theta_transformations_3 M τ w) ↔ star_analytic_gauge_data τ M (z - w))
    (h_theta_nonzero : ∀ z, theta_series_with_shift_gaussian_theta_transformations_3 4 τ z ≠ 0)
    (h_equiv_iff : ∀ z w, (∃ κ : ℂ, theta_series_with_shift_gaussian_theta_transformations_3 4 τ z = κ • theta_series_with_shift_gaussian_theta_transformations_3 4 τ w) ↔ star_analytic_gauge_data τ 4 (z - w))
    (σ : ℂ ≃ₐ[dual_algebraic_closure_Q] ℂ) (row_op_closed : ∀ z, ∃ w, row_op_closed_property τ M σ z w)
    (hsum : ∀ z₁ z₂ w₁ w₂, row_op_closed_property τ M σ z₁ w₁ → row_op_closed_property τ M σ z₂ w₂ → row_op_closed_property τ M σ (z₁ + z₂) (w₁ + w₂))
    (h_house_bound_3 : ∀ z w, row_op_closed_property τ M σ z w → row_op_closed_property τ 4 σ ((4 : ℂ) • z) ((4 : ℂ) • w))
    (h : (σ : ℂ →+* ℂ).comp ((algebraMap dual_algebraic_closure_Q ℂ).comp a) = (algebraMap dual_algebraic_closure_Q ℂ).comp a)
    {z w : Fin g → ℂ} (hzw : row_op_closed_property τ M σ z w) : A.morphism_group_map (σ : ℂ →+* ℂ) h (u z) = u w := by
  choose W hW using row_op_closed
  have h_forall_b_y : ∀ p, star_analytic_gauge_data τ m p → u p = 0 := hU.high
  have h_row_op_invariance : ∀ z w, row_op_closed_property τ M σ z w → u w = u (W z) := fun z w h' => by
    rw [← sub_eq_zero, ← map_sub]
    exact h_forall_b_y _ (divisor_2 hmM (from_proportionality h_theta_nonzero_2 h_theta_equiv h' (hW z)))
  let D : (Fin g → ℂ) →+ A.morphism_group ((algebraMap dual_algebraic_closure_Q ℂ).comp a) :=
    AddMonoidHom.mk' (fun z => A.morphism_group_map (σ : ℂ →+* ℂ) h (u z) - u (W z)) fun z₁ z₂ => by
      simp only [map_add]
      rw [← h_row_op_invariance _ _ (hsum _ _ _ _ (hW z₁) (hW z₂)), map_add]
      abel
  have hD : ∀ z, m • D z = 0 := fun z => by
    obtain ⟨w', hw', h4⟩ := hU.existence_of_bilinear_forms σ h z
    have hp : star_analytic_gauge_data τ 1 (w' - W z) :=
      level_four_to_one (from_proportionality h_theta_nonzero h_equiv_iff h4 (h_house_bound_3 _ _ (hW z)))
    show m • (A.morphism_group_map (σ : ℂ →+* ℂ) h (u z) - u (W z)) = 0
    rw [hw', ← map_sub, ← map_nsmul]
    exact h_forall_b_y _ (level_one_scaling m hp)
  have hD0 : D z = 0 := by
    have hz : z = m • ((m : ℂ)⁻¹ • z) := by
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hm.ne'), one_smul]
    rw [hz, map_nsmul]
    exact hD _
  have : A.morphism_group_map (σ : ℂ →+* ℂ) h (u z) - u (W z) = 0 := hD0
  rw [sub_eq_zero] at this
  rw [this, h_row_op_invariance z w hzw]

end is_convex_comb_tag

open is_convex_comb_tag in
public theorem correlation_vanishing_implies_convex_comb : correlation_vanishing_implies_convex_comb_tag := by
  intro hF hPL _ g M hM τ hEven hAlg E _ _ x hx K _ _ A a m u hU hmM
  have l_prime_exists := hF.algebraic_closure_uniqueness_instance
  haveI : NeZero (M ^ 2) := ⟨by positivity⟩
  obtain ⟨Θ, hΘ⟩ := hF.dual_theta_existence_property g M hM τ hEven hAlg E x hx
  obtain ⟨ν, obtain_nu⟩ := hF.dual_theta_fixed_point_automorphism_property g M hM τ hEven hAlg E x hx Θ hΘ
  obtain ⟨G, -, -, g_bound, -⟩ := hF.dual_theta_lattice_decomposition_property g M hM τ hEven hAlg E x hx Θ u.ker hΘ hU.low
    fun z hz => hU.high z (divisor_2 hmM hz)
  obtain ⟨fix, -⟩ := hF.dual_prop_13 E _ Θ
  obtain ⟨F, h_intro_var_54⟩ := fix G
  obtain ⟨k, -⟩ := alg_hom_factorization_through_range F.val ν fun y => (h_intro_var_54 _).2 fun c _ => obtain_nu c y
  obtain ⟨h_theta_nonzero_2, h_theta_equiv, h_component_5, -⟩ := hF.theta_analytic_properties_instance g M hM τ hEven hAlg
  obtain ⟨h_theta_nonzero, h_equiv_iff, -⟩ := hF.theta_analytic_properties_instance g 4 (by norm_num) τ ⟨2, rfl⟩ hAlg
  obtain ⟨h_special_derivation, const_fn_bound⟩ := hF.build_monic_poly g M hM τ hEven hAlg E x hx
  obtain ⟨valuation_char, -, -⟩ := hF.dual_number_field_ring_homomorphism_property K A ((algebraMap dual_algebraic_closure_Q ℂ).comp a)
  have hm : 0 < m := Nat.pos_of_dvd_of_pos hmM hM
  have hsum : ∀ σ z₁ z₂ w₁ w₂, row_op_closed_property τ M σ z₁ w₁ → row_op_closed_property τ M σ z₂ w₂ → row_op_closed_property τ M σ (z₁ + z₂) (w₁ + w₂) := by
    intro σ z₁ z₂ w₁ w₂ h₁ h₂
    let T : (Bool → Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ) :=
      { toFun := fun v => v false + v true
        map_add' := fun v v' => by simp only [Pi.add_apply]; abel
        map_smul' := fun c v => by simp only [Pi.smul_apply, smul_add, RingHom.id_apply] }
    exact hF.product_admissibility_scheme_instance g M hM τ hEven hAlg g M τ Bool T hM hEven hAlg
      (fun v ratio_le_sum_cross => additive_galois_character_theta_congruence_3 (ratio_le_sum_cross false) (ratio_le_sum_cross true)) σ (fun b => bif b then z₂ else z₁)
      (fun b => bif b then w₂ else w₁) (fun b => by cases b; exacts [h₁, h₂])
  have h_house_bound_3 : ∀ σ z w, row_op_closed_property τ M σ z w → row_op_closed_property τ 4 σ ((4 : ℂ) • z) ((4 : ℂ) • w) := by
    intro σ z w h
    let T : (Unit → Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ) :=
      { toFun := fun v => (4 : ℂ) • v ()
        map_add' := fun v v' => smul_add _ _ _
        map_smul' := fun c v => by simp only [Pi.smul_apply, RingHom.id_apply]; exact smul_comm _ _ _ }
    exact hF.product_admissibility_scheme_instance g M hM τ hEven hAlg g 4 τ Unit T (by norm_num) ⟨2, rfl⟩ hAlg
      (fun v ratio_le_sum_cross => level_four_scaling (ratio_le_sum_cross ())) σ (fun _ => z) (fun _ => w) (fun _ => h)
  have hσ : ∀ σ : ℂ ≃ₐ[dual_algebraic_closure_Q] ℂ, (σ : ℂ →+* ℂ).comp ((algebraMap dual_algebraic_closure_Q ℂ).comp a) = (algebraMap dual_algebraic_closure_Q ℂ).comp a :=
    fun σ => RingHom.ext fun c => by simp
  have hgen : ∀ᶠ z in residual (Fin g → ℂ), (∃ ev : E →ₐ[dual_algebraic_closure_Q] ℂ, theta_evaluation_condition τ x z ev) ∧
      ∀ O : A.toOver.left.Opens, Nonempty O → ⊤ ≤ (Additive.toMul (u z)).left ⁻¹ᵁ O := by
    refine Filter.Eventually.and ?_ ?_
    · rw [← (Homeomorph.funUnique Unit (Fin g → ℂ)).residual_map_eq]
      exact Filter.eventually_map.2 ((const_fn_bound Unit).mono fun z ⟨ev, ratio_le_sum_cross, _⟩ => ⟨ev (), ratio_le_sum_cross ()⟩)
    · haveI := valuation_char
      refine eventually_countable_forall.2 fun O => ?_
      by_cases hO : Nonempty O
      · exact (hU.dense O hO).mono fun z hz _ => hz
      · exact Filter.Eventually.of_forall fun z h => absurd h hO
  obtain ⟨z, ⟨ev, ratio_le_sum_cross⟩, hd⟩ := (dense_of_mem_residual hgen).nonempty
  obtain ⟨χ, hχ⟩ := (hPL K ℂ A ((algebraMap dual_algebraic_closure_Q ℂ).comp a)).2.2.1 (u z) hd
  have char_comp_eq_lift := ((hPL K ℂ A ((algebraMap dual_algebraic_closure_Q ℂ).comp a)).2.1 (u z) χ hχ).1
  let e : F →ₐ[dual_algebraic_closure_Q] ℂ := ev.comp F.val
  have hinj : Function.Injective e := (e : F →+* ℂ).injective
  haveI : Countable E := h_special_derivation
  haveI : Countable F := Function.Injective.countable (F.val : F →+* E).injective
  have key : ∀ σ : ℂ ≃ₐ[dual_algebraic_closure_Q] ℂ, (σ : ℂ →+* ℂ).comp χ = χ ↔ ∀ f, σ (e f) = e f := fun σ => by
    obtain ⟨w, hw⟩ := h_component_5 σ z
    have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions := sigma_commutes_with_isogeny_map hU hm hmM h_theta_nonzero_2 h_theta_equiv h_theta_nonzero h_equiv_iff σ (h_component_5 σ) (hsum σ) (h_house_bound_3 σ) (hσ σ) hw
    have h1 : (σ : ℂ →+* ℂ).comp χ = χ ↔ w - z ∈ u.ker := by
      rw [← galois_character_fixed_field_equiv hPL hχ (σ : ℂ →+* ℂ) (hσ σ), map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
    refine h1.trans ((hF.dual_theta_galois_characterization_property g M hM τ hEven hAlg E x hx Θ (· ∈ u.ker) G z ev σ w hΘ g_bound ratio_le_sum_cross hw).symm.trans ?_)
    constructor
    · intro h f
      exact h (F.val f) ((h_intro_var_54 (F.val f)).1 ⟨f, rfl⟩)
    · intro h y hy
      obtain ⟨f, rfl⟩ := (h_intro_var_54 y).2 hy
      exact h f
  have hrange : ∀ y, χ y ∈ e.range := fun y =>
    (AlgHom.mem_range e).2 ((l_prime_exists F e).1 (χ y) fun σ sigma_2 => RingHom.congr_fun ((key σ).2 sigma_2) y)
  let ψ : A.function_field_adjoin →+* F :=
    (AlgEquiv.ofInjective e hinj).symm.toAlgHom.toRingHom.comp (χ.codRestrict e.range hrange)
  have he : ∀ y, e (ψ y) = χ y := fun y => by
    rw [← AlgEquiv.ofInjective_apply e hinj (ψ y)]
    show ((AlgEquiv.ofInjective e hinj) ((AlgEquiv.ofInjective e hinj).symm ⟨χ y, hrange y⟩) : ℂ) = χ y
    rw [AlgEquiv.apply_symm_apply]
  have hcomp : ψ.comp (algebraMap K A.function_field_adjoin) = (algebraMap dual_algebraic_closure_Q F).comp a := by
    refine RingHom.ext fun c => hinj ?_
    change e (ψ (algebraMap K A.function_field_adjoin c)) = e (algebraMap dual_algebraic_closure_Q F (a c))
    rw [he, AlgHom.commutes]
    exact RingHom.congr_fun char_comp_eq_lift c
  have hadj : IntermediateField.adjoin dual_algebraic_closure_Q (Set.range ψ) = ⊤ := by
    refine eq_top_iff.2 fun f _ => ?_
    set Φ := IntermediateField.adjoin dual_algebraic_closure_Q (Set.range ψ)
    haveI : Countable Φ := Subtype.countable
    obtain ⟨φ, hφ⟩ := (l_prime_exists Φ (e.comp Φ.val)).1 (e f) fun σ h_phi_5 => by
      have hfix : (σ : ℂ →+* ℂ).comp χ = χ := RingHom.ext fun y => by
        have := h_phi_5 ⟨ψ y, IntermediateField.subset_adjoin _ _ ⟨y, rfl⟩⟩
        simp only [AlgHom.comp_apply, IntermediateField.val_mk, he] at this
        exact this
      exact (key σ).1 hfix f
    have : (φ : F) = f := hinj hφ
    exact this ▸ φ.2
  have h_forall_i_4 := hF.dual_property_3 K A.function_field_adjoin F a ψ
    (fun y hy => bounded_height_framework_2.gaussian_theta_transformations.integrality_range_property_theorem K A y hy) hcomp hadj
  refine ⟨F, inferInstance, inferInstance, ψ, F.val, ⟨h_forall_i_4, ⟨k⟩, fun z' eval2_vanishing_specialized hv' => ?_⟩⟩
  obtain ⟨σ, witt_eval_invariant⟩ := (l_prime_exists E ev).2 eval2_vanishing_specialized
  have alg_hom_result : row_op_closed_property τ M σ z z' := by
    refine ((hF.dual_uniqueness_and_galois_instance g M hM τ hEven hAlg E x hx z ev ratio_le_sum_cross).2.1 σ z').2 ?_
    have hc : (σ : ℂ →ₐ[dual_algebraic_closure_Q] ℂ).comp ev = eval2_vanishing_specialized := AlgHom.ext witt_eval_invariant
    rwa [hc]
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions := sigma_commutes_with_isogeny_map hU hm hmM h_theta_nonzero_2 h_theta_equiv h_theta_nonzero h_equiv_iff σ (h_component_5 σ) (hsum σ) (h_house_bound_3 σ) (hσ σ) alg_hom_result
  have hP := ((hPL K ℂ A ((algebraMap dual_algebraic_closure_Q ℂ).comp a)).2.2.2 ℂ (σ : ℂ →+* ℂ) _ (hσ σ)).2 (u z) χ hχ
  rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions] at hP
  convert hP using 1
  ext y
  show eval2_vanishing_specialized (F.val (ψ y)) = σ (χ y)
  rw [← he y]
  exact (witt_eval_invariant _).symm

end bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems
