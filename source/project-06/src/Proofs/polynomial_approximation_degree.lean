module
public import Proofs.transcendence_growth_bounds
import Proofs.kahler_diff_module_rank
import Proofs.mv_polynomial_l1_norm
import Proofs.quartic_growth_bounds

@[expose] public section

namespace bounded_height_framework.transcendence_height_bound_framework

open bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.polynomial_l1_norm_height bounded_height_framework.height_bound_valuation_framework bounded_height_framework.transcendence_degree_height_bounds bounded_height_framework.transcendence_height_bound_framework.quartic_growth_bounds
open AlgebraicGeometry CategoryTheory NumberField Module MvPolynomial bounded_height_framework.V.extended_scheme_height_properties.V_structure diophantine_approximation_height_bounds

private theorem aeval_smul_homogeneous_polynomial_coefficient_bounds_3 {σ F : Type} [Finite σ] [Field F]
    {g : MvPolynomial σ ℤ} {n : ℕ} (hg : g.IsHomogeneous n) (c : F) (y : σ → F) :
    aeval (c • y) g = c ^ n * aeval y g := by
  have := Fintype.ofFinite σ
  rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have total_coeff_degree : ∑ i, e i = n := by
    rw [← hg (mem_support_iff.mp he), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, total_coeff_degree]
  ring

private theorem pair_invariant_under_smul (P : diophantine_approximation_height_bounds.Pair) {F : Type} [Field F] [NumberField F]
    (y : Fin (P.M + 1) → F) {c : F} (hc : c ≠ 0) :
    P.height_from_valuations (c • y) = P.height_from_valuations y := by
  unfold diophantine_approximation_height_bounds.Pair.height_from_valuations
  congr 1
  refine finsum_congr fun v => ?_
  have boolean_component_weight : (0 : WithZero (Multiplicative ℤ)) < v.valuation F c :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hc)
  have key : (∀ j, ∃ b, v.valuation F (aeval (c • y) (P.g j)) <
      v.valuation F ((c • y) b) ^ P.deg j) ↔
      (∀ j, ∃ b, v.valuation F (aeval y (P.g j)) < v.valuation F (y b) ^ P.deg j) := by
    refine forall_congr' fun j => exists_congr fun b => ?_
    rw [aeval_smul_homogeneous_polynomial_coefficient_bounds_3 (P.homogeneous j), Pi.smul_apply, smul_eq_mul, map_mul,
      map_mul, map_pow, mul_pow]
    exact mul_lt_mul_iff_right₀ (pow_pos boolean_component_weight _)
  rw [key]

private theorem germ_const_maps_to_constant {k : Type} [Field k] (V : V_structure k)
    (x : V.X) (c : k) :
    algebraMap (V.X.presheaf.stalk x) V.K (V.X.presheaf.germ ⊤ x trivial (V.const c)) =
      algebraMap k V.K c := by
  rw [V.algebraMap_eq, RingHom.algebraMap_toAlgebra]
  simp only [const]
  have h := V.X.presheaf.germ_stalkSpecializes_apply (U := ⊤) (y := x) trivial
    ((genericPoint_spec V.X).specializes trivial)
    (((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ V.toBase.appTop).hom c)
  exact h.trans rfl

private theorem aeval_ring_hom_commute_growth_function_integral_condition {σ A B : Type} [CommRing A] [CommRing B] (ρ : A →+* B) (c : σ → A)
    (f : MvPolynomial σ ℤ) : aeval (fun j => ρ (c j)) f = ρ (aeval c f) := by
  induction f using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem eval_vanishes_monotone {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e')
    (ht : has_small_degree_annihilator e t) : has_small_degree_annihilator e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, integrality_degree_monotone_polynomial_homogenization_lift h hb, hz⟩

private theorem property_monotone_degree_transcendence_basis_existence_3_3 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K}
    (h : g ≤ g') (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x :=
  eval_vanishes_monotone h hx

private theorem pair_bound_monotone {g g' : ℕ} {P : diophantine_approximation_height_bounds.Pair} {T : Fin P.n → Fin (P.M + 1)}
    (h : g ≤ g') (hP : pair_good_condition g P T) : pair_good_condition g' P T :=
  ⟨hP.1.trans h, hP.2.1, fun b => property_monotone_degree_transcendence_basis_existence_3_3 h (hP.2.2.1 b),
    fun j => integrality_degree_monotone_polynomial_homogenization_lift h (hP.2.2.2 j)⟩

private theorem coordinate_ratio_formula {k : Type} [Field k] [NumberField k]
    (V : V_structure k) (θ : 𝓞 k) (i : Fin (V.M + 1)) :
    V.normalized_coordinate_vector θ (double_index_embedding i) = V.coord i / V.coord 0 := by
  have e1 : (2 * i.val) / 2 = i.val := by omega
  have e2 : (2 * i.val) % 2 = 0 := by omega
  simp [normalized_coordinate_vector, interleave_theta_powers, double_index_embedding, e1, e2]

private theorem eval_theta_at_one_eq_algebra_map {k : Type} [Field k] [NumberField k]
    (V : V_structure k) (θ : 𝓞 k) :
    V.normalized_coordinate_vector θ ⟨1, by omega⟩ = algebraMap k V.K (θ : k) := by
  simp [normalized_coordinate_vector, interleave_theta_powers, div_self (V.elem_map_nonzero 0)]


private theorem exists_stalk_sections_matching_residue {k : Type} [Field k] [NumberField k] {V : V_structure k}
    {F : Type} [Field F] [Algebra k F] (θ : 𝓞 k) (P : V.pointed_stalk_hom F) {y : Fin (V.M + 1) → F}
    (hy : projective_coordinate_condition P V.coord y) (hy0 : y 0 ≠ 0) :
    ∃ c : Fin (2 * V.M + 1 + 1) → V.X.presheaf.stalk P.pt,
      (∀ j, algebraMap _ V.K (c j) = V.normalized_coordinate_vector θ j) ∧
      ∀ j, P.iso ((V.X.residue P.pt).hom (c j)) = (y 0)⁻¹ * interleave_theta_powers V.M θ y j := by
  obtain ⟨w, b, hw, hb, -, hyb⟩ := hy
  have hunit : IsUnit (b 0) := by
    by_contra h
    apply hy0
    rw [hyb 0]
    have : (V.X.residue P.pt).hom (b 0) = 0 :=
      (IsLocalRing.residue_eq_zero_iff (b 0)).mpr ((IsLocalRing.mem_maximalIdeal _).mpr h)
    rw [this, map_zero]
  have corollary_Q : algebraMap _ V.K (b 0) ≠ 0 := (hunit.map _).ne_zero
  have h_ratio_in_oval : ∀ i, V.coord i / V.coord 0 =
      algebraMap _ V.K (b i) / algebraMap _ V.K (b 0) := by
    intro i; rw [hb i, hb 0, smul_eq_mul, smul_eq_mul, mul_div_mul_right _ _ hw]
  refine ⟨fun j => b ⟨j / 2, by have := j.isLt; omega⟩ * ↑hunit.unit⁻¹ *
      V.X.presheaf.germ ⊤ P.pt trivial (V.const (θ : k)) ^ (j.val % 2), fun j => ?_, fun j => ?_⟩
  · simp only [map_mul, map_pow, germ_const_maps_to_constant, normalized_coordinate_vector, interleave_theta_powers, h_ratio_in_oval, map_units_inv,
      IsUnit.unit_spec]
    rw [div_eq_mul_inv]
  · have hρ : ∀ s, P.iso ((V.X.residue P.pt).hom s) =
        (P.iso.toRingHom.comp (V.X.residue P.pt).hom) s := fun s => rfl
    rw [hρ, map_mul, map_mul, map_pow, map_units_inv, IsUnit.unit_spec, ← hρ, ← hρ, ← hρ,
      P.forall_c_property, ← hyb, ← hyb, interleave_theta_powers]
    ring


private theorem height_bound_main_diophantine (group_convolution_form : derivations_injective_exterior_pairing_kahler_differential_scheme_theory_2) (hoff : nonvanishing_polynomial_existence_kahler_differential_scheme_theory)
    (nonvanishing_log_representation : evaluation_bound_from_divisor) (hconst : aeval_option_coeq_lemmas) (house_zero_eq_zero_house_function_and_theta_polynomials : eval_rename_tower_bounds) (hgen : growth_bound_with_exponential_prop)
    (hcomp : height_inequality_with_homogeneous fun g => g * height_bound_algebraic_number_theory_minkowski_3 g) (g : ℕ) {k : Type} [Field k]
    [NumberField k] {V : V_structure k} {D : V.X.IdealSheafData} (d : V.IdealSheafDataStructure D)
    (T : Fin V.dim → Fin (V.M + 1)) {a N : ℕ} {ω : Fin (N + 1) → ⋀[V.K]^V.dim Ω[V.K⁄k]}
    (hD : is_regular_embedding D) (hω : ∀ i, V.ideal_sheaf_vanishing_condition D a (ω i)) (ha : a ≤ g)
    (log_height_upper_bound_height_bounds_and_monotonicity : differential_form_condition_kahler_differential_scheme_theory_2 g d T ω)
    {F : Type} [Field F] [NumberField F] [Algebra k F] (P : V.pointed_stalk_hom F) (hP : P.pt ∉ D.support)
    {y : Fin (V.M + 1) → F} {z : Fin (N + 1) → F} (hy : projective_coordinate_condition P V.coord y)
    (hz : projective_coordinate_condition P ω z) (hy0 : y 0 ≠ 0) :
    ∃ (f : Fin (N + 1) → V.K) (p : Fin (N + 1) → MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ)
      (q : V.K) (y' : Fin (2 * V.M + 1 + 1) → F),
      height_bound_counting_lift.good_index_and_degree_bound (4 * (g + 1) ^ 2) d.to_pair (fun l => double_index_embedding (T l)) 1 a f ∧
      (∀ i, d.to_pair.decomposition_property 1 a (f i)) ∧ (∀ i, main_estimates_and_descent (4 * (g + 1) ^ 2) (p i)) ∧
      (∀ i, q * f i = aeval d.to_pair.x (p i)) ∧ zero_preserving_map d.to_pair.x y' ∧
      (y' ∘ fun l => double_index_embedding (T l)) = (fun l => y (T l) / y 0) ∧
      (has_small_degree_annihilator (sub_fin_succ 2 (10 ^ 6 * (4 * (g + 1) ^ 2 + 1))) (fun l => y (T l) / y 0) ∨
        Height.logHeight (fun i => aeval y' (p i)) = Height.logHeight z) ∧
      d.to_pair.height_from_valuations y' = d.to_pair.height_from_valuations (interleave_theta_powers V.M d.θ y) ∧
      Height.logHeight y' = Height.logHeight (interleave_theta_powers V.M d.θ y) ∧
      (finrank ℚ k : ℝ) * d.to_pair.height_from_valuations (interleave_theta_powers V.M d.θ y) ≤
        V.normalized_height_sum D y + ((g * height_bound_algebraic_number_theory_minkowski_3 g : ℕ) : ℝ) ∧
      Height.logHeight (interleave_theta_powers V.M d.θ y) ≤
        Height.logHeight y + ((g * height_bound_algebraic_number_theory_minkowski_3 g : ℕ) : ℝ) * finrank k F ∧
      finrank ℚ k ≤ g ∧ |discr k| ≤ height_bound_algebraic_number_theory_minkowski_3 g := by
  classical
  have h_param_bound_4 : N + 1 ≤ g := log_height_upper_bound_height_bounds_and_monotonicity.2.1
  have hM : 2 * V.M + 1 + d.r ≤ g := log_height_upper_bound_height_bounds_and_monotonicity.1.1
  have hn : V.dim ≤ g + 1 := by
    have hinj := (log_height_upper_bound_height_bounds_and_monotonicity.1.2.1.injective).of_comp
    have := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin] at this
    change V.dim ≤ 2 * V.M + 1 + 1 at this
    omega
  set x := V.normalized_coordinate_vector d.θ with hx
  obtain ⟨E, hE, h_injective_10⟩ := group_convolution_form k V.K V.dim (kaehler_dim_equals_module_dim_kahler_differential_scheme_theory_3 k V) d.shift_deriv
  choose h_log_height_2 h_valuation_ctrl h_mono_2 using log_height_upper_bound_height_bounds_and_monotonicity.2.2
  choose le_add_dup nb hna hnb hnab_bound hnab using h_valuation_ctrl
  set W := exteriorPower.ιMulti V.K V.dim
    (fun l => KaehlerDifferential.D k V.K (V.coord (T l) / V.coord 0)) with hW
  have h_omega_eval : ∀ i, E (ω i) = h_log_height_2 i * E W := fun i => by rw [h_mono_2 i, map_smul, smul_eq_mul]
  obtain ⟨w, α, hw, hα, ⟨i₁, hi₁⟩, h_z_pow_eq_2⟩ := hz
  have omega_bound : ω i₁ ≠ 0 := by rw [hα i₁]; exact smul_ne_zero (hi₁.map _).ne_zero hw
  have h_eval_ne_zero_2 : E (ω i₁) ≠ 0 := fun h => omega_bound (h_injective_10 (h.trans (map_zero E).symm))
  have left_kernel_of_one_minus_eps : E W ≠ 0 := fun h => h_eval_ne_zero_2 (by rw [h_omega_eval, h, mul_zero])
  have hu : ∀ l, x (double_index_embedding (T l)) ≠ 0 := fun l => V.normalized_coord_nonzero d.θ d.theta_ne_zero _
  have length_le_diam : d.to_pair.determinant_ratio (d.to_pair.x ∘ fun l => double_index_embedding (T l)) =
      (∏ l, x (double_index_embedding (T l)))⁻¹ * E W := by
    rw [hW, hE, ← Finset.prod_inv_distrib, ← Matrix.det_mul_column]
    change (Matrix.of fun i j => d.shift_deriv j (x (double_index_embedding (T i))) / x (double_index_embedding (T i))).det = _
    congr 1
    ext i j
    simp only [Matrix.of_apply, hx, coordinate_ratio_formula]
    rw [div_eq_inv_mul]
  set q := (∏ i, aeval x (nb i)) / E W with hq_def
  have zero_character_bounded_denominator : q ≠ 0 := div_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hnab_bound i) left_kernel_of_one_minus_eps
  set p : Fin (N + 1) → MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ :=
    fun i => le_add_dup i * ∏ j ∈ Finset.univ.erase i, nb j with poly_map_exists
  have hq : ∀ i, q * E (ω i) = aeval x (p i) := by
    intro i
    have h1 : q * (h_log_height_2 i * E W) = (∏ j, aeval x (nb j)) * h_log_height_2 i := by
      rw [hq_def]; field_simp
    rw [h_omega_eval, h1, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), poly_map_exists]
    simp only [map_mul, map_prod]
    rw [← hnab i]
    ring
  have hp : ∀ i, main_estimates_and_descent (4 * (g + 1) ^ 2) (p i) := by
    intro i
    refine integrality_degree_monotone_polynomial_homogenization_lift ?_ (product_degree_bound_homogenization_degree_bounds_2 (hna i) (mv_poly_degree_prod _ nb fun j _ => hnb j))
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel]
    have : N * g ≤ g * g := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have h_witness_44 : height_bound_counting_lift.good_index_and_degree_bound (4 * (g + 1) ^ 2) d.to_pair (fun l => double_index_embedding (T l)) 1 a
      fun i => E (ω i) := by
    refine ⟨pair_bound_monotone (by nlinarith) log_height_upper_bound_height_bounds_and_monotonicity.1, by nlinarith, fun i => ?_⟩
    refine ⟨le_add_dup i * ∏ l, X (double_index_embedding (T l)), nb i,
      integrality_degree_monotone_polynomial_homogenization_lift ?_ (product_degree_bound_homogenization_degree_bounds_2 (hna i) (mv_poly_degree_prod _ _ fun l _ => mvpoly_variable_satisfies _)),
      integrality_degree_monotone_polynomial_homogenization_lift (by nlinarith) (hnb i), hnab_bound i, ?_⟩
    · rw [Finset.card_univ, Fintype.card_fin]
      nlinarith
    · have key : aeval x (nb i) * (E (ω i) / ((∏ l, x (double_index_embedding (T l)))⁻¹ * E W)) =
          aeval x (le_add_dup i * ∏ l, X (double_index_embedding (T l))) := by
        rw [h_omega_eval, map_mul, map_prod]
        simp only [aeval_X]
        rw [← hnab i]
        have H_product_rule : ∏ l, x (double_index_embedding (T l)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun l _ => hu l
        field_simp
        exact mul_comm _ _
      rw [pow_one, length_le_diam]
      exact key
  have h_extra_hypothesis_2 : ∀ i, d.to_pair.decomposition_property 1 a (E (ω i)) := fun i =>
    nonvanishing_log_representation k V D hD d E hE a (ω i) (hω i)
  obtain ⟨c, hc, h_teichmuller_mem⟩ := exists_stalk_sections_matching_residue d.θ P hy hy0
  set ρ : V.X.presheaf.stalk P.pt →+* F := P.iso.toRingHom.comp (V.X.residue P.pt).hom with hρ
  set y' : Fin (2 * V.M + 1 + 1) → F := fun j => ρ (c j) with h_y_def
  have hy' : y' = (y 0)⁻¹ • interleave_theta_powers V.M d.θ y := funext fun j => h_teichmuller_mem j
  have hcx : (fun j => algebraMap _ V.K (c j)) = x := funext hc
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ f : MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ,
      algebraMap _ V.K (aeval c f) = aeval x f := fun f => by rw [← aeval_ring_hom_commute_growth_function_integral_condition, hcx]
  have h_substitution_equiv : ∀ f : MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ, aeval x f = 0 →
      aeval y' f = 0 := by
    intro f hf
    have h0 : aeval c f = 0 :=
      IsFractionRing.injective _ V.K (by rw [homogeneous_form_eval_diophantine_approximation_main_2, map_zero]; exact hf)
    rw [h_y_def, aeval_ring_hom_commute_growth_function_integral_condition, h0, map_zero]
  have hspec : zero_preserving_map d.to_pair.x y' := h_substitution_equiv
  have hyT : (y' ∘ fun l => double_index_embedding (T l)) = fun l => y (T l) / y 0 := by
    funext l
    have e1 : (2 * (T l).val) / 2 = (T l).val := by omega
    have e2 : (2 * (T l).val) % 2 = 0 := by omega
    simp only [Function.comp_apply, hy', Pi.smul_apply, smul_eq_mul, interleave_theta_powers, double_index_embedding, e1,
      e2, pow_zero, mul_one]
    rw [div_eq_inv_mul]
  set s := aeval c (p i₁) * ↑hi₁.unit⁻¹ with h_sigma_over_sqrt_m
  have hα0 : algebraMap _ V.K (α i₁) ≠ 0 := (hi₁.map _).ne_zero
  have hs : algebraMap _ V.K s = q * E w := by
    rw [h_sigma_over_sqrt_m, map_mul, map_units_inv, IsUnit.unit_spec, homogeneous_form_eval_diophantine_approximation_main_2, ← hq, hα i₁, map_smul, smul_eq_mul]
    field_simp
  have hps : ∀ i, aeval c (p i) = α i * s := fun i =>
    IsFractionRing.injective _ V.K (by
      rw [homogeneous_form_eval_diophantine_approximation_main_2, ← hq, map_mul, hs, hα i, map_smul, smul_eq_mul]
      ring)
  have hpz : (fun i => aeval y' (p i)) = ρ s • z := by
    funext i
    rw [h_y_def, aeval_ring_hom_commute_growth_function_integral_condition, hps, map_mul, Pi.smul_apply, smul_eq_mul, h_z_pow_eq_2 i, mul_comm]
    rfl
  have p_j_eq_two_false : has_small_degree_annihilator (sub_fin_succ 2 (10 ^ 6 * (4 * (g + 1) ^ 2 + 1))) (fun l => y (T l) / y 0) ∨
      Height.logHeight (fun i => aeval y' (p i)) = Height.logHeight z := by
    by_cases h_last_bound : ρ s = 0
    · left
      have hp1 : aeval x (p i₁) ≠ 0 := by rw [← hq]; exact mul_ne_zero zero_character_bounded_denominator h_eval_ne_zero_2
      have h0 : aeval y' (p i₁) = 0 := by
        have := congrFun hpz i₁
        rw [Pi.smul_apply, h_last_bound, zero_smul] at this
        exact this
      rw [← hyT]
      exact house_zero_eq_zero_house_function_and_theta_polynomials (4 * (g + 1) ^ 2) V.K F V.dim (2 * V.M + 1 + 1) x (fun l => double_index_embedding (T l)) (p i₁) y'
        (by nlinarith) d.to_pair.adjoin_eq_top log_height_upper_bound_height_bounds_and_monotonicity.1.2.1 (fun l => property_monotone_degree_transcendence_basis_existence_3_3 (by nlinarith) (log_height_upper_bound_height_bounds_and_monotonicity.1.2.2.1 l))
        (hp i₁) hp1 hspec h0
    · right
      rw [hpz, Height.logHeight_smul_eq_logHeight _ h_last_bound]
  have h_bounded_alg_dep : has_small_degree_annihilator g (fun _ : Unit => algebraMap k V.K (d.θ : k)) := by
    refine hconst g V.K (Fin V.dim) (fun l => x (double_index_embedding (T l))) (algebraMap k V.K (d.θ : k)) log_height_upper_bound_height_bounds_and_monotonicity.1.2.1
      (Algebra.IsAlgebraic.isAlgebraic (d.θ : k)).algebraMap ?_
    rw [← eval_theta_at_one_eq_algebra_map V d.θ]
    exact log_height_upper_bound_height_bounds_and_monotonicity.1.2.2.1 ⟨1, by change 1 < 2 * V.M + 1 + 1; omega⟩
  have h_mul_le_pow : has_small_degree_annihilator g (fun _ : Unit => (d.θ : k)) := by
    obtain ⟨H, h0, hb, norm_nonneg_z⟩ := h_bounded_alg_dep
    refine ⟨H, h0, hb, (algebraMap k V.K).injective ?_⟩
    rw [map_zero, ← aeval_ring_hom_commute_growth_function_integral_condition]
    exact norm_nonneg_z
  obtain ⟨hκ, hdisc, -⟩ := hgen g k d.θ d.theta_ne_zero d.adjoin_theta_eq_top h_mul_le_pow
  obtain ⟨hc1, norm_inv_two_complex_le_one⟩ := hcomp g k V D d h_mul_le_pow F y (hoff k V D F P y hP hy)
    (fun h => hy0 (by rw [h]; rfl))
  refine ⟨fun i => E (ω i), p, q, y', h_witness_44, h_extra_hypothesis_2, hp, hq, hspec, hyT, p_j_eq_two_false, ?_, ?_, hc1, norm_inv_two_complex_le_one,
    hκ, hdisc⟩
  · rw [hy']
    exact pair_invariant_under_smul d.to_pair (interleave_theta_powers V.M d.θ y) (inv_ne_zero hy0)
  · rw [hy', Height.logHeight_smul_eq_logHeight _ (inv_ne_zero hy0)]


private theorem real_inequality_ratio_bound {bounded_integral_element_conjecture_hypothesis_coercions lattice_reindexing_linear_maps lie_embedding_existence matrix_product_identity_implication cubic_expansion_param c X ε ε' a κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r)
    (h_eps_sq_eq_one : ε' ≤ ε) (epsilon_minus_one_mem : ε' ≤ 1) (ha : 0 ≤ a) (hε0 : 0 ≤ ε') (h_elimination_bound : 0 ≤ lie_embedding_existence) (hc : 0 ≤ c)
    (htop : bounded_integral_element_conjecture_hypothesis_coercions / (κ * r) ≤ ((1 : ℕ) : ℝ) * matrix_product_identity_implication + (a + ε') * (lattice_reindexing_linear_maps / (κ * r)) + X)
    (htc : κ * matrix_product_identity_implication ≤ cubic_expansion_param + c) (hHs : lattice_reindexing_linear_maps ≤ lie_embedding_existence + c * r) :
    bounded_integral_element_conjecture_hypothesis_coercions / r ≤ cubic_expansion_param + (a + ε) * (lie_embedding_existence / r) + (κ * X + c + (a + 1) * c) := by
  have e1 : bounded_integral_element_conjecture_hypothesis_coercions / r = κ * (bounded_integral_element_conjecture_hypothesis_coercions / (κ * r)) := by field_simp
  have e2 : κ * (((1 : ℕ) : ℝ) * matrix_product_identity_implication + (a + ε') * (lattice_reindexing_linear_maps / (κ * r)) + X) =
      κ * matrix_product_identity_implication + (a + ε') * (lattice_reindexing_linear_maps / r) + κ * X := by
    field_simp
    ring
  have h1 := mul_le_mul_of_nonneg_left htop hκ.le
  rw [e2, ← e1] at h1
  have h3 : lattice_reindexing_linear_maps / r ≤ lie_embedding_existence / r + c := by
    rw [div_add' _ _ _ hr.ne', div_le_div_iff_of_pos_right hr]
    linarith
  have h_g3_fixed : (a + ε') * (lattice_reindexing_linear_maps / r) ≤ (a + ε') * (lie_embedding_existence / r) + (a + ε') * c := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left h3 (by linarith)
  have h4 : (a + ε') * (lie_embedding_existence / r) ≤ (a + ε) * (lie_embedding_existence / r) :=
    mul_le_mul_of_nonneg_right (by linarith) (div_nonneg h_elimination_bound hr.le)
  have h5 : (a + ε') * c ≤ (a + 1) * c := mul_le_mul_of_nonneg_right (by linarith) hc
  linarith


private theorem log_discriminant_upper_bound_kahler_differential_scheme_theory {k : Type} [Field k] [NumberField k] {c : ℕ}
    (h : |discr k| ≤ c) : Real.log |(discr k : ℝ)| ≤ c := by
  have hpos : (0 : ℝ) < |(discr k : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero k)
  have hc : |(discr k : ℝ)| ≤ c := by exact_mod_cast h
  linarith [Real.log_le_sub_one_of_pos hpos]

private theorem log_discriminant_nonneg_lift_growth_bounds (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(discr F : ℝ)| := by
  refine Real.log_nonneg ?_
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast h

private theorem reciprocal_quadratic_bound (g : ℕ) : 1 / (((4 * (g + 1) ^ 2 : ℕ) : ℝ) + 1) ≤ 1 / ((g : ℝ) + 1) := by
  have h : g ≤ 4 * (g + 1) ^ 2 := by nlinarith
  have h' : (g : ℝ) ≤ ((4 * (g + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast h
  gcongr

private theorem reciprocal_quadratic_le_one (g : ℕ) : 1 / (((4 * (g + 1) ^ 2 : ℕ) : ℝ) + 1) ≤ 1 := by
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg (4 * (g + 1) ^ 2) : (0 : ℝ) ≤ _)]

private theorem log_power_monotonicity {κ g r B B' : ℕ} (hκ : 0 < κ) (cast_mul_eq : κ ≤ g) (hr : 1 ≤ r) (hB : B ≤ B') :
    (1 + Real.log ((κ : ℝ) * r)) ^ B ≤ (1 + Real.log ((g : ℝ) * r)) ^ B' := by
  have h_kappa_ge_one : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have kappa_le_g : (κ : ℝ) ≤ g := by exact_mod_cast cast_mul_eq
  have h1 : (1 : ℝ) ≤ κ * r := by nlinarith
  have h2 : (κ : ℝ) * r ≤ g * r := by nlinarith
  have h0 : 0 ≤ Real.log ((κ : ℝ) * r) := Real.log_nonneg h1
  have h3 : Real.log ((κ : ℝ) * r) ≤ Real.log ((g : ℝ) * r) := Real.log_le_log (by linarith) h2
  calc (1 + Real.log ((κ : ℝ) * r)) ^ B ≤ (1 + Real.log ((g : ℝ) * r)) ^ B :=
        pow_le_pow_left₀ (by linarith) (by linarith) B
    _ ≤ (1 + Real.log ((g : ℝ) * r)) ^ B' := pow_le_pow_right₀ (by linarith) hB

private theorem complexity_reduction_main (group_convolution_form : derivations_injective_exterior_pairing_kahler_differential_scheme_theory_2) (hoff : nonvanishing_polynomial_existence_kahler_differential_scheme_theory) (nonvanishing_log_representation : evaluation_bound_from_divisor)
    (log_height_division_bound : ∀ (P : Pair) (k : ℕ) (f : P.K), P.decomposition_property 1 k f → valuation_ring_condition_height_bound_valuation_framework P 1 k f) (hconst : aeval_option_coeq_lemmas)
    (house_zero_eq_zero_house_function_and_theta_polynomials : eval_rename_tower_bounds) (hgen : growth_bound_with_exponential_prop) (hcomp : height_inequality_with_homogeneous fun g => g * height_bound_algebraic_number_theory_minkowski_3 g)
    {S E : ℕ → ℕ} (hSE : ∀ {g κ r : ℕ}, κ ≤ g → S (4 * (g + 1) ^ 2 + κ * r) ≤ E (g + r))
    (h_energy_bound_2 : ∀ g, S (4 * (g + 1) ^ 2) ≤ E g)
    (hC : ∀ {g a κ r : ℕ}, a ≤ g → κ ≤ g → κ * S (4 * (g + 1) ^ 2 + κ * r) +
      (g * height_bound_algebraic_number_theory_minkowski_3 g + (a + 1) * (g * height_bound_algebraic_number_theory_minkowski_3 g)) + height_bound_algebraic_number_theory_minkowski_3 g ≤ E (g + r))
    (valuation_compat_3 : ∀ {g a κ : ℕ}, a ≤ g → κ ≤ g →
      κ * S (4 * (g + 1) ^ 2) + (g * height_bound_algebraic_number_theory_minkowski_3 g + (a + 1) * (g * height_bound_algebraic_number_theory_minkowski_3 g)) ≤ E g)
    (morphism_evaluation_at_points : ∀ g r, sub_fin_succ 2 (10 ^ 6 * (4 * (g + 1) ^ 2 + 1)) ≤ E (g + r))
    (h_z_nonneg : ∀ g, sub_fin_succ 2 (10 ^ 6 * (4 * (g + 1) ^ 2 + 1)) ≤ E g) :
    (height_bound_valuation_framework.height_bound_mL_over_d_variant S → height_inequality_variant_1 E) ∧
      (height_bound_valuation_framework.approximation_teichmuller (fun g _ => S g) (fun g _ d L => error_bound_formula (S g) d L) →
        height_inequality_framework (fun g _ => E g) fun g r L _ => E g * (L / r + (1 + Real.log (g * r)) ^ E g)) := by
  refine ⟨fun frame_condition => ?_, fun approx_result => ?_⟩
  · intro g k _ _ V D d T a N ω hD hω ha log_height_upper_bound_height_bounds_and_monotonicity F _ _ _ P hP y z hy hz hy0
    obtain ⟨f, p, q, y', h_witness_44, h_extra_hypothesis_2, hp, hq, hspec, hyT, p_j_eq_two_false, htc, hHs, hc1, norm_inv_two_complex_le_one, hκ, hdisc⟩ :=
      height_bound_main_diophantine group_convolution_form hoff nonvanishing_log_representation hconst house_zero_eq_zero_house_function_and_theta_polynomials hgen hcomp g d T hD hω ha log_height_upper_bound_height_bounds_and_monotonicity P hP hy hz hy0
    have total_coeff_degree : finrank ℚ k * finrank k F = finrank ℚ F := Module.finrank_mul_finrank ℚ k F
    have hr : 1 ≤ finrank k F := Module.finrank_pos
    have kappa_pos : 0 < finrank ℚ k := Module.finrank_pos
    rcases frame_condition (4 * (g + 1) ^ 2) d.to_pair _ 1 a (N + 1) f p q h_witness_44 (fun i => log_height_division_bound _ _ _ (h_extra_hypothesis_2 i)) hp hq F y'
      hspec with hex | hineq
    · left
      have hex' : has_small_degree_annihilator (S (4 * (g + 1) ^ 2 + finrank ℚ F))
          (fun l => y' (double_index_embedding (T l))) := hex
      rw [show (fun l => y' (double_index_embedding (T l))) = fun l => y (T l) / y 0 from hyT] at hex'
      refine eval_vanishes_monotone ?_ hex'
      change S _ ≤ E (g + finrank k F)
      rw [← total_coeff_degree]
      exact hSE hκ
    rcases p_j_eq_two_false with hex | hH
    · exact Or.inl (eval_vanishes_monotone (morphism_evaluation_at_points g _) hex)
    right
    have h_height_inequality : Height.logHeight (fun i => aeval y' (p i)) / (finrank ℚ F : ℝ) ≤
        ((1 : ℕ) : ℝ) * d.to_pair.height_from_valuations y' +
          ((a : ℝ) + 1 / ((4 * (g + 1) ^ 2 : ℕ) + 1)) * (Height.logHeight y' / finrank ℚ F) +
          (((1 : ℕ) : ℝ) * (Real.log |(discr F : ℝ)| / finrank ℚ F) +
            ((S (4 * (g + 1) ^ 2 + finrank ℚ F) : ℕ) : ℝ)) := hineq
    rw [hH, htc, hHs] at h_height_inequality
    have degree_bound_3 : (finrank ℚ F : ℝ) = finrank ℚ k * finrank k F := by exact_mod_cast total_coeff_degree.symm
    rw [degree_bound_3] at h_height_inequality
    have log_bound := real_inequality_ratio_bound (ε := 1 / ((g : ℝ) + 1)) (by exact_mod_cast kappa_pos)
      (by exact_mod_cast hr) (reciprocal_quadratic_bound g) (reciprocal_quadratic_le_one g)
      (Nat.cast_nonneg a) (by positivity) (Height.logHeight_nonneg y) (Nat.cast_nonneg _)
      h_height_inequality hc1 norm_inv_two_complex_le_one
    refine log_bound.trans ?_
    have l_pos := log_discriminant_upper_bound_kahler_differential_scheme_theory hdisc
    have h_g_ineq : (finrank ℚ k : ℝ) * ((S (4 * (g + 1) ^ 2 + finrank ℚ k * finrank k F) : ℕ) : ℝ) +
        (((g * height_bound_algebraic_number_theory_minkowski_3 g : ℕ) : ℝ) + ((a : ℝ) + 1) * ((g * height_bound_algebraic_number_theory_minkowski_3 g : ℕ) : ℝ)) +
        ((height_bound_algebraic_number_theory_minkowski_3 g : ℕ) : ℝ) ≤ ((E (g + finrank k F) : ℕ) : ℝ) := by
      exact_mod_cast hC ha hκ
    have h_coeff : (finrank ℚ k : ℝ) ≠ 0 := by exact_mod_cast kappa_pos.ne'
    have hrR : (finrank k F : ℝ) ≠ 0 := by exact_mod_cast (by omega : finrank k F ≠ 0)
    have e : (finrank ℚ k : ℝ) * (((1 : ℕ) : ℝ) * (Real.log |(discr F : ℝ)| /
        ((finrank ℚ k : ℝ) * finrank k F))) = Real.log |(discr F : ℝ)| / finrank k F := by
      rw [Nat.cast_one, one_mul]
      field_simp
    have e' : ((S (4 * (g + 1) ^ 2 + finrank ℚ k * finrank k F) : ℕ) : ℝ) =
        ((S (4 * (g + 1) ^ 2 + finrank ℚ F) : ℕ) : ℝ) := by rw [total_coeff_degree]
    rw [mul_add, e, ← e']
    linarith
  · intro g k _ _ V D d T a N ω hD hω ha log_height_upper_bound_height_bounds_and_monotonicity F _ _ _ P hP y z hy hz hy0
    obtain ⟨f, p, q, y', h_witness_44, h_extra_hypothesis_2, hp, hq, hspec, hyT, p_j_eq_two_false, htc, hHs, hc1, norm_inv_two_complex_le_one, hκ, -⟩ :=
      height_bound_main_diophantine group_convolution_form hoff nonvanishing_log_representation hconst house_zero_eq_zero_house_function_and_theta_polynomials hgen hcomp g d T hD hω ha log_height_upper_bound_height_bounds_and_monotonicity P hP hy hz hy0
    have total_coeff_degree : finrank ℚ k * finrank k F = finrank ℚ F := Module.finrank_mul_finrank ℚ k F
    have hr : 1 ≤ finrank k F := Module.finrank_pos
    have kappa_pos : 0 < finrank ℚ k := Module.finrank_pos
    rcases approx_result (4 * (g + 1) ^ 2) d.to_pair _ 1 a (N + 1) f p q h_witness_44 (fun i => log_height_division_bound _ _ _ (h_extra_hypothesis_2 i)) hp hq F y'
      hspec with hex | hineq
    · left
      have hex' : has_small_degree_annihilator (S (4 * (g + 1) ^ 2)) (fun l => y' (double_index_embedding (T l))) := hex
      rw [show (fun l => y' (double_index_embedding (T l))) = fun l => y (T l) / y 0 from hyT] at hex'
      exact eval_vanishes_monotone (h_energy_bound_2 g) hex'
    rcases p_j_eq_two_false with hex | hH
    · exact Or.inl (eval_vanishes_monotone (h_z_nonneg g) hex)
    right
    have h_height_inequality : Height.logHeight (fun i => aeval y' (p i)) / (finrank ℚ F : ℝ) ≤
        ((1 : ℕ) : ℝ) * d.to_pair.height_from_valuations y' +
          ((a : ℝ) + 1 / ((4 * (g + 1) ^ 2 : ℕ) + 1)) * (Height.logHeight y' / finrank ℚ F) +
          ((S (4 * (g + 1) ^ 2) : ℕ) : ℝ) * (Real.log |(discr F : ℝ)| / finrank ℚ F +
            (1 + Real.log (finrank ℚ F)) ^ S (4 * (g + 1) ^ 2)) := hineq
    rw [hH, htc, hHs] at h_height_inequality
    have degree_bound_3 : (finrank ℚ F : ℝ) = finrank ℚ k * finrank k F := by exact_mod_cast total_coeff_degree.symm
    rw [degree_bound_3] at h_height_inequality
    have log_bound := real_inequality_ratio_bound (ε := 1 / ((g : ℝ) + 1)) (by exact_mod_cast kappa_pos)
      (by exact_mod_cast hr) (reciprocal_quadratic_bound g) (reciprocal_quadratic_le_one g)
      (Nat.cast_nonneg a) (by positivity) (Height.logHeight_nonneg y) (Nat.cast_nonneg _)
      h_height_inequality hc1 norm_inv_two_complex_le_one
    refine log_bound.trans ?_
    beta_reduce
    have hL := log_discriminant_nonneg_lift_growth_bounds F
    have h_sup_le_sup : ((S (4 * (g + 1) ^ 2) : ℕ) : ℝ) ≤ ((E g : ℕ) : ℝ) := by
      exact_mod_cast h_energy_bound_2 g
    have h_ce_upper : (finrank ℚ k : ℝ) * ((S (4 * (g + 1) ^ 2) : ℕ) : ℝ) +
        (((g * height_bound_algebraic_number_theory_minkowski_3 g : ℕ) : ℝ) + ((a : ℝ) + 1) * ((g * height_bound_algebraic_number_theory_minkowski_3 g : ℕ) : ℝ)) ≤
        ((E g : ℕ) : ℝ) := by
      exact_mod_cast valuation_compat_3 ha hκ
    have hP := log_power_monotonicity kappa_pos hκ hr (h_energy_bound_2 g)
    have h_log_nonneg_9 : (1 : ℝ) ≤ 1 + Real.log ((g : ℝ) * finrank k F) := by
      have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast kappa_pos.trans_le hκ
      have hr1 : (1 : ℝ) ≤ finrank k F := by exact_mod_cast hr
      linarith [Real.log_nonneg (by nlinarith : (1 : ℝ) ≤ (g : ℝ) * finrank k F)]
    have hP2 : (1 : ℝ) ≤ (1 + Real.log ((g : ℝ) * finrank k F)) ^ E g := one_le_pow₀ h_log_nonneg_9
    have h_coeff : (0 : ℝ) < finrank ℚ k := by exact_mod_cast kappa_pos
    have hrR : (0 : ℝ) < finrank k F := by exact_mod_cast hr
    have hc0 : (0 : ℝ) ≤ ((g * height_bound_algebraic_number_theory_minkowski_3 g : ℕ) : ℝ) := Nat.cast_nonneg _
    have hB0 : (0 : ℝ) ≤ ((S (4 * (g + 1) ^ 2) : ℕ) : ℝ) := Nat.cast_nonneg _
    have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
    have h_forall : (finrank ℚ k : ℝ) ≠ 0 := h_coeff.ne'
    have h_r_ne_zero : (finrank k F : ℝ) ≠ 0 := hrR.ne'
    have e0 : (finrank ℚ k : ℝ) * (Real.log |(discr F : ℝ)| / ((finrank ℚ k : ℝ) * finrank k F)) =
        Real.log |(discr F : ℝ)| / finrank k F := by field_simp
    have e : (finrank ℚ k : ℝ) * (((S (4 * (g + 1) ^ 2) : ℕ) : ℝ) * (Real.log |(discr F : ℝ)| /
        ((finrank ℚ k : ℝ) * finrank k F) + (1 + Real.log ((finrank ℚ k : ℝ) * finrank k F)) ^
          S (4 * (g + 1) ^ 2))) =
        ((S (4 * (g + 1) ^ 2) : ℕ) : ℝ) * (Real.log |(discr F : ℝ)| / finrank k F) +
        (finrank ℚ k : ℝ) * ((S (4 * (g + 1) ^ 2) : ℕ) : ℝ) *
          (1 + Real.log ((finrank ℚ k : ℝ) * finrank k F)) ^ S (4 * (g + 1) ^ 2) := by
      rw [← e0]; ring
    rw [e]
    have hLr : 0 ≤ Real.log |(discr F : ℝ)| / finrank k F := div_nonneg hL hrR.le
    have h1 := mul_le_mul_of_nonneg_left hP (mul_nonneg h_coeff.le hB0)
    have h2 := mul_le_mul_of_nonneg_right h_sup_le_sup hLr
    have h3 := mul_le_mul_of_nonneg_right h_ce_upper (zero_le_one.trans hP2)
    have h4 : ((g * height_bound_algebraic_number_theory_minkowski_3 g : ℕ) : ℝ) + ((a : ℝ) + 1) * ((g * height_bound_algebraic_number_theory_minkowski_3 g : ℕ) : ℝ) ≤
        (((g * height_bound_algebraic_number_theory_minkowski_3 g : ℕ) : ℝ) + ((a : ℝ) + 1) * ((g * height_bound_algebraic_number_theory_minkowski_3 g : ℕ) : ℝ)) *
          (1 + Real.log ((g : ℝ) * finrank k F)) ^ E g :=
      le_mul_of_one_le_right (add_nonneg hc0 (mul_nonneg (by linarith) hc0)) hP2
    nlinarith

theorem main_transcendence_consequence_instance : quartic_growth_bounds := fun group_convolution_form hoff nonvanishing_log_representation log_height_division_bound hconst house_zero_eq_zero_house_function_and_theta_polynomials hgen hcomp =>
  complexity_reduction_main group_convolution_form hoff nonvanishing_log_representation log_height_division_bound hconst house_zero_eq_zero_house_function_and_theta_polynomials hgen hcomp (fun hκ => simplified_quadratic_to_quartic_bound hκ) quadratic_to_quartic_single_bound
    (fun ha hκ => k_log_bound_by_lift ha hκ) (fun ha hκ => bound_without_lift_rank_term ha hκ)
    (fun g r => (scaled_function_upper_bound g).trans (function_monotone_increasing (Nat.le_add_right g r))) scaled_function_upper_bound

end bounded_height_framework.transcendence_height_bound_framework
