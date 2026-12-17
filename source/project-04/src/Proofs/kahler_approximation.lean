module
public import Proofs.height_inequality_differential
import Proofs.kahler_diff_module_rank
import Proofs.mv_polynomial_l1_norm

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties

open AlgebraicGeometry CategoryTheory NumberField Module MvPolynomial V_structure
open bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.bounded_poly_closure_properties

private theorem homogeneous_eval_scaling_formally_smooth_jacobian {σ F : Type} [Finite σ] [Field F]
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
    P.defect_sum (c • y) = P.defect_sum y := by
  unfold diophantine_approximation_height_bounds.Pair.defect_sum
  congr 1
  refine finsum_congr fun v => ?_
  have fatou_component : (0 : WithZero (Multiplicative ℤ)) < v.valuation F c :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hc)
  have key : (∀ j, ∃ b, v.valuation F (aeval (c • y) (P.g j)) <
      v.valuation F ((c • y) b) ^ P.deg j) ↔
      (∀ j, ∃ b, v.valuation F (aeval y (P.g j)) < v.valuation F (y b) ^ P.deg j) := by
    refine forall_congr' fun j => exists_congr fun b => ?_
    rw [homogeneous_eval_scaling_formally_smooth_jacobian (P.homogeneous j), Pi.smul_apply, smul_eq_mul, map_mul,
      map_mul, map_pow, mul_pow]
    exact mul_lt_mul_iff_right₀ (pow_pos fatou_component _)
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
    (ht : bounded_algebraic_dependence e t) : bounded_algebraic_dependence e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, poly_degree_monotone_algebraic_independence_bounding h hb, hz⟩

private theorem evaluation_divisibility_monotone {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K}
    (h : g ≤ g') (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x :=
  eval_vanishes_monotone h hx

private theorem pair_bound_monotone {g g' : ℕ} {P : diophantine_approximation_height_bounds.Pair} {T : Fin P.n → Fin (P.M + 1)}
    (h : g ≤ g') (hP : pair_good_condition g P T) : pair_good_condition g' P T :=
  ⟨hP.1.trans h, hP.2.1, fun b => evaluation_divisibility_monotone h (hP.2.2.1 b),
    fun j => poly_degree_monotone_algebraic_independence_bounding h (hP.2.2.2 j)⟩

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


private theorem quadratic_le_self_power {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (g : ℕ) : 4 * (g + 1) ^ 2 ≤ G g := by
  refine le_trans ?_ (hG.2 g)
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · norm_num
  · calc 4 * (g + 1) ^ 2 ≤ (g + 2) ^ 3 := by nlinarith
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)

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


private theorem main_height_bound_theorem_kahler_differential_scheme_theory (group_convolution_form : derivations_injective_exterior_pairing_kahler_differential_scheme_theory_2) (hoff : nonvanishing_polynomial_existence_kahler_differential_scheme_theory)
    (nonvanishing_log_representation : evaluation_bound_from_divisor) {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (h_closed_bound : size_bound_class.entropy_admissibility G)
    (hgen : integral_element_bound_kahler_differential_scheme_theory G) (hcomp : height_inequality_with_homogeneous G) (g : ℕ) {k : Type} [Field k]
    [NumberField k] {V : V_structure k} {D : V.X.IdealSheafData} (d : V.IdealSheafDataStructure D)
    (T : Fin V.dim → Fin (V.M + 1)) {a N : ℕ} {ω : Fin (N + 1) → ⋀[V.K]^V.dim Ω[V.K⁄k]}
    (hD : is_regular_embedding D) (hω : ∀ i, V.ideal_sheaf_vanishing_condition D a (ω i)) (ha : a ≤ g)
    (log_height_upper_bound_height_bounds_and_monotonicity : differential_form_condition_kahler_differential_scheme_theory_2 g d T ω)
    {F : Type} [Field F] [NumberField F] [Algebra k F] (P : V.pointed_stalk_hom F) (hP : P.pt ∉ D.support)
    {y : Fin (V.M + 1) → F} {z : Fin (N + 1) → F} (hy : projective_coordinate_condition P V.coord y)
    (hz : projective_coordinate_condition P ω z) (hy0 : y 0 ≠ 0) :
    ∃ (f : Fin (N + 1) → V.K) (p : Fin (N + 1) → MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ)
      (q : V.K) (y' : Fin (2 * V.M + 1 + 1) → F),
      height_bound_counting_lift.good_index_and_degree_bound (G g) d.to_pair (fun l => double_index_embedding (T l)) 1 a f ∧
      (∀ i, d.to_pair.decomposition_property 1 a (f i)) ∧ (∀ i, main_estimates_and_descent (G g) (p i)) ∧
      (∀ i, q * f i = aeval d.to_pair.x (p i)) ∧ val_in_adjoin d.to_pair.x y' ∧
      (y' ∘ fun l => double_index_embedding (T l)) = (fun l => y (T l) / y 0) ∧
      (bounded_algebraic_dependence (G (G g)) (fun l => y (T l) / y 0) ∨
        Height.logHeight (fun i => aeval y' (p i)) = Height.logHeight z) ∧
      d.to_pair.defect_sum y' = d.to_pair.defect_sum (interleave_theta_powers V.M d.θ y) ∧
      Height.logHeight y' = Height.logHeight (interleave_theta_powers V.M d.θ y) ∧
      (finrank ℚ k : ℝ) * d.to_pair.defect_sum (interleave_theta_powers V.M d.θ y) ≤
        V.normalized_height_sum D y + G (G (g + 1)) ∧
      Height.logHeight (interleave_theta_powers V.M d.θ y) ≤
        Height.logHeight y + G (G (g + 1)) * finrank k F ∧
      finrank ℚ k ≤ G (g + 1) ∧ |discr k| ≤ G (G (g + 1)) := by
  classical
  have h_g_dominates : 4 * (g + 1) ^ 2 ≤ G g := quadratic_le_self_power hG g
  have h_param_bound_5 : N + 1 ≤ g := log_height_upper_bound_height_bounds_and_monotonicity.2.1
  have hM : 2 * V.M + 1 + d.r ≤ g := log_height_upper_bound_height_bounds_and_monotonicity.1.1
  have hn : V.dim ≤ g + 1 := by
    have hinj := (log_height_upper_bound_height_bounds_and_monotonicity.1.2.1.injective).of_comp
    have := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin] at this
    change V.dim ≤ 2 * V.M + 1 + 1 at this
    omega
  set x := V.normalized_coordinate_vector d.θ with hx
  obtain ⟨E, hE, h_injective_22⟩ := group_convolution_form k V.K V.dim (kaehler_dim_equals_module_dim_kahler_differential_scheme_theory_3 k V) d.shift_deriv
  choose h_log_height_2 h_valuation_ctrl h_mono_2 using log_height_upper_bound_height_bounds_and_monotonicity.2.2
  choose le_add_dup nb hna hnb hnab_bound hnab using h_valuation_ctrl
  set W := exteriorPower.ιMulti V.K V.dim
    (fun l => KaehlerDifferential.D k V.K (V.coord (T l) / V.coord 0)) with hW
  have h_omega_eval : ∀ i, E (ω i) = h_log_height_2 i * E W := fun i => by rw [h_mono_2 i, map_smul, smul_eq_mul]
  obtain ⟨w, α, hw, hα, ⟨i₁, hi₁⟩, h_z_pow_eq_2⟩ := hz
  have omega_bound : ω i₁ ≠ 0 := by rw [hα i₁]; exact smul_ne_zero (hi₁.map _).ne_zero hw
  have h_eval_ne_zero_2 : E (ω i₁) ≠ 0 := fun h => omega_bound (h_injective_22 (h.trans (map_zero E).symm))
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
  have hp : ∀ i, main_estimates_and_descent (G g) (p i) := by
    intro i
    refine poly_degree_monotone_algebraic_independence_bounding ?_ (height_mul_algebraic_independence_bounding (hna i) (height_finset_prod_algebraic_independence_bounding _ nb fun j _ => hnb j))
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel]
    have : N * g ≤ g * g := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have h_witness_75 : height_bound_counting_lift.good_index_and_degree_bound (G g) d.to_pair (fun l => double_index_embedding (T l)) 1 a
      fun i => E (ω i) := by
    refine ⟨pair_bound_monotone (by nlinarith) log_height_upper_bound_height_bounds_and_monotonicity.1, by nlinarith, fun i => ?_⟩
    refine ⟨le_add_dup i * ∏ l, X (double_index_embedding (T l)), nb i,
      poly_degree_monotone_algebraic_independence_bounding ?_ (height_mul_algebraic_independence_bounding (hna i) (height_finset_prod_algebraic_independence_bounding _ _ fun l _ => poly_variable_degree_bound _)),
      poly_degree_monotone_algebraic_independence_bounding (by nlinarith) (hnb i), hnab_bound i, ?_⟩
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
  have h_extra_hypothesis_5 : ∀ i, d.to_pair.decomposition_property 1 a (E (ω i)) := fun i =>
    nonvanishing_log_representation k V D hD d E hE a (ω i) (hω i)
  obtain ⟨c, hc, h_teichmuller_mem⟩ := exists_stalk_sections_matching_residue d.θ P hy hy0
  set ρ : V.X.presheaf.stalk P.pt →+* F := P.iso.toRingHom.comp (V.X.residue P.pt).hom with hρ
  set y' : Fin (2 * V.M + 1 + 1) → F := fun j => ρ (c j) with h_y_def
  have hy' : y' = (y 0)⁻¹ • interleave_theta_powers V.M d.θ y := funext fun j => h_teichmuller_mem j
  have hcx : (fun j => algebraMap _ V.K (c j)) = x := funext hc
  have aeval_height_bound_height_valuation_bounds : ∀ f : MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ,
      algebraMap _ V.K (aeval c f) = aeval x f := fun f => by rw [← aeval_ring_hom_commute_growth_function_integral_condition, hcx]
  have h_substitution_equiv : ∀ f : MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ, aeval x f = 0 →
      aeval y' f = 0 := by
    intro f hf
    have h0 : aeval c f = 0 :=
      IsFractionRing.injective _ V.K (by rw [aeval_height_bound_height_valuation_bounds, map_zero]; exact hf)
    rw [h_y_def, aeval_ring_hom_commute_growth_function_integral_condition, h0, map_zero]
  have hspec : val_in_adjoin d.to_pair.x y' := h_substitution_equiv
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
    rw [h_sigma_over_sqrt_m, map_mul, map_units_inv, IsUnit.unit_spec, aeval_height_bound_height_valuation_bounds, ← hq, hα i₁, map_smul, smul_eq_mul]
    field_simp
  have hps : ∀ i, aeval c (p i) = α i * s := fun i =>
    IsFractionRing.injective _ V.K (by
      rw [aeval_height_bound_height_valuation_bounds, ← hq, map_mul, hs, hα i, map_smul, smul_eq_mul]
      ring)
  have hpz : (fun i => aeval y' (p i)) = ρ s • z := by
    funext i
    rw [h_y_def, aeval_ring_hom_commute_growth_function_integral_condition, hps, map_mul, Pi.smul_apply, smul_eq_mul, h_z_pow_eq_2 i, mul_comm]
    rfl
  let schwarz_lemma_monotonicity : alg_indep_data_algebraic_independence_bounding :=
    { K := V.K, τ := Fin V.dim, y := (fun l => x (double_index_embedding (T l))), indep := log_height_upper_bound_height_bounds_and_monotonicity.1.2.1 }
  have p_j_eq_two_false : bounded_algebraic_dependence (G (G g)) (fun l => y (T l) / y 0) ∨
      Height.logHeight (fun i => aeval y' (p i)) = Height.logHeight z := by
    by_cases h_last_bound_2 : ρ s = 0
    · left
      have hp1 : aeval x (p i₁) ≠ 0 := by rw [← hq]; exact mul_ne_zero zero_character_bounded_denominator h_eval_ne_zero_2
      obtain ⟨H, h_alg_indep_apply, h_second_component_18, hHs⟩ := h_closed_bound.2.2.2.2.2.2.2.2.1 schwarz_lemma_monotonicity (G g) (Fin (2 * V.M + 1 + 1)) x
        (fun l => double_index_embedding (T l)) (p i₁) rfl
        (fun l => evaluation_divisibility_monotone (by nlinarith) (log_height_upper_bound_height_bounds_and_monotonicity.1.2.2.1 l)) (hp i₁) hp1
      refine ⟨H, h_alg_indep_apply, h_second_component_18, ?_⟩
      have h0 : aeval y' (p i₁) = 0 := by
        have := congrFun hpz i₁
        rw [Pi.smul_apply, h_last_bound_2, zero_smul] at this
        exact this
      rw [← hyT]
      exact hHs F y' h_substitution_equiv h0
    · right
      rw [hpz, Height.logHeight_smul_eq_logHeight _ h_last_bound_2]
  have h_bounded_alg_dep : bounded_algebraic_dependence (G (g + 1)) (fun _ : Unit => algebraMap k V.K (d.θ : k)) := by
    refine h_closed_bound.2.2.1 schwarz_lemma_monotonicity (g + 1) Unit (fun _ => algebraMap k V.K (d.θ : k))
      ⟨by simp only [schwarz_lemma_monotonicity, Fintype.card_fin]; omega, by simp only [Fintype.card_unit]; omega,
        fun _ => ?_⟩ ?_
    · rw [← eval_theta_at_one_eq_algebra_map V d.θ]
      exact evaluation_divisibility_monotone (Nat.le_succ g) (log_height_upper_bound_height_bounds_and_monotonicity.1.2.2.1 ⟨1, by change 1 < 2 * V.M + 1 + 1; omega⟩)
    · intro hind
      exact hind.transcendental () (Algebra.IsAlgebraic.isAlgebraic (d.θ : k)).algebraMap
  have h_mul_le_pow : bounded_algebraic_dependence (G (g + 1)) (fun _ : Unit => (d.θ : k)) := by
    obtain ⟨H, h0, hb, norm_nonneg_z⟩ := h_bounded_alg_dep
    refine ⟨H, h0, hb, (algebraMap k V.K).injective ?_⟩
    rw [map_zero, ← aeval_ring_hom_commute_growth_function_integral_condition]
    exact norm_nonneg_z
  obtain ⟨hκ, hdisc, -⟩ := hgen (G (g + 1)) k d.θ d.theta_ne_zero d.adjoin_theta_eq_top h_mul_le_pow
  obtain ⟨hc1, norm_inv_two_complex_le_one⟩ := hcomp (G (g + 1)) k V D d h_mul_le_pow F y (hoff k V D F P y hP hy)
    (fun h => hy0 (by rw [h]; rfl))
  refine ⟨fun i => E (ω i), p, q, y', h_witness_75, h_extra_hypothesis_5, hp, hq, hspec, hyT, p_j_eq_two_false, ?_, ?_, hc1, norm_inv_two_complex_le_one,
    hκ, hdisc⟩
  · rw [hy']
    exact pair_invariant_under_smul d.to_pair (interleave_theta_powers V.M d.θ y) (inv_ne_zero hy0)
  · rw [hy', Height.logHeight_smul_eq_logHeight _ (inv_ne_zero hy0)]


private theorem lift_linear_offset_bound {G G' : ℕ → ℕ} (h_iso : Lift G G') {g a r κ : ℕ} (ha : a ≤ g)
    (hr : 1 ≤ r) (hκ : κ ≤ G (g + 1)) :
    G (G g + κ * r) ≤ G' (g + r) ∧ G (G g) ≤ G' g ∧ G (G g) ≤ G' (g + r) ∧
      G (G (g + 1)) + (a + 1) * G (G (g + 1)) + κ * G (G g + κ * r) + G (G (g + 1)) ≤
        G' (g + r) := by
  have hG := h_iso.1
  have hmono : Monotone G := hG.1
  have hlt : ∀ c, c < G c := fun c =>
    lt_of_lt_of_le (lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) (c + 2))) (hG.2 c)
  have hsq : ∀ c, (c + 2) ^ 2 ≤ G c := fun c =>
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 c)
  have is_match_at : ∀ j i b, G^[i] b ≤ G^[i + j] b := by
    intro j
    induction j with
    | zero => intro i b; rfl
    | succ j ih =>
      intro i b
      rw [← Nat.add_assoc, Function.iterate_succ_apply']
      exact (ih i b).trans (hlt _).le
  have h2 : ∀ c, G (G c) ≤ G' c := fun c => (is_match_at 97 2 c).trans (h_iso.2 c)
  have h4 : ∀ c, G (G (G (G c))) ≤ G' c := fun c => (is_match_at 95 4 c).trans (h_iso.2 c)
  have reduction_coordinate_height_dichotomy : ∀ c, G (G (G (G (G (G c))))) ≤ G' c := fun c => (is_match_at 93 6 c).trans (h_iso.2 c)
  set b := g + r with hb
  set A := G (G b) with hA
  have approx_comap_prop : G (g + 1) ≤ G b := hmono (by omega)
  have hc1 : G (G (g + 1)) ≤ A := hmono approx_comap_prop
  have bound_le_t : b ≤ A := ((hlt b).trans (hlt (G b))).le
  have h_kappa : κ ≤ A := hκ.trans (approx_comap_prop.trans (hlt (G b)).le)
  have mono_lt_bound : G g ≤ A := (hmono (by omega : g ≤ b)).trans (hlt (G b)).le
  have r_le_a_prime : r ≤ A := (by omega : r ≤ b).trans bound_le_t
  have const_in_ideal : κ * r ≤ A * A := Nat.mul_le_mul h_kappa r_le_a_prime
  have coeff_map_2 : G g + κ * r ≤ G A := by nlinarith [hsq A]
  have homogeneous_ideal_mem : G (G g + κ * r) ≤ G (G A) := hmono coeff_map_2
  have h_a_le_gga : A ≤ G (G A) := ((hlt A).trans (hlt (G A))).le
  have ideal_to_etale : 2 * (G (G A) + 2) ^ 2 ≤ G (G (G A)) + G (G (G A)) := by
    nlinarith [hsq (G (G A))]
  refine ⟨homogeneous_ideal_mem.trans (h4 b), h2 g, (hmono (hmono (by omega : g ≤ b))).trans (h2 b), ?_⟩
  have t1 : (a + 1) * G (G (g + 1)) ≤ G (G A) * G (G A) :=
    Nat.mul_le_mul ((by omega : a + 1 ≤ b).trans (bound_le_t.trans h_a_le_gga)) (hc1.trans h_a_le_gga)
  have t2 : κ * G (G g + κ * r) ≤ G (G A) * G (G A) := Nat.mul_le_mul (h_kappa.trans h_a_le_gga) homogeneous_ideal_mem
  have bound_on_bind_one_pow_lie_lattice_entry_bounds : G (G (G A)) + G (G (G A)) ≤ G (G (G (G A))) := by
    nlinarith [hsq (G (G (G A)))]
  have symplectic_action_implies_matrix_en := reduction_coordinate_height_dichotomy b
  nlinarith [hc1.trans h_a_le_gga]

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

private theorem reciprocal_growth_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (g : ℕ) :
    1 / (((G g : ℕ) : ℝ) + 1) ≤ 1 / ((g : ℝ) + 1) := by
  have h : g ≤ G g := (quadratic_le_self_power hG g).trans' (by nlinarith)
  have h' : (g : ℝ) ≤ G g := by exact_mod_cast h
  gcongr

private theorem reciprocal_growth_le_one {G : ℕ → ℕ} (g : ℕ) : 1 / (((G g : ℕ) : ℝ) + 1) ≤ 1 := by
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg (G g) : (0 : ℝ) ≤ _)]

theorem main_result_92 : lift_implies_height_bounds := by
  intro group_convolution_form hoff nonvanishing_log_representation G G' h_iso h_closed_bound hgen hcomp
  refine ⟨fun frame_condition => ?_, fun approx_result => ?_⟩
  · intro g k _ _ V D d T a N ω hD hω ha log_height_upper_bound_height_bounds_and_monotonicity F _ _ _ P hP y z hy hz hy0
    obtain ⟨f, p, q, y', h_witness_75, h_extra_hypothesis_5, hp, hq, hspec, hyT, p_j_eq_two_false, htc, hHs, hc1, norm_inv_two_complex_le_one, hκ, hdisc⟩ :=
      main_height_bound_theorem_kahler_differential_scheme_theory group_convolution_form hoff nonvanishing_log_representation h_iso.1 h_closed_bound hgen hcomp g d T hD hω ha log_height_upper_bound_height_bounds_and_monotonicity P hP hy hz hy0
    have total_coeff_degree : finrank ℚ k * finrank k F = finrank ℚ F := Module.finrank_mul_finrank ℚ k F
    have hr : 1 ≤ finrank k F := Module.finrank_pos
    have kappa_pos : 0 < finrank ℚ k := Module.finrank_pos
    obtain ⟨hb1, -, h_growth_bound_18, h_vanishing_lift⟩ := lift_linear_offset_bound h_iso ha hr hκ
    rcases frame_condition (G g) d.to_pair _ 1 a (N + 1) f p q h_witness_75 h_extra_hypothesis_5 hp hq F y' hspec with hex | hineq
    · left
      have hex' : bounded_algebraic_dependence (G (G g + finrank ℚ F)) (fun l => y' (double_index_embedding (T l))) := hex
      rw [show (fun l => y' (double_index_embedding (T l))) = fun l => y (T l) / y 0 from hyT] at hex'
      refine eval_vanishes_monotone ?_ hex'
      simp only [shifted_bound_function_algebraic_independence_bounding]
      rw [← total_coeff_degree]
      exact hb1
    rcases p_j_eq_two_false with hex | hH
    · exact Or.inl (eval_vanishes_monotone h_growth_bound_18 hex)
    right
    have h_height_inequality : Height.logHeight (fun i => aeval y' (p i)) / (finrank ℚ F : ℝ) ≤
        ((1 : ℕ) : ℝ) * d.to_pair.defect_sum y' +
          ((a : ℝ) + 1 / ((G g : ℕ) + 1)) * (Height.logHeight y' / finrank ℚ F) +
          (((1 : ℕ) : ℝ) * (Real.log |(discr F : ℝ)| / finrank ℚ F) +
            ((G (G g + finrank ℚ F) : ℕ) : ℝ)) := hineq
    rw [hH, htc, hHs] at h_height_inequality
    have degree_bound_4 : (finrank ℚ F : ℝ) = finrank ℚ k * finrank k F := by exact_mod_cast total_coeff_degree.symm
    rw [degree_bound_4] at h_height_inequality
    have log_bound := real_inequality_ratio_bound (ε := 1 / ((g : ℝ) + 1)) (by exact_mod_cast kappa_pos)
      (by exact_mod_cast hr) (reciprocal_growth_bound h_iso.1 g) (reciprocal_growth_le_one g)
      (Nat.cast_nonneg a) (by positivity) (Height.logHeight_nonneg y) (Nat.cast_nonneg _)
      h_height_inequality hc1 norm_inv_two_complex_le_one
    refine log_bound.trans ?_
    have l_pos := log_discriminant_upper_bound_kahler_differential_scheme_theory hdisc
    have h_g_ineq : ((G (G (g + 1)) + (a + 1) * G (G (g + 1)) +
        finrank ℚ k * G (G g + finrank ℚ k * finrank k F) + G (G (g + 1)) : ℕ) : ℝ) ≤
        G' (g + finrank k F) := by exact_mod_cast h_vanishing_lift
    push_cast at h_g_ineq
    have h_coeff_5 : (0 : ℝ) < finrank ℚ k := by exact_mod_cast kappa_pos
    have hrR : (0 : ℝ) < finrank k F := by exact_mod_cast hr
    have e : (finrank ℚ k : ℝ) * (((1 : ℕ) : ℝ) * (Real.log |(discr F : ℝ)| /
        ((finrank ℚ k : ℝ) * finrank k F))) = Real.log |(discr F : ℝ)| / finrank k F := by
      rw [Nat.cast_one, one_mul]
      field_simp
    have e' : ((G (G g + finrank ℚ k * finrank k F) : ℕ) : ℝ) =
        ((G (G g + finrank ℚ F) : ℕ) : ℝ) := by rw [total_coeff_degree]
    rw [mul_add, e, ← e']
    linarith
  · intro g k _ _ V D d T a N ω hD hω ha log_height_upper_bound_height_bounds_and_monotonicity F _ _ _ P hP y z hy hz hy0
    obtain ⟨f, p, q, y', h_witness_75, h_extra_hypothesis_5, hp, hq, hspec, hyT, p_j_eq_two_false, htc, hHs, hc1, norm_inv_two_complex_le_one, hκ, -⟩ :=
      main_height_bound_theorem_kahler_differential_scheme_theory group_convolution_form hoff nonvanishing_log_representation h_iso.1 h_closed_bound hgen hcomp g d T hD hω ha log_height_upper_bound_height_bounds_and_monotonicity P hP hy hz hy0
    have total_coeff_degree : finrank ℚ k * finrank k F = finrank ℚ F := Module.finrank_mul_finrank ℚ k F
    have hr : 1 ≤ finrank k F := Module.finrank_pos
    have kappa_pos : 0 < finrank ℚ k := Module.finrank_pos
    obtain ⟨-, hb2, -, h_vanishing_lift⟩ := lift_linear_offset_bound h_iso ha hr hκ
    rcases approx_result (G g) d.to_pair _ 1 a (N + 1) f p q h_witness_75 h_extra_hypothesis_5 hp hq F y' hspec with hex | hineq
    · left
      have hex' : bounded_algebraic_dependence (G (G g)) (fun l => y' (double_index_embedding (T l))) := hex
      rw [show (fun l => y' (double_index_embedding (T l))) = fun l => y (T l) / y 0 from hyT] at hex'
      exact eval_vanishes_monotone hb2 hex'
    rcases p_j_eq_two_false with hex | hH
    · exact Or.inl (eval_vanishes_monotone hb2 hex)
    right
    have h_height_inequality : Height.logHeight (fun i => aeval y' (p i)) / (finrank ℚ F : ℝ) ≤
        ((1 : ℕ) : ℝ) * d.to_pair.defect_sum y' +
          ((a : ℝ) + 1 / ((G g : ℕ) + 1)) * (Height.logHeight y' / finrank ℚ F) +
          ((G (G g + finrank ℚ F) : ℕ) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := hineq
    rw [hH, htc, hHs] at h_height_inequality
    have degree_bound_4 : (finrank ℚ F : ℝ) = finrank ℚ k * finrank k F := by exact_mod_cast total_coeff_degree.symm
    rw [degree_bound_4] at h_height_inequality
    have log_bound := real_inequality_ratio_bound (ε := 1 / ((g : ℝ) + 1)) (by exact_mod_cast kappa_pos)
      (by exact_mod_cast hr) (reciprocal_growth_bound h_iso.1 g) (reciprocal_growth_le_one g)
      (Nat.cast_nonneg a) (by positivity) (Height.logHeight_nonneg y) (Nat.cast_nonneg _)
      h_height_inequality hc1 norm_inv_two_complex_le_one
    refine log_bound.trans ?_
    have h_g_ineq : ((G (G (g + 1)) + (a + 1) * G (G (g + 1)) +
        finrank ℚ k * G (G g + finrank ℚ k * finrank k F) + G (G (g + 1)) : ℕ) : ℝ) ≤
        G' (g + finrank k F) := by exact_mod_cast h_vanishing_lift
    push_cast at h_g_ineq
    have hL := log_discriminant_nonneg_lift_growth_bounds F
    have e' : ((G (G g + finrank ℚ k * finrank k F) : ℕ) : ℝ) =
        ((G (G g + finrank ℚ F) : ℕ) : ℝ) := by rw [total_coeff_degree]
    rw [← e'] at log_bound ⊢
    beta_reduce
    set c : ℝ := ((G (G (g + 1)) : ℕ) : ℝ)
    set unit_separated_ring : ℝ := ((G (G g + finrank ℚ k * finrank k F) : ℕ) : ℝ)
    have hc0 : 0 ≤ c := Nat.cast_nonneg _
    have scaled_denominator_result : 0 ≤ unit_separated_ring := Nat.cast_nonneg _
    have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
    have hsum : c + (a + 1) * c + (finrank ℚ k : ℝ) * unit_separated_ring ≤ G' (g + finrank k F) := by
      linarith
    have h1 := mul_le_mul_of_nonneg_right hsum
      (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
    have h2 : c + (a + 1) * c ≤ (c + (a + 1) * c) * (1 + Real.log |(discr F : ℝ)|) :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    nlinarith

end bounded_height_framework.V.extended_scheme_height_properties
