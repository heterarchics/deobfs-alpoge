import Proofs.cone_system_height
import Proofs.place_height_cone_fundamentals
import Proofs.poly_coefficient_norms

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.Cone
open MvPolynomial NumberField Module bounded_height_framework.V.algebraic_independence_bounding

private theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : bounded_height_number_field_structure g P) :
    bounded_height_number_field_structure g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem eval_vanishes_monotone {σ K : Type} [CommRing K] {t : σ → K} {g g' : ℕ} (h : g ≤ g')
    (ht : bounded_algebraic_dependence g t) : bounded_algebraic_dependence g' t := by
  obtain ⟨H, h0, hb, frame_derivative_formula⟩ := ht
  exact ⟨H, h0, poly_degree_monotone_algebraic_independence_bounding h hb, frame_derivative_formula⟩

private theorem evaluation_divisibility_monotone {σ K : Type} [CommRing K] {y : σ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x :=
  eval_vanishes_monotone h hx

private theorem aeval_commutes_ring_hom {σ A B : Type} [CommRing A] [CommRing B] (ρ : A →+* B) (y : σ → A)
    (P : MvPolynomial σ ℤ) : aeval (ρ ∘ y) P = ρ (aeval y P) :=
  (comp_aeval_apply y ρ.toIntAlgHom P).symm

private theorem algebraic_independence_sum_extension {σ A B : Type} [CommRing A] [CommRing B] (ρ : A →+* B) {y : σ → A} {x : A} {g : ℕ}
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g (ρ ∘ y) (ρ x) := by
  obtain ⟨H, h0, hb, frame_derivative_formula⟩ := hx
  refine ⟨H, h0, hb, ?_⟩
  have : (fun o : Option σ => o.elim (ρ x) (ρ ∘ y)) = ρ ∘ fun o : Option σ => o.elim x y := by
    funext o; cases o <;> rfl
  rw [this, aeval_commutes_ring_hom, frame_derivative_formula, map_zero]

private theorem degree_of_variable {σ : Type} (i : σ) : bounded_height_number_field_structure 1 (X i : MvPolynomial σ ℤ) :=
  (bounded_poly_closure_properties_holds σ σ 1 1 0 0).2.2.1 i

private theorem monomial_genericity {σ : Type} (i : σ) (k : ℕ) : bounded_height_number_field_structure k (X i ^ k : MvPolynomial σ ℤ) := by
  simpa using (bounded_poly_closure_properties_holds σ σ 1 1 (X i) 0).2.2.2.2.2.2.2.1 (degree_of_variable i) k

private theorem cone_pred_power_degree_bound {σ L : Type} [CommRing L] {y : σ → L} {x : L} {g k : ℕ} (hk : 0 < k)
    (hx : bounded_dependence_with_constant g y (x ^ k)) : bounded_dependence_with_constant (g + g * k) y x := by
  obtain ⟨H, h0, hb, frame_derivative_formula⟩ := hx
  let f : Option σ → MvPolynomial (Option σ) ℤ := fun o => o.elim (X none ^ k) fun l => X (some l)
  have hind : AlgebraicIndependent ℤ f := by
    have hX := MvPolynomial.algebraicIndependent_X (Option σ) ℤ
    have hX' : (MvPolynomial.X : Option σ → MvPolynomial (Option σ) ℤ) =
        fun o => o.elim (X none) fun l => X (some l) := by
      funext o; cases o <;> rfl
    rw [hX', AlgebraicIndependent.option_iff] at hX
    exact AlgebraicIndependent.option_iff.2 ⟨hX.1, hX.2.pow hk⟩
  refine ⟨aeval f H, ?_, ?_, ?_⟩
  · intro h
    apply h0
    exact (algebraicIndependent_iff_injective_aeval.1 hind) (h.trans (map_zero _).symm)
  · refine (bounded_poly_closure_properties_holds _ _ g k H H).2.2.2.2.2.2.2.2.2.2.2.1 hb f ?_
    intro o
    cases o
    · simpa [f] using monomial_genericity (σ := Option σ) none k
    · exact poly_degree_monotone_algebraic_independence_bounding hk (degree_of_variable _)
  · change aeval _ (bind₁ f H) = 0
    rw [aeval_bind₁]
    convert frame_derivative_formula using 3
    funext o
    cases o <;> simp [f]

private theorem lift_growth_lower_bound_height_bound_implication_chain {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) _).trans (hG.2 b)

private theorem iterate_monotone_derivation_valuation_main {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  induction j, hij using Nat.le_induction with
  | base => exact hG.1.iterate i hb
  | succ j _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((lift_growth_lower_bound_height_bound_implication_chain hG _).trans' (by omega))

private theorem lift_succ_le {G G' : ℕ → ℕ} (hL : Lift G G') {i b x : ℕ} (hx : x ≤ G^[i] b) (hi : i ≤ 99) :
    x ≤ G' b :=
  (hx.trans (iterate_monotone_derivation_valuation_main hL.1 hi le_rfl)).trans (hL.2 b)

private theorem cone_pred_X_minus_one {σ : Type} (i : σ) : bounded_height_number_field_structure 2 (X i - 1 : MvPolynomial σ ℤ) := by
  have h := (bounded_poly_closure_properties_holds σ σ 1 1 (X i) (C (-1))).2.2.2.2.2.1 (degree_of_variable i)
    ((bounded_poly_closure_properties_holds σ σ 1 1 0 0).2.2.2.1 (-1) (by norm_num))
  simpa [sub_eq_add_neg] using h

private theorem divisibility_at_zero_divisibility_degree_wronskian_bound {σ K : Type} [CommRing K] {y : σ → K} {g : ℕ} (hg : 1 ≤ g) : bounded_dependence_with_constant g y 0 := by
  refine ⟨X none, fun h => ?_, poly_degree_monotone_algebraic_independence_bounding hg (degree_of_variable none), by simp⟩
  simpa using congrArg (eval fun _ => (1 : ℤ)) h

private theorem base_case_schanuel_main_existence {σ K : Type} [CommRing K] {y : σ → K} {g : ℕ} (hg : 2 ≤ g) : bounded_dependence_with_constant g y 1 := by
  refine ⟨X none - 1, fun h => ?_, poly_degree_monotone_algebraic_independence_bounding hg (cone_pred_X_minus_one none), by simp⟩
  simpa using congrArg (eval fun _ => (0 : ℤ)) h

private theorem galois_kth_root_exists (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    [IsGalois F E] (c : F) {k : ℕ} (hk : 0 < k) :
    ∃ (E₁ : Type) (_ : Field E₁) (_ : NumberField E₁) (_ : Algebra F E₁) (_ : Algebra E E₁)
      (_ : IsScalarTower F E E₁) (_ : IsGalois F E₁) (ν : E₁), ν ^ k = algebraMap F E₁ c := by
  have : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite ℚ F E
  obtain ⟨p, hps, hp⟩ := IsGalois.is_separable_splitting_field F E
  have := hp
  let q : Polynomial F := p * (Polynomial.X ^ k - Polynomial.C c)
  have hr : Polynomial.X ^ k - Polynomial.C c ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hk c
  have hq : q ≠ 0 := mul_ne_zero hps.ne_zero hr
  let E₁ := q.SplittingField
  have hsq := Polynomial.SplittingField.splits q
  have hq' : Polynomial.map (algebraMap F E₁) q ≠ 0 := Polynomial.map_ne_zero hq
  have homogeneous_submodule_as_span : (Polynomial.map (algebraMap F E₁) p).Splits :=
    hsq.of_dvd hq' (Polynomial.map_dvd _ (dvd_mul_right _ _))
  have hsr : (Polynomial.map (algebraMap F E₁) (Polynomial.X ^ k - Polynomial.C c)).Splits :=
    hsq.of_dvd hq' (Polynomial.map_dvd _ (dvd_mul_left _ _))
  have total_coeff_degree : (Polynomial.map (algebraMap F E₁) (Polynomial.X ^ k - Polynomial.C c)).degree ≠ 0 := by
    rw [Polynomial.degree_map, Polynomial.degree_X_pow_sub_C hk]
    exact_mod_cast hk.ne'
  obtain ⟨ν, hν⟩ := hsr.exists_eval_eq_zero total_coeff_degree
  let φ : E →ₐ[F] E₁ := Polynomial.IsSplittingField.lift E p homogeneous_submodule_as_span
  let _ : Algebra E E₁ := φ.toRingHom.toAlgebra
  have : NumberField E₁ := NumberField.of_module_finite F E₁
  have : Algebra.IsSeparable F E₁ := Algebra.IsSeparable.of_integral F E₁
  refine ⟨E₁, inferInstance, inferInstance, inferInstance, inferInstance, IsScalarTower.of_algHom φ, {}, ν, ?_⟩
  simpa [sub_eq_zero] using hν

namespace transcendence_cone_data
variable {G : ℕ → ℕ} {n : ℕ} (X : transcendence_cone_data n)

private theorem cone_pred_generator {g : ℕ} (hg : 2 ≤ g) (l : Fin n) : bounded_dependence_with_constant g X.τ (X.τ l) := by
  refine ⟨MvPolynomial.X none - MvPolynomial.X (some l), fun h => ?_, ?_, by simp⟩
  · have := congrArg (eval fun o : Option (Fin n) => o.elim (1 : ℤ) fun _ => 0) h
    simp at this
  · rw [sub_eq_add_neg]
    exact poly_degree_monotone_algebraic_independence_bounding hg ((bounded_poly_closure_properties_holds (Option (Fin n)) (Option (Fin n)) 1 1 (MvPolynomial.X none) (-MvPolynomial.X (some l))).2.2.2.2.2.1
      (degree_of_variable _) ((bounded_poly_closure_properties_holds _ (Option (Fin n)) 1 1 (MvPolynomial.X (some l)) 0).2.2.2.2.1 (degree_of_variable _)))

private theorem aeval_transfer_via_cone (hV : evaluation_at_maximal_ideal G) {E : Type} [Field E] (z : ring_hom_data X.K E) {S : ℕ}
    (hnS : n ≤ S) (hgen : X.good_hypothesis z (G S)) {ι : Type} [Fintype ι] (w : ι → X.K) (hw : ∀ i, bounded_dependence_with_constant S X.τ (w i))
    (P : MvPolynomial ι ℤ) (hP : bounded_height_number_field_structure S P) (h0 : aeval (z.val ∘ w) P = 0) : aeval w P = 0 :=
  (((hV S n X E z hnS hgen).2.2 ι w hw).1 P).2 hP h0

private theorem cone_valuation_downward (hV : evaluation_at_maximal_ideal G) {E : Type} [Field E] (z : ring_hom_data X.K E) {σ S : ℕ} (hnS : n ≤ S)
    (h_sigma_in_s : σ ≤ S) (h2 : 2 ≤ S) (hgen : X.good_hypothesis z (G S)) (hL : X.valuation_basis_data z.val S) : X.valuation_basis_data z.val σ := by
  intro L _ ρ y hy
  obtain ⟨a, ha, h_tsupport_subset_2⟩ := hL L ρ y (evaluation_divisibility_monotone h_sigma_in_s hy)
  refine ⟨a, ?_, h_tsupport_subset_2⟩
  obtain ⟨H, h_alg_indep_apply, h_second_component_24, h_elimination_bound⟩ := hy
  refine ⟨H, h_alg_indep_apply, h_second_component_24, ?_⟩
  have hw : ∀ o : Option (Fin n), bounded_dependence_with_constant S X.τ (o.elim a X.τ) := by
    intro o; cases o
    · exact ha
    · exact X.cone_pred_generator h2 _
  refine X.aeval_transfer_via_cone hV z hnS hgen _ hw H (poly_degree_monotone_algebraic_independence_bounding h_sigma_in_s h_second_component_24) ?_
  apply ρ.injective
  rw [← aeval_commutes_ring_hom, map_zero, ← h_elimination_bound]
  congr 2
  funext o; cases o
  · exact h_tsupport_subset_2
  · rfl

end transcendence_cone_data

namespace System
variable (Q : System)

private theorem system_pow_ring_hom_commutes {A B : Type} [Field A] [Field B] (ρ : A →+* B) (y : Fin Q.N → A) (p : Fin Q.N) :
    Q.pow (ρ ∘ y) p = ρ (Q.pow y p) := by
  unfold System.pow; split_ifs <;> simp

private theorem system_solution_ring_hom_reflect {A B : Type} [Field A] [Field B] (ρ : A →+* B) (y : Fin Q.N → A)
    (h : Q.is_cone_point (ρ ∘ y)) : Q.is_cone_point y := by
  obtain ⟨h1, l, h2⟩ := h
  refine ⟨fun i => ρ.injective ?_, l, fun h0 => h2 ?_⟩
  · rw [← aeval_commutes_ring_hom, h1, map_zero]
  · rw [aeval_commutes_ring_hom, h0, map_zero]

private theorem size_monotone_inductive_step_arithmetic {s s' : ℕ} (h : s ≤ s') (hs : Q.has_nat_size s) : Q.has_nat_size s' :=
  ⟨hs.1.trans h, fun i => ⟨poly_degree_monotone_algebraic_independence_bounding h (hs.2 i).1, fun S => ⟨poly_degree_monotone_algebraic_independence_bounding h ((hs.2 i).2 S).1,
    poly_degree_monotone_algebraic_independence_bounding h ((hs.2 i).2 S).2⟩⟩⟩

end System

private theorem transcendence_cone_data.cone_vanishing_at_smaller_exponent {n : ℕ} {X : transcendence_cone_data n} {E : Type} [Field E] {z : ring_hom_data X.K E} {e e' : ℕ} (h : e' ≤ e)
    (hz : X.good_hypothesis z e) : X.good_hypothesis z e' :=
  fun f hf => hz f (evaluation_divisibility_monotone h hf)

theorem cone_property_lift_implies_mass_distribution : cone_property_7 := by
  intro h_left_kernel_4 G G' hL _ hV h_option_equiv_eq orthogonality_hyp s e n Q F _ _ x p₀ T hQs lattice_eq_2 hx hwt hx0 hns orthogonal_bracket_yields_scalar h_extra_60 hsize
  have hG := hL.1
  set t : Fin n → F := fun l => Q.pow x (T l) / Q.pow x p₀
  obtain ⟨s₁, hs₁, h_step_result, h_bound_97⟩ := orthogonality_hyp (G s)
  have hsG : s + 2 ≤ G s := lift_growth_lower_bound_height_bound_implication_chain hG s
  have hW : 0 < Q.W := lattice_eq_2.weights.1
  have h_log_sum_bound : 2 * Q.N + Q.W ≤ s := by have := hQs.1; omega
  have h2 : G s ≤ G^[2] s := hG.1 (by omega)
  have s1_le_iterate : s₁ ≤ G^[2] s := h_step_result
  have s1_iterate_le : s₁ ≤ G^[3] e := s1_le_iterate.trans (iterate_monotone_derivation_valuation_main hG (i := 2) (j := 3) (by norm_num) orthogonal_bracket_yields_scalar)
  have g_le_lift_bound : G s₁ ≤ G^[3] s := hG.1 h_step_result
  have h_growth_bound_2 : G s₁ ≤ G^[3] e := g_le_lift_bound.trans (iterate_monotone_derivation_valuation_main hG le_rfl orthogonal_bracket_yields_scalar)
  have g_le_g_prime_2 : G s₁ ≤ G' s := lift_succ_le hL g_le_lift_bound (by norm_num)
  have h_s1_le_bound : s₁ ≤ G' s := lift_succ_le hL s1_le_iterate (by norm_num)
  have h_not_alg_dep_2 : ¬ bounded_algebraic_dependence (G (G^[3] e)) t := fun h =>
    h_extra_60 (eval_vanishes_monotone (lift_succ_le hL (i := 4) (Function.iterate_succ_apply' G 3 e).symm.le (by norm_num)) h)
  obtain ⟨X, E, _, _, _, z, l_prime_exists, hrank, h_second_intro, symplectic_faithful, hτ, h_remainder_23, h_final_2⟩ :=
    h_option_equiv_eq s₁ (G^[3] e) n F t (by omega) s1_iterate_le h_not_alg_dep_2
  have := l_prime_exists
  have hw₀ : 0 < (Q.wt p₀).toNat := by omega
  obtain ⟨E₁, _, _, _, _, _, _, ν, hν⟩ := galois_kth_root_exists F E (x p₀) hw₀
  have h_last_14 : algebraMap F E₁ (x p₀) ≠ 0 := (map_ne_zero _).2 hx0
  have h_nonneg_7 : ν ≠ 0 := by
    rintro rfl
    rw [zero_pow hw₀.ne'] at hν
    exact h_last_14 hν.symm
  set x₁ : Fin Q.N → E₁ := Q.loc_scale ν⁻¹ (algebraMap F E₁ ∘ x) with hx₁
  obtain ⟨h_lift_result, h_vardi, -⟩ := h_left_kernel_4 Q F E₁ (algebraMap F E₁) x ν⁻¹ lattice_eq_2 hx (inv_ne_zero h_nonneg_7)
  have h_x1_eq_one : x₁ p₀ = 1 := by
    simp only [hx₁, System.loc_scale, Function.comp]
    rw [← Int.toNat_of_nonneg hwt.le, zpow_natCast, inv_pow, hν, inv_mul_cancel₀ h_last_14]
  have h_wilson_identity : ν⁻¹ ^ Q.W * algebraMap F E₁ (Q.pow x p₀) = 1 := by
    have h1 : Q.pow x₁ p₀ = 1 := by
      unfold System.pow
      simp only [hwt, ↓reduceIte, h_x1_eq_one, one_pow]
    rw [← h_vardi p₀]
    exact h1
  have h_pow_ratio : ∀ p, Q.pow x₁ p = algebraMap F E₁ (Q.pow x p / Q.pow x p₀) := by
    intro p
    have kernel_nonzero : algebraMap F E₁ (Q.pow x p₀) ≠ 0 := fun h => by
      rw [h, mul_zero] at h_wilson_identity
      exact zero_ne_one h_wilson_identity
    rw [h_vardi p, map_div₀, eq_div_iff kernel_nonzero]
    linear_combination (algebraMap F E₁ (Q.pow x p)) * h_wilson_identity
  have algebra_map_eq_2 : algebraMap E E₁ ∘ z.val ∘ X.τ = algebraMap F E₁ ∘ t := by
    rw [hτ]
    funext l
    simp [IsScalarTower.algebraMap_apply F E E₁]
  have hss : s + s * s ≤ G s := by
    have h1 := hG.2 s
    have h3 : (s + 2) ^ 2 ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have h_bounded_dep_18 : ∀ p, bounded_dependence_with_constant (G s) (algebraMap E E₁ ∘ z.val ∘ X.τ) (x₁ p) := by
    intro p
    rw [algebra_map_eq_2]
    by_cases hp : 0 < Q.wt p
    · have hdvd : Q.wt p ≤ (Q.W : ℤ) := Int.le_of_dvd (by exact_mod_cast hW) (lattice_eq_2.weights.2.1 p hp.ne')
      have hk : 0 < Q.W / (Q.wt p).toNat := Nat.div_pos (by omega) (by omega)
      have local_witness : Q.W / (Q.wt p).toNat ≤ Q.W := Nat.div_le_self _ _
      have bounded_integral_power_and_root : x₁ p ^ (Q.W / (Q.wt p).toNat) = algebraMap F E₁ (Q.pow x p / Q.pow x p₀) := by
        rw [← h_pow_ratio p]
        unfold System.pow
        simp only [hp, ↓reduceIte]
      have h := cone_pred_power_degree_bound hk (bounded_integral_power_and_root ▸ algebraic_independence_sum_extension (algebraMap F E₁) (hsize p))
      refine evaluation_divisibility_monotone ?_ h
      have : s * (Q.W / (Q.wt p).toNat) ≤ s * s := Nat.mul_le_mul_left _ (by omega)
      omega
    · rcases (lattice_eq_2.point F x hx).2.1 p (not_lt.1 hp) with h0 | ⟨hw0, h1⟩
      · have : x₁ p = 0 := by simp [hx₁, System.loc_scale, h0]
        rw [this]
        exact divisibility_at_zero_divisibility_degree_wronskian_bound (by      omega)
      · have : x₁ p = 1 := by simp [hx₁, System.loc_scale, h1, hw0]
        rw [this]
        exact base_case_schanuel_main_existence (by      omega)
  have good_hypothesis_2 : X.good_hypothesis z (G s₁) := transcendence_cone_data.cone_vanishing_at_smaller_exponent h_growth_bound_2 symplectic_faithful
  have hensel_lift_eq := X.cone_valuation_downward hV z (σ := G s) (S := s₁) (by omega) hs₁.le (by omega) good_hypothesis_2 h_final_2
  choose x' bounded_dependence_2 h_choose_8 using fun p => hensel_lift_eq E₁ (algebraMap E E₁) (x₁ p) (h_bounded_dep_18 p)
  have h_alg_map_comp : algebraMap E E₁ ∘ z.val ∘ x' = x₁ := funext h_choose_8
  have valuation_eq : Q.is_cone_point (z.val ∘ x') := Q.system_solution_ring_hom_reflect (algebraMap E E₁) _ (by rw [h_alg_map_comp]; exact h_lift_result)
  have bounded_submodule_family : X.good_tuple_structure_truncated_gauge_approximation (G s) x' := ⟨by omega, bounded_dependence_2⟩
  obtain ⟨h_bound_56, h_cardinality_bound_2, h_cardinality_2, hcard, hfo, h_size_monotone⟩ := h_bound_97 n Q X E z x' (Q.size_monotone_inductive_step_arithmetic (by omega) hQs) lattice_eq_2
    (by omega) bounded_submodule_family (transcendence_cone_data.cone_vanishing_at_smaller_exponent (iterate_monotone_derivation_valuation_main hG (i := 2) (j := 3) (by norm_num) orthogonal_bracket_yields_scalar) symplectic_faithful) h_remainder_23 h_final_2 valuation_eq
  have w_in_s : ∀ p, bounded_dependence_with_constant s₁ X.τ (x' p) := fun p => evaluation_divisibility_monotone hs₁.le (bounded_dependence_2 p)
  have h_x_prime_val : x' p₀ = 1 := by
    have frame_derivative_formula : z.val (x' p₀) = 1 := (algebraMap E E₁).injective (by rw [map_one]; exact (h_choose_8 p₀).trans h_x1_eq_one)
    have h := X.aeval_transfer_via_cone hV z (S := s₁) (by omega) good_hypothesis_2 x' w_in_s (MvPolynomial.X p₀ - 1)
      (poly_degree_monotone_algebraic_independence_bounding (by omega) (cone_pred_X_minus_one p₀)) (by simp [frame_derivative_formula])
    simpa [sub_eq_zero] using h
  have pow_eq_tau : ∀ l, Q.pow x' (T l) = X.τ l := by
    intro l
    let w : Fin Q.N ⊕ Fin n → X.K := Sum.elim x' X.τ
    let A : MvPolynomial (Fin Q.N ⊕ Fin n) ℤ :=
      if 0 < Q.wt (T l) then MvPolynomial.X (Sum.inl (T l)) ^ (Q.W / (Q.wt (T l)).toNat) else 0
    have sup_tangent_det_pos : ∀ (K : Type) [Field K] (v : Fin Q.N ⊕ Fin n → K),
        aeval v (A - MvPolynomial.X (Sum.inr l)) = Q.pow (v ∘ Sum.inl) (T l) - v (Sum.inr l) := by
      intro K _ v
      simp only [A, System.pow]
      split_ifs <;> simp
    have submodule_closure_2 : ∀ i, bounded_dependence_with_constant s₁ X.τ (w i) := by
      rintro (p | l)
      exacts [w_in_s p, X.cone_pred_generator (by omega) l]
    have hA : bounded_height_number_field_structure s A := by
      simp only [A]
      split_ifs
      · exact poly_degree_monotone_algebraic_independence_bounding (le_trans (Nat.div_le_self _ _) (by omega)) (monomial_genericity _ _)
      · exact (bounded_poly_closure_properties_holds (Fin Q.N ⊕ Fin n) (Fin Q.N ⊕ Fin n) s s 0 0).2.1
    have hPb : bounded_height_number_field_structure s₁ (A - MvPolynomial.X (Sum.inr l)) := by
      rw [sub_eq_add_neg]
      refine poly_degree_monotone_algebraic_independence_bounding (g := s + 1) (by omega) ((bounded_poly_closure_properties_holds _ (Fin Q.N ⊕ Fin n) s s A (-MvPolynomial.X (Sum.inr l))).2.2.2.2.2.1 hA ?_)
      exact (bounded_poly_closure_properties_holds _ (Fin Q.N ⊕ Fin n) s s (MvPolynomial.X (Sum.inr l)) 0).2.2.2.2.1
        (poly_degree_monotone_algebraic_independence_bounding (by omega) (degree_of_variable _))
    have h := X.aeval_transfer_via_cone hV z (by omega) good_hypothesis_2 w submodule_closure_2 _ hPb ?_
    · rw [sup_tangent_det_pos] at h
      simpa [w, sub_eq_zero] using h
    · rw [sup_tangent_det_pos]
      apply (algebraMap E E₁).injective
      rw [map_sub, map_zero, ← Q.system_pow_ring_hom_commutes, sub_eq_zero]
      have h1 : algebraMap E E₁ ∘ (z.val ∘ w) ∘ Sum.inl = x₁ := by rw [← h_alg_map_comp]; rfl
      have h2 := congrFun algebra_map_eq_2 l
      simp only [Function.comp_apply] at h2
      rw [h1, h_pow_ratio]
      exact h2.symm
  refine ⟨X, E, inferInstance, inferInstance, inferInstance, z, x', l_prime_exists, hrank.trans g_le_g_prime_2, ?_,
    transcendence_cone_data.cone_vanishing_at_smaller_exponent (show e ≤ G^[3] e from iterate_monotone_derivation_valuation_main hG (i := 0) (by norm_num) le_rfl) symplectic_faithful, ?_, ?_, hfo⟩
  · obtain ⟨h1, h2, r, w, ⟨hr, hw⟩, h3, h4⟩ := h_second_intro
    exact ⟨h1.trans g_le_g_prime_2, h2, r, w, ⟨hr.trans g_le_g_prime_2, fun i => evaluation_divisibility_monotone g_le_g_prime_2 (hw i)⟩, h3, h4⟩
  · obtain ⟨-, -, r, w, ⟨hr, hw⟩, h3, -⟩ := h_second_intro
    refine ⟨Q.size_monotone_inductive_step_arithmetic (lift_succ_le hL (i := 0) le_rfl (by norm_num)) hQs,
      ⟨X.basis.1, by omega, r, hr.trans g_le_g_prime_2, w, fun i => evaluation_divisibility_monotone g_le_g_prime_2 (hw i), h3⟩,
      ⟨h_bound_56, h_cardinality_bound_2, hcard.trans (by exact_mod_cast (lift_succ_le hL (i := 2) le_rfl (by norm_num))), ⟨p₀, hwt, h_x_prime_val⟩,
        fun l => ⟨T l, pow_eq_tau l⟩⟩, fun w hw => ?_⟩
    obtain ⟨⟨hr', hw'⟩, hd⟩ := h_size_monotone w hw
    refine ⟨⟨hr'.trans h_s1_le_bound, fun i => evaluation_divisibility_monotone h_s1_le_bound (hw' i)⟩, fun p hp => ?_⟩
    obtain ⟨a, ha, ha'⟩ := hd p hp
    exact ⟨a, evaluation_divisibility_monotone h_s1_le_bound ha, ha'⟩
  · refine ⟨valuation_eq, h_cardinality_2, E₁, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, ν, h_nonneg_7, ?_⟩
    rw [h_alg_map_comp]
    funext p
    simp only [hx₁, System.loc_scale, Function.comp_apply]
    rw [← mul_assoc, ← mul_zpow, mul_inv_cancel₀ h_nonneg_7, one_zpow, one_mul]

end bounded_height_framework.height_bound_conjectures_2.Cone
