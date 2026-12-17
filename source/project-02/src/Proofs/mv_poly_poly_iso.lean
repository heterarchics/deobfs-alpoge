import Proofs.hensel_dvr_implications

noncomputable section

open scoped LaurentSeries
open Polynomial

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.smooth_approximation_tools_2.hahn_series_splitting.tale_chart_data
open integral_covering_and_lifting integral_covering_and_lifting.coefficient_bundle

variable {R : Type} [CommRing R]

private def mvPolynomial_to_polyPoly_algHom : MvPolynomial (Fin 2) R →ₐ[R] R[X][X] := MvPolynomial.aeval ![C X, X]

private def polyPoly_to_mvPolynomial_ringHom : R[X][X] →+* MvPolynomial (Fin 2) R :=
  eval₂RingHom (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1)

private theorem mvPoly_polyPoly_roundtrip (p : R[X][X]) : mvPolynomial_to_polyPoly_algHom (polyPoly_to_mvPolynomial_ringHom p) = p := by
  have h : (mvPolynomial_to_polyPoly_algHom.toRingHom.comp polyPoly_to_mvPolynomial_ringHom : R[X][X] →+* R[X][X]) = RingHom.id _ := by
    refine Polynomial.ringHom_ext' (Polynomial.ringHom_ext' ?_ ?_) ?_
    · ext r
      simp [polyPoly_to_mvPolynomial_ringHom, mvPolynomial_to_polyPoly_algHom, Polynomial.algebraMap_apply]
    · simp [polyPoly_to_mvPolynomial_ringHom, mvPolynomial_to_polyPoly_algHom]
    · simp [polyPoly_to_mvPolynomial_ringHom, mvPolynomial_to_polyPoly_algHom]
  exact RingHom.congr_fun h p

private theorem mvPoly_pderiv1_eq_derivative (G : MvPolynomial (Fin 2) R) :
    mvPolynomial_to_polyPoly_algHom (MvPolynomial.pderiv 1 G) = derivative (mvPolynomial_to_polyPoly_algHom G) := by
  induction G using MvPolynomial.induction_on with
  | C r => simp [mvPolynomial_to_polyPoly_algHom, Polynomial.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_mul, derivative_mul, hp]
    fin_cases n <;> simp [mvPolynomial_to_polyPoly_algHom, MvPolynomial.pderiv_X] <;> ring

private theorem eval2_mvPoly_to_polyPoly {T : Type} [CommRing T] [Algebra R T] (y z : T) (G : MvPolynomial (Fin 2) R) :
    eval₂ (eval₂RingHom (algebraMap R T) y) z (mvPolynomial_to_polyPoly_algHom G) = MvPolynomial.aeval ![y, z] G := by
  have h : ((eval₂RingHom (eval₂RingHom (algebraMap R T) y) z).comp mvPolynomial_to_polyPoly_algHom.toRingHom :
      MvPolynomial (Fin 2) R →+* T) = (MvPolynomial.aeval ![y, z]).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp [mvPolynomial_to_polyPoly_algHom, Polynomial.algebraMap_apply]
    · fin_cases i <;> simp [mvPolynomial_to_polyPoly_algHom]
  exact RingHom.congr_fun h G

private theorem aeval_polyPoly_to_mvPoly {T : Type} [CommRing T] [Algebra R T] (y z : T) (p : R[X][X]) :
    MvPolynomial.aeval ![y, z] (polyPoly_to_mvPolynomial_ringHom p) = eval₂ (eval₂RingHom (algebraMap R T) y) z p := by
  have h : ((MvPolynomial.aeval ![y, z]).toRingHom.comp polyPoly_to_mvPolynomial_ringHom : R[X][X] →+* T) =
      eval₂RingHom (eval₂RingHom (algebraMap R T) y) z := by
    refine Polynomial.ringHom_ext' (Polynomial.ringHom_ext' ?_ ?_) ?_
    · ext r
      simp [polyPoly_to_mvPolynomial_ringHom]
    · simp [polyPoly_to_mvPolynomial_ringHom]
    · simp [polyPoly_to_mvPolynomial_ringHom]
  exact RingHom.congr_fun h p

private theorem mvPoly_monomial_to_polyPoly (m : Fin 2 →₀ ℕ) (c : R) :
    mvPolynomial_to_polyPoly_algHom (MvPolynomial.monomial m c) = C (C c * X ^ (m 0)) * X ^ (m 1) := by
  simp only [mvPolynomial_to_polyPoly_algHom, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.algebraMap_apply, C_mul, C_pow,
    Algebra.algebraMap_self, RingHom.id_apply]
  ring

private theorem monic_under_weighted_degree_condition {a b : ℕ} (ha : 0 < a) {y z : R⸨X⸩} {F : MvPolynomial (Fin 2) R}
    (hF : bivariate_vanishing_with_weighted_degree_bound a b y z F) : (mvPolynomial_to_polyPoly_algHom F).Monic := by
  classical
  obtain ⟨G, hG⟩ : ∃ G, G = F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b := ⟨_, rfl⟩
  have hFG : F = MvPolynomial.X 1 ^ a + (G - MvPolynomial.X 0 ^ b) := by rw [hG]; ring
  have total_coeff_degree : (mvPolynomial_to_polyPoly_algHom G).degree < a := by
    rw [G.as_sum, map_sum]
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 ?_)
    intro m hm
    have hw := hF.2 m (hG ▸ hm)
    have hm1 : m 1 < a := by
      by_contra h
      push Not at h
      have : a * b ≤ m 1 * b := Nat.mul_le_mul_right _ h
      omega
    rw [mvPoly_monomial_to_polyPoly]
    exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) (by exact_mod_cast hm1)
  have h_log_height_nonneg_4 : (mvPolynomial_to_polyPoly_algHom (MvPolynomial.X 0 ^ b : MvPolynomial (Fin 2) R)).degree < a := by
    have : mvPolynomial_to_polyPoly_algHom (MvPolynomial.X 0 ^ b : MvPolynomial (Fin 2) R) = C (X ^ b) := by simp [mvPolynomial_to_polyPoly_algHom, C_pow]
    rw [this]
    exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast ha)
  have hX1 : mvPolynomial_to_polyPoly_algHom (MvPolynomial.X 1 ^ a : MvPolynomial (Fin 2) R) = X ^ a := by
    simp [mvPolynomial_to_polyPoly_algHom]
  rw [hFG, map_add, map_sub, hX1]
  exact monic_X_pow_add (lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt total_coeff_degree h_log_height_nonneg_4))

private theorem subsingleton_smooth (T : Type) [CommRing T] [Algebra R T] [Subsingleton T] :
    Algebra.Smooth R T := by
  rw [← RingHom.smooth_algebraMap]
  let ψ : Localization.Away (0 : R) →+* T :=
    IsLocalization.Away.lift (0 : R) (g := algebraMap R T) (isUnit_of_subsingleton _)
  have hψ : Function.Bijective ψ := by
    have : Subsingleton (Localization.Away (0 : R)) :=
      IsLocalization.subsingleton (M := Submonoid.powers (0 : R)) ⟨1, pow_one _⟩
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun t => ⟨0, Subsingleton.elim _ _⟩⟩
  have h : algebraMap R T = ψ.comp (algebraMap R (Localization.Away (0 : R))) :=
    RingHom.ext fun _ => Subsingleton.elim _ _
  rw [h]
  exact (RingHom.Smooth.holdsForLocalizationAway _ (0 : R)).comp (RingHom.Smooth.of_bijective hψ)

set_option maxHeartbeats 800000 in
theorem smooth_localization_away_derivative (hS : main_structure_prop) [IsDomain R] {g : ℕ} {D : step_function_structure_matrix_step_filtration_foundations R g} {a b : ℕ} (ha : 0 < a)
    (hb : 0 < b) (hab : a.Coprime b) {y z : R⸨X⸩} (hy : y ∈ D.ring) (hz : z ∈ D.ring) (integrality_result : leading_term_at_k a y)
    (obtain_decomp : leading_term_at_k b z) {F : MvPolynomial (Fin 2) R} (hF : bivariate_vanishing_with_weighted_degree_bound a b y z F)
    (h_nilpotent_3 : ∀ x ∈ D.ring, MvPolynomial.aeval ![y, z] (MvPolynomial.pderiv 1 F) * x ∈
      Algebra.adjoin R ({y, z} : Set R⸨X⸩)) :
    Algebra.Smooth R (Localization.Away
      (MvPolynomial.aeval ![(⟨y, hy⟩ : D.ring), ⟨z, hz⟩] (MvPolynomial.pderiv 1 F))) := by
  classical
  set P : D.ring := MvPolynomial.aeval ![(⟨y, hy⟩ : D.ring), ⟨z, hz⟩] (MvPolynomial.pderiv 1 F) with h_p_def_4
  have hcoe : ∀ G : MvPolynomial (Fin 2) R,
      ((MvPolynomial.aeval ![(⟨y, hy⟩ : D.ring), ⟨z, hz⟩] G : D.ring) : R⸨X⸩) = MvPolynomial.aeval ![y, z] G := by
    intro G
    have frame_derivative_formula : (fun i => D.ring.val (![(⟨y, hy⟩ : D.ring), ⟨z, hz⟩] i)) = ![y, z] := by
      funext i
      fin_cases i <;> rfl
    change D.ring.val _ = _
    rw [MvPolynomial.comp_aeval_apply, frame_derivative_formula]
  by_cases hP0 : P = 0
  · have : Subsingleton (Localization.Away P) :=
      IsLocalization.subsingleton (M := Submonoid.powers P) ⟨1, by simp [hP0]⟩
    exact subsingleton_smooth _
  set T := Localization.Away P
  set imag_part : T := algebraMap D.ring T ⟨y, hy⟩
  set complex_test_function : T := algebraMap D.ring T ⟨z, hz⟩
  let _ : Algebra R[X] T := (eval₂RingHom (algebraMap R T) imag_part).toAlgebra
  have hST : algebraMap R[X] T = eval₂RingHom (algebraMap R T) imag_part := rfl
  have : IsScalarTower R R[X] T := IsScalarTower.of_algebraMap_eq fun r => by
    rw [hST, Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, coe_eval₂RingHom, eval₂_C]
  let ev : R[X][X] →+* D.ring := eval₂RingHom (eval₂RingHom (algebraMap R D.ring) ⟨y, hy⟩) ⟨z, hz⟩
  have hcomp : (algebraMap D.ring T).comp (eval₂RingHom (algebraMap R D.ring) ⟨y, hy⟩) = algebraMap R[X] T := by
    refine Polynomial.ringHom_ext' ?_ ?_
    · ext r
      simp [hST, ← IsScalarTower.algebraMap_apply]
    · simp [hST, imag_part]
  have key : ∀ p : R[X][X], aeval complex_test_function p = algebraMap D.ring T (ev p) := by
    intro p
    rw [aeval_def, ← hcomp]
    exact (Polynomial.hom_eval₂ p _ _ _).symm
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ G : MvPolynomial (Fin 2) R, ev (mvPolynomial_to_polyPoly_algHom G) = MvPolynomial.aeval ![(⟨y, hy⟩ : D.ring), ⟨z, hz⟩] G :=
    fun G => eval2_mvPoly_to_polyPoly _ _ G
  let rational_pauli_element : StandardEtalePair R[X] :=
    { f := mvPolynomial_to_polyPoly_algHom F, monic_f := monic_under_weighted_degree_condition ha hF, g := derivative (mvPolynomial_to_polyPoly_algHom F), cond := ⟨1, 0, 1, by ring⟩ }
  have integer_primitive : aeval complex_test_function rational_pauli_element.g = algebraMap D.ring T P := by
    change aeval complex_test_function (derivative (mvPolynomial_to_polyPoly_algHom F)) = _
    rw [key, ← mvPoly_pderiv1_eq_derivative, homogeneous_form_eval_diophantine_approximation_main_2]
  have is_unit_preserved_under_ring_map : rational_pauli_element.HasMap complex_test_function := by
    refine ⟨?_, ?_⟩
    · change aeval complex_test_function (mvPolynomial_to_polyPoly_algHom F) = 0
      rw [key, homogeneous_form_eval_diophantine_approximation_main_2]
      have h0 : MvPolynomial.aeval ![(⟨y, hy⟩ : D.ring), ⟨z, hz⟩] F = 0 := Subtype.ext (by rw [hcoe]; exact hF.1)
      rw [h0, map_zero]
    · rw [integer_primitive]
      exact IsLocalization.Away.algebraMap_isUnit P
  let φ := rational_pauli_element.lift complex_test_function is_unit_preserved_under_ring_map
  have alg_map_injective : Function.Injective (algebraMap D.ring T) :=
    IsLocalization.injective T (powers_le_nonZeroDivisors_of_noZeroDivisors hP0)
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    let pair_type_of_A_F : StandardEtalePresentation R[X] rational_pauli_element.Ring :=
      { P := rational_pauli_element, x := rational_pauli_element.X, hasMap := rational_pauli_element.hasMap_X, lift_bijective := by
          rw [rational_pauli_element.lift_X_left]
          exact Function.bijective_id }
    obtain ⟨p, n, hpn⟩ := pair_type_of_A_F.exists_mul_aeval_x_g_pow_eq_aeval_x w
    have h1 : aeval complex_test_function p = 0 := by
      have := congrArg φ hpn
      rw [map_mul, hw, zero_mul, ← Polynomial.aeval_algHom_apply] at this
      have hx : φ pair_type_of_A_F.x = complex_test_function := rational_pauli_element.lift_X complex_test_function is_unit_preserved_under_ring_map
      rw [hx] at this
      exact this.symm
    rw [key] at h1
    have h2 : ev p = 0 := alg_map_injective (by rw [h1, map_zero])
    have h3 : MvPolynomial.aeval ![y, z] (polyPoly_to_mvPolynomial_ringHom p) = 0 := by
      rw [← hcoe, aeval_polyPoly_to_mvPoly]
      exact congrArg Subtype.val h2
    have h4 : mvPolynomial_to_polyPoly_algHom F ∣ p := by
      have := (hS.relation R a b y z ha hb hab integrality_result obtain_decomp).2.2.1 F (polyPoly_to_mvPolynomial_ringHom p) hF h3
      simpa [mvPoly_polyPoly_roundtrip] using map_dvd mvPolynomial_to_polyPoly_algHom this
    obtain ⟨c, rfl⟩ := h4
    have h5 : aeval rational_pauli_element.X (mvPolynomial_to_polyPoly_algHom F * c) = 0 := by
      rw [map_mul]
      have : aeval rational_pauli_element.X rational_pauli_element.f = 0 := rational_pauli_element.hasMap_X.1
      rw [show rational_pauli_element.f = mvPolynomial_to_polyPoly_algHom F from rfl] at this
      rw [this, zero_mul]
    have reduction_coordinate_height_dichotomy : w * aeval rational_pauli_element.X rational_pauli_element.g ^ n = 0 := by rw [show pair_type_of_A_F.g = rational_pauli_element.g from rfl, show pair_type_of_A_F.x = rational_pauli_element.X from rfl] at hpn; rw [hpn, h5]
    exact ((rational_pauli_element.hasMap_X.2.pow n).mul_left_eq_zero).1 reduction_coordinate_height_dichotomy
  have hsurj : Function.Surjective φ := by
    have hAB : Algebra.adjoin R ({y, z} : Set R⸨X⸩) ≤ D.ring :=
      Algebra.adjoin_le (Set.insert_subset_iff.2 ⟨hy, Set.singleton_subset_iff.2 hz⟩)
    have hA : ∀ c (hc : c ∈ Algebra.adjoin R ({y, z} : Set R⸨X⸩)),
        algebraMap D.ring T ⟨c, hAB hc⟩ ∈ φ.range := by
      intro c hc
      induction hc using Algebra.adjoin_induction with
      | mem c hc =>
        rcases hc with rfl | rfl
        · exact ⟨algebraMap R[X] rational_pauli_element.Ring X, (φ.commutes X).trans (by rw [hST, coe_eval₂RingHom, eval₂_X])⟩
        · exact ⟨rational_pauli_element.X, rational_pauli_element.lift_X complex_test_function is_unit_preserved_under_ring_map⟩
      | algebraMap r =>
        refine ⟨algebraMap R[X] rational_pauli_element.Ring (C r), (φ.commutes (C r)).trans ?_⟩
        rw [hST, coe_eval₂RingHom, eval₂_C, IsScalarTower.algebraMap_apply R D.ring T]
        rfl
      | add c d hc hd h_inductive_step_6 h1_2 =>
        have : (⟨c + d, hAB (add_mem hc hd)⟩ : D.ring) = ⟨c, hAB hc⟩ + ⟨d, hAB hd⟩ := rfl
        rw [this, map_add]
        exact add_mem h_inductive_step_6 h1_2
      | mul c d hc hd h_inductive_step_6 h1_2 =>
        have : (⟨c * d, hAB (mul_mem hc hd)⟩ : D.ring) = ⟨c, hAB hc⟩ * ⟨d, hAB hd⟩ := rfl
        rw [this, map_mul]
        exact mul_mem h_inductive_step_6 h1_2
    obtain ⟨L, hL⟩ : ∃ L, algebraMap D.ring T P * L = 1 ∧ L ∈ φ.range := by
      refine ⟨φ ↑rational_pauli_element.hasMap_X.2.unit⁻¹, ?_, ⟨_, rfl⟩⟩
      rw [← integer_primitive]
      have hx : φ rational_pauli_element.X = complex_test_function := rational_pauli_element.lift_X complex_test_function is_unit_preserved_under_ring_map
      rw [← hx, Polynomial.aeval_algHom_apply, ← map_mul, IsUnit.mul_val_inv, map_one]
    have hb' : ∀ x : D.ring, algebraMap D.ring T x ∈ φ.range := by
      intro x
      have hx := h_nilpotent_3 x x.2
      have hPx : (⟨_, hAB hx⟩ : D.ring) = P * x :=
        Subtype.ext (by rw [Subalgebra.coe_mul, h_p_def_4, hcoe])
      have h1 := hA _ hx
      rw [hPx] at h1
      have : algebraMap D.ring T x = algebraMap D.ring T (P * x) * L := by
        rw [map_mul, mul_comm (algebraMap D.ring T P), mul_assoc, hL.1, mul_one]
      rw [this]
      exact mul_mem h1 hL.2
    intro t
    obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers P) t
    obtain ⟨n, hn⟩ := s.2
    have : IsLocalization.mk' T x s = algebraMap D.ring T x * L ^ n := by
      rw [IsLocalization.mk'_eq_iff_eq_mul, ← hn, mul_assoc, map_pow, ← mul_pow, mul_comm L, hL.1, one_pow,
        mul_one]
    change ∃ a, φ a = IsLocalization.mk' T x s
    rw [this]
    exact mul_mem (hb' x) (pow_mem hL.2 n)
  have e : rational_pauli_element.Ring ≃ₐ[R[X]] T := AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩
  have : Algebra.Smooth R[X] T := Algebra.Smooth.of_equiv e
  have : Algebra.Smooth R R[X] := Algebra.Smooth.of_equiv (MvPolynomial.uniqueAlgEquiv R Unit)
  exact Algebra.Smooth.comp R R[X] T

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.smooth_approximation_tools_2.hahn_series_splitting.tale_chart_data
