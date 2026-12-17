import Proofs.transcendence_bivariate_poly
import Proofs.dual_module_truncation
noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding.bounded_poly_construction
open MvPolynomial reduced_basis_valuation IntermediateField

abbrev swap_fin_two_bounded_poly_construction : Equiv.Perm (Fin 2) := Equiv.swap 0 1

theorem aeval_rename_swap_eq_swap_aeval {K : Type} [CommRing K] [Algebra ℂ K] (a b : K) (f : MvPolynomial (Fin 2) ℂ) :
    aeval ![a, b] (rename swap_fin_two_bounded_poly_construction f) = aeval ![b, a] f := by
  rw [aeval_rename, show (![a, b] ∘ swap_fin_two_bounded_poly_construction : Fin 2 → K) = ![b, a] from by funext j; fin_cases j <;> rfl]

theorem irreducible_under_swap {G : MvPolynomial (Fin 2) ℂ} (hG : Irreducible G) : Irreducible (rename swap_fin_two_bounded_poly_construction G) :=
  (MulEquiv.irreducible_iff (renameEquiv ℂ swap_fin_two_bounded_poly_construction).toMulEquiv).2 hG

theorem swap_rename_involutive (f : MvPolynomial (Fin 2) ℂ) : rename swap_fin_two_bounded_poly_construction (rename swap_fin_two_bounded_poly_construction f) = f := by
  rw [rename_rename]
  have : (swap_fin_two_bounded_poly_construction ∘ swap_fin_two_bounded_poly_construction : Fin 2 → Fin 2) = id := by funext j; fin_cases j <;> rfl
  rw [this, rename_id_apply]

theorem divisibility_preserved_under_swap {G H : MvPolynomial (Fin 2) ℂ} (h : rename swap_fin_two_bounded_poly_construction G ∣ rename swap_fin_two_bounded_poly_construction H) : G ∣ H := by
  have := map_dvd (rename swap_fin_two_bounded_poly_construction : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ) h
  rwa [swap_rename_involutive, swap_rename_involutive] at this

theorem vec_cons_eq_fin_two_function {K : Type} (z : Fin 2 → K) : ![z 0, z 1] = z := by
  funext j; fin_cases j <;> rfl

theorem exists_generator_not_in_base (C : two_generator_field_structure) : ∃ j, ∀ c : ℂ, C.z j ≠ algebraMap ℂ C.K c := by
  by_contra h
  push Not at h
  obtain ⟨x, hx, -⟩ := C.def_X.finite_type_integral_finitely_generated
  have hle : adjoin ℂ (Set.range C.z) ≤ ⊥ := by
    rw [adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    obtain ⟨c, hc⟩ := h j
    rw [hc]; exact IntermediateField.algebraMap_mem _ c
  rw [C.top] at hle
  have hxb : x ∈ (⊥ : IntermediateField ℂ C.K) := hle (mem_top (x := x))
  obtain ⟨c, rfl⟩ := mem_bot.1 hxb
  exact hx (isAlgebraic_algebraMap c)

theorem irreducible_vanishing_implies_divides (C : two_generator_field_structure) {G : MvPolynomial (Fin 2) ℂ} (hG : Irreducible G)
    (h0 : aeval C.z G = 0) {H : MvPolynomial (Fin 2) ℂ} (hH : aeval C.z H = 0) : G ∣ H := by
  rw [← vec_cons_eq_fin_two_function C.z] at h0 hH
  by_cases h1 : ∀ c : ℂ, C.z 1 ≠ algebraMap ℂ C.K c
  · exact monic_minpoly_divides _ _ (not_in_image_implies_transcendental_valuation_ring_transcendence h1) hG h0 hH
  · obtain ⟨j, hj⟩ := exists_generator_not_in_base C
    have hj0 : j = 0 := by
      fin_cases j
      · rfl
      · exact absurd hj h1
    subst hj0
    apply divisibility_preserved_under_swap
    refine monic_minpoly_divides (C.z 1) (C.z 0) (not_in_image_implies_transcendental_valuation_ring_transcendence hj) (irreducible_under_swap hG) ?_ ?_
    · rw [aeval_rename_swap_eq_swap_aeval]; exact h0
    · rw [aeval_rename_swap_eq_swap_aeval]; exact hH

theorem linear_polynomial_nonzero (c : ℂ) : (X 1 - MvPolynomial.C c : MvPolynomial (Fin 2) ℂ) ≠ 0 := by
  intro h
  have := congrArg (eval ![0, c + 1]) h
  simp at this

theorem linear_polynomial_degree_in_var0 (c : ℂ) : (X 1 - MvPolynomial.C c : MvPolynomial (Fin 2) ℂ).degreeOf 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  refine (degreeOf_sub_le _ _ _).trans ?_
  simp [degreeOf_X, degreeOf_C]

theorem divisibility_bounds_degree {G H : MvPolynomial (Fin 2) ℂ} (h : G ∣ H) (hH : H ≠ 0) (j : Fin 2) :
    G.degreeOf j ≤ H.degreeOf j := by
  obtain ⟨r, rfl⟩ := h
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hH) (right_ne_zero_of_mul hH)]
  omega

section
variable {K : Type} [Field K] [Algebra ℂ K] (z : Fin 2 → K) (G : MvPolynomial (Fin 2) ℂ)

theorem transcendental_and_finite_dim (hG : Irreducible G) (existence_of_differentiable_determinant_function : ∀ f, aeval z f = 0 ↔ G ∣ f)
    (htop : adjoin ℂ (Set.range z) = ⊤) (total_coeff_degree : 0 < G.degreeOf 0) :
    Transcendental ℂ (z 1) ∧ FiniteDimensional ℂ⟮z 1⟯ K := by
  have pred_trace : Transcendental ℂ (z 1) := by
    intro ha
    obtain ⟨c, hc⟩ := algebraic_over_complex_is_in_image ha
    have hd : G ∣ X 1 - MvPolynomial.C c := (existence_of_differentiable_determinant_function _).1 (by simp [hc])
    have := divisibility_bounds_degree hd (linear_polynomial_nonzero c) 0
    rw [linear_polynomial_degree_in_var0] at this
    omega
  refine ⟨pred_trace, ?_⟩
  let F := ℂ⟮z 1⟯
  let w : F := ⟨z 1, mem_adjoin_simple_self ℂ (z 1)⟩
  let φ : MvPolynomial (Fin 1) ℂ →+* F := (aeval fun _ : Fin 1 => w).toRingHom
  have hcomp : (algebraMap F K).comp φ = (aeval fun _ : Fin 1 => z 1).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [φ]
    · intro i; simp [φ, w]
  have hinj : Function.Injective ((algebraMap F K).comp φ) := by
    rw [hcomp]
    have h := (algebraicIndependent_unique_type_iff (ι := Fin 1) (x := fun _ : Fin 1 => z 1)).2 pred_trace
    exact algebraicIndependent_iff_injective_aeval.1 h
  have hφ : Function.Injective φ := fun a b h => hinj (by simp only [RingHom.comp_apply, h])
  let P := (finSuccEquiv ℂ 1 G).map φ
  have hP0 : P ≠ 0 := by
    intro h
    have : finSuccEquiv ℂ 1 G = 0 :=
      Polynomial.map_injective φ hφ (by rw [Polynomial.map_zero]; exact h)
    exact hG.ne_zero ((finSuccEquiv ℂ 1).injective (by rw [this, map_zero]))
  have hPe : Polynomial.aeval (z 0) P = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, ← aeval_two_var_decomposition_valuation_ring_transcendence, vec_cons_eq_fin_two_function]
    exact (existence_of_differentiable_determinant_function G).2 dvd_rfl
  have ha : IsAlgebraic F (z 0) := ⟨P, hP0, hPe⟩
  have hint : IsIntegral F (z 0) := ha.isIntegral
  have hfd : FiniteDimensional F F⟮z 0⟯ := adjoin.finiteDimensional hint
  have h_in_ideal_prod : F⟮z 0⟯ = ⊤ := by
    apply restrictScalars_injective ℂ
    rw [adjoin_simple_adjoin_simple, restrictScalars_top, ← htop]
    congr 1
    ext a
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two]
    tauto
  rw [h_in_ideal_prod] at hfd
  exact LinearEquiv.finiteDimensional (topEquiv (F := F) (E := K)).toLinearEquiv

theorem is_algebraic_extension (hG : Irreducible G) (existence_of_differentiable_determinant_function : ∀ f, aeval z f = 0 ↔ G ∣ f)
    (htop : adjoin ℂ (Set.range z) = ⊤) : alg_closed_char_zero_with_transcendental_ext ℂ K := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  by_cases h0 : 0 < G.degreeOf 0
  · exact ⟨z 1, transcendental_and_finite_dim z G hG existence_of_differentiable_determinant_function htop h0⟩
  · have h1 : 0 < G.degreeOf 1 := by
      by_contra h1
      have hj : ∀ j, G.degreeOf j ≤ 0 := by
        intro j; fin_cases j
        · exact Nat.le_of_not_lt h0
        · exact Nat.le_of_not_lt h1
      have hc := truncation_roundtrip G 0 hj
      simp [q_cross_term] at hc
      rw [← hc] at hG
      exact hG.not_isUnit ((is_unit_subring_iff _).2 ⟨_, fun h => hG.ne_zero (by rw [h, map_zero]), rfl⟩)
    have hd : 0 < (rename swap_fin_two_bounded_poly_construction G).degreeOf 0 := by
      have := degreeOf_rename_of_injective (Equiv.injective swap_fin_two_bounded_poly_construction) (p := G) 1
      rw [show swap_fin_two_bounded_poly_construction 1 = 0 from rfl] at this
      rw [this]; exact h1
    have additive_surjective_kernel_lattice : ∀ f, aeval (z ∘ swap_fin_two_bounded_poly_construction) f = 0 ↔ rename swap_fin_two_bounded_poly_construction G ∣ f := by
      intro f
      rw [← aeval_rename, existence_of_differentiable_determinant_function]
      constructor
      · intro h; have := map_dvd (rename swap_fin_two_bounded_poly_construction : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] _) h; rwa [swap_rename_involutive] at this
      · intro h; have := map_dvd (rename swap_fin_two_bounded_poly_construction : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] _) h; rwa [swap_rename_involutive] at this
    have h_in_ideal_prod : adjoin ℂ (Set.range (z ∘ swap_fin_two_bounded_poly_construction)) = ⊤ := by
      rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ, htop]
    exact ⟨z 0, transcendental_and_finite_dim (z ∘ swap_fin_two_bounded_poly_construction) (rename swap_fin_two_bounded_poly_construction G) (irreducible_under_swap hG) additive_surjective_kernel_lattice h_in_ideal_prod hd⟩
end

section
variable (G : MvPolynomial (Fin 2) ℂ) [hp : (Ideal.span {G}).IsPrime]

abbrev Q := MvPolynomial (Fin 2) ℂ ⧸ Ideal.span {G}

def gen (j : Fin 2) : FractionRing (Q G) := algebraMap (Q G) _ (Ideal.Quotient.mk _ (X j))

theorem aeval_gen_eq_algebra_map (f : MvPolynomial (Fin 2) ℂ) :
    aeval (gen G) f = algebraMap (Q G) (FractionRing (Q G)) (Ideal.Quotient.mk _ f) := by
  have : (aeval (gen G) : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] FractionRing (Q G)) =
      (IsScalarTower.toAlgHom ℂ (Q G) (FractionRing (Q G))).comp (Ideal.Quotient.mkₐ ℂ _) :=
    MvPolynomial.algHom_ext fun i => by simp [gen]
  exact congrArg (fun φ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] FractionRing (Q G) => φ f) this

theorem aeval_gen_eq_zero_iff_dvd (f : MvPolynomial (Fin 2) ℂ) : aeval (gen G) f = 0 ↔ G ∣ f := by
  rw [aeval_gen_eq_algebra_map, ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · intro h; exact IsFractionRing.injective (Q G) (FractionRing (Q G)) (by rw [h, map_zero])
  · intro h; rw [h, map_zero]

theorem adjoin_gen_eq_top_bounded_poly_construction : adjoin ℂ (Set.range (gen G)) = ⊤ := by
  rw [eq_top_iff]
  intro k _
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := Q G) k
  have hm : ∀ a : Q G, algebraMap (Q G) (FractionRing (Q G)) a ∈ adjoin ℂ (Set.range (gen G)) := by
    intro a
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [← aeval_gen_eq_algebra_map]
    apply algebra_adjoin_le_adjoin
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨f, rfl⟩
  exact div_mem (hm a) (hm b)
end

def alt_to_smooth_curve (G : MvPolynomial (Fin 2) ℂ) (hG : Irreducible G) : two_generator_field_structure :=
  haveI : (Ideal.span {G}).IsPrime := (Ideal.span_singleton_prime hG.ne_zero).2 hG.prime
  { K := FractionRing (Q G)
    def_X := is_algebraic_extension (gen G) G hG (aeval_gen_eq_zero_iff_dvd G) (adjoin_gen_eq_top_bounded_poly_construction G)
    z := gen G
    top := adjoin_gen_eq_top_bounded_poly_construction G }

theorem aeval_z_G_eq_zero (G : MvPolynomial (Fin 2) ℂ) (hG : Irreducible G) :
    aeval (alt_to_smooth_curve G hG).z G = 0 := by
  have : (Ideal.span {G}).IsPrime := (Ideal.span_singleton_prime hG.ne_zero).2 hG.prime
  exact (aeval_gen_eq_zero_iff_dvd G G).2 dvd_rfl

end bounded_height_framework.algebraic_independence_bounding.bounded_poly_construction
