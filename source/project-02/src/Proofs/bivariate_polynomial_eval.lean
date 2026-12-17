import Proofs.valuation_axiom_hierarchy

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.valuation_restriction_approximation_transfer
open valuation_derivation_degree.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate

section
variable {A B B' : Type} [CommRing A] [CommRing B] [CommRing B']

def eval_bivariate_bivariate_polynomial_evaluation (f : A →+* B) (x y : B) : A[X][Y] →+* B := eval₂RingHom (eval₂RingHom f x) y

theorem eval_bivariate_naturality (g : B →+* B') (f : A →+* B) (x y : B) (G : A[X][Y]) :
    g (eval_bivariate_bivariate_polynomial_evaluation f x y G) = eval_bivariate_bivariate_polynomial_evaluation (g.comp f) (g x) (g y) G := by
  have : g.comp (eval_bivariate_bivariate_polynomial_evaluation f x y) = eval_bivariate_bivariate_polynomial_evaluation (g.comp f) (g x) (g y) := by ext <;> simp [eval_bivariate_bivariate_polynomial_evaluation]
  exact congr($this G)

theorem eval_bivariate_map_commute (g : B →+* B') (f : A →+* B) (x y : B') (G : A[X][Y]) :
    eval_bivariate_bivariate_polynomial_evaluation g x y (G.map (mapRingHom f)) = eval_bivariate_bivariate_polynomial_evaluation (g.comp f) x y G := by
  have : (eval_bivariate_bivariate_polynomial_evaluation g x y).comp (mapRingHom (mapRingHom f)) = eval_bivariate_bivariate_polynomial_evaluation (g.comp f) x y := by ext <;> simp [eval_bivariate_bivariate_polynomial_evaluation]
  exact congr($this G)

theorem aeval_aeval_eq_eval_bivariate [Algebra A B] (x y : B) (G : A[X][Y]) : aevalAeval x y G = eval_bivariate_bivariate_polynomial_evaluation (algebraMap A B) x y G := by
  have : (aevalAeval x y : A[X][Y] →ₐ[A] B).toRingHom = eval_bivariate_bivariate_polynomial_evaluation (algebraMap A B) x y := by ext <;> simp [eval_bivariate_bivariate_polynomial_evaluation]
  exact congr($this G)

theorem aeval_aeval_map_ring_hom [Algebra B B'] (f : A →+* B) (x y : B') (G : A[X][Y]) :
    aevalAeval x y (G.map (mapRingHom f)) = eval_bivariate_bivariate_polynomial_evaluation ((algebraMap B B').comp f) x y G := by rw [aeval_aeval_eq_eval_bivariate, eval_bivariate_map_commute]

theorem aeval_aeval_eq_eval_map_bivariate_polynomial_evaluation [Algebra A B] (x y : B) (G : A[X][Y]) :
    aevalAeval x y G = (G.map (aeval x : A[X] →ₐ[A] B).toRingHom).eval y := by
  rw [aeval_aeval_eq_eval_bivariate, eval_map]; rfl

end

theorem w_condition_polynomial_root {F : Type} [Field F] (U : ValuationSubring F) {p : F[X]} {z : F} (h0 : p ≠ 0) (h : ∀ i, p.coeff i ∈ U)
    (hl : p.leadingCoeff⁻¹ ∈ U) (hz : p.eval z = 0) : z ∈ U := by
  have m := monic_mul_leadingCoeff_inv h0
  obtain ⟨q, e, -, hq⟩ := lifts_and_degree_eq_and_monic (f := algebraMap U F)
    ((lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, mul_mem (h i) hl⟩, (coeff_mul_C _ _ _).symm⟩) m
  obtain ⟨w, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := U) (K := F) (x := z)
    ⟨q, hq, by rw [← eval_map, e]; simp [hz]⟩
  exact w.2

variable {K L : Type} [Field K] [Field L] [Algebra K L] {x y : L}

def toscaled_adjugate_properties (x : L) : K[X] →+* K⟮x⟯ := (aeval (AdjoinSimple.gen K x)).toRingHom

theorem adjoinSimple_eval_hom_algebraMap (p : K[X]) : algebraMap K⟮x⟯ L (toscaled_adjugate_properties x p) = aeval x p :=
  (aeval_algebraMap_apply L (AdjoinSimple.gen K x) p).symm

theorem transcendental_alg_hom_injective (h : Transcendental K x) : Function.Injective (toscaled_adjugate_properties (K := K) x) := fun a b e =>
  transcendental_iff_injective.1 h (by rw [← adjoinSimple_eval_hom_algebraMap, ← adjoinSimple_eval_hom_algebraMap, e])

theorem aeval_map_eq_aevalAeval (G : K[X][Y]) : aeval y (G.map (toscaled_adjugate_properties x)) = aevalAeval x y G := by
  rw [aeval_aeval_eq_eval_map_bivariate_polynomial_evaluation, aeval_def, eval₂_map, eval_map]
  congr 1
  exact RingHom.ext adjoinSimple_eval_hom_algebraMap

theorem tower_top_of_pair_top (h : K⟮x, y⟯ = ⊤) : K⟮x⟯⟮y⟯ = ⊤ :=
  restrictScalars_injective K (by rw [adjoin_simple_adjoin_simple, h, restrictScalars_top])

theorem finrank_bound_by_natDegree (top : K⟮x, y⟯ = ⊤) (tr : Transcendental K x) {p : K[X][Y]} (h0 : p ≠ 0)
    (h : aevalAeval x y p = 0) : finrank K⟮x⟯ L ≤ p.natDegree := by
  have n : p.map (toscaled_adjugate_properties x) ≠ 0 := (Polynomial.map_ne_zero_iff (transcendental_alg_hom_injective tr)).2 h0
  have r : aeval y (p.map (toscaled_adjugate_properties x)) = 0 := by rw [aeval_map_eq_aevalAeval, h]
  have i : IsIntegral K⟮x⟯ y := IsAlgebraic.isIntegral ⟨_, n, r⟩
  rw [← finrank_top', ← tower_top_of_pair_top top, adjoin.finrank i, ← natDegree_map_eq_of_injective (transcendental_alg_hom_injective tr) p]
  exact natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ _ n r)

theorem monic_min_poly_divides (top : K⟮x, y⟯ = ⊤) (tr : Transcendental K x) {G p : K[X][Y]} (m : G.Monic)
    (hd : G.natDegree = finrank K⟮x⟯ L) (hG : aevalAeval x y G = 0) (h : aevalAeval x y p = 0) : G ∣ p := by
  rw [← modByMonic_eq_zero_iff_dvd m]
  by_contra n
  have r : aevalAeval x y (p %ₘ G) = 0 := by
    rw [modByMonic_eq_sub_mul_div, map_sub, map_mul, h, hG]; simp
  exact (natDegree_lt_natDegree n (degree_modByMonic_lt p m)).not_ge (hd ▸ finrank_bound_by_natDegree top tr n r)

theorem exists_nonzero_poly_vanishing_bivariate_polynomial_evaluation [IsAlgClosed K] [transcendence_cone_data K L] (tr : Transcendental K x) (y : L) :
    ∃ H : K[X][Y], H ≠ 0 ∧ aevalAeval x y H = 0 := by
  obtain ⟨_, _, _, _, e⟩ := transcendental_fraction_ring_extension tr
  have := transcendental_finite_dimensional_valuation_derivation_degree tr
  obtain ⟨H, h0, h⟩ := (IsFractionRing.isAlgebraic_iff K[X] K⟮x⟯ L).2 (Algebra.IsAlgebraic.isAlgebraic y)
  refine ⟨H, h0, ?_⟩
  rw [aeval_aeval_eq_eval_map_bivariate_polynomial_evaluation, eval_map, ← h, aeval_def]
  congr 1
  exact RingHom.ext fun p => (e p).symm

theorem inverse_of_transcendental_is_transcendental_valuation_restriction_approximation_transfer (tr : Transcendental K x) : Transcendental K x⁻¹ := fun h => tr (IsAlgebraic.inv_iff.1 h)

theorem valuation_closure_element [IsAlgClosed K] [transcendence_cone_data K L] (tr : Transcendental K x) (Q : place_type_measure_minkowski_constructions K L) (hx : Q.1 x ≤ 1) (hy : Q.1 y ≤ 1) :
    ∃ w, Q.1 w = 1 ∧ ∀ P : place_type_measure_minkowski_constructions K L, P.1 x ≤ 1 → P.1 w ≤ 1 ∧ P.1 (w * y) ≤ 1 := by
  rcases eq_or_ne y 0 with rfl | residual_vector
  · exact ⟨1, by simp⟩
  obtain ⟨o, ho⟩ := exists_place_over_prime (inverse_of_transcendental_is_transcendental_valuation_restriction_approximation_transfer tr) 0
  have ho' : 1 < o.1 x := by
    rw [map_zero, sub_zero, map_inv₀, inv_lt_one₀ ((Valuation.pos_iff _).2 (transcendental_ne_zero_valuation_derivation_degree tr))] at ho; exact ho
  obtain ⟨N, -, hN⟩ := exists_uniform_bound_for_valuation_degree (k := K) (F := L)
  set D : valuation_finsupp_type K L := (N + (monomial_weight K y)⁻.degree) • scaled_y0 o - (monomial_weight K y)⁻
  have hD : ∀ P : place_type_measure_minkowski_constructions K L, P.1 x ≤ 1 → D P = - (P.to_fin_conversion y)⁻ := fun P hP => by
    have : o ≠ P := fun e => ho'.not_ge (e ▸ hP)
    simp [D, this, negPart_def, valuation_of_element]
  obtain ⟨w, hw, e⟩ := hN D (by simp [D]) Q
  refine ⟨w, by rw [e, hD Q hx, negPart_eq_zero.2 ((Q.valuation_le_one_implies_int_val_nonneg y).2 hy)]; rfl, fun P hP => ?_⟩
  have := mem_bounded_iff_valuation_bound.1 hw P
  rw [hD P hP] at this
  refine ⟨this.trans ?_, ?_⟩
  · rw [← WithZero.exp_zero, WithZero.exp_le_exp]; simp
  · rw [map_mul, P.v_factors_through_W residual_vector]
    refine (mul_le_mul_left this _).trans ?_
    rw [← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp, negPart_def]
    omega

end bounded_height_framework.filter_structure_shift_lift_convexity.valuation_restriction_approximation_transfer
