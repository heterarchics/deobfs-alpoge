module
public import Proofs.cone_lift_height
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.main_log_height_bound_2
open MvPolynomial bounded_height_framework_2.V.primcodable_structure NumberField Height Module Fintype Matrix

theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_conditions g P) :
    bounded_height_number_field_conditions g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem poly_of_mv_poly_degree_monotone_number_field_approximation_and_witt_vectors_2 {σ : Type} {g g' : ℕ} (h : g ≤ g') {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : bounded_univariate_poly_of_mv g q) : bounded_univariate_poly_of_mv g' q :=
  ⟨hq.1.trans h, fun k => poly_degree_monotone_algebraic_independence_bounding h (hq.2 k)⟩

theorem bounded_algebraic_dependence_degree_monotone {σ F : Type} [CommRing F] {e e' : ℕ} (h : e ≤ e') {t : σ → F}
    (ht : has_small_degree_annihilator e t) : has_small_degree_annihilator e' t :=
  let ⟨H, h0, hb, hz⟩ := ht
  ⟨H, h0, poly_degree_monotone_algebraic_independence_bounding h hb, hz⟩

theorem eval_degree_bound_ring_hom {σ A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {e : ℕ} {t : σ → A}
    (ht : has_small_degree_annihilator e t) : has_small_degree_annihilator e (f ∘ t) := by
  obtain ⟨H, h0, hb, hz⟩ := ht
  refine ⟨H, h0, hb, ?_⟩
  have : aeval (f ∘ t) H = f (aeval t H) := by
    rw [aeval_def, aeval_def, eval₂_comp_left]
    congr 1
    exact RingHom.ext_int _ _
  rw [this, hz, map_zero]

theorem ideal_degree_bound_monotone {σ : Type} {g g' : ℕ} (h : g ≤ g') {I : Ideal (MvPolynomial σ ℤ)}
    (hI : bounded_integral_presentation.bounded_generation g I) : bounded_integral_presentation.bounded_generation g' I := by
  obtain ⟨f, hf, h_deformation⟩ := hI
  refine ⟨fun j => if hj : (j : ℕ) < g then f ⟨j, hj⟩ else 0, fun j => ?_, fun F hF => ?_⟩
  · by_cases hj : (j : ℕ) < g
    · simp only [hj, dite_true]
      exact ⟨(hf _).1, poly_degree_monotone_algebraic_independence_bounding h (hf _).2⟩
    · simp only [hj, dite_false]
      exact ⟨I.zero_mem, by simp [bounded_height_number_field_conditions]⟩
  · obtain ⟨a, ha⟩ := h_deformation F hF
    obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial h
    have hle : Ideal.span (Set.range f) ≤ Ideal.span (Set.range fun j : Fin g' =>
        if hj : (j : ℕ) < g then f ⟨j, hj⟩ else 0) := by
      refine Ideal.span_mono ?_
      rintro _ ⟨j, rfl⟩
      refine ⟨⟨j, j.2.trans_le h⟩, ?_⟩
      simp [j.2]
    refine ⟨a, ?_⟩
    have : Nat.factorial g' ^ a • F = ((q ^ a : ℕ) : MvPolynomial σ ℤ) * (Nat.factorial g ^ a • F) := by
      rw [nsmul_eq_mul, nsmul_eq_mul, hq, mul_pow]
      push_cast
      ring
    rw [this]
    exact Ideal.mul_mem_left _ _ (hle ha)

variable {𝒞 : Cone} {g : ℕ} {𝓗 : cone_polynomial_data 𝒞 g}

theorem monotone_in_L {s s' : ℕ} (h : s ≤ s') (hS : 𝓗.conditions s) : 𝓗.conditions s' where
  main_conjunction_of_bounds := hS.main_conjunction_of_bounds.trans h
  triple_from_pair := ⟨fun f => poly_degree_monotone_algebraic_independence_bounding h (hS.triple_from_pair.1 f), fun E => poly_degree_monotone_algebraic_independence_bounding h (hS.triple_from_pair.2.1 E),
    fun a e e' c => poly_degree_monotone_algebraic_independence_bounding h (hS.triple_from_pair.2.2.1 a e e' c), fun α => poly_degree_monotone_algebraic_independence_bounding h (hS.triple_from_pair.2.2.2 α)⟩
  generated := ideal_degree_bound_monotone h hS.generated
  integral := fun y =>
    let ⟨q, hq, hb, hI⟩ := hS.integral y
    ⟨q, hq, poly_of_mv_poly_degree_monotone_number_field_approximation_and_witt_vectors_2 h hb, hI⟩

theorem good_labeling_monotone_in_parameter {b s s' : ℕ} (h : s ≤ s') (hC : 𝓗.matrix_data_bundle b s) : 𝓗.matrix_data_bundle b s' :=
  fun p _ hp => hC p (h.trans_lt hp)

theorem g_condition_monotone {s s' : ℕ} (h : s ≤ s') {E : alg_indep_data_algebraic_independence_bounding} [DecidableEq E.τ] {ι F : Type} [Fintype ι] [Field F]
    {w : ι → E.K} {a₀ : ι} {T : E.τ → ι} {shift_deriv : E.τ → Derivation ℚ E.K E.K} {x : ι → F} {v : E.τ → ι → F}
    (hG : good_hypothesis s E w a₀ T shift_deriv x v) : good_hypothesis s' E w a₀ T shift_deriv x v where
  fg_implies_finite_span := ⟨hG.fg_implies_finite_span.1.trans h, hG.fg_implies_finite_span.2.1.trans h, fun l => bounded_algebraic_dependence_degree_monotone h (hG.fg_implies_finite_span.2.2 l)⟩
  one := hG.one
  free := hG.free
  dual := hG.dual
  evaluation_ratio_identity := hG.evaluation_ratio_identity

theorem precompose_main_log_height_bound {τ τ' K F : Type} [CommRing K] [CommRing F] (f : τ' → τ) {w : τ → K} {w' : τ → F}
    (h : zero_preserving_map w w') : zero_preserving_map (w ∘ f) (w' ∘ f) := fun P hP => by
  have := h (rename f P) (by rw [aeval_rename]; exact hP)
  rwa [aeval_rename] at this

theorem g_condition_sum_inl {s : ℕ} {E : alg_indep_data_algebraic_independence_bounding} [DecidableEq E.τ] {θ η F : Type} [Fintype θ] [Fintype η] [Field F]
    {w : θ ⊕ η → E.K} {a₀ : θ} {T : E.τ → θ} {shift_deriv : E.τ → Derivation ℚ E.K E.K} {x : θ ⊕ η → F}
    {v : E.τ → θ ⊕ η → F} (hG : good_hypothesis s E w (.inl a₀) (.inl ∘ T) shift_deriv x v) :
    good_hypothesis s E (w ∘ .inl) a₀ T shift_deriv (x ∘ .inl) (fun t => v t ∘ .inl) where
  fg_implies_finite_span := ⟨hG.fg_implies_finite_span.1, le_trans (by rw [Fintype.card_sum]; exact Nat.le_add_right _ _) hG.fg_implies_finite_span.2.1,
    fun l => hG.fg_implies_finite_span.2.2 (.inl l)⟩
  one := hG.one
  free := hG.free
  dual := hG.dual
  evaluation_ratio_identity := by
    have := precompose_main_log_height_bound (Sum.map Sum.inl (Prod.map id Sum.inl)) hG.evaluation_ratio_identity
    convert this using 1 <;> funext q <;> rcases q with q | q <;> rfl

end bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.main_log_height_bound_2
