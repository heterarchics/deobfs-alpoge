import Proofs.witt_vector_norm_eval
import Proofs.hensel_lifting_witt

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition.witt_vector_norm_frobenius
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

section Witt
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

theorem verschiebung_frobenius_mul_identity (j : ℕ) (z u : WittVector p R) :
    WittVector.verschiebung^[j] z * u =
      WittVector.verschiebung^[j] (z * WittVector.frobenius^[j] u) := by
  induction j generalizing z with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, ← WittVector.verschiebung_mul_frobenius,
      ← Function.iterate_succ_apply' WittVector.frobenius]
    exact (Function.iterate_succ_apply _ _ _).symm

theorem frobenius_iterate_coeff_zero_witt_vector_irreducible_factorization_3 [CharP R p] (u : WittVector p R) (j : ℕ) :
    (WittVector.frobenius^[j] u).coeff 0 = u.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]

theorem witt_vector_unit_coeff_zero_cancellation [CharP R p] {e u : WittVector p R} (he : e * u = 0)
    (hu : IsUnit (u.coeff 0)) : e = 0 := by
  have key : ∀ j, ∀ i < j, e.coeff i = 0 := by
    intro j
    induction j with
    | zero => intro i hi; omega
    | succ j ih =>
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact ih i hi
      · have h1 : (e * u).coeff i = e.coeff i * u.coeff 0 ^ p ^ i := by
          rw [WittVector.eq_iterate_verschiebung ih, verschiebung_frobenius_mul_identity]
          have h2 :=
            WittVector.iterate_verschiebung_coeff (e.shift i * WittVector.frobenius^[i] u) i 0
          rw [zero_add] at h2
          rw [h2, WittVector.mul_coeff_zero, frobenius_iterate_coeff_zero_witt_vector_irreducible_factorization_3, WittVector.shift_coeff,
            add_zero, ← WittVector.eq_iterate_verschiebung ih]
        rw [he, WittVector.zero_coeff] at h1
        exact ((hu.pow _).mul_left_eq_zero).mp h1.symm
  ext i
  rw [WittVector.zero_coeff]
  exact key (i + 1) i (Nat.lt_succ_self i)

theorem hensel_lemma_witt_vectors [CharP R p] (g : Polynomial (WittVector p R)) {a b : WittVector p R}
    (ha : g.eval a = 0) (hb : g.eval b = 0) (h0 : a.coeff 0 = b.coeff 0)
    (hu : IsUnit (((Polynomial.derivative g).eval a).coeff 0)) : b = a := by
  obtain ⟨r, hr⟩ := Polynomial.binomExpansion g a (b - a)
  rw [add_sub_cancel, hb, ha] at hr
  have hz : (b - a).coeff 0 = 0 := by
    have := map_sub (WittVector.constantCoeff (p := p) (R := R)) b a
    simp only [WittVector.constantCoeff_apply] at this
    rw [this, h0, sub_self]
  have hm : (b - a) * ((Polynomial.derivative g).eval a + r * (b - a)) = 0 := by
    linear_combination -hr
  refine sub_eq_zero.mp (witt_vector_unit_coeff_zero_cancellation hm ?_)
  rw [WittVector.add_coeff_zero, WittVector.mul_coeff_zero, hz, mul_zero, add_zero]
  exact hu

theorem witt_vector_unit_of_coeff_zero_unit_witt_vector_irreducible_factorization_3 [CharP R p] {x : WittVector p R}
    (h : IsUnit (x.coeff 0)) : IsUnit x :=
  ⟨WittVector.mkUnit (a := h.unit) (A := x) rfl, rfl⟩

end Witt

section Universal
variable {p : ℕ} [Fact p.Prime] {γ Φ B : Type} {s : ℕ} (𝓜 : number_field_height_closure.recursive_system_structure γ s Φ B)
  (c : γ → WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))

abbrev witt_poly_ring_level (p s : ℕ) [Fact p.Prime] : Type := MvPolynomial (Fin s × ℕ) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)

def constant_map : γ → witt_poly_ring_level p s := fun g => C ((c g).coeff 0)

def fin_to_mv_poly (p s : ℕ) [Fact p.Prime] : Fin s → witt_poly_ring_level p s := fun i => X (i, 0)

def specialized_m_poly : witt_poly_ring_level p s := mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (constant_map (s := s) c) (fin_to_mv_poly p s) 𝓜.dl

abbrev away_localization_witt_vector_hensel_and_norm_balls : Type := Localization.Away (specialized_m_poly 𝓜 c)

def minimal_polynomial_lift : Polynomial (away_localization_witt_vector_hensel_and_norm_balls 𝓜 c) :=
  𝓜.W.map ((algebraMap (witt_poly_ring_level p s) (away_localization_witt_vector_hensel_and_norm_balls 𝓜 c)).comp (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (constant_map c)
      (fin_to_mv_poly p s)))

abbrev adjoin_root_type_witt_vector_hensel_and_norm_balls : Type := AdjoinRoot (minimal_polynomial_lift 𝓜 c)

def mv_poly_to_adjoin_root : witt_poly_ring_level p s →+* adjoin_root_type_witt_vector_hensel_and_norm_balls 𝓜 c :=
  (AdjoinRoot.of (minimal_polynomial_lift 𝓜 c)).comp (algebraMap (witt_poly_ring_level p s) (away_localization_witt_vector_hensel_and_norm_balls 𝓜 c))

def witt_vector_map_of_c : γ → WittVector p (adjoin_root_type_witt_vector_hensel_and_norm_balls 𝓜 c) :=
  fun g => WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (adjoin_root_type_witt_vector_hensel_and_norm_balls 𝓜 c)) (c g)

def witt_vector_of_X : Fin s → WittVector p (adjoin_root_type_witt_vector_hensel_and_norm_balls 𝓜 c) :=
  fun i => WittVector.mk p fun j => mv_poly_to_adjoin_root 𝓜 c (X (i, j))

theorem coeff_C_eq_algebraMap (k : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : mv_poly_to_adjoin_root 𝓜 c (C k) = algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (adjoin_root_type_witt_vector_hensel_and_norm_balls 𝓜 c) k := rfl

theorem eval_mapped_witness_formula_witt_vector_norm_frobenius {S : Type} [CommRing S] (μ : away_localization_witt_vector_hensel_and_norm_balls 𝓜 c →+* S) (x : S) :
    (minimal_polynomial_lift 𝓜 c).eval₂ μ x =
      polynomial_eval_via_hom ((μ.comp (algebraMap (witt_poly_ring_level p s) (away_localization_witt_vector_hensel_and_norm_balls 𝓜 c))) ∘ constant_map c)
        ((μ.comp (algebraMap (witt_poly_ring_level p s) (away_localization_witt_vector_hensel_and_norm_balls 𝓜 c))) ∘ fin_to_mv_poly p s) x 𝓜.W := by
  unfold minimal_polynomial_lift polynomial_eval_via_hom
  rw [Polynomial.eval₂_map, ← RingHom.comp_assoc, aeval_comp_rename_x]

theorem w_poly_eval_zero :
    polynomial_eval_via_hom (mv_poly_to_adjoin_root 𝓜 c ∘ constant_map c) (mv_poly_to_adjoin_root 𝓜 c ∘ fin_to_mv_poly p s)
      (AdjoinRoot.root (minimal_polynomial_lift 𝓜 c)) 𝓜.W = 0 := by
  have := eval_mapped_witness_formula_witt_vector_norm_frobenius 𝓜 c (AdjoinRoot.of (minimal_polynomial_lift 𝓜 c))
    (AdjoinRoot.root (minimal_polynomial_lift 𝓜 c))
  rw [AdjoinRoot.eval₂_root] at this
  exact this.symm

theorem image_of_special_elem_is_unit : IsUnit (mv_poly_to_adjoin_root 𝓜 c (specialized_m_poly 𝓜 c)) :=
  (IsLocalization.Away.algebraMap_isUnit (specialized_m_poly 𝓜 c)).map (AdjoinRoot.of _)

theorem constants_avoid_ideal {I : Ideal (MvPolynomial γ ℤ)} (hc : ideal_vanishes_at_point_multivariate_polynomial_homogeneous I c) :
    ideal_vanishes_at_point_multivariate_polynomial_homogeneous I (mv_poly_to_adjoin_root 𝓜 c ∘ constant_map c) :=
  avoid_ideal_preserved_under_map ((mv_poly_to_adjoin_root 𝓜 c).comp (C.comp WittVector.constantCoeff)) hc

theorem derivative_is_unit {I : Ideal (MvPolynomial γ ℤ)} (hM : root_system_properties_multivariate_polynomial_homogeneous 𝓜 I)
    (hc : ideal_vanishes_at_point_multivariate_polynomial_homogeneous I c) :
    IsUnit (polynomial_eval_via_hom (mv_poly_to_adjoin_root 𝓜 c ∘ constant_map c) (mv_poly_to_adjoin_root 𝓜 c ∘ fin_to_mv_poly p s)
      (AdjoinRoot.root (minimal_polynomial_lift 𝓜 c)) (Polynomial.derivative 𝓜.W)) := by
  have hd : IsUnit (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (mv_poly_to_adjoin_root 𝓜 c ∘ constant_map c) (mv_poly_to_adjoin_root 𝓜 c ∘ fin_to_mv_poly p s) 𝓜.dl) :=
      by
    rw [← map_rename_eq_rename_map]; exact image_of_special_elem_is_unit 𝓜 c
  exact (hM _ _ _ _ (fun f => ↑hd.unit⁻¹ * polynomial_eval_via_hom (mv_poly_to_adjoin_root 𝓜 c ∘ constant_map c)
    (mv_poly_to_adjoin_root 𝓜 c ∘ fin_to_mv_poly p s) (AdjoinRoot.root _) (𝓜.el f)) (constants_avoid_ideal 𝓜 c hc) hd
    (w_poly_eval_zero 𝓜 c) (fun f => by rw [← mul_assoc, IsUnit.mul_val_inv, one_mul])).1

theorem charP_of_ring_map {A : Type} [CommRing A] [Nontrivial A] (f : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* A) :
    CharP A p :=
  charP_of_injective_ringHom f.injective p

theorem constantCoeff_witt_map_c :
    WittVector.constantCoeff ∘ witt_vector_map_of_c 𝓜 c = mv_poly_to_adjoin_root 𝓜 c ∘ constant_map c := by
  funext g; simp [witt_vector_map_of_c, constant_map, WittVector.map_coeff, coeff_C_eq_algebraMap]

theorem constantCoeff_witt_map_X :
    WittVector.constantCoeff ∘ witt_vector_of_X 𝓜 c = mv_poly_to_adjoin_root 𝓜 c ∘ fin_to_mv_poly p s := by
  funext i; simp [witt_vector_of_X, fin_to_mv_poly]

theorem exists_witt_solution {I : Ideal (MvPolynomial γ ℤ)} (hM : root_system_properties_multivariate_polynomial_homogeneous 𝓜 I)
    (hc : ideal_vanishes_at_point_multivariate_polynomial_homogeneous I c) [Nontrivial (adjoin_root_type_witt_vector_hensel_and_norm_balls 𝓜 c)] :
    ∃ (Θ : WittVector p (adjoin_root_type_witt_vector_hensel_and_norm_balls 𝓜 c)) (v : Φ → WittVector p (adjoin_root_type_witt_vector_hensel_and_norm_balls 𝓜 c)),
      Θ.coeff 0 = AdjoinRoot.root (minimal_polynomial_lift 𝓜 c) ∧
      hensel_lifting_filtration.is_solution_def 𝓜 (witt_vector_map_of_c 𝓜 c) (witt_vector_of_X 𝓜 c) Θ v := by
  have : CharP (adjoin_root_type_witt_vector_hensel_and_norm_balls 𝓜 c) p := charP_of_ring_map ((mv_poly_to_adjoin_root 𝓜 c).comp C)
  have bounded_integral_power_and_root : ∀ (a : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (θ : WittVector p (adjoin_root_type_witt_vector_hensel_and_norm_balls 𝓜 c)),
      (polynomial_eval_via_hom (witt_vector_map_of_c 𝓜 c) (witt_vector_of_X 𝓜 c) θ a).coeff 0 =
        polynomial_eval_via_hom (mv_poly_to_adjoin_root 𝓜 c ∘ constant_map c) (mv_poly_to_adjoin_root 𝓜 c ∘ fin_to_mv_poly p s) (θ.coeff 0) a :=
            by
    intro a θ
    have := map_aeval_eq_aeval WittVector.constantCoeff (witt_vector_map_of_c 𝓜 c) (witt_vector_of_X 𝓜 c) θ a
    rw [constantCoeff_witt_map_c, constantCoeff_witt_map_X] at this
    exact this
  have hat : ∀ f : MvPolynomial (γ ⊕ Fin s) ℤ,
      (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (witt_vector_map_of_c 𝓜 c) (witt_vector_of_X 𝓜 c) f).coeff 0 =
        mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (mv_poly_to_adjoin_root 𝓜 c ∘ constant_map c) (mv_poly_to_adjoin_root 𝓜 c ∘ fin_to_mv_poly p s) f := by
    intro f
    have := map_rename_eq_rename_map WittVector.constantCoeff (witt_vector_map_of_c 𝓜 c) (witt_vector_of_X 𝓜 c) f
    rw [constantCoeff_witt_map_c, constantCoeff_witt_map_X] at this
    exact this
  obtain ⟨Θ, hΘ, h_cast_nonneg_4⟩ := hensel_lifting_filtration.hensel_lemma_witt_main_result p (adjoin_root_type_witt_vector_hensel_and_norm_balls 𝓜 c) 1
    (𝓜.W.map (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (witt_vector_map_of_c 𝓜 c) (witt_vector_of_X 𝓜 c)))
    (WittVector.teichmuller p (AdjoinRoot.root (minimal_polynomial_lift 𝓜 c))) one_pos
    (by
      intro j hj
      obtain rfl : j = 0 := by omega
      rw [Polynomial.eval_map, WittVector.zero_coeff]
      have h := bounded_integral_power_and_root 𝓜.W (WittVector.teichmuller p (AdjoinRoot.root (minimal_polynomial_lift 𝓜 c)))
      rw [WittVector.teichmuller_coeff_zero, w_poly_eval_zero] at h
      exact h)
    (by
      rw [Polynomial.derivative_map, Polynomial.eval_map]
      have h := bounded_integral_power_and_root (Polynomial.derivative 𝓜.W)
        (WittVector.teichmuller p (AdjoinRoot.root (minimal_polynomial_lift 𝓜 c)))
      rw [WittVector.teichmuller_coeff_zero] at h
      exact (congrArg IsUnit h).mpr (derivative_is_unit 𝓜 c hM hc))
  have hdl : IsUnit (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (witt_vector_map_of_c 𝓜 c) (witt_vector_of_X 𝓜 c) 𝓜.dl) := by
    apply witt_vector_unit_of_coeff_zero_unit_witt_vector_irreducible_factorization_3
    rw [hat, ← map_rename_eq_rename_map]
    exact image_of_special_elem_is_unit 𝓜 c
  refine ⟨Θ, fun f => ↑hdl.unit⁻¹ * polynomial_eval_via_hom (witt_vector_map_of_c 𝓜 c) (witt_vector_of_X 𝓜 c) Θ (𝓜.el f),
    (h_cast_nonneg_4 0 one_pos).trans (WittVector.teichmuller_coeff_zero _ _), hdl, ?_, fun f => ?_⟩
  · rw [Polynomial.eval_map] at hΘ; exact hΘ
  · rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]

theorem ring_homomorphism_from_witt_solution {S : Type} [CommRing S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S]
    {T : Fin s → WittVector p S}
    {Θ : WittVector p S} {v : Φ → WittVector p S}
    (existence_special_eigenvector : hensel_lifting_filtration.is_solution_def 𝓜
        (fun g => WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c g)) T Θ v) :
    ∃ φ : adjoin_root_type_witt_vector_hensel_and_norm_balls 𝓜 c →+* S,
      (∀ q, φ (mv_poly_to_adjoin_root 𝓜 c q) = eval₂ (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (fun nat_log_eval => (T nat_log_eval.1).coeff nat_log_eval.2) q) ∧
        φ (AdjoinRoot.root (minimal_polynomial_lift 𝓜 c)) = Θ.coeff 0 := by
  set cS : γ → WittVector p S := fun g => WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c g)
  let β₀ : witt_poly_ring_level p s →+* S := eval₂Hom (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) fun nat_log_eval => (T nat_log_eval.1).coeff nat_log_eval.2
  have h_integral_point : β₀ ∘ constant_map c = WittVector.constantCoeff ∘ cS := by
    funext g; simp [β₀, constant_map, cS, WittVector.map_coeff]
  have h_beta_bound_2 : β₀ ∘ fin_to_mv_poly p s = WittVector.constantCoeff ∘ T := by
    funext i; simp [β₀, fin_to_mv_poly]
  have h_le_min : IsUnit (β₀ (specialized_m_poly 𝓜 c)) := by
    rw [specialized_m_poly, map_rename_eq_rename_map, h_integral_point, h_beta_bound_2, ← map_rename_eq_rename_map]
    exact existence_special_eigenvector.1.map _
  let μ : away_localization_witt_vector_hensel_and_norm_balls 𝓜 c →+* S := IsLocalization.Away.lift (specialized_m_poly 𝓜 c) h_le_min
  have hμ : μ.comp (algebraMap (witt_poly_ring_level p s) (away_localization_witt_vector_hensel_and_norm_balls 𝓜 c)) = β₀ :=
    IsLocalization.Away.lift_comp _ h_le_min
  have bounded_integral_power_and_root : (minimal_polynomial_lift 𝓜 c).eval₂ μ (Θ.coeff 0) = 0 := by
    rw [eval_mapped_witness_formula_witt_vector_norm_frobenius, hμ, h_integral_point, h_beta_bound_2]
    have := map_aeval_eq_aeval WittVector.constantCoeff cS T Θ 𝓜.W
    rw [existence_special_eigenvector.2.1, map_zero] at this
    exact this.symm
  refine ⟨AdjoinRoot.lift μ (Θ.coeff 0) bounded_integral_power_and_root, fun q => ?_, AdjoinRoot.lift_root bounded_integral_power_and_root⟩
  simp only [mv_poly_to_adjoin_root, RingHom.comp_apply, AdjoinRoot.lift_of]
  exact RingHom.congr_fun hμ q

end Universal

theorem ev_witt_map_commutes {p : ℕ} [Fact p.Prime] {ι S S' : Type} [CommRing S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] [CommRing S']
    [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S'] {dep : ι → ℕ} (φ : S →+* S')
    (hf : ∀ k, φ (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S k) = algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S' k) (z : witt_vector_family p ι S)
    (Q : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) dep) :
    ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) dep (fun l => WittVector.map φ (z l)) Q = φ (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) dep z Q) := by
  simp only [ev, MvPolynomial.aeval_def, WittVector.map_coeff]
  rw [MvPolynomial.hom_eval₂]
  congr 1
  ext k
  exact (hf k).symm

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition.witt_vector_norm_frobenius
