module
public import Proofs.cone_data_evaluation

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.valuation_normalization_zeta

open MvPolynomial bounded_height_framework.gaussian_theta_transformations bounded_height_framework.gaussian_theta_transformations.height_bound_roth_theorem

section h_section_3

variable {ι K : Type} [Field K] (T : ι → Prop) [DecidablePred T]

def normalize_at_index_valuation_normalization_zeta (n : ι) (v : ι → K) : ι → K := fun i => if T i then v i / v n else v i

private theorem prod_factor_at_index (n : ι) (v : ι → K) (boolean_component_weight : v n ≠ 0) (m : ι →₀ ℕ) :
    m.prod (fun i e => v i ^ e) =
      v n ^ weighted_sum_of_finsupp_gaussian_theta_transformations T m * m.prod (fun i e => normalize_at_index_valuation_normalization_zeta T n v i ^ e) := by
  unfold weighted_sum_of_finsupp_gaussian_theta_transformations Finsupp.prod Finsupp.sum
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold normalize_at_index_valuation_normalization_zeta
  dsimp only
  split_ifs
  · rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ boolean_component_weight)]
  · simp

theorem eval2_trunc_degree (n : ι) (D : ℕ) (E : MvPolynomial ι ℤ) (v : ι → K)
    (boolean_component_weight : v n ≠ 0) (hD : ∀ m ∈ E.support, weighted_sum_of_finsupp_gaussian_theta_transformations T m ≤ D) :
    eval₂ (Int.castRingHom K) v (mv_bounded_trunc T n D E) =
      v n ^ D * eval₂ (Int.castRingHom K) (normalize_at_index_valuation_normalization_zeta T n v) E := by
  unfold mv_bounded_trunc
  conv_rhs => rw [E.as_sum]
  rw [eval₂_sum, eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [eval₂_monomial, eval₂_monomial,
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (by simp), prod_factor_at_index T n v boolean_component_weight m]
  have h := hD m hm
  conv_rhs => rw [← Nat.add_sub_cancel' h, pow_add]
  ring

theorem eval2_full_trunc (n : ι) (E : MvPolynomial ι ℤ) (v : ι → K) (boolean_component_weight : v n ≠ 0) :
    eval₂ (Int.castRingHom K) v (shift_degree_to_sup_n T n E) =
      v n ^ max_degree_under_predicate T E * eval₂ (Int.castRingHom K) (normalize_at_index_valuation_normalization_zeta T n v) E :=
  eval2_trunc_degree T n _ E v boolean_component_weight fun _ hm => Finset.le_sup (f := weighted_sum_of_finsupp_gaussian_theta_transformations T) hm

theorem support_degree_preservation (T' : ι → Prop) [DecidablePred T'] (n : ι) (D : ℕ)
    (E : MvPolynomial ι ℤ) (hn : ¬ T' n) (m : ι →₀ ℕ) (hm : m ∈ (mv_bounded_trunc T n D E).support) :
    ∃ m₀ ∈ E.support, weighted_sum_of_finsupp_gaussian_theta_transformations T' m = weighted_sum_of_finsupp_gaussian_theta_transformations T' m₀ := by
  classical
  unfold mv_bounded_trunc at hm
  obtain ⟨m₀, hm₀, hm'⟩ := Finset.mem_biUnion.1 (support_sum hm)
  refine ⟨m₀, hm₀, ?_⟩
  rw [Finset.mem_singleton.1 (support_monomial_subset hm')]
  unfold weighted_sum_of_finsupp_gaussian_theta_transformations
  rw [Finsupp.sum_add_index' (fun _ => by simp) (fun i a b => by split_ifs <;> simp),
    Finsupp.sum_single_index (by simp)]
  simp [hn]

end h_section_3

section Values

variable {𝒞 : Cone} {d₀ d' : ℕ}

def normalize_valuation_rat (ζ : height_bound_roth_theorem 𝒞 d₀ d' → ℤ) : height_bound_roth_theorem 𝒞 d₀ d' → ℚ := fun l =>
  if matches_bool_inl true l then ζ l / ζ (den true)
  else if matches_bool_inl false l then ζ l / ζ (den false)
  else if is_fin_dprime_subcase l then ζ l / ζ inject_unit else ζ l

private theorem eval_cast_to_rat {ι : Type} (ζ : ι → ℤ) (P : MvPolynomial ι ℤ) :
    ((eval ζ P : ℤ) : ℚ) = eval₂ (Int.castRingHom ℚ) (fun l => (ζ l : ℚ)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [eval_C, eval₂_C]; simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem normalize_composition_commutes (ζ : height_bound_roth_theorem 𝒞 d₀ d' → ℤ) :
    normalize_at_index_valuation_normalization_zeta is_fin_dprime_subcase inject_unit (normalize_at_index_valuation_normalization_zeta (matches_bool_inl false) (den false)
      (normalize_at_index_valuation_normalization_zeta (matches_bool_inl true) (den true) fun l => (ζ l : ℚ))) = normalize_valuation_rat ζ ∧
    normalize_at_index_valuation_normalization_zeta (matches_bool_inl true) (den true) (normalize_at_index_valuation_normalization_zeta (matches_bool_inl false) (den false)
      (normalize_at_index_valuation_normalization_zeta is_fin_dprime_subcase inject_unit fun l => (ζ l : ℚ))) = normalize_valuation_rat ζ := by
  constructor <;> funext l <;> rcases l with ⟨c, _ | _⟩ | (_ | _) | _ <;>
    (try cases c) <;> simp [normalize_at_index_valuation_normalization_zeta, normalize_valuation_rat, matches_bool_inl, is_fin_dprime_subcase, den, inject_unit]

theorem eval_leading_coeff_factorization (ζ : height_bound_roth_theorem 𝒞 d₀ d' → ℤ) (h₁ : ζ (den true) ≠ 0)
    (h₂ : ζ (den false) ≠ 0) (h₃ : ζ inject_unit ≠ 0) (E : base_ring_multivariate_polynomial 𝒞 d₀ d') :
    ∃ u : ℚ, u ≠ 0 ∧
      ((eval ζ (lift_element_gaussian_theta_transformations E) : ℤ) : ℚ) = u * eval₂ (Int.castRingHom ℚ) (normalize_valuation_rat ζ) E := by
  have e₁ : ((ζ (den true) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h₁
  have e₂ : normalize_at_index_valuation_normalization_zeta (matches_bool_inl true) (den true) (fun l => (ζ l : ℚ)) (den false) =
      ζ (den false) := by simp [normalize_at_index_valuation_normalization_zeta, matches_bool_inl, den]
  have e₃ : normalize_at_index_valuation_normalization_zeta (matches_bool_inl false) (den false)
      (normalize_at_index_valuation_normalization_zeta (matches_bool_inl true) (den true) fun l => (ζ l : ℚ)) inject_unit = ζ inject_unit := by
    simp [normalize_at_index_valuation_normalization_zeta, matches_bool_inl, inject_unit]
  have e₂' : ((ζ (den false) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h₂
  have h_zeta_ne_zero : ((ζ inject_unit : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h₃
  unfold lift_element_gaussian_theta_transformations
  rw [eval_cast_to_rat, eval2_full_trunc _ _ _ _ ?h1, eval2_full_trunc _ _ _ _ ?h2,
    eval2_full_trunc _ _ _ _ ?h3, (normalize_composition_commutes ζ).1, e₂, e₃, ← mul_assoc, ← mul_assoc]
  · refine ⟨_, ?_, rfl⟩
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ e₁) (pow_ne_zero _ e₂')) (pow_ne_zero _ h_zeta_ne_zero)
  case h1 => exact e₁
  case h2 => rw [e₂]; exact e₂'
  case h3 => rw [e₃]; exact h_zeta_ne_zero

theorem eval_product_leading_powers (ζ : height_bound_roth_theorem 𝒞 d₀ d' → ℤ) (h₁ : ζ (den true) ≠ 0)
    (h₂ : ζ (den false) ≠ 0) (h₃ : ζ inject_unit ≠ 0) (E E' : base_ring_multivariate_polynomial 𝒞 d₀ d') :
    ((eval ζ (combine_with_max_degree E E') : ℤ) : ℚ) =
      (ζ (den true) : ℚ) ^ max (max_degree_under_predicate (matches_bool_inl true) E)
          (max_degree_under_predicate (matches_bool_inl true) E') *
        (ζ (den false) : ℚ) ^ max (max_degree_under_predicate (matches_bool_inl false) E)
          (max_degree_under_predicate (matches_bool_inl false) E') *
        (ζ inject_unit : ℚ) ^ max (max_degree_under_predicate is_fin_dprime_subcase E)
          (max_degree_under_predicate is_fin_dprime_subcase E') *
        eval₂ (Int.castRingHom ℚ) (normalize_valuation_rat ζ) E := by
  have e₁ : ((ζ inject_unit : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h₃
  have e₂ : normalize_at_index_valuation_normalization_zeta is_fin_dprime_subcase inject_unit (fun l => (ζ l : ℚ)) (den false) =
      ζ (den false) := by simp [normalize_at_index_valuation_normalization_zeta, is_fin_dprime_subcase, den]
  have e₃ : normalize_at_index_valuation_normalization_zeta (matches_bool_inl false) (den false)
      (normalize_at_index_valuation_normalization_zeta is_fin_dprime_subcase inject_unit fun l => (ζ l : ℚ)) (den true) = ζ (den true) := by
    simp [normalize_at_index_valuation_normalization_zeta, matches_bool_inl, is_fin_dprime_subcase, den]
  have e₂' : ((ζ (den false) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h₂
  have e₁' : ((ζ (den true) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h₁
  have hnot : ¬ is_fin_dprime_subcase (den false : height_bound_roth_theorem 𝒞 d₀ d') ∧
      ¬ is_fin_dprime_subcase (den true : height_bound_roth_theorem 𝒞 d₀ d') ∧
      ¬ matches_bool_inl false (den true : height_bound_roth_theorem 𝒞 d₀ d') := by
    simp [is_fin_dprime_subcase, matches_bool_inl, den]
  unfold combine_with_max_degree
  rw [eval_cast_to_rat, eval2_trunc_degree _ _ _ _ _ ?v1 ?d1, eval2_trunc_degree _ _ _ _ _ ?v2 ?d2,
    eval2_trunc_degree _ _ _ _ _ ?v3 ?d3, (normalize_composition_commutes ζ).2, e₂, e₃]
  · ring
  case v1 => exact e₁
  case v2 => rw [e₂]; exact e₂'
  case v3 => rw [e₃]; exact e₁'
  case d3 =>
    intro m hm
    exact le_max_of_le_left (Finset.le_sup (f := weighted_sum_of_finsupp_gaussian_theta_transformations _) hm)
  case d2 =>
    intro m hm
    obtain ⟨m₀, hm₀, hd⟩ := support_degree_preservation _ _ _ _ _ hnot.2.2 m hm
    rw [hd]
    exact le_max_of_le_left (Finset.le_sup (f := weighted_sum_of_finsupp_gaussian_theta_transformations _) hm₀)
  case d1 =>
    intro m hm
    obtain ⟨m₁, hm₁, hd₁⟩ := support_degree_preservation _ _ _ _ _ hnot.1 m hm
    obtain ⟨m₀, hm₀, hd₀⟩ := support_degree_preservation _ _ _ _ _ hnot.2.1 m₁ hm₁
    rw [hd₁, hd₀]
    exact le_max_of_le_left (Finset.le_sup (f := weighted_sum_of_finsupp_gaussian_theta_transformations _) hm₀)

end Values

section Norms

open Polynomial

theorem monic_coeff_map_commute {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {c : R[X]}
    (hc : c.Monic) (d : ℕ) (h : R[X]) (i : Fin d) :
    f (remainder_coeff_vector c d h i) = remainder_coeff_vector (c.map f) d (h.map f) i := by
  simp only [remainder_coeff_vector]
  rw [← Polynomial.coeff_map, Polynomial.map_modByMonic f hc]

theorem resultant_commutes_with_ring_map_gaussian_theta_transformations {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {c : R[X]}
    (hc : c.Monic) (d : ℕ) (h : R[X]) :
    f (discriminant_of_polynomial c d h) = discriminant_of_polynomial (c.map f) d (h.map f) := by
  simp only [discriminant_of_polynomial]
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [multiplication_matrix, monic_coeff_map_commute f hc]

theorem minpoly_root_coefficients_vanish {K L : Type*} [Field K] [Field L] [Algebra K L] {θ : L}
    (d : ℕ) (h : K[X]) (hh : aeval θ h = 0) (i : Fin d) : remainder_coeff_vector (minpoly K θ) d h i = 0 := by
  simp only [remainder_coeff_vector]
  by_cases hi : IsIntegral K θ
  · rw [(Polynomial.modByMonic_eq_zero_iff_dvd (minpoly.monic hi)).2 (minpoly.dvd K θ hh)]
    simp
  · have h0 : h = 0 := by
      have := minpoly.dvd K θ hh
      rwa [minpoly.eq_zero hi, zero_dvd_iff] at this
    simp [h0]

private theorem basis_repr_aeval_minpoly_remainder {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] {θ : L} (b : Module.Basis (Fin (minpoly K θ).natDegree) K L)
    (hb : ∀ i, b i = θ ^ (i : ℕ)) (p : K[X]) (i : Fin (minpoly K θ).natDegree) :
    b.repr (aeval θ p) i = (p %ₘ minpoly K θ).coeff i := by
  have hi : IsIntegral K θ := Algebra.IsIntegral.isIntegral θ
  have hm := minpoly.monic hi
  rw [← aeval_modByMonic_eq_self_of_root (minpoly.aeval K θ)]
  have total_coeff_degree : (p %ₘ minpoly K θ).natDegree < (minpoly K θ).natDegree :=
    natDegree_modByMonic_lt p hm (minpoly.ne_one K θ)
  rw [aeval_eq_sum_range' total_coeff_degree, ← Fin.sum_univ_eq_sum_range
    (fun k => (p %ₘ minpoly K θ).coeff k • θ ^ k)]
  simp_rw [← hb]
  rw [b.repr_sum_self]

theorem norm_eq_weighted_homogeneous_minpoly {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    {θ : L} (hθ : IntermediateField.adjoin K {θ} = ⊤) (h : K[X]) :
    discriminant_of_polynomial (minpoly K θ) (Module.finrank K L) h = Algebra.norm K (aeval θ h) := by
  have hi : IsIntegral K θ := Algebra.IsIntegral.isIntegral θ
  have hn : Module.finrank K L = (minpoly K θ).natDegree := by
    have := IntermediateField.adjoin.finrank hi
    rwa [hθ, IntermediateField.finrank_top'] at this
  let b : Module.Basis (Fin (minpoly K θ).natDegree) K L :=
    basisOfLinearIndependentOfCardEqFinrank' _ (linearIndependent_pow θ) (by simp [hn])
  have hb : ∀ i, b i = θ ^ (i : ℕ) := fun i => by
    simp [b]
  rw [hn, Algebra.norm_eq_matrix_det b]
  simp only [discriminant_of_polynomial]
  congr 1
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul, hb, ← aeval_X_pow (R := K), ← map_mul,
    basis_repr_aeval_minpoly_remainder b hb]
  simp [multiplication_matrix, remainder_coeff_vector, mul_comm]

end Norms

section Homogeneous

theorem aeval_weighted_homogeneous_scaling_valuation_normalization_zeta {σ A : Type*} [CommRing A] (w : σ → ℕ) (s : A) (z : σ → A) {m : ℕ}
    (H : MvPolynomial σ ℤ) (hH : H.IsWeightedHomogeneous w m) :
    aeval (fun v => s ^ w v * z v) H = s ^ m * aeval z H := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight w d = m := hH (mem_support_iff.mp hd)
  have hp : ∏ i ∈ d.support, (s ^ w i * z i) ^ d i =
      s ^ Finsupp.weight w d * ∏ i ∈ d.support, z i ^ d i := by
    simp only [mul_pow, ← pow_mul]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    congr 2
    rw [Finsupp.weight_apply, Finsupp.sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]
  rw [hp, hw]
  ring

theorem aeval_weighted_scaling_ideal_vanishing {σ A : Type*} [CommRing A] (w : σ → ℕ) (s : A) (z : σ → A)
    (I : Ideal (MvPolynomial σ ℤ))
    (hI : ∀ G ∈ I, ∀ m, weightedHomogeneousComponent w m G ∈ I) (hz : ∀ G ∈ I, aeval z G = 0)
    (G : MvPolynomial σ ℤ) (hG : G ∈ I) : aeval (fun v => s ^ w v * z v) G = 0 := by
  have hfin := weightedHomogeneousComponent_finsupp (w := w) G
  rw [← sum_weightedHomogeneousComponent w G, finsum_eq_sum _ hfin, map_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [aeval_weighted_homogeneous_scaling_valuation_normalization_zeta w s z _ (weightedHomogeneousComponent_isWeightedHomogeneous m G),
    hz _ (hI G hG m), mul_zero]

end Homogeneous

section Main

def eval_zeta_ring_hom {𝒞 : Cone} {d₀ d' : ℕ} (ζ : height_bound_roth_theorem 𝒞 d₀ d' → ℤ) : base_ring_multivariate_polynomial 𝒞 d₀ d' →+* ℚ :=
  eval₂Hom (Int.castRingHom ℚ) (normalize_valuation_rat ζ)

def zeta_aeval_composition {𝒞 : Cone} {d₀ d' : ℕ} {L' : Type} [Field L'] [Algebra ℚ L']
    (ζ : height_bound_roth_theorem 𝒞 d₀ d' → ℤ) (θ : L') : Polynomial (base_ring_multivariate_polynomial 𝒞 d₀ d') →+* L' :=
  (Polynomial.aeval θ).toRingHom.comp (Polynomial.mapRingHom (eval_zeta_ring_hom ζ))

variable {𝒞 : Cone} {d₀ d' : ℕ} {L L' : Type} [Field L] [Field L'] [Algebra ℚ L']
  [Algebra L L']

theorem zeta_aeval_eq_map_aeval (ζ : height_bound_roth_theorem 𝒞 d₀ d' → ℤ) (θ : L')
    (h : Polynomial (base_ring_multivariate_polynomial 𝒞 d₀ d')) :
    zeta_aeval_composition ζ θ h = Polynomial.aeval θ (h.map (eval_zeta_ring_hom ζ)) := rfl

@[simp] theorem zeta_aeval_const (ζ : height_bound_roth_theorem 𝒞 d₀ d' → ℤ) (θ : L') (p : base_ring_multivariate_polynomial 𝒞 d₀ d') :
    zeta_aeval_composition ζ θ (Polynomial.C p) = algebraMap ℚ L' (eval_zeta_ring_hom ζ p) := by
  simp [zeta_aeval_eq_map_aeval]

@[simp] theorem zeta_aeval_X (ζ : height_bound_roth_theorem 𝒞 d₀ d' → ℤ) (θ : L') :
    zeta_aeval_composition ζ θ (Polynomial.X) = θ := by
  simp [zeta_aeval_eq_map_aeval]

@[simp] theorem eval_zeta_on_generator (ζ : height_bound_roth_theorem 𝒞 d₀ d' → ℤ) (l : height_bound_roth_theorem 𝒞 d₀ d') :
    eval_zeta_ring_hom ζ (X l) = normalize_valuation_rat ζ l := by
  simp [eval_zeta_ring_hom]

theorem eval_zeta_on_ratio (ζ : height_bound_roth_theorem 𝒞 d₀ d' → ℤ) {c : Bool} {l : height_bound_roth_theorem 𝒞 d₀ d'}
    (hl : matches_bool_inl c l) : normalize_valuation_rat ζ l = ζ l / ζ (den c) := by
  rcases l with ⟨c', _ | _⟩ | _ <;> simp only [matches_bool_inl] at hl
  subst hl
  cases c' <;> simp [normalize_valuation_rat, matches_bool_inl, den]

theorem eval_zeta_on_special_ratio (ζ : height_bound_roth_theorem 𝒞 d₀ d' → ℤ) {l : height_bound_roth_theorem 𝒞 d₀ d'}
    (hl : is_fin_dprime_subcase l) : normalize_valuation_rat ζ l = ζ l / ζ inject_unit := by
  rcases l with _ | (_ | _) | _ <;> simp [is_fin_dprime_subcase] at hl
  simp [normalize_valuation_rat, matches_bool_inl, is_fin_dprime_subcase]

@[simp] theorem eval_zeta_on_den (ζ : height_bound_roth_theorem 𝒞 d₀ d' → ℤ) (c : Bool) :
    normalize_valuation_rat ζ (den c) = ζ (den c) := by
  simp [normalize_valuation_rat, matches_bool_inl, is_fin_dprime_subcase, den]

theorem zeta_aeval_linear_combination (ζ : height_bound_roth_theorem 𝒞 d₀ d' → ℤ) (θ α : L') (n : ℤ) (N : Fin d' → ℤ)
    (w : Fin d' → base_ring_multivariate_polynomial 𝒞 d₀ d') (hw : ∀ k, eval_zeta_ring_hom ζ (w k) = (N k : ℚ) / n)
    (hα : is_rational_linear_combination θ n N α) : zeta_aeval_composition ζ θ (poly_from_coefficients_gaussian_theta_transformations w) = α := by
  rw [hα, poly_from_coefficients_gaussian_theta_transformations]
  simp [map_sum, hw]

theorem zeta_aeval_prim_lift (ζ : height_bound_roth_theorem 𝒞 d₀ d' → ℤ) (c : Bool) (θ' : L') (θ α : L) (n : ℤ)
    (N : Fin d₀ → ℤ) (w : Fin d₀ → base_ring_multivariate_polynomial 𝒞 d₀ d')
    (hprim : zeta_aeval_composition ζ θ' (poly_from_X_values c) = algebraMap L L' θ)
    (hw : ∀ k, eval_zeta_ring_hom ζ (w k) = (N k : ℚ) / n) (hα : is_rational_linear_combination θ n N α) :
    zeta_aeval_composition ζ θ' (poly_eval_in_base c w) = algebraMap L L' α := by
  rw [hα, poly_eval_in_base]
  simp [map_sum, hw, hprim]

theorem zeta_aeval_comp (ζ : height_bound_roth_theorem 𝒞 d₀ d' → ℤ) (θ : L')
    (p q : Polynomial (base_ring_multivariate_polynomial 𝒞 d₀ d')) :
    zeta_aeval_composition ζ θ (p.comp q) = Polynomial.aeval (zeta_aeval_composition ζ θ q) (p.map (eval_zeta_ring_hom ζ)) := by
  simp [zeta_aeval_eq_map_aeval, Polynomial.map_comp, Polynomial.aeval_comp]

theorem zeta_aeval_mv_poly (ζ : height_bound_roth_theorem 𝒞 d₀ d' → ℤ) (θ : L')
    (x : 𝒞.θ ⊕ 𝒞.η → Polynomial (base_ring_multivariate_polynomial 𝒞 d₀ d')) (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    zeta_aeval_composition ζ θ (aeval x G) = aeval (fun v => zeta_aeval_composition ζ θ (x v)) G := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

theorem ideal_map_endo_eq (ζ : height_bound_roth_theorem 𝒞 d₀ d' → ℤ) (c : Bool) (θ : L')
    (h : minpoly ℚ θ = monic_poly_with_rational_coeffs d' (ζ (den c)) (fun k => ζ (index_d1_inj c k))) :
    (monic_polynomial_degree_dprime c).map (eval_zeta_ring_hom ζ) = minpoly ℚ θ := by
  rw [h, monic_polynomial_degree_dprime, monic_poly_with_rational_coeffs]
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_C, eval_zeta_on_generator]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [eval_zeta_on_ratio ζ (c := c) (l := index_d1_inj c k) (by simp [matches_bool_inl, index_d1_inj])]

theorem minpoly_eq_map_d_zero [Algebra ℚ L] (ζ : height_bound_roth_theorem 𝒞 d₀ d' → ℤ) (c : Bool) (θ : L)
    (h : minpoly ℚ θ = monic_poly_with_rational_coeffs d₀ (ζ (den c)) (fun k => ζ (index_d0_inj c k))) :
    (monic_polynomial_degree_d0 c).map (eval_zeta_ring_hom ζ) = minpoly ℚ θ := by
  rw [h, monic_polynomial_degree_d0, monic_poly_with_rational_coeffs]
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_C, eval_zeta_on_generator]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [eval_zeta_on_ratio ζ (c := c) (l := index_d0_inj c k) (by simp [matches_bool_inl, index_d0_inj])]

theorem char_poly_monic_gaussian_theta_transformations (c : Bool) : (monic_polynomial_degree_dprime (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic := by
  rw [monic_polynomial_degree_dprime]
  exact Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

end Main

end bounded_height_framework.gaussian_theta_transformations.valuation_normalization_zeta
