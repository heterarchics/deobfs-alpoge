import Proofs.minkowski_aux_polynomials
import Proofs.minkowski_lattice_existence

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.gauss_norm_congruence_coefficients
open NumberField Module MvPolynomial Finset bounded_height_framework.algebraic_number_theory_minkowski

section combinatorial_structure_probabilistic_independence_bounds_2
variable {R : Type} [CommRing R] {r : ℕ}

theorem coeff_zero_mvp (κ : Fin r →₀ ℕ) : (0 : MvPolynomial (Fin r) R).coeff κ = 0 := by simp

theorem coeff_add' (κ : Fin r →₀ ℕ) (f g : MvPolynomial (Fin r) R) :
    (f + g).coeff κ = f.coeff κ + g.coeff κ := by simp

theorem coeff_sub_mvp (κ : Fin r →₀ ℕ) (f g : MvPolynomial (Fin r) R) :
    (f - g).coeff κ = f.coeff κ - g.coeff κ := by simp

theorem congruent_mod_refl_gauss_norm_congruence_coefficients (m : ℕ) (f : MvPolynomial (Fin r) R) : polynomial_truncation_agreement m f f := fun _ _ => rfl

theorem congruent_mod_symm {m : ℕ} {f g : MvPolynomial (Fin r) R} (h : polynomial_truncation_agreement m f g) : polynomial_truncation_agreement m g f :=
  fun κ hκ => (h κ hκ).symm

theorem congruent_mod_trans {m : ℕ} {f g k : MvPolynomial (Fin r) R} (h : polynomial_truncation_agreement m f g)
    (h' : polynomial_truncation_agreement m g k) : polynomial_truncation_agreement m f k :=
  fun κ hκ => (h κ hκ).trans (h' κ hκ)

theorem congruent_mod_add {m : ℕ} {f f' g g' : MvPolynomial (Fin r) R} (hf : polynomial_truncation_agreement m f f')
    (hg : polynomial_truncation_agreement m g g') : polynomial_truncation_agreement m (f + g) (f' + g') := by
  intro κ hκ; rw [coeff_add', coeff_add', hf κ hκ, hg κ hκ]

theorem congruent_mod_mul_gauss_norm_congruence_coefficients {m : ℕ} {f f' g g' : MvPolynomial (Fin r) R} (hf : polynomial_truncation_agreement m f f')
    (hg : polynomial_truncation_agreement m g g') : polynomial_truncation_agreement m (f * g) (f' * g') := by
  intro κ hκ
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hx
  have h1 : x.1.degree ≤ κ.degree := by rw [← hx]; exact Finsupp.degree_mono le_self_add
  have h2 : x.2.degree ≤ κ.degree := by rw [← hx]; exact Finsupp.degree_mono le_add_self
  rw [hf _ (lt_of_le_of_lt h1 hκ), hg _ (lt_of_le_of_lt h2 hκ)]

theorem congruent_mod_pow_gauss_norm_congruence_coefficients {m : ℕ} {f f' : MvPolynomial (Fin r) R} (hf : polynomial_truncation_agreement m f f') (k : ℕ) :
    polynomial_truncation_agreement m (f ^ k) (f' ^ k) := by
  induction k with
  | zero => exact congruent_mod_refl_gauss_norm_congruence_coefficients m 1
  | succ k ih => rw [pow_succ, pow_succ]; exact congruent_mod_mul_gauss_norm_congruence_coefficients ih hf

theorem congruent_mod_finset_prod {m : ℕ} {ι : Type} (s : Finset ι) {f f' : ι → MvPolynomial (Fin r) R}
    (hf : ∀ i ∈ s, polynomial_truncation_agreement m (f i) (f' i)) : polynomial_truncation_agreement m (∏ i ∈ s, f i) (∏ i ∈ s, f' i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact congruent_mod_refl_gauss_norm_congruence_coefficients m 1
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact congruent_mod_mul_gauss_norm_congruence_coefficients (hf a (mem_insert_self a s)) (ih fun i hi => hf i (mem_insert_of_mem hi))

theorem congruent_mod_aeval_gauss_norm_congruence_coefficients {r' : ℕ} {m : ℕ} {u v : Fin r' → MvPolynomial (Fin r) R}
    (h : ∀ i, polynomial_truncation_agreement m (u i) (v i)) (η : MvPolynomial (Fin r') R) :
    polynomial_truncation_agreement m (aeval u η) (aeval v η) := by
  induction η using MvPolynomial.induction_on with
  | C a => rw [aeval_C, aeval_C]; exact congruent_mod_refl_gauss_norm_congruence_coefficients m _
  | add p q hp hq => rw [map_add, map_add]; exact congruent_mod_add hp hq
  | mul_X p n hp => rw [map_mul, map_mul, aeval_X, aeval_X]; exact congruent_mod_mul_gauss_norm_congruence_coefficients hp (h n)

theorem mul_add_degree {a b : ℕ} {f g : MvPolynomial (Fin r) R} (hf : polynomial_truncation_agreement a f 0)
    (hg : polynomial_truncation_agreement b g 0) : polynomial_truncation_agreement (a + b) (f * g) 0 := by
  intro κ hκ
  rw [coeff_mul, coeff_zero_mvp]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hx
  have total_coeff_degree : x.1.degree + x.2.degree = κ.degree := by rw [← hx, map_add]
  rcases lt_or_ge x.1.degree a with h1 | h1
  · rw [hf _ h1, coeff_zero_mvp, zero_mul]
  · rw [hg _ (by omega), coeff_zero_mvp, mul_zero]

theorem congruent_mod_le {a b : ℕ} {f : MvPolynomial (Fin r) R} (hf : polynomial_truncation_agreement a f 0)
    (hab : b ≤ a) : polynomial_truncation_agreement b f 0 :=
  fun κ hκ => hf κ (lt_of_lt_of_le hκ hab)

theorem congruent_mod_iff_sub_zero {m : ℕ} {f g : MvPolynomial (Fin r) R} :
    polynomial_truncation_agreement m f g ↔ polynomial_truncation_agreement m (f - g) 0 := by
  constructor
  · intro h κ hκ; rw [coeff_sub_mvp, h κ hκ, sub_self, coeff_zero_mvp]
  · intro h κ hκ; have := h κ hκ; rw [coeff_sub_mvp, coeff_zero_mvp, sub_eq_zero] at this; exact this

theorem congruent_mod_aeval_zero {r' m : ℕ} {Φ : Fin r' → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) {f : MvPolynomial (Fin r') R} (hf : polynomial_truncation_agreement m f 0) :
    polynomial_truncation_agreement m (aeval Φ f) 0 := by
  classical
  have h1 : ∀ i, polynomial_truncation_agreement 1 (Φ i) 0 := by
    intro i κ hκ
    have : κ = 0 := (Finsupp.degree_eq_zero_iff κ).1 (by omega)
    rw [this, ← constantCoeff_eq, hΦ i, coeff_zero_mvp]
  have house_pow_le_pow_house : ∀ i k, polynomial_truncation_agreement k (Φ i ^ k) 0 := by
    intro i k
    induction k with
    | zero => intro κ hκ; omega
    | succ k ih => rw [pow_succ]; exact mul_add_degree ih (h1 i)
  have H_product_rule : ∀ (κ : Fin r' →₀ ℕ) (s : Finset (Fin r')),
      polynomial_truncation_agreement (∑ i ∈ s, κ i) (∏ i ∈ s, Φ i ^ κ i) 0 := by
    intro κ s
    induction s using Finset.induction_on with
    | empty => intro κ' hκ'; simp at hκ'
    | insert a s ha ih =>
      rw [prod_insert ha, sum_insert ha]; exact mul_add_degree (house_pow_le_pow_house a (κ a)) ih
  rw [as_sum f, map_sum]
  have hsum : ∀ (t : Finset (Fin r' →₀ ℕ)),
      (∀ κ ∈ t, polynomial_truncation_agreement m (aeval Φ (monomial κ (f.coeff κ))) 0) →
      polynomial_truncation_agreement m (∑ κ ∈ t, aeval Φ (monomial κ (f.coeff κ))) 0 := by
    intro t ht
    induction t using Finset.induction_on with
    | empty => intro κ _; rw [sum_empty]
    | insert a t ha ih =>
      rw [sum_insert ha]
      have := congruent_mod_add (ht a (mem_insert_self a t)) (ih fun κ hκ => ht κ (mem_insert_of_mem hκ))
      rwa [add_zero] at this
  refine hsum _ fun κ hκ => ?_
  have total_coeff_degree : m ≤ κ.degree := by
    by_contra hlt
    exact (mem_support_iff.1 hκ) (by rw [hf κ (by omega), coeff_zero_mvp])
  rw [aeval_monomial, Finsupp.prod]
  intro ν hν
  rw [algebraMap_eq, coeff_C_mul, H_product_rule κ κ.support ν (by rw [← Finsupp.degree_apply]; omega)]
  simp

theorem congruent_mod_aeval_cong {r' m : ℕ} {Φ : Fin r' → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) {f g : MvPolynomial (Fin r') R} (h : polynomial_truncation_agreement m f g) :
    polynomial_truncation_agreement m (aeval Φ f) (aeval Φ g) := by
  rw [congruent_mod_iff_sub_zero, ← map_sub]; exact congruent_mod_aeval_zero hΦ (congruent_mod_iff_sub_zero.1 h)

theorem rel_iso_preserved_under_ring_map {S : Type} [CommRing S] (φ : R →+* S) {m : ℕ}
    {f g : MvPolynomial (Fin r) R} (h : polynomial_truncation_agreement m f g) : polynomial_truncation_agreement m (map φ f) (map φ g) := by
  intro κ hκ; rw [coeff_map, coeff_map, h κ hκ]

theorem alg_hom_commutes_aeval {S : Type} [CommRing S] (φ : R →+* S) {r' : ℕ}
    (Φ : Fin r' → MvPolynomial (Fin r) R) (η : MvPolynomial (Fin r') R) :
    map φ (aeval Φ η) = aeval (fun i => map φ (Φ i)) (map φ η) := by
  rw [aeval_eq_bind₁, aeval_eq_bind₁, map_bind₁]

theorem rel_iso_tuple_preserved_under_ring_map {S : Type} [CommRing S] (φ : R →+* S) {m : ℕ}
    {Φ G : Fin r → MvPolynomial (Fin r) R} (h : inverse_pair_mod_m m Φ G) :
    inverse_pair_mod_m m (fun i => map φ (Φ i)) (fun i => map φ (G i)) := by
  refine ⟨fun i => ⟨by rw [constantCoeff_map, (h.1 i).1, map_zero],
    by rw [constantCoeff_map, (h.1 i).2, map_zero]⟩, fun η => ⟨?_, ?_⟩⟩
  · have hX : ∀ i, polynomial_truncation_agreement m (aeval (fun i => map φ (Φ i)) (map φ (G i))) (X i) := by
      intro i
      have := rel_iso_preserved_under_ring_map φ (h.2 (X i)).1
      rwa [aeval_X, alg_hom_commutes_aeval, map_X] at this
    induction η using MvPolynomial.induction_on with
    | C a => simp only [aeval_C, algebraMap_eq]; exact congruent_mod_refl_gauss_norm_congruence_coefficients m _
    | add p q hp hq => rw [map_add, map_add]; exact congruent_mod_add hp hq
    | mul_X p n hp => rw [map_mul, map_mul, aeval_X]; exact congruent_mod_mul_gauss_norm_congruence_coefficients hp (hX n)
  · have hX : ∀ i, polynomial_truncation_agreement m (aeval (fun i => map φ (G i)) (map φ (Φ i))) (X i) := by
      intro i
      have := rel_iso_preserved_under_ring_map φ (h.2 (X i)).2
      rwa [aeval_X, alg_hom_commutes_aeval, map_X] at this
    induction η using MvPolynomial.induction_on with
    | C a => simp only [aeval_C, algebraMap_eq]; exact congruent_mod_refl_gauss_norm_congruence_coefficients m _
    | add p q hp hq => rw [map_add, map_add]; exact congruent_mod_add hp hq
    | mul_X p n hp => rw [map_mul, map_mul, aeval_X]; exact congruent_mod_mul_gauss_norm_congruence_coefficients hp (hX n)

end combinatorial_structure_probabilistic_independence_bounds_2

section approximation_condition_weighted_triple_approximation
variable {F : Type} [Field F] [NumberField F] {r : ℕ}

theorem house_bounded_by_conjugate_norm (x : F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ φ : F →+* ℂ, ‖φ x‖ ≤ B) : house x ≤ B := by
  rw [house, pi_norm_le_iff_of_nonneg hB]
  intro φ
  rw [canonicalEmbedding.apply_at]
  exact h φ

theorem house_bounded_by_infinite_places_gauss_norm_congruence_coefficients (x : F) {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  refine house_bounded_by_conjugate_norm x ((apply_nonneg w x).trans (h w)) fun φ => ?_
  rw [← InfinitePlace.apply]
  exact h _

theorem infinitePlace_le_house (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.mk_embedding w, InfinitePlace.apply]
  exact norm_embedding_le_house x _

theorem house_zero_eq_zero_root_height_bounds_3 : house (0 : F) = 0 := by simp [house]

theorem house_neg_house_function_norm_inequality (x : F) : house (-x) = house x := by simp [house]

theorem house_one_le_one_house_of_one_basic : house (1 : F) ≤ 1 :=
  house_bounded_by_conjugate_norm 1 zero_le_one fun φ => by simp

theorem house_int_le_abs_gauss_norm_congruence_coefficients (M : ℤ) : house (M : F) ≤ |(M : ℝ)| :=
  house_bounded_by_conjugate_norm _ (abs_nonneg _) fun φ => by rw [map_intCast, Complex.norm_intCast]

theorem house_approximation_existence (γ : 𝓞 F) (hγ : γ ≠ 0) (x : F) :
    ∃ z : 𝓞 F, house (x - (γ : F) * (z : F)) ≤ approximation_constant F * house (γ : F) := by
  have hu' : (γ : F) ≠ 0 := by exact_mod_cast hγ
  set I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F :=
    FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (γ : F) with hI
  have hI0 : I ≠ 0 := by rw [hI, Ne, FractionalIdeal.spanSingleton_eq_zero_iff]; exact hu'
  have hN : ∀ w : InfinitePlace F, 0 < w (γ : F) := fun w => w.pos_iff.mpr hu'
  have hnorm : ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤
      ∏ w : InfinitePlace F, w (γ : F) ^ w.mult := by
    rw [hI, FractionalIdeal.absNorm_span_singleton, InfinitePlace.prod_eq_abs_norm]
  obtain ⟨v, boolean_component_weight, h_approx_bound_5⟩ :=
    main_result_approximation_property F I (fun w => w (γ : F)) hI0 hN hnorm (mixedEmbedding F x)
  obtain ⟨c, rfl⟩ := (FractionalIdeal.mem_spanSingleton (nonZeroDivisors (𝓞 F))).mp boolean_component_weight
  have hμ : 0 ≤ approximation_constant F := by unfold approximation_constant; positivity
  refine ⟨c, house_bounded_by_infinite_places_gauss_norm_congruence_coefficients _ fun w => ?_⟩
  have h := h_approx_bound_5 w
  rw [← map_sub, mixedEmbedding.normAtPlace_apply] at h
  have h3 : w (x - (γ : F) * (c : F)) ≤ approximation_constant F * w (γ : F) := by
    simpa [Algebra.smul_def, mul_comm] using h
  exact h3.trans (mul_le_mul_of_nonneg_left (infinitePlace_le_house w _) hμ)

def bounded_exponent_finsupp_set_gauss_norm_congruence_coefficients (r m : ℕ) : Finset (Fin r →₀ ℕ) :=
  (Fintype.piFinset fun _ : Fin r => range m).image Finsupp.equivFunOnFinite.symm

theorem low_degree_mem_bounded_exponent_set {m : ℕ} {κ : Fin r →₀ ℕ} (h : κ.degree < m) : κ ∈ bounded_exponent_finsupp_set_gauss_norm_congruence_coefficients r m := by
  refine mem_image.2 ⟨⇑κ, Fintype.mem_piFinset.2 fun i =>
    mem_range.2 (lt_of_le_of_lt (Finsupp.le_degree i κ) h), ?_⟩
  ext i; simp

theorem bounded_exponent_set_card_le_m_pow_r (m : ℕ) : ((bounded_exponent_finsupp_set_gauss_norm_congruence_coefficients r m).card : ℝ) ≤ (m : ℝ) ^ r := by
  have h := card_image_le (s := Fintype.piFinset fun _ : Fin r => range m)
    (f := Finsupp.equivFunOnFinite.symm)
  rw [Fintype.card_piFinset] at h
  simp only [card_range, prod_const, card_univ, Fintype.card_fin] at h
  exact_mod_cast h

theorem subset_low_degree_card_bound {m : ℕ} (s : Finset (Fin r →₀ ℕ))
    (hs : ∀ κ ∈ s, κ.degree < m) : (s.card : ℝ) ≤ (m : ℝ) ^ r :=
  le_trans (by exact_mod_cast card_le_card fun κ hκ => low_degree_mem_bounded_exponent_set (hs κ hκ)) (bounded_exponent_set_card_le_m_pow_r m)

theorem house_weighted_sum_expansion (ℓ : ℝ) {η : MvPolynomial (Fin r) F}
    {S : Finset (Fin r →₀ ℕ)} (hS : η.support ⊆ S) :
    house_degree_weighted_sum ℓ η = ∑ μ ∈ S, house (η.coeff μ) * Real.exp (ℓ * μ.degree) := by
  unfold house_degree_weighted_sum
  refine Finset.sum_subset hS fun μ _ hμ => ?_
  rw [notMem_support_iff.1 hμ, house_zero_eq_zero_root_height_bounds_3, zero_mul]

theorem house_nonneg_house_function_norm_inequality (ℓ : ℝ) (η : MvPolynomial (Fin r) F) : 0 ≤ house_degree_weighted_sum ℓ η :=
  sum_nonneg fun _ _ => mul_nonneg (house_nonneg _) (Real.exp_pos _).le

theorem house_term_le_sum (ℓ : ℝ) (η : MvPolynomial (Fin r) F) (κ : Fin r →₀ ℕ) :
    house (η.coeff κ) * Real.exp (ℓ * κ.degree) ≤ house_degree_weighted_sum ℓ η := by
  classical
  rw [house_weighted_sum_expansion ℓ (subset_union_left : η.support ⊆ η.support ∪ {κ})]
  exact single_le_sum (f := fun μ => house (η.coeff μ) * Real.exp (ℓ * μ.degree))
    (fun _ _ => mul_nonneg (house_nonneg _) (Real.exp_pos _).le)
    (mem_union_right _ (mem_singleton_self κ))

theorem gauss_norm_triangle_ineq (ℓ : ℝ) (f g : MvPolynomial (Fin r) F) :
    house_degree_weighted_sum ℓ (f + g) ≤ house_degree_weighted_sum ℓ f + house_degree_weighted_sum ℓ g := by
  classical
  rw [house_weighted_sum_expansion ℓ (support_add : (f + g).support ⊆ f.support ∪ g.support),
    house_weighted_sum_expansion ℓ (subset_union_left : f.support ⊆ f.support ∪ g.support),
    house_weighted_sum_expansion ℓ (subset_union_right : g.support ⊆ f.support ∪ g.support),
    ← sum_add_distrib]
  refine sum_le_sum fun μ _ => ?_
  rw [coeff_add', ← add_mul]
  exact mul_le_mul_of_nonneg_right (house_add_le _ _) (Real.exp_pos _).le

theorem house_neg_house_function_polynomial_bounds (ℓ : ℝ) (f : MvPolynomial (Fin r) F) : house_degree_weighted_sum ℓ (-f) = house_degree_weighted_sum ℓ f := by
  unfold house_degree_weighted_sum
  rw [support_neg]
  refine sum_congr rfl fun μ _ => ?_
  rw [coeff_neg, house_neg_house_function_norm_inequality]

theorem house_sub_le (ℓ : ℝ) (f g : MvPolynomial (Fin r) F) :
    house_degree_weighted_sum ℓ (f - g) ≤ house_degree_weighted_sum ℓ f + house_degree_weighted_sum ℓ g := by
  rw [sub_eq_add_neg, ← house_neg_house_function_polynomial_bounds ℓ g]; exact gauss_norm_triangle_ineq ℓ f (-g)

theorem house_finsum_le (ℓ : ℝ) {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin r) F) :
    house_degree_weighted_sum ℓ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, house_degree_weighted_sum ℓ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [house_degree_weighted_sum]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (gauss_norm_triangle_ineq ℓ _ _).trans (add_le_add le_rfl ih)

theorem house_monomial_le (ℓ : ℝ) (κ : Fin r →₀ ℕ) (c : F) :
    house_degree_weighted_sum ℓ (monomial κ c) ≤ house c * Real.exp (ℓ * κ.degree) := by
  classical
  rw [house_weighted_sum_expansion ℓ (support_monomial_subset : (monomial κ c).support ⊆ {κ}),
    sum_singleton]
  simp

theorem gauss_norm_constant_bound (ℓ : ℝ) (c : F) : house_degree_weighted_sum ℓ (C c : MvPolynomial (Fin r) F) ≤ house c := by
  have h := house_monomial_le (r := r) ℓ 0 c
  rwa [map_zero, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] at h

theorem house_weight_mul_le_mul (ℓ : ℝ) (f g : MvPolynomial (Fin r) F) :
    house_degree_weighted_sum ℓ (f * g) ≤ house_degree_weighted_sum ℓ f * house_degree_weighted_sum ℓ g := by
  classical
  have hfg : f * g = ∑ p ∈ f.support, ∑ q ∈ g.support,
      monomial (p + q) (f.coeff p * g.coeff q) := by
    conv_lhs => rw [as_sum f, as_sum g]
    rw [sum_mul_sum]
    simp only [monomial_mul_monomial]
  have hpq : ∀ p q, house_degree_weighted_sum ℓ (monomial (p + q) (f.coeff p * g.coeff q)) ≤
      house (f.coeff p) * Real.exp (ℓ * p.degree) *
        (house (g.coeff q) * Real.exp (ℓ * q.degree)) := by
    intro p q
    refine (house_monomial_le _ _ _).trans ?_
    rw [map_add, Nat.cast_add, mul_add, Real.exp_add]
    calc house (f.coeff p * g.coeff q) * (Real.exp (ℓ * p.degree) * Real.exp (ℓ * q.degree))
        ≤ house (f.coeff p) * house (g.coeff q) *
            (Real.exp (ℓ * p.degree) * Real.exp (ℓ * q.degree)) :=
          mul_le_mul_of_nonneg_right (house_mul_le _ _) (by positivity)
      _ = _ := by ring
  rw [hfg]
  calc _ ≤ ∑ p ∈ f.support, ∑ q ∈ g.support, house (f.coeff p) * Real.exp (ℓ * p.degree) *
        (house (g.coeff q) * Real.exp (ℓ * q.degree)) :=
        (house_finsum_le _ _ _).trans (sum_le_sum fun p _ =>
          (house_finsum_le _ _ _).trans (sum_le_sum fun q _ => hpq p q))
    _ = house_degree_weighted_sum ℓ f * house_degree_weighted_sum ℓ g := by rw [house_degree_weighted_sum, house_degree_weighted_sum, sum_mul_sum]

theorem house_norm_one_le (ℓ : ℝ) : house_degree_weighted_sum ℓ (1 : MvPolynomial (Fin r) F) ≤ 1 := by
  rw [← C_1]; exact (gauss_norm_constant_bound ℓ 1).trans house_one_le_one_house_of_one_basic

theorem gauss_norm_pow (ℓ : ℝ) (f : MvPolynomial (Fin r) F) (k : ℕ) :
    house_degree_weighted_sum ℓ (f ^ k) ≤ house_degree_weighted_sum ℓ f ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact house_norm_one_le ℓ
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (house_weight_mul_le_mul ℓ _ _).trans (mul_le_mul_of_nonneg_right ih (house_nonneg_house_function_norm_inequality _ _))

theorem gauss_norm_finset_prod (ℓ : ℝ) {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin r) F) :
    house_degree_weighted_sum ℓ (∏ i ∈ s, f i) ≤ ∏ i ∈ s, house_degree_weighted_sum ℓ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty, prod_empty]; exact house_norm_one_le ℓ
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact (house_weight_mul_le_mul ℓ _ _).trans (mul_le_mul_of_nonneg_left ih (house_nonneg_house_function_norm_inequality _ _))

theorem aeval_weight_bound (ℓ : ℝ) {r' m : ℕ} (y : Fin r' → MvPolynomial (Fin r) F)
    (p : MvPolynomial (Fin r') F) {c K : ℝ} (total_coeff_degree : ∀ κ ∈ p.support, κ.degree < m)
    (hc : ∀ κ, house (p.coeff κ) ≤ c) (hy : ∀ i, house_degree_weighted_sum ℓ (y i) ≤ K) (hK : 1 ≤ K) :
    house_degree_weighted_sum ℓ (aeval y p) ≤ (m : ℝ) ^ r' * c * K ^ m := by
  classical
  have hc0 : 0 ≤ c := (house_nonneg _).trans (hc 0)
  have log_height_bound_2 : ∀ κ ∈ p.support, house_degree_weighted_sum ℓ (aeval y (monomial κ (p.coeff κ))) ≤ c * K ^ m := by
    intro κ hκ
    rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
    refine (house_weight_mul_le_mul _ _ _).trans ?_
    refine mul_le_mul ((gauss_norm_constant_bound _ _).trans (hc κ)) ?_ (house_nonneg_house_function_norm_inequality _ _) hc0
    refine (gauss_norm_finset_prod _ _ _).trans ?_
    calc ∏ i ∈ κ.support, house_degree_weighted_sum ℓ (y i ^ κ i) ≤ ∏ i ∈ κ.support, K ^ κ i :=
          prod_le_prod₀ (fun i _ => house_nonneg_house_function_norm_inequality _ _) fun i _ =>
            (gauss_norm_pow _ _ _).trans (pow_le_pow_left₀ (house_nonneg_house_function_norm_inequality _ _) (hy i) _)
      _ = K ^ κ.degree := by rw [prod_pow_eq_pow_sum, Finsupp.degree_apply]
      _ ≤ K ^ m := pow_le_pow_right₀ hK (total_coeff_degree κ hκ).le
  have hsum : aeval y p = ∑ κ ∈ p.support, aeval y (monomial κ (p.coeff κ)) := by
    conv_lhs => rw [as_sum p]
    rw [map_sum]
  rw [hsum]
  calc house_degree_weighted_sum ℓ (∑ κ ∈ p.support, aeval y (monomial κ (p.coeff κ)))
      ≤ ∑ κ ∈ p.support, house_degree_weighted_sum ℓ (aeval y (monomial κ (p.coeff κ))) := house_finsum_le _ _ _
    _ ≤ ∑ κ ∈ p.support, c * K ^ m := sum_le_sum log_height_bound_2
    _ = p.support.card * (c * K ^ m) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (m : ℝ) ^ r' * (c * K ^ m) :=
        mul_le_mul_of_nonneg_right (subset_low_degree_card_bound _ total_coeff_degree) (by positivity)
    _ = _ := by ring

end approximation_condition_weighted_triple_approximation

end bounded_height_framework.algebraic_number_theory_minkowski.gauss_norm_congruence_coefficients
