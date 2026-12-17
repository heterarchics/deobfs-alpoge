import Proofs.mv_poly_split_homomorphism
import Proofs.weighted_degree_truncation

open MvPolynomial Finsupp
noncomputable section
namespace bounded_height_framework.weighted_degree_support

section Weight

variable {φ S : Type} [CommRing S] (u : φ → ℕ)

private theorem valuation_additive_on_sum_weighted_degree_support {p q : MvPolynomial φ S} {y : ℕ} (hp : mv_poly_weight_bounded u p y)
    (hq : mv_poly_weight_bounded u q y) :
    mv_poly_weight_bounded u (p + q) y := by
  classical
  intro b hb
  rcases Finset.mem_union.1 (MvPolynomial.support_add hb) with h | h
  exacts [hp b h, hq b h]

private theorem valuation_subadditive_on_product {p q : MvPolynomial φ S} {y y' : ℕ} (hp : mv_poly_weight_bounded u p y)
    (hq : mv_poly_weight_bounded u q y') :
    mv_poly_weight_bounded u (p * q) (y + y') := by
  classical
  intro b hb
  obtain ⟨c, hc, d, hd, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul p q hb)
  rw [map_add]
  exact add_le_add (hp c hc) (hq d hd)

private theorem valuation_monotone_weighted_degree_support {p : MvPolynomial φ S} {y y' : ℕ} (hp : mv_poly_weight_bounded u p y) (h : y ≤ y') :
    mv_poly_weight_bounded u p y' :=
  fun b hb => (hp b hb).trans h

private theorem valuation_constant (c : S) : mv_poly_weight_bounded u (C c : MvPolynomial φ S) 0 := by
  classical
  intro b hb
  rw [C_apply] at hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  simp

private theorem valuation_pow_weighted_degree_support {p : MvPolynomial φ S} {y : ℕ} (hp : mv_poly_weight_bounded u p y) (n : ℕ) :
    mv_poly_weight_bounded u (p ^ n) (n * y) := by
  induction n with
  | zero => simpa using valuation_constant u (1 : S)
  | succ n ih => simpa [pow_succ, add_mul] using valuation_subadditive_on_product u ih hp

private theorem valuation_variable_weighted_degree_support (v : φ) : mv_poly_weight_bounded u (X v : MvPolynomial φ S) (u v) := by
  classical
  intro b hb
  have hX : (X v : MvPolynomial φ S) = monomial (Finsupp.single v 1) 1 := rfl
  rw [hX] at hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  simp [Finsupp.weight_apply, Finsupp.sum_single_index]

private theorem valuation_additive_on_finset_sum_weighted_degree_support {ι : Type} (s : Finset ι) (p : ι → MvPolynomial φ S) {y : ℕ}
    (hp : ∀ i ∈ s, mv_poly_weight_bounded u (p i) y) : mv_poly_weight_bounded u (∑ i ∈ s, p i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => intro b hb; simp at hb
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact valuation_additive_on_sum_weighted_degree_support u (hp i (Finset.mem_insert_self _ _))
        (ih fun j hj => hp j (Finset.mem_insert_of_mem hj))

private theorem valuation_power_of_linear_form (v : φ) (boolean_component_weight : 0 < u v) {q : MvPolynomial φ S}
    (hq : mv_poly_weight_bounded u (q - X v) (u v - 1)) (a : ℕ) : mv_poly_weight_bounded u (q ^ a - X v ^ a) (a * u v - 1) := by
  obtain ⟨w', hw'⟩ : ∃ w', u v = w' + 1 := ⟨u v - 1, by omega⟩
  have hq' : q = (q - X v) + X v := by ring
  rw [hq', add_pow, Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      add_sub_cancel_right]
  refine valuation_additive_on_finset_sum_weighted_degree_support u _ _ fun m hm => ?_
  have hm : m + 1 ≤ a := Finset.mem_range.1 hm
  obtain ⟨k, rfl⟩ : ∃ k, a = m + 1 + k := ⟨a - (m + 1), by omega⟩
  have h1 := valuation_subadditive_on_product u (valuation_subadditive_on_product u (valuation_pow_weighted_degree_support u hq (m + 1))
      (valuation_pow_weighted_degree_support u (valuation_variable_weighted_degree_support u v) (m + 1 + k - (m + 1))))
    (by simpa using valuation_constant u ((m + 1 + k).choose (m + 1) : S))
  refine valuation_monotone_weighted_degree_support u (by simpa using h1) ?_
  rw [hw']
  simp only [Nat.add_sub_cancel]
  apply Nat.le_sub_of_add_le
  nlinarith

end Weight

section Abstract

variable {R A : Type} [CommSemiring R] [CommSemiring A] [Algebra R A]

private theorem sup_power_submodule_bound (T : Submodule R A) (F : ℕ → Submodule R A) (g : ℕ) (hg : 0 < g)
    (hmul : ∀ y y', F y * F y' ≤ F (y + y')) (hmono : ∀ {y y'}, y ≤ y' → F y ≤ F y')
    (hT : ∀ n, T ^ n ≤ F (n * g)) (n : ℕ) :
    (T ⊔ F (g - 1)) ^ (n + 1) ≤ T ^ (n + 1) ⊔ F ((n + 1) * g - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : (n + 1 + 1) * g = (n + 1) * g + g := by rw [add_mul, one_mul]
    have h_threshold_le_t : T ≤ F g := by simpa using hT 1
    have hgn : g ≤ (n + 1) * g := Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
    rw [pow_succ]
    refine (mul_le_mul' ih le_rfl).trans (Submodule.mul_le.2 fun x hx y hy => ?_)
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨t, ht, c, hc, rfl⟩ := Submodule.mem_sup.1 hy
    have e1 : p * t ∈ T ^ (n + 1 + 1) := by rw [pow_succ]; exact Submodule.mul_mem_mul hp ht
    have e2 : p * c ∈ F ((n + 1 + 1) * g - 1) :=
      hmono (by rw [hn]; omega) (hmul _ _ (Submodule.mul_mem_mul (hT _ hp) hc))
    have eval_rename_sum_inr_eq_aeval_map : q * t ∈ F ((n + 1 + 1) * g - 1) :=
      hmono (by rw [hn]; omega) (hmul _ _ (Submodule.mul_mem_mul hq (h_threshold_le_t ht)))
    have bounded_rational_projection_from_linear_map : q * c ∈ F ((n + 1 + 1) * g - 1) :=
      hmono (by rw [hn]; omega) (hmul _ _ (Submodule.mul_mem_mul hq hc))
    rw [mul_add (p + q) t c, add_mul p q t, add_mul p q c]
    exact add_mem (add_mem (Submodule.mem_sup_left e1) (Submodule.mem_sup_right eval_rename_sum_inr_eq_aeval_map))
      (add_mem (Submodule.mem_sup_right e2) (Submodule.mem_sup_right bounded_rational_projection_from_linear_map))

end Abstract

section Ring

variable {K L φ : Type} [Field K] [Field L] [Algebra K L]

private def lift_to_polynomial_alg_hom_weighted_degree_support_2 (tau_map : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L)) :
    MvPolynomial φ L →ₐ[L] MvPolynomial φ (Polynomial (MvPolynomial φ L)) :=
  (MvPolynomial.mapAlgHom Polynomial.CAlgHom).comp tau_map

private def lift_to_polynomial_alg_hom_weighted_degree_support_3 (tau_map : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L)) :
    Polynomial (MvPolynomial φ L) →ₐ[L] MvPolynomial φ (Polynomial (MvPolynomial φ L)) :=
  Polynomial.eval₂AlgHom (lift_to_polynomial_alg_hom_weighted_degree_support_2 tau_map) (C Polynomial.X) fun _ => Commute.all _ _

private def linear_map_mul_x_comp (tau_map : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L)) :
    MvPolynomial φ L →ₗ[K] MvPolynomial φ (Polynomial (MvPolynomial φ L)) :=
  (LinearMap.mulLeft K (C Polynomial.X)).comp ((lift_to_polynomial_alg_hom_weighted_degree_support_2 tau_map).restrictScalars K).toLinearMap

private def span_of_mapped_submodule (tau_map : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L))
    (U : Submodule K (MvPolynomial φ L)) :
    Submodule (MvPolynomial φ L) (MvPolynomial φ (Polynomial (MvPolynomial φ L))) :=
  Submodule.span _ (U.map (linear_map_mul_x_comp tau_map) : Set (MvPolynomial φ (Polynomial (MvPolynomial φ L))))

variable (tau_map : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L))

private theorem algebra_map_equals_polynomial_C_map (q : MvPolynomial φ L) : lift_to_polynomial_alg_hom_weighted_degree_support_2 tau_map q =
    MvPolynomial.map Polynomial.C (tau_map q) := rfl

private theorem C_composition_with_algebra_map (q : MvPolynomial φ L) : lift_to_polynomial_alg_hom_weighted_degree_support_3 tau_map (Polynomial.C q) =
    lift_to_polynomial_alg_hom_weighted_degree_support_2 tau_map q := by
  simp [lift_to_polynomial_alg_hom_weighted_degree_support_3]

private theorem lift_monomial_one_eq_x_mul (q : MvPolynomial φ L) :
    lift_to_polynomial_alg_hom_weighted_degree_support_3 tau_map (Polynomial.monomial 1 q) = C Polynomial.X * lift_to_polynomial_alg_hom_weighted_degree_support_2 tau_map q := by
  simp [lift_to_polynomial_alg_hom_weighted_degree_support_3, mul_comm]

private theorem x_mul_lift_mem_span_image {U : Submodule K (MvPolynomial φ L)} {q : MvPolynomial φ L} (hq : q ∈ U) :
    C Polynomial.X * lift_to_polynomial_alg_hom_weighted_degree_support_2 tau_map q ∈ span_of_mapped_submodule tau_map U :=
  Submodule.subset_span ⟨q, hq, rfl⟩

private theorem span_image_fg {U : Submodule K (MvPolynomial φ L)} (hU : U.FG) : (span_of_mapped_submodule tau_map U).FG := by
  obtain ⟨S, hS⟩ := hU.map (linear_map_mul_x_comp tau_map)
  refine ⟨S, ?_⟩
  rw [span_of_mapped_submodule, ← hS, Submodule.span_span_of_tower K]

variable (w : φ → ℕ) (g : ℕ)

private theorem exists_preimage_of_polynomial_X {U : Submodule K (MvPolynomial φ L)}
    (hU : Ideal.span (U : Set (MvPolynomial φ L)) = ⊤) :
    ∃ y, (C Polynomial.X : MvPolynomial φ (Polynomial (MvPolynomial φ L))) ∈ weighted_degree_truncation w g
        (span_of_mapped_submodule tau_map U) y := by
  classical
  have hbound : ∀ q : MvPolynomial φ (MvPolynomial φ L), ∃ y, mv_poly_weight_bounded w q y :=
    fun q => ⟨q.support.sup (weight w), fun b hb => Finset.le_sup hb⟩
  let J : Ideal (MvPolynomial φ L) :=
    { carrier := {q | ∃ y, C Polynomial.X * lift_to_polynomial_alg_hom_weighted_degree_support_2 tau_map q ∈ weighted_degree_truncation w g (span_of_mapped_submodule tau_map U) y}
      add_mem' := by
        rintro q q' ⟨y, hy⟩ ⟨y', hy'⟩
        refine ⟨y + y', ?_⟩
        rw [map_add, mul_add]
        exact add_mem (filterdreg_monotone _ _ _ (Nat.le_add_right _ _) hy)
          (filterdreg_monotone _ _ _ (Nat.le_add_left _ _) hy')
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c q ⟨y, hy⟩
        obtain ⟨y', hy'⟩ := hbound (tau_map c)
        refine ⟨y' + y, ?_⟩
        have e : C Polynomial.X * lift_to_polynomial_alg_hom_weighted_degree_support_2 tau_map (c • q) =
            lift_to_polynomial_alg_hom_weighted_degree_support_2 tau_map c * (C Polynomial.X * lift_to_polynomial_alg_hom_weighted_degree_support_2 tau_map q) := by
          rw [smul_eq_mul, map_mul]; ring
        rw [e]
        exact filterdreg_product_bound _ _ _ _ _
            (Submodule.mul_mem_mul (bounded_weight_poly_in_filterdreg _ _ _ hy') hy) }
  have fractal_witness : Ideal.span (U : Set (MvPolynomial φ L)) ≤ J := by
    refine Ideal.span_le.2 fun q hq => ?_
    exact ⟨g, Z_in_truncation_g _ _ _ (x_mul_lift_mem_span_image tau_map hq)⟩
  obtain ⟨y, hy⟩ : (1 : MvPolynomial φ L) ∈ J := fractal_witness (hU ▸ Submodule.mem_top)
  exact ⟨y, by simpa using hy⟩

end Ring

section Relation

variable {K L φ : Type} [Field K] [Field L] [Algebra K L]
  (tau_map : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L)) (w : φ → ℕ) (g : ℕ)
  {U : Submodule K (MvPolynomial φ L)} (a : φ → ℕ)

private theorem lift_power_variable_decomposition (v : φ) : lift_to_polynomial_alg_hom_weighted_degree_support_3 tau_map (Polynomial.C (X v ^ a v)) =
    X v ^ a v + MvPolynomial.map Polynomial.C (tau_map (X v) ^ a v - X v ^ a v) := by
  rw [C_composition_with_algebra_map, algebra_map_equals_polynomial_C_map]
  simp only [map_pow, map_sub, MvPolynomial.map_X]
  ring

private theorem span_a_le_comap_restrict (height_product_bound_height_invariance_and_dependence : ∀ v, a v * w v = g)
    (hlead : ∀ v, mv_poly_weight_bounded w (tau_map (X v) - X v) (w v - 1)) :
    degree_a_polynomial_submodule U a ≤ ((weighted_degree_truncation w g (span_of_mapped_submodule tau_map U) g).restrictScalars K).comap
        ((lift_to_polynomial_alg_hom_weighted_degree_support_3 tau_map).restrictScalars K).toLinearMap := by
  refine sup_le (Submodule.span_le.2 ?_) (Submodule.map_le_iff_le_comap.2 fun x hx => ?_)
  · rintro _ ⟨v, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.restrictScalars_mem,
        AlgHom.toLinearMap_apply,
      AlgHom.coe_restrictScalars']
    rw [C_composition_with_algebra_map, algebra_map_equals_polynomial_C_map, map_pow]
    refine bounded_weight_poly_in_filterdreg _ _ _ ?_
    have hw : mv_poly_weight_bounded w (tau_map (X v)) (w v) := by
      have := valuation_additive_on_sum_weighted_degree_support w (valuation_monotone_weighted_degree_support _ (hlead v) (Nat.sub_le _ _)) (valuation_variable_weighted_degree_support w v)
      simpa using this
    have := valuation_pow_weighted_degree_support w hw (a v)
    rwa [height_product_bound_height_invariance_and_dependence v] at this
  · simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply,
      AlgHom.coe_restrictScalars', LinearMap.coe_restrictScalars]
    rw [lift_monomial_one_eq_x_mul]
    exact Z_in_truncation_g _ _ _ (x_mul_lift_mem_span_image tau_map hx)

private theorem span_a_pow_le_comap_n_times_g (height_product_bound_height_invariance_and_dependence : ∀ v, a v * w v = g)
    (hlead : ∀ v, mv_poly_weight_bounded w (tau_map (X v) - X v) (w v - 1))
    (n : ℕ) : Submodule.span L (degree_a_polynomial_submodule U a : Set (Polynomial (MvPolynomial φ L))) ^ n ≤
      ((weighted_degree_truncation w g (span_of_mapped_submodule tau_map U) (n * g)).restrictScalars L).comap
          (lift_to_polynomial_alg_hom_weighted_degree_support_3 tau_map).toLinearMap := by
  induction n with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply,
        map_one, zero_mul]
    simpa using bounded_weight_poly_in_filterdreg w g (span_of_mapped_submodule tau_map U) (valuation_constant w (1 : MvPolynomial φ L))
  | succ n ih =>
    rw [pow_succ, Submodule.mul_le]
    intro x hx y hy
    have hy' : lift_to_polynomial_alg_hom_weighted_degree_support_3 tau_map y ∈ weighted_degree_truncation w g (span_of_mapped_submodule tau_map U) g :=
      (Submodule.span_le (p := ((weighted_degree_truncation w g (span_of_mapped_submodule tau_map U) g).restrictScalars L).comap
          (lift_to_polynomial_alg_hom_weighted_degree_support_3 tau_map).toLinearMap)).2
        (fun z hz => by
          have := span_a_le_comap_restrict tau_map w g a height_product_bound_height_invariance_and_dependence hlead hz
          simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.restrictScalars_mem,
              AlgHom.toLinearMap_apply,
            AlgHom.coe_restrictScalars'] at this ⊢
          exact this) hy
    simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply,
        map_mul]
    rw [add_mul, one_mul]
    exact filterdreg_product_bound _ _ _ _ _ (Submodule.mul_mem_mul (ih hx) hy')

end Relation

section Power

variable {K L φ : Type} [Field K] [Field L] [Algebra K L]
  (tau_map : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L)) (w : φ → ℕ) (g : ℕ)
  {U : Submodule K (MvPolynomial φ L)} (a : φ → ℕ)

private theorem lead_coeff_X_pow_a_minus_X_pow_a (hg : 0 < g) (height_product_bound_height_invariance_and_dependence : ∀ v, a v * w v = g)
    (hlead : ∀ v, mv_poly_weight_bounded w (tau_map (X v) - X v) (w v - 1)) (v : φ) :
    mv_poly_weight_bounded w (tau_map (X v) ^ a v - X v ^ a v) (g - 1) := by
  have hw : 0 < w v := Nat.pos_of_ne_zero fun h => by
    have := height_product_bound_height_invariance_and_dependence v; rw [h, mul_zero] at this; omega
  have := valuation_power_of_linear_form w v hw (hlead v) (a v)
  rwa [height_product_bound_height_invariance_and_dependence v] at this

private theorem span_a_pow_s_plus_one_le_ideal_comap (hg : 0 < g) (height_product_bound_height_invariance_and_dependence : ∀ v, a v * w v = g)
    (hlead : ∀ v, mv_poly_weight_bounded w (tau_map (X v) - X v) (w v - 1)) (f₀ : MvPolynomial φ L)
    (h : φ → MvPolynomial φ L) (s : ℕ)
    (hs : Submodule.span L (degree_a_polynomial_submodule U a : Set (Polynomial (MvPolynomial φ L))) ^ (s + 1) ≤
      Submodule.span L (insert (Polynomial.monomial 1 f₀)
          (Set.range fun v => Polynomial.C (X v ^ a v) + Polynomial.monomial 1 (h v))) *
        Submodule.span L (degree_a_polynomial_submodule U a : Set (Polynomial (MvPolynomial φ L))) ^ s ⊔
      ⨆ j ≤ s, Submodule.span L (degree_a_polynomial_submodule U a : Set (Polynomial (MvPolynomial φ L))) ^ j)
    (I : Ideal (MvPolynomial φ (Polynomial (MvPolynomial φ L))))
    (hI0 : C Polynomial.X * lift_to_polynomial_alg_hom_weighted_degree_support_2 tau_map f₀ ∈ I)
    (h_matrix_inverse : ∀ v, X v ^ a v + C Polynomial.X * lift_to_polynomial_alg_hom_weighted_degree_support_2 tau_map (h v) ∈ I) :
    Submodule.span L (degree_a_polynomial_submodule U a : Set (Polynomial (MvPolynomial φ L))) ^ (s + 1) ≤
      ((I.restrictScalars (MvPolynomial φ L) ⊔ weighted_degree_truncation w g (span_of_mapped_submodule tau_map U)
          ((s + 1) * g - 1)).restrictScalars L).comap
        (lift_to_polynomial_alg_hom_weighted_degree_support_3 tau_map).toLinearMap := by
  have hV : Submodule.span L (insert (Polynomial.monomial 1 f₀)
      (Set.range fun v => Polynomial.C (X v ^ a v) + Polynomial.monomial 1 (h v))) ≤
      ((I.restrictScalars (MvPolynomial φ L) ⊔ weighted_degree_truncation w g (span_of_mapped_submodule tau_map U)
          (g - 1)).restrictScalars L).comap (lift_to_polynomial_alg_hom_weighted_degree_support_3 tau_map).toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ (rfl | ⟨v, rfl⟩)
    · simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.restrictScalars_mem,
          AlgHom.toLinearMap_apply]
      rw [lift_monomial_one_eq_x_mul]
      exact Submodule.mem_sup_left hI0
    · simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.restrictScalars_mem,
          AlgHom.toLinearMap_apply]
      rw [map_add, lift_power_variable_decomposition, lift_monomial_one_eq_x_mul]
      rw [show X v ^ a v + MvPolynomial.map Polynomial.C (tau_map (X v) ^ a v - X v ^ a v) +
          C Polynomial.X * lift_to_polynomial_alg_hom_weighted_degree_support_2 tau_map (h v) = (X v ^ a v + C Polynomial.X * lift_to_polynomial_alg_hom_weighted_degree_support_2 tau_map (h v)) +
          MvPolynomial.map Polynomial.C (tau_map (X v) ^ a v - X v ^ a v) by ring]
      exact Submodule.add_mem_sup (h_matrix_inverse v)
        (bounded_weight_poly_in_filterdreg _ _ _ (lead_coeff_X_pow_a_minus_X_pow_a tau_map w g a hg height_product_bound_height_invariance_and_dependence hlead v))
  refine hs.trans (sup_le ?_ (iSup₂_le fun j hj => ?_))
  · rw [Submodule.mul_le]
    intro x hx y hy
    have hx' := hV hx
    have hy' := span_a_pow_le_comap_n_times_g tau_map w g a height_product_bound_height_invariance_and_dependence hlead s hy
    simp only [Submodule.mem_comap, Submodule.restrictScalars_mem,
        AlgHom.toLinearMap_apply] at hx' hy' ⊢
    rw [map_mul]
    obtain ⟨i, hi, e, he, h_level_bound_2⟩ := Submodule.mem_sup.1 hx'
    rw [← h_level_bound_2, add_mul i e]
    refine Submodule.add_mem_sup (I.mul_mem_right _ hi) ?_
    refine filterdreg_monotone _ _ _ ?_
        (filterdreg_product_bound _ _ _ _ _ (Submodule.mul_mem_mul he hy'))
    rw [add_mul s 1 g, one_mul]
    omega
  · intro x hx
    have := span_a_pow_le_comap_n_times_g tau_map w g a height_product_bound_height_invariance_and_dependence hlead j hx
    simp only [Submodule.mem_comap, Submodule.restrictScalars_mem,
        AlgHom.toLinearMap_apply] at this ⊢
    refine Submodule.mem_sup_right (filterdreg_monotone _ _ _ ?_ this)
    have := Nat.mul_le_mul_right g hj
    rw [add_mul s 1 g, one_mul]
    omega

private theorem span_X_pow_a_join_U_pow_le_ideal (hg : 0 < g) (height_product_bound_height_invariance_and_dependence : ∀ v, a v * w v = g)
    (hlead : ∀ v, mv_poly_weight_bounded w (tau_map (X v) - X v) (w v - 1)) (f₀ : MvPolynomial φ L)
    (h : φ → MvPolynomial φ L) (s : ℕ)
    (hs : Submodule.span L (degree_a_polynomial_submodule U a : Set (Polynomial (MvPolynomial φ L))) ^ (s + 1) ≤
      Submodule.span L (insert (Polynomial.monomial 1 f₀)
          (Set.range fun v => Polynomial.C (X v ^ a v) + Polynomial.monomial 1 (h v))) *
        Submodule.span L (degree_a_polynomial_submodule U a : Set (Polynomial (MvPolynomial φ L))) ^ s ⊔
      ⨆ j ≤ s, Submodule.span L (degree_a_polynomial_submodule U a : Set (Polynomial (MvPolynomial φ L))) ^ j)
    (I : Ideal (MvPolynomial φ (Polynomial (MvPolynomial φ L))))
    (hI0 : C Polynomial.X * lift_to_polynomial_alg_hom_weighted_degree_support_2 tau_map f₀ ∈ I)
    (h_matrix_inverse : ∀ v, X v ^ a v + C Polynomial.X * lift_to_polynomial_alg_hom_weighted_degree_support_2 tau_map (h v) ∈ I) :
    (Submodule.span (MvPolynomial φ L) (Set.range fun v =>
        (X v ^ a v : MvPolynomial φ (Polynomial (MvPolynomial φ L)))) ⊔ span_of_mapped_submodule tau_map U) ^ (s + 1) ≤
      I.restrictScalars (MvPolynomial φ L) ⊔ weighted_degree_truncation w g (span_of_mapped_submodule tau_map U)
          ((s + 1) * g - 1) := by
  let T : Submodule (MvPolynomial φ L) (MvPolynomial φ (Polynomial (MvPolynomial φ L))) :=
      Submodule.span _
    ((Submodule.span L (degree_a_polynomial_submodule U a : Set (Polynomial (MvPolynomial φ L)))).map
        (lift_to_polynomial_alg_hom_weighted_degree_support_3 tau_map).toLinearMap : Set _)
  have h_primes_iff : ∀ y ∈ Submodule.span L (degree_a_polynomial_submodule U a : Set (Polynomial (MvPolynomial φ L))),
      lift_to_polynomial_alg_hom_weighted_degree_support_3 tau_map y ∈ T :=
    fun y hy => Submodule.subset_span (Submodule.mem_map_of_mem hy)
  have t_pow_le_truncation : ∀ n, T ^ n ≤ weighted_degree_truncation w g (span_of_mapped_submodule tau_map U) (n * g) := by
    intro n
    refine (Submodule.span_pow _ _).le.trans
        ((Submodule.span_mono (Submodule.pow_subset_pow _)).trans ?_)
    rw [← Submodule.map_pow, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    exact span_a_pow_le_comap_n_times_g tau_map w g a height_product_bound_height_invariance_and_dependence hlead n hy
  have analytic_approx : Submodule.span (MvPolynomial φ L) (Set.range fun v =>
      (X v ^ a v : MvPolynomial φ (Polynomial (MvPolynomial φ L)))) ⊔ span_of_mapped_submodule tau_map U ≤
      T ⊔ weighted_degree_truncation w g (span_of_mapped_submodule tau_map U) (g - 1) := by
    refine sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨v, rfl⟩
      have hY : (X v ^ a v : MvPolynomial φ (Polynomial (MvPolynomial φ L))) =
          lift_to_polynomial_alg_hom_weighted_degree_support_3 tau_map (Polynomial.C (X v ^ a v)) -
          MvPolynomial.map Polynomial.C (tau_map (X v) ^ a v - X v ^ a v) := by
        rw [lift_power_variable_decomposition]; ring
      simp only [SetLike.mem_coe]
      rw [hY]
      exact Submodule.sub_mem_sup (h_primes_iff _ (Submodule.subset_span (Submodule.mem_sup_left
        (Submodule.subset_span ⟨v, rfl⟩))))
        (bounded_weight_poly_in_filterdreg _ _ _ (lead_coeff_X_pow_a_minus_X_pow_a tau_map w g a hg height_product_bound_height_invariance_and_dependence hlead v))
    · rintro _ ⟨q, hq, rfl⟩
      refine Submodule.mem_sup_left ?_
      have e : linear_map_mul_x_comp (K := K) tau_map q = lift_to_polynomial_alg_hom_weighted_degree_support_3 tau_map (Polynomial.monomial 1 q) := by
        rw [lift_monomial_one_eq_x_mul]; rfl
      rw [e]
      exact h_primes_iff _ (Submodule.subset_span (Submodule.mem_sup_right (Submodule.mem_map_of_mem hq)))
  have implies_chain_step : T ^ (s + 1) ≤ I.restrictScalars (MvPolynomial φ L) ⊔ weighted_degree_truncation w g (span_of_mapped_submodule tau_map U)
      ((s + 1) * g - 1) := by
    refine (Submodule.span_pow _ _).le.trans
        ((Submodule.span_mono (Submodule.pow_subset_pow _)).trans ?_)
    rw [← Submodule.map_pow, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    exact span_a_pow_s_plus_one_le_ideal_comap tau_map w g a hg height_product_bound_height_invariance_and_dependence hlead f₀ h s hs I hI0 h_matrix_inverse hy
  calc _ ≤ (T ⊔ weighted_degree_truncation w g (span_of_mapped_submodule tau_map U) (g - 1)) ^ (s + 1) := pow_le_pow_left' analytic_approx _
    _ ≤ T ^ (s + 1) ⊔ weighted_degree_truncation w g (span_of_mapped_submodule tau_map U) ((s + 1) * g - 1) :=
      sup_power_submodule_bound T _ g hg (filterdreg_product_bound _ _ _) (filterdreg_monotone _ _ _) t_pow_le_truncation s
    _ ≤ _ := sup_le implies_chain_step le_sup_right

end Power

theorem main_implication_chain_one_result : main_implication_chain_one_weighted_degree_support := by
  intro not_indep_x hnorm σ φ K _ _ _ _ w f τ U a γ g h_finite_dim
  classical
  have hg : 0 < g := lt_of_le_of_lt (Nat.zero_le _) h_finite_dim.lt
  have ha : ∀ v, a v ≠ 0 := fun v h => by have := h_finite_dim.box v; rw [h, zero_mul] at this; omega
  obtain ⟨f₁, hf₁, h₁, s, hh₁, hs⟩ := graded_submodule_power_bound (K := K)
      (L := fraction_ring_of_mv_poly_ext f K) not_indep_x hnorm
    (U.map (split_aeval_hom f).toLinearMap) (h_finite_dim.fg.map _) a ha
  obtain ⟨f₀, hf₀, rfl⟩ := Submodule.mem_map.1 hf₁
  choose h hh h_le_3 using fun v => Submodule.mem_map.1 (hh₁ v)
  simp only [AlgHom.toLinearMap_apply] at hs h_le_3
  have hlift : ∀ Q, map_poly_mv_poly f (shifted_polynomial_map τ Q) =
      C Polynomial.X * lift_to_polynomial_alg_hom_weighted_degree_support_2 (lift_algebra_hom f τ) (split_aeval_hom f Q) := by
    intro Q
    rw [algebra_map_equals_polynomial_C_map, lift_algebra_hom_eval f τ h_finite_dim.shift.base]
    simp only [map_poly_mv_poly, shifted_polynomial_map, map_mul, MvPolynomial.map_C, Polynomial.coe_mapRingHom,
        Polynomial.map_X,
      MvPolynomial.map_map]
    rw [show (Polynomial.mapRingHom (split_aeval_hom f (K := K)).toRingHom).comp Polynomial.C =
        Polynomial.C.comp (split_aeval_hom f (K := K)).toRingHom from RingHom.ext fun x =>
            Polynomial.map_C _]
  have hlead : ∀ v, mv_poly_weight_bounded (w ∘ f) (lift_algebra_hom f τ (X v) - X v) ((w ∘ f) v - 1) := by
    intro v β hβ
    have h1 : lift_algebra_hom f τ (X v) - X v =
        MvPolynomial.map (split_aeval_hom f (K := K)).toRingHom (τ (X (f v)) - X v) := by
      simp [lift_algebra_hom, map_sub]
    rw [h1] at hβ
    have := h_finite_dim.shift.lead v β (MvPolynomial.support_map_subset _ _ hβ)
    simp only [Function.comp_apply]
    omega
  have h_deformation : Ideal.span ((U.map (split_aeval_hom f).toLinearMap :
      Submodule K (MvPolynomial φ (fraction_ring_of_mv_poly_ext f K))) :
      Set (MvPolynomial φ (fraction_ring_of_mv_poly_ext f K))) = ⊤ := by
    obtain ⟨R, hR, r_nonneg, hRs⟩ := h_finite_dim.symmetric_approximation_existence
    refine Ideal.eq_top_of_isUnit_mem _ ?_ (split_aeval_hom_unit_of_supported_outside_range f r_nonneg hRs)
    rw [Submodule.map_coe, AlgHom.coe_toLinearMap, ← Ideal.map_span]
    exact Ideal.mem_map_of_mem _ hR
  let G : Set (MvPolynomial φ (Polynomial (MvPolynomial σ K))) :=
    insert (shifted_polynomial_map τ f₀) (Set.range fun v => X v ^ a v + shifted_polynomial_map τ (h v))
  have hI0 : C Polynomial.X * lift_to_polynomial_alg_hom_weighted_degree_support_2 (lift_algebra_hom f τ) (split_aeval_hom f f₀) ∈ Ideal.span
      (map_poly_mv_poly f '' G) := by
    rw [← hlift]
    exact Ideal.subset_span ⟨_, Set.mem_insert _ _, rfl⟩
  have h_matrix_inverse : ∀ v, X v ^ a v + C Polynomial.X * lift_to_polynomial_alg_hom_weighted_degree_support_2 (lift_algebra_hom f τ) (h₁ v) ∈ Ideal.span
      (map_poly_mv_poly f '' G) := by
    intro v
    rw [← h_le_3 v, ← hlift]
    have e : map_poly_mv_poly f (X v ^ a v + shifted_polynomial_map τ (h v)) =
        X v ^ a v + map_poly_mv_poly f (shifted_polynomial_map τ (h v)) := by
      simp [map_poly_mv_poly]
    rw [← e]
    exact Ideal.subset_span ⟨_, Set.mem_insert_of_mem _ ⟨v, rfl⟩, rfl⟩
  obtain ⟨p, hp, hpI⟩ := exists_monic_polynomial_in_ideal_weighted_degree_support_3 (w ∘ f) g _ a s _ hg h_finite_dim.box
    (span_image_fg (lift_algebra_hom f τ) (h_finite_dim.fg.map _))
    (span_X_pow_a_join_U_pow_le_ideal (lift_algebra_hom f τ) (w ∘ f) g a hg h_finite_dim.box hlead _ h₁ s hs _ hI0 h_matrix_inverse)
    (exists_preimage_of_polynomial_X (lift_algebra_hom f τ) (w ∘ f) g h_deformation)
  obtain ⟨M, omega1_relation, hMs, hMI⟩ := monic_leading_coeff_support f G p hp hpI
  exact ⟨f₀, hf₀, h, M, hh, omega1_relation, hMs, hMI⟩

end bounded_height_framework.weighted_degree_support
