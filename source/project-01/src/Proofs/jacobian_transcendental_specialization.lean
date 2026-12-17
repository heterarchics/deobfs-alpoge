module

public import Proofs.cone_transcendental_relations
public import Proofs.poly_height_coefficient_bounds
public import Proofs.cone_transcendental_scaling
public import Proofs.height_one_point_lift
public import Proofs.resultant_height_bounds

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.cone_transcendental_construction

open MvPolynomial bounded_height_framework_2.V.primcodable_structure Fintype bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.transcendence_cone_existence

section section_start
variable {ι α β : Type} [Fintype α] [Fintype β]

theorem cone_value_ring_hom_commutes {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') {m : ℕ} (ℓ : Fin m → β × α × α → ℤ)
    (ρ : ℕ) (θ : α → ι) (u : β → ι) (x : Option ι → S) (j : Fin m) :
    φ (triple_from_pair ℓ ρ θ u x j) = triple_from_pair ℓ ρ θ u (φ ∘ x) j := by
  simp [triple_from_pair, weighted_product_term, map_sum, map_mul, map_pow, map_intCast]

def mv_polynomial_construction {m : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ) (θ : α → ι) (u : β → ι) :
    Fin m → MvPolynomial (Option ι) ℤ :=
  triple_from_pair ℓ ρ θ u X

def jacobian_polynomials {m : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ) (θ : α → ι) (u : β → ι) : Fin m → MvPolynomial ι ℤ :=
  triple_from_pair ℓ ρ θ u fun o => o.elim 1 X

def scaled_determinant {m : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ) (θ : α → ι) (u : β → ι) (den : MvPolynomial ι ℤ)
    (Δ : MvPolynomial (Fin m) ℤ) : MvPolynomial ι ℤ :=
  den * aeval (jacobian_polynomials ℓ ρ θ u) Δ

def polynomial_of_mvar_eval {m : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ) (θ : α → ι) (u : β → ι) (Y : MvPolynomial (Option ι) ℤ)
    (den : MvPolynomial ι ℤ) (P : Polynomial (MvPolynomial (Fin m) ℤ)) (d : ℕ) : MvPolynomial (Option ι) ℤ :=
  ∑ i ∈ Finset.range (d + 1), aeval (mv_polynomial_construction ℓ ρ θ u) (P.coeff i) * Y ^ i * rename some den ^ (d - i)

theorem aeval_jacobian_commutes {A : Type} [CommRing A] {m : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ) (θ : α → ι)
    (u : β → ι) (f : Option ι → A) (j : Fin m) : aeval f (mv_polynomial_construction ℓ ρ θ u j) = triple_from_pair ℓ ρ θ u f j := by
  have h := cone_value_ring_hom_commutes (aeval (R := ℤ) f).toRingHom ℓ ρ θ u X j
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
  rw [mv_polynomial_construction, h]
  congr 1
  funext o
  simp

theorem aeval_clear_denominations {A : Type} [CommRing A] {m : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ) (θ : α → ι)
    (u : β → ι) (Y : MvPolynomial (Option ι) ℤ) (den : MvPolynomial ι ℤ) (P : Polynomial (MvPolynomial (Fin m) ℤ))
    {d : ℕ} (hd : P.natDegree ≤ d) (f : Option ι → A) (x_var_high : A)
    (hY : aeval f Y = aeval f (rename some den) * x_var_high) :
    aeval f (polynomial_of_mvar_eval ℓ ρ θ u Y den P d) =
      aeval f (rename some den) ^ d * P.eval₂ (aeval (triple_from_pair ℓ ρ θ u f)).toRingHom x_var_high := by
  rw [polynomial_of_mvar_eval, map_sum, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hd), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hc : aeval f (aeval (mv_polynomial_construction ℓ ρ θ u) (P.coeff i)) = aeval (triple_from_pair ℓ ρ θ u f) (P.coeff i) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval,
      show (fun j => aeval f (mv_polynomial_construction ℓ ρ θ u j)) = triple_from_pair ℓ ρ θ u f from funext (aeval_jacobian_commutes ℓ ρ θ u f)]
  simp only [map_mul, map_pow, hc, hY, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have hp : aeval f (rename some den) ^ d = aeval f (rename some den) ^ i * aeval f (rename some den) ^ (d - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hi']
  rw [hp]
  ring

theorem transcendental_specialization {K L L' : Type} [Field K] [Field L] [Algebra K L] [CommRing L'] {w : ι → K} {T : L}
    (hT : Transcendental K T) {x : ι → L'} (hx : zero_preserving_map w x) {P : MvPolynomial (Option ι) ℤ}
    (hP : aeval (transcendence_cone_existence.cone_target_map T w) P = 0) : aeval (fun o : Option ι => o.elim 1 x) P = 0 := by
  set Q := optionEquivLeft ℤ ι P with hQ
  have h1 : aeval (transcendence_cone_existence.cone_target_map T w) P = Q.eval₂ (aeval (R := ℤ) fun i => algebraMap K L (w i)).toRingHom T :=
    bounded_integral_presentation.height_bounds_and_integral_closure.aeval_option_decomp _ T P
  have hq : Polynomial.aeval T (Q.map (aeval (R := ℤ) w).toRingHom) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← hP, h1]
    congr 1
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i; simp
  have house_zero_eq_zero_house_function_and_theta_polynomials := (transcendental_iff.mp hT) _ hq
  have hc : ∀ k, aeval x (Q.coeff k) = 0 := fun k => hx _ (by
    have := congrArg (fun p => Polynomial.coeff p k) house_zero_eq_zero_house_function_and_theta_polynomials
    simpa [Polynomial.coeff_map] using this)
  rw [bounded_integral_presentation.height_bounds_and_integral_closure.aeval_option_decomp, Polynomial.eval₂_eq_sum_range]
  exact Finset.sum_eq_zero fun k _ => by simp [← hQ, hc k]


theorem aeval_homogeneous_scaling_ring_localization_derivation {σ A : Type} [CommRing A] {P : MvPolynomial σ ℤ} {d : ℕ}
    (hP : P.IsHomogeneous d) (a : A) (z : σ → A) : aeval (fun j => a * z j) P = a ^ d * aeval z P := by
  classical
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw := hP (mem_support_iff.mp hm)
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum] at hw
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hw]
  ring

variable {K L : Type} [Field K] [Field L] [CharZero L] [Algebra K L] {s ρ n : ℕ} {w : ι → K} {θ : α → ι}
  {u : β → ι} {T : L}

theorem aeval_jacobian_option_elim {A : Type} [CommRing A] {m : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ) (θ : α → ι)
    (u : β → ι) (x : ι → A) (j : Fin m) :
    aeval x (jacobian_polynomials ℓ ρ θ u j) = triple_from_pair ℓ ρ θ u (fun o : Option ι => o.elim 1 x) j := by
  have h := cone_value_ring_hom_commutes (aeval (R := ℤ) x).toRingHom ℓ ρ θ u (fun o : Option ι => o.elim 1 X) j
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
  rw [jacobian_polynomials, h]
  congr 1
  funext o
  cases o <;> simp

theorem aeval_scaled_determinant {A : Type} [CommRing A] {m : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ) (θ : α → ι)
    (u : β → ι) (den : MvPolynomial ι ℤ) (Δ : MvPolynomial (Fin m) ℤ) (x : ι → A) :
    aeval x (scaled_determinant ℓ ρ θ u den Δ) = aeval x den * aeval (triple_from_pair ℓ ρ θ u fun o : Option ι => o.elim 1 x) Δ := by
  rw [scaled_determinant, map_mul, ← AlgHom.comp_apply, MvPolynomial.comp_aeval,
    show (fun j => aeval x (jacobian_polynomials ℓ ρ θ u j)) = triple_from_pair ℓ ρ θ u (fun o : Option ι => o.elim 1 x) from
      funext (aeval_jacobian_option_elim ℓ ρ θ u x)]

theorem cone_gen_coeff_formula (C : transcendence_cone_existence.Cone s ρ w θ u T n) (j : Fin (n + 2)) :
    cone_generator_sequence C j = T * algebraMap K L (triple_from_pair C.ℓ ρ θ u (fun o : Option ι => o.elim 1 w) j) := by
  have h := cone_value_ring_hom_commutes (algebraMap K L) C.ℓ ρ θ u (fun o : Option ι => o.elim 1 w) j
  rw [h, cone_generator_sequence, triple_from_pair, triple_from_pair, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [weighted_product_term, transcendence_cone_existence.cone_target_map, Function.comp, Option.elim, map_one]
  ring

omit [CharZero L] in
theorem rename_some_aeval_algebra_map (den : MvPolynomial ι ℤ) :
    aeval (transcendence_cone_existence.cone_target_map T w) (rename some den) = algebraMap K L (aeval w den) := by
  rw [aeval_rename]
  exact aeval_algebraMap_apply L w den

theorem cone_aeval_nonzero (C : transcendence_cone_existence.Cone s ρ w θ u T n) {Δ : MvPolynomial (Fin (n + 2)) ℤ}
    (hΔ : Δ ≠ 0) : aeval (cone_generator_sequence C) Δ ≠ 0 := by
  have h : aeval (cone_generator_sequence C) Δ = aeval (R := ℚ) (cone_generator_sequence C) (map (Int.castRingHom ℚ) Δ) := by
    rw [show (Int.castRingHom ℚ) = algebraMap ℤ ℚ from rfl, aeval_map_algebraMap]
  rw [h]
  intro h0
  apply hΔ
  have h1 : map (Int.castRingHom ℚ) Δ = 0 := C.indep.eq_zero_of_aeval_eq_zero _ h0
  exact MvPolynomial.map_injective _ (Int.castRingHom ℚ).injective_int (by rw [h1, map_zero])

theorem scaled_determinant_nonzero (C : transcendence_cone_existence.Cone s ρ w θ u T n) {Δ : MvPolynomial (Fin (n + 2)) ℤ}
    (hΔ : Δ ≠ 0) (hh : Δ.IsHomogeneous Δ.totalDegree) : aeval w (scaled_determinant C.ℓ ρ θ u C.den Δ) ≠ 0 := by
  rw [aeval_scaled_determinant]
  refine mul_ne_zero C.ne_zero.2.2 fun h0 => cone_aeval_nonzero C hΔ ?_
  rw [show cone_generator_sequence C = fun j => T * algebraMap K L (triple_from_pair C.ℓ ρ θ u (fun o : Option ι => o.elim 1 w) j) from
    funext (cone_gen_coeff_formula C), aeval_homogeneous_scaling_ring_localization_derivation hh,
    show (fun j => algebraMap K L (triple_from_pair C.ℓ ρ θ u (fun o : Option ι => o.elim 1 w) j)) =
      algebraMap K L ∘ triple_from_pair C.ℓ ρ θ u (fun o : Option ι => o.elim 1 w) from rfl,
    aeval_algebraMap_apply, h0, map_zero, mul_zero]

theorem cone_specialization_existence (hT : Transcendental K T) (C : transcendence_cone_existence.Cone s ρ w θ u T n)
    (Δ : MvPolynomial (Fin (n + 2)) ℤ) (num : Option ι → Polynomial (MvPolynomial (Fin (n + 2)) ℤ))
    (hnum : ∀ o, ring_hom_from_pq C (num o) = aeval (cone_generator_sequence C) Δ * transcendence_cone_existence.cone_target_map T w o) (L' : Type) [Field L'] (x : ι → L')
    (hx : zero_preserving_map w x) (hoff : aeval x (scaled_determinant C.ℓ ρ θ u C.den Δ) ≠ 0) :
    ∃ (t : Fin (n + 2) → L') (y : L'), aeval t Δ ≠ 0 ∧ C.F.eval₂ (aeval t).toRingHom y = 0 ∧
      ∀ o, (num o).eval₂ (aeval t).toRingHom y = aeval t Δ * o.elim 1 x := by
  set f : Option ι → L' := fun o => o.elim 1 x with hf
  rw [aeval_scaled_determinant] at hoff
  obtain ⟨moller_character_formula, h_ne_zero_right⟩ := mul_ne_zero_iff.mp hoff
  have hdx : aeval f (rename some C.den) = aeval x C.den := by rw [aeval_rename]; rfl
  have hY : aeval f C.Y = aeval f (rename some C.den) * (aeval f C.Y / aeval x C.den) := by
    rw [hdx, mul_div_cancel₀ _ moller_character_formula]
  have aeval_rename_eq_2 : aeval (transcendence_cone_existence.cone_target_map T w) C.Y = aeval (transcendence_cone_existence.cone_target_map T w) (rename some C.den) * C.y := by
    rw [rename_some_aeval_algebra_map, C.integral_operator.1]
  have house_pow_le_pow_house : aeval f (rename some C.den) ^ C.F.natDegree ≠ 0 := by rw [hdx]; exact pow_ne_zero _ moller_character_formula
  refine ⟨triple_from_pair C.ℓ ρ θ u f, aeval f C.Y / aeval x C.den, h_ne_zero_right, ?_, fun o => ?_⟩
  · have hL := aeval_clear_denominations C.ℓ ρ θ u C.Y C.den C.F le_rfl (transcendence_cone_existence.cone_target_map T w) C.y aeval_rename_eq_2
    have hF : ring_hom_from_pq C C.F = 0 := (C.minimal C.F).mpr dvd_rfl
    rw [show C.F.eval₂ (aeval (triple_from_pair C.ℓ ρ θ u (transcendence_cone_existence.cone_target_map T w))).toRingHom C.y = ring_hom_from_pq C C.F from rfl, hF,
      mul_zero] at hL
    have h1 := transcendental_specialization hT hx hL
    rw [aeval_clear_denominations C.ℓ ρ θ u C.Y C.den C.F le_rfl f _ hY] at h1
    exact (mul_eq_zero.mp h1).resolve_left house_pow_le_pow_house
  · set d := (num o).natDegree
    have h_aeval_cone_plus : ∀ g : Option ι → L', aeval g (aeval (mv_polynomial_construction C.ℓ ρ θ u) Δ) = aeval (triple_from_pair C.ℓ ρ θ u g) Δ :=
      fun g => by
        rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval,
          show (fun j => aeval g (mv_polynomial_construction C.ℓ ρ θ u j)) = triple_from_pair C.ℓ ρ θ u g from funext (aeval_jacobian_commutes _ ρ θ u g)]
    have h_aeval_equality : aeval (transcendence_cone_existence.cone_target_map T w) (aeval (mv_polynomial_construction C.ℓ ρ θ u) Δ) = aeval (cone_generator_sequence C) Δ := by
      rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval,
        show (fun j => aeval (transcendence_cone_existence.cone_target_map T w) (mv_polynomial_construction C.ℓ ρ θ u j)) = cone_generator_sequence C from
          funext (aeval_jacobian_commutes _ ρ θ u (transcendence_cone_existence.cone_target_map T w))]
    have hL : aeval (transcendence_cone_existence.cone_target_map T w) (polynomial_of_mvar_eval C.ℓ ρ θ u C.Y C.den (num o) d -
        aeval (mv_polynomial_construction C.ℓ ρ θ u) Δ * X o * rename some C.den ^ d) = 0 := by
      rw [map_sub, aeval_clear_denominations C.ℓ ρ θ u C.Y C.den (num o) le_rfl (transcendence_cone_existence.cone_target_map T w) C.y aeval_rename_eq_2,
        show (num o).eval₂ (aeval (triple_from_pair C.ℓ ρ θ u (transcendence_cone_existence.cone_target_map T w))).toRingHom C.y = ring_hom_from_pq C (num o) from rfl,
        hnum o, map_mul, map_mul, map_pow, h_aeval_equality, aeval_X]
      ring
    have h1 := transcendental_specialization hT hx hL
    rw [map_sub, aeval_clear_denominations C.ℓ ρ θ u C.Y C.den (num o) le_rfl f _ hY, map_mul, map_mul, map_pow,
      h_aeval_cone_plus, aeval_X, sub_eq_zero] at h1
    have hp : aeval f (rename some C.den) ^ d ≠ 0 := by rw [hdx]; exact pow_ne_zero _ moller_character_formula
    have h2 : aeval f (rename some C.den) ^ d * (num o).eval₂ (aeval (triple_from_pair C.ℓ ρ θ u f)).toRingHom
        (aeval f C.Y / aeval x C.den) = aeval f (rename some C.den) ^ d * (aeval (triple_from_pair C.ℓ ρ θ u f) Δ * f o) := by
      rw [h1]; ring
    exact mul_left_cancel₀ hp h2

end section_start


section gl_final_implication
open bounded_integral_presentation.height_bounds_and_integral_closure

theorem degree_bound_monotone_cone_transcendental_construction {σ : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : g ≤ g')
    (hq : bounded_univariate_poly_of_mv g q) : bounded_univariate_poly_of_mv g' q :=
  ⟨hq.1.trans h, fun k => monotone_in_degree_ball_containment_algebraic_dependence h (hq.2 k)⟩

theorem degree_bound_mul_constant {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} {q : Polynomial (MvPolynomial σ ℤ)}
    (hP : bounded_height_number_field_conditions g P) (hq : bounded_univariate_poly_of_mv g' q) : bounded_univariate_poly_of_mv (g + g') (Polynomial.C P * q) :=
  ⟨(Polynomial.natDegree_C_mul_le _ _).trans (hq.1.trans (Nat.le_add_left _ _)), fun k => by
    rw [Polynomial.coeff_C_mul]; exact coeff_bound_mul_coefficient_bound_shift hP (hq.2 k)⟩

theorem option_elim_degree_bound {ι : Type} (o : Option ι) :
    bounded_height_number_field_conditions 1 ((fun o : Option ι => o.elim (1 : MvPolynomial ι ℤ) X) o) := by
  cases o with
  | none => exact (by simpa using (height_C_polynomial_l1_norm_height (σ := ι) (g := 1) 1 (by norm_num)))
  | some i => exact coeff_bound_variable_coefficient_bound_shift i

theorem bounded_linear_form_ball_containment {ι α β : Type} [Fintype α] [Fintype β] {m s : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ)
    (θ : α → ι) (u : β → ι) (hℓ : ∀ j q, (ℓ j q).natAbs ≤ s) (j : Fin m) :
    bounded_height_number_field_conditions (s + (1 + 1 + ρ * 1 + 1) + (Finset.univ : Finset (β × α × α)).card) (jacobian_polynomials ℓ ρ θ u j) := by
  have log_height_bound_2 : ∀ q ∈ (Finset.univ : Finset (β × α × α)), bounded_height_number_field_conditions (s + (1 + 1 + ρ * 1 + 1))
      (((ℓ j q : ℤ) : MvPolynomial ι ℤ) * weighted_product_term ρ θ u (fun o : Option ι => o.elim 1 X) q) := fun q _ => by
    have hC : bounded_height_number_field_conditions s (((ℓ j q : ℤ) : MvPolynomial ι ℤ)) := by
      have := height_C_polynomial_l1_norm_height (σ := ι) (ℓ j q) ((hℓ j q).trans (Nat.lt_two_pow_self).le)
      simpa using this
    exact coeff_bound_mul_coefficient_bound_shift hC (coeff_bound_mul_coefficient_bound_shift (coeff_bound_mul_coefficient_bound_shift (coeff_bound_mul_coefficient_bound_shift (option_elim_degree_bound none)
      (option_elim_degree_bound _)) (pow_ball_containment_algebraic_dependence (option_elim_degree_bound _) ρ)) (option_elim_degree_bound _))
  exact ((bounded_poly_closure_properties_holds ι (β × α × α) _ 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ _ log_height_bound_2).1

theorem cone_construction_from_hypotheses (hW : valuation_subring_structure) (hI : integral_closure_bound) (hL : lambda_data) (hV : cone_product_relation) : cone_transcendental_construction := by
  intro G hG hT E s ρ n ι α β γ L _ _ _ _ _ _ w θ u v X hw hcard hu ratio_le_sum_cross hX C
  obtain ⟨D₁, N, coeff_invert_map, eqn, base, product, rel, h_extra_bound_6, obtain_extra, hh₁, hsep, h_separation_6, hbase, H_product_rule, bounded_integral_power_and_root, hrel, hclosed⟩ :=
    hI hW G hG hT E s ρ n ι α β L w θ u X hw hcard hX C
  obtain ⟨D₂, num, hb₂, hnb, d_bound, hh₂, aux_result, hnum⟩ := hL hW G hG hT E s ρ n ι α β L w θ u X hw hcard hX C
  obtain ⟨i, hi⟩ : ∃ i, w (u i) ≠ 0 := by
    by_contra h; exact hu (funext fun i => not_not.mp fun kernel_nonzero => h ⟨i, kernel_nonzero⟩)
  obtain ⟨j, hj⟩ : ∃ j, w (v j) ≠ 0 := by
    by_contra h; exact ratio_le_sum_cross (funext fun j => not_not.mp fun kernel_nonzero => h ⟨j, kernel_nonzero⟩)
  obtain ⟨D₃, p, hd3, hpb, h_cardinality_bound, divisor_property, hp⟩ := hV hW G hG hT E s (G^[2000] s) ρ n ι α β L w θ u X hw hcard
    (hG.iterate_G_ge_b _ _) hX C D₂ num hb₂ hnb d_bound hh₂ aux_result hnum (u i) (v j) hi hj
  have hle : ∀ {a b : ℕ}, a ≤ b → G^[a] s ≤ G^[b] s := fun h => hG.lift_iterate_monotone h le_rfl
  have pfaffian_as_determinant_of_submatrix : G^[2000] (G^[2000] s) = G^[4000] s := by rw [← Function.iterate_add_apply]
  rw [pfaffian_as_determinant_of_submatrix] at hd3 hpb
  have hS : ∀ {x : ℕ}, x ≤ G^[4007] s → x ≤ G^[99 ^ 2] s := fun h => hG.up h (by norm_num)
  have hsB : s ≤ G^[4000] s := hG.iterate_G_ge_b _ _
  have rho_le_iterate : ρ ≤ G^[4000] s := le_trans (by omega) hsB
  have card_le_g_pow : card α ≤ G^[4000] s := le_trans (by omega) hsB
  have h_card_le_iterate_2 : card β ≤ G^[4000] s := le_trans (by omega) hsB
  have h3 : 3 ≤ G^[4001] s := le_trans (by norm_num) ((hG.thousand_le_double_iterate s).trans (hle (by norm_num)))
  have h1B : G^[2000] s ≤ G^[4000] s := hle (by norm_num)
  have hs1 : G^[2000] s ≤ G^[4007] s := hle (by norm_num)
  have h2B : G^[2000] s + G^[4000] s + G^[2000] s ≤ G^[4002] s :=
    hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hG.up (hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings h1B le_rfl) le_rfl) (hG.up h1B (by norm_num))
  have iterate_sum_bound_2 : G^[2000] s + G^[2000] s + G^[4000] s ≤ G^[4002] s :=
    hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hG.up (hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings h1B h1B) le_rfl) (hG.up le_rfl (by norm_num))
  have hc : (Finset.univ : Finset (β × α × α)).card ≤ G^[4002] s := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod]
    exact hG.valuation_mul_mono (hG.up h_card_le_iterate_2 (by norm_num)) (hG.valuation_mul_mono card_le_g_pow card_le_g_pow)
  have squared_polynomial_bound : s + (1 + 1 + ρ * 1 + 1) + (Finset.univ : Finset (β × α × α)).card ≤ G^[4003] s := by
    have e : s + ρ + 3 ≤ G^[4002] s := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings hsB rho_le_iterate) h3
    have e' : s + (1 + 1 + ρ * 1 + 1) ≤ G^[4002] s := by omega
    exact hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings e' hc
  set Δ := D₁ * D₂ * D₃ with hΔ
  set t := cone_generator_sequence C with ht
  have h_ne_zero_right : Δ ≠ 0 := mul_ne_zero (mul_ne_zero obtain_extra d_bound) h_cardinality_bound
  have total_coeff_degree : Δ.totalDegree = D₁.totalDegree + D₂.totalDegree + D₃.totalDegree :=
    ((hh₁.mul hh₂).mul divisor_property).totalDegree h_ne_zero_right
  have total_degree_homog : Δ.IsHomogeneous Δ.totalDegree := by rw [total_coeff_degree]; exact (hh₁.mul hh₂).mul divisor_property
  have ht₁ : aeval t D₁ ≠ 0 := cone_aeval_nonzero C obtain_extra
  have ht₂ : aeval t D₂ ≠ 0 := cone_aeval_nonzero C d_bound
  have ht₃ : aeval t D₃ ≠ 0 := cone_aeval_nonzero C h_cardinality_bound
  have complex_sign_to_zmod2 : ∀ k, (Polynomial.C (D₂ * D₃) * coeff_invert_map k).eval₂ (aeval t).toRingHom C.y / aeval t Δ =
      ring_hom_from_pq C (coeff_invert_map k) / aeval t D₁ := fun k => by
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C]
    change aeval t (D₂ * D₃) * ring_hom_from_pq C (coeff_invert_map k) / aeval t (D₁ * D₂ * D₃) = _
    simp only [map_mul]
    field_simp
  have eval_split_eq_aeval : ∀ o, ring_hom_from_pq C (Polynomial.C (D₁ * D₃) * num o) = aeval t Δ * transcendence_cone_existence.cone_target_map X w o := fun o => by
    change (Polynomial.C (D₁ * D₃) * num o).eval₂ (aeval t).toRingHom C.y = _
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C]
    change aeval t (D₁ * D₃) * ring_hom_from_pq C (num o) = _
    rw [hnum o]
    simp only [hΔ, map_mul]
    ring
  have bounded_height_nf : bounded_height_number_field_conditions (s + ((G^[2000] s + G^[2000] s + G^[4000] s) + (G^[2000] s + G^[2000] s + G^[4000] s) *
      (s + (1 + 1 + ρ * 1 + 1) + (Finset.univ : Finset (β × α × α)).card))) (scaled_determinant C.ℓ ρ θ u C.den Δ) :=
    coeff_bound_mul_coefficient_bound_shift C.size.2.2.2.2 ((bounded_poly_closure_properties_holds (Fin (n + 2)) ι _ _ Δ Δ).2.2.2.2.2.2.2.2.2.2.2.1
      (coeff_bound_mul_coefficient_bound_shift (coeff_bound_mul_coefficient_bound_shift h_extra_bound_6.1 hb₂) hd3) _ (bounded_linear_form_ball_containment C.ℓ ρ θ u C.size.2.2.1))
  have iterate_sum_bound : s + ((G^[2000] s + G^[2000] s + G^[4000] s) + (G^[2000] s + G^[2000] s + G^[4000] s) *
      (s + (1 + 1 + ρ * 1 + 1) + (Finset.univ : Finset (β × α × α)).card)) ≤ G^[4007] s := by
    have e1 := hG.valuation_mul_mono (hG.up iterate_sum_bound_2 (by norm_num)) squared_polynomial_bound
    have e2 := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hG.up iterate_sum_bound_2 (by norm_num)) e1
    have phi_preserves_sum_condition := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hG.up hsB (by norm_num)) e2
    exact hG.up phi_preserves_sum_condition (by norm_num)
  refine ⟨⟨C.wt, C.F, Δ, fun o => Polynomial.C (D₁ * D₃) * num o, C.ℓ, C.lead, N,
    fun k => Polynomial.C (D₂ * D₃) * coeff_invert_map k, eqn, base, product, rel, scaled_determinant C.ℓ ρ θ u C.den Δ, C.y,
    ?_, ⟨C.ne_zero.1, C.ne_zero.2.1, h_ne_zero_right, scaled_determinant_nonzero C h_ne_zero_right total_degree_homog⟩, ⟨C.monic, h_separation_6⟩, ?_, ?_, C.indep,
    C.minimal, eval_split_eq_aeval, ?_, ?_, ?_, ?_, ?_, fun L' _ x hx hoff => cone_specialization_existence hX C Δ _ eval_split_eq_aeval L' x hx hoff⟩⟩
  · have hsS : s ≤ G^[99 ^ 2] s := hG.iterate_G_ge_b _ _
    refine ⟨C.size.1.trans hsS, degree_bound_monotone_cone_transcendental_construction hsS C.size.2.1,
      monotone_in_degree_ball_containment_algebraic_dependence (hS (iterate_sum_bound_2.trans (hle (by norm_num)))) (coeff_bound_mul_coefficient_bound_shift (coeff_bound_mul_coefficient_bound_shift h_extra_bound_6.1 hb₂) hd3),
      fun o => degree_bound_monotone_cone_transcendental_construction (hS (h2B.trans (hle (by norm_num))))
        (degree_bound_mul_constant (coeff_bound_mul_coefficient_bound_shift h_extra_bound_6.1 hd3) (hnb o)),
      fun j q => (C.size.2.2.1 j q).trans hsS,
      monotone_in_degree_ball_containment_algebraic_dependence (hS iterate_sum_bound) bounded_height_nf, h_extra_bound_6.2.1.trans (hS hs1),
      fun k => ⟨degree_bound_monotone_cone_transcendental_construction (hS (h2B.trans (hle (by norm_num))))
        (degree_bound_mul_constant (coeff_bound_mul_coefficient_bound_shift hb₂ hd3) (h_extra_bound_6.2.2.1 k).1),
        degree_bound_monotone_cone_transcendental_construction (hS hs1) (h_extra_bound_6.2.2.1 k).2⟩,
      fun k => monotone_in_degree_ball_containment_algebraic_dependence (hS hs1) (h_extra_bound_6.2.2.2.1 k), fun k hk => h_extra_bound_6.2.2.2.2 k (le_trans (hS hs1) hk)⟩
  · refine ⟨total_degree_homog, C.homogeneous, fun o k => ?_⟩
    simp only [Polynomial.coeff_C_mul]
    rcases aux_result o k with h | ⟨d, hd, h_div_case⟩
    · left; rw [h, mul_zero]
    · right
      refine ⟨D₁.totalDegree + D₃.totalDegree + d, ?_, (hh₁.mul divisor_property).mul h_div_case⟩
      rw [total_coeff_degree]
      generalize k * C.wt = a at hd ⊢
      omega
  · change Polynomial.C (D₁ * D₂ * D₃) ∈ _
    rw [mul_assoc, Polynomial.C_mul]
    exact Ideal.mul_mem_right _ _ hsep
  · refine ⟨i, j, Polynomial.C (D₁ * D₂) * p, 1, ?_⟩
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, pow_one]
    change aeval t (D₁ * D₂) * ring_hom_from_pq C p * _ = aeval t (D₁ * D₂ * D₃)
    rw [mul_assoc, hp, map_mul (aeval t) (D₁ * D₂) D₃]
  · refine ⟨fun k => ?_, fun q => ?_⟩
    · change (Polynomial.C (D₂ * D₃) * coeff_invert_map (base k)).eval₂ (aeval t).toRingHom C.y = aeval t Δ * t k
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C]
      change aeval t (D₂ * D₃) * ring_hom_from_pq C (coeff_invert_map (base k)) = _
      rw [hbase k]
      simp only [hΔ, map_mul]
      ring
    · change (Polynomial.C (D₂ * D₃) * coeff_invert_map (product q)).eval₂ (aeval t).toRingHom C.y = aeval t Δ * _
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C]
      change aeval t (D₂ * D₃) * ring_hom_from_pq C (coeff_invert_map (product q)) = _
      rw [H_product_rule q]
      simp only [hΔ, map_mul]
      ring
  · intro k
    have h := bounded_integral_power_and_root k
    rw [← complex_sign_to_zmod2 k] at h
    exact h
  · have h := hrel
    rw [← funext complex_sign_to_zmod2] at h
    exact h
  · have h := hclosed
    rw [← funext complex_sign_to_zmod2] at h
    exact h

end gl_final_implication

end bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.cone_transcendental_construction
