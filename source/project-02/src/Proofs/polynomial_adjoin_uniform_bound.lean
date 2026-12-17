module
public import Proofs.kahler_height_bound_scheme

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties

open NumberField IsDedekindDomain MvPolynomial Module V_structure Height

private theorem monotone_growth_bound {G : ℕ → ℕ} (hG : algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b ≤ G b :=
  calc b ≤ b + 2 := Nat.le_add_right b 2
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.2 b

private theorem iterate_growth_lower_bound_field_extension_transfer {G : ℕ → ℕ} (hG : algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (monotone_growth_bound hG _)

private theorem lift_mul_le_2 {G G' : ℕ → ℕ} (h : algebraic_independence_bounding.Lift G G') (g : ℕ) : g * G g ≤ G' g := by
  have hG := h.1
  have h1 : g * G g ≤ G g * G g := Nat.mul_le_mul_right _ (monotone_growth_bound hG g)
  have h2 : G g * G g ≤ (G g + 2) ^ (G g + 2) :=
    calc G g * G g ≤ (G g + 2) * (G g + 2) := Nat.mul_le_mul (by omega) (by omega)
      _ = (G g + 2) ^ 2 := (sq _).symm
      _ ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : G (G g) ≤ G^[99] g := by
    rw [show 99 = 97 + 2 from rfl, Function.iterate_add_apply]
    exact iterate_growth_lower_bound_field_extension_transfer hG _ _
  exact h1.trans (h2.trans ((hG.2 _).trans (h3.trans (h.2 g))))

variable {k : Type} [Field k] [NumberField k]

omit [NumberField k] in
private theorem adjoin_element_polynomial_rep (θ : 𝓞 k) {z : k}
    (hz : z ∈ Algebra.adjoin ℤ {(θ : k)}) :
    ∃ n : Fin ((minpoly ℤ (θ : k)).natDegree + 1) → ℤ,
      z = ∑ l, (n l : k) * (θ : k) ^ (l : ℕ) := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hz
  obtain ⟨p, rfl⟩ := hz
  have h_nat_degree_bound_3 : (minpoly ℤ (θ : k)).Monic := minpoly.monic (RingOfIntegers.isIntegral_coe θ)
  refine ⟨fun l => (p %ₘ minpoly ℤ (θ : k)).coeff l, ?_⟩
  have hlt : (p %ₘ minpoly ℤ (θ : k)).natDegree < (minpoly ℤ (θ : k)).natDegree + 1 :=
    Nat.lt_succ_of_le (Polynomial.natDegree_modByMonic_le p h_nat_degree_bound_3)
  change Polynomial.aeval (θ : k) p = _
  rw [← Polynomial.aeval_modByMonic_eq_self_of_root (minpoly.aeval ℤ (θ : k)),
    Polynomial.aeval_eq_sum_range' hlt, ← Fin.sum_univ_eq_sum_range]
  simp [zsmul_eq_mul]

omit [NumberField k] in
private theorem uniform_polynomial_bound (θ : 𝓞 k) {R : ℕ}
    (hR : ∀ c : 𝓞 k, (R : 𝓞 k) * c ∈ Algebra.adjoin ℤ {θ}) :
    ∃ L : ℕ, ∀ c : 𝓞 k, ∃ n : Fin (L + 1) → ℤ,
      (R : k) * c = ∑ l, (n l : k) * (θ : k) ^ (l : ℕ) := by
  refine ⟨_, fun c => adjoin_element_polynomial_rep θ ?_⟩
  have h := hR c
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h ⊢
  obtain ⟨p, hp⟩ := h
  refine ⟨p, ?_⟩
  have h' := congrArg (algebraMap (𝓞 k) k) hp
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_natCast] at h'
  rw [← h']
  exact Polynomial.aeval_algebraMap_apply k θ p

private theorem eval2_homogeneous_scaling_kahler_differential_scheme_theory {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) {G : MvPolynomial σ R} {e : ℕ} (hG : G.IsHomogeneous e) (c : S)
    (z : σ → S) : eval₂ f (fun i => c * z i) G = c ^ e * eval₂ f z G := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← hG.degree_eq_sum_deg_support hd]
  ring

private def even_index_embedding (M : ℕ) (i : Fin (M + 1)) : Fin (2 * M + 1 + 1) :=
  ⟨2 * i, by have := i.isLt; omega⟩

private def odd_index_embedding (M : ℕ) (i : Fin (M + 1)) : Fin (2 * M + 1 + 1) :=
  ⟨2 * i + 1, by have := i.isLt; omega⟩

private theorem interpolation_even_recovers_value {M : ℕ} (θ : 𝓞 k) {F : Type} [Field F] [Algebra k F]
    (y : Fin (M + 1) → F) (i : Fin (M + 1)) : interleave_theta_powers M θ y (even_index_embedding M i) = y i := by
  unfold interleave_theta_powers
  rw [show (even_index_embedding M i : ℕ) % 2 = 0 by simp only [even_index_embedding, Fin.val_mk]; omega, pow_zero,
    mul_one]
  congr 1
  exact Fin.ext (by simp only [even_index_embedding, Fin.val_mk]; omega)

private theorem interpolation_odd_recovers_scaled_value {M : ℕ} (θ : 𝓞 k) {F : Type} [Field F] [Algebra k F]
    (y : Fin (M + 1) → F) (i : Fin (M + 1)) :
    interleave_theta_powers M θ y (odd_index_embedding M i) = y i * algebraMap k F (θ : k) := by
  unfold interleave_theta_powers
  rw [show (odd_index_embedding M i : ℕ) % 2 = 1 by simp only [odd_index_embedding, Fin.val_mk]; omega, pow_one]
  congr 2
  exact Fin.ext (by simp only [odd_index_embedding, Fin.val_mk]; omega)

private noncomputable def lift_homogeneous_polynomial (M L : ℕ) (n : 𝓞 k → Fin (L + 1) → ℤ)
    (G : MvPolynomial (Fin (M + 1)) (𝓞 k)) (b : Fin (M + 1)) :
    MvPolynomial (Fin (2 * M + 1 + 1)) ℤ :=
  ∑ l : Fin (L + 1), X (odd_index_embedding M b) ^ (l : ℕ) * X (even_index_embedding M b) ^ (L - l) *
    rename (even_index_embedding M) (∑ α ∈ G.support, monomial α (n (G.coeff α) l))

omit [NumberField k] in
private theorem lift_preserves_homogeneity {M L e : ℕ} (n : 𝓞 k → Fin (L + 1) → ℤ)
    {G : MvPolynomial (Fin (M + 1)) (𝓞 k)} (hG : G.IsHomogeneous e) (b : Fin (M + 1)) :
    (lift_homogeneous_polynomial M L n G b).IsHomogeneous (e + L) := by
  refine IsHomogeneous.sum _ _ _ fun l _ => ?_
  have hl : (l : ℕ) + (L - l) + e = e + L := by have := l.is_le; omega
  rw [← hl]
  refine ((isHomogeneous_X_pow _ _).mul (isHomogeneous_X_pow _ _)).mul
    (IsHomogeneous.rename_isHomogeneous
      (IsHomogeneous.sum _ _ _ fun α hα => isHomogeneous_monomial _ ?_))
  exact (hG.degree_eq_sum_deg_support hα).symm

private theorem aeval_lift_identity {M L R : ℕ} {θ : 𝓞 k} {n : 𝓞 k → Fin (L + 1) → ℤ}
    (hn : ∀ c : 𝓞 k, (R : k) * c = ∑ l, (n c l : k) * (θ : k) ^ (l : ℕ))
    (G : MvPolynomial (Fin (M + 1)) (𝓞 k)) (b : Fin (M + 1)) {F : Type} [Field F]
    [Algebra k F] (y : Fin (M + 1) → F) :
    aeval (interleave_theta_powers M θ y) (lift_homogeneous_polynomial M L n G b) =
      R * y b ^ L * aeval y (G.map (algebraMap (𝓞 k) k)) := by
  have h_y_witness : interleave_theta_powers M θ y ∘ even_index_embedding M = y := funext (interpolation_even_recovers_value θ y)
  have key : ∀ c : 𝓞 k,
      ∑ l : Fin (L + 1), ((n c l : ℤ) : F) * algebraMap k F (θ : k) ^ (l : ℕ) =
        (R : F) * algebraMap k F (algebraMap (𝓞 k) k c) := by
    intro c
    have h := congrArg (algebraMap k F) (hn c)
    simp only [map_mul, map_natCast, map_sum, map_intCast, map_pow] at h
    exact h.symm
  have house_pow_le_pow_house : ∀ l : Fin (L + 1), (y b * algebraMap k F (θ : k)) ^ (l : ℕ) * y b ^ (L - l) =
      y b ^ L * algebraMap k F (θ : k) ^ (l : ℕ) := by
    intro l
    rw [mul_pow, show y b ^ L = y b ^ (l : ℕ) * y b ^ (L - l) from by
      rw [← pow_add, Nat.add_sub_cancel' l.is_le]]
    ring
  simp only [lift_homogeneous_polynomial, map_sum, map_mul, map_pow, aeval_X, aeval_rename, h_y_witness,
    aeval_monomial, interpolation_even_recovers_value, interpolation_odd_recovers_scaled_value, algebraMap_int_eq, eq_intCast,
    Finsupp.prod]
  rw [aeval_def, eval₂_map, eval₂_eq]
  simp_rw [house_pow_le_pow_house, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  calc ∑ l : Fin (L + 1), y b ^ L * algebraMap k F (θ : k) ^ (l : ℕ) *
        (((n (G.coeff α) l : ℤ) : F) * ∏ i ∈ α.support, y i ^ α i)
      = y b ^ L * (∏ i ∈ α.support, y i ^ α i) *
          ∑ l : Fin (L + 1),
            ((n (G.coeff α) l : ℤ) : F) * algebraMap k F (θ : k) ^ (l : ℕ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
    _ = _ := by
        rw [key]
        simp only [RingHom.coe_comp, Function.comp_apply]
        ring

variable {V : V_structure k} {D : V.X.IdealSheafData}

private def lift_property_def (d : V.pair_data_linear_recurrence_and_polynomial_bounds D) (R L : ℕ) : Prop :=
  ∀ (G : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) (e : ℕ),
    G.IsHomogeneous e → V.wit_jacobian_span_condition D G → ∀ b : Fin (V.M + 1),
    ∃ g : MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ, g.IsHomogeneous (e + L) ∧
      V.polynomial_local_integrality d.θ D g ∧
      ∀ (F : Type) [Field F] [Algebra k F] (y : Fin (V.M + 1) → F),
        aeval (interleave_theta_powers V.M d.θ y) g = R * y b ^ L * aeval y (G.map (algebraMap (𝓞 k) k))

private theorem lift_property_exists (d : V.pair_data_linear_recurrence_and_polynomial_bounds D) {R : ℕ}
    (hR : ∀ c : 𝓞 k, (R : 𝓞 k) * c ∈ Algebra.adjoin ℤ {d.θ}) : ∃ L, lift_property_def d R L := by
  obtain ⟨L, h_deg⟩ := uniform_polynomial_bound d.θ hR
  choose n hn using h_deg
  refine ⟨L, fun G e hG h_group b => ⟨lift_homogeneous_polynomial V.M L n G b,
    lift_preserves_homogeneity n hG b, ?_, fun F _ _ y => aeval_lift_identity hn G b y⟩⟩
  intro x hx j hxj
  obtain ⟨c, hc, h_s_c_ne_zero⟩ := h_group.2 x hx _ hxj
  let u : k := ((d.θ : k) ^ (j.val % 2))⁻¹
  have h_sum_elim_eq_2 : (fun i => V.evaluate_point d.θ i / V.evaluate_point d.θ j) = interleave_theta_powers V.M d.θ
      (fun i => algebraMap k V.K u *
        (V.coord i / V.coord ⟨j / 2, by have := j.isLt; omega⟩)) := by
    have h_siegel_exists : algebraMap k V.K (d.θ : k) ≠ 0 :=
      (map_ne_zero _).2 (by exact_mod_cast d.theta_ne_zero_2)
    funext i
    have h0 := V.elem_map_nonzero 0
    have h1 := V.elem_map_nonzero ⟨j / 2, by have := j.isLt; omega⟩
    have h2 := V.elem_map_nonzero ⟨i / 2, by have := i.isLt; omega⟩
    simp only [evaluate_point, interleave_theta_powers, u, map_inv₀, map_pow]
    field_simp
  have hmem : (R : V.K) * (algebraMap k V.K u *
      (V.coord b / V.coord ⟨j / 2, by have := j.isLt; omega⟩)) ^ L * algebraMap k V.K u ^ e ∈
      Algebra.adjoin k (Set.range fun i =>
        V.coord i / V.coord ⟨j / 2, by have := j.isLt; omega⟩) :=
    Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.natCast_mem _ R)
      (Subalgebra.pow_mem _ (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ u)
        (Algebra.subset_adjoin (Set.mem_range_self b))) _))
      (Subalgebra.pow_mem _ (Subalgebra.algebraMap_mem _ u) _)
  obtain ⟨s, hs⟩ := (V.formal_rationality_iff _ _).2 hmem x hxj
  refine ⟨s * c, Ideal.mul_mem_left _ s hc, ?_⟩
  rw [h_sum_elim_eq_2, aeval_lift_identity hn G b, aeval_def, eval₂_map,
    eval2_homogeneous_scaling_kahler_differential_scheme_theory _ hG, ← eval₂_map, ← aeval_def, ← h_s_c_ne_zero, map_mul, hs]
  ring

private theorem aeval_homogeneous_scaling_valuation_preservation_and_aeval_scaling {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] {p : MvPolynomial σ R} {n : ℕ} (hp : p.IsHomogeneous n) (t : S)
    (z : σ → S) : aeval (fun i => t * z i) p = t ^ n * aeval z p := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have total_coeff_degree : ∑ i ∈ m.support, m i = n := by
    by_contra h
    exact (mem_support_iff.mp hm) (hp.coeff_eq_zero h)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, total_coeff_degree]
  ring

private theorem le_of_mul_le_self {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {a x : Γ}
    (ha : a ≠ 0) (h : a * x ≤ a) : x ≤ 1 :=
  calc x = a⁻¹ * (a * x) := (inv_mul_cancel_left₀ ha x).symm
    _ ≤ a⁻¹ * a := mul_le_mul_right h _
    _ = 1 := inv_mul_cancel₀ ha

private theorem lt_of_mul_lt_self {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {a x : Γ}
    (h : a * x < a) : x < 1 :=
  lt_of_not_ge fun hx => h.not_ge (by simpa using mul_le_mul_right hx a)

private theorem valuation_aeval_bounded {F : Type} [Field F] [NumberField F] {σ : Type*}
    (v : HeightOneSpectrum (𝓞 F)) (p : MvPolynomial σ ℤ) {z : σ → F}
    (hz : ∀ i, v.valuation F (z i) ≤ 1) : v.valuation F (aeval z p) ≤ 1 := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h : aeval z (C a) = algebraMap (𝓞 F) F (a : 𝓞 F) := by simp
    rw [h]
    exact v.valuation_le_one _
  | add p q hp hq =>
    rw [map_add]
    exact Valuation.map_add_le _ hp hq
  | mul_X p i hp =>
    rw [map_mul, aeval_X, map_mul]
    exact mul_le_one' hp (hz i)

private theorem finite_nonunit_valuations_kahler_differential_scheme_theory {F : Type} [Field F] [NumberField F] {x : F}
    (hx : x ≠ 0) : {v : HeightOneSpectrum (𝓞 F) | v.valuation F x < 1}.Finite := by
  obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective (𝓞 F) x
  have ha : a ≠ 0 := by
    rintro rfl
    simp at hx
  have hs0 : algebraMap (𝓞 F) F s ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs
  have hI : Ideal.span {a} ≠ 0 := by
    rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
  refine (Ideal.finite_factors hI).subset fun v frame_derivative_formula => ?_
  simp only [Set.mem_ofPred_eq] at frame_derivative_formula ⊢
  rw [Ideal.dvd_span_singleton, ← v.valuation_lt_one_iff_mem (K := F)]
  have h : v.valuation F (algebraMap (𝓞 F) F a) =
      v.valuation F (algebraMap (𝓞 F) F a / algebraMap (𝓞 F) F s) *
        v.valuation F (algebraMap (𝓞 F) F s) := by
    rw [← map_mul, div_mul_cancel₀ _ hs0]
  rw [h]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (v.valuation_le_one s)) frame_derivative_formula

private theorem log_norm_bound_by_degree {F : Type} [Field F] [NumberField F] {n : ℕ} (hn : n ≠ 0)
    (s : Finset (HeightOneSpectrum (𝓞 F))) (hs : ∀ v ∈ s, (n : 𝓞 F) ∈ v.asIdeal) :
    ∑ v ∈ s, Real.log (Ideal.absNorm v.asIdeal) ≤ finrank ℚ F * Real.log n := by
  have hdvd : ∏ v ∈ s, v.asIdeal ∣ Ideal.span {(n : 𝓞 F)} :=
    Finset.prod_dvd_of_coprime (fun v _ w _ hvw => v.isCoprime_of_ne w hvw)
      fun v frame_derivative_formula => Ideal.dvd_span_singleton.mpr (hs v frame_derivative_formula)
  have hle : ∏ v ∈ s, Ideal.absNorm v.asIdeal ≤ n ^ finrank ℚ F := by
    have h := map_dvd Ideal.absNorm hdvd
    rw [map_prod, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at h
    exact Nat.le_of_dvd (pow_pos (Nat.pos_of_ne_zero hn) _) h
  have hpos : ∀ v ∈ s, (0 : ℝ) < Ideal.absNorm v.asIdeal := fun v _ => by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot)
  calc ∑ v ∈ s, Real.log (Ideal.absNorm v.asIdeal)
      = Real.log (∏ v ∈ s, (Ideal.absNorm v.asIdeal : ℝ)) :=
        (Real.log_prod fun v frame_derivative_formula => (hpos v frame_derivative_formula).ne').symm
    _ ≤ Real.log ((n : ℝ) ^ finrank ℚ F) :=
        Real.log_le_log (Finset.prod_pos hpos) (by exact_mod_cast hle)
    _ = finrank ℚ F * Real.log n := Real.log_pow _ _

private def valuation_dominance_condition_kahler_differential_scheme_theory (d : V.pair_data_linear_recurrence_and_polynomial_bounds D) {F : Type} [Field F] [NumberField F] [Algebra k F]
    (y : Fin (V.M + 1) → F) (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  ∀ j, ∃ b, v.valuation F (aeval (interleave_theta_powers V.M d.θ y) (d.g j)) <
    v.valuation F (interleave_theta_powers V.M d.θ y b) ^ d.deg j

private theorem main_bound_under_valuation_dominance (d : V.pair_data_linear_recurrence_and_polynomial_bounds D) {R L : ℕ} (hr_applied : lift_property_def d R L)
    {F : Type} [Field F] [NumberField F] [Algebra k F] {y : Fin (V.M + 1) → F} (hy : y ≠ 0)
    (v : HeightOneSpectrum (𝓞 F)) (hR : v.valuation F (R : F) = 1) (frame_derivative_formula : valuation_dominance_condition_kahler_differential_scheme_theory d y v) :
    V.valuation_polynomial_condition D y v := by
  obtain ⟨b, -, hb⟩ :=
    Finset.exists_max_image Finset.univ (fun i => v.valuation F (y i)) Finset.univ_nonempty
  have hb' : ∀ i, v.valuation F (y i) ≤ v.valuation F (y b) := fun i => hb i (Finset.mem_univ _)
  have hyb : y b ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    intro h0
    have h := hb' i
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at h
    exact hi h
  have h_valuation_eq_one_4 : v.valuation F (y b) ≠ 0 := (Valuation.ne_zero_iff _).mpr hyb
  have hθ : v.valuation F (algebraMap k F (d.θ : k)) ≤ 1 :=
    v.valuation_le_one (RingOfIntegers.mapRingHom (algebraMap k F) d.θ)
  have gram_schmidt_norm_bound : ∀ j, v.valuation F (interleave_theta_powers V.M d.θ y j) ≤ v.valuation F (y b) := by
    intro j
    simp only [interleave_theta_powers, map_mul, map_pow]
    calc _ ≤ v.valuation F (y b) * 1 := mul_le_mul' (hb' _) (pow_le_one' hθ _)
      _ = _ := mul_one _
  set z : Fin (V.M + 1) → F := fun i => y i / y b with hz
  have hzy : interleave_theta_powers V.M d.θ y = fun j => y b * interleave_theta_powers V.M d.θ z j := by
    funext j
    simp only [interleave_theta_powers, hz]
    field_simp
  have coeff_bound_3 : ∀ j, v.valuation F (interleave_theta_powers V.M d.θ z j) ≤ 1 := by
    intro j
    refine le_of_mul_le_self h_valuation_eq_one_4 ?_
    rw [← map_mul]
    have h := gram_schmidt_norm_bound j
    rw [hzy] at h
    exact h
  intro G hG
  obtain ⟨e, he⟩ := hG.1
  obtain ⟨g, hg, h_g_d_bound, hgy⟩ := hr_applied G e he hG b
  obtain ⟨A, hA⟩ := Ideal.mem_span_range_iff_exists_fun.mp (d.span g (e + L) hg h_g_d_bound)
  refine ⟨b, hyb, hb', ?_⟩
  have complex_sign_to_zmod2 : aeval (interleave_theta_powers V.M d.θ z) g = R * aeval z (G.map (algebraMap (𝓞 k) k)) := by
    have hzb : z b = 1 := div_self hyb
    rw [hgy F z, hzb, one_pow, mul_one]
  have h_j_bound_5 : v.valuation F (aeval (interleave_theta_powers V.M d.θ z) g) < 1 := by
    rw [← hA, map_sum]
    refine Valuation.map_sum_lt _ one_ne_zero fun j _ => ?_
    rw [map_mul, map_mul]
    have coeff_tsum_eq := valuation_aeval_bounded v (A j) coeff_bound_3
    have h_gj_eq_zero : v.valuation F (aeval (interleave_theta_powers V.M d.θ z) (d.g j)) < 1 := by
      obtain ⟨b', h_boolean_component⟩ := frame_derivative_formula j
      rw [hzy, aeval_homogeneous_scaling_valuation_preservation_and_aeval_scaling (d.homogeneous j), map_mul, map_pow] at h_boolean_component
      have house_pow_le_pow_house : v.valuation F (y b * interleave_theta_powers V.M d.θ z b') ^ d.deg j ≤
          v.valuation F (y b) ^ d.deg j := by
        refine pow_le_pow_left' ?_ _
        have h := gram_schmidt_norm_bound b'
        rw [hzy] at h
        exact h
      exact lt_of_mul_lt_self (lt_of_lt_of_le h_boolean_component house_pow_le_pow_house)
    calc _ ≤ 1 * v.valuation F (aeval (interleave_theta_powers V.M d.θ z) (d.g j)) := mul_le_mul_left coeff_tsum_eq _
      _ < 1 := by rwa [one_mul]
  rw [complex_sign_to_zmod2, map_mul, hR, one_mul] at h_j_bound_5
  exact h_j_bound_5

private theorem valuation_of_nat_coe_le_one {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) : v.valuation F (n : F) ≤ 1 := by
  simpa using v.valuation_le_one (n : 𝓞 F)

private theorem height_bound_with_log_R (d : V.pair_data_linear_recurrence_and_polynomial_bounds D) {R L : ℕ} (r_nonneg : 0 < R)
    (hr_applied : lift_property_def d R L) {F : Type} [Field F] [NumberField F] [Algebra k F]
    (y : Fin (V.M + 1) → F) (hH : ∃ (H : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) (e : ℕ),
      H.IsHomogeneous e ∧ V.wit_jacobian_span_condition D H ∧ aeval y (H.map (algebraMap (𝓞 k) k)) ≠ 0)
    (hy : y ≠ 0) :
    (finrank ℚ k : ℝ) * d.to_pair.height_from_valuations (interleave_theta_powers V.M d.θ y) ≤
      V.normalized_height_sum D y + finrank ℚ k * Real.log R := by
  classical
  obtain ⟨G, e, const_fn_bound, h_cast_nonneg_2, h_g_exists_2⟩ := hH
  set f : HeightOneSpectrum (𝓞 F) → ℝ := fun v => Real.log (Ideal.absNorm v.asIdeal)
  set multiplicative_submultiplicative := {v : HeightOneSpectrum (𝓞 F) | valuation_dominance_condition_kahler_differential_scheme_theory d y v}
  set sort_tag := {v : HeightOneSpectrum (𝓞 F) | V.valuation_polynomial_condition D y v}
  set index_type_sum_product := {v : HeightOneSpectrum (𝓞 F) | (R : 𝓞 F) ∈ v.asIdeal}
  have h_finite_7 : index_type_sum_product.Finite := by
    have hI : Ideal.span {(R : 𝓞 F)} ≠ 0 := by
      rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
      exact_mod_cast r_nonneg.ne'
    exact (Ideal.finite_factors hI).subset fun v frame_derivative_formula => Ideal.dvd_span_singleton.mpr frame_derivative_formula
  have sort_tag_finite : sort_tag.Finite := by
    have hsub : sort_tag ⊆ ⋃ b ∈ {b | y b ≠ 0}, {v : HeightOneSpectrum (𝓞 F) |
        v.valuation F (aeval (fun i => y i / y b) (G.map (algebraMap (𝓞 k) k))) < 1} := by
      intro v frame_derivative_formula
      obtain ⟨b, hb, -, hlt⟩ := frame_derivative_formula G h_cast_nonneg_2
      exact Set.mem_biUnion (x := b) hb hlt
    refine Set.Finite.subset (Set.Finite.biUnion (Set.toFinite _) fun b hb => ?_) hsub
    refine finite_nonunit_valuations_kahler_differential_scheme_theory fun h0 => h_g_exists_2 ?_
    have hb' : y b ≠ 0 := hb
    have h := aeval_homogeneous_scaling_valuation_preservation_and_aeval_scaling (const_fn_bound.map (algebraMap (𝓞 k) k)) (y b)
      (fun i => y i / y b)
    have h_sum_elim_eq_2 : (fun i => y b * (y i / y b)) = y := funext fun i => by field_simp
    rw [h_sum_elim_eq_2] at h
    rw [h, h0, mul_zero]
  have hsub : multiplicative_submultiplicative ⊆ sort_tag ∪ index_type_sum_product := fun v frame_derivative_formula => by
    by_cases h : (R : 𝓞 F) ∈ v.asIdeal
    · exact Or.inr h
    · refine Or.inl (main_bound_under_valuation_dominance d hr_applied hy v ?_ frame_derivative_formula)
      refine le_antisymm (valuation_of_nat_coe_le_one v _) (not_lt.mp fun hlt => h ?_)
      rw [← v.valuation_lt_one_iff_mem (K := F)]
      simpa using hlt
  have finite_submult : multiplicative_submultiplicative.Finite := (sort_tag_finite.union h_finite_7).subset hsub
  have h_lift_preserves_pair : d.to_pair.height_from_valuations (interleave_theta_powers V.M d.θ y) =
      (∑ v ∈ finite_submult.toFinset, f v) / finrank ℚ F := by
    rw [← finsum_mem_eq_finite_toFinset_sum f finite_submult]
    rfl
  have h_factorization_11 : V.normalized_height_sum D y = (∑ v ∈ sort_tag_finite.toFinset, f v) / finrank k F := by
    rw [← finsum_mem_eq_finite_toFinset_sum f sort_tag_finite]
    rfl
  have hnn : ∀ v, 0 ≤ f v := fun v => Real.log_natCast_nonneg _
  have hsum : ∑ v ∈ finite_submult.toFinset, f v ≤
      ∑ v ∈ sort_tag_finite.toFinset, f v + finrank ℚ F * Real.log R := by
    have h1 : ∑ v ∈ finite_submult.toFinset, f v ≤ ∑ v ∈ sort_tag_finite.toFinset ∪ h_finite_7.toFinset, f v := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun v frame_derivative_formula => ?_) fun v _ _ => hnn v
      rw [Finset.mem_union, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
      exact hsub ((Set.Finite.mem_toFinset finite_submult).mp frame_derivative_formula)
    have h2 := Finset.sum_union_inter (s₁ := sort_tag_finite.toFinset) (s₂ := h_finite_7.toFinset) (f := f)
    have h3 : 0 ≤ ∑ v ∈ sort_tag_finite.toFinset ∩ h_finite_7.toFinset, f v :=
      Finset.sum_nonneg fun v _ => hnn v
    have h4 : ∑ v ∈ h_finite_7.toFinset, f v ≤ finrank ℚ F * Real.log R :=
      log_norm_bound_by_degree r_nonneg.ne' _ fun v frame_derivative_formula => (Set.Finite.mem_toFinset h_finite_7).mp frame_derivative_formula
    linarith
  rw [h_lift_preserves_pair, h_factorization_11]
  have h_norm_ne_zero : (finrank ℚ F : ℝ) = finrank ℚ k * finrank k F := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ k F).symm
  have hk : (0 : ℝ) < finrank ℚ k := by exact_mod_cast Module.finrank_pos
  have hF : (0 : ℝ) < finrank k F := by exact_mod_cast Module.finrank_pos
  rw [h_norm_ne_zero] at hsum ⊢
  rw [mul_div_assoc', mul_div_mul_left _ _ hk.ne', div_add' _ _ _ hF.ne',
    div_le_div_iff_of_pos_right hF]
  nlinarith

private lemma evaluation_vector_decomposition {F : Type} [Field F] [Algebra k F]
    (M : ℕ) (θ : 𝓞 k) (y : Fin (M + 1) → F) :
    interleave_theta_powers M θ y =
      (fun a : Fin (M + 1) × Fin 2 ↦
          y a.1 * (fun e : Fin 2 ↦ algebraMap k F (θ : k) ^ e.val) a.2) ∘
        fun j : Fin (2 * M + 1 + 1) ↦
          ((⟨j / 2, by have := j.isLt; omega⟩ : Fin (M + 1)), (⟨j % 2, by omega⟩ : Fin 2)) :=
  rfl

private lemma power_vector_nonzero {F : Type} [Field F] (t : F) :
    (fun e : Fin 2 ↦ t ^ e.val) ≠ 0 := fun h ↦ by
  simpa using congrFun h 0

private lemma log_height_of_power_vector {F : Type} [Field F] [AdmissibleAbsValues F] (t : F) :
    logHeight (fun e : Fin 2 ↦ t ^ e.val) = logHeight₁ t := by
  rw [logHeight₁_eq_logHeight, logHeight_swap]
  congr 1
  funext e
  fin_cases e <;> simp

omit [NumberField k] in
private lemma finite_place_bound_on_algebra_map {F : Type} [Field F]
    [NumberField F] [Algebra k F] (x : 𝓞 k) (w : FinitePlace F) :
    w (algebraMap k F (x : k)) ≤ 1 := by
  have h := FinitePlace.norm_le_one F (FinitePlace.maximalIdeal w) (algebraMap (𝓞 k) (𝓞 F) x)
  rwa [FinitePlace.norm_embedding_eq] at h

private lemma log_height_bound_via_infinite_places {F : Type} [Field F]
    [NumberField F] [Algebra k F] (x : 𝓞 k) :
    logHeight₁ (algebraMap k F (x : k)) ≤
      finrank ℚ F * ∑ v : InfinitePlace k, Real.posLog (v (x : k)) := by
  rw [NumberField.logHeight₁_eq]
  have hfin : ∑ᶠ w : FinitePlace F, Real.posLog (w (algebraMap k F (x : k))) = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun w ↦ (Real.posLog_eq_zero_iff _).2 ?_
    rw [abs_of_nonneg (apply_nonneg _ _)]
    exact finite_place_bound_on_algebra_map x w
  rw [hfin, add_zero]
  have h_nonzero_conductor : (finrank ℚ F : ℝ) = ∑ w : InfinitePlace F, (w.mult : ℝ) := by
    exact_mod_cast (InfinitePlace.sum_mult_eq (K := F)).symm
  rw [h_nonzero_conductor, Finset.sum_mul]
  refine Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [← InfinitePlace.comap_apply w (algebraMap k F)]
  exact Finset.single_le_sum (f := fun v : InfinitePlace k ↦ Real.posLog (v (x : k)))
    (fun _ _ ↦ Real.posLog_nonneg) (Finset.mem_univ _)

private lemma finite_sum_le_log_height_one (x : k) :
    ∑ v : InfinitePlace k, Real.posLog (v x) ≤ logHeight₁ x := by
  rw [NumberField.logHeight₁_eq]
  have hfin : 0 ≤ ∑ᶠ w : FinitePlace k, Real.posLog (w x) :=
    finsum_nonneg fun _ ↦ Real.posLog_nonneg
  have hinf : ∑ v : InfinitePlace k, Real.posLog (v x) ≤
      ∑ v : InfinitePlace k, (v.mult : ℝ) * Real.posLog (v x) :=
    Finset.sum_le_sum fun v _ ↦ le_mul_of_one_le_left Real.posLog_nonneg InfinitePlace.one_le_mult
  linarith

private theorem log_height_evaluation_bound_kahler_differential_scheme_theory (θ : 𝓞 k) {F : Type} [Field F] [NumberField F]
    [Algebra k F] (M : ℕ) (y : Fin (M + 1) → F) (hy : y ≠ 0) :
    logHeight (interleave_theta_powers M θ y) ≤ logHeight y +
      (finrank ℚ k * ∑ v : InfinitePlace k, Real.posLog (v (θ : k))) * finrank k F := by
  calc logHeight (interleave_theta_powers M θ y)
      ≤ logHeight fun a : Fin (M + 1) × Fin 2 ↦
          y a.1 * (fun e : Fin 2 ↦ algebraMap k F (θ : k) ^ e.val) a.2 := by
        rw [evaluation_vector_decomposition]
        exact logHeight_comp_le _ _
    _ = logHeight y + logHeight₁ (algebraMap k F (θ : k)) := by
        rw [logHeight_fun_mul_eq hy (power_vector_nonzero _), log_height_of_power_vector]
    _ ≤ logHeight y + finrank ℚ F * ∑ v : InfinitePlace k, Real.posLog (v (θ : k)) :=
        add_le_add le_rfl (log_height_bound_via_infinite_places θ)
    _ = _ := by
        rw [← Module.finrank_mul_finrank ℚ k F, Nat.cast_mul]
        ring

theorem main_result_kahler_differential_scheme_theory_3 : lift_preserves_property_two_kahler_differential_scheme_theory := by
  intro G G' hGG' hgen g k _ _ V D d h_extra_60 F _ _ _ y hH hy
  obtain ⟨total_coeff_degree, -, h_approx_bound_16, R, r_nonneg, h_eventually_bound_2, -, h_aux_result_6⟩ := hgen g k d.θ d.theta_ne_zero_2 d.adjoin_theta_eq_top h_extra_60
  have hC : ((g * G g : ℕ) : ℝ) ≤ G' g := by exact_mod_cast lift_mul_le_2 hGG' g
  have h_deriv_degree_le : (finrank ℚ k : ℝ) ≤ g := by exact_mod_cast total_coeff_degree
  have hg0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  push_cast at hC
  obtain ⟨L, hr_applied⟩ := lift_property_exists d h_aux_result_6
  constructor
  · have h1 := height_bound_with_log_R d r_nonneg hr_applied y hH hy
    have nonvanishing_log_representation : Real.log R ≤ G g :=
      (Real.log_le_self (Nat.cast_nonneg _)).trans (by exact_mod_cast h_eventually_bound_2)
    have h_log_nonneg_18 : 0 ≤ Real.log R := Real.log_natCast_nonneg R
    have h2 : (finrank ℚ k : ℝ) * Real.log R ≤ g * G g :=
      mul_le_mul h_deriv_degree_le nonvanishing_log_representation h_log_nonneg_18 (Nat.cast_nonneg _)
    linarith
  · have h1 := log_height_evaluation_bound_kahler_differential_scheme_theory d.θ V.M y hy
    have hs0 : 0 ≤ ∑ v : InfinitePlace k, Real.posLog (v (d.θ : k)) :=
      Finset.sum_nonneg fun _ _ ↦ Real.posLog_nonneg
    have hs : ∑ v : InfinitePlace k, Real.posLog (v (d.θ : k)) ≤ G g :=
      (finite_sum_le_log_height_one _).trans h_approx_bound_16
    have h2 : (finrank ℚ k : ℝ) * ∑ v : InfinitePlace k, Real.posLog (v (d.θ : k)) ≤ G' g :=
      (mul_le_mul h_deriv_degree_le hs hs0 (Nat.cast_nonneg _)).trans hC
    have hF : (0 : ℝ) ≤ finrank k F := Nat.cast_nonneg _
    nlinarith

end bounded_height_framework.V.extended_scheme_height_properties
