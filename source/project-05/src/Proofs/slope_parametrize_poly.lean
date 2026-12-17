module
public import Proofs.orbit_prime_divisors

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4

open MvPolynomial rigid_pair exact_period_orbit_growth

section subalgebra_extension_existence
variable {F K : Type} [Field F] [Field K] [Algebra F K]

private def parametrize_poly_valuation_height_bounds_5 (G : MvPolynomial (Fin 2) F) (u v : Fin 2 → K) : Polynomial K :=
  aeval (fun e => Polynomial.C (u e) + Polynomial.X * Polynomial.C (v e)) G

private theorem parametrize_poly_eval (G : MvPolynomial (Fin 2) F) (u v : Fin 2 → K) (t : K) :
    (parametrize_poly_valuation_height_bounds_5 G u v).eval t = aeval (u + t • v) G := by
  have h := congrArg (fun φ => φ G) (MvPolynomial.comp_aeval
    (fun e => Polynomial.C (u e) + Polynomial.X * Polynomial.C (v e))
    ((Polynomial.aeval t).restrictScalars F))
  have hf : (fun e => (Polynomial.aeval t).restrictScalars F
      (Polynomial.C (u e) + Polynomial.X * Polynomial.C (v e))) = u + t • v := by
    funext e
    change Polynomial.aeval t _ = _
    rw [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_C,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply,
      RingHom.id_apply, mul_comm]
  simp only [AlgHom.coe_comp, Function.comp_apply] at h
  rw [hf] at h
  rw [parametrize_poly_valuation_height_bounds_5, ← Polynomial.coe_aeval_eq_eval, ← h]
  rfl

private theorem homogeneous_degree_bound_valuation_height_bounds_5 {G : MvPolynomial (Fin 2) F} {n : ℕ}
    (hG : G.IsHomogeneous n) (u v : Fin 2 → K) :
    (parametrize_poly_valuation_height_bounds_5 G u v).natDegree ≤ n ∧ (parametrize_poly_valuation_height_bounds_5 G u v).coeff n = aeval v G := by
  have hl : ∀ e, (Polynomial.C (u e) + Polynomial.X * Polynomial.C (v e)).natDegree ≤ 1 := by
    intro e; compute_degree
  have hc : ∀ e, (Polynomial.C (u e) + Polynomial.X * Polynomial.C (v e)).coeff 1 = v e := by
    intro e; simp
  have key : ∀ m ∈ G.support, (aeval (fun e => Polynomial.C (u e) + Polynomial.X *
      Polynomial.C (v e)) (monomial m (G.coeff m))).natDegree ≤ n ∧
      (aeval (fun e => Polynomial.C (u e) + Polynomial.X * Polynomial.C (v e))
        (monomial m (G.coeff m))).coeff n = aeval v (monomial m (G.coeff m)) := by
    intro m hm
    have hn := hG.degree_eq_sum_deg_support hm
    rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simpa using hi),
      Fin.sum_univ_two] at hn
    simp only [MvPolynomial.aeval_monomial, Finsupp.prod_pow, Fin.prod_univ_two,
      Polynomial.algebraMap_apply]
    have hp0 := Polynomial.natDegree_pow_le_of_le (m 0) (hl 0)
    have hp1 := Polynomial.natDegree_pow_le_of_le (m 1) (hl 1)
    refine ⟨?_, ?_⟩
    · rw [hn]
      refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_mul_le.trans ?_)
      simpa using Nat.add_le_add hp0 hp1
    · rw [hn, Polynomial.coeff_C_mul, Polynomial.coeff_mul_add_eq_of_natDegree_le
        (by simpa using hp0) (by simpa using hp1)]
      have e0 := Polynomial.coeff_pow_of_natDegree_le (m := m 0) (hl 0)
      have e1 := Polynomial.coeff_pow_of_natDegree_le (m := m 1) (hl 1)
      simp only [mul_one, hc] at e0 e1
      rw [e0, e1]
  have hsum : parametrize_poly_valuation_height_bounds_5 G u v = ∑ m ∈ G.support, aeval (fun e => Polynomial.C (u e) +
      Polynomial.X * Polynomial.C (v e)) (monomial m (G.coeff m)) := by
    rw [parametrize_poly_valuation_height_bounds_5]
    conv_lhs => rw [G.as_sum]
    rw [map_sum]
  refine ⟨?_, ?_⟩
  · rw [hsum]
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => (key m hm).1
  · rw [hsum, Polynomial.finsetSum_coeff]
    conv_rhs => rw [G.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun m hm => (key m hm).2

end subalgebra_extension_existence

section Points
variable {K : Type} [Field K]

open Classical in
private def slope_or_none (x : Fin 2 → K) : Option K := if x 1 = 0 then none else some (x 0 / x 1)

private def representative_vector : Option K → Fin 2 → K
  | none => ![1, 0]
  | some t => ![t, 1]

private theorem representative_nonzero (p : Option K) : representative_vector p ≠ 0 := by
  intro h
  cases p
  · simpa [representative_vector] using congrFun h 0
  · simpa [representative_vector] using congrFun h 1

private theorem slope_rep_roundtrip (p : Option K) : slope_or_none (representative_vector p) = p := by
  cases p <;> simp [slope_or_none, representative_vector]

private theorem slope_scale_invariant {c : K} (hc : c ≠ 0) (x : Fin 2 → K) :
    slope_or_none (c • x) = slope_or_none x := by
  by_cases h : x 1 = 0 <;> simp [slope_or_none, h, hc, mul_div_mul_left]

private theorem nonzero_decomposition_valuation_height_bounds_5 {x : Fin 2 → K} (hx : x ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ x = c • representative_vector (slope_or_none x) := by
  by_cases h1 : x 1 = 0
  · have h0 : x 0 ≠ 0 := fun h0 => hx (funext fun e => by fin_cases e <;> assumption)
    refine ⟨x 0, h0, funext fun e => ?_⟩
    fin_cases e <;> simp [slope_or_none, representative_vector, h1]
  · refine ⟨x 1, h1, funext fun e => ?_⟩
    fin_cases e
    · simp [slope_or_none, representative_vector, h1, mul_div_cancel₀ _ h1]
    · simp [slope_or_none, representative_vector, h1]

private theorem zero_iff_eq (p q : Option K) :
    cross_product_2d_valuation_height_bounds_5 (representative_vector p) (representative_vector q) = 0 ↔ p = q := by
  cases p <;> cases q <;> simp [cross_product_2d_valuation_height_bounds_5, representative_vector, sub_eq_zero]

private theorem slope_eq_iff_zero {x y : Fin 2 → K} (hx : x ≠ 0) (hy : y ≠ 0) :
    slope_or_none x = slope_or_none y ↔ cross_product_2d_valuation_height_bounds_5 x y = 0 := by
  obtain ⟨a, ha, hxa⟩ := nonzero_decomposition_valuation_height_bounds_5 hx
  obtain ⟨b, hb, hyb⟩ := nonzero_decomposition_valuation_height_bounds_5 hy
  have : cross_product_2d_valuation_height_bounds_5 x y = a * b * cross_product_2d_valuation_height_bounds_5 (representative_vector (slope_or_none x))
      (representative_vector (slope_or_none y)) := by
    conv_lhs => rw [hxa, hyb]
    simp only [cross_product_2d_valuation_height_bounds_5, Pi.smul_apply, smul_eq_mul]
    ring
  rw [this, mul_eq_zero, mul_eq_zero, zero_iff_eq]
  simp [ha, hb]

private theorem slope_some_iff {x : Fin 2 → K} (hx : x ≠ 0) (b : K) :
    slope_or_none x = some b ↔ x 0 = b * x 1 := by
  have h := slope_eq_iff_zero hx (representative_nonzero (some b))
  rw [slope_rep_roundtrip] at h
  rw [h, cross_product_2d_valuation_height_bounds_5, sub_eq_zero]
  simp [representative_vector, mul_comm]

end Points

namespace rigid_pair
variable {F : Type} [Field F] {d : ℕ} (f : rigid_pair F d)

private theorem nonzero_resultant_iteration {x : Fin 2 → AlgebraicClosure F} (hx : x ≠ 0) : f.aeval_at_point x ≠ 0 :=
  fun h => hx (f.coeff_norm_nullstellensatz x fun e => congrFun h e)

private theorem homogeneity_resultant_iteration (c : AlgebraicClosure F) (x : Fin 2 → AlgebraicClosure F) :
    f.aeval_at_point (c • x) = c ^ d • f.aeval_at_point x := by
  funext e
  exact height_bound_framework.aeval_homogeneous_scaling_valuation_subring_evaluation_bounds (f.homogeneous e) c x

private def spec_map_alg_hom (p : Option (AlgebraicClosure F)) : Option (AlgebraicClosure F) :=
  slope_or_none (f.aeval_at_point (representative_vector p))

private theorem step_map_commutes_with_projection {x : Fin 2 → AlgebraicClosure F} (hx : x ≠ 0) :
    slope_or_none (f.aeval_at_point x) = f.spec_map_alg_hom (slope_or_none x) := by
  obtain ⟨c, hc, hxc⟩ := nonzero_decomposition_valuation_height_bounds_5 hx
  conv_lhs => rw [hxc, homogeneity_resultant_iteration, slope_scale_invariant (pow_ne_zero d hc)]
  rfl

private theorem step_map_iterate_commutes_with_projection {x : Fin 2 → AlgebraicClosure F} (hx : x ≠ 0) (i : ℕ) :
    slope_or_none (f.aeval_at_point^[i] x) = f.spec_map_alg_hom^[i] (slope_or_none x) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      f.step_map_commutes_with_projection (iterate_nonzero_valuation_height_bounds_5 f i hx), ih]

private theorem step_map_eq_iff_bilinear_zero {x : Fin 2 → AlgebraicClosure F} (hx : x ≠ 0)
    (y : Option (AlgebraicClosure F)) :
    f.spec_map_alg_hom (slope_or_none x) = y ↔ cross_product_2d_valuation_height_bounds_5 (f.aeval_at_point x) (representative_vector y) = 0 := by
  rw [← f.step_map_commutes_with_projection hx, ← slope_eq_iff_zero (f.nonzero_resultant_iteration hx)
    (representative_nonzero y), slope_rep_roundtrip]

private def resultant_linear_poly (w u v : Fin 2 → AlgebraicClosure F) : Polynomial (AlgebraicClosure F) :=
  Polynomial.C (w 1) * parametrize_poly_valuation_height_bounds_5 (f.form 0) u v - Polynomial.C (w 0) * parametrize_poly_valuation_height_bounds_5 (f.form 1) u v

private theorem aux_poly_eval_eq_bilinear (w u v : Fin 2 → AlgebraicClosure F) (t : AlgebraicClosure F) :
    (f.resultant_linear_poly w u v).eval t = cross_product_2d_valuation_height_bounds_5 (f.aeval_at_point (u + t • v)) w := by
  simp only [resultant_linear_poly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    parametrize_poly_eval, cross_product_2d_valuation_height_bounds_5, aeval_at_point]
  ring

private theorem leading_coeff_formula (w u v : Fin 2 → AlgebraicClosure F) (k : ℕ) :
    (f.resultant_linear_poly w u v).coeff k =
      w 1 * (parametrize_poly_valuation_height_bounds_5 (f.form 0) u v).coeff k - w 0 * (parametrize_poly_valuation_height_bounds_5 (f.form 1) u v).coeff k := by
  simp [resultant_linear_poly]

private theorem aux_poly_nat_degree_eq_d {w u v : Fin 2 → AlgebraicClosure F}
    (h : cross_product_2d_valuation_height_bounds_5 (f.aeval_at_point v) w ≠ 0) : (f.resultant_linear_poly w u v).natDegree = d := by
  have h0 := homogeneous_degree_bound_valuation_height_bounds_5 (f.homogeneous 0) u v
  have h1 := homogeneous_degree_bound_valuation_height_bounds_5 (f.homogeneous 1) u v
  refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero ?_)
  · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans h0.1
    · exact (Polynomial.natDegree_C_mul_le _ _).trans h1.1
  · rw [leading_coeff_formula, h0.2, h1.2]
    convert h using 1
    simp only [cross_product_2d_valuation_height_bounds_5, aeval_at_point]
    ring

private theorem step_map_surjective_resultant_iteration (hd : d ≠ 0) : Function.Surjective f.spec_map_alg_hom := by
  intro y
  have hw := representative_nonzero y
  have hn := representative_nonzero (none : Option (AlgebraicClosure F))
  by_cases h : cross_product_2d_valuation_height_bounds_5 (f.aeval_at_point (representative_vector none)) (representative_vector y) = 0
  · refine ⟨none, ?_⟩
    rw [← slope_rep_roundtrip (none : Option (AlgebraicClosure F))]
    exact (f.step_map_eq_iff_bilinear_zero hn y).2 h
  · have total_coeff_degree := f.aux_poly_nat_degree_eq_d (u := representative_vector (some 0)) h
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root
      (f.resultant_linear_poly (representative_vector y) (representative_vector (some 0)) (representative_vector none)) (by
        intro h0
        exact hd (total_coeff_degree.symm.trans (Polynomial.natDegree_eq_of_degree_eq_some h0)))
    refine ⟨some t, ?_⟩
    have boolean_component_weight : representative_vector (some 0) + t • representative_vector none = representative_vector (some t) := by
      funext e; fin_cases e <;> simp [representative_vector]
    rw [Polynomial.IsRoot, aux_poly_eval_eq_bilinear, boolean_component_weight] at ht
    rw [← slope_rep_roundtrip (some t)]
    exact (f.step_map_eq_iff_bilinear_zero (representative_nonzero _) y).2 ht

end rigid_pair

namespace rigid_pair
variable {F : Type} [Field F] {d : ℕ} (f : rigid_pair F d)

private theorem unique_root_factorization {K : Type} [Field K] [IsAlgClosed K] {q : Polynomial K} {r : K}
    (h : ∀ t, q.eval t = 0 → t = r) :
    q = Polynomial.C q.leadingCoeff * (Polynomial.X - Polynomial.C r) ^ q.natDegree := by
  by_cases hq : q = 0
  · simp [hq]
  have hroots : q.roots = Multiset.replicate q.natDegree r := by
    rw [Multiset.eq_replicate]
    exact ⟨IsAlgClosed.card_roots_eq_natDegree, fun b hb => h b ((Polynomial.mem_roots hq).1 hb)⟩
  conv_lhs => rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (p := q)
    IsAlgClosed.card_roots_eq_natDegree, hroots]
  simp [Multiset.map_replicate, Multiset.prod_replicate]

private theorem no_three_distinct_periodic_points [CharZero F] (hd : 2 ≤ d)
    {y₁ y₂ y₃ : Option (AlgebraicClosure F)} (h₁ : phi_injective_at f.spec_map_alg_hom y₁)
    (h₂ : phi_injective_at f.spec_map_alg_hom y₂) (h₃ : phi_injective_at f.spec_map_alg_hom y₃)
    (h12 : y₁ ≠ y₂) (h13 : y₁ ≠ y₃) (h23 : y₂ ≠ y₃) : False := by
  have : CharZero (AlgebraicClosure F) :=
    charZero_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective
  obtain ⟨x₁, hx₁⟩ := f.step_map_surjective_resultant_iteration (by omega) y₁
  obtain ⟨x₂, hx₂⟩ := f.step_map_surjective_resultant_iteration (by omega) y₂
  set u := representative_vector x₁
  set v := representative_vector x₂
  have huv : cross_product_2d_valuation_height_bounds_5 u v ≠ 0 := by
    rw [Ne, zero_iff_eq]
    rintro rfl
    exact h12 (hx₁.symm.trans hx₂)
  have det_bound_divisibility : ∀ t s : AlgebraicClosure F,
      cross_product_2d_valuation_height_bounds_5 (u + t • v) (u + s • v) = (s - t) * cross_product_2d_valuation_height_bounds_5 u v :=
    fun t s => by simp only [cross_product_2d_valuation_height_bounds_5, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have has_deriv_at_smul_single : ∀ t : AlgebraicClosure F, u + t • v ≠ 0 := by
    intro t h
    apply huv
    have := det_bound_divisibility t (t + 1)
    rw [h] at this
    simpa [cross_product_2d_valuation_height_bounds_5] using this.symm
  have bounded_integral_power_and_root : ∀ (y : Option (AlgebraicClosure F)) (t : AlgebraicClosure F),
      (f.resultant_linear_poly (representative_vector y) u v).eval t = 0 ↔ f.spec_map_alg_hom (slope_or_none (u + t • v)) = y := by
    intro y t
    rw [aux_poly_eval_eq_bilinear, f.step_map_eq_iff_bilinear_zero (has_deriv_at_smul_single t)]
  have house_one_le_one_house_function_and_theta_polynomials : ∀ y, phi_injective_at f.spec_map_alg_hom y → ∀ t s : AlgebraicClosure F,
      (f.resultant_linear_poly (representative_vector y) u v).eval t = 0 → (f.resultant_linear_poly (representative_vector y) u v).eval s = 0 →
        s = t := by
    intro y hy t s ht hs
    have := (slope_eq_iff_zero (has_deriv_at_smul_single t) (has_deriv_at_smul_single s)).1
      (hy _ _ ((bounded_integral_power_and_root y t).1 ht) ((bounded_integral_power_and_root y s).1 hs))
    rw [det_bound_divisibility] at this
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right huv)
  have hlead : ∀ y, f.spec_map_alg_hom x₂ ≠ y → cross_product_2d_valuation_height_bounds_5 (f.aeval_at_point v) (representative_vector y) ≠ 0 := by
    intro y hy h
    apply hy
    rw [← slope_rep_roundtrip x₂]
    exact (f.step_map_eq_iff_bilinear_zero (representative_nonzero x₂) y).2 h
  have hu : ∀ y, (f.resultant_linear_poly (representative_vector y) u v).eval 0 = 0 ↔ f.spec_map_alg_hom x₁ = y := by
    intro y
    rw [bounded_integral_power_and_root, zero_smul, add_zero, slope_rep_roundtrip]
  have c₁ : (f.resultant_linear_poly (representative_vector y₁) u v).coeff 1 = 0 := by
    have hq := unique_root_factorization (fun t ht => house_one_le_one_house_function_and_theta_polynomials y₁ h₁ 0 t ((hu y₁).2 hx₁) ht)
    rw [f.aux_poly_nat_degree_eq_d (hlead y₁ (hx₂.trans_ne (Ne.symm h12))), map_zero, sub_zero] at hq
    rw [hq, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp [show (1 : ℕ) ≠ d by omega]
  have c₂ : (f.resultant_linear_poly (representative_vector y₂) u v).coeff 1 = 0 := by
    by_contra hc
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root (f.resultant_linear_poly (representative_vector y₂) u v) fun h0 => hc (by
      rw [Polynomial.eq_C_of_degree_eq_zero h0, Polynomial.coeff_C]; simp)
    have h2 := h₂ _ _ ((bounded_integral_power_and_root y₂ t).1 ht) hx₂
    rw [← slope_rep_roundtrip x₂, slope_eq_iff_zero (has_deriv_at_smul_single t) (representative_nonzero x₂)] at h2
    apply huv
    rw [← h2]
    simp only [cross_product_2d_valuation_height_bounds_5, Pi.add_apply, Pi.smul_apply, smul_eq_mul, u, v]
    ring
  have h_specialization_deg_eq := f.aux_poly_nat_degree_eq_d (u := u) (hlead y₃ (hx₂.trans_ne h23))
  have hq3_2 : f.resultant_linear_poly (representative_vector y₃) u v ≠ 0 := fun h => by
    simp [h] at h_specialization_deg_eq; omega
  obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_root (f.resultant_linear_poly (representative_vector y₃) u v) fun h0 => by
    exact (by omega : d ≠ 0) (h_specialization_deg_eq.symm.trans (Polynomial.natDegree_eq_of_degree_eq_some h0))
  have g_nonzero_tau : τ ≠ 0 := by
    rintro rfl
    exact h13 (hx₁.symm.trans ((hu y₃).1 hτ))
  have c₃ : (f.resultant_linear_poly (representative_vector y₃) u v).coeff 1 =
      (f.resultant_linear_poly (representative_vector y₃) u v).leadingCoeff * ((-τ) ^ (d - 1) * d) := by
    have hq := unique_root_factorization (fun t ht => house_one_le_one_house_function_and_theta_polynomials y₃ h₃ τ t hτ ht)
    rw [h_specialization_deg_eq, sub_eq_add_neg, ← map_neg] at hq
    conv_lhs => rw [hq]
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow, Nat.choose_one_right]
  have c₃' : (f.resultant_linear_poly (representative_vector y₃) u v).coeff 1 ≠ 0 := by
    rw [c₃]
    refine mul_ne_zero (Polynomial.leadingCoeff_ne_zero.2 hq3_2)
      (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 g_nonzero_tau)) (Nat.cast_ne_zero.2 (by omega)))
  have hrel :
      cross_product_2d_valuation_height_bounds_5 (representative_vector y₂) (representative_vector y₃) * (f.resultant_linear_poly (representative_vector y₁) u v).coeff 1 +
      cross_product_2d_valuation_height_bounds_5 (representative_vector y₃) (representative_vector y₁) * (f.resultant_linear_poly (representative_vector y₂) u v).coeff 1 +
      cross_product_2d_valuation_height_bounds_5 (representative_vector y₁) (representative_vector y₂) * (f.resultant_linear_poly (representative_vector y₃) u v).coeff 1 =
        0 := by
    simp only [leading_coeff_formula, cross_product_2d_valuation_height_bounds_5]
    ring
  rw [c₁, c₂, mul_zero, mul_zero, zero_add, zero_add] at hrel
  exact mul_ne_zero (by rw [Ne, zero_iff_eq]; exact h12) c₃' hrel

end rigid_pair

namespace rigid_pair
variable {F : Type} [Field F] {d : ℕ} (f : rigid_pair F d)

private theorem aeval_zero_iff_iterate_hits (β : F) (s : ℕ) (t : AlgebraicClosure F) :
    Polynomial.aeval t (specialized_aeval (f.difference_polynomial_resultant_iteration β s)) = 0 ↔
      f.spec_map_alg_hom^[s] (some t) = some (algebraMap F _ β) := by
  have boolean_component_weight : representative_vector (some t) ≠ 0 := representative_nonzero _
  rw [aeval_dehomogenize, ← slope_rep_roundtrip (some t), ← f.step_map_iterate_commutes_with_projection boolean_component_weight,
    slope_some_iff (iterate_nonzero_valuation_height_bounds_5 f s boolean_component_weight), ← aeval_iterate_eq f]
  simp [difference_polynomial_resultant_iteration, representative_vector, sub_eq_zero]

end rigid_pair

private theorem distinct_minpoly_coprime {F K : Type} [Field F] [Field K] [Algebra F K] {t t' : K}
    (ht : IsIntegral F t) (ht' : IsIntegral F t') (h : minpoly F t ≠ minpoly F t') :
    IsCoprime (minpoly F t) (minpoly F t') :=
  (Irreducible.coprime_iff_not_dvd (minpoly.irreducible ht)).2 fun hd =>
    h (Polynomial.eq_of_monic_of_associated (minpoly.monic ht) (minpoly.monic ht')
      ((minpoly.irreducible ht).associated_of_dvd (minpoly.irreducible ht') hd))

namespace algebraic_height_bounds

theorem surjective_dynamics_implies_polynomial_factor_bound : main_implication_4 := by
  intro h_snd_eq_zero F _ _ d f β hd h_integrable_5
  classical
  have weight_lower_bound : ∃ γ, f.spec_map_alg_hom^[2] γ = some (algebraMap F _ β) ∧
      γ ≠ some (algebraMap F _ β) := by
    obtain ⟨γ, h_diag_bound, hγ, kernel_nonzero⟩ := h_integrable_5
    refine ⟨slope_or_none γ, ?_, ?_⟩
    · rw [← f.step_map_iterate_commutes_with_projection h_diag_bound,
        slope_some_iff (iterate_nonzero_valuation_height_bounds_5 f 2 h_diag_bound)]
      exact hγ
    · rwa [Ne, slope_some_iff h_diag_bound]
  obtain ⟨i, hi, S, hS, hcard⟩ := h_snd_eq_zero _ f.spec_map_alg_hom _ (f.step_map_surjective_resultant_iteration (by omega))
    (fun _ _ _ => f.no_three_distinct_periodic_points hd) weight_lower_bound 6
  set T := S.preimage some (Option.some_injective _).injOn
  have hT : ∀ t ∈ T, exact_period_orbit f.spec_map_alg_hom (some (algebraMap F _ β)) i (some t) :=
    fun t ht => hS _ (Finset.mem_preimage.1 ht)
  have hTcard : 5 ≤ T.card := by
    have hsub : S ⊆ insert none (T.image some) := by
      intro p hp
      cases p with
      | none => simp
      | some t => simp [T, hp]
    have := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    rw [Finset.card_image_of_injective _ (Option.some_injective _)] at this
    omega
  have hint : ∀ t : AlgebraicClosure F, IsIntegral F t := fun t => Algebra.IsIntegral.isIntegral t
  have bounded_integral_power_and_root : ∀ t ∈ T, Polynomial.aeval t (specialized_aeval (f.difference_polynomial_resultant_iteration β i)) = 0 :=
    fun t ht => (f.aeval_zero_iff_iterate_hits β i t).2 (hT t ht).1
  have hmonic : ∀ q ∈ T.image (minpoly F), q.Monic := by
    intro q hq
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hq
    exact minpoly.monic (hint t)
  have hcop : (↑(T.image (minpoly F)) : Set (Polynomial F)).Pairwise
      (Function.onFun IsCoprime id) := by
    intro q hq q' hq' kernel_nonzero
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨t', -, rfl⟩ := Finset.mem_image.1 hq'
    exact distinct_minpoly_coprime (hint t) (hint t') kernel_nonzero
  have hg : (∏ q ∈ T.image (minpoly F), q).Monic := Polynomial.monic_prod_of_monic _ _ hmonic
  refine ⟨i, by omega, ∏ q ∈ T.image (minpoly F), q, ?_, hg, ?_, ?_, ?_⟩
  · refine hTcard.trans ?_
    have hsub : T ⊆ (Polynomial.map (algebraMap F (AlgebraicClosure F))
        (∏ q ∈ T.image (minpoly F), q)).roots.toFinset := by
      intro t ht
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (hg.map _).ne_zero, Polynomial.IsRoot,
        Polynomial.eval_map_algebraMap, map_prod]
      exact Finset.prod_eq_zero (Finset.mem_image_of_mem _ ht) (minpoly.aeval F t)
    refine (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans ?_)
    exact (Polynomial.card_roots' _).trans (Polynomial.natDegree_map _).le
  · refine Polynomial.separable_prod' (fun q hq q' hq' kernel_nonzero => hcop hq hq' kernel_nonzero) fun q hq => ?_
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hq
    exact (minpoly.irreducible (hint t)).separable
  · refine Finset.prod_dvd_of_coprime hcop fun q hq => ?_
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hq
    exact minpoly.dvd F t (bounded_integral_power_and_root t ht)
  · intro s hs
    refine IsCoprime.prod_left fun q hq => ?_
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hq
    refine (Irreducible.coprime_iff_not_dvd (minpoly.irreducible (hint t))).2 fun hdvd => ?_
    exact (hT t ht).2.1 s hs ((f.aeval_zero_iff_iterate_hits β s t).1
      (Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdvd (minpoly.aeval F t)))

end algebraic_height_bounds

end valuation_height_bounds_4
