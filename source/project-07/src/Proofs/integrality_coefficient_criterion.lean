module
public import Proofs.iterated_derivation_integrality
import Proofs.valuation_height_properties

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler.height_iterate_bounds
open NumberField Module Polynomial IntermediateField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds valuation_height_bounds_4.matrix_filtration_data

section Algebra
variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem linear_independence_of_powers_height_iterate_bounds {P : F[X][X]} {t y : K} (hM : entropy_axioms_full P t y) (b : ℕ → F[X])
    (h : ∑ j ∈ Finset.range P.natDegree, aeval t (b j) * y ^ j = 0) :
    ∀ j < P.natDegree, b j = 0 := by
  classical
  have h_intro_25 : t ∈ F⟮t⟯ := IntermediateField.mem_adjoin_simple_self F t
  let h_convex_comb_2 : F⟮t⟯ := ⟨t, h_intro_25⟩
  have hfin : FiniteDimensional F⟮t⟯ K :=
    Module.finite_of_finrank_pos (hM.natDegree_eq ▸ hM.natDegree_pos)
  have h_decomp_2 : IsIntegral F⟮t⟯ y := IsIntegral.of_finite F⟮t⟯ y
  have htop : F⟮t⟯⟮y⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective F
    rw [IntermediateField.adjoin_simple_adjoin_simple, IntermediateField.restrictScalars_top]
    exact hM.adjoin_eq
  have total_coeff_degree : (minpoly F⟮t⟯ y).natDegree = P.natDegree := by
    rw [← IntermediateField.adjoin.finrank h_decomp_2, htop, IntermediateField.finrank_top',
      hM.natDegree_eq]
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ q : F[X], algebraMap F⟮t⟯ K (aeval h_convex_comb_2 q) = aeval t q := fun q => by
    rw [← aeval_algebraMap_apply]; rfl
  let p : F⟮t⟯[X] := ∑ j ∈ Finset.range P.natDegree, C (aeval h_convex_comb_2 (b j)) * X ^ j
  have hcoeff : ∀ m, p.coeff m = if m < P.natDegree then aeval h_convex_comb_2 (b m) else 0 := by
    intro m
    simp only [p, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    simp [Finset.mem_range]
  have hp : aeval y p = 0 := by
    simp only [p, map_sum, map_mul, aeval_C, map_pow, aeval_X, homogeneous_form_eval_diophantine_approximation_main_2]
    exact h
  have hp0 : p = 0 := by
    by_contra kernel_nonzero
    have h1 := minpoly.degree_le_of_ne_zero F⟮t⟯ y kernel_nonzero hp
    have h2 : p.degree < P.natDegree := by
      rw [Polynomial.degree_lt_iff_coeff_zero]
      intro m hm
      rw [hcoeff]
      split_ifs with hlt
      · omega
      · rfl
    rw [degree_eq_natDegree (minpoly.ne_zero h_decomp_2), total_coeff_degree] at h1
    exact absurd (h1.trans_lt h2) (lt_irrefl _)
  intro j hj
  have hc : p.coeff j = 0 := by rw [hp0, coeff_zero]
  rw [hcoeff] at hc
  simp only [hj, ite_true] at hc
  have h0 : aeval t (b j) = 0 := by rw [← homogeneous_form_eval_diophantine_approximation_main_2, hc, map_zero]
  exact (transcendental_iff_injective.mp hM.transcendental) (by rw [h0, map_zero])

lemma reflect_polynomial_eval_identity (s : K) (hs : s ≠ 0) (f : F[X]) (N : ℕ) (hf : f.natDegree ≤ N) :
    aeval s⁻¹ f * s ^ N = aeval s (reflect N f) := by
  let _ : Invertible s⁻¹ := invertibleOfNonzero (inv_ne_zero hs)
  have h := eval₂_reflect_mul_pow (algebraMap F K) s⁻¹ N f hf
  rw [invOf_eq_inv, inv_inv] at h
  rw [aeval_def, aeval_def, ← h, mul_assoc, ← mul_pow, inv_mul_cancel₀ hs, one_pow, mul_one]

lemma adjoin_inverse_denominator_clearing {t : K} (ht : t ≠ 0) {z : K} (hz : z ∈ Algebra.adjoin F {t}) :
    ∃ D, ∀ D', D ≤ D' → z * t⁻¹ ^ D' ∈ Algebra.adjoin F {t⁻¹} := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hz
  obtain ⟨a, rfl⟩ := hz
  refine ⟨a.natDegree, fun D' hD' => ?_⟩
  have h := reflect_polynomial_eval_identity t⁻¹ (inv_ne_zero ht) a D' hD'
  rw [inv_inv] at h
  have h' : (aeval t).toRingHom a * t⁻¹ ^ D' = aeval t⁻¹ (reflect D' a) := h
  rw [h']
  exact aeval_mem_adjoin_singleton F t⁻¹

lemma eval_at_inverse_is_integral (t : K) (c : F[X]) :
    IsIntegral (Algebra.adjoin F {t⁻¹}) (aeval t⁻¹ c) := by
  have : IsIntegral (Algebra.adjoin F {t⁻¹})
      (algebraMap (Algebra.adjoin F {t⁻¹}) K ⟨aeval t⁻¹ c, aeval_mem_adjoin_singleton F t⁻¹⟩) :=
    isIntegral_algebraMap
  simpa using this

lemma integral_transfer_to_inverse_adjoin {t x : K} (ht : t ≠ 0)
    (hx : IsIntegral (Algebra.adjoin F {t}) x) :
    ∃ N, IsIntegral (Algebra.adjoin F {t⁻¹}) (t⁻¹ ^ N * x) := by
  obtain ⟨p, pm_intertwining, hp⟩ := hx
  set p' : K[X] := p.map (algebraMap (Algebra.adjoin F {t}) K) with hp'
  have hcoeff : ∀ i, ∃ D, ∀ D', D ≤ D' → p'.coeff i * t⁻¹ ^ D' ∈ Algebra.adjoin F {t⁻¹} :=
    fun i => adjoin_inverse_denominator_clearing ht (by rw [hp', coeff_map]; exact (p.coeff i).2)
  choose D hD using hcoeff
  set N := (Finset.range (p.natDegree + 1)).sup D
  refine ⟨N, ?_⟩
  have monic_poly : p'.Monic := pm_intertwining.map _
  have hnd : p'.natDegree = p.natDegree := pm_intertwining.natDegree_map _
  set Q := p'.scaleRoots (t⁻¹ ^ N)
  have h_witness_exists : Q.Monic := (monic_scaleRoots_iff _).2 monic_poly
  have h_log_height_nonneg : Q.eval (t⁻¹ ^ N * x) = 0 := by
    have h := scaleRoots_eval₂_mul (p := p') (RingHom.id K) x (t⁻¹ ^ N)
    have hx0 : p'.eval x = 0 := by rw [hp', eval_map]; exact hp
    simp only [RingHom.id_apply, eval₂_id] at h
    rw [h, hx0, mul_zero]
  have hl : Q ∈ lifts (algebraMap (Algebra.adjoin F {t⁻¹}) K) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    rw [coeff_scaleRoots, hnd]
    rcases lt_trichotomy i p.natDegree with hi | hi | hi
    · have hmem : p'.coeff i * t⁻¹ ^ (N * (p.natDegree - i)) ∈ Algebra.adjoin F {t⁻¹} := by
        refine hD i _ ?_
        have h1 : D i ≤ N := Finset.le_sup (Finset.mem_range.2 (by omega))
        have h2 : N ≤ N * (p.natDegree - i) := Nat.le_mul_of_pos_right _ (by omega)
        omega
      rw [← pow_mul]
      exact ⟨⟨_, hmem⟩, rfl⟩
    · subst hi
      rw [← hnd, monic_poly.coeff_natDegree, Nat.sub_self, pow_zero, mul_one]
      exact ⟨1, map_one _⟩
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
      exact ⟨0, map_zero _⟩
  obtain ⟨q, h_lifts_degree, -, hqm⟩ := lifts_and_degree_eq_and_monic hl h_witness_exists
  refine ⟨q, hqm, ?_⟩
  rw [← eval_map, h_lifts_degree, h_log_height_nonneg]

lemma integrality_from_two_conditions {t z : K} (q : F[X]) (hq : q.eval 0 ≠ 0) (N : ℕ)
    (h1 : IsIntegral (Algebra.adjoin F {t⁻¹}) (aeval t⁻¹ q * z))
    (h2 : IsIntegral (Algebra.adjoin F {t⁻¹}) (t⁻¹ ^ N * z)) :
    IsIntegral (Algebra.adjoin F {t⁻¹}) z := by
  have hX : IsCoprime (X : F[X]) q :=
    (irreducible_X.coprime_iff_not_dvd).2 (by rwa [X_dvd_iff, coeff_zero_eq_eval_zero])
  obtain ⟨a, b, hab⟩ := hX.pow_left (m := N)
  have key : z = aeval t⁻¹ a * (t⁻¹ ^ N * z) + aeval t⁻¹ b * (aeval t⁻¹ q * z) := by
    have := congrArg (aeval t⁻¹) hab
    simp only [map_add, map_mul, map_pow, aeval_X, map_one] at this
    linear_combination (-z) * this
  rw [key]
  exact ((eval_at_inverse_is_integral t a).mul h2).add ((eval_at_inverse_is_integral t b).mul h1)

theorem integrality_coefficient_criterion {P : F[X][X]} {t y : K} (hM : entropy_axioms_full P t y) (e d : ℕ)
    (hw : IsIntegral (Algebra.adjoin F {t⁻¹}) (y / t ^ e))
    (hinf : ∀ x : K, IsIntegral (Algebra.adjoin F {t⁻¹}) x → ∃ (q : F[X]) (c : ℕ → F[X]),
      q.eval 0 ≠ 0 ∧
      aeval t⁻¹ q * x = ∑ j ∈ Finset.range P.natDegree, aeval t⁻¹ (c j) * (y / t ^ e) ^ j)
    (B : F[X]) (hB : B ≠ 0) (M : ℕ → F[X]) (x : K) (hx : IsIntegral (Algebra.adjoin F {t}) x)
    (h_extra_32 : aeval t B * x = ∑ j ∈ Finset.range P.natDegree, aeval t (M j) * y ^ j) :
    IsIntegral (Algebra.adjoin F {t⁻¹}) (x / t ^ d) ↔
      ∀ j < P.natDegree, ∀ m, d + B.natDegree < m + e * j → (M j).coeff m = 0 := by
  have ht : t ≠ 0 := fun h => hM.transcendental (h ▸ isAlgebraic_zero)
  set n := P.natDegree with hn
  constructor
  · intro hz j hj m hm
    obtain ⟨q, c, zero_character_bounded_denominator, hqc⟩ := hinf _ hz
    by_contra kernel_nonzero
    set phi_psi_lie_bracket := q.natDegree
    set L := (Finset.range n).sup fun j => (c j).natDegree
    have supported_by_k : ∀ j ∈ Finset.range n, (c j).natDegree ≤ L := fun j hj =>
      Finset.le_sup (f := fun j => (c j).natDegree) hj
    have fiber_product_construction : ∀ j < n, reflect phi_psi_lie_bracket q * X ^ (L + e * n) * M j =
        B * X ^ (d + e * (n - j) + phi_psi_lie_bracket) * reflect L (c j) := by
      have hsum : ∑ j ∈ Finset.range n, aeval t (reflect phi_psi_lie_bracket q * X ^ (L + e * n) * M j -
          B * X ^ (d + e * (n - j) + phi_psi_lie_bracket) * reflect L (c j)) * y ^ j = 0 := by
        have log_height_bound_2 : ∀ j ∈ Finset.range n, aeval t (reflect phi_psi_lie_bracket q * X ^ (L + e * n) * M j -
            B * X ^ (d + e * (n - j) + phi_psi_lie_bracket) * reflect L (c j)) * y ^ j =
            aeval t⁻¹ q * t ^ (phi_psi_lie_bracket + L + e * n) * (aeval t (M j) * y ^ j) -
              aeval t B * t ^ (d + phi_psi_lie_bracket + L + e * n) * (aeval t⁻¹ (c j) * (y / t ^ e) ^ j) := by
          intro j hj
          obtain ⟨k, hk⟩ : ∃ k, n = j + k := ⟨n - j, by have := Finset.mem_range.1 hj; omega⟩
          have hnk : n - j = k := by omega
          simp only [map_sub, map_mul, map_pow, aeval_X]
          rw [← reflect_polynomial_eval_identity t ht q phi_psi_lie_bracket le_rfl,
            ← reflect_polynomial_eval_identity t ht (c j) L (supported_by_k j hj), hnk, hk, div_pow, ← pow_mul]
          field_simp
          ring
        rw [Finset.sum_congr rfl log_height_bound_2, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← h_extra_32, ← hqc]
        field_simp
        ring
      have := linear_independence_of_powers_height_iterate_bounds hM _ hsum
      intro j hj
      exact sub_eq_zero.mp (this j hj)
    have h := fiber_product_construction j hj
    have hQ : reflect phi_psi_lie_bracket q ≠ 0 ∧ phi_psi_lie_bracket ≤ (reflect phi_psi_lie_bracket q).natDegree := by
      have hc : (reflect phi_psi_lie_bracket q).coeff phi_psi_lie_bracket ≠ 0 := by
        rwa [coeff_reflect, revAt_le le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero]
      exact ⟨fun h0 => hc (by rw [h0, coeff_zero]), le_natDegree_of_ne_zero hc⟩
    have h_m_sq_bound : M j ≠ 0 := fun h0 => kernel_nonzero (by rw [h0, coeff_zero])
    have hml : m ≤ (M j).natDegree := le_natDegree_of_ne_zero kernel_nonzero
    have hlhs : (reflect phi_psi_lie_bracket q * X ^ (L + e * n) * M j).natDegree =
        (reflect phi_psi_lie_bracket q).natDegree + (L + e * n) + (M j).natDegree := by
      rw [natDegree_mul (mul_ne_zero hQ.1 (pow_ne_zero _ X_ne_zero)) h_m_sq_bound,
        natDegree_mul hQ.1 (pow_ne_zero _ X_ne_zero), natDegree_X_pow]
    have hrhs : (B * X ^ (d + e * (n - j) + phi_psi_lie_bracket) * reflect L (c j)).natDegree ≤
        B.natDegree + (d + e * (n - j) + phi_psi_lie_bracket) + L := by
      refine (natDegree_mul_le).trans (add_le_add ((natDegree_mul_le).trans
        (add_le_add le_rfl (natDegree_X_pow_le _))) ?_)
      exact (natDegree_reflect_le).trans (max_le le_rfl (supported_by_k j (Finset.mem_range.2 hj)))
    rw [h] at hlhs
    have lift_zeros_mod_nilpotent : e * n = e * (n - j) + e * j := by rw [← mul_add, Nat.sub_add_cancel hj.le]
    generalize e * n = a₁ at *
    generalize e * (n - j) = a₂ at *
    generalize e * j = a₃ at *
    omega
  · intro h_nilpotent_3
    set β := B.natDegree
    have total_coeff_degree : ∀ j < n, (M j).natDegree ≤ d + β - e * j := by
      intro j hj
      by_contra hlt
      rw [not_le] at hlt
      have h_m_sq_bound : M j ≠ 0 := by
        intro h0; rw [h0, natDegree_zero] at hlt; omega
      have := h_nilpotent_3 j hj (M j).natDegree (by omega)
      exact h_m_sq_bound (leadingCoeff_eq_zero.1 this)
    have coordinate_satisfies_H : aeval t⁻¹ (reverse B) * (x / t ^ d) = ∑ j ∈ Finset.range n,
        aeval t⁻¹ (reflect (d + β - e * j) (M j)) * (y / t ^ e) ^ j := by
      have h_degree_bound_20 : aeval t⁻¹ (reverse B) = aeval t B * t⁻¹ ^ β := by
        have := reflect_polynomial_eval_identity t⁻¹ (inv_ne_zero ht) B β le_rfl
        rw [inv_inv] at this
        rw [reverse, ← this]
      have log_height_bound_2 : ∀ j ∈ Finset.range n, aeval t⁻¹ (reflect (d + β - e * j) (M j)) *
          (y / t ^ e) ^ j = t⁻¹ ^ (β + d) * (aeval t (M j) * y ^ j) := by
        intro j hj
        have hj' := Finset.mem_range.1 hj
        by_cases hle : e * j ≤ d + β
        · have := reflect_polynomial_eval_identity t⁻¹ (inv_ne_zero ht) (M j) _ (total_coeff_degree j hj')
          rw [inv_inv] at this
          rw [← this, div_pow, ← pow_mul]
          obtain ⟨k, hk⟩ : ∃ k, d + β = e * j + k := ⟨d + β - e * j, by omega⟩
          have hk' : d + β - e * j = k := by omega
          rw [hk', show β + d = e * j + k by omega]
          simp only [inv_pow]
          field_simp
          ring
        · have omega1_relation : M j = 0 := by
            have h0 : (M j).natDegree = 0 := by have := total_coeff_degree j hj'; omega
            rw [eq_C_of_natDegree_eq_zero h0, h_nilpotent_3 j hj' 0 (by omega), map_zero]
          simp [omega1_relation]
      rw [Finset.sum_congr rfl log_height_bound_2, ← Finset.mul_sum, ← h_extra_32, h_degree_bound_20]
      simp only [inv_pow]
      field_simp
      ring
    have h1 : IsIntegral (Algebra.adjoin F {t⁻¹}) (aeval t⁻¹ (reverse B) * (x / t ^ d)) := by
      rw [coordinate_satisfies_H]
      exact IsIntegral.sum _ fun j _ => (eval_at_inverse_is_integral t _).mul (hw.pow j)
    obtain ⟨N, hN⟩ := integral_transfer_to_inverse_adjoin ht hx
    have h2 : IsIntegral (Algebra.adjoin F {t⁻¹}) (t⁻¹ ^ N * (x / t ^ d)) := by
      have := (eval_at_inverse_is_integral t (X ^ d : F[X])).mul hN
      convert this using 1
      simp only [map_pow, aeval_X, inv_pow]
      field_simp
    refine integrality_from_two_conditions (reverse B) ?_ N h1 h2
    rw [← coeff_zero_eq_eval_zero, coeff_zero_reverse]
    exact leadingCoeff_ne_zero.2 hB

theorem integral_shifted_element {P : F[X][X]} {t y : K} (hM : entropy_axioms_full P t y) (p_eq_maximal_ideal : P.Monic) :
    IsIntegral (Algebra.adjoin F {t}) y := by
  let φ : F[X] →+* Algebra.adjoin F {t} :=
    ((aeval t : F[X] →ₐ[F] K).codRestrict (Algebra.adjoin F {t})
      (fun p => by rw [Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨p, rfl⟩)).toRingHom
  refine ⟨P.map φ, p_eq_maximal_ideal.map φ, ?_⟩
  rw [eval₂_map]
  convert hM.root using 2
  exact RingHom.ext fun p => rfl

theorem eval₂_eq_sum {R : F[X][X]} {t y : K} {n : ℕ} (hn : 0 < n)
    (hR : ∀ j, n ≤ j → R.coeff j = 0) :
    R.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y =
      ∑ j : Fin n, aeval t (R.coeff j) * y ^ (j : ℕ) := by
  have hd : R.natDegree < n := by
    have : R.natDegree ≤ n - 1 := by
      rw [natDegree_le_iff_coeff_eq_zero]; intro j hj; apply hR; omega
    omega
  rw [eval₂_eq_sum_range' _ hd, ← Fin.sum_univ_eq_sum_range
    (fun j => (aeval t : F[X] →ₐ[F] K).toRingHom (R.coeff j) * y ^ j)]
  rfl

end Algebra

section approximation_condition_weighted_triple_approximation
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

theorem condition_monotone_in_parameters {t y f : K} {g g' : ℕ} {H H' : ℝ} (h : homogeneous_eval_membership_relation F t y g H f) (hg : g ≤ g')
    (hH : H ≤ H') : homogeneous_eval_membership_relation F t y g' H' f := by
  obtain ⟨A, B, hB, hA, h_l1_norm_height, h_remaining_5, h_m_bound, he⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, h_l1_norm_height.trans hg,
    fun i j => (h_remaining_5 i j).trans hH, fun j => (h_m_bound j).trans hH, he⟩

end approximation_condition_weighted_triple_approximation

theorem lt_iterate_self {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b < G b := by
  have h1 : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 b
  omega

theorem iterate_monotone_in_argument {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i j b b' : ℕ} (hij : i ≤ j)
    (hb : b ≤ b') : G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  have hmono : Monotone G^[i] := hG.1.iterate i
  have fiber_product_construction : ∀ x, x ≤ G^[k] x := by
    intro x
    clear hij
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (lt_iterate_self hG _).le
  calc G^[i] b ≤ G^[i] b' := hmono hb
    _ ≤ G^[i] (G^[k] b') := hmono (fiber_product_construction b')
    _ = G^[i + k] b' := (Function.iterate_add_apply G i k b').symm

theorem iterate_power_bound_height_iterate_bounds {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (i b m : ℕ) (hm : m ≤ G^[i] b) :
    m ^ m ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  calc m ^ m ≤ (m + 2) ^ m := Nat.pow_le_pow_left (by omega) _
    _ ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G m := hG.2 m
    _ ≤ G (G^[i] b) := hG.1 hm

theorem iterate_succ_pow_le_triple_iterate {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b k : ℕ) (hk : k ≤ 64) :
    (b + 1) ^ k ≤ G^[3] b := by
  have h4 : 4 ≤ G^[1] b := by
    simp only [Function.iterate_one]
    have h5 := hG.2 b
    have h4 : 4 ≤ (b + 2) ^ (b + 2) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) _
        _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hb2 : b + 2 ≤ G^[1] b := by
    simp only [Function.iterate_one]
    exact (Nat.le_self_pow (by omega) _).trans (hG.2 b)
  set m := G^[1] b with h_m_def
  have h2 : m ^ m ≤ G^[2] b := iterate_power_bound_height_iterate_bounds hG 1 b m le_rfl
  set N := G^[2] b with hN
  have h_n_ge_64 : 64 ≤ N := by
    have : 4 ^ 4 ≤ m ^ m :=
      (Nat.pow_le_pow_left h4 4).trans (Nat.pow_le_pow_right (by omega) h4)
    have : (4 : ℕ) ^ 4 = 256 := by norm_num
    omega
  have h_sc_reaches : b + 1 ≤ N := by
    have : m ≤ m ^ m := Nat.le_self_pow (by omega) _
    omega
  have h3 : N ^ N ≤ G^[3] b := iterate_power_bound_height_iterate_bounds hG 2 b N le_rfl
  calc (b + 1) ^ k ≤ N ^ k := Nat.pow_le_pow_left h_sc_reaches _
    _ ≤ N ^ N := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G^[3] b := h3

theorem six_iterate_lower_bounds {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {g d : ℕ} (hg : 1 ≤ g) :
    g * (d + (g * g + (g + 1) ^ 2) + 1) + g ≤ G^[6] (g + d) ∧
    d + g * g + 2 * (g * g + (g + 1) ^ 2) + 1 + g ≤ G^[6] (g + d) ∧
    (g * (d + (g * g + (g + 1) ^ 2) + 1) + g) *
      (4 * (g + 2) ^ 2 * (g + 2) ^ (4 * (g + 2) ^ 2) +
        (g * (d + (g * g + (g + 1) ^ 2) + 1) + g).factorial *
          ((g * (d + (g * g + (g + 1) ^ 2) + 1) + g) *
            (4 * (g + 2) ^ 2 * (g + 2) ^ (4 * (g + 2) ^ 2)) + 1) + 1) ≤ G^[6] (g + d) := by
  set b := g + d with hb
  set c := b + 1 with hc
  have norm_inv_two_complex_le_one : 2 ≤ c := by omega
  have alg_elem_in_bot_over_alg_closed : g ≤ c := by omega
  have hdc : d ≤ c := by omega
  have conjugation_char : g + 1 ≤ c := by omega
  have hg2 : g + 2 ≤ c + 1 := by omega
  have hc3 : 8 ≤ c ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ c ^ 3 := Nat.pow_le_pow_left norm_inv_two_complex_le_one 3
  have h_c_le_cube : c ≤ c ^ 3 := Nat.le_self_pow (by norm_num) c
  have h_binom_double_le_2 : c ^ 2 ≤ c ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_pow_le_iterate : c ^ 6 ≤ G^[3] b := iterate_succ_pow_le_triple_iterate hG b 6 (by norm_num)
  set frobenius_element := g * (d + (g * g + (g + 1) ^ 2) + 1) + g with h_sc_reaches
  have class_bound : frobenius_element ≤ c ^ 6 := by
    have h1 : frobenius_element ≤ c * (c + (c * c + c ^ 2) + 1) + c := by
      rw [h_sc_reaches]; gcongr
    have h2 : c * (c + (c * c + c ^ 2) + 1) + c ≤ 5 * c ^ 3 := by nlinarith
    calc frobenius_element ≤ 5 * c ^ 3 := h1.trans h2
      _ ≤ c ^ 3 * c ^ 3 := Nat.mul_le_mul_right _ (by omega)
      _ = c ^ 6 := by ring
  have hdc_2 : d + g * g + 2 * (g * g + (g + 1) ^ 2) + 1 + g ≤ c ^ 6 := by
    have h1 : d + g * g + 2 * (g * g + (g + 1) ^ 2) + 1 + g ≤
        c + c * c + 2 * (c * c + c ^ 2) + 1 + c := by gcongr
    have h2 : c + c * c + 2 * (c * c + c ^ 2) + 1 + c ≤ 8 * c ^ 2 := by nlinarith
    calc _ ≤ 8 * c ^ 2 := h1.trans h2
      _ ≤ c ^ 3 * c ^ 3 := Nat.mul_le_mul hc3 h_binom_double_le_2
      _ = c ^ 6 := by ring
  set m := 4 * (c + 1) ^ 2 + 4 with hm
  have unitary_inverse_product : m ≤ c ^ 6 := by
    have h1 : m ≤ 10 * c ^ 2 := by rw [hm]; nlinarith
    have h4 : 10 ≤ c ^ 4 := by
      calc 10 ≤ 2 ^ 4 := by norm_num
        _ ≤ c ^ 4 := Nat.pow_le_pow_left norm_inv_two_complex_le_one 4
    calc m ≤ 10 * c ^ 2 := h1
      _ ≤ c ^ 4 * c ^ 2 := Nat.mul_le_mul_right _ h4
      _ = c ^ 6 := by ring
  set bound_value_2 := 4 * (g + 2) ^ 2 * (g + 2) ^ (4 * (g + 2) ^ 2) with h_c0_nonneg_2
  have preservation : c + 1 ≤ m := by
    have := Nat.le_self_pow (n := 2) (by norm_num) (c + 1)
    rw [hm]; omega
  have h_w_le_m_pow_m : bound_value_2 ≤ m ^ m := by
    have h4 : 4 ≤ (c + 1) ^ 2 :=
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ (c + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h1 : bound_value_2 ≤ (c + 1) ^ 2 * (c + 1) ^ 2 * (c + 1) ^ (4 * (c + 1) ^ 2) := by
      rw [h_c0_nonneg_2]
      have ha : (g + 2) ^ 2 ≤ (c + 1) ^ 2 := Nat.pow_le_pow_left hg2 2
      have hb' : (g + 2) ^ (4 * (g + 2) ^ 2) ≤ (c + 1) ^ (4 * (c + 1) ^ 2) :=
        (Nat.pow_le_pow_left hg2 _).trans (Nat.pow_le_pow_right (by omega) (by gcongr))
      exact Nat.mul_le_mul (Nat.mul_le_mul h4 ha) hb'
    have h2 : (c + 1) ^ 2 * (c + 1) ^ 2 * (c + 1) ^ (4 * (c + 1) ^ 2) = (c + 1) ^ m := by
      rw [hm, ← pow_add, ← pow_add]
      congr 1
      ring
    rw [h2] at h1
    exact h1.trans (Nat.pow_le_pow_left preservation m)
  have hT : m ^ m ≤ G^[4] b := iterate_power_bound_height_iterate_bounds hG 3 b m (unitary_inverse_product.trans h_pow_le_iterate)
  set T := G^[4] b with ht_def
  have cumulative_implication : 4 ≤ T := by
    rw [ht_def, Function.iterate_succ_apply']
    have h5 := hG.2 (G^[3] b)
    have : 4 ≤ (G^[3] b + 2) ^ (G^[3] b + 2) :=
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ (G^[3] b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) _
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have h_le_t : bound_value_2 ≤ T := h_w_le_m_pow_m.trans hT
  have h_le_t_3 : frobenius_element ≤ T := (class_bound.trans h_pow_le_iterate).trans (iterate_monotone_in_argument hG (by norm_num) le_rfl)
  have hQ : T ^ T ≤ G^[5] b := iterate_power_bound_height_iterate_bounds hG 4 b T le_rfl
  set Q := T ^ T with q_zero_eq
  have a_mem_q : T ≤ Q := Nat.le_self_pow (by omega) T
  have q_ge_four : 4 ≤ Q := cumulative_implication.trans a_mem_q
  have hfac : frobenius_element.factorial ≤ Q :=
    (Nat.factorial_le_pow frobenius_element).trans ((Nat.pow_le_pow_left h_le_t_3 frobenius_element).trans
      (Nat.pow_le_pow_right (by omega) h_le_t_3))
  have h_linear_map_3 : frobenius_element * bound_value_2 + 1 ≤ Q := by
    have h1 : frobenius_element * bound_value_2 + 1 ≤ T * T + 1 := by gcongr
    have h3 : T ^ 3 ≤ Q := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : T * T + 1 ≤ T ^ 3 := by
      have a : T * T * 4 ≤ T * T * T := Nat.mul_le_mul_left _ cumulative_implication
      have b : 4 ≤ T * T := le_trans cumulative_implication (Nat.le_mul_of_pos_left T (by omega))
      rw [pow_succ, pow_two]
      generalize T * T * T = X at *
      generalize T * T = Y at *
      omega
    exact h1.trans (h2.trans h3)
  have H_product_rule : frobenius_element * (bound_value_2 + frobenius_element.factorial * (frobenius_element * bound_value_2 + 1) + 1) ≤ Q ^ Q := by
    have h1 : frobenius_element * (bound_value_2 + frobenius_element.factorial * (frobenius_element * bound_value_2 + 1) + 1) ≤ Q * (Q + Q * Q + 1) := by
      gcongr
      · exact h_le_t_3.trans a_mem_q
      · exact h_le_t.trans a_mem_q
    have h2 : Q * (Q + Q * Q + 1) ≤ Q ^ 4 := by
      have h3 : Q + Q * Q + 1 ≤ Q * Q * Q := by
        have a : Q * Q * 4 ≤ Q * Q * Q := Nat.mul_le_mul_left _ q_ge_four
        have b : Q * 4 ≤ Q * Q := Nat.mul_le_mul_left _ q_ge_four
        generalize Q * Q * Q = X at *
        generalize Q * Q = Y at *
        omega
      calc Q * (Q + Q * Q + 1) ≤ Q * (Q * Q * Q) := Nat.mul_le_mul_left _ h3
        _ = Q ^ 4 := by ring
    exact h1.trans (h2.trans (Nat.pow_le_pow_right (by omega) q_ge_four))
  have reduction_coordinate_height_dichotomy : Q ^ Q ≤ G^[6] b := iterate_power_bound_height_iterate_bounds hG 5 b Q hQ
  refine ⟨(class_bound.trans h_pow_le_iterate).trans (iterate_monotone_in_argument hG (by norm_num) le_rfl),
    (hdc_2.trans h_pow_le_iterate).trans (iterate_monotone_in_argument hG (by norm_num) le_rfl), H_product_rule.trans reduction_coordinate_height_dichotomy⟩



end valuation_height_bounds_4.heights_valuations_kahler.height_iterate_bounds
