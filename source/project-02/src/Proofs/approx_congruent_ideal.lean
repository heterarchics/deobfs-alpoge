import Proofs.minkowski_lattice_construction

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField MvPolynomial

private def witt_congruence_pair {R : Type} [CommRing R] (m : Ideal R) (d : ℕ) (x y : R) : Prop :=
  y ∈ m ^ d ∧ x - y ∈ m ^ (d + 1)

private theorem witt_congruence_pair.mul {R : Type} [CommRing R] {m : Ideal R} {d e : ℕ} {x y x' y' : R}
    (h : witt_congruence_pair m d x y) (h' : witt_congruence_pair m e x' y') : witt_congruence_pair m (d + e) (x * x') (y * y') := by
  refine ⟨by rw [pow_add]; exact Ideal.mul_mem_mul h.1 h'.1, ?_⟩
  have hx : x ∈ m ^ d := by
    have := Ideal.add_mem _ h.1 (Ideal.pow_le_pow_right (Nat.le_succ d) h.2)
    rwa [add_sub_cancel] at this
  have e1 : x * x' - y * y' = x * (x' - y') + (x - y) * y' := by ring
  rw [e1]
  refine Ideal.add_mem _ ?_ ?_
  · have := Ideal.mul_mem_mul hx h'.2
    rwa [← pow_add, show d + (e + 1) = d + e + 1 by omega] at this
  · have := Ideal.mul_mem_mul h.2 h'.1
    rwa [← pow_add, show d + 1 + e = d + e + 1 by omega] at this

private theorem witt_congruence_pair.multiset_nil {R : Type} [CommRing R] (m : Ideal R) : witt_congruence_pair m 0 (1 : R) 1 :=
  ⟨by simp, by simp⟩

private theorem witt_congruence_pair.pow {R : Type} [CommRing R] {m : Ideal R} {d : ℕ} {x y : R}
    (h : witt_congruence_pair m d x y) (k : ℕ) : witt_congruence_pair m (d * k) (x ^ k) (y ^ k) := by
  induction k with
  | zero => simpa using witt_congruence_pair.multiset_nil m
  | succ k ih => rw [Nat.mul_succ, pow_succ, pow_succ]; exact ih.mul h

private theorem witt_congruence_pair.finprod_2 {R ι : Type} [CommRing R] {m : Ideal R} (u : Finset ι) (d : ι → ℕ)
    (x y : ι → R) (h : ∀ i ∈ u, witt_congruence_pair m (d i) (x i) (y i)) :
    witt_congruence_pair m (∑ i ∈ u, d i) (∏ i ∈ u, x i) (∏ i ∈ u, y i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using witt_congruence_pair.multiset_nil m
  | insert a u ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a u)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem finsupp_degree_lt_two_classification {r : ℕ} (x : Fin r →₀ ℕ) (hx : x.degree < 2) :
    x = 0 ∨ ∃ k, x = Finsupp.single k 1 := by
  by_cases h0 : x = 0
  · exact Or.inl h0
  right
  obtain ⟨k, hk⟩ := Finsupp.ne_iff.1 h0
  refine ⟨k, ?_⟩
  have hkx : x k ≤ x.degree := Finsupp.le_degree k x
  have from_membership : x k = 1 := by simp at hk; omega
  ext j
  by_cases hj : j = k
  · subst hj; simp [from_membership]
  · rw [Finsupp.single_apply, ite_eq_right_iff.2 (fun h => absurd h.symm hj)]
    by_contra kernel_nonzero
    have : x j + x k ≤ x.degree := by
      rw [Finsupp.degree_eq_sum]
      have := Finset.add_le_sum (f := fun i => x i) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j) (Finset.mem_univ k) hj
      exact this
    omega

private theorem mv_poly_coeff_single_k_one_mul {r : ℕ} {R : Type} [CommRing R] (k : Fin r)
    (p q : MvPolynomial (Fin r) R) :
    (p * q).coeff (Finsupp.single k 1) =
      p.coeff 0 * q.coeff (Finsupp.single k 1) + p.coeff (Finsupp.single k 1) * q.coeff 0 := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single]
  simp [Finset.Nat.antidiagonal_succ]

private theorem ring_hom_commutes_with_aeval_adic_valuation_main_theorems {ι A B : Type} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B]
    (k : A →+* B) (v : ι → A)
    (P : MvPolynomial ι ℤ) : k (aeval v P) = aeval (k ∘ v) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

section Expansion
variable {F : Type} [Field F] [NumberField F] {r : ℕ} (s : Fin r → 𝓞 F)

private def lift_to_poly_with_linear_part : MvPolynomial (Fin r) ℤ →+* MvPolynomial (Fin r) F :=
  (aeval fun i => C ((s i : 𝓞 F) : F) + X i : MvPolynomial (Fin r) ℤ →ₐ[ℤ] _).toRingHom

private def eval_int_poly_at_elements : MvPolynomial (Fin r) ℤ →+* F :=
  (aeval fun i => ((s i : 𝓞 F) : F) : MvPolynomial (Fin r) ℤ →ₐ[ℤ] F).toRingHom

private def linear_part_of_lifted_poly (g : MvPolynomial (Fin r) ℤ) : MvPolynomial (Fin r) F :=
  ∑ k, C ((lift_to_poly_with_linear_part s g).coeff (Finsupp.single k 1)) * X k

omit [NumberField F] in
private theorem lifted_poly_eq_map_of_reduced (P : MvPolynomial (Fin r) ℤ) :
    lift_to_poly_with_linear_part s P = map (algebraMap (𝓞 F) F) (polynomial_evaluation_shift s P) := by
  rw [polynomial_evaluation_shift, ring_hom_commutes_with_aeval_adic_valuation_main_theorems (map (algebraMap (𝓞 F) F)) (fun i => C (s i) + X i) P]
  simp [lift_to_poly_with_linear_part, Function.comp_def]

omit [NumberField F] in
private theorem coeff_zero_of_map_eq_eval (P : MvPolynomial (Fin r) ℤ) :
    (lift_to_poly_with_linear_part s P).coeff 0 = eval_int_poly_at_elements s P := by
  rw [← constantCoeff_eq]
  simp only [lift_to_poly_with_linear_part, eval_int_poly_at_elements, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [show (constantCoeff : MvPolynomial (Fin r) F →+* F)
      (aeval (fun i => C ((s i : 𝓞 F) : F) + X i) P)
    = _ from ring_hom_commutes_with_aeval_adic_valuation_main_theorems _ _ P]
  simp [Function.comp_def]

private theorem mem_ideal_iff_eval_eq_zero (P : MvPolynomial (Fin r) ℤ) :
    P ∈ obstruction_set s ↔ eval_int_poly_at_elements s P = 0 := by
  rw [obstruction_set, RingHom.mem_ker]
  simp only [eval_int_poly_at_elements, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [show (aeval fun i => ((s i : 𝓞 F) : F)) P = algebraMap (𝓞 F) F (aeval s P) from
    (ring_hom_commutes_with_aeval_adic_valuation_main_theorems (algebraMap (𝓞 F) F) s P).symm]
  exact ⟨fun h => by rw [h, map_zero], fun h => IsFractionRing.injective (𝓞 F) F (by simpa using h)⟩

omit [NumberField F] in
private theorem map_in_ideal_power_from_divisibility {a : ℕ} {P : MvPolynomial (Fin r) ℤ}
    (hP : polynomial_truncation_agreement a (polynomial_evaluation_shift s P) 0) : lift_to_poly_with_linear_part s P ∈ idealOfVars (Fin r) F ^ a := by
  rw [mem_pow_idealOfVars_iff']
  intro x hx
  rw [lifted_poly_eq_map_of_reduced, coeff_map, hP x hx]
  simp

private theorem map_in_ideal_power_from_ideal_membership {k : ℕ} {P : MvPolynomial (Fin r) ℤ} (hP : P ∈ obstruction_set s ^ k) :
    lift_to_poly_with_linear_part s P ∈ idealOfVars (Fin r) F ^ k := by
  have hle : Ideal.map (lift_to_poly_with_linear_part s) (obstruction_set s) ≤ idealOfVars (Fin r) F := by
    rw [Ideal.map_le_iff_le_comap]
    intro Q hQ
    rw [Ideal.mem_comap, ← pow_one (idealOfVars (Fin r) F), mem_pow_idealOfVars_iff']
    intro x hx
    have hx0 : x = 0 := by simpa [Finsupp.degree_eq_zero_iff] using Nat.lt_one_iff.1 hx
    rw [hx0, coeff_zero_of_map_eq_eval, ← mem_ideal_iff_eval_eq_zero]
    exact hQ
  have := Ideal.mem_map_of_mem (lift_to_poly_with_linear_part s) hP
  rw [Ideal.map_pow] at this
  exact Ideal.pow_right_mono hle k this

private theorem approximation_property_for_ideal_elements {g : MvPolynomial (Fin r) ℤ} (hg : g ∈ obstruction_set s) :
    witt_congruence_pair (idealOfVars (Fin r) F) 1 (lift_to_poly_with_linear_part s g) (linear_part_of_lifted_poly s g) := by
  classical
  constructor
  · rw [pow_one]
    exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)
  · rw [mem_pow_idealOfVars_iff']
    intro x hx
    rcases finsupp_degree_lt_two_classification x hx with rfl | ⟨k, rfl⟩
    · rw [coeff_sub, coeff_zero_of_map_eq_eval, (mem_ideal_iff_eval_eq_zero s g).1 hg]
      simp [linear_part_of_lifted_poly, coeff_C_mul, coeff_X]
    · simp [linear_part_of_lifted_poly, coeff_C_mul, coeff_X, Finsupp.single_left_inj]

omit [NumberField F] in
private theorem approximation_property_for_constants (c : MvPolynomial (Fin r) ℤ) :
    witt_congruence_pair (idealOfVars (Fin r) F) 0 (lift_to_poly_with_linear_part s c) (C (eval_int_poly_at_elements s c)) := by
  refine ⟨by simp, ?_⟩
  rw [zero_add, mem_pow_idealOfVars_iff']
  intro x hx
  have hx0 : x = 0 := by simpa [Finsupp.degree_eq_zero_iff] using Nat.lt_one_iff.1 hx
  rw [hx0, coeff_sub, coeff_zero_of_map_eq_eval, coeff_zero_C, sub_self]


private theorem matrix_inverse_extension {δ : 𝓞 F} (hδ : δ ≠ 0)
    (hdiff : ∀ i, ∃ P, polynomial_truncation_agreement 2 (polynomial_evaluation_shift s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))))
    {f : Fin r → MvPolynomial (Fin r) ℤ} (hf : ∀ i, f i ∈ obstruction_set s)
    {t : MvPolynomial (Fin r) ℤ} (ht : t ∉ obstruction_set s)
    (htf : ∀ P ∈ obstruction_set s, t * P ∈ Ideal.span (Set.range f)) :
    ∃ σ : MvPolynomial (Fin r) F →ₐ[F] MvPolynomial (Fin r) F,
      (∀ i, σ (X i) ∈ idealOfVars (Fin r) F) ∧ ∀ j, σ (linear_part_of_lifted_poly s (f j)) = X j := by
  classical
  set c : F := eval_int_poly_at_elements s t * ((δ : 𝓞 F) : F) with h_c_def
  have hc : c ≠ 0 := mul_ne_zero (fun h => ht ((mem_ideal_iff_eval_eq_zero s t).2 h)) (by simpa using hδ)
  have height_bound_bilinear : ∀ i, ∃ g : Fin r → MvPolynomial (Fin r) ℤ, ∀ k,
      ∑ j, eval_int_poly_at_elements s (g j) * (lift_to_poly_with_linear_part s (f j)).coeff (Finsupp.single k 1) =
        if i = k then c else 0 := by
    intro i
    obtain ⟨P, hP⟩ := hdiff i
    have hcoeff : ∀ μ : Fin r →₀ ℕ, μ.degree < 2 →
        (lift_to_poly_with_linear_part s P).coeff μ = (C ((δ : 𝓞 F) : F) * X i : MvPolynomial (Fin r) F).coeff μ := by
      intro μ hμ
      rw [lifted_poly_eq_map_of_reduced, coeff_map, hP μ hμ, coeff_C_mul, coeff_C_mul, coeff_X, coeff_X]
      split_ifs <;> simp
    have local_hyp : P ∈ obstruction_set s := by
      rw [mem_ideal_iff_eval_eq_zero, ← coeff_zero_of_map_eq_eval, hcoeff 0 (by simp)]
      simp [coeff_C_mul, coeff_X]
    obtain ⟨g, hg⟩ := (Ideal.mem_span_range_iff_exists_fun).1 (htf P local_hyp)
    refine ⟨g, fun k => ?_⟩
    have h1 := congrArg (fun Q => (lift_to_poly_with_linear_part s Q).coeff (Finsupp.single k 1)) hg
    simp only [map_sum, map_mul, coeff_sum, mv_poly_coeff_single_k_one_mul, coeff_zero_of_map_eq_eval,
      (mem_ideal_iff_eval_eq_zero s _).1 (hf _), (mem_ideal_iff_eval_eq_zero s P).1 local_hyp, mul_zero, add_zero] at h1
    rw [h1, hcoeff _ (by simp), coeff_C_mul, coeff_X]
    by_cases hik : i = k
    · subst hik; simp [h_c_def, mul_comm]
    · have kernel_nonzero : Finsupp.single i 1 ≠ Finsupp.single k 1 :=
        fun h => hik (Finsupp.single_left_inj one_ne_zero |>.1 h)
      simp [hik, kernel_nonzero]
  choose g hg using height_bound_bilinear
  let B : Matrix (Fin r) (Fin r) F :=
    Matrix.of fun j k => (lift_to_poly_with_linear_part s (f j)).coeff (Finsupp.single k 1)
  let H : Matrix (Fin r) (Fin r) F := Matrix.of fun i j => c⁻¹ * eval_int_poly_at_elements s (g i j)
  have sum_nonneg_3 : H * B = 1 := by
    ext i k
    simp only [Matrix.mul_apply, H, B, Matrix.of_apply, mul_assoc, ← Finset.mul_sum, hg,
      Matrix.one_apply]
    split_ifs <;> simp [hc]
  have b_lt_h : B * H = 1 := mul_eq_one_comm.1 sum_nonneg_3
  refine ⟨aeval fun i => ∑ k, C (H i k) * X k, fun i => ?_, fun j => ?_⟩
  · rw [aeval_X]
    exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)
  · have inverse_matrix : ∀ k, ∑ i, B j i * H i k = if j = k then 1 else 0 := fun k => by
      have := congrFun (congrFun b_lt_h j) k
      rwa [Matrix.mul_apply, Matrix.one_apply] at this
    simp only [linear_part_of_lifted_poly, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq]
    calc ∑ i, C (B j i) * ∑ k, C (H i k) * X k = ∑ k, C (∑ i, B j i * H i k) * X k := by
          simp only [Finset.mul_sum, map_sum, Finset.sum_mul, map_mul, mul_assoc]
          rw [Finset.sum_comm]
      _ = X j := by simp [inverse_matrix]

private theorem lift_ideal_power_membership_via_evaluation {δ : 𝓞 F} (hδ : δ ≠ 0)
    (hdiff : ∀ i, ∃ P, polynomial_truncation_agreement 2 (polynomial_evaluation_shift s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))))
    {f : Fin r → MvPolynomial (Fin r) ℤ} (hf : ∀ i, f i ∈ obstruction_set s)
    {t : MvPolynomial (Fin r) ℤ} (ht : t ∉ obstruction_set s)
    (htf : ∀ P ∈ obstruction_set s, t * P ∈ Ideal.span (Set.range f)) (n : ℕ)
    (W : MvPolynomial (Fin r) (MvPolynomial (Fin r) ℤ)) (hW : ∀ d, W.coeff d ≠ 0 → d.degree = n)
    (h_tendsto_3 : lift_to_poly_with_linear_part s (aeval f W) ∈ idealOfVars (Fin r) F ^ (n + 1)) :
    aeval f W ∈ obstruction_set s ^ (n + 1) := by
  classical
  obtain ⟨σ, h_inverse_ext, h_sigma_f_alg_map⟩ := matrix_inverse_extension s hδ hdiff hf ht htf
  set V : MvPolynomial (Fin r) F := map (eval_int_poly_at_elements s) W with h_v_def
  have box_extension_bound : lift_to_poly_with_linear_part s (aeval f W) - aeval (linear_part_of_lifted_poly s ∘ f) V ∈
      idealOfVars (Fin r) F ^ (n + 1) := by
    have e1 : lift_to_poly_with_linear_part s (aeval f W) =
        ∑ d ∈ W.support, lift_to_poly_with_linear_part s (W.coeff d) * ∏ i, lift_to_poly_with_linear_part s (f i) ^ d i := by
      rw [aeval_def, eval₂_comp_left, eval₂_eq']
      simp
    have e2 : aeval (linear_part_of_lifted_poly s ∘ f) V =
        ∑ d ∈ W.support, C (eval_int_poly_at_elements s (W.coeff d)) * ∏ i, linear_part_of_lifted_poly s (f i) ^ d i := by
      rw [h_v_def, aeval_def, eval₂_map, eval₂_eq']
      simp
    rw [e1, e2, ← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun d hd => ?_
    have total_coeff_degree := hW d (mem_support_iff.1 hd)
    have h := (approximation_property_for_constants s (W.coeff d)).mul (witt_congruence_pair.finprod_2 Finset.univ d
      (fun i => lift_to_poly_with_linear_part s (f i) ^ d i) (fun i => linear_part_of_lifted_poly s (f i) ^ d i)
      fun i _ => by simpa using (approximation_property_for_ideal_elements s (hf i)).pow (d i))
    rw [zero_add, ← Finsupp.degree_eq_sum, total_coeff_degree] at h
    exact h.2
  have hV : aeval (linear_part_of_lifted_poly s ∘ f) V ∈ idealOfVars (Fin r) F ^ (n + 1) := by
    have := Ideal.sub_mem _ h_tendsto_3 box_extension_bound
    rwa [sub_sub_cancel] at this
  have sigma_sq_le_v : σ (aeval (linear_part_of_lifted_poly s ∘ f) V) = V := by
    rw [← AlgHom.comp_apply, comp_aeval]
    simp only [Function.comp_apply, h_sigma_f_alg_map]
    exact aeval_X_left_apply V
  have h_sigma_pow : Ideal.map σ (idealOfVars (Fin r) F) ≤ idealOfVars (Fin r) F := by
    rw [Ideal.map_le_iff_le_comap, idealOfVars, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact h_inverse_ext i
  have h_finite_dim_sub : V ∈ idealOfVars (Fin r) F ^ (n + 1) := by
    have := Ideal.mem_map_of_mem σ hV
    rw [Ideal.map_pow, sigma_sq_le_v] at this
    exact Ideal.pow_right_mono h_sigma_pow _ this
  have hcoeff : ∀ d, W.coeff d ∈ obstruction_set s := by
    intro d
    by_cases h0 : W.coeff d = 0
    · rw [h0]; exact Ideal.zero_mem _
    rw [mem_ideal_iff_eval_eq_zero]
    have := (mem_pow_idealOfVars_iff' _ _).1 h_finite_dim_sub d (by rw [hW d h0]; omega)
    rwa [h_v_def, coeff_map] at this
  rw [aeval_def, eval₂_eq']
  refine Ideal.sum_mem _ fun d hd => ?_
  rw [pow_succ', Algebra.algebraMap_self, RingHom.id_apply]
  refine Ideal.mul_mem_mul (hcoeff d) ?_
  rw [← hW d (mem_support_iff.1 hd), Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow (hf i) _

private theorem multiply_ideal_power_by_t_power {δ : 𝓞 F} (hδ : δ ≠ 0)
    (hdiff : ∀ i, ∃ P, polynomial_truncation_agreement 2 (polynomial_evaluation_shift s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))))
    {f : Fin r → MvPolynomial (Fin r) ℤ} (hf : ∀ i, f i ∈ obstruction_set s)
    {t : MvPolynomial (Fin r) ℤ} (ht : t ∉ obstruction_set s)
    (htf : ∀ P ∈ obstruction_set s, t * P ∈ Ideal.span (Set.range f)) (n : ℕ)
    {P : MvPolynomial (Fin r) ℤ} (hP : P ∈ obstruction_set s ^ n)
    (h_bound_56 : lift_to_poly_with_linear_part s P ∈ idealOfVars (Fin r) F ^ (n + 1)) :
    t ^ n * P ∈ obstruction_set s ^ (n + 1) := by
  classical
  let ψ : MvPolynomial (Fin r) (MvPolynomial (Fin r) ℤ) →ₐ[MvPolynomial (Fin r) ℤ]
    MvPolynomial (Fin r) ℤ := aeval f
  have hK : Ideal.map ψ (idealOfVars (Fin r) (MvPolynomial (Fin r) ℤ)) =
      Ideal.span (Set.range f) := by
    rw [idealOfVars, Ideal.map_span, ← Set.range_comp]
    congr 2
    funext i
    simp [ψ]
  have hKI : Ideal.span (Set.range f) ≤ obstruction_set s := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact hf i
  have alternative_bound_from_bundle_holds : t ^ n * P ∈ Ideal.span (Set.range f) ^ n := by
    have h1 : Ideal.span {t} * obstruction_set s ≤ Ideal.span (Set.range f) :=
      Ideal.span_singleton_mul_le_iff.2 htf
    have h2 : t ^ n * P ∈ Ideal.span {t} ^ n * obstruction_set s ^ n :=
      Ideal.mul_mem_mul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self t) n) hP
    rw [← mul_pow] at h2
    exact Ideal.pow_right_mono h1 n h2
  rw [← hK, ← Ideal.map_pow] at alternative_bound_from_bundle_holds
  have hsurj : Function.Surjective ψ := fun a => ⟨C a, by simp [ψ]⟩
  obtain ⟨W, hW, h_intro_param⟩ := (Ideal.mem_map_iff_of_surjective ψ hsurj).1 alternative_bound_from_bundle_holds
  set W' := homogeneousComponent n W with w'_def
  have h_prod_bound : W - W' ∈ idealOfVars (Fin r) (MvPolynomial (Fin r) ℤ) ^ (n + 1) := by
    rw [mem_pow_idealOfVars_iff']
    intro x hx
    rw [coeff_sub, w'_def, coeff_homogeneousComponent]
    split_ifs with h
    · exact sub_self _
    · rw [(mem_pow_idealOfVars_iff' _ _).1 hW x (by omega), sub_zero]
  have h_in_ideal_2 : ψ (W - W') ∈ obstruction_set s ^ (n + 1) := by
    have := Ideal.mem_map_of_mem ψ h_prod_bound
    rw [Ideal.map_pow, hK] at this
    exact Ideal.pow_right_mono hKI _ this
  have h_nat_degree_eq_2 : ∀ d, W'.coeff d ≠ 0 → d.degree = n := by
    intro d hd
    rw [w'_def, coeff_homogeneousComponent] at hd
    by_contra h
    exact hd (by simp [h])
  have hsplit : ψ W = ψ W' + ψ (W - W') := by rw [← map_add, add_sub_cancel]
  have lift_in_ideal_power : lift_to_poly_with_linear_part s (ψ W') ∈ idealOfVars (Fin r) F ^ (n + 1) := by
    have e : ψ W' = t ^ n * P - ψ (W - W') := by rw [← h_intro_param, hsplit, add_sub_cancel_right]
    rw [e, map_sub, map_mul]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ h_bound_56) (map_in_ideal_power_from_ideal_membership s h_in_ideal_2)
  rw [← h_intro_param, hsplit]
  exact Ideal.add_mem _ (lift_ideal_power_membership_via_evaluation s hδ hdiff hf ht htf n W' h_nat_degree_eq_2 lift_in_ideal_power) h_in_ideal_2

end Expansion

theorem implication_polynomial_vanishing_to_ideal_membership : annihilator_implies_ideal_power_membership := by
  intro gamma_reduced_eq F _ _ r a s δ hδ hsurj hdiff P hP
  induction a generalizing P with
  | zero => simp
  | succ n ih =>
    have h_find_spec : P ∈ obstruction_set s ^ n := ih P fun μ hμ => hP μ (by omega)
    have h_bound_56 := map_in_ideal_power_from_divisibility s hP
    by_contra hnot
    have left_kernel_of_one_minus_eps : (obstruction_set s ^ (n + 1)).colon {P} ≠ ⊤ := by
      intro h
      have h1 : (1 : MvPolynomial (Fin r) ℤ) ∈ (obstruction_set s ^ (n + 1)).colon {P} :=
        h ▸ Submodule.mem_top
      rw [Submodule.mem_colon_singleton, one_smul] at h1
      exact hnot h1
    obtain ⟨M, hM, theta_transform_law⟩ := Ideal.exists_le_maximal _ left_kernel_of_one_minus_eps
    by_cases hIM : obstruction_set s ≤ M
    · obtain ⟨f, hf, t, h_tm_bound, htf⟩ := gamma_reduced_eq F r s M hsurj hM hIM
      have hmem := multiply_ideal_power_by_t_power s hδ hdiff hf (fun h => h_tm_bound (hIM h)) htf n h_find_spec h_bound_56
      have : t ^ n ∈ M := theta_transform_law (Submodule.mem_colon_singleton.2 (by rwa [smul_eq_mul]))
      exact h_tm_bound (hM.isPrime.mem_of_pow_mem n this)
    · obtain ⟨u, hu, h_u_in_m⟩ := Set.not_subset.1 hIM
      have : u ^ (n + 1) ∈ (obstruction_set s ^ (n + 1)).colon {P} :=
        Submodule.mem_colon_singleton.2
          (by rw [smul_eq_mul]; exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hu _))
      exact h_u_in_m (hM.isPrime.mem_of_pow_mem _ (theta_transform_law this))

end bounded_height_framework.algebraic_number_theory_minkowski
