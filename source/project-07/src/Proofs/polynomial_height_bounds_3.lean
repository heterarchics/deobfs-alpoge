module
public import Proofs.iterated_derivation_integrality
import Proofs.valuation_height_properties

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler.polynomial_height_bounds_5
open NumberField Module Polynomial IntermediateField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds valuation_height_bounds_4.matrix_filtration_data

section approximation_condition_weighted_triple_approximation
variable {F : Type} [Field F] [NumberField F]

def poly_bounded_polynomial_height_bounds_2 (p : F[X]) (D : ℕ) (c : ℝ) : Prop :=
  p.natDegree ≤ D ∧ ∀ j, ht (p.coeff j) ≤ c

def poly_poly_bounded (A : F[X][X]) (dyadic_divisibility approximation_admissibility : ℕ) (c : ℝ) : Prop :=
  A.natDegree ≤ dyadic_divisibility ∧ ∀ i, poly_bounded_polynomial_height_bounds_2 (A.coeff i) approximation_admissibility c

theorem poly_bounded_height_nonneg {p : F[X]} {D : ℕ} {c : ℝ} (h : poly_bounded_polynomial_height_bounds_2 p D c) : 0 ≤ c :=
  (height_nonneg_height_reduction_main_theorem _).trans (h.2 0)

theorem height_sum_le_sum_height_plus_one {ι : Type} (s : Finset ι) (g : ι → F) :
    ht (∑ i ∈ s, g i) ≤ ∑ i ∈ s, (ht (g i) + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h2 := Real.log_two_lt_d9
    linarith [ht_add_le_valuation_height_bounds_5 (g a) (∑ i ∈ s, g i)]

theorem height_nat_cast_le_self_polynomial_height_bounds_2 (n : ℕ) : ht (n : F) ≤ n := by
  have h := ht_int_eq_log_max (F := F) (n : ℤ)
  rw [Int.cast_natCast] at h
  rw [h]
  have h1 : (0 : ℝ) < max |((n : ℤ) : ℝ)| 1 := lt_max_of_lt_right one_pos
  refine (Real.log_le_sub_one_of_pos h1).trans ?_
  push_cast
  rw [abs_of_nonneg (Nat.cast_nonneg n)]
  rcases le_total (n : ℝ) 1 with h2 | h2
  · rw [max_eq_right h2]; simp
  · rw [max_eq_left h2]; linarith

theorem poly_bounded_mono_polynomial_height_bounds_2 {p : F[X]} {D D' : ℕ} {c c' : ℝ} (h : poly_bounded_polynomial_height_bounds_2 p D c) (hD : D ≤ D')
    (hc : c ≤ c') : poly_bounded_polynomial_height_bounds_2 p D' c' := by
  exact ⟨h.1.trans hD, fun j => (h.2 j).trans hc⟩

theorem poly_bounded_zero {D : ℕ} {c : ℝ} (hc : 0 ≤ c) : poly_bounded_polynomial_height_bounds_2 (0 : F[X]) D c := by
  exact ⟨by simp, fun j => by simp [hc]⟩

theorem poly_bounded_const {a : F} {D : ℕ} {c : ℝ} (ha : ht a ≤ c) (hc : 0 ≤ c) :
    poly_bounded_polynomial_height_bounds_2 (C a) D c := by
  refine ⟨by simp, fun j => ?_⟩
  rw [coeff_C]
  split_ifs <;> simp [ha, hc]

theorem poly_bounded_sub {p q : F[X]} {D : ℕ} {c c' : ℝ} (hp : poly_bounded_polynomial_height_bounds_2 p D c)
    (hq : poly_bounded_polynomial_height_bounds_2 q D c') : poly_bounded_polynomial_height_bounds_2 (p - q) D (c + c' + 1) := by
  refine ⟨(natDegree_sub_le _ _).trans (max_le hp.1 hq.1), fun j => ?_⟩
  rw [coeff_sub]
  have := ht_sub_le (p.coeff j) (q.coeff j)
  have h2 := Real.log_two_lt_d9
  linarith [hp.2 j, hq.2 j]

theorem poly_bounded_neg {p : F[X]} {D : ℕ} {c : ℝ} (hp : poly_bounded_polynomial_height_bounds_2 p D c) :
    poly_bounded_polynomial_height_bounds_2 (-p) D c := by
  exact ⟨(natDegree_neg p).le.trans hp.1, fun j => by rw [coeff_neg, ht_neg_valuation_height_bounds_5]; exact hp.2 j⟩

theorem poly_bounded_mul_polynomial_height_bounds_2 {p q : F[X]} {D E : ℕ} {c c' : ℝ} (hp : poly_bounded_polynomial_height_bounds_2 p D c)
    (hq : poly_bounded_polynomial_height_bounds_2 q E c') : poly_bounded_polynomial_height_bounds_2 (p * q) (D + E) ((E + 1) * (c + c' + 1)) := by
  classical
  have hc := poly_bounded_height_nonneg hp
  have hc' := poly_bounded_height_nonneg hq
  refine ⟨natDegree_mul_le.trans (add_le_add hp.1 hq.1), fun j => ?_⟩
  rw [coeff_mul]
  rw [← Finset.sum_filter_of_ne (p := fun x : ℕ × ℕ => x.2 ≤ E) (fun x _ hx => by
    by_contra hlt
    exact hx (by rw [coeff_eq_zero_of_natDegree_lt (hq.1.trans_lt (not_le.1 hlt)), mul_zero]))]
  refine (height_sum_le_sum_height_plus_one _ _).trans ?_
  set S := (Finset.HasAntidiagonal.antidiagonal j).filter (fun x : ℕ × ℕ => x.2 ≤ E) with hS
  have hcard : S.card ≤ E + 1 := by
    have := Finset.card_le_card_of_injOn (fun x : ℕ × ℕ => x.2) (s := S)
      (t := Finset.range (E + 1))
      (fun x hx => by
        simp only [hS, Finset.coe_filter, Set.mem_ofPred_eq] at hx
        simp only [Finset.coe_range, Set.mem_Iio]
        omega)
      (fun x hx x' hx' hxx => by
        have h1 := Finset.HasAntidiagonal.mem_antidiagonal.1
          (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).1
        have h2 := Finset.HasAntidiagonal.mem_antidiagonal.1
          (Finset.mem_filter.1 (Finset.mem_coe.1 hx')).1
        simp only at hxx
        ext <;> omega)
    simpa using this
  calc ∑ x ∈ S, (ht (p.coeff x.1 * q.coeff x.2) + 1)
      ≤ ∑ _x ∈ S, (c + c' + 1) :=
        Finset.sum_le_sum fun x _ => by
          linarith [ht_mul_le_valuation_height_bounds_5 (p.coeff x.1) (q.coeff x.2), hp.2 x.1, hq.2 x.2]
    _ = (S.card : ℝ) * (c + c' + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (E + 1) * (c + c' + 1) := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        exact_mod_cast hcard

theorem poly_bounded_nat_smul {p : F[X]} {D : ℕ} {c : ℝ} (n : ℕ) (hp : poly_bounded_polynomial_height_bounds_2 p D c) :
    poly_bounded_polynomial_height_bounds_2 ((n : F[X]) * p) D (c + n) := by
  have hC : ((n : F[X])) = C (n : F) := (map_natCast C n).symm
  rw [hC]
  refine ⟨(natDegree_C_mul_le _ _).trans hp.1, fun j => ?_⟩
  rw [coeff_C_mul]
  linarith [ht_mul_le_valuation_height_bounds_5 (n : F) (p.coeff j), height_nat_cast_le_self_polynomial_height_bounds_2 (F := F) n, hp.2 j]

theorem poly_bounded_finset_sum {ι : Type} (s : Finset ι) (f : ι → F[X]) {D : ℕ} {c : ℝ}
    (h : ∀ i ∈ s, poly_bounded_polynomial_height_bounds_2 (f i) D c) : poly_bounded_polynomial_height_bounds_2 (∑ i ∈ s, f i) D (s.card * (c + 1)) := by
  refine ⟨natDegree_sum_le_of_forall_le _ _ fun i hi => (h i hi).1, fun j => ?_⟩
  rw [finsetSum_coeff]
  refine (height_sum_le_sum_height_plus_one _ _).trans ?_
  have : ∑ i ∈ s, (ht ((f i).coeff j) + 1) ≤ ∑ _i ∈ s, (c + 1) :=
    Finset.sum_le_sum fun i hi => by linarith [(h i hi).2 j]
  rw [Finset.sum_const, nsmul_eq_mul] at this
  exact this

theorem poly_bounded_finset_prod {ι : Type} (s : Finset ι) (f : ι → F[X]) {D : ℕ} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i ∈ s, poly_bounded_polynomial_height_bounds_2 (f i) D c) :
    poly_bounded_polynomial_height_bounds_2 (∏ i ∈ s, f i) (s.card * D) ((2 * D + 4) ^ s.card * (c + 1)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, zero_mul, pow_zero, one_mul]
    refine ⟨by simp, fun j => ?_⟩
    rw [coeff_one]
    split_ifs <;> simp <;> linarith
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, mul_comm, Finset.card_insert_of_notMem ha]
    have h1 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h2 := poly_bounded_mul_polynomial_height_bounds_2 h1 (h a (Finset.mem_insert_self a s))
    refine poly_bounded_mono_polynomial_height_bounds_2 h2 (by rw [add_mul, one_mul]) ?_
    have hX : (1 : ℝ) ≤ (2 * D + 4) ^ s.card := one_le_pow₀ (by linarith)
    rw [pow_succ]
    have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
    nlinarith [mul_nonneg (mul_nonneg hD (sub_nonneg.2 hX)) (by linarith : (0 : ℝ) ≤ c + 1),
      mul_nonneg (sub_nonneg.2 hX) (by linarith : (0 : ℝ) ≤ c + 1)]

theorem poly_bounded_matrix_det {k : ℕ} (M : Matrix (Fin k) (Fin k) F[X]) {D : ℕ} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i j, poly_bounded_polynomial_height_bounds_2 (M i j) D c) :
    poly_bounded_polynomial_height_bounds_2 M.det (k * D) (k.factorial * ((2 * D + 4) ^ k * (c + 1) + 1)) := by
  rw [Matrix.det_apply]
  have hcard : ((Finset.univ : Finset (Equiv.Perm (Fin k))).card : ℝ) = k.factorial := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← hcard]
  refine poly_bounded_finset_sum _ _ fun σ _ => ?_
  have hp : poly_bounded_polynomial_height_bounds_2 (∏ i, M (σ i) i) (k * D) ((2 * D + 4) ^ k * (c + 1)) := by
    have := poly_bounded_finset_prod (Finset.univ : Finset (Fin k)) (fun i => M (σ i) i) hc
      (fun i _ => h (σ i) i)
    simpa [Finset.card_univ, Fintype.card_fin] using this
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, one_smul]; exact hp
  · rw [hs, Units.neg_smul, one_smul]; exact poly_bounded_neg hp

theorem poly_bounded_adjugate_entry {k : ℕ} (M : Matrix (Fin k) (Fin k) F[X]) {D : ℕ} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i j, poly_bounded_polynomial_height_bounds_2 (M i j) D c) (i j : Fin k) :
    poly_bounded_polynomial_height_bounds_2 (M.adjugate i j) (k * D) (k.factorial * ((2 * D + 4) ^ k * (c + 1) + 1)) := by
  rw [Matrix.adjugate_apply]
  refine poly_bounded_matrix_det _ hc fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rcases eq_or_ne b i with hb | hb
    · subst hb
      rw [Pi.single_eq_same, ← C_1]
      exact poly_bounded_const (by simpa using hc) hc
    · rw [Pi.single_eq_of_ne hb]
      exact poly_bounded_zero hc
  · exact h a b

theorem height_bound_mul_polynomial_height_bounds_2 {A B : F[X][X]} {dyadic_divisibility approximation_admissibility diophantine_approximation_structure_galois_descent_iterated_boun etale_coordinate_sections : ℕ} {c c' : ℝ} (hA : poly_poly_bounded A dyadic_divisibility approximation_admissibility c)
    (hB : poly_poly_bounded B diophantine_approximation_structure_galois_descent_iterated_boun etale_coordinate_sections c') :
    poly_poly_bounded (A * B) (dyadic_divisibility + diophantine_approximation_structure_galois_descent_iterated_boun) (approximation_admissibility + etale_coordinate_sections) ((dyadic_divisibility + diophantine_approximation_structure_galois_descent_iterated_boun + 1) * ((etale_coordinate_sections + 1) * (c + c' + 1) + 1)) := by
  have hc := poly_bounded_height_nonneg (hA.2 0)
  have hc' := poly_bounded_height_nonneg (hB.2 0)
  have total_coeff_degree : (A * B).natDegree ≤ dyadic_divisibility + diophantine_approximation_structure_galois_descent_iterated_boun :=
    natDegree_mul_le.trans (add_le_add hA.1 hB.1)
  refine ⟨total_coeff_degree, fun i => ?_⟩
  have hx : 0 ≤ (etale_coordinate_sections + 1 : ℝ) * (c + c' + 1) := by positivity
  rcases le_or_gt i (dyadic_divisibility + diophantine_approximation_structure_galois_descent_iterated_boun) with hi | hi
  · rw [coeff_mul]
    refine poly_bounded_mono_polynomial_height_bounds_2 (poly_bounded_finset_sum _ _ fun (x : ℕ × ℕ) _ => poly_bounded_mul_polynomial_height_bounds_2 (hA.2 x.1) (hB.2 x.2))
      le_rfl ?_
    rw [Finset.Nat.card_antidiagonal]
    have : ((i + 1 : ℕ) : ℝ) ≤ (dyadic_divisibility + diophantine_approximation_structure_galois_descent_iterated_boun + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ hi
    push_cast at this ⊢
    exact mul_le_mul_of_nonneg_right this (by positivity)
  · rw [coeff_eq_zero_of_natDegree_lt (total_coeff_degree.trans_lt hi)]
    exact poly_bounded_zero (by positivity)

theorem height_bound_smul_polynomial_height_bounds_2 {p : F[X]} {A : F[X][X]} {D dyadic_divisibility approximation_admissibility : ℕ} {c c' : ℝ}
    (hp : poly_bounded_polynomial_height_bounds_2 p D c) (hA : poly_poly_bounded A dyadic_divisibility approximation_admissibility c') :
    poly_poly_bounded (C p * A) dyadic_divisibility (D + approximation_admissibility) ((approximation_admissibility + 1) * (c + c' + 1)) :=
  ⟨(natDegree_C_mul_le p A).trans hA.1, fun i => by
    rw [coeff_C_mul]; exact poly_bounded_mul_polynomial_height_bounds_2 hp (hA.2 i)⟩

theorem height_bound_finset_sum {ι : Type} (s : Finset ι) (f : ι → F[X][X]) {dyadic_divisibility approximation_admissibility : ℕ} {c : ℝ}
    (h : ∀ i ∈ s, poly_poly_bounded (f i) dyadic_divisibility approximation_admissibility c) :
    poly_poly_bounded (∑ i ∈ s, f i) dyadic_divisibility approximation_admissibility (s.card * (c + 1)) :=
  ⟨natDegree_sum_le_of_forall_le _ _ fun i hi => (h i hi).1, fun j => by
    rw [finsetSum_coeff]; exact poly_bounded_finset_sum s _ fun i hi => (h i hi).2 j⟩

end approximation_condition_weighted_triple_approximation

section Trace
variable {F : Type} [Field F]

def trace_coeff_sum (P A : F[X][X]) : F[X] :=
  ∑ i ∈ Finset.range P.natDegree, ((X ^ i * A) %ₘ P).coeff i

theorem aeval_adjoin_simple_coe {K : Type} [Field K] [Algebra F K] (t : K) (r : F[X]) :
    ((aeval (AdjoinSimple.gen F t) r : F⟮t⟯) : K) = aeval t r := by
  have h := aeval_algHom_apply (F⟮t⟯).val (AdjoinSimple.gen F t) r
  simp only [IntermediateField.coe_val, AdjoinSimple.coe_gen] at h
  exact h.symm

theorem trace_eval_formula {K : Type} [Field K] [Algebra F K] {P : F[X][X]} {t y : K}
    (hM : entropy_axioms_full P t y) (hm : P.Monic) (A : F[X][X]) :
    ((Algebra.trace F⟮t⟯ K
      (A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y) : F⟮t⟯) : K) =
      aeval t (trace_coeff_sum P A) := by
  classical
  set φ : F[X] →+* K := (aeval t : F[X] →ₐ[F] K).toRingHom
  set ψ : F[X] → F⟮t⟯ := fun r => aeval (AdjoinSimple.gen F t) r
  have hψφ : ∀ r, ((ψ r : F⟮t⟯) : K) = φ r := fun r => aeval_adjoin_simple_coe t r
  have hE : F⟮t⟯⟮y⟯ = ⊤ := by
    rw [← IntermediateField.restrictScalars_eq_top_iff (K := F),
      IntermediateField.adjoin_simple_adjoin_simple]
    exact hM.adjoin_eq
  have hn : 0 < finrank F⟮t⟯ K := hM.natDegree_eq ▸ hM.natDegree_pos
  have : FiniteDimensional F⟮t⟯ K := Module.finite_of_finrank_pos hn
  have hy : IsIntegral F⟮t⟯ y := Algebra.IsIntegral.isIntegral y
  set pb := PowerBasis.ofAdjoinSimpleEqTop hy hE
  have hdim : pb.dim = P.natDegree := by rw [hM.natDegree_eq, pb.finrank]
  have hgen : pb.gen = y := PowerBasis.ofAdjoinSimpleEqTop_gen hy hE
  have h_divisibility_3 : ∀ (R : F[X][X]), R.natDegree < P.natDegree → ∀ i : Fin pb.dim,
      pb.basis.repr (R.eval₂ φ y) i = ψ (R.coeff i) := by
    intro R hR i
    have hsum : R.eval₂ φ y = ∑ j : Fin pb.dim, ψ (R.coeff j) • pb.basis j := by
      rw [eval₂_eq_sum_range' φ (hdim ▸ hR), ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [PowerBasis.coe_basis, hgen, Algebra.smul_def]
      change φ _ * y ^ (j : ℕ) = algebraMap F⟮t⟯ K (ψ _) * y ^ (j : ℕ)
      rw [← hψφ]
      rfl
    rw [hsum, pb.basis.repr_sum_self]
  have bounded_integral_power_and_root : P.eval₂ φ y = 0 := hM.root
  have hP1 : P ≠ 1 := by
    rintro rfl
    simpa using hM.natDegree_pos
  have hmul : ∀ i : ℕ, A.eval₂ φ y * y ^ i = ((X ^ i * A) %ₘ P).eval₂ φ y := by
    intro i
    have h := modByMonic_add_div (X ^ i * A) P
    conv_lhs => rw [← eval₂_X_pow (f := φ) (x := y) (n := i), mul_comm, ← eval₂_mul, ← h]
    rw [eval₂_add, eval₂_mul, bounded_integral_power_and_root, zero_mul, add_zero]
  rw [Algebra.trace_eq_matrix_trace pb.basis, Matrix.trace]
  simp only [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul]
  have log_height_bound_2 : ∀ i : Fin pb.dim, pb.basis.repr (A.eval₂ φ y * pb.basis i) i =
      ψ (((X ^ (i : ℕ) * A) %ₘ P).coeff i) := by
    intro i
    rw [PowerBasis.coe_basis, hgen]
    simp only
    rw [hmul, h_divisibility_3 _ (natDegree_modByMonic_lt _ hm hP1)]
  simp only [log_height_bound_2]
  rw [trace_coeff_sum, map_sum, IntermediateField.coe_sum, ← hdim,
    ← Fin.sum_univ_eq_sum_range (fun i => aeval t (((X ^ i * A) %ₘ P).coeff i))]
  exact Finset.sum_congr rfl fun i _ => hψφ _

end Trace

section term_blekuf
variable {F : Type} [Field F] [NumberField F]

theorem pow_mod_monic_recurrence {R : Type} [CommRing R] [Nontrivial R] {P : R[X]} (hm : P.Monic)
    (hn : 0 < P.natDegree) (m : ℕ) :
    X ^ (m + 1) %ₘ P = X * (X ^ m %ₘ P) - C ((X ^ m %ₘ P).coeff (P.natDegree - 1)) * P := by
  have total_coeff_degree : (X ^ m %ₘ P).degree < P.natDegree := by
    rw [← degree_eq_natDegree hm.ne_zero]; exact degree_modByMonic_lt _ hm
  have hlt : (X * (X ^ m %ₘ P) - C ((X ^ m %ₘ P).coeff (P.natDegree - 1)) * P).degree <
      P.degree := by
    rw [degree_eq_natDegree hm.ne_zero, degree_lt_iff_coeff_zero]
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [coeff_sub, coeff_X_mul, coeff_C_mul]
    rcases (Nat.le_of_lt_succ (Nat.lt_succ_of_le hk)).eq_or_lt with h | h
    · have hk' : k = P.natDegree - 1 := by omega
      rw [← h, hm.coeff_natDegree, hk', mul_one, sub_self]
    · rw [coeff_eq_zero_of_natDegree_lt h, coeff_eq_zero_of_degree_lt
        (total_coeff_degree.trans_le (by exact_mod_cast (by omega : P.natDegree ≤ k))), mul_zero, sub_zero]
  have log_height_division_bound := modByMonic_add_div (X ^ m) P
  rw [modByMonic_eq_of_dvd_sub hm (p₂ := X * (X ^ m %ₘ P) -
    C ((X ^ m %ₘ P).coeff (P.natDegree - 1)) * P), (modByMonic_eq_self_iff hm).2 hlt]
  exact ⟨X * (X ^ m /ₘ P) + C ((X ^ m %ₘ P).coeff (P.natDegree - 1)),
    by linear_combination (-X) * log_height_division_bound⟩

theorem coeff_pow_mod_height_bound {P : F[X][X]} {g : ℕ} {H : ℝ} (hm : P.Monic) (hn : 0 < P.natDegree)
    (total_coeff_degree : bounded_bivariate_polynomial P g) (hH : ∀ i j, ht ((P.coeff i).coeff j) ≤ H) (h_alg_indep_apply : 0 ≤ H)
    (m i : ℕ) :
    poly_bounded_polynomial_height_bounds_2 ((X ^ m %ₘ P).coeff i) (m * g) ((2 * g + 6) ^ m * (1 + H)) := by
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hpos : ∀ k : ℕ, (0 : ℝ) ≤ (2 * g + 6) ^ k * (1 + H) := fun k =>
    mul_nonneg (pow_nonneg (by linarith) k) (by linarith)
  induction m generalizing i with
  | zero =>
    have h1 : (X ^ 0 : F[X][X]) %ₘ P = 1 := by
      rw [pow_zero, modByMonic_eq_self_iff hm, degree_one, degree_eq_natDegree hm.ne_zero]
      exact_mod_cast hn
    rw [h1, coeff_one]
    split_ifs
    · have h := poly_bounded_const (F := F) (a := 1) (D := 0 * g) (c := (2 * g + 6) ^ 0 * (1 + H))
        (by rw [ht_one_valuation_height_bounds_5]; exact hpos 0) (hpos 0)
      rwa [C_1] at h
    · exact poly_bounded_zero (hpos 0)
  | succ m ih =>
    rw [pow_mod_monic_recurrence hm hn m, coeff_sub, coeff_C_mul]
    have hc := ih (P.natDegree - 1)
    have hPi : poly_bounded_polynomial_height_bounds_2 (P.coeff i) g H := ⟨total_coeff_degree.2 i, hH i⟩
    have H_product_rule := poly_bounded_mul_polynomial_height_bounds_2 hc hPi
    have hb : (1 : ℝ) ≤ (2 * g + 6) ^ m := one_le_pow₀ (by linarith)
    have hX : poly_bounded_polynomial_height_bounds_2 ((X * (X ^ m %ₘ P)).coeff i) (m * g) ((2 * g + 6) ^ m * (1 + H)) := by
      cases i with
      | zero => rw [coeff_X_mul_zero]; exact poly_bounded_zero (hpos m)
      | succ i => rw [coeff_X_mul]; exact ih i
    have filter_eval_clear_denominator : m * g ≤ (m + 1) * g := Nat.mul_le_mul_right _ (Nat.le_succ m)
    have h_row_support_log_sum : m * g + g ≤ (m + 1) * g := by rw [add_mul, one_mul]
    have hs := poly_bounded_sub (poly_bounded_mono_polynomial_height_bounds_2 hX filter_eval_clear_denominator le_rfl) (poly_bounded_mono_polynomial_height_bounds_2 H_product_rule h_row_support_log_sum le_rfl)
    refine poly_bounded_mono_polynomial_height_bounds_2 hs le_rfl ?_
    set X' := (2 * (g : ℝ) + 6) ^ m * (1 + H) with hX'
    have hu : 1 + H ≤ X' := by nlinarith
    have h1 : (1 : ℝ) ≤ X' := by linarith
    rw [pow_succ, mul_comm ((2 * (g : ℝ) + 6) ^ m) _, mul_assoc, ← hX']
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ g + 1)
      (by linarith : (0 : ℝ) ≤ X' - (1 + H))]

theorem coeff_mul_mod_expand {R : Type} [CommRing R] {P A : R[X]} {dyadic_divisibility : ℕ}
    (hA : A.natDegree ≤ dyadic_divisibility) (i k : ℕ) :
    ((X ^ i * A) %ₘ P).coeff k =
      ∑ j ∈ Finset.range (dyadic_divisibility + 1), A.coeff j * (X ^ (i + j) %ₘ P).coeff k := by
  have hsum : X ^ i * A = ∑ j ∈ Finset.range (dyadic_divisibility + 1), A.coeff j • X ^ (i + j) := by
    conv_lhs => rw [A.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hA)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_eq_C_mul, pow_add]; ring
  rw [hsum, ← modByMonicHom_apply, map_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, modByMonicHom_apply, coeff_smul, smul_eq_mul]

theorem trace_coeff_sum_height_bound {P A : F[X][X]} {g dyadic_divisibility approximation_admissibility : ℕ} {H c : ℝ} (hm : P.Monic)
    (hn : 0 < P.natDegree) (total_coeff_degree : bounded_bivariate_polynomial P g) (hH : ∀ i j, ht ((P.coeff i).coeff j) ≤ H)
    (h_alg_indep_apply : 0 ≤ H) (hA : poly_poly_bounded A dyadic_divisibility approximation_admissibility c) :
    poly_bounded_polynomial_height_bounds_2 (trace_coeff_sum P A) (approximation_admissibility + (P.natDegree + dyadic_divisibility) * g)
      ((P.natDegree + 1) * (dyadic_divisibility + 2) * ((P.natDegree + dyadic_divisibility) * g + 2) *
        (2 * g + 6) ^ (P.natDegree + dyadic_divisibility) * (c + H + 2)) := by
  have hc : 0 ≤ c := poly_bounded_height_nonneg (hA.2 0)
  set n := P.natDegree with hn'
  set b : ℝ := (2 * g + 6) ^ (n + dyadic_divisibility) with hb'
  have hb : 1 ≤ b := one_le_pow₀ (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
  have lin_diff_eq : ∀ i ∈ Finset.range n, ∀ j ∈ Finset.range (dyadic_divisibility + 1),
      poly_bounded_polynomial_height_bounds_2 ((X ^ (i + j) %ₘ P).coeff i) ((n + dyadic_divisibility) * g) (b * (1 + H)) := by
    intro i hi j hj
    rw [Finset.mem_range] at hi hj
    refine poly_bounded_mono_polynomial_height_bounds_2 (coeff_pow_mod_height_bound hm hn total_coeff_degree hH h_alg_indep_apply (i + j) i)
      (Nat.mul_le_mul_right _ (by omega)) ?_
    have hg : (1 : ℝ) ≤ 2 * g + 6 := by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hg (by omega)) (by linarith)
  have hinner : ∀ i ∈ Finset.range n, poly_bounded_polynomial_height_bounds_2 (((X ^ i * A) %ₘ P).coeff i) (approximation_admissibility + (n + dyadic_divisibility) * g)
      ((dyadic_divisibility + 1) * ((((n + dyadic_divisibility) * g : ℕ) + 1) * (c + b * (1 + H) + 1) + 1)) := by
    intro i hi
    rw [coeff_mul_mod_expand hA.1]
    have h := poly_bounded_finset_sum (Finset.range (dyadic_divisibility + 1)) _
      (fun j hj => poly_bounded_mul_polynomial_height_bounds_2 (hA.2 j) (lin_diff_eq i hi j hj))
    rwa [Finset.card_range, Nat.cast_add, Nat.cast_one] at h
  have h_sum_bound_9 := poly_bounded_finset_sum (Finset.range n) _ hinner
  rw [Finset.card_range] at h_sum_bound_9
  unfold trace_coeff_sum
  refine poly_bounded_mono_polynomial_height_bounds_2 h_sum_bound_9 le_rfl ?_
  push_cast
  set Q : ℝ := ((n : ℝ) + dyadic_divisibility) * g with hQ
  have h_log_height_nonneg : 0 ≤ Q := by positivity
  set Z : ℝ := (Q + 2) * b * (c + H + 2) with morphism_evaluation_at_points
  have h1 : c + b * (1 + H) + 1 ≤ b * (c + H + 2) := by nlinarith
  have h2 : 1 ≤ b * (c + H + 2) := by nlinarith
  have hT : (Q + 1) * (c + b * (1 + H) + 1) + 1 ≤ Z := by
    rw [morphism_evaluation_at_points, mul_assoc]; nlinarith
  have jac_det_field : 1 ≤ Z := by
    have : 2 ≤ Q + 2 := by linarith
    rw [morphism_evaluation_at_points, mul_assoc]; nlinarith
  have hS : ((dyadic_divisibility : ℝ) + 1) * ((Q + 1) * (c + b * (1 + H) + 1) + 1) + 1 ≤ (dyadic_divisibility + 2) * Z := by
    nlinarith [(Nat.cast_nonneg dyadic_divisibility : (0 : ℝ) ≤ dyadic_divisibility)]
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc (n : ℝ) * (((dyadic_divisibility : ℝ) + 1) * ((Q + 1) * (c + b * (1 + H) + 1) + 1) + 1)
      ≤ n * ((dyadic_divisibility + 2) * Z) := mul_le_mul_of_nonneg_left hS quadratic_form_real_part_nonnegativity
    _ ≤ (n + 1) * ((dyadic_divisibility + 2) * Z) := by nlinarith [(Nat.cast_nonneg dyadic_divisibility : (0 : ℝ) ≤ dyadic_divisibility)]
    _ = _ := by rw [morphism_evaluation_at_points]; ring

theorem ht_sum_bound_polynomial_height_bounds_2 {ι : Type} (s : Finset ι) (f : ι → F) :
    ht (∑ i ∈ s, f i) ≤ ∑ i ∈ s, (ht (f i) + Real.log 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [ht_add_le_valuation_height_bounds_5 (f a) (∑ i ∈ s, f i)]

omit [NumberField F] in
theorem coeff_mul_trailing_degree (D Q : F[X]) (j : ℕ) :
    (D * Q).coeff (j + D.natTrailingDegree) =
      ∑ i ∈ Finset.range (j + 1), D.coeff (D.natTrailingDegree + i) * Q.coeff (j - i) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have h : (j + D.natTrailingDegree).succ = D.natTrailingDegree + (j + 1) := by omega
  rw [h, Finset.sum_range_add]
  have h0 : ∑ k ∈ Finset.range D.natTrailingDegree,
      D.coeff k * Q.coeff (j + D.natTrailingDegree - k) = 0 :=
    Finset.sum_eq_zero fun k hk => by
      rw [coeff_eq_zero_of_lt_natTrailingDegree (Finset.mem_range.mp hk), zero_mul]
  rw [h0, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  omega

theorem geometric_sum_powers_of_two_polynomial_height_bounds_2 (j : ℕ) :
    ∑ i ∈ Finset.range j, (2 : ℝ) ^ (j - (i + 1)) = 2 ^ j - 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ']
    have h : ∀ i ∈ Finset.range j, (2 : ℝ) ^ (j + 1 - (i + 1 + 1)) = 2 ^ (j - (i + 1)) := by
      intro i _
      congr 1
      omega
    rw [Finset.sum_congr rfl h, ih, show j + 1 - (0 + 1) = j by omega, pow_succ]
    ring

theorem quotient_height_bound_from_product {D N Q : F[X]} {e : ℕ} {c c' : ℝ} (hD0 : D ≠ 0)
    (hD : ∀ j, ht (D.coeff j) ≤ c) (hN : ∀ j, ht (N.coeff j) ≤ c') (hQ : Q.natDegree ≤ e)
    (h_diff_on_aeval : D * Q = N) : poly_bounded_polynomial_height_bounds_2 Q e (2 ^ e * (c' + (e + 1) * (c + 1) + 1)) := by
  set v := D.natTrailingDegree with boolean_component_weight
  have hd : D.coeff v ≠ 0 := mt trailingCoeff_eq_zero.mp hD0
  have hc : 0 ≤ c := (height_nonneg_height_reduction_main_theorem _).trans (hD 0)
  have hc' : 0 ≤ c' := (height_nonneg_height_reduction_main_theorem _).trans (hN 0)
  set K := c' + (e + 1) * (c + 1) + 1 with hK
  have hK0 : 0 ≤ K := by positivity
  have h_log_nonneg_8 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have nonvanishing_log_representation : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    norm_num at this
    linarith
  have key : ∀ j, j ≤ e → ht (Q.coeff j) ≤ 2 ^ j * K := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    intro hj
    have fiber_product_construction := coeff_mul_trailing_degree D Q j
    rw [h_diff_on_aeval, Finset.sum_range_succ', Nat.add_zero, Nat.sub_zero] at fiber_product_construction
    set S := ∑ i ∈ Finset.range j, D.coeff (v + (i + 1)) * Q.coeff (j - (i + 1)) with hS
    have h_good_pair : Q.coeff j = (N.coeff (j + v) - S) / D.coeff v := by
      rw [eq_div_iff hd, fiber_product_construction]
      ring
    have h_s_le_bound : ht S ≤ ∑ i ∈ Finset.range j, (c + 2 ^ (j - (i + 1)) * K + Real.log 2) := by
      refine (ht_sum_bound_polynomial_height_bounds_2 _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      have hi' := Finset.mem_range.mp hi
      have h1 := ht_mul_le_valuation_height_bounds_5 (D.coeff (v + (i + 1))) (Q.coeff (j - (i + 1)))
      have h2 := ih (j - (i + 1)) (by omega) (by omega)
      linarith [hD (v + (i + 1))]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, geometric_sum_powers_of_two_polynomial_height_bounds_2,
      Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul] at h_s_le_bound
    have h1 := ht_div_le (N.coeff (j + v) - S) (D.coeff v)
    have h2 := ht_sub_le (N.coeff (j + v)) S
    have poly_subst_rename : (j : ℝ) + 1 ≤ e + 1 := by exact_mod_cast (by omega : j + 1 ≤ e + 1)
    have H_product_rule : ((j : ℝ) + 1) * (c + Real.log 2) ≤ (e + 1) * (c + 1) :=
      mul_le_mul poly_subst_rename (by linarith) (by positivity) (by positivity)
    rw [h_good_pair]
    nlinarith [hN (j + v), hD v]
  refine ⟨hQ, fun j => ?_⟩
  by_cases hj : j ≤ e
  · exact (key j hj).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hj) hK0)
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), ht_zero_valuation_height_bounds_5]
    positivity

end term_blekuf

end valuation_height_bounds_4.heights_valuations_kahler.polynomial_height_bounds_5
