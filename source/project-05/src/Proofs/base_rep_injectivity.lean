module
public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.NumberTheory.MahlerMeasure
public import Proofs.fast_growing_dependence_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.bounded_height_integral_dependence
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

theorem base_b_sum_bounded {B : ℕ} : ∀ {s : ℕ} (f : Fin s → ℕ), (∀ j, f j < B) → ∑ j, f j * B ^ (j : ℕ) < B ^ s
  | 0, f, _ => by simp
  | s + 1, f, hf => by
    rw [Fin.sum_univ_succ]
    have ih := base_b_sum_bounded (fun j : Fin s => f j.succ) fun j => hf j.succ
    have htail : ∑ j : Fin s, f j.succ * B ^ ((j.succ : Fin (s + 1)) : ℕ) =
        B * ∑ j : Fin s, f j.succ * B ^ (j : ℕ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [Fin.val_succ, pow_succ]; ring
    rw [htail, Fin.val_zero, pow_zero, mul_one]
    calc f 0 + B * ∑ j : Fin s, f j.succ * B ^ (j : ℕ) < B + B * ∑ j : Fin s, f j.succ * B ^ (j : ℕ) :=
          Nat.add_lt_add_right (hf 0) _
      _ = B * (∑ j : Fin s, f j.succ * B ^ (j : ℕ) + 1) := by ring
      _ ≤ B * B ^ s := Nat.mul_le_mul_left _ ih
      _ = B ^ (s + 1) := by ring

theorem base_rep_injective {B : ℕ} (hB : 0 < B) : ∀ {s : ℕ} (f f' : Fin s → ℕ), (∀ j, f j < B) → (∀ j, f' j < B) →
    ∑ j, f j * B ^ (j : ℕ) = ∑ j, f' j * B ^ (j : ℕ) → f = f'
  | 0, f, f', _, _, _ => funext fun j => j.elim0
  | s + 1, f, f', hf, hf', h => by
    have htail : ∀ f : Fin (s + 1) → ℕ, ∑ j, f j * B ^ (j : ℕ) = f 0 + B * ∑ j : Fin s, f j.succ * B ^ (j : ℕ) :=
      fun f => by
        rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by rw [Fin.val_succ, pow_succ]; ring
    rw [htail f, htail f'] at h
    have h0 : f 0 = f' 0 := by
      have := congrArg (· % B) h
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0), Nat.mod_eq_of_lt (hf' 0)] using this
    rw [h0] at h
    have h_prod_bound_2 := base_rep_injective hB (fun j : Fin s => f j.succ) (fun j : Fin s => f' j.succ) (fun j => hf j.succ)
      (fun j => hf' j.succ) (Nat.eq_of_mul_eq_mul_left hB (Nat.add_left_cancel h))
    funext j
    exact Fin.cases h0 (fun j => congrFun h_prod_bound_2 j) j

variable {σ : Type} [Fintype σ]

def multideg_to_nat_eval (B : ℕ) (m : σ →₀ ℕ) : ℕ := ∑ i, m i * B ^ (Fintype.equivFin σ i : ℕ)

def mv_to_poly_eval (A : Type) [CommRing A] (B : ℕ) : MvPolynomial σ A →ₐ[A] Polynomial A :=
  aeval fun i => Polynomial.X ^ B ^ (Fintype.equivFin σ i : ℕ)

theorem mv_to_poly_eval_monomial {A : Type} [CommRing A] (B : ℕ) (m : σ →₀ ℕ) (a : A) :
    mv_to_poly_eval A B (monomial m a) = Polynomial.C a * Polynomial.X ^ multideg_to_nat_eval B m := by
  rw [mv_to_poly_eval, aeval_monomial, Finsupp.prod_fintype _ _ fun i => pow_zero _, multideg_to_nat_eval]
  simp_rw [← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum, Polynomial.algebraMap_eq]
  congr 2
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem multideg_to_nat_reindex (B : ℕ) (m : σ →₀ ℕ) :
    multideg_to_nat_eval B m = ∑ j, m ((Fintype.equivFin σ).symm j) * B ^ (j : ℕ) :=
  Fintype.sum_equiv (Fintype.equivFin σ) _ _ fun i => by simp

theorem multideg_to_nat_injective {B : ℕ} (hB : 0 < B) {m m' : σ →₀ ℕ} (hm : ∀ i, m i < B) (hm' : ∀ i, m' i < B)
    (h : multideg_to_nat_eval B m = multideg_to_nat_eval B m') : m = m' := by
  rw [multideg_to_nat_reindex, multideg_to_nat_reindex] at h
  have := base_rep_injective hB _ _ (fun j => hm _) (fun j => hm' _) h
  ext i
  simpa using congrFun this (Fintype.equivFin σ i)

theorem multideg_to_nat_lt_card_pow {B : ℕ} {m : σ →₀ ℕ} (hm : ∀ i, m i < B) : multideg_to_nat_eval B m < B ^ Fintype.card σ := by
  rw [multideg_to_nat_reindex]
  exact base_b_sum_bounded _ fun j => hm _

theorem mv_to_poly_coeff_at_encoded_deg {A : Type} [CommRing A] {B : ℕ} (hB : 0 < B) (p : MvPolynomial σ A)
    (hp : ∀ m ∈ p.support, ∀ i, m i < B) {m0 : σ →₀ ℕ} (hm0 : ∀ i, m0 i < B) :
    (mv_to_poly_eval A B p).coeff (multideg_to_nat_eval B m0) = p.coeff m0 := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  simp only [mv_to_poly_eval_monomial, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single m0]
  · simp
  · intro m hm kernel_nonzero
    exact if_neg fun h => kernel_nonzero (multideg_to_nat_injective hB hm0 (hp m hm) h).symm
  · intro h
    simp [notMem_support_iff.mp h]

theorem mv_to_poly_coeff_zero_outside_support {A : Type} [CommRing A] (B : ℕ) (p : MvPolynomial σ A) {n : ℕ}
    (hn : ∀ m ∈ p.support, multideg_to_nat_eval B m ≠ n) : (mv_to_poly_eval A B p).coeff n = 0 := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  simp only [mv_to_poly_eval_monomial, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
  exact Finset.sum_eq_zero fun m hm => if_neg fun h => hn m hm h.symm

theorem mv_to_poly_commutes_with_int_map {A : Type} [CommRing A] (B : ℕ) (R : MvPolynomial σ ℤ) :
    mv_to_poly_eval A B (R.map (Int.castRingHom A)) = (mv_to_poly_eval ℤ B R).map (Int.castRingHom A) := by
  induction R using MvPolynomial.induction_on with
  | C a => simp [mv_to_poly_eval]
  | add p q hp hq => simp only [map_add, hp, hq, Polynomial.map_add]
  | mul_X p i hp =>
    simp only [map_mul, hp, MvPolynomial.map_X, Polynomial.map_mul]
    simp [mv_to_poly_eval]

theorem factor_lift_with_bounded_exponents {b : ℕ} {R : MvPolynomial σ ℤ} (hR : bounded_height_number_field_structure b R)
    (r_nonneg : R ≠ 0) {P : MvPolynomial σ ℚ} (hP : P ∣ R.map (Int.castRingHom ℚ)) :
    ∃ (P' : MvPolynomial σ ℤ) (c : ℚ), c ≠ 0 ∧ P'.map (Int.castRingHom ℚ) = C c * P ∧
      bounded_height_number_field_structure ((b + 2) ^ (Fintype.card σ + 2)) P' := by
  classical
  set s := Fintype.card σ with hs
  set B := b + 1 with b_def
  have hB : 0 < B := Nat.succ_pos b
  have h_r_ne_zero_2 : R.map (Int.castRingHom ℚ) ≠ 0 := fun h =>
    r_nonneg (map_injective _ (RingHom.injective_int (Int.castRingHom ℚ)) (by simpa using h))
  obtain ⟨Q, hQ⟩ := hP
  have hP0 : P ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hQ
    exact h_r_ne_zero_2 hQ
  have h_log_height_nonneg_2 : Q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hQ
    exact h_r_ne_zero_2 hQ
  have hPdeg : P.totalDegree ≤ b := by
    have h1 := totalDegree_mul_of_isDomain hP0 h_log_height_nonneg_2
    rw [← hQ] at h1
    have h2 : (R.map (Int.castRingHom ℚ)).totalDegree ≤ b := (Finset.sup_mono (support_map_subset _ _)).trans hR.1
    omega
  have support_bounded_2 : ∀ m ∈ P.support, ∀ i, m i < B := fun m hm i =>
    Nat.lt_succ_of_le ((monomial_le_degreeOf i hm).trans ((degreeOf_le_totalDegree P i).trans hPdeg))
  have h_support_bound_3 : ∀ m ∈ R.support, ∀ i, m i < B := fun m hm i =>
    Nat.lt_succ_of_le ((monomial_le_degreeOf i hm).trans ((degreeOf_le_totalDegree R i).trans hR.1))
  set poly_eval_val := mv_to_poly_eval ℚ B P with h_kappa_exp_eq
  set mv_eval_def := mv_to_poly_eval ℤ B R with h_coeff_2
  have h_dvd_map : poly_eval_val ∣ mv_eval_def.map (Int.castRingHom ℚ) := by
    rw [h_coeff_2, ← mv_to_poly_commutes_with_int_map, hQ, map_mul]
    exact dvd_mul_right _ _
  have kernel_nonzero : ∀ {A : Type} [CommRing A] (p : MvPolynomial σ A), p ≠ 0 → (∀ m ∈ p.support, ∀ i, m i < B) →
      mv_to_poly_eval A B p ≠ 0 := fun p hp h_poly_eval_ne_zero h => by
    obtain ⟨m, hm⟩ : p.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hp)
    have hc := mv_to_poly_coeff_at_encoded_deg hB p h_poly_eval_ne_zero (h_poly_eval_ne_zero m hm)
    rw [h, Polynomial.coeff_zero] at hc
    exact mem_support_iff.mp hm hc.symm
  have h_kernel_nonzero_6 : poly_eval_val ≠ 0 := kernel_nonzero P hP0 support_bounded_2
  have h_kernel_nonzero_3 : mv_eval_def ≠ 0 := kernel_nonzero R r_nonneg h_support_bound_3
  obtain ⟨β, h_normalization_spec, hβ⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) poly_eval_val
  set q0 := IsLocalization.integerNormalization (nonZeroDivisors ℤ) poly_eval_val with hq0_def
  have beta_ne_zero_2 : (β : ℤ) ≠ 0 := nonZeroDivisors.ne_zero h_normalization_spec
  have coeff_zero_ne_zero_2 : q0 ≠ 0 := fun h => by
    rw [h, Polynomial.map_zero] at hβ
    exact h_kernel_nonzero_6 ((smul_eq_zero.mp hβ.symm).resolve_left beta_ne_zero_2)
  set q := q0.primPart with hq_def
  have q_is_primitive : q.IsPrimitive := Polynomial.isPrimitive_primPart q0
  have hcont : q0.content ≠ 0 := mt Polynomial.content_eq_zero_iff.mp coeff_zero_ne_zero_2
  have h_content_prim : q0 = Polynomial.C q0.content * q := Polynomial.eq_C_content_mul_primPart q0
  set lam : ℚ := (β : ℚ) / (q0.content : ℚ) with h_lam_exists
  have q_continuous : (q0.content : ℚ) ≠ 0 := by exact_mod_cast hcont
  have is_homogeneous_2 : lam ≠ 0 := div_ne_zero (by exact_mod_cast beta_ne_zero_2) q_continuous
  have coeff_characterization : ∀ k, (q.coeff k : ℚ) = lam * poly_eval_val.coeff k := fun k => by
    have h2 := congrArg (fun p => Polynomial.coeff p k) hβ
    simp only [Polynomial.coeff_map, Polynomial.coeff_smul] at h2
    rw [h_content_prim, Polynomial.coeff_C_mul, algebraMap_int_eq, eq_intCast, Int.cast_mul, zsmul_eq_mul] at h2
    rw [h_lam_exists, div_mul_eq_mul_div, eq_div_iff q_continuous]
    linear_combination h2
  have h_lifts_degree : q.map (Int.castRingHom ℚ) = Polynomial.C lam * poly_eval_val := by
    ext k
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, eq_intCast, coeff_characterization]
  have q_divides_mapped : q.map (Int.castRingHom ℚ) ∣ mv_eval_def.map (Int.castRingHom ℚ) := by
    rw [h_lifts_degree]
    exact (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr is_homogeneous_2)).mul_left_dvd.mpr h_dvd_map
  obtain ⟨S, hS⟩ := (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast q mv_eval_def q_is_primitive).mpr q_divides_mapped
  have hS0 : S ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hS
    exact h_kernel_nonzero_3 hS
  set D := q.natDegree with hD
  have h_discr_lt_one : D < B ^ s := by
    have h1 : D ≤ mv_eval_def.natDegree := Polynomial.natDegree_le_of_dvd ⟨S, hS⟩ h_kernel_nonzero_3
    have h2 : mv_eval_def.natDegree < B ^ s := by
      by_contra! independent_on_Z
      apply Polynomial.leadingCoeff_ne_zero.mpr h_kernel_nonzero_3
      refine mv_to_poly_coeff_zero_outside_support B R fun m hm heq => ?_
      have := multideg_to_nat_lt_card_pow (h_support_bound_3 m hm)
      rw [← hs] at this
      omega
    omega
  set bounded_degree_nonvanishing : Polynomial ℂ := mv_eval_def.map (Int.castRingHom ℂ) with index_membership
  have support_subset_image : bounded_degree_nonvanishing.support ⊆ R.support.image (multideg_to_nat_eval B) := fun n hn => by
    by_contra hni
    apply Polynomial.mem_support_iff.mp hn
    rw [index_membership, Polynomial.coeff_map, mv_to_poly_coeff_zero_outside_support B R fun m hm heq => hni (Finset.mem_image.mpr ⟨m, hm, heq⟩),
      map_zero]
  have h_card_bound_32 : (∑ m ∈ R.support, |(R.coeff m : ℝ)|) ≤ 2 ^ b := by
    have := hR.2
    have hcast : ((∑ m ∈ R.support, (R.coeff m).natAbs : ℕ) : ℝ) ≤ 2 ^ b := by exact_mod_cast this
    simpa [Nat.cast_sum, Nat.cast_natAbs] using hcast
  have hM : bounded_degree_nonvanishing.mahlerMeasure ≤ 2 ^ b := by
    refine (Polynomial.mahlerMeasure_le_sum_norm_coeff bounded_degree_nonvanishing).trans ?_
    rw [Polynomial.sum_def]
    refine (Finset.sum_le_sum_of_subset_of_nonneg support_subset_image fun _ _ _ => norm_nonneg _).trans ?_
    rw [Finset.sum_image fun m hm m' hm' h => multideg_to_nat_injective hB (h_support_bound_3 m hm) (h_support_bound_3 m' hm') h]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun m hm => ?_)) h_card_bound_32
    rw [index_membership, Polynomial.coeff_map, h_coeff_2, mv_to_poly_coeff_at_encoded_deg hB R h_support_bound_3 (h_support_bound_3 m hm), eq_intCast, Complex.norm_intCast]
  have h_forall_f : (∑ k ∈ Finset.range (D + 1), |(q.coeff k : ℝ)|) ≤ 2 ^ D * 2 ^ b := by
    calc (∑ k ∈ Finset.range (D + 1), |(q.coeff k : ℝ)|) ≤ ∑ k ∈ Finset.range (D + 1), (D.choose k : ℝ) * 2 ^ b :=
          Finset.sum_le_sum fun k _ => by
            have h := Polynomial.norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure k
              (q.map (Int.castRingHom ℂ)) (S.map (Int.castRingHom ℂ)) (Polynomial.one_le_mahlerMeasure_of_ne_zero hS0)
            rw [← Polynomial.map_mul, ← hS, ← index_membership,
              Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _), Polynomial.coeff_map, eq_intCast,
              Complex.norm_intCast] at h
            exact h.trans (mul_le_mul_of_nonneg_left hM (by positivity))
      _ = 2 ^ D * 2 ^ b := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose D
  obtain ⟨P', h_p_def⟩ : ∃ P' : MvPolynomial σ ℤ, P' = ∑ m ∈ P.support, monomial m (q.coeff (multideg_to_nat_eval B m)) :=
    ⟨_, rfl⟩
  have coeff_eq_ite : ∀ m, P'.coeff m = if m ∈ P.support then q.coeff (multideg_to_nat_eval B m) else 0 := fun m => by
    simp only [h_p_def, coeff_sum, coeff_monomial]
    exact Finset.sum_ite_eq' _ _ _
  have h_support_subset_7 : P'.support ⊆ P.support := fun m hm => by
    by_contra h
    exact mem_support_iff.mp hm (by rw [coeff_eq_ite, if_neg h])
  refine ⟨P', lam, is_homogeneous_2, ?_, ⟨?_, ?_⟩⟩
  · ext m
    rw [coeff_map, coeff_eq_ite, coeff_C_mul]
    split_ifs with hm
    · rw [eq_intCast, coeff_characterization, h_kappa_exp_eq, mv_to_poly_coeff_at_encoded_deg hB P support_bounded_2 (support_bounded_2 m hm)]
    · rw [map_zero, notMem_support_iff.mp hm, mul_zero]
  · refine (Finset.sup_mono h_support_subset_7).trans (hPdeg.trans ?_)
    exact (Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)
  ·
    have hinj : Set.InjOn (multideg_to_nat_eval B) P'.support := fun m hm m' hm' h =>
      multideg_to_nat_injective hB (support_bounded_2 m (h_support_subset_7 hm)) (support_bounded_2 m' (h_support_subset_7 hm')) h
    have h_zero_locus_prop : P'.support.image (multideg_to_nat_eval B) ⊆ Finset.range (D + 1) := fun k hk => by
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
      have hc : q.coeff (multideg_to_nat_eval B m) ≠ 0 := by
        have := mem_support_iff.mp hm
        rwa [coeff_eq_ite, if_pos (h_support_subset_7 hm)] at this
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero hc))
    have logHeight_nat_bound : ∑ m ∈ P'.support, (P'.coeff m).natAbs ≤ ∑ k ∈ Finset.range (D + 1), (q.coeff k).natAbs := by
      calc ∑ m ∈ P'.support, (P'.coeff m).natAbs = ∑ m ∈ P'.support, (q.coeff (multideg_to_nat_eval B m)).natAbs :=
            Finset.sum_congr rfl fun m hm => by rw [coeff_eq_ite, if_pos (h_support_subset_7 hm)]
        _ = ∑ k ∈ P'.support.image (multideg_to_nat_eval B), (q.coeff k).natAbs := (Finset.sum_image (f := fun k => (q.coeff k).natAbs) (s := P'.support) (g := multideg_to_nat_eval B) hinj).symm
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg h_zero_locus_prop fun _ _ _ => Nat.zero_le _
    have coeff_natabs_sum : ∑ k ∈ Finset.range (D + 1), (q.coeff k).natAbs ≤ 2 ^ D * 2 ^ b := by
      have h1 : ((∑ k ∈ Finset.range (D + 1), (q.coeff k).natAbs : ℕ) : ℝ) ≤ ((2 ^ D * 2 ^ b : ℕ) : ℝ) := by
        push_cast
        simpa [Nat.cast_natAbs] using h_forall_f
      exact Nat.cast_le.mp h1
    have exp_nilpotent_intertiner : D + b ≤ (b + 2) ^ (s + 2) := by
      have h3 : B ^ s ≤ (b + 2) ^ s := Nat.pow_le_pow_left (by omega) s
      have h4 : 1 ≤ (b + 2) ^ s := Nat.one_le_pow _ _ (by omega)
      have h5 : (b + 2) ^ (s + 2) = (b + 2) ^ s * (b + 2) ^ 2 := by ring
      rw [h5]
      have reduction_coordinate_height_dichotomy : D + b ≤ (b + 2) ^ s + b := by omega
      refine reduction_coordinate_height_dichotomy.trans ?_
      have h7 : b ≤ (b + 2) ^ s * b := Nat.le_mul_of_pos_left b h4
      nlinarith [h7, h4]
    calc ∑ m ∈ P'.support, (P'.coeff m).natAbs ≤ 2 ^ D * 2 ^ b := logHeight_nat_bound.trans coeff_natabs_sum
      _ = 2 ^ (D + b) := (pow_add 2 D b).symm
      _ ≤ 2 ^ ((b + 2) ^ (s + 2)) := Nat.pow_le_pow_right (by norm_num) exp_nilpotent_intertiner

end valuation_height_bounds_4.derivation_height_main.bounded_height_integral_dependence
