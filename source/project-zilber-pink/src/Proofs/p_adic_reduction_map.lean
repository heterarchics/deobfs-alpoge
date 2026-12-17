import Proofs.nilpotent_exponential_lattice

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
open Matrix data_bundle_almost_complex_lattice_automorphic
open frobenius_lift_framework (OpSubgroupStructure Eqv map_int_to_rat is_clearable_by_scaling)
variable {p n : ℕ}
abbrev primes_neq_p (p : ℕ) := {q : Nat.Primes // q.1 ≠ p}
def to_rat_alg_hom (p : ℕ) : ℚ →+* contraction_like_map p := Pi.ringHom fun _ => Rat.castHom _
theorem map_eq_cast_ring_hom_map (α : sq_matrix n ℚ) : semiconj_map p α = (to_rat_alg_hom p).mapMatrix α := rfl
theorem map_preserves_multiplication_p_adic_valuation_galois_2 (α β : sq_matrix n ℚ) : semiconj_map p (α * β) = semiconj_map p α * semiconj_map p β := map_mul (to_rat_alg_hom p).mapMatrix α β
theorem map_preserves_one_p_adic_valuation_galois_2 : semiconj_map p (1 : sq_matrix n ℚ) = 1 := map_one (to_rat_alg_hom p).mapMatrix
theorem map_pow_eq_pow_p_adic_valuation_galois_2_3 (α : sq_matrix n ℚ) (k : ℕ) : semiconj_map p (α ^ k) = semiconj_map p α ^ k := map_pow (to_rat_alg_hom p).mapMatrix α k
theorem map_sub_eq_sub_map (α β : sq_matrix n ℚ) : semiconj_map p (α - β) = semiconj_map p α - semiconj_map p β := map_sub (to_rat_alg_hom p).mapMatrix α β
theorem map_smul_compat_p_adic_valuation_galois_2 (α : sq_matrix n ℚ) (x : vec_2 n ℚ) : semiconj_map p α *ᵥ combined_param p x = combined_param p (α *ᵥ x) :=
  funext fun i => (RingHom.map_mulVec (to_rat_alg_hom p) α x i).symm
theorem reduction_type_nonempty (p : ℕ) : Nonempty (primes_neq_p p) := by
  obtain ⟨q, h, hq⟩ := Nat.exists_infinite_primes (p + 1)
  exact ⟨⟨⟨q, hq⟩, fun e => by simp only at e; omega⟩⟩
theorem lift_injective_p_adic_valuation_galois_2 : Function.Injective (to_rat_alg_hom p) := fun _ _ h => (reduction_type_nonempty p).elim fun q => Rat.cast_injective (congrFun h q)
theorem embedding_rat_injective : Function.Injective (semiconj_map p : sq_matrix n ℚ → _) := Matrix.map_injective lift_injective_p_adic_valuation_galois_2
theorem reduce_injective_p_adic_valuation_galois_2 : Function.Injective (combined_param p : vec_2 n ℚ → _) := fun _ _ h => funext fun i => lift_injective_p_adic_valuation_galois_2 (congrFun h i)
theorem mul_integral_extension_automorphism_2 (A B : sq_matrix n ℤ) : map_int_to_rat (A * B) = map_int_to_rat A * map_int_to_rat B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem int_map_pow_eq_pow (A : sq_matrix n ℤ) (k : ℕ) : map_int_to_rat (A ^ k) = map_int_to_rat A ^ k := map_pow (Int.castRingHom ℚ).mapMatrix A k
def norm_bounded_by_p_adic_valuation_galois_2 (q : primes_neq_p p) (r : ℝ) (a : sq_matrix n (contraction_like_map p)) : Prop := ∀ i j, ‖a i j q‖ ≤ r
variable {q : primes_neq_p p} {r s : ℝ} {a b a' b' : sq_matrix n (contraction_like_map p)} {M : ℕ}
theorem norm_bounded_by_p_adic_valuation_galois_2.mul (h : norm_bounded_by_p_adic_valuation_galois_2 q r a) (h' : norm_bounded_by_p_adic_valuation_galois_2 q s b) (hr : 0 ≤ r) (hs : 0 ≤ s) : norm_bounded_by_p_adic_valuation_galois_2 q (r * s) (a * b) := fun i j => by
  rw [Matrix.mul_apply, Finset.sum_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hr hs) fun k _ =>
    (norm_mul _ _).trans_le (mul_le_mul (h i k) (h' k j) (norm_nonneg _) hr)
theorem norm_bounded_by_p_adic_valuation_galois_2.add (h : norm_bounded_by_p_adic_valuation_galois_2 q r a) (h' : norm_bounded_by_p_adic_valuation_galois_2 q r b) : norm_bounded_by_p_adic_valuation_galois_2 q r (a + b) := fun i j =>
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h i j) (h' i j))
theorem norm_bounded_by_p_adic_valuation_galois_2.neg_2 (h : norm_bounded_by_p_adic_valuation_galois_2 q r a) : norm_bounded_by_p_adic_valuation_galois_2 q r (-a) := fun i j => (norm_neg _).trans_le (h i j)
theorem norm_bounded_by_p_adic_valuation_galois_2.mono (h : norm_bounded_by_p_adic_valuation_galois_2 q r a) (e : r ≤ s) : norm_bounded_by_p_adic_valuation_galois_2 q s a := fun i j => (h i j).trans e
theorem norm_bounded_by_p_adic_valuation_galois_2.symm (h : norm_bounded_by_p_adic_valuation_galois_2 q r (a - b)) : norm_bounded_by_p_adic_valuation_galois_2 q r (b - a) := neg_sub a b ▸ h.neg_2
theorem norm_bounded_by_p_adic_valuation_galois_2.trans (h : norm_bounded_by_p_adic_valuation_galois_2 q r (a - b)) (h' : norm_bounded_by_p_adic_valuation_galois_2 q r (b - b')) : norm_bounded_by_p_adic_valuation_galois_2 q r (a - b') := sub_add_sub_cancel a b b' ▸ h.add h'
theorem int_reduction_norm_bounded (A : sq_matrix n ℤ) : norm_bounded_by_p_adic_valuation_galois_2 q 1 (semiconj_map p (map_int_to_rat A)) := fun i j =>
  (congrArg norm (Rat.cast_intCast (A i j))).trans_le (IsUltrametricDist.norm_intCast_le_one _ _)
theorem rho_identity_quotient_lift_trivial : norm_bounded_by_p_adic_valuation_galois_2 q 1 (1 : sq_matrix n (contraction_like_map p)) := by
  have := int_reduction_norm_bounded (q := q) (1 : sq_matrix n ℤ)
  rwa [map_int_to_rat, Matrix.map_one _ Int.cast_zero Int.cast_one, map_preserves_one_p_adic_valuation_galois_2] at this
theorem norm_bounded_by_p_adic_valuation_galois_2.hasDeriv_mul_eventuallyEq (h : norm_bounded_by_p_adic_valuation_galois_2 q 1 a) (h' : norm_bounded_by_p_adic_valuation_galois_2 q 1 b) : norm_bounded_by_p_adic_valuation_galois_2 q 1 (a * b) := one_mul (1 : ℝ) ▸ h.mul h' one_pos.le one_pos.le
theorem norm_bounded_by_p_adic_valuation_galois_2.pow (h : norm_bounded_by_p_adic_valuation_galois_2 q 1 a) (k : ℕ) : norm_bounded_by_p_adic_valuation_galois_2 q 1 (a ^ k) := by
  induction k with
  | zero => exact pow_zero a ▸ rho_identity_quotient_lift_trivial
  | succ k ih => exact pow_succ a k ▸ ih.hasDeriv_mul_eventuallyEq h
theorem norm_bounded_by_p_adic_valuation_galois_2.sandwich_mul_distrib (h : norm_bounded_by_p_adic_valuation_galois_2 q r (a - a')) (h' : norm_bounded_by_p_adic_valuation_galois_2 q r (b - b')) (hr : 0 ≤ r) (ha : norm_bounded_by_p_adic_valuation_galois_2 q 1 a) (hb : norm_bounded_by_p_adic_valuation_galois_2 q 1 b') :
    norm_bounded_by_p_adic_valuation_galois_2 q r (a * b - a' * b') := by
  rw [show a * b - a' * b' = a * (b - b') + (a - a') * b' by noncomm_ring]
  exact (one_mul r ▸ ha.mul h' one_pos.le hr).add (mul_one r ▸ h.mul hb hr one_pos.le)
theorem integral_zero_diff (hr : 0 ≤ r) : norm_bounded_by_p_adic_valuation_galois_2 q r (a - a) := fun i j => by simpa using hr
theorem norm_bounded_by_p_adic_valuation_galois_2.integral_pow_diff (h : norm_bounded_by_p_adic_valuation_galois_2 q r (a - a')) (hr : 0 ≤ r) (ha : norm_bounded_by_p_adic_valuation_galois_2 q 1 a) (ha' : norm_bounded_by_p_adic_valuation_galois_2 q 1 a') (k : ℕ) : norm_bounded_by_p_adic_valuation_galois_2 q r (a ^ k - a' ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact integral_zero_diff hr
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.sandwich_mul_distrib h hr (ha.pow k) ha'
theorem equiv_iff_valuation : p_adic_approximation_p_adic_valuation_galois_2 M a b ↔ ∀ q : primes_neq_p p, norm_bounded_by_p_adic_valuation_galois_2 q ‖(M : ℚ_[q.1.1])‖ (a - b) := ⟨fun h q i j => h i j q, fun h i j q => h q i j⟩
theorem nat_le_pow_T (q : primes_neq_p p) (M : ℕ) : ‖(M : ℚ_[q.1.1])‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ M
theorem norm_monotone_divisibility (q : primes_neq_p p) {M' : ℕ} (h : M ∣ M') : ‖(M' : ℚ_[q.1.1])‖ ≤ ‖(M : ℚ_[q.1.1])‖ := by
  obtain ⟨k, rfl⟩ := h
  rw [Nat.cast_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (nat_le_pow_T q k)
theorem norm_bounded_by_p_adic_valuation_galois_2.integral_of_close_and_integral (h : norm_bounded_by_p_adic_valuation_galois_2 q r (a - b)) (hr : r ≤ 1) (hb : norm_bounded_by_p_adic_valuation_galois_2 q 1 b) : norm_bounded_by_p_adic_valuation_galois_2 q 1 a := sub_add_cancel a b ▸ (h.mono hr).add hb
theorem structure_good_function.int {u : ℕ → sq_matrix n ℤ} (h : structure_good_function u a) : norm_bounded_by_p_adic_valuation_galois_2 q 1 a :=
  (equiv_iff_valuation.1 (h 1 one_pos (Nat.coprime_one_left p)) q).symm.integral_of_close_and_integral (nat_le_pow_T q 1) (int_reduction_norm_bounded _)
theorem norm_le_one_denominator_coprime {x : ℚ} (h : ‖(x : ℚ_[q.1.1])‖ ≤ 1) : ¬ q.1.1 ∣ x.den := fun e => by
  have h1 : ‖((x.num : ℤ) : ℚ_[q.1.1])‖ < 1 := by
    rw [← Rat.cast_intCast, ← Rat.mul_den_eq_num, Rat.cast_mul, norm_mul, Rat.cast_natCast]
    refine (mul_le_of_le_one_left (norm_nonneg _) h).trans_lt ?_
    exact_mod_cast (Padic.norm_intCast_lt_one_iff (k := (x.den : ℤ))).2 (Int.natCast_dvd_natCast.2 e)
  exact q.1.2.one_lt.ne' (Nat.eq_one_of_dvd_coprimes x.reduced
    (Int.natCast_dvd.1 (Padic.norm_intCast_lt_one_iff.1 h1)) e)
theorem integral_clearing_denominators (S : Set (primes_neq_p p)) (hM : 0 < M) {α : sq_matrix n ℚ} (h : ∀ q ∈ S, norm_bounded_by_p_adic_valuation_galois_2 q ‖(M : ℚ_[q.1.1])‖ (semiconj_map p α)) :
    ∃ (d : ℕ) (A : sq_matrix n ℤ), 0 < d ∧ (∀ q ∈ S, ¬ q.1.1 ∣ d) ∧ (d : ℚ) • α = (M : ℚ) • map_int_to_rat A := by
  have h0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have h1 : ∀ i : Fin n × Fin n, ∃ k, ∏ j : Fin n × Fin n, (α j.1 j.2 / M).den = (α i.1 i.2 / M).den * k := fun i =>
    Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  choose k hk using h1
  refine ⟨_, .of fun i j => (α i j / M).num * k (i, j), Finset.prod_pos fun (j : Fin n × Fin n) (_ : j ∈ Finset.univ) => (α j.1 j.2 / M).den_pos, fun q hq e => ?_,
    Matrix.ext fun i j => ?_⟩
  · obtain ⟨j, -, e⟩ := (Prime.dvd_finset_prod_iff q.1.2.prime _).1 e
    refine norm_le_one_denominator_coprime ?_ e
    rw [Rat.cast_div, norm_div, Rat.cast_natCast]
    exact div_le_one_of_le₀ (h q hq j.1 j.2) (norm_nonneg _)
  · rw [hk (i, j)]
    simp only [map_int_to_rat, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, of_apply, Int.cast_mul, Int.cast_natCast, Nat.cast_mul,
      ← Rat.mul_den_eq_num]
    field_simp
theorem equiv_from_data {α β : sq_matrix n ℚ} (hM : 0 < M) (h : p_adic_approximation_p_adic_valuation_galois_2 M (semiconj_map p α) (semiconj_map p β)) : Eqv p M α β := by
  obtain ⟨d, A, h0, h1, h2⟩ := integral_clearing_denominators Set.univ hM (α := α - β) fun q _ => map_sub_eq_sub_map α β ▸ equiv_iff_valuation.1 h q
  refine ⟨d.primeFactorsList.length, A, ?_⟩
  rw [← Nat.cast_pow, ← Nat.eq_prime_pow_of_unique_prime_dvd h0.ne' fun {l} hl e => by_contra fun e' =>
    h1 ⟨⟨l, hl⟩, e'⟩ trivial e, h2]
theorem p_is_nonunit (hp : p.Prime) (q : primes_neq_p p) : ‖(p : ℚ_[q.1.1])‖ = 1 := (nat_le_pow_T q p).antisymm (not_lt.1 fun h => q.2
  ((Nat.prime_dvd_prime_iff_eq q.1.2 hp).1 (Int.natCast_dvd_natCast.1 (Padic.norm_intCast_lt_one_iff.1 (by exact_mod_cast h)))))
theorem equiv_of_eqv (hp : p.Prime) {α β : sq_matrix n ℚ} (h : Eqv p M α β) : p_adic_approximation_p_adic_valuation_galois_2 M (semiconj_map p α) (semiconj_map p β) := fun i j q => by
  obtain ⟨k, A, e⟩ := h
  have := congrArg (fun x : ℚ => ‖(x : ℚ_[q.1.1])‖) (congrFun (congrFun e i) j)
  simp only [map_int_to_rat, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, norm_mul, norm_pow, p_is_nonunit hp q,
    one_pow, one_mul, Rat.cast_intCast] at this
  rw [← map_sub_eq_sub_map]
  exact this.trans_le (mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _))
theorem eqv_implies_congruent_mod {A B : sq_matrix n ℤ} (hM : 0 < M) (hc : M.Coprime p) (h : p_adic_approximation_p_adic_valuation_galois_2 M (semiconj_map p (map_int_to_rat A)) (semiconj_map p (map_int_to_rat B))) : congruent_mod_n M A B := fun i j => by
  obtain ⟨k, Z, e⟩ := equiv_from_data hM h
  have := congrFun (congrFun e i) j
  simp only [map_int_to_rat, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Matrix.sub_apply] at this
  refine (Nat.isCoprime_iff_coprime.2 (hc.pow_right k)).dvd_of_dvd_mul_left ⟨Z i j, ?_⟩
  rw [Matrix.sub_apply]
  exact_mod_cast this
theorem prime_gt_three_implies_equal (hp : p.Prime) (h3 : 3 < p) (h : ∀ M, OpSubgroupStructure p M → p_adic_approximation_p_adic_valuation_galois_2 M a b) : a = b := by
  refine sub_eq_zero.1 (Matrix.ext fun i j => funext fun q => norm_le_zero_iff.1 ?_)
  refine ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Padic.norm_p_lt_one (p := q.1.1))) fun k => ?_
  refine (h (3 * q.1.1 ^ k) ⟨Nat.mul_pos three_pos (pow_pos q.1.2.pos k), dvd_mul_right _ _,
    Nat.Coprime.mul_left ((Nat.coprime_primes Nat.prime_three hp).2 h3.ne) (((Nat.coprime_primes q.1.2 hp).2 q.2).pow_left k)⟩
    i j q).trans ((norm_monotone_divisibility q (dvd_mul_left _ 3)).trans_eq ?_)
  rw [Nat.cast_pow, norm_pow]

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
