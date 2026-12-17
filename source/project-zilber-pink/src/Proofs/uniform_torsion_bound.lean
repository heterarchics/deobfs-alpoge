import Proofs.galois_valuation_approximation

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.expressible_by_small_shifted_circuit.arithmetic_data_structure_arithmetic_galois_representation_data
open Matrix Polynomial
open Top (filtration_structure_filtration_weight_decomposition)

theorem sign_type_int_pair {A : Type} [Ring A] (t : A) (q : ℕ) : ∃ s, (1 + t) ^ q = 1 + q * t + t * t * s := by
  induction q with
  | zero => exact ⟨0, by simp⟩
  | succ q ih =>
    obtain ⟨s, e⟩ := ih
    exact ⟨q + s + s * t, by rw [pow_succ, e, Nat.cast_succ, mul_add (t * t), mul_add (t * t), ← (Nat.cast_commute q (t * t)).eq]; noncomm_ring⟩
theorem lift_equiv {A : Type} [Monoid A] (S : Submonoid A) (h : ∀ q : ℕ, q.Prime → ∀ z ∈ S, z ^ q = 1 → z = 1) (e : ℕ) (e0 : e ≠ 0) :
    ∀ z ∈ S, z ^ e = 1 → z = 1 := by
  induction e using induction_on_primes with
  | zero => exact (e0 rfl).elim
  | one => exact fun z _ k => (pow_one z).symm.trans k
  | prime_mul q a p ih => exact fun z m k => ih (right_ne_zero_of_mul e0) z m (h q p _ (S.pow_mem m a) (by rwa [← pow_mul, mul_comm]))
theorem level3_element_fixes_z {d r : ℕ} [hr : Fact r.Prime] {M : sq_matrix d ℤ_[r]} {e : ℕ} (e0 : e ≠ 0) (h : M ^ e = 1) {N : ℕ} (l : (r ^ 2) ^ (d * d) ≤ N) :
    M ^ N.factorial = 1 := by
  let π := (PadicInt.toZModPow (p := r) 2).mapMatrix (m := Fin d)
  have dvd_map : ∀ (k : ℕ) (x : ℤ_[r]), PadicInt.toZModPow k x = 0 ↔ (r : ℤ_[r]) ^ k ∣ x := fun k x => by
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  refine lift_equiv (MonoidHom.mker π) (fun q p z m k => ?_) e e0 _ ?_ (by rw [pow_right_comm, h, one_pow])
  · obtain ⟨s, b⟩ := sign_type_int_pair (z - 1) q
    rw [add_sub_cancel, k, add_assoc, left_eq_add] at b
    have a : ∀ k i j, (r : ℤ_[r]) ^ (k + 2) ∣ (z - 1) i j := fun k => by
      induction k with
      | zero => exact fun i j => (dvd_map 2 _).1 (congrFun₂ (show π (z - 1) = 0 by rw [map_sub, map_one, sub_eq_zero]; exact m) i j)
      | succ k ih =>
        choose u hu using ih
        have t : z - 1 = (r : ℤ_[r]) ^ (k + 2) • of u := Matrix.ext hu
        intro i j
        rw [t, mul_smul_comm, smul_mul_smul_comm, smul_mul_assoc, mul_smul, ← smul_add,
          smul_eq_zero_iff_right (pow_ne_zero _ PadicInt.prime_p.ne_zero), ← nsmul_eq_mul] at b
        have c : (r : ℤ_[r]) ^ 2 ∣ q * u i j := ⟨-(r ^ k * (of u * of u * s) i j), by
          have := congrFun₂ b i j
          rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, of_apply, nsmul_eq_mul, smul_eq_mul, Matrix.zero_apply] at this
          linear_combination this⟩
        rw [hu, add_right_comm, pow_succ _ (k + 2)]
        refine mul_dvd_mul_left _ (by_contra fun n => ?_)
        have := (PadicInt.pow_p_dvd_int_iff 2 (q : ℤ)).1 (by simpa using PadicInt.prime_p.pow_dvd_of_dvd_mul_right 2 n c)
        exact hr.out.prime.not_unit (p.squarefree r (by rw [← sq]; exact_mod_cast this))
    exact sub_eq_zero.1 (Matrix.ext fun i j => PadicInt.ext_of_toZModPow.1 fun k => by
      rw [Matrix.zero_apply, map_zero, dvd_map]; exact (pow_dvd_pow _ (Nat.le_add_right k 2)).trans (a k i j))
  · obtain ⟨u, hu⟩ := IsUnit.of_pow_eq_one (show π M ^ e = 1 by rw [← map_pow, h, map_one]) e0
    obtain ⟨c, hc⟩ := Nat.dvd_factorial (Nat.card_pos (α := (sq_matrix d (ZMod (r ^ 2)))ˣ))
      ((Nat.card_le_card_of_injective _ Units.val_injective).trans (le_of_eq_of_le (by
        rw [sq_matrix, Matrix, Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin, ← pow_mul]) l))
    rw [MonoidHom.mem_mker, map_pow, ← hu, ← Units.val_pow_eq_pow_val, hc, pow_mul, pow_card_eq_one', one_pow, Units.val_one]
theorem uniform_exponent_for_p_adic_roots_of_unity (n r : ℕ) [hr : Fact r.Prime] : ∃ c, 0 < c ∧ ∀ d ≤ n, ∀ (ζ : sq_matrix d ℚ_[r]) (e : ℕ), 0 < e → ζ ^ e = 1 → ζ ^ c = 1 := by
  refine ⟨_, Nat.factorial_pos ((r ^ 2) ^ (n * n)), fun d l ζ e e0 h => ?_⟩
  have monomial_to_poly := minpoly.monic (Matrix.isIntegral ζ)
  have dvd_map : ∀ k, minpoly ℚ_[r] ζ ∣ (X ^ k - C 1 : ℤ_[r][X]).map (algebraMap _ _) ↔ ζ ^ k = 1 := fun k => by
    rw [minpoly.dvd_iff]; simp [sub_eq_zero]
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ_[r] (monic_X_pow_sub_C (1 : ℤ_[r]) e0.ne') ((dvd_map e).2 h)
  rw [monomial_to_poly.leadingCoeff, C_1, mul_one] at hm
  have inj := IsFractionRing.injective ℤ_[r] ℚ_[r]
  have h_exists_13 : m.Monic := monic_of_injective inj (hm ▸ monomial_to_poly)
  let b := (AdjoinRoot.powerBasis' h_exists_13).basis
  have k : ∀ k, ζ ^ k = 1 ↔ Algebra.leftMulMatrix b (AdjoinRoot.root m) ^ k = 1 := fun k => by
    rw [← dvd_map, ← hm, map_dvd_map _ inj h_exists_13, ← AdjoinRoot.mk_eq_zero, ← map_pow, ← map_one (Algebra.leftMulMatrix b),
      (Algebra.leftMulMatrix_injective b).eq_iff, map_sub, map_pow, AdjoinRoot.mk_X, C_1, map_one, sub_eq_zero]
  have dg : m.natDegree ≤ n := by
    rcases subsingleton_or_nontrivial ℚ_[r] with _ | _
    · exact (not_subsingleton ℚ_[r] ‹_›).elim
    rw [← natDegree_map_eq_of_injective inj, hm]
    exact ((natDegree_le_of_dvd (minpoly_dvd_charpoly ζ) ζ.charpoly_monic.ne_zero).trans_eq (by simp)).trans l
  exact (k _).2 (level3_element_fixes_z e0.ne' ((k e).1 h) (Nat.pow_le_pow_right (pow_pos hr.out.pos 2) (Nat.mul_le_mul dg dg)))
theorem jet_extension_exists : uniform_torsion_bound_p_adic := fun n r _ => let ⟨c, a, b⟩ := uniform_exponent_for_p_adic_roots_of_unity n r; ⟨c, a, b n le_rfl⟩
theorem uniform_exponent_for_power_equality_in_number_fields (D : ℕ) : ∃ w, 0 < w ∧ ∀ (L : filtration_structure_filtration_weight_decomposition) [FiniteDimensional ℚ L], Module.finrank ℚ L ≤ D → ∀ x ∈ L, ∀ y ∈ L, ∀ e, 0 < e →
    y ≠ 0 → x ^ e = y ^ e → x ^ w = y ^ w := by
  obtain ⟨w, a, b⟩ := uniform_exponent_for_p_adic_roots_of_unity D 2
  refine ⟨w, a, fun L _ l x hx y hy e e0 y0_in_domain_X h => ?_⟩
  let f := (Rat.castHom ℚ_[2]).mapMatrix.comp (Algebra.leftMulMatrix (Module.finBasis ℚ L)).toRingHom
  have inj : Function.Injective f := (Matrix.map_injective (Rat.castHom ℚ_[2]).injective).comp (Algebra.leftMulMatrix_injective _)
  have k : ∀ k, f ⟨x / y, div_mem hx hy⟩ ^ k = 1 ↔ x ^ k = y ^ k := fun k => by
    rw [← map_pow, ← map_one f, inj.eq_iff, Subtype.ext_iff, ← div_eq_one_iff_eq (pow_ne_zero k y0_in_domain_X), ← div_pow]
    rfl
  exact (k w).1 (b _ l _ e e0 ((k e).2 h))

variable {n : ℕ} {δ : sq_matrix n ℚ}
theorem divisibility_coprime_base {f : ℚ[X]} (s : f.Separable) {P : ℂ[X]} (h : ∀ a ∈ f.rootSet ℂ, P.eval a = 0) : f.map (algebraMap ℚ ℂ) ∣ P := by
  by_cases z : P = 0
  · exact z ▸ dvd_zero _
  exact (IsAlgClosed.splits _).dvd_of_roots_le_roots (Polynomial.map_ne_zero s.ne_zero) ((Multiset.le_iff_subset (nodup_roots s.map)).2
    fun a m => (mem_roots z).2 (h a (mem_rootSet'.2 (mem_aroots'.1 m))))
theorem span_covers_top {P : ℚ[X]} (h : aeval δ P = 0) {a : ℂ} (m : a ∈ scaling_factor_existence δ) : aeval a P = 0 :=
  aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd ℚ δ h) (mem_rootSet.1 m).2

end almost_complex_lattice_automorphic.expressible_by_small_shifted_circuit.arithmetic_data_structure_arithmetic_galois_representation_data
