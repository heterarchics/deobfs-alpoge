import Proofs.alg_indep_matroid_closure
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace height_chain_conjectures.bidegree_submodule
open MvPolynomial IntermediateField E291425 Matrix height_chain_conjectures.approximation_germ_main
noncomputable section
variable {κ K : Type} [Field κ] [Field K] [Algebra κ K]

theorem mod_index (a a' s : Fin 2 → K) : !![a 0, a' 0; a 1, a' 1] *ᵥ s = s 0 • a + s 1 • a' :=
  funext (Fin.forall_fin_two.2 ⟨by simp [mulVec, dotProduct, mul_comm], by simp [mulVec, dotProduct, mul_comm]⟩)
theorem computable_binary_composition_computable_function_closure_5 {S : ℕ → (Fin 2 → K) → Prop} (mono : ∀ n n' t, n ≤ n' → S n t → S n' t)
    (sum_is_type_fn : ∀ n (c : K) t, S n t → S n (c • t)) (h : ∀ n (M : Matrix (Fin 2) (Fin 2) K), M.det ≠ 0 →
      S n (M *ᵥ ![1, 0]) → S n (M *ᵥ ![0, 1]) → ¬ S n (M *ᵥ ![1, 1])) :
    ∃ M : Matrix (Fin 2) (Fin 2) K, M.det ≠ 0 ∧ ∀ n s, S n (M *ᵥ s) → s 0 * s 1 = 0 := by
  by_contra e
  push Not at e
  obtain ⟨n, a, a1, a2⟩ := e 1 (by simp)
  rw [one_mulVec] at a1
  obtain ⟨n', r, r1, r2⟩ := e !![a 0, (![0, 1] : Fin 2 → K) 0; a 1, (![0, 1] : Fin 2 → K) 1]
    (by simpa using left_ne_zero_of_mul a2)
  rw [mod_index] at r1
  have d : a 0 * (r 0 • a + r 1 • ![0, 1] : Fin 2 → K) 1 - (r 0 • a + r 1 • ![0, 1] : Fin 2 → K) 0 * a 1 = a 0 * r 1 := by
    simp; ring
  generalize (r 0 • a + r 1 • ![0, 1] : Fin 2 → K) = a' at r1 d
  have d0 := mul_ne_zero (left_ne_zero_of_mul a2) (right_ne_zero_of_mul r2)
  obtain ⟨n'', s, s1, s2⟩ := e !![a 0, a' 0; a 1, a' 1] (by rw [det_fin_two_of, d]; exact d0)
  rw [mod_index] at s1
  refine h (n + n' + n'') !![(s 0 • a) 0, (s 1 • a') 0; (s 0 • a) 1, (s 1 • a') 1] (fun z => mul_ne_zero s2 d0 ?_) ?_ ?_ ?_
  · rw [det_fin_two_of] at z
    simp only [Pi.smul_apply, smul_eq_mul] at z
    linear_combination z - s 0 * s 1 * d
  all_goals rw [mod_index]
  · simpa using mono _ _ _ (by omega) (sum_is_type_fn _ (s 0) _ a1)
  · simpa using mono _ _ _ (by omega) (sum_is_type_fn _ (s 1) _ r1)
  · simpa using mono _ _ _ (by omega) s1

variable [IsAlgClosed K] [CharZero K]
theorem prime_ideal_membership_via_zeros {σ : Type} [Finite σ] {A B : MvPolynomial σ K} (h : ∀ y, eval y A = 0 → eval y B = 0) : ∃ n, A ∣ B ^ n := by
  obtain ⟨n, hn⟩ : B ∈ (Ideal.span {A}).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K), mem_vanishingIdeal_iff]
    exact fun x hx => h x (hx A (Ideal.subset_span rfl))
  exact ⟨n, Ideal.mem_span_singleton.1 hn⟩
theorem to_fin_conversion {σ : Type} {i : σ} {A B : MvPolynomial σ K} (hB : ¬ X i ∣ B) (hA : X i ∣ A) (k : ℕ)
    (h : X i ^ k ∣ pderiv i A * B - A * pderiv i B) : X i ^ (k + 1) ∣ A := by
  induction k with
  | zero => simpa using hA
  | succ k ih =>
    obtain ⟨R, rfl⟩ := ih ((pow_dvd_pow _ k.le_succ).trans h)
    have e : pderiv i (X i ^ (k + 1) * R) * B - X i ^ (k + 1) * R * pderiv i B
        = X i ^ k * (C ((k + 1 : ℕ) : K) * (R * B)) + X i ^ (k + 1) * (pderiv i R * B - R * pderiv i B) := by
      rw [pderiv_mul, pderiv_pow, pderiv_X_self, map_natCast, Nat.add_sub_cancel]; ring
    rw [e, dvd_add_left (dvd_mul_right _ _), pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ (X_ne_zero i)),
      ((Nat.cast_ne_zero.2 k.succ_ne_zero : ((k + 1 : ℕ) : K) ≠ 0).isUnit.map C).dvd_mul_left] at h
    rw [pow_succ]
    exact mul_dvd_mul_left _ ((X_prime.dvd_or_dvd h).resolve_right hB)
theorem wronskian_divisibility_by_gcd (Ψ : homogeneous_injective_system K 1) : ∀ i, Ψ.to_matrix ∣ pderiv i (Ψ.F 0) * Ψ.F 1 - Ψ.F 0 * pderiv i (Ψ.F 1) := by
  have e : ∀ r, X 0 * pderiv 0 (Ψ.F r) + X 1 * pderiv 1 (Ψ.F r) = C (Ψ.d : K) * Ψ.F r := fun r =>
    (Fin.sum_univ_two fun i => X i * pderiv i (Ψ.F r)).symm.trans
      ((Ψ.hom r).sum_X_mul_pderiv.trans (by rw [nsmul_eq_mul, map_natCast]))
  have j : Ψ.to_matrix = pderiv 0 (Ψ.F 0) * pderiv 1 (Ψ.F 1) - pderiv 1 (Ψ.F 0) * pderiv 0 (Ψ.F 1) := det_fin_two _
  have u : IsUnit (C (Ψ.d : K) : hermitian_complex_structure K 1) := (Nat.cast_ne_zero.2 Ψ.d_pos.ne' : (Ψ.d : K) ≠ 0).isUnit.map C
  have a : C (Ψ.d : K) * (pderiv 0 (Ψ.F 0) * Ψ.F 1 - Ψ.F 0 * pderiv 0 (Ψ.F 1)) = Ψ.to_matrix * X 1 := by
    linear_combination pderiv 0 (Ψ.F 1) * e 0 - pderiv 0 (Ψ.F 0) * e 1 - X 1 * j
  have b : C (Ψ.d : K) * (pderiv 1 (Ψ.F 0) * Ψ.F 1 - Ψ.F 0 * pderiv 1 (Ψ.F 1)) = Ψ.to_matrix * -X 0 := by
    linear_combination pderiv 1 (Ψ.F 1) * e 0 - pderiv 1 (Ψ.F 0) * e 1 + X 0 * j
  exact Fin.forall_fin_two.2 ⟨u.dvd_mul_left.1 ⟨_, a⟩, u.dvd_mul_left.1 ⟨_, b⟩⟩
theorem wronskian_degree_bound_and_factorization (Ψ : homogeneous_injective_system K 1) (i : Fin (1 + 1)) (a : Fin 2 → K) (a0 : a ≠ 0) (forall_measurable : a i = 0)
    (ha : ∀ y : Fin 2 → K, y i = 0 → ∃ c : K, y = c • a) (k : ℕ) (h : X i ^ k ∣ Ψ.to_matrix) : k < Ψ.d ∧ (Ψ.d ≤ k + 1 →
      ∃ c ≠ 0, ∀ s, Ψ.primrec_fst_of_tuple a 1 * Ψ.primrec_fst_of_tuple s 0 - Ψ.primrec_fst_of_tuple a 0 * Ψ.primrec_fst_of_tuple s 1 = c * s i ^ Ψ.d) := by
  obtain ⟨v, ratio_le_sum_cross⟩ : ∃ v, v = Ψ.primrec_fst_of_tuple a := ⟨_, rfl⟩
  have v0 : v ≠ 0 := ratio_le_sum_cross ▸ Ψ.eval_nonzero a0
  obtain ⟨r, hr⟩ := Function.ne_iff.1 v0
  have ev : ∀ s, eval s (C (v 1) * Ψ.F 0 - C (v 0) * Ψ.F 1) = v 1 * Ψ.primrec_fst_of_tuple s 0 - v 0 * Ψ.primrec_fst_of_tuple s 1 := fun s => by
    rw [map_sub, map_mul, map_mul, eval_C, eval_C]; rfl
  have e_two_arg_function : C (v 1) * Ψ.F 0 - C (v 0) * Ψ.F 1 ≠ 0 := fun z => v0 (by
    have := (map_eq_zero_iff _ Ψ.pull_map_injective).1 (show Ψ.pull (C (v 1) * X 0 - C (v 0) * X 1) = 0 by
      simpa [homogeneous_injective_system.pull] using z)
    exact funext (Fin.forall_fin_two.2
      ⟨by simpa using congrArg (eval ![0, 1]) this, by simpa using congrArg (eval ![1, 0]) this⟩))
  have w : ∀ r, pderiv i (C (v 1) * Ψ.F 0 - C (v 0) * Ψ.F 1) * Ψ.F r - (C (v 1) * Ψ.F 0 - C (v 0) * Ψ.F 1) * pderiv i (Ψ.F r)
      = (pderiv i (Ψ.F 0) * Ψ.F 1 - Ψ.F 0 * pderiv i (Ψ.F 1)) * C (v r) := by
    rw [map_sub, pderiv_C_mul, pderiv_C_mul]
    exact Fin.forall_fin_two.2 ⟨by ring, by ring⟩
  obtain ⟨n, d⟩ := prime_ideal_membership_via_zeros (A := X i) (B := C (v 1) * Ψ.F 0 - C (v 0) * Ψ.F 1) fun y hy => by
    obtain ⟨c, rfl⟩ := ha y ((eval_X i).symm.trans hy)
    rw [ev, Ψ.lin_map_smul, ← ratio_le_sum_cross, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring
  obtain ⟨R, e⟩ := to_fin_conversion (B := Ψ.F r) (fun ⟨R, e⟩ => hr (by rw [ratio_le_sum_cross, homogeneous_injective_system.primrec_fst_of_tuple, e, map_mul, aeval_X, forall_measurable, zero_mul, Pi.zero_apply]))
    (X_prime.dvd_of_dvd_pow d) k (h.trans (by rw [w]; exact (wronskian_divisibility_by_gcd Ψ i).mul_right _))
  have cross_ratio_field := right_ne_zero_of_mul (e ▸ e_two_arg_function)
  have g := (((Ψ.hom 0).C_mul (v 1)).sub ((Ψ.hom 1).C_mul (v 0))).totalDegree e_two_arg_function
  rw [e, totalDegree_mul_of_isDomain (pow_ne_zero _ (X_ne_zero i)) cross_ratio_field, totalDegree_X_pow] at g
  refine ⟨by omega, fun l => ?_⟩
  obtain ⟨c, rfl⟩ : ∃ c, R = C c := ⟨_, totalDegree_eq_zero_iff_eq_C.1 (by omega)⟩
  exact ⟨c, fun z => cross_ratio_field (by rw [z, C_0]), fun s => by
    rw [← ratio_le_sum_cross, ← ev, e, map_mul, map_pow, eval_X, eval_C, mul_comm, show Ψ.d = k + 1 by omega]⟩
theorem step_integral (Ψ : homogeneous_injective_system K 1) (h : ∀ s, eval s Ψ.to_matrix = 0 → s 0 * s 1 = 0) :
    ∃ M : Matrix (Fin 2) (Fin 2) K, M.det ≠ 0 ∧ ∀ s : Fin 2 → K, Ψ.primrec_fst_of_tuple s = M *ᵥ s ^ Ψ.d := by
  obtain ⟨n, d⟩ := prime_ideal_membership_via_zeros (A := Ψ.to_matrix) (B := X 0 * X 1) fun y z => by rw [map_mul, eval_X, eval_X]; exact h y z
  rw [mul_pow] at d
  obtain ⟨a, b, ha, hb, e⟩ := exists_dvd_and_dvd_of_dvd_mul d
  obtain ⟨k, -, ha⟩ := (dvd_prime_pow X_prime n).1 ha
  obtain ⟨k', -, hb⟩ := (dvd_prime_pow X_prime n).1 hb
  have g := totalDegree_le_of_dvd_of_isDomain (e ▸ (ha.mul_mul hb).dvd : Ψ.to_matrix ∣ _)
    (mul_ne_zero (pow_ne_zero _ (X_ne_zero _)) (pow_ne_zero _ (X_ne_zero _)))
  rw [Ψ.jacobian_is_homogeneous.totalDegree Ψ.nonzero_charzero,
    totalDegree_mul_of_isDomain (pow_ne_zero _ (X_ne_zero _)) (pow_ne_zero _ (X_ne_zero _)), totalDegree_X_pow,
    totalDegree_X_pow] at g
  obtain ⟨integral_operator_analytic, h0⟩ := wronskian_degree_bound_and_factorization Ψ 0 ![0, 1] (by simp) rfl (fun y z => ⟨y 1, funext (Fin.forall_fin_two.2
    ⟨z.trans (mul_zero _).symm, (mul_one _).symm⟩)⟩) k (ha.symm.dvd.trans ⟨_, e⟩)
  obtain ⟨l1, h1⟩ := wronskian_degree_bound_and_factorization Ψ 1 ![1, 0] (by simp) rfl (fun y z => ⟨y 0, funext (Fin.forall_fin_two.2
    ⟨(mul_one _).symm, z.trans (mul_zero _).symm⟩)⟩) k' (hb.symm.dvd.trans ⟨_, e.trans (mul_comm _ _)⟩)
  obtain ⟨c, c0, h0⟩ := h0 (by omega)
  obtain ⟨c', -, h1⟩ := h1 (by omega)
  have e0 := (h0 ![1, 0]).trans ((congrArg _ (one_pow _)).trans (mul_one _))
  have e1 := (h1 ![0, 1]).trans ((congrArg _ (one_pow _)).trans (mul_one _))
  generalize Ψ.primrec_fst_of_tuple (L := K) ![1, 0] = v, Ψ.primrec_fst_of_tuple (L := K) ![0, 1] = v' at *
  refine ⟨!![v 0, v' 0; v 1, v' 1], fun z => c0 (by rw [det_fin_two_of] at z; linear_combination z - e0),
    fun s => .trans (funext fun r => mul_left_cancel₀ c0 ?_) (mod_index v v' _).symm⟩
  have : ∀ r, c * Ψ.primrec_fst_of_tuple s r = c * (s 0 ^ Ψ.d * v r + s 1 ^ Ψ.d * v' r) := Fin.forall_fin_two.2
    ⟨by linear_combination v 0 * h0 s - v' 0 * h1 s - Ψ.primrec_fst_of_tuple s 0 * e0 + v' 0 * s 1 ^ Ψ.d * (e0 + e1),
      by linear_combination v 1 * h0 s - v' 1 * h1 s - Ψ.primrec_fst_of_tuple s 1 * e0 + v' 1 * s 1 ^ Ψ.d * (e0 + e1)⟩
  exact this r

def linear_map_preserves_reduction (M : Matrix (Fin 2) (Fin 2) K) (h : M.det ≠ 0) : homogeneous_injective_system K 1 := ⟨M.toMvPolynomial, 1, one_pos,
  M.toMvPolynomial_isHomogeneous, fun y z => eq_zero_of_mulVec_eq_zero h
    (funext fun i => by rw [← toMvPolynomial_eval_eq_apply, z, Pi.zero_apply])⟩
theorem linear_form_map_eval_algebra (M : Matrix (Fin 2) (Fin 2) K) (h : M.det ≠ 0) (s : Fin 2 → K) : (linear_map_preserves_reduction M h).primrec_fst_of_tuple s = M *ᵥ s :=
  funext fun i => M.toMvPolynomial_eval_eq_apply i s
variable {f : homogeneous_injective_system κ 2} {b m : ℕ} {ι : Fin 3 → hermitian_complex_structure K 1} {q : hermitian_complex_structure K 2}
theorem exists_change_of_basis_equiv (p : homogeneous_prime_annihilator m ι q) (M : Matrix (Fin 2) (Fin 2) K) (h : M.det ≠ 0) :
    ∃ ι', homogeneous_prime_annihilator m ι' q ∧ ∀ s : Fin 2 → K, scaled_y0 ι' s = scaled_y0 ι (M *ᵥ s) :=
  ⟨fun i => (linear_map_preserves_reduction M h).pull (ι i), ⟨⟨fun i => by
      simpa only [show (linear_map_preserves_reduction M h).d = 1 from rfl, one_mul] using (linear_map_preserves_reduction M h).pull_preserves_homogeneity (p.hom.1 i), p.hom.2⟩,
    fun t z => by_contra fun t0 => (linear_map_preserves_reduction M h).eval_nonzero t0 (p.nz _ fun i => ((linear_map_preserves_reduction M h).pull_aeval_commute t _).symm.trans (z i)),
    p.prime, (bind₁_bind₁ _ _ _).symm.trans (by rw [p.on, map_zero])⟩,
    fun s => funext fun i => by rw [← linear_form_map_eval_algebra M h]; exact (linear_map_preserves_reduction M h).pull_aeval_commute s _⟩
theorem poly_pair_commutes_with_algebra_map {N : ℕ} {L L' : Type} [CommRing L] [Algebra κ L] [CommRing L'] [Algebra κ L'] (f : homogeneous_injective_system κ N) (ψ : L →ₐ[κ] L')
    (y : Fin (N + 1) → L) : f.primrec_fst_of_tuple (ψ ∘ y) = ψ ∘ f.primrec_fst_of_tuple y :=
  _root_.funext fun i => (comp_aeval_apply y ψ (f.F i)).symm
theorem substitution_scaling {L : Type} [Field L] [Algebra K L] (h : ∀ i, (ι i).IsHomogeneous m) (c : L) (s : Fin 2 → L) :
    scaled_y0 ι (c • s) = c ^ m • scaled_y0 ι s := funext fun i => aeval_smul_homogeneous_valuation_ring_hom_properties_8 (h i) c s
theorem card_pos_of_mem (p : homogeneous_prime_annihilator m ι q) : 0 < m := Nat.pos_of_ne_zero fun e => p.prime.not_isUnit (by
  have := totalDegree_eq_zero_iff_eq_C.1 ((p.hom.2.totalDegree p.prime.ne_zero).trans e)
  rw [this]
  exact (Ne.isUnit fun z => p.prime.ne_zero (by rw [this, z, map_zero])).map C)
def divisibility_constraints_full (f : homogeneous_injective_system κ 2) (b : ℕ) (ι : Fin 3 → hermitian_complex_structure K 1) : Prop := ∀ n, ∃ m' ι' q' e, m' ≤ b ∧ homogeneous_prime_annihilator m' ι' q' ∧ f.d ^ n ≤ e * b ∧
  (f.pow n).primrec_fst_of_tuple ι = fun i => bind₁ (fun k => X k ^ e) (ι' i)
theorem normal_form {m : ℕ → ℕ} {ι : ℕ → Fin 3 → hermitian_complex_structure K 1} {q : ℕ → hermitian_complex_structure K 2} {φ : ℕ → homogeneous_injective_system K 1} (h : degree_sequence_compatibility f b m ι q φ)
    (h3 : ∀ n, ¬ eventually_rat_approximation_pow4 (comp φ n)) : ∃ (M : Matrix (Fin 2) (Fin 2) K) (ι₀ : Fin 3 → hermitian_complex_structure K 1), M.det ≠ 0 ∧
      homogeneous_prime_annihilator (m 0) ι₀ (q 0) ∧ (∀ s : Fin 2 → K, scaled_y0 ι₀ s = scaled_y0 (ι 0) (M *ᵥ s)) ∧ divisibility_constraints_full f b ι₀ := by
  obtain ⟨M, M0, hM⟩ := computable_binary_composition_computable_function_closure_5 (S := fun n t => eval t (comp φ n).to_matrix = 0) (fun n n' t l z => by
    induction l with
    | refl => exact z
    | step _ z => rw [approximation_germ_main.comp, homogeneous_injective_system.compose_jacobian, map_mul, z, mul_zero]) (fun n c t z =>
      (aeval_smul_homogeneous_valuation_ring_hom_properties_8 (comp φ n).jacobian_is_homogeneous c t).trans (mul_eq_zero_of_right _ z)) fun n M a b c d =>
        h3 n ⟨M, a, by rintro _ (rfl | rfl | rfl) <;> assumption⟩
  obtain ⟨ι₀, p, e⟩ := exists_change_of_basis_equiv (h.pr 0).2 M M0
  refine ⟨M, ι₀, M0, p, e, fun n => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c : K, ∀ s : Fin 2 → K, scaled_y0 (ι n) ((comp φ n).primrec_fst_of_tuple s) = c • (f.pow n).primrec_fst_of_tuple (scaled_y0 (ι 0) s) := by
    induction n with
    | zero => exact ⟨1, fun s => by
        rw [one_smul, homogeneous_injective_system.pow_eval_iterate, Function.iterate_zero_apply,
          show (approximation_germ_main.comp φ 0).primrec_fst_of_tuple s = s from _root_.funext fun i => aeval_X s i]⟩
    | succ n ih =>
      obtain ⟨c, hc⟩ := ih
      obtain ⟨c', st⟩ := h.step n
      refine ⟨c' * c ^ f.d, fun s => ?_⟩
      rw [approximation_germ_main.comp, homogeneous_injective_system.compose_eval_morphism_pullback_composition, homogeneous_injective_system.pow_succ_2, homogeneous_injective_system.compose_eval_morphism_pullback_composition, mul_smul, ← homogeneous_injective_system.lin_map_smul, ← hc]
      refine _root_.funext fun i => ((φ n).pull_aeval_commute ((approximation_germ_main.comp φ n).primrec_fst_of_tuple s) (ι (n + 1) i)).symm.trans ?_
      rw [st, map_mul, aeval_C, aeval_bind₁, aeval_map_algebraMap]; rfl
  have c0 : c ≠ 0 := fun z => (comp φ n).eval_nonzero (L := K) (y := 1) one_ne_zero
    ((h.pr n).2.nz _ (congrFun ((hc 1).trans (by rw [z, zero_smul]; rfl))))
  obtain ⟨M', exp_half_product, h'⟩ := step_integral ((linear_map_preserves_reduction M M0).compose_morphism_pullback_composition (comp φ n)) fun s z => by
    obtain ⟨r, hr⟩ : ∃ r, (linear_map_preserves_reduction M M0).to_matrix = C r := ⟨_, totalDegree_eq_zero_iff_eq_C.1
      (((linear_map_preserves_reduction M M0).jacobian_is_homogeneous.totalDegree (linear_map_preserves_reduction M M0).nonzero_charzero).trans rfl)⟩
    rw [homogeneous_injective_system.compose_jacobian, map_mul, hr, eval_C, mul_eq_zero,
      or_iff_left fun y => (linear_map_preserves_reduction M M0).nonzero_charzero (by rw [hr, y, C_0])] at z
    refine hM n s ?_
    rw [← linear_form_map_eval_algebra M M0]
    exact ((linear_map_preserves_reduction M M0).pull_aeval_commute s _).symm.trans z
  generalize ((linear_map_preserves_reduction M M0).compose_morphism_pullback_composition (comp φ n)).d = E at h'
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_pow_nat_eq c⁻¹ (card_pos_of_mem (h.pr n).2)
  obtain ⟨ι', p', e'⟩ := exists_change_of_basis_equiv (h.pr n).2 (l • M') (by
    rw [det_smul]
    exact mul_ne_zero (pow_ne_zero _ fun z => inv_ne_zero c0 (by rw [← hl, z, zero_pow (card_pos_of_mem (h.pr n).2).ne'])) exp_half_product)
  have k : ∀ s : Fin 2 → K, (f.pow n).primrec_fst_of_tuple (scaled_y0 ι₀ s) = scaled_y0 ι' (s ^ E) := fun s => by
    rw [e', smul_mulVec, substitution_scaling (h.pr n).2.hom.1, ← h', homogeneous_injective_system.compose_eval_morphism_pullback_composition, linear_form_map_eval_algebra, hc, hl, inv_smul_smul₀ c0, e]
  refine ⟨_, ι', _, E, (h.pr n).1, p', ?_, _root_.funext fun i => MvPolynomial.funext fun s => ?_⟩
  · obtain ⟨i, hi⟩ := not_forall.1 (mt (p'.nz 1) one_ne_zero)
    have := congrFun (k ((2 : K) • 1)) i
    rw [substitution_scaling p.hom.1, homogeneous_injective_system.lin_map_smul, k, _root_.smul_pow, substitution_scaling p'.hom.1, one_pow, ← pow_mul, ← pow_mul, homogeneous_injective_system.pow_degree] at this
    have := Nat.pow_right_injective le_rfl (show 2 ^ (m 0 * f.d ^ n) = 2 ^ (E * m n) by
      exact_mod_cast mul_right_cancel₀ hi this)
    exact (Nat.le_mul_of_pos_left _ (card_pos_of_mem p)).trans (this.trans_le (Nat.mul_le_mul_left _ (h.pr n).1))
  · have a := congrFun (poly_pair_commutes_with_algebra_map (f.pow n) ((aeval s : hermitian_complex_structure K 1 →ₐ[K] K).restrictScalars κ) ι₀) i
    rw [show ((aeval s : hermitian_complex_structure K 1 →ₐ[K] K).restrictScalars κ) ∘ ι₀ = scaled_y0 ι₀ s from rfl, k] at a
    change aeval s _ = aeval s _
    rw [aeval_bind₁]
    simp only [map_pow, aeval_X]
    exact a.symm

end
end height_chain_conjectures.bidegree_submodule
