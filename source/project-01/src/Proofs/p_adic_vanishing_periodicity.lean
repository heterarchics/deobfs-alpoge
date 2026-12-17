import Mathlib

namespace E291425.adic_vanishing_periodicity
open Finset
variable {O : Type} [CommRing O]

theorem polynomial_divisibility_root_bound [IsDomain O] (p t : O) (Z : Finset O) : ∀ (e : ℕ) (P : Polynomial O), (∀ j, p ^ (j + e) ∣ P.coeff j) →
    (∀ z ∈ Z, P.IsRoot z) → p ^ (#Z + e) ∣ P.eval t := by
  classical
  induction Z using Finset.induction_on with
  | empty =>
    intro e P h _
    rw [Polynomial.eval_eq_sum_range]
    exact dvd_sum fun j _ => ((pow_dvd_pow p (by simp)).trans (h j)).mul_right _
  | insert z Z hz ih =>
    intro e P h hr
    have k := Polynomial.mul_divByMonic_eq_iff_isRoot.2 (hr z (mem_insert_self _ _))
    rw [← k, Polynomial.eval_mul, card_insert_of_notMem hz, add_assoc]
    refine (ih _ _ (fun j => ?_) fun y hy => ?_).mul_left _
    · rw [Polynomial.coeff_divByMonic_X_sub_C]
      exact dvd_sum fun i hi => ((pow_dvd_pow p (by have := (mem_Icc.1 hi).1; omega)).trans (h i)).mul_left _
    · have := hr y (mem_insert_of_mem hy)
      rw [← k, Polynomial.root_mul, Polynomial.root_X_sub_C] at this
      exact this.resolve_left fun e => hz (e ▸ hy)

theorem root_set [IsDomain O] [CharZero O] {p : ℕ} (hp : p.Prime) (hunit : ∀ n : ℕ, ¬ p ∣ n → IsUnit (n : O))
    (hsep : ∀ a : O, (∀ j : ℕ, (p : O) ^ j ∣ a) → a = 0) (h : ℕ → O) (hd : ∀ m, ((p : O) ^ 2) ^ m ∣ (fwdDiff 1)^[m] h 0)
    (hz : {n | h n = 0}.Infinite) (n : ℕ) : h n = 0 := by
  classical
  have k : ∀ m, ∃ c, (fwdDiff 1)^[m] h 0 = (p : O) ^ m * c * m.factorial := fun m => by
    obtain ⟨e, u, hu, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd m.factorial_ne_zero p hp.ne_one
    have em : e ≤ m := (Nat.cast_le.1 ((le_emultiplicity_of_pow_dvd ⟨u, he⟩).trans
      (hp.emultiplicity_factorial_le_div_pred m))).trans (Nat.div_le_self _ _)
    obtain ⟨c, hc⟩ := hd m
    obtain ⟨v, ratio_le_sum_cross⟩ := (hunit u hu).exists_left_inv
    obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le em
    refine ⟨p ^ f * c * v, ?_⟩
    rw [hc, he]; push_cast
    linear_combination (-(((p : O) ^ 2) ^ (e + f) * c)) * ratio_le_sum_cross
  choose c hc using k
  refine hsep _ fun r => ?_
  obtain ⟨Z, bounded_height_and_index, rfl⟩ := hz.exists_subset_card_eq r
  obtain ⟨M, hM⟩ : ∃ M, ∀ t ∈ insert n Z, t + 1 ≤ M := (insert n Z).exists_nat_subset_range.imp fun M h t ht => mem_range.1 (h ht)
  have ev : ∀ t ∈ insert n Z, (∑ m ∈ range M, Polynomial.C ((p : O) ^ m * c m) * descPochhammer O m).eval (t : O) = h t := fun t ht => by
    have := shift_eq_sum_fwdDiff_iter 1 h t 0
    rw [zero_add, smul_eq_mul, mul_one] at this
    refine Eq.trans ?_ (this.trans (sum_subset (range_subset_range.2 (hM t ht)) fun m _ hm => by
      rw [Nat.choose_eq_zero_of_lt (by rw [mem_range] at hm; omega), zero_smul])).symm
    refine (map_sum (Polynomial.evalRingHom (t : O)) _ _).trans (sum_congr rfl fun m _ => ?_)
    rw [Polynomial.coe_evalRingHom, Polynomial.eval_C_mul, descPochhammer_eval_eq_descFactorial, hc,
      Nat.descFactorial_eq_factorial_mul_choose, nsmul_eq_mul]
    push_cast; ring
  rw [← ev n (mem_insert_self _ _), ← card_image_of_injective Z (Nat.cast_injective (R := O))]
  refine polynomial_divisibility_root_bound _ _ _ 0 _ (fun j => ?_) fun z hz => ?_
  · refine (dvd_sum fun m _ => ?_).trans (map_sum (Polynomial.lcoeff O j) _ _).symm.dvd
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
    rcases le_or_gt j m with a | a
    · exact ((pow_dvd_pow _ a).mul_right _).mul_right _
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rwa [descPochhammer_natDegree]), mul_zero]; exact dvd_zero _
  · obtain ⟨t, ht, rfl⟩ := mem_image.1 hz
    exact (ev t (mem_insert_of_mem ht)).trans (bounded_height_and_index ht)

open MvPolynomial
variable {σ A B : Type} [CommRing A] [Algebra O A] [CommRing B] [Algebra O B]

noncomputable def primrec_fst_of_tuple (F : σ → MvPolynomial σ O) (y : σ → A) : σ → A := fun i => aeval y (F i)

theorem eval_commutes_with_alg_hom_adic_vanishing_periodicity (F : σ → MvPolynomial σ O) (φ : A →ₐ[O] B) (n : ℕ) (y : σ → A) : φ ∘ (primrec_fst_of_tuple F)^[n] y = (primrec_fst_of_tuple F)^[n] (φ ∘ y) :=
  Function.Semiconj.iterate_right (f := fun y : σ → A => φ ∘ y) (ga := primrec_fst_of_tuple F) (gb := primrec_fst_of_tuple F)
    (fun y => funext fun i => comp_aeval_apply y φ (F i)) n y

variable [Fintype σ] [DecidableEq σ]

theorem eval_difference_jacobian {q : A} (hq : q * q = 0) (Y η : σ → A) (P : MvPolynomial σ O) :
    aeval (Y + q • η) P = aeval Y P + q * ∑ k, aeval Y (pderiv k P) * η k := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add f g a b => simp only [map_add, a, b, add_mul, sum_add_distrib]; ring
  | mul_X f i a =>
    simp only [map_mul, a, aeval_X, Derivation.leibniz, smul_eq_mul, map_add, pderiv_X, Pi.add_apply, Pi.smul_apply, add_mul,
      sum_add_distrib, Pi.single_apply, apply_ite (aeval Y), map_one, map_zero, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
      sum_ite_eq, mem_univ, if_true, mul_assoc, ← mul_sum]
    linear_combination (∑ k, aeval Y (pderiv k f) * η k) * η i * hq

variable {q : O} (hfin : Finite (O ⧸ Ideal.span {q * q})) (F : σ → MvPolynomial σ O) (x : ℕ → σ → O)
  (hx : ∀ n i, x (n + 1) i = eval (x n) (F i)) (left_kernel_of_one_minus_eps : ∀ n, IsUnit (eval (x n) (Matrix.of fun i j => pderiv j (F i)).det))
include hfin hx left_kernel_of_one_minus_eps

theorem periodic_point_mod_nilpotent (hA : algebraMap O A (q * q) = 0) : ∃ j π, 0 < π ∧ ∀ ξ : σ → A,
    (primrec_fst_of_tuple F)^[π] (algebraMap O A ∘ x j + algebraMap O A q • ξ) = algebraMap O A ∘ x j + algebraMap O A q • ξ := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ → Matrix σ σ O, ∀ n, M n = (eval (x n)).mapMatrix (Matrix.of fun i j => pderiv j (F i)) := ⟨_, fun _ => rfl⟩
  obtain ⟨N, theta_nonvanishing_bound, galois_height_and_weighted_combinations⟩ : ∃ N : ℕ → Matrix σ σ O, N 0 = 1 ∧ ∀ n, N (n + 1) = M n * N n :=
    ⟨fun n => Nat.rec 1 (fun n N => M n * N) n, rfl, fun _ => rfl⟩
  have hu : ∀ n, IsUnit (N n) := fun n => by
    induction n with
    | zero => rw [theta_nonvanishing_bound]; exact isUnit_one
    | succ n ih => rw [galois_height_and_weighted_combinations]; exact IsUnit.mul ((Matrix.isUnit_iff_isUnit_det _).2 (by rw [hM, ← RingHom.map_det]; exact left_kernel_of_one_minus_eps n)) ih
  have it : ∀ (η : σ → A) n, (primrec_fst_of_tuple F)^[n] (algebraMap O A ∘ x 0 + algebraMap O A q • η) =
      algebraMap O A ∘ x n + algebraMap O A q • ((N n).map (algebraMap O A)).mulVec η := fun η n => by
    induction n with
    | zero => rw [theta_nonvanishing_bound, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]; rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, galois_height_and_weighted_combinations, Matrix.map_mul, ← Matrix.mulVec_mulVec, hM]
      funext i
      rw [primrec_fst_of_tuple, eval_difference_jacobian ((map_mul _ q q).symm.trans hA)]
      simp only [aeval_algebraMap_apply]
      exact congrArg₂ (· + ·) (congrArg _ (hx n i).symm) rfl
  have cg : ∀ a b, Ideal.Quotient.mk (Ideal.span {q * q}) a = Ideal.Quotient.mk _ b → algebraMap O A a = algebraMap O A b :=
    fun a b h => by
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 h)
      rw [← sub_eq_zero, ← map_sub, hc, map_mul, hA, zero_mul]
  obtain ⟨j, j', lt, e⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun n =>
    (fun a => Ideal.Quotient.mk (Ideal.span {q * q}) (x n a), fun a b => Ideal.Quotient.mk (Ideal.span {q * q}) (N n a b)))
    (fun _ => Set.mem_univ _) Set.finite_univ
  obtain ⟨N', hN⟩ := (hu j).exists_right_inv
  refine ⟨j, j' - j, by omega, fun ξ => ?_⟩
  have k := it ((N'.map (algebraMap O A)).mulVec ξ)
  have nat_index_eq := k j'
  rw [show algebraMap O A ∘ x j' = algebraMap O A ∘ x j from funext fun a => cg _ _ (congrFun (congrArg Prod.fst e) a).symm,
    show (N j').map (algebraMap O A) = (N j).map (algebraMap O A) from
      Matrix.ext fun a b => cg _ _ (congrFun₂ (congrArg Prod.snd e) a b).symm, ← Nat.sub_add_cancel lt.le,
    Function.iterate_add_apply, k j, Matrix.mulVec_mulVec, ← Matrix.map_mul, hN, Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.one_mulVec] at nat_index_eq
  exact nat_index_eq

theorem scaled_j (H : MvPolynomial σ O) :
    ∃ j π, 0 < π ∧ ∀ i m, q ^ m ∣ (fwdDiff 1)^[m] (fun n => eval (x (j + i + π * n)) H) 0 := by
  obtain ⟨j, π, pi_ne_zero_3, hc⟩ := periodic_point_mod_nilpotent (A := MvPolynomial σ O ⧸ Ideal.span {C (q * q)}) hfin F x hx left_kernel_of_one_minus_eps
    (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _))
  obtain ⟨Y, hY⟩ : ∃ Y : σ → MvPolynomial σ O, Y = fun i => C (x j i) + C q * X i := ⟨_, rfl⟩
  have e : Ideal.Quotient.mkₐ O (Ideal.span {C (q * q)}) ∘ (primrec_fst_of_tuple F)^[π] Y = Ideal.Quotient.mkₐ O (Ideal.span {C (q * q)}) ∘ Y := by
    rw [eval_commutes_with_alg_hom_adic_vanishing_periodicity, hY]; exact hc fun i => Ideal.Quotient.mk _ (X i)
  choose S hS using fun i => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (congrFun e i))
  obtain ⟨ξ, h_k_witness_2, h_xi_succ⟩ : ∃ ξ : ℕ → σ → O, ξ 0 = 0 ∧ ∀ n, ξ (n + 1) = fun i => aeval (ξ n) (X i + C q * S i) :=
    ⟨fun n => (primrec_fst_of_tuple fun i => X i + C q * S i)^[n] 0, rfl, fun n => Function.iterate_succ_apply' _ n _⟩
  have sig_pair_from_fin3 : ∀ k n, x (k + n) = (primrec_fst_of_tuple F)^[n] (x k) := fun k n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ← ih]; exact funext (hx _)
  have a : ∀ n, x (j + π * n) = aeval (ξ n) ∘ Y := fun n => by
    induction n with
    | zero => funext i; simp [hY, h_k_witness_2]
    | succ n ih =>
      rw [Nat.mul_succ, ← add_assoc, sig_pair_from_fin3, ih, ← eval_commutes_with_alg_hom_adic_vanishing_periodicity, h_xi_succ]
      funext i
      rw [Function.comp_apply, eq_add_of_sub_eq (hS i), hY]
      simp only [Function.comp_apply, map_add, map_mul, aeval_C, aeval_X]; ring
  have adjugate_times_eval : ∀ φ : MvPolynomial σ O, ∃ ψ, aeval (fun i => X i + C q * S i) φ = φ + C q * ψ := fun φ => by
    induction φ using MvPolynomial.induction_on with
    | C a => exact ⟨0, by simp⟩
    | add f g a b => obtain ⟨u, hu⟩ := a; obtain ⟨v, ratio_le_sum_cross⟩ := b; exact ⟨u + v, by rw [map_add, hu, ratio_le_sum_cross]; ring⟩
    | mul_X f i a => obtain ⟨u, hu⟩ := a; exact ⟨f * S i + u * (X i + C q * S i), by rw [map_mul, hu, aeval_X]; ring⟩
  refine ⟨j, π, pi_ne_zero_3, fun i m => ?_⟩
  suffices h : ∃ ψ : MvPolynomial σ O, (fwdDiff 1)^[m] (fun n => eval (x (j + i + π * n)) H) = fun n => q ^ m * aeval (ξ n) ψ from
    h.elim fun ψ h => ⟨_, congrFun h 0⟩
  induction m with
  | zero =>
    refine ⟨aeval ((primrec_fst_of_tuple F)^[i] Y) H, funext fun n => ?_⟩
    rw [pow_zero, one_mul, comp_aeval_apply, Function.iterate_zero_apply, add_right_comm, sig_pair_from_fin3, a, ← eval_commutes_with_alg_hom_adic_vanishing_periodicity]; rfl
  | succ m ih =>
    obtain ⟨ψ, h⟩ := ih
    obtain ⟨ψ', h'⟩ := adjugate_times_eval ψ
    refine ⟨ψ', funext fun n => ?_⟩
    rw [Function.iterate_succ_apply', h, fwdDiff, h_xi_succ, ← comp_aeval_apply, h', map_add, map_mul, aeval_C, Algebra.algebraMap_self_apply]
    ring

end E291425.adic_vanishing_periodicity
