import Proofs.rational_grid_height

namespace rational_grid_height_bounds

open Finset Height MvPolynomial number_theory_heights Module NumberField Matrix

theorem rational_in_bounded_set {B : ℕ} {x : ℚ} {p q : ℤ} (z : q ≠ 0) (e : q * x = p) (a : |p| ≤ B) (b : |q| ≤ B) : x ∈ rational_grid B := by
  wlog s : 0 < q generalizing p q
  · exact this (p := -p) (neg_ne_zero.2 z) (by simp [e]) (by rwa [abs_neg]) (by rwa [abs_neg]) (by omega)
  rw [abs_le] at a b
  obtain ⟨u, rfl⟩ : ∃ u : ℕ, p = u - B := ⟨(p + B).toNat, by omega⟩
  obtain ⟨w, rfl⟩ : ∃ w : ℕ, q = w + 1 := ⟨(q - 1).toNat, by omega⟩
  refine mem_image.2 ⟨(u, w), mem_product.2 ⟨mem_range.2 (by omega), mem_range.2 (by omega)⟩, ?_⟩
  push_cast at e
  rw [← e, mul_div_cancel_left₀ _ (by positivity)]

variable {K : Type} [Field K] [NumberField K]

theorem embedding_bound_by_mul_height (σ : K →+* ℂ) (x : K) : ‖σ x‖ ≤ mulHeight₁ x := by
  rw [NumberField.mulHeight₁_eq]
  refine le_trans ?_ (le_mul_of_one_le_right (prod_nonneg fun _ _ => by positivity)
    (one_le_finprod fun _ => le_max_right _ _))
  classical
  rw [← mul_prod_erase _ _ (mem_univ (InfinitePlace.mk σ))]
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (prod_induction _ (1 ≤ ·)
    (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun _ _ => one_le_pow₀ (le_max_right _ _)))
  exact (le_max_left _ 1).trans (le_self_pow₀ (le_max_right _ _) InfinitePlace.mult_pos.ne')

variable {n : ℕ} {b : Basis (Fin n) ℚ K} {T : Fin n → Matrix (Fin n) (Fin n) ℤ}
  (h : ∀ i j, b i * b j = ∑ k, T i k j • b k)
include h

theorem as_left_mul_matrix (v : Fin n → ℚ) : matrix_of_D_r_w T v = Algebra.leftMulMatrix b (∑ i, v i • b i) := by
  rw [matrix_of_D_r_w, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul]
  congr 1
  ext k j
  simp [Algebra.leftMulMatrix_eq_repr_mul, h, -zsmul_eq_mul, Finsupp.single_apply, ← Int.cast_smul_eq_zsmul ℚ]

theorem basis_elements_are_integral_rational_grid_height_bounds (i) : IsIntegral ℤ (b i) := by
  have e := as_left_mul_matrix h (Pi.single i 1)
  simp only [matrix_of_D_r_w, Pi.single_apply, ite_smul, one_smul, zero_smul, sum_ite_eq', mem_univ, if_true] at e
  refine (isIntegral_algHom_iff (Algebra.leftMulMatrix b).toRingHom.toIntAlgHom
    (Algebra.leftMulMatrix_injective b)).1 ?_
  change IsIntegral ℤ (Algebra.leftMulMatrix b (b i))
  rw [← e]
  convert map_isIntegral_int ((Int.castRingHom ℚ).mapMatrix (m := Fin n)) (by
    convert (T i).isIntegral
    exact Subsingleton.elim _ _)
  all_goals rfl

theorem embedding_bound_by_coefficient_sum {M : ℕ} (hM : ∑ i, ∑ j, ∑ k, (T i j k).natAbs = M) (σ : K →+* ℂ) (i) : ‖σ (b i)‖ ≤ M := by
  obtain ⟨j, -, m⟩ := exists_max_image univ (fun j => ‖σ (b j)‖) ⟨i, mem_univ i⟩
  refine le_of_mul_le_mul_right ?_ (norm_pos_iff.2 ((map_ne_zero σ).2 (b.ne_zero j)))
  rw [← norm_mul, ← map_mul, h, map_sum]
  refine (norm_sum_le_of_le _ (n := fun k => (T i k j).natAbs * ‖σ (b j)‖) fun k _ => ?_).trans ?_
  · rw [map_zsmul, zsmul_eq_mul, norm_mul, Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]
    exact mul_le_mul_of_nonneg_left (m k (mem_univ k)) (abs_nonneg _)
  rw [← sum_mul, ← Nat.cast_sum, ← hM]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((sum_le_sum fun k _ => single_le_sum
    (f := fun j => (T i k j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans (single_le_sum
    (f := fun i => ∑ j, ∑ k, (T i j k).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)))) (norm_nonneg _)

theorem box_mem_iff {B : ℕ} {v : Fin n → ℚ} (l : mulHeight₁ (∑ i, v i • b i) ≤ B) : v ∈ box T B := by
  obtain ⟨x, rfl⟩ := b.equivFun.surjective v
  rw [← b.equivFun_symm_apply, LinearEquiv.symm_apply_apply] at l
  unfold box
  generalize hM : ∑ i, ∑ j, ∑ k, (T i j k).natAbs = M
  have ib := basis_elements_are_integral_rational_grid_height_bounds h
  have pointwise_subset_of_family_eq := embedding_bound_by_coefficient_sum h hM
  have tr (y : K) (i : IsIntegral ℤ y) (s : ∀ σ : K →+* ℂ, ‖σ y‖ ≤ M + B ^ 2) (j) :
      ∃ t : ℤ, (t : ℚ) = Algebra.trace ℚ K (y * b j) ∧ |t| ≤ n * (M + B ^ 2) ^ 2 := by
    obtain ⟨t, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_trace (L := ℚ) (i.mul (ib j)))
    refine ⟨t, e, ?_⟩
    have := norm_sum_le_of_le univ (f := fun σ : K →ₐ[ℚ] ℂ => σ (y * b j)) (n := fun _ => (M + B ^ 2 : ℝ) ^ 2)
      fun σ _ => by
        rw [map_mul, norm_mul, sq (_ + _)]
        exact mul_le_mul (s σ) ((pointwise_subset_of_family_eq σ j).trans (le_add_of_nonneg_right (by positivity))) (norm_nonneg _)
          (by positivity)
    rw [← trace_eq_sum_embeddings, ← e, sum_const, card_univ, AlgHom.card, finrank_eq_card_basis b] at this
    simp only [eq_intCast, map_intCast, Complex.norm_intCast, Fintype.card_fin, nsmul_eq_mul] at this
    exact_mod_cast this
  obtain ⟨d, d0, d1, d2⟩ := exists_nat_le_mulHeight₁ x
  have d_a_param : d ≤ B := Nat.cast_le.1 (d1.trans l)
  choose A A₁ A₂ using fun i => tr _ (ib i) fun σ => (pointwise_subset_of_family_eq σ i).trans (le_add_of_nonneg_right (by positivity))
  choose t t₁ t₂ using tr _ d2 fun σ => by
    rw [map_mul, norm_mul, map_natCast, Complex.norm_natCast, sq]
    exact (mul_le_mul (d1.trans l) ((embedding_bound_by_mul_height σ x).trans l) (norm_nonneg _) (by positivity)).trans
      (le_add_of_nonneg_left (by positivity))
  have e : (Int.castRingHom ℚ).mapMatrix (of A) = Algebra.traceMatrix ℚ b := Matrix.ext A₁
  have D : ((of A).det : ℚ) = (Algebra.traceMatrix ℚ b).det := e ▸ (Int.castRingHom ℚ).map_det _
  have norm_quotient_bound : (of A).det ≠ 0 := Int.cast_ne_zero.1 (D.trans_ne (Algebra.discr_not_zero_of_basis ℚ b))
  have mollified_bound (N : Matrix (Fin n) (Fin n) ℤ) (s : ∀ i j, |N i j| ≤ n * (M + B ^ 2) ^ 2) {c : ℕ} (l : c ≤ B) :
      |N.det * c| ≤ (n.factorial * (n * (M + B ^ 2) ^ 2) ^ n * B : ℕ) := by
    have := det_le (abv := AbsoluteValue.abs) s
    rw [abs_mul, Nat.abs_cast]
    push_cast
    exact mul_le_mul (by simpa using this) (Nat.cast_le.2 l) (by positivity) (by positivity)
  refine Fintype.mem_piFinset.2 fun i => rational_in_bounded_set (mul_ne_zero norm_quotient_bound (Nat.cast_ne_zero.2 d0)) ?_
    (mollified_bound ((of A).updateCol i t) (fun j k => ?_) (d0.bot_lt.trans_le d_a_param)) (mollified_bound _ A₂ d_a_param)
  · have c := congrFun (cramer_eq_adjugate_mulVec (Algebra.traceMatrix ℚ b) fun j => t j) i
    rw [cramer_apply, funext t₁, ← Algebra.traceMatrix_of_basis_mulVec, mulVec_mulVec, adjugate_mul,
      Algebra.traceMatrix_of_basis_mulVec, ← funext t₁, smul_mulVec, one_mulVec, ← nsmul_eq_mul, map_nsmul] at c
    have u := (Int.castRingHom ℚ).map_det ((of A).updateCol i t)
    rw [RingHom.mapMatrix_apply, map_updateCol, ← RingHom.mapMatrix_apply, e] at u
    simpa [D, mul_assoc] using (u.trans c).symm
  · rw [updateCol_apply]
    split_ifs
    exacts [t₂ j, A₂ j k]

omit h in
theorem exact : compatible_shift_sequences := by
  refine ⟨fun B g h x y => ?_, fun K _ _ n b T h B g G e l u v => ?_, fun K _ _ => ?_⟩
  · have r {x : ℚ} (l : mulHeight₁ x ≤ B) : x ∈ rational_grid B := by
      rw [Rat.mulHeight₁_eq_max, Nat.cast_le, max_le_iff] at l
      exact rational_in_bounded_set (p := x.num) (q := x.den) (by simp) (by simp) (by rw [abs_le]; omega) (by simpa using l.2)
    rw [rational_zeros_of_polynomial, mem_filter, mem_product, show ev Int.cast g x y = aeval ![x, y] (local_factor_poly g) by simp [ev, local_factor_poly]]
    exact and_iff_right_of_imp fun z => (h x y z).imp r r
  · rw [morphism_group, mem_filter, mem_product, show ev (matrix_of_D_r_w T) g (matrix_of_D_r_w T u) (matrix_of_D_r_w T v) = Algebra.leftMulMatrix b
      (eval ![∑ i, u i • b i, ∑ i, v i • b i] G) from ?_, map_eq_zero_iff _ (Algebra.leftMulMatrix_injective b)]
    · exact and_iff_right_of_imp fun z => (l _ _ z).imp (box_mem_iff h) (box_mem_iff h)
    simp only [ev, as_left_mul_matrix h, e, local_factor_poly]
    generalize ∑ i, u i • b i = x, ∑ i, v i • b i = y
    generalize hf : (fun v : Fin n → ℚ => ∑ i, v i • b i) = f
    have pair_zero_eq_eq : f 0 = 0 := by simp [← hf]
    simp only [show ∀ v : Fin n → ℚ, ∑ i, v i • b i = f v from congrFun hf, map_sum, map_mul, map_pow, eval_C, eval_X,
      List.length_map]
    refine sum_congr rfl fun j _ => ?_
    rw [show (g.map fun r => r.map f).getD j [] = (g.getD j []).map f from List.getD_map (f := fun r => r.map f) g [],
      List.length_map]
    exact sum_congr rfl fun i _ => by rw [← pair_zero_eq_eq, List.getD_map]; rfl
  · let c := (RingOfIntegers.basis K).reindex (Fintype.equivFin _)
    refine ⟨_, (integralBasis K).reindex (Fintype.equivFin _), fun i => of fun k j => c.repr (c i * c j) k,
      fun i j => ?_⟩
    simpa [c, -zsmul_eq_mul, -Basis.sum_repr] using congrArg (algebraMap _ K) (c.sum_repr (c i * c j)).symm

end rational_grid_height_bounds
