import Proofs.charpoly_coefficient_bounds

noncomputable section
namespace bounded_height_framework.D
open Polynomial

variable {K : Type} [Field K]

private theorem finset_sum_nat_degree_bound {ι : Type*} (s : Finset ι) (f : ι → K[X]) (b : ℤ)
    (h : ∀ x ∈ s, f x ≠ 0 → ((f x).natDegree : ℤ) ≤ b) :
    ∑ x ∈ s, f x ≠ 0 → ((∑ x ∈ s, f x).natDegree : ℤ) ≤ b := by
  refine Finset.sum_induction f (fun p : K[X] => p ≠ 0 → (p.natDegree : ℤ) ≤ b) ?_ ?_ h
  · intro p q hp hq hpq
    by_cases h1 : p = 0
    · rw [h1, zero_add] at hpq ⊢
      exact hq hpq
    by_cases h2 : q = 0
    · rw [h2, add_zero] at hpq ⊢
      exact hp hpq
    have e1 := hp h1
    have e2 := hq h2
    rcases le_max_iff.mp (natDegree_add_le p q) with h3 | h3
    · have h4 : ((p + q).natDegree : ℤ) ≤ p.natDegree := by exact_mod_cast h3
      linarith
    · have h4 : ((p + q).natDegree : ℤ) ≤ q.natDegree := by exact_mod_cast h3
      linarith
  · intro h0
    exact absurd rfl h0

private theorem zero_polynomial_root_height_bounds_3 {a : ℕ} {b : ℤ} : nnreal_weighted_index a b (0 : K[X][X]) := by
  intro i hi
  simp at hi

private theorem wt_additive_transference_main {a : ℕ} {b : ℤ} {u v : K[X][X]} (hu : nnreal_weighted_index a b u) (boolean_component_weight : nnreal_weighted_index a b v) :
    nnreal_weighted_index a b (u + v) := by
  intro i hi
  rw [coeff_add] at hi ⊢
  by_cases h1 : u.coeff i = 0
  · rw [h1, zero_add] at hi ⊢
    exact boolean_component_weight i hi
  by_cases h2 : v.coeff i = 0
  · rw [h2, add_zero] at hi ⊢
    exact hu i hi
  have e1 := hu i h1
  have e2 := boolean_component_weight i h2
  rcases le_max_iff.mp (natDegree_add_le (u.coeff i) (v.coeff i)) with h3 | h3
  · have h4 : ((u.coeff i + v.coeff i).natDegree : ℤ) ≤ (u.coeff i).natDegree := by
      exact_mod_cast h3
    linarith
  · have h4 : ((u.coeff i + v.coeff i).natDegree : ℤ) ≤ (v.coeff i).natDegree := by
      exact_mod_cast h3
    linarith

private theorem degree_bound_neg_root_height_bounds_3_2 {a : ℕ} {b : ℤ} {u : K[X][X]} (hu : nnreal_weighted_index a b u) : nnreal_weighted_index a b (-u) := by
  intro i hi
  rw [coeff_neg] at hi ⊢
  rw [natDegree_neg]
  exact hu i (neg_ne_zero.mp hi)

private theorem degree_bound_sub_root_height_bounds_3_2 {a : ℕ} {b : ℤ} {u v : K[X][X]} (hu : nnreal_weighted_index a b u) (boolean_component_weight : nnreal_weighted_index a b v) :
    nnreal_weighted_index a b (u - v) := by
  rw [sub_eq_add_neg]
  exact wt_additive_transference_main hu (degree_bound_neg_root_height_bounds_3_2 boolean_component_weight)

private theorem degree_bound_unit_smul {a : ℕ} {b : ℤ} (s : ℤˣ) {u : K[X][X]} (hu : nnreal_weighted_index a b u) :
    nnreal_weighted_index a b (s • u) := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simpa using hu
  · simpa using degree_bound_neg_root_height_bounds_3_2 hu

private theorem wt_scaled_weight_shift {a : ℕ} {n m : ℤ} {u v : K[X][X]} (hu : nnreal_weighted_index a n u) (boolean_component_weight : nnreal_weighted_index a m v) :
    nnreal_weighted_index a (n + m) (u * v) := by
  intro k hk
  rw [coeff_mul] at hk ⊢
  have key := finset_sum_nat_degree_bound (Finset.HasAntidiagonal.antidiagonal k)
    (fun x => u.coeff x.1 * v.coeff x.2) (n + m - a * k) (by
      rintro ⟨i, j⟩ hx kernel_nonzero
      have hij : i + j = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      have h1 : u.coeff i ≠ 0 := left_ne_zero_of_mul kernel_nonzero
      have h2 : v.coeff j ≠ 0 := right_ne_zero_of_mul kernel_nonzero
      have e1 := hu i h1
      have e2 := boolean_component_weight j h2
      have eval_rename_sum_inr_eq_aeval_map : ((u.coeff i * v.coeff j).natDegree : ℤ) ≤
          (u.coeff i).natDegree + (v.coeff j).natDegree := by
        exact_mod_cast natDegree_mul_le
      subst hij
      push_cast
      linarith) hk
  linarith

private theorem wt_sum_additivity {a : ℕ} {b : ℤ} {ι : Type*} (s : Finset ι) (f : ι → K[X][X])
    (h : ∀ i ∈ s, nnreal_weighted_index a b (f i)) : nnreal_weighted_index a b (∑ i ∈ s, f i) :=
  Finset.sum_induction f (nnreal_weighted_index a b) (fun _ _ => wt_additive_transference_main) zero_polynomial_root_height_bounds_3 h

private theorem pred_const_mul_pow_X {a : ℕ} {b : ℤ} {c : K[X]} {k : ℕ}
    (h : c ≠ 0 → (c.natDegree : ℤ) + a * k ≤ b) : nnreal_weighted_index a b (C c * X ^ k) := by
  intro i hi
  rw [coeff_C_mul_X_pow] at hi ⊢
  split_ifs at hi ⊢ with h0
  · subst h0
    exact h hi
  · exact absurd rfl hi

private theorem pred_const_root_height_bounds_3 {a : ℕ} {b : ℤ} {c : K[X]} (h : c ≠ 0 → (c.natDegree : ℤ) ≤ b) :
    nnreal_weighted_index a b (C c) := by
  have e : (C c : K[X][X]) = C c * X ^ 0 := by simp
  rw [e]
  exact pred_const_mul_pow_X fun hc => by simpa using h hc

private theorem wt_prod_fubini {a : ℕ} {ι : Type*} (s : Finset ι) (b : ι → ℤ) (f : ι → K[X][X])
    (h : ∀ i ∈ s, nnreal_weighted_index a (b i) (f i)) : nnreal_weighted_index a (∑ i ∈ s, b i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (pred_const_root_height_bounds_3 (a := a) (b := 0) (c := (1 : K[X])) fun _ => by simp)
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact wt_scaled_weight_shift (h j (Finset.mem_insert_self j s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem pred_mod_monic_preserved {a N : ℕ} {G : K[X][X]} (hG : G.Monic) (hN : G.natDegree = N)
    (hw : nnreal_weighted_index a (a * N : ℤ) G) :
    ∀ (k : ℕ) (n : ℤ) (u : K[X][X]), u.natDegree = k → nnreal_weighted_index a n u → nnreal_weighted_index a n (u %ₘ G) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro n u hk hu
  by_cases hb : u.degree < G.degree
  · rwa [(modByMonic_eq_self_iff hG).2 hb]
  rw [not_lt] at hb
  have h_min_spec : G ≠ 0 := hG.ne_zero
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [degree_zero, le_bot_iff, degree_eq_bot] at hb
    exact h_min_spec hb
  have h_cast_left : N ≤ k := hN ▸ hk ▸ natDegree_le_natDegree hb
  have hlc : u.coeff k ≠ 0 := by
    rw [← hk]
    exact leadingCoeff_ne_zero.mpr hu0
  set w : K[X][X] := C (u.coeff k) * X ^ (k - N) with h_w_def_2
  have hz_2 : nnreal_weighted_index a (n - a * N) w := by
    refine pred_const_mul_pow_X fun _ => ?_
    have g := hu k hlc
    rw [Nat.cast_sub h_cast_left]
    linarith
  have hwG : nnreal_weighted_index a n (w * G) := by
    have := wt_scaled_weight_shift hz_2 hw
    rwa [sub_add_cancel] at this
  have infimum_related_value : u %ₘ G = (u - w * G) %ₘ G := by
    conv_lhs => rw [← sub_add_cancel u (w * G)]
    rw [add_modByMonic, (modByMonic_eq_zero_iff_dvd hG).2 (dvd_mul_left G w), add_zero]
  rw [infimum_related_value]
  by_cases hu' : u - w * G = 0
  · rw [hu', zero_modByMonic]
    exact zero_polynomial_root_height_bounds_3
  have total_coeff_degree : (w * G).degree = u.degree := by
    rw [hG.degree_mul, h_w_def_2, degree_C_mul_X_pow _ hlc, degree_eq_natDegree h_min_spec,
      degree_eq_natDegree hu0, hN, hk, ← Nat.cast_add, Nat.sub_add_cancel h_cast_left]
  have hlead : u.leadingCoeff = (w * G).leadingCoeff := by
    rw [leadingCoeff_mul_monic hG, h_w_def_2, leadingCoeff_C_mul_X_pow, leadingCoeff, hk]
  have hlt : (u - w * G).degree < u.degree := degree_sub_lt total_coeff_degree.symm hu0 hlead
  have logHeight_nat_bound : (u - w * G).natDegree < k := hk ▸ natDegree_lt_natDegree hu' hlt
  exact ih _ logHeight_nat_bound n (u - w * G) rfl (degree_bound_sub_root_height_bounds_3_2 hu hwG)

private theorem left_mul_matrix_entry_coeff {G : K[X][X]} (hG : G.Monic) (u : K[X][X])
    (i j : Fin (AdjoinRoot.powerBasis' hG).dim) :
    Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G u) i j =
      ((u * X ^ (j : ℕ)) %ₘ G).coeff i := by
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  simp only [PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen]
  rw [← AdjoinRoot.mk_X, ← map_pow, ← map_mul]
  rfl

theorem charpoly_pred_bound {a N n : ℕ} {G u : K[X][X]} (hG : G.Monic)
    (hN : G.natDegree = N) (h_poly_weight_bounded : nnreal_weighted_index a (a * N : ℤ) G) (hu : nnreal_weighted_index a (n : ℤ) u) :
    nnreal_weighted_index n ((N * n : ℕ) : ℤ)
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G u)).charpoly := by
  set M := Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G u) with matrix_def_proof
  have hM : ∀ i j, M i j ≠ 0 → ((M i j).natDegree : ℤ) + a * (i : ℕ) ≤ n + a * (j : ℕ) := by
    intro i j h
    rw [matrix_def_proof, left_mul_matrix_entry_coeff] at h ⊢
    have hx : (X : K[X][X]) ^ (j : ℕ) = C 1 * X ^ (j : ℕ) := by simp
    have hxw : nnreal_weighted_index a ((a : ℤ) * (j : ℕ)) ((X : K[X][X]) ^ (j : ℕ)) := by
      rw [hx]
      exact pred_const_mul_pow_X fun _ => by simp
    exact pred_mod_monic_preserved hG hN h_poly_weight_bounded _ _ _ rfl (wt_scaled_weight_shift hu hxw) i h
  have hE : ∀ i j : Fin (AdjoinRoot.powerBasis' hG).dim, nnreal_weighted_index n ((n : ℤ) + a * (j : ℕ) - a * (i : ℕ)) (M.charmatrix i j) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have e1 : M.charmatrix i i = X - C (M i i) := by simp
      have e2 : ((n : ℤ) + a * (i : ℕ) - a * (i : ℕ)) = n := by ring
      rw [e1, e2]
      have hX : nnreal_weighted_index n (n : ℤ) (X : K[X][X]) := by
        have eval_rename_sum_inr_eq_aeval_map : (X : K[X][X]) = C 1 * X ^ 1 := by simp
        rw [eval_rename_sum_inr_eq_aeval_map]
        exact pred_const_mul_pow_X fun _ => by simp
      refine degree_bound_sub_root_height_bounds_3_2 hX (pred_const_root_height_bounds_3 fun h => ?_)
      have := hM i i h
      linarith
    · have e1 : M.charmatrix i j = -C (M i j) := by simp [hij]
      rw [e1]
      refine degree_bound_neg_root_height_bounds_3_2 (pred_const_root_height_bounds_3 fun h => ?_)
      have := hM i j h
      linarith
  rw [Matrix.charpoly, Matrix.det_apply]
  apply wt_sum_additivity
  intro σ _
  apply degree_bound_unit_smul
  have e := Equiv.sum_comp σ (fun j : Fin (AdjoinRoot.powerBasis' hG).dim => (a : ℤ) * (j : ℕ))
  have hsum : ∑ j : Fin (AdjoinRoot.powerBasis' hG).dim, ((n : ℤ) + a * (j : ℕ) - a * ((σ j : Fin _) : ℕ)) = ((N * n : ℕ) : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, e, add_sub_cancel_right,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, AdjoinRoot.powerBasis'_dim, hN,
      nsmul_eq_mul]
    push_cast
    ring
  rw [← hsum]
  exact wt_prod_fubini _ _ _ fun j _ => hE (σ j) j

theorem main_result_8 : charpoly_coeff_degree_bound := by
  intro K _ a N n G u hG hN h_poly_weight_bounded hu i hi
  have hg'_prop : nnreal_weighted_index a ((a : ℤ) * N) G := by
    rwa [Nat.cast_mul] at h_poly_weight_bounded
  have h := charpoly_pred_bound hG hN hg'_prop hu
  set P := (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G u)).charpoly
  by_cases h0 : P.coeff (N - i) = 0
  · rw [h0, natDegree_zero]
    exact Nat.zero_le _
  · have e := h (N - i) h0
    have key : ((P.coeff (N - i)).natDegree : ℤ) ≤ ((i * n : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hi] at e ⊢
      nlinarith
    exact_mod_cast key

end bounded_height_framework.D
