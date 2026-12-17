import Proofs.adelic_height_polynomial

noncomputable section

open Matrix

namespace ideal_saturation_main_theorems.K.monotone_and_tensor
variable {E L ι ι' σ τ ρ : Type} [Field E] [Field L] [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype σ]
  [DecidableEq σ] [Fintype τ] [DecidableEq τ] [Fintype ρ] [DecidableEq ρ] {v : AbsoluteValue L ℝ}
set_option linter.unusedSectionVars false

theorem submatrix_det_le_sup_det (v : AbsoluteValue L ℝ) (S : Matrix ι σ L) (I : σ → ι) : v (S.submatrix I id).det ≤ hermitian_norm v S :=
  le_ciSup (f := fun I : σ → ι => v (S.submatrix I id).det) (Set.finite_range _).bddAbove I

theorem bounded_z_le_R {S : Matrix ι σ L} {B : ℝ} (h0 : 0 ≤ B) (h : ∀ I, v (S.submatrix I id).det ≤ B) : hermitian_norm v S ≤ B :=
  Real.iSup_le h h0

theorem sup_det_nonneg (v : AbsoluteValue L ℝ) (S : Matrix ι σ L) : 0 ≤ hermitian_norm v S := Real.iSup_nonneg fun _ => v.nonneg _

theorem sup_det_attained {S : Matrix ι σ L} (h : 0 < hermitian_norm v S) : ∃ I, v (S.submatrix I id).det = hermitian_norm v S := by
  cases isEmpty_or_nonempty (σ → ι)
  · exact absurd (Real.iSup_of_isEmpty _) h.ne'
  · exact exists_eq_ciSup_of_finite

theorem linear_indep_of_sup_det_pos {S : Matrix ι σ L} (h : 0 < hermitian_norm v S) : LinearIndependent L Sᵀ := by
  obtain ⟨I, hI⟩ := sup_det_attained h
  have : (S.submatrix I id).det ≠ 0 := fun e => by rw [e, map_zero] at hI; exact h.ne hI
  exact LinearIndependent.of_comp (LinearMap.funLeft L L I)
    (linearIndependent_cols_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 this.isUnit))

theorem dehomogenization (k : Matrix σ ι L) (S : Matrix ι σ L) :
    (k * S).det = ∑ J : σ → ι, (∏ s, k s (J s)) * (S.submatrix J id).det := by
  have e : k * S = Matrix.of fun s => ∑ j, k s j • S j := by
    ext s t; simp [mul_apply, Finset.sum_apply]
  rw [e]
  refine ((detRowAlternating (R := L) (n := σ)).toMultilinearMap.map_sum fun s j => k s j • S j).trans ?_
  exact Finset.sum_congr rfl fun J _ =>
    (detRowAlternating (R := L) (n := σ)).toMultilinearMap.map_smul_univ (fun s => k s (J s)) fun s => S (J s)

theorem sup_det_mul_bound (nonarchimedean_valuation_sum_bound : IsNonarchimedean v) (k : Matrix ι' ι L) (S : Matrix ι σ L) {c : ℝ} (c0 : 0 ≤ c)
    (h : ∀ i j, v (k i j) ≤ c) : hermitian_norm v (k * S) ≤ c ^ Fintype.card σ * hermitian_norm v S := by
  have h0 : 0 ≤ c ^ Fintype.card σ * hermitian_norm v S := mul_nonneg (pow_nonneg c0 _) (sup_det_nonneg v S)
  refine bounded_z_le_R h0 fun I => ?_
  rw [show (k * S).submatrix I id = k.submatrix I id * S from rfl, dehomogenization]
  refine Finset.sum_induction _ (fun x => v x ≤ c ^ Fintype.card σ * hermitian_norm v S) (fun a b ha hb => (nonarchimedean_valuation_sum_bound a b).trans (max_le ha hb))
    (by rw [map_zero]; exact h0) fun J _ => ?_
  rw [map_mul, map_prod]
  refine mul_le_mul ?_ (submatrix_det_le_sup_det v S J) (v.nonneg _) (pow_nonneg c0 _)
  refine (Finset.prod_le_prod₀ (fun s _ => v.nonneg _) fun s _ => h (I s) (J s)).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ]

theorem sup_det_equiv_invariant (v : AbsoluteValue L ℝ) (S : Matrix ι σ L) (ε : τ ≃ σ) : hermitian_norm v (S.submatrix id ε) = hermitian_norm v S := by
  refine le_antisymm (bounded_z_le_R (sup_det_nonneg _ _) fun I => ?_) (bounded_z_le_R (sup_det_nonneg _ _) fun I => ?_)
  · refine le_of_eq_of_le ?_ (submatrix_det_le_sup_det v S (I ∘ ε.symm))
    rw [← det_submatrix_equiv_self ε (S.submatrix (I ∘ ε.symm) id)]
    congr 2; ext; simp
  · refine le_of_eq_of_le ?_ (submatrix_det_le_sup_det v _ (I ∘ ε))
    rw [← det_submatrix_equiv_self ε (S.submatrix I id)]
    rfl

theorem bound (nonarchimedean_valuation_sum_bound : IsNonarchimedean v) (g : Matrix ι ι L) (g_at_base : g.det ≠ 0) : ∃ c : ℝ, 1 ≤ c ∧
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (S : Matrix ι σ L), hermitian_norm v S ≤ c ^ Fintype.card σ * hermitian_norm v (g * S) := by
  obtain ⟨c, hc⟩ := (Set.finite_range fun p : ι × ι => v (g⁻¹ p.1 p.2)).bddAbove
  refine ⟨max 1 c, le_max_left _ _, fun σ _ _ S => ?_⟩
  have := sup_det_mul_bound nonarchimedean_valuation_sum_bound g⁻¹ (g * S) (zero_le_one.trans (le_max_left 1 c)) fun i j => (hc ⟨(i, j), rfl⟩).trans (le_max_right _ _)
  rwa [nonsing_inv_mul_cancel_left _ _ g_at_base.isUnit] at this

section
variable (loc : modular_action_structure) (nonarchimedean_valuation_sum_bound : IsNonarchimedean v)
include loc nonarchimedean_valuation_sum_bound

theorem val_mul_matrix_det (S : Matrix ι σ L) (h : Matrix σ σ L) : hermitian_norm v (S * h) = hermitian_norm v S * v h.det :=
  ((loc L ι σ Unit v nonarchimedean_valuation_sum_bound).1 1 S h).2.1

theorem val_pos_linear_independent {S : Matrix ι σ L} (h : LinearIndependent L Sᵀ) : 0 < hermitian_norm v S := ((loc L ι σ Unit v nonarchimedean_valuation_sum_bound).1 1 S 1).2.2.1 h

theorem val_le_one_bounded_entries {S : Matrix ι σ L} (h : ∀ i j, v (S i j) ≤ 1) : hermitian_norm v S ≤ 1 := by
  have := sup_det_mul_bound nonarchimedean_valuation_sum_bound S (1 : Matrix σ σ L) zero_le_one h
  rwa [Matrix.mul_one, one_pow, one_mul, ((loc L σ σ Unit v nonarchimedean_valuation_sum_bound).1 1 1 1).2.2.2 id (fun i hi => absurd ⟨i, rfl⟩ hi),
    submatrix_id_id, det_one, map_one] at this

theorem eval_2 {X : Matrix ι σ L} (h : 0 < hermitian_norm v X) : ∃ (I : σ → ι) (X' : Matrix ι σ L) (k : Matrix σ σ L), X = X' * k ∧
    X'.submatrix I id = 1 ∧ (∀ i j, v (X' i j) ≤ 1) ∧ v k.det = hermitian_norm v X := by
  obtain ⟨I, hI⟩ := sup_det_attained h
  have u : IsUnit (X.submatrix I id).det := Ne.isUnit fun e => by rw [e, map_zero] at hI; exact h.ne hI
  have e := nonsing_inv_mul_cancel_right _ X u
  have o : (X * (X.submatrix I id)⁻¹).submatrix I id = 1 := mul_nonsing_inv _ u
  refine ⟨I, _, _, e.symm, o, fun i j => ?_, hI⟩
  generalize X * (X.submatrix I id)⁻¹ = Y at e o
  have h1 := val_mul_matrix_det loc nonarchimedean_valuation_sum_bound Y (X.submatrix I id)
  rw [e, hI] at h1
  have h2 : hermitian_norm v Y = 1 := by
    have := mul_right_cancel₀ h.ne' ((one_mul _).trans h1)
    exact this.symm
  have h3 : Y.submatrix (Function.update I j i) id = (1 : Matrix σ σ L).updateRow j (Y i) := by
    rw [← o]; ext s t
    by_cases q : s = j
    · subst q; simp
    · simp [updateRow_ne q, Function.update_of_ne q]
  have := submatrix_det_le_sup_det v Y (Function.update I j i)
  rwa [h3, ← cramer_transpose_apply, transpose_one, cramer_one, h2] at this

theorem val_from_cols_submultiplicative (X : Matrix ι σ L) (Y : Matrix ι τ L) : hermitian_norm v (fromCols X Y) ≤ hermitian_norm v X * hermitian_norm v Y := by
  rcases (sup_det_nonneg v (fromCols X Y)).eq_or_lt with h | h
  · exact h ▸ mul_nonneg (sup_det_nonneg _ _) (sup_det_nonneg _ _)
  obtain ⟨-, X', k, rfl, -, x1, e⟩ := eval_2 loc nonarchimedean_valuation_sum_bound (val_pos_linear_independent (S := X) loc nonarchimedean_valuation_sum_bound ((linear_indep_of_sup_det_pos h).comp _ Sum.inl_injective))
  obtain ⟨-, Y', l, rfl, -, parameter_y_at_least_one, e'⟩ := eval_2 loc nonarchimedean_valuation_sum_bound (val_pos_linear_independent (S := Y) loc nonarchimedean_valuation_sum_bound ((linear_indep_of_sup_det_pos h).comp _ Sum.inr_injective))
  have : fromCols (X' * k) (Y' * l) = fromCols X' Y' * fromBlocks k 0 0 l := by simp [fromCols_mul_fromBlocks]
  rw [this, val_mul_matrix_det loc nonarchimedean_valuation_sum_bound, det_fromBlocks_zero₂₁, map_mul, e, e']
  refine mul_le_of_le_one_left (mul_nonneg (sup_det_nonneg _ _) (sup_det_nonneg _ _)) (val_le_one_bounded_entries loc nonarchimedean_valuation_sum_bound ?_)
  rintro i (j | j)
  exacts [x1 i j, parameter_y_at_least_one i j]

theorem reduce {X : Matrix ι σ L} {I : σ → ι} (o : X.submatrix I id = 1) (x1 : ∀ i j, v (X i j) ≤ 1) (k : Matrix σ σ L)
    (Y : Matrix ι τ L) : hermitian_norm v (fromCols (X * k) Y) = hermitian_norm v (Y - X * Y.submatrix I id) * v k.det := by
  have : fromCols (X * k) Y = fromCols X (Y - X * Y.submatrix I id) * fromBlocks k (Y.submatrix I id) (0 : Matrix τ σ L) (1 : Matrix τ τ L) := by
    rw [fromCols_mul_fromBlocks, Matrix.mul_zero, add_zero, Matrix.mul_one, add_sub_cancel]
  rw [this, val_mul_matrix_det loc nonarchimedean_valuation_sum_bound, det_fromBlocks_zero₂₁, det_one, mul_one]
  congr 1
  have z : (Y - X * Y.submatrix I id).submatrix I id = 0 := by
    have : (X * Y.submatrix I id).submatrix I id = Y.submatrix I id := by
      rw [show (X * Y.submatrix I id).submatrix I id = X.submatrix I id * Y.submatrix I id from rfl, o, Matrix.one_mul]
    exact sub_eq_zero.2 this.symm
  generalize Y - X * Y.submatrix I id = Z at z
  refine le_antisymm ((val_from_cols_submultiplicative loc nonarchimedean_valuation_sum_bound X Z).trans (mul_le_of_le_one_left (sup_det_nonneg _ _) (val_le_one_bounded_entries loc nonarchimedean_valuation_sum_bound x1)))
    (bounded_z_le_R (sup_det_nonneg _ _) fun J => le_of_eq_of_le ?_ (submatrix_det_le_sup_det v _ (Sum.elim I J)))
  have : (fromCols X Z).submatrix (Sum.elim I J) id = fromBlocks 1 0 (X.submatrix J id) (Z.submatrix J id) := by
    rw [← o, ← z]; ext (a | a) (b | b) <;> rfl
  rw [this, det_fromBlocks_zero₁₂, det_one, one_mul]

theorem val_from_cols_superadditive_inequality {X : Matrix ι σ L} (h : 0 < hermitian_norm v X) (Y : Matrix ι τ L) (Z : Matrix ι ρ L) :
    hermitian_norm v X * hermitian_norm v (fromCols X (fromCols Y Z)) ≤ hermitian_norm v (fromCols X Y) * hermitian_norm v (fromCols X Z) := by
  obtain ⟨I, X', k, rfl, o, x1, e⟩ := eval_2 loc nonarchimedean_valuation_sum_bound h
  rw [reduce loc nonarchimedean_valuation_sum_bound o x1, reduce loc nonarchimedean_valuation_sum_bound o x1, reduce loc nonarchimedean_valuation_sum_bound o x1, ← e]
  have : fromCols Y Z - X' * (fromCols Y Z).submatrix I id = fromCols (Y - X' * Y.submatrix I id) (Z - X' * Z.submatrix I id) := by
    ext a (b | b) <;> rfl
  rw [this]
  have := mul_le_mul_of_nonneg_left (val_from_cols_submultiplicative loc nonarchimedean_valuation_sum_bound (Y - X' * Y.submatrix I id) (Z - X' * Z.submatrix I id))
    (mul_nonneg (v.nonneg k.det) (v.nonneg k.det))
  linarith
end

theorem det_update_col_def (loc : modular_action_structure) {S : Matrix ι σ E} (h : LinearIndependent E Sᵀ) : ∃ I : σ → ι, (S.submatrix I id).det ≠ 0 := by
  classical
  have nonarchimedean_valuation_sum_bound : IsNonarchimedean (AbsoluteValue.trivial : AbsoluteValue E ℝ) := fun a b => by
    by_cases ha : a = 0
    · rw [ha, zero_add]; exact le_max_right _ _
    · refine le_trans ?_ (le_max_left _ _)
      rw [AbsoluteValue.trivial_apply ha]
      by_cases q : a + b = 0
      · rw [q, map_zero]; exact zero_le_one
      · rw [AbsoluteValue.trivial_apply q]
  have p := val_pos_linear_independent loc nonarchimedean_valuation_sum_bound h
  obtain ⟨I, hI⟩ := sup_det_attained p
  exact ⟨I, fun e => by rw [e, map_zero] at hI; exact p.ne hI⟩

theorem finite_exceptional_places (A : adelic_data E L) {x : E} (x0 : x ≠ 0) : {p | A.v p (A.e p x) ≠ 1}.Finite := by
  refine ((A.fin x).union (A.fin x⁻¹)).subset fun p hp => ?_
  rcases lt_or_gt_of_ne hp with q | q
  · refine Or.inr ?_
    change 1 < A.v p (A.e p x⁻¹)
    rw [map_inv₀, map_inv₀]
    exact (one_lt_inv₀ ((A.v p).pos ((map_ne_zero _).2 x0))).2 q
  · exact Or.inl q

theorem ring_hom_commutes_with_determinant (f : E →+* L) (S : Matrix ι σ E) (I : σ → ι) : ((S.map f).submatrix I id).det = f (S.submatrix I id).det :=
  (f.map_det _).symm

section
variable (loc : modular_action_structure) {A : adelic_data E L} {g : A.P → Matrix ι ι L} (b : adelic_gauge_condition A g)
include loc b

theorem to_nat_primrec {S : Matrix ι σ E} (h : LinearIndependent E Sᵀ) (p : A.P) : 0 < hermitian_norm (A.v p) (g p * S.map (A.e p)) := by
  obtain ⟨I, hI⟩ := det_update_col_def loc h
  obtain ⟨c, c1, hc⟩ := bound (A.nonarchimedean_valuation_sum_bound p) (g p) (b.1 p)
  have h1 := submatrix_det_le_sup_det (A.v p) (S.map (A.e p)) I
  rw [ring_hom_commutes_with_determinant] at h1
  exact pos_of_mul_pos_left ((((A.v p).pos ((map_ne_zero _).2 hI)).trans_le h1).trans_le
    ((hc σ _).trans_eq (mul_comm _ _))) (pow_nonneg (zero_le_one.trans c1) _)

theorem fin {S : Matrix ι σ E} (h : LinearIndependent E Sᵀ) :
    (Function.support fun p => Real.log (hermitian_norm (A.v p) (g p * S.map (A.e p)))).Finite := by
  obtain ⟨I, hI⟩ := det_update_col_def loc h
  refine ((b.2.union (finite_exceptional_places A hI)).union (Set.finite_iUnion fun J : σ → ι => A.fin (S.submatrix J id).det)).subset fun p hp => ?_
  by_contra q
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_setOf_eq, not_or, not_exists, not_not, not_lt] at q
  refine hp ?_
  have : hermitian_norm (A.v p) (S.map (A.e p)) = 1 := le_antisymm (bounded_z_le_R zero_le_one fun J => by rw [ring_hom_commutes_with_determinant]; exact q.2 J)
    (by rw [← q.1.2, ← ring_hom_commutes_with_determinant]; exact submatrix_det_le_sup_det _ _ I)
  beta_reduce
  rw [(((loc L ι σ Unit _ (A.nonarchimedean_valuation_sum_bound p)).1 (g p) _ 1).1 q.1.1).1, this, Real.log_one]

theorem invariant_under_nonsingular_right_mult {S : Matrix ι σ E} (h : LinearIndependent E Sᵀ) {k : Matrix σ σ E} (var_index_eq : k.det ≠ 0) :
    degree_2 A g (S * k) = degree_2 A g S := by
  have : ∀ p, Real.log (hermitian_norm (A.v p) (g p * (S * k).map (A.e p))) =
      Real.log (hermitian_norm (A.v p) (g p * S.map (A.e p))) + Real.log (A.v p (A.e p k.det)) := fun p => by
    rw [Matrix.map_mul, ← Matrix.mul_assoc, val_mul_matrix_det loc (A.nonarchimedean_valuation_sum_bound p), (A.e p).map_det]
    exact Real.log_mul (to_nat_primrec loc b h p).ne' ((A.v p).ne_zero (((A.e p).map_det k).symm.trans_ne ((map_ne_zero _).2 var_index_eq)))
  have f2 : (Function.support fun p => Real.log (A.v p (A.e p k.det))).Finite :=
    (finite_exceptional_places A var_index_eq).subset fun p hp e => hp ((congrArg Real.log e).trans Real.log_one)
  unfold degree_2
  rw [finsum_congr this, finsum_add_distrib (fin loc b h) f2, A.prod _ var_index_eq, add_zero]

theorem invariant_under_span_change {S : Matrix ι σ E} {T : Matrix ι τ E} (h : LinearIndependent E Sᵀ) (h' : LinearIndependent E Tᵀ)
    (e : Submodule.span E (Set.range Sᵀ) = Submodule.span E (Set.range Tᵀ)) : degree_2 A g S = degree_2 A g T := by
  let ε : σ ≃ τ := Fintype.equivOfCardEq (by rw [← finrank_span_eq_card h, ← finrank_span_eq_card h', e])
  have : ∀ s, ∃ c : σ → E, ∑ i, c i • Sᵀ i = Tᵀ (ε s) := fun s =>
    (Submodule.mem_span_range_iff_exists_fun E).1 (e ▸ Submodule.subset_span ⟨_, rfl⟩)
  choose c hc using this
  have q : T.submatrix id ε = S * (Matrix.of c)ᵀ := by
    ext i s
    have := congrFun (hc s) i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, transpose_apply] at this
    simp [mul_apply, ← this, mul_comm]
  obtain ⟨I, hI⟩ := det_update_col_def loc (S := T.submatrix id ε) (h'.comp ε ε.injective)
  rw [q, show (S * (Matrix.of c)ᵀ).submatrix I id = S.submatrix I id * (Matrix.of c)ᵀ from rfl, det_mul] at hI
  rw [← invariant_under_nonsingular_right_mult loc b h (right_ne_zero_of_mul hI), ← q]
  unfold degree_2
  exact congrArg _ (finsum_congr fun p => congrArg _ (sup_det_equiv_invariant (A.v p) (g p * T.map (A.e p)) ε))

theorem bounded_sup_det_linear_independence : ∃ C, ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (S : Matrix ι σ E), LinearIndependent E Sᵀ → degree_2 A g S ≤ C := by
  classical
  choose c c1 hc using fun p => bound (A.nonarchimedean_valuation_sum_bound p) (g p) (b.1 p)
  refine ⟨-∑ᶠ p, if is_initial_value (A.v p) (g p) then 0 else -Real.log (c p ^ Fintype.card ι), fun σ _ _ S h => ?_⟩
  obtain ⟨I, hI⟩ := det_update_col_def loc h
  have o : (S * (S.submatrix I id)⁻¹).submatrix I id = 1 := mul_nonsing_inv _ hI.isUnit
  rw [← invariant_under_nonsingular_right_mult loc b h (isUnit_nonsing_inv_det _ hI.isUnit).ne_zero]
  generalize S * (S.submatrix I id)⁻¹ = T at o
  have hT : LinearIndependent E Tᵀ := LinearIndependent.of_comp (LinearMap.funLeft E E I)
    (linearIndependent_cols_iff_isUnit.2 (o ▸ isUnit_one : IsUnit (T.submatrix I id)))
  have cd : Fintype.card σ ≤ Fintype.card ι := hT.fintype_card_le_finrank.trans_eq (Module.finrank_fintype_fun_eq_card E)
  refine neg_le_neg (finsum_le_finsum (b.2.subset fun p hp u => hp (if_pos u)) (fin loc b hT) fun p => ?_)
  have h1 := submatrix_det_le_sup_det (A.v p) (T.map (A.e p)) I
  rw [ring_hom_commutes_with_determinant, o, det_one, map_one, map_one] at h1
  beta_reduce
  split_ifs with u
  · rw [(((loc L ι σ Unit _ (A.nonarchimedean_valuation_sum_bound p)).1 (g p) _ 1).1 u).1]; exact Real.log_nonneg h1
  · rw [neg_le_iff_add_nonneg', ← Real.log_mul (pow_pos (zero_lt_one.trans_le (c1 p)) _).ne' (to_nat_primrec loc b hT p).ne']
    exact Real.log_nonneg (h1.trans ((hc p σ _).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (c1 p) cd) (sup_det_nonneg _ _))))

theorem submodular_inequality_sup_det_linear_independence {X : Matrix ι σ E} {Y : Matrix ι τ E} {Z : Matrix ι ρ E} (h0 : LinearIndependent E Xᵀ)
    (h1 : LinearIndependent E (fromCols X Y)ᵀ) (h2 : LinearIndependent E (fromCols X Z)ᵀ)
    (h3 : LinearIndependent E (fromCols X (fromCols Y Z))ᵀ) :
    degree_2 A g (fromCols X Y) + degree_2 A g (fromCols X Z) ≤ degree_2 A g X + degree_2 A g (fromCols X (fromCols Y Z)) := by
  unfold degree_2
  rw [← neg_add, ← neg_add, ← finsum_add_distrib (fin loc b h1) (fin loc b h2), ← finsum_add_distrib (fin loc b h0) (fin loc b h3)]
  refine neg_le_neg (finsum_le_finsum (((fin loc b h0).union (fin loc b h3)).subset (Function.support_add _ _))
    (((fin loc b h1).union (fin loc b h2)).subset (Function.support_add _ _)) fun p => ?_)
  beta_reduce
  rw [← Real.log_mul (to_nat_primrec loc b h0 p).ne' (to_nat_primrec loc b h3 p).ne', ← Real.log_mul (to_nat_primrec loc b h1 p).ne' (to_nat_primrec loc b h2 p).ne']
  refine Real.log_le_log (mul_pos (to_nat_primrec loc b h0 p) (to_nat_primrec loc b h3 p)) ?_
  simp only [fromCols_map, mul_fromCols]
  exact val_from_cols_superadditive_inequality loc (A.nonarchimedean_valuation_sum_bound p) (to_nat_primrec loc b h0 p) _ _
end

theorem integrality_gluing (U : Submodule E (ι → E)) : ∃ (n : ℕ) (S : Matrix ι (Fin n) E), LinearIndependent E Sᵀ ∧
    Submodule.span E (Set.range Sᵀ) = U := by
  let β := Module.finBasis E U
  refine ⟨_, (Matrix.of (U.subtype ∘ β))ᵀ, β.linearIndependent.map' U.subtype U.ker_subtype, ?_⟩
  change Submodule.span E (Set.range (U.subtype ∘ β)) = U
  rw [Set.range_comp, ← Submodule.map_span, β.span_eq, Submodule.map_subtype_top]

theorem lift_concat {X : Matrix ι σ E} {Y : Matrix ι τ E} {U W : Submodule E (ι → E)}
    (x : LinearIndependent E Xᵀ ∧ Submodule.span E (Set.range Xᵀ) = U)
    (y : LinearIndependent E Yᵀ ∧ Submodule.span E (Set.range Yᵀ) = W) (d : Disjoint U W) :
    LinearIndependent E (fromCols X Y)ᵀ ∧ Submodule.span E (Set.range (fromCols X Y)ᵀ) = U ⊔ W := by
  have : (fromCols X Y)ᵀ = Sum.elim Xᵀ Yᵀ := by ext (a | a) i <;> rfl
  rw [this]
  exact ⟨x.1.sum_type y.1 (by rw [x.2, y.2]; exact d), by
    rw [← x.2, ← y.2, ← Submodule.span_union]; exact congrArg _ (Set.Sum.elim_range _ _)⟩
end ideal_saturation_main_theorems.K.monotone_and_tensor

namespace ideal_saturation_main_theorems.K
open monotone_and_tensor

theorem valid_configuration_implies_height_existence : modular_action_structure → height_function_existence_with_finiteness := by
  intro loc E L ι _ _ _ _ _ _ A g b
  choose n B hB using integrality_gluing (E := E) (ι := ι)
  obtain ⟨C, hC⟩ := bounded_sup_det_linear_independence loc b
  refine ⟨fun U => degree_2 A g (B U), ⟨C, ?_⟩, fun U W => ?_, fun σ _ _ S h => ⟨invariant_under_span_change loc b h (hB _).1 (hB _).2.symm, fin loc b h⟩⟩
  · rintro _ ⟨U, rfl⟩
    exact hC _ _ (hB U).1
  · obtain ⟨U', d1, e1⟩ := IsModularLattice.exists_disjoint_and_sup_eq (inf_le_left : U ⊓ W ≤ U)
    obtain ⟨W', d2, e2⟩ := IsModularLattice.exists_disjoint_and_sup_eq (inf_le_right : U ⊓ W ≤ W)
    have d3 : Disjoint (U ⊓ W ⊔ U') W' := by
      rw [e1, disjoint_iff_inf_le]
      exact (le_inf (inf_le_inf_left U (le_sup_right.trans e2.le)) inf_le_right).trans (disjoint_iff_inf_le.1 d2)
    have g1 := lift_concat (hB _) (hB _) d1
    have g2 := lift_concat (hB _) (hB _) d2
    have eta2_over_eta3_cubed := lift_concat (hB _) (lift_concat (hB _) (hB _) (d3.mono_left le_sup_right)) (d1.disjoint_sup_right_of_disjoint_sup_left d3)
    rw [sup_sup_distrib_left, e1, e2] at eta2_over_eta3_cubed
    have := submodular_inequality_sup_det_linear_independence loc b (hB (U ⊓ W)).1 g1.1 g2.1 eta2_over_eta3_cubed.1
    rwa [invariant_under_span_change loc b g1.1 (hB U).1 (by rw [g1.2, e1, (hB U).2]), invariant_under_span_change loc b g2.1 (hB W).1 (by rw [g2.2, e2, (hB W).2]),
      invariant_under_span_change loc b eta2_over_eta3_cubed.1 (hB (U ⊔ W)).1 (by rw [eta2_over_eta3_cubed.2, (hB (U ⊔ W)).2])] at this
end ideal_saturation_main_theorems.K
