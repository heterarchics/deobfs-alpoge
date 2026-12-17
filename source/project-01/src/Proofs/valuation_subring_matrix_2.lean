import Proofs.adelic_height_polynomial

noncomputable section
open Matrix
namespace ideal_saturation_main_theorems.K
namespace finite_orbit_finiteness
variable {E L ι σ τ ρ : Type} [Field E] [Field L] [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  [Fintype ρ] [DecidableEq ρ] {v : AbsoluteValue L ℝ}

theorem det_of_subfield_matrix {O : Subring L} {M : Matrix ι ι L} (h : ∀ i j, M i j ∈ O) : M.det ∈ O := by
  rw [det_apply']
  exact sum_mem fun _ _ => mul_mem (intCast_mem _ _) (prod_mem fun _ _ => h _ _)
omit [Fintype ι] [DecidableEq ι] [DecidableEq σ] [Fintype τ] [DecidableEq τ] in
theorem matrix_mul_mem_subring {O : Subring L} {M : Matrix ι σ L} {M' : Matrix σ τ L} (h : ∀ i j, M i j ∈ O) (h' : ∀ i j, M' i j ∈ O) (i j) : (M * M') i j ∈ O :=
  sum_mem fun _ _ => mul_mem (h _ _) (h' _ _)
theorem inverse_matrix_mem_subfield {F : Subfield L} {M : Matrix ι ι L} (h : ∀ i j, M i j ∈ F) (i j) : M⁻¹ i j ∈ F := by
  rw [inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, adjugate_apply]
  refine mul_mem (inv_mem (det_of_subfield_matrix (O := F.toSubring) h)) (det_of_subfield_matrix (O := F.toSubring) fun a b => ?_)
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [one_mem _, zero_mem _, h a b]

def int (nonarchimedean_valuation_sum_bound : IsNonarchimedean v) : Subring L where
  carrier := {x | v x ≤ 1}
  mul_mem' a b := (v.map_mul _ _).trans_le (mul_le_one₀ a (v.nonneg _) b)
  one_mem' := v.map_one.le
  add_mem' a b := (nonarchimedean_valuation_sum_bound _ _).trans (max_le a b)
  zero_mem' := v.map_zero.trans_le zero_le_one
  neg_mem' a := (v.map_neg _).trans_le a

theorem valuation_unit_product_matrix_valuation_subring {x y : L} (a : v x ≤ 1) (b : v y ≤ 1) (h : v (x * y) = 1) : v x = 1 ∧ v y = 1 := by
  rw [v.map_mul] at h
  constructor <;> nlinarith [v.nonneg x, v.nonneg y]

theorem block_diag_valuation_bound {k : Matrix ι ι L} {k' : Matrix σ σ L} (h : is_initial_value v k) (h' : is_initial_value v k') : is_initial_value v (fromBlocks k 0 0 k') :=
  ⟨by rintro (i | i) (j | j) <;> simp [h.1, h'.1], by rw [det_fromBlocks_zero₂₁, v.map_mul, h.2, h'.2, one_mul]⟩
theorem identity_matrix_valuation_bound : is_initial_value v (1 : Matrix ι ι L) := ⟨fun i j => by rw [one_apply]; split_ifs <;> simp, by simp⟩
theorem transpose_valuation_bound {k : Matrix ι ι L} (h : is_initial_value v k) : is_initial_value v kᵀ := ⟨fun i j => h.1 j i, by rw [det_transpose, h.2]⟩

omit [DecidableEq ι] [DecidableEq τ] in
theorem submatrix_valuation_invariance (X : Matrix ι σ L) (e : τ → ι) (h : ∀ i ∉ Set.range e, X i = 0) : hermitian_norm v X = hermitian_norm v (X.submatrix e id) := by
  have n : ∀ {ι : Type} (X : Matrix ι σ L), 0 ≤ hermitian_norm v X := fun X => Real.iSup_nonneg fun _ => v.nonneg _
  refine le_antisymm (Real.iSup_le (fun I => ?_) (n _)) (Real.iSup_le (fun I => le_ciSup_of_le (Finite.bddAbove_range _) (e ∘ I) le_rfl) (n _))
  by_cases c : ∀ s, I s ∈ Set.range e
  · choose J left_kernel_of_one_minus_eps using c
    obtain rfl : e ∘ J = I := funext left_kernel_of_one_minus_eps
    exact le_ciSup_of_le (Finite.bddAbove_range _) J le_rfl
  · obtain ⟨s, c⟩ := not_forall.1 c
    rw [det_eq_zero_of_row_eq_zero s (congrFun (h _ c)), v.map_zero]
    exact n _

theorem is_adic_complete_span_p {S : Matrix ι σ E} (h : LinearIndependent E Sᵀ) : ∃ (q : ℕ) (S' : Matrix ι (Fin q) E) (h' : Matrix (σ ⊕ Fin q) ι E),
    fromCols S S' * h' = 1 ∧ h' * fromCols S S' = 1 ∧ Nonempty (σ ⊕ Fin q ≃ ι) := by
  obtain ⟨N, c⟩ := (Submodule.span E (Set.range Sᵀ)).exists_isCompl
  let B := ((Module.Basis.span h).prod (Module.finBasis E N)).map (Submodule.prodEquivOfIsCompl _ _ c)
  have e : fromCols S (of fun i j => B (.inr j) i) = (Pi.basisFun E ι).toMatrix B := by
    ext i (j | j) <;> simp [Module.Basis.toMatrix_apply, B]
    exact (congrFun (congrArg Subtype.val (Module.Basis.span_apply h j)) i).symm
  exact ⟨_, _, B.toMatrix (Pi.basisFun E ι), e ▸ Module.Basis.toMatrix_mul_toMatrix_flip _ _, e ▸ Module.Basis.toMatrix_mul_toMatrix_flip _ _,
    ⟨B.indexEquiv (Pi.basisFun E ι)⟩⟩

omit [DecidableEq ι] in
theorem nat_coe_le_top {S : Matrix ι σ E} {S' : Matrix σ ι E} (h : S' * S = 1) : LinearIndependent E Sᵀ :=
  mulVec_injective_iff.1 (Function.LeftInverse.injective (g := S'.mulVec) fun x => by rw [mulVec_mulVec, h, one_mulVec])
theorem left {S : Matrix ι σ E} (h : LinearIndependent E Sᵀ) : ∃ S' : Matrix σ ι E, S' * S = 1 := by
  obtain ⟨q, S', h', -, e, -⟩ := is_adic_complete_span_p h
  exact ⟨h'.toRows₁, Matrix.ext fun i j => (congrFun (congrFun e (.inl i)) (.inl j)).trans (by simp [one_apply])⟩

variable (lo : modular_action_structure) (nonarchimedean_valuation_sum_bound : IsNonarchimedean v)
include lo nonarchimedean_valuation_sum_bound
theorem det_invariant_under_unimodular_left_mult {k : Matrix ι ι L} (h : is_initial_value v k) (S : Matrix ι σ L) : hermitian_norm v (k * S) = hermitian_norm v S := (((lo L ι σ Unit v nonarchimedean_valuation_sum_bound).1 k S 1).1 h).1
theorem inverse_of_unimodular_is_unimodular {k : Matrix ι ι L} (h : is_initial_value v k) : is_initial_value v k⁻¹ := (((lo L ι ι Unit v nonarchimedean_valuation_sum_bound).1 k 1 1).1 h).2.1
theorem Q_to_B (S : Matrix ι σ L) (f : σ → ι) (h : ∀ i ∉ Set.range f, S i = 0) : hermitian_norm v S = v (S.submatrix f id).det :=
  ((lo L ι σ Unit v nonarchimedean_valuation_sum_bound).1 1 S 1).2.2.2 f h
theorem squared_norm_vector (S : Matrix ι ι L) : hermitian_norm v S = v S.det := Q_to_B lo nonarchimedean_valuation_sum_bound S id fun i n => (n ⟨i, rfl⟩).elim

theorem block_factorization_over_subfield (F : Subfield L) (η : σ ⊕ τ ≃ ι) {g : Matrix ι (σ ⊕ τ) L} (h : ∀ i j, g i j ∈ F) : ∃ (k : Matrix (σ ⊕ τ) (σ ⊕ τ) L) (a : _) (b : _) (c : _),
    g.submatrix η id = k * fromBlocks a b 0 c ∧ is_initial_value v k ∧ ∀ i j, k i j ∈ F := by
  obtain ⟨k, b, e, u, -, -, m⟩ := (lo L _ ι Unit v nonarchimedean_valuation_sum_bound).2 F (fun _ => ()) (Sum.elim 1 0) (g.submatrix η id) (fun _ _ n => (n rfl).elim) fun _ _ => h _ _
  refine ⟨k, b.toBlocks₁₁, b.toBlocks₁₂, b.toBlocks₂₂, ?_, u, fun i j => (m i j).1⟩
  rw [e, ← show b.toBlocks₂₁ = 0 from Matrix.ext fun i j => (m (.inr i) (.inl j)).2.2 one_pos, fromBlocks_toBlocks]

theorem det_mul_fromBlocks (a : Matrix ρ ρ L) (b : Matrix ρ σ L) (X : Matrix ι σ L) (η : σ ⊕ τ ≃ ι) : hermitian_norm v a * hermitian_norm v X = hermitian_norm v (fromBlocks a b 0 X) := by
  obtain ⟨k, x, y, z, e, u, -⟩ := block_factorization_over_subfield lo nonarchimedean_valuation_sum_bound ⊤ η (g := fromCols X 0) fun _ _ => trivial
  have e : X.submatrix η id = k * fromRows x (0 : Matrix τ σ L) := Matrix.ext fun i j => (congrFun (congrFun e i) (.inl j)).trans (by simp [mul_apply])
  have : (fromBlocks a b 0 X).submatrix (Sum.map id η) id = fromBlocks (1 : Matrix ρ ρ L) 0 0 k * fromBlocks a b 0 (fromRows x (0 : Matrix τ σ L)) := by
    simp only [fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, ← e]
    ext (i | i) (j | j) <;> rfl
  rw [submatrix_valuation_invariance X η fun i n => (n (η.surjective i)).elim, submatrix_valuation_invariance _ (Sum.map id η) fun i n => (n (Function.surjective_id.sumMap η.surjective i)).elim,
    this, e, det_invariant_under_unimodular_left_mult lo nonarchimedean_valuation_sum_bound u, det_invariant_under_unimodular_left_mult lo nonarchimedean_valuation_sum_bound (block_diag_valuation_bound identity_matrix_valuation_bound u), squared_norm_vector lo nonarchimedean_valuation_sum_bound, Q_to_B lo nonarchimedean_valuation_sum_bound _ .inl (by rintro (i | i) n; exacts [(n ⟨i, rfl⟩).elim, rfl]),
    Q_to_B lo nonarchimedean_valuation_sum_bound _ (Sum.map id .inl) (by
      rintro (i | i | i) n
      exacts [(n ⟨.inl i, rfl⟩).elim, (n ⟨.inr i, rfl⟩).elim, funext (by rintro (j | j) <;> rfl)]), ← v.map_mul, ← det_fromBlocks_zero₂₁ a b]
  congr 2
  ext (i | i) (j | j) <;> rfl

theorem global_map {M M' : Matrix ι (σ ⊕ τ) L} (η : σ ⊕ τ ≃ ι) (h : M'ᵀ * M = 1) : hermitian_norm v M.toCols₁ * hermitian_norm v M' = hermitian_norm v M'.toCols₂ := by
  obtain ⟨k, x, y, z, e, u, -⟩ := block_factorization_over_subfield lo nonarchimedean_valuation_sum_bound ⊤ η (g := M) fun _ _ => trivial
  have s : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (X : Matrix ι ρ L), hermitian_norm v X = hermitian_norm v (X.submatrix η id) := fun X =>
    submatrix_valuation_invariance X η fun i n => (n (η.surjective i)).elim
  have e1 : M.toCols₁.submatrix η id = k * fromRows x (0 : Matrix τ σ L) := Matrix.ext fun i j => (congrFun (congrFun e i) (.inl j)).trans (by simp [mul_apply])
  obtain ⟨b, hb⟩ : ∃ b, b = kᵀ * M'.submatrix η id := ⟨_, rfl⟩
  have p : bᵀ * fromBlocks x y 0 z = 1 := by
    rw [hb, transpose_mul, transpose_transpose, Matrix.mul_assoc, ← e, transpose_submatrix, submatrix_mul_equiv, h, submatrix_id_id]
  rw [← fromBlocks_toBlocks b, fromBlocks_transpose, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj] at p
  simp only [Matrix.mul_zero, add_zero] at p
  have q : b.toBlocks₁₂ = 0 := transpose_eq_zero.1 (by
    rw [← Matrix.mul_one b.toBlocks₁₂ᵀ, ← mul_eq_one_comm.1 p.1, ← Matrix.mul_assoc, p.2.2.1, Matrix.zero_mul])
  have d := congrArg det p.1
  rw [s, s M', s M'.toCols₂, e1, det_invariant_under_unimodular_left_mult lo nonarchimedean_valuation_sum_bound u, ← det_invariant_under_unimodular_left_mult lo nonarchimedean_valuation_sum_bound (transpose_valuation_bound u) (M'.submatrix η id), ← det_invariant_under_unimodular_left_mult lo nonarchimedean_valuation_sum_bound (transpose_valuation_bound u) (M'.toCols₂.submatrix η id), ← hb,
    show kᵀ * M'.toCols₂.submatrix η id = b.toCols₂ from hb ▸ rfl, squared_norm_vector lo nonarchimedean_valuation_sum_bound b, Q_to_B lo nonarchimedean_valuation_sum_bound _ .inl (by rintro (i | i) n; exacts [(n ⟨i, rfl⟩).elim, rfl]),
    Q_to_B lo nonarchimedean_valuation_sum_bound _ .inr (by rintro (i | i) n; exacts [congrFun q i, (n ⟨i, rfl⟩).elim]), ← v.map_mul]
  rw [det_mul, det_transpose, det_one, mul_comm] at d
  exact congrArg v ((congrArg (x.det * det ·) (fromBlocks_toBlocks b).symm).trans (by
    simp only [q, det_fromBlocks_zero₁₂, ← mul_assoc, d, one_mul]; rfl))

omit nonarchimedean_valuation_sum_bound
variable [CharZero E] [IsAlgClosed L] {A : adelic_data E L}
theorem add_totalDegree_le_max (dl : height_function_existence_with_finiteness) {ι' σ' : Type} [Fintype ι'] [DecidableEq ι'] [Fintype σ'] [DecidableEq σ'] {g : A.P → Matrix ι ι L} {g' : A.P → Matrix ι' ι' L}
    {g'' : A.P → Matrix ρ ρ L} (b : adelic_gauge_condition A g) (b' : adelic_gauge_condition A g') {S : Matrix ι σ E} {S' : Matrix ι' σ' E} {S'' : Matrix ρ τ E}
    (l : LinearIndependent E Sᵀ) (l' : LinearIndependent E S'ᵀ) (h : ∀ p, hermitian_norm (A.v p) (g p * S.map (A.e p)) * hermitian_norm (A.v p) (g' p * S'.map (A.e p)) =
      hermitian_norm (A.v p) (g'' p * S''.map (A.e p))) : degree_2 A g S + degree_2 A g' S' = degree_2 A g'' S'' := by
  have pos : ∀ {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] {g : A.P → Matrix ι ι L} {S : Matrix ι σ E}, adelic_gauge_condition A g →
      LinearIndependent E Sᵀ → ∀ p, hermitian_norm (A.v p) (g p * S.map (A.e p)) ≠ 0 := fun {ι σ _ _ _ _ g S} b l p => by
    obtain ⟨T, e⟩ := left l
    refine (((lo L ι σ Unit _ (A.nonarchimedean_valuation_sum_bound p)).1 1 _ 1).2.2.1 (nat_coe_le_top (S' := T.map (A.e p) * (g p)⁻¹) ?_)).ne'
    rw [Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ (b.1 p).isUnit, ← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _)]
  obtain ⟨_, -, -, f⟩ := dl E L ι A g b
  obtain ⟨_, -, -, f'⟩ := dl E L ι' A g' b'
  rw [degree_2, degree_2, degree_2, ← neg_add, ← finsum_add_distrib (f _ S l).2 (f' _ S' l').2]
  exact congrArg _ (finsum_congr fun p => by rw [← h, Real.log_mul (pos b l p) (pos b' l' p)])

omit lo [CharZero E] [IsAlgClosed L] [DecidableEq ι] in
theorem empty_columns_is_zero (g : A.P → Matrix ι ι L) (S : Matrix ι (Fin 0) E) : degree_2 A g S = 0 := by simp [degree_2, hermitian_norm]
omit lo [CharZero E] [IsAlgClosed L] [DecidableEq ι] [DecidableEq ρ] in
theorem commutator_N_d {g : A.P → Matrix ι ι L} {g' : A.P → Matrix ρ ρ L} {S : Matrix ι σ E} {S' : Matrix ρ σ E}
    (h : ∀ p, hermitian_norm (A.v p) (g p * S.map (A.e p)) = hermitian_norm (A.v p) (g' p * S'.map (A.e p))) : degree_2 A g S = degree_2 A g' S' := by simp only [degree_2, h]
end finite_orbit_finiteness
open finite_orbit_finiteness

set_option maxHeartbeats 800000 in
theorem bivariate_polynomial_substitution : modular_action_structure → height_function_existence_with_finiteness → height_strict_increase_property → matrix_split_data := by
  intro lo dl ex E L ι _ _ _ _ _ _ A g sc_iterate_predicate F hF
  obtain ⟨δ, mollified_bound, sum_is_type_fn, hδ⟩ := dl E L ι A g sc_iterate_predicate
  obtain ⟨N, ε, ε0, hN⟩ := ex E _ δ mollified_bound sum_is_type_fn
  obtain ⟨s, H, l, rfl⟩ : ∃ (s : ℕ) (H : Matrix ι (Fin s) E), LinearIndependent E Hᵀ ∧ LinearMap.range H.mulVecLin = N :=
    ⟨_, (of (N.subtype ∘ Module.finBasis E N))ᵀ, (Module.finBasis E N).linearIndependent.map' _ N.ker_subtype, (range_mulVecLin _).trans (by
      show Submodule.span E (Set.range (N.subtype ∘ Module.finBasis E N)) = N
      rw [Set.range_comp, ← Submodule.map_span, Module.Basis.span_eq, Submodule.map_subtype_top])⟩
  replace hδ : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] {S : Matrix ι σ E}, LinearIndependent E Sᵀ → degree_2 A g S = δ (LinearMap.range S.mulVecLin) :=
    fun l => (hδ _ _ l).1.trans (congrArg δ (range_mulVecLin _).symm)
  obtain ⟨r, H', h', e1, e2, ⟨η⟩⟩ := is_adic_complete_span_p l
  choose k a b c e u m using fun p => block_factorization_over_subfield lo (A.nonarchimedean_valuation_sum_bound p) (F p) η (g := g p * (fromCols H H').map (A.e p))
    (matrix_mul_mem_subring (O := (F p).toSubring) (hF p).2 fun i j => (hF p).1 _)
  have metric_det_is_unit := fun p => Ne.isUnit fun z : (k p).det = 0 => by simpa [z] using (u p).2
  have dt : ∀ p, (k p).det * ((a p).det * (c p).det) * ((h'.map (A.e p)).submatrix id η).det = (g p).det := fun p => by
    rw [← det_fromBlocks_zero₂₁ _ (b p), ← det_mul, ← e, ← det_mul, ← submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.mul_assoc, ← Matrix.map_mul, e1,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, det_submatrix_equiv_self]
  have eval_composed_with_w_nonzero := fun p => mul_ne_zero_iff.1 (right_ne_zero_of_mul (left_ne_zero_of_mul ((dt p).trans_ne (sc_iterate_predicate.1 p))))
  have proper_subgroup_existence : {p | ¬ (is_initial_value (A.v p) (a p) ∧ is_initial_value (A.v p) (c p))}.Finite := (sc_iterate_predicate.2.union (Set.finite_iUnion fun q : ι × (Fin s ⊕ Fin r) =>
      (A.fin (fromCols H H' q.1 q.2)).union (A.fin (h' q.2 q.1)))).subset fun p n => by_contra fun y => n (by
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_setOf_eq, not_or, not_exists, not_lt, not_not, Prod.forall] at y
    have i := matrix_mul_mem_subring (O := int (A.nonarchimedean_valuation_sum_bound p)) (inverse_of_unimodular_is_unimodular lo (A.nonarchimedean_valuation_sum_bound p) (u p)).1 (M' := (g p * (fromCols H H').map (A.e p)).submatrix η id) fun i j =>
      matrix_mul_mem_subring (O := int (A.nonarchimedean_valuation_sum_bound p)) y.1.1 (fun i j => (y.2 i j).1) _ _
    rw [e, nonsing_inv_mul_cancel_left _ _ (metric_det_is_unit p)] at i
    have ia := fun x y => i (.inl x) (.inl y)
    have bounded_integrality_implies_subring := fun x y => i (.inr x) (.inr y)
    have d := mul_mem (det_of_subfield_matrix (M := a p) ia) (det_of_subfield_matrix (M := c p) bounded_integrality_implies_subring)
    have := valuation_unit_product_matrix_valuation_subring (det_of_subfield_matrix ia) (det_of_subfield_matrix bounded_integrality_implies_subring) (valuation_unit_product_matrix_valuation_subring (u p).2.le d (valuation_unit_product_matrix_valuation_subring (mul_mem (s := int (A.nonarchimedean_valuation_sum_bound p)) (u p).2.le d)
      (det_of_subfield_matrix (O := int (A.nonarchimedean_valuation_sum_bound p)) fun i j => (y.2 _ i).2) ((congrArg _ (dt p)).trans y.1.2)).1).2
    exact ⟨⟨ia, this.1⟩, bounded_integrality_implies_subring, this.2⟩)
  have b_prime_anticommutes_with_a : adelic_gauge_condition A a := ⟨fun p => (eval_composed_with_w_nonzero p).1, proper_subgroup_existence.subset fun p => mt And.left⟩
  have span_2 : adelic_gauge_condition A c := ⟨fun p => (eval_composed_with_w_nonzero p).2, proper_subgroup_existence.subset fun p => mt And.right⟩
  have bi : adelic_gauge_condition A fun p => (a p)⁻¹ᵀ := ⟨fun p => by simpa using (eval_composed_with_w_nonzero p).1, proper_subgroup_existence.subset fun p => mt fun y => transpose_valuation_bound (inverse_of_unimodular_is_unimodular lo (A.nonarchimedean_valuation_sum_bound p) y.1)⟩
  have tr : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (S : Matrix (Fin s ⊕ Fin r) σ E) p, hermitian_norm (A.v p) (g p * (fromCols H H' * S).map (A.e p)) =
      hermitian_norm (A.v p) (fromBlocks (a p) (b p) 0 (c p) * S.map (A.e p)) := fun S p => by
    rw [← det_invariant_under_unimodular_left_mult lo (A.nonarchimedean_valuation_sum_bound p) (u p) (_ * _), ← Matrix.mul_assoc, ← e, Matrix.map_mul, ← Matrix.mul_assoc, submatrix_valuation_invariance _ η fun i n => (n (η.surjective i)).elim]
    rfl
  have fourier_transform_sum_a_identity : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] {S : Matrix (Fin s) σ E}, LinearIndependent E Sᵀ →
      degree_2 A a S = δ (LinearMap.range (H * S).mulVecLin) := fun {σ _ _ S} l' => by
    obtain ⟨T, t⟩ := left l
    obtain ⟨T', t'⟩ := left l'
    refine Eq.trans (commutator_N_d fun p => ?_) (hδ (nat_coe_le_top (S' := T' * T) (by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc T, t, Matrix.one_mul, t'])))
    have := tr (fromRows S (0 : Matrix (Fin r) σ E)) p
    simp only [fromCols_mul_fromRows, fromRows_map, Matrix.map_zero _ (map_zero _), fromBlocks_mul_fromRows, Matrix.mul_zero, Matrix.zero_mul, add_zero] at this
    exact (this.trans (submatrix_valuation_invariance _ .inl (by rintro (i | i) n; exacts [(n ⟨i, rfl⟩).elim, rfl]))).symm
  have sc : ∀ (n : ℕ) (S : Matrix (Fin r) (Fin n) E), LinearIndependent E Sᵀ → degree_2 A c S ≤ -(ε / (r + 1)) * n := fun n S l' => by
    cases n with
    | zero => simp [empty_columns_is_zero]
    | succ n =>
      obtain ⟨T', t'⟩ := left l'
      obtain ⟨q, -, -, -, -, ⟨θ⟩⟩ := is_adic_complete_span_p l'
      have x := add_totalDegree_le_max lo dl b_prime_anticommutes_with_a span_2 (g'' := g) (S'' := fromCols H H' * fromBlocks (1 : Matrix (Fin s) (Fin s) E) 0 0 S) (nat_coe_le_top (Matrix.one_mul 1)) l' fun p => by
        rw [tr, det_mul_fromBlocks lo (A.nonarchimedean_valuation_sum_bound p) _ (b p * S.map (A.e p)) _ θ]
        simp [fromBlocks_map, fromBlocks_multiply]
      have t : fromBlocks (1 : Matrix (Fin s) (Fin s) E) 0 0 T' * h' * (fromCols H H' * fromBlocks (1 : Matrix (Fin s) (Fin s) E) 0 0 S) = 1 := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc h', e2]
        simp [fromBlocks_multiply, t']
      rw [fourier_transform_sum_a_identity (nat_coe_le_top (Matrix.one_mul 1)), Matrix.mul_one, hδ (nat_coe_le_top t)] at x
      have := (hN _).2 fun y : LinearMap.range (fromCols H H' * fromBlocks (1 : Matrix (Fin s) (Fin s) E) 0 0 S).mulVecLin ≤ _ => by
        have := Submodule.finrank_mono y
        rw [LinearMap.finrank_range_of_inj (mulVec_injective_iff.2 (nat_coe_le_top t)), LinearMap.finrank_range_of_inj (mulVec_injective_iff.2 l)] at this
        simp at this
      have z : ((n + 1 : ℕ) : ℝ) ≤ r + 1 := by
        have := Fintype.card_congr θ
        simp only [Fintype.card_sum, Fintype.card_fin] at this
        exact_mod_cast (by omega : n + 1 ≤ r + 1)
      have := (mul_le_mul_of_nonneg_left z (by positivity)).trans_eq (div_mul_cancel₀ ε (by positivity))
      linarith
  have scaled_matrix_entry : ∀ {σ : Type} [Fintype σ] {n : ℕ} {S : Matrix (Fin s ⊕ Fin r) (Fin n) E} (f : σ → _), LinearIndependent E Sᵀ → (∀ i ∉ Set.range f, S i = 0) →
      LinearIndependent E (S.submatrix f id)ᵀ := fun {_ _ _ S} f l z => mulVec_injective_iff.1 fun x y q => mulVec_injective_iff.2 l (funext fun i => by
    by_cases w : i ∈ Set.range f
    · obtain ⟨j, rfl⟩ := w
      exact congrFun q j
    · simp [mulVec, z i w])
  refine ⟨s, r, _, h', fun p => (k p).submatrix η.symm id, fun p => (k p)⁻¹.submatrix id η.symm, a, b, c, ε / (r + 1), e1, e2, by positivity,
    fun p => ⟨?_, ?_, ?_, fun i j => ⟨(u p).1 _ _, (inverse_of_unimodular_is_unimodular lo (A.nonarchimedean_valuation_sum_bound p) (u p)).1 _ _, m p _ _, inverse_matrix_mem_subfield (m p) _ _⟩⟩, span_2, fun n S l' _ => sc n S l',
    ⟨fun p => by rw [det_fromBlocks_zero₂₁]; exact mul_ne_zero (bi.1 p) (span_2.1 p), proper_subgroup_existence.subset fun p => mt fun y => block_diag_valuation_bound (transpose_valuation_bound (inverse_of_unimodular_is_unimodular lo (A.nonarchimedean_valuation_sum_bound p) y.1)) y.2⟩,
    fun n S l' z => ?_, fun n S l' z => ?_, fun x y => ?_⟩
  · exact Matrix.ext fun i j => Eq.trans (by simp) (congrFun (congrFun (e p) (η.symm i)) j)
  · rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, mul_nonsing_inv _ (metric_det_is_unit p), submatrix_one_equiv]
  · rw [submatrix_mul_equiv, nonsing_inv_mul _ (metric_det_is_unit p), submatrix_id_id]
  · have l1 := scaled_matrix_entry _ l' z
    obtain ⟨q, S', Q, field_extension_valuation_closure, existence_of_t_and_pi, ⟨θ⟩⟩ := is_adic_complete_span_p l1
    have lq : LinearIndependent E Qᵀᵀ := nat_coe_le_top (S' := (fromCols _ S')ᵀ) (by rw [← transpose_mul, existence_of_t_and_pi, transpose_one])
    have x := add_totalDegree_le_max lo dl bi b_prime_anticommutes_with_a (g'' := a) (S'' := Qᵀ.toCols₂) l1 lq fun p => global_map lo (A.nonarchimedean_valuation_sum_bound p) (M := (a p)⁻¹ᵀ * (fromCols (S.submatrix .inl id) S').map (A.e p)) θ (by
      rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (a p)ᵀ, ← transpose_mul, nonsing_inv_mul _ (eval_composed_with_w_nonzero p).1.isUnit, transpose_one, Matrix.one_mul,
        ← transpose_map, transpose_transpose, ← Matrix.map_mul, existence_of_t_and_pi, Matrix.map_one _ (map_zero _) (map_one _)])
    rw [fourier_transform_sum_a_identity lq, fourier_transform_sum_a_identity (S := Qᵀ.toCols₂) (lq.comp _ Sum.inr_injective), mulVecLin_mul, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2
      (mulVec_surjective_iff_exists_right_inverse.2 ⟨(fromCols _ S')ᵀ, by rw [← transpose_mul, field_extension_valuation_closure, transpose_one]⟩))] at x
    refine le_of_eq_of_le (b := degree_2 A (fun p => (a p)⁻¹ᵀ) (S.submatrix .inl id)) (commutator_N_d fun p => ?_)
      (by linarith [(hN (LinearMap.range (H * Qᵀ.toCols₂).mulVecLin)).1])
    have z : ∀ i, S (.inr i) = 0 := fun i => z _ (by simp)
    refine (submatrix_valuation_invariance _ .inl ?_).trans (congrArg _ (Matrix.ext fun i j => by simp [mul_apply]))
    rintro (i | i) n
    exacts [(n ⟨i, rfl⟩).elim, funext fun j => by simp [mul_apply, z]]
  · refine le_of_eq_of_le (commutator_N_d fun p => ?_) (sc n _ (scaled_matrix_entry _ l' z))
    have z : ∀ i, S (.inl i) = 0 := fun i => z _ (by simp)
    refine (submatrix_valuation_invariance _ .inr ?_).trans (congrArg _ (Matrix.ext fun i j => by simp [mul_apply]))
    rintro (i | i) n
    exacts [funext fun j => by simp [mul_apply, z], (n ⟨i, rfl⟩).elim]
  · have p : ¬ δ (LinearMap.range H.mulVecLin) ≤ 0 := fun p => y fun n S l' _ => by
      rw [hδ l', zero_mul]; exact (hN _).1.trans p
    refine ⟨Nat.pos_of_ne_zero ?_, Nat.pos_of_ne_zero ?_⟩ <;> rintro rfl <;> refine p ?_
    · rw [← hδ l, empty_columns_is_zero]
    · rw [hδ (nat_coe_le_top (Matrix.one_mul 1)), mulVecLin_one, LinearMap.range_id] at x
      rwa [LinearMap.range_eq_top.2 (mulVec_surjective_iff_exists_right_inverse.2 ⟨h'.toRows₁, Eq.trans (Matrix.ext fun i j => by simp [mul_apply]) e1⟩)]

end ideal_saturation_main_theorems.K
