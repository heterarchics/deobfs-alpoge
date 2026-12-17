import Proofs.finite_place_constraint_basis
import Proofs.ascending_submodule_chain

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open NumberField Matrix

namespace matrix_place_valuation_bounds

theorem place_bound_matrix_vector {F ι : Type} [Field F] [NumberField F] [Fintype ι] {s : ℕ}
    (V : Matrix ι (Fin s) F) (a : Fin s → F) (w : InfinitePlace F) (l : ι) :
    w ((V *ᵥ a) l) ≤ infinite_place_sup_norm_witt_vector_valuation_filtration_3 V a :=
  (le_ciSup (Set.finite_range fun l => w ((V *ᵥ a) l)).bddAbove l).trans
    (le_ciSup (Set.finite_range fun w : InfinitePlace F => ⨆ l, w ((V *ᵥ a) l)).bddAbove w)

theorem left_inverse_of_injective_matrix {F ι : Type} [Field F] [Fintype ι] [DecidableEq ι] {s : ℕ}
    (V : Matrix ι (Fin s) F) (hV : Function.Injective V.mulVec) :
    ∃ U : Matrix (Fin s) ι F, ∀ a, U *ᵥ (V *ᵥ a) = a := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.mulVecLin V)
    (LinearMap.ker_eq_bot.2 hV)
  refine ⟨LinearMap.toMatrix' g, fun a => ?_⟩
  rw [LinearMap.toMatrix'_mulVec]
  exact congrArg (fun f => f a) hg

theorem place_bound_via_left_inverse {F ι : Type} [Field F] [NumberField F] [Fintype ι] {s : ℕ}
    (V : Matrix ι (Fin s) F) (U : Matrix (Fin s) ι F)
    (hU : ∀ a, U *ᵥ (V *ᵥ a) = a) (a : Fin s → F) (R : ℝ) (ha : infinite_place_sup_norm_witt_vector_valuation_filtration_3 V a ≤ R)
    (w : InfinitePlace F) (k : Fin s) :
    w (a k) ≤ (∑ l, w (U k l)) * max R 0 := by
  have hk : a k = ∑ l, U k l * (V *ᵥ a) l := by
    conv_lhs => rw [← hU a]
    rfl
  rw [hk, Finset.sum_mul]
  refine (w.1.sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [map_mul]
  exact mul_le_mul_of_nonneg_left (((place_bound_matrix_vector V a w l).trans ha).trans (le_max_left _ _))
    (AbsoluteValue.nonneg _ _)

end matrix_place_valuation_bounds

open matrix_place_valuation_bounds in
theorem integrality_implies_finiteness_instance : matrix_place_valuation_bounds := by
  intro hden F ι _ _ _ _ s V Φ S hst R
  obtain ⟨N, hN, hint⟩ := hden F ι s V Φ S hst
  obtain ⟨U, hU⟩ := left_inverse_of_injective_matrix V hst.1
  set B : ℝ := N * ∑ k, ∑ φ : F →+* ℂ, (∑ l, InfinitePlace.mk φ (U k l)) * max R 0
  have hfin : (Set.univ.pi fun _ : Fin s =>
      {x : F | IsIntegral ℤ x ∧ ∀ φ : F →+* ℂ, ‖φ x‖ ≤ B}).Finite :=
    Set.Finite.pi fun _ => Embeddings.finite_of_norm_le F ℂ B
  have valuation_bound_submodule_2 : (N : F) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hinj : Function.Injective fun a : Fin s → F => fun k => (N : F) * a k := fun a b h =>
    funext fun k => mul_left_cancel₀ valuation_bound_submodule_2 (congrFun h k)
  refine (hfin.preimage hinj.injOn).subset fun a ⟨hai, h_ceil_bound_2⟩ => ?_
  simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, Set.mem_ofPred_eq, true_implies]
  intro k
  refine ⟨hint a hai k, fun φ => ?_⟩
  have hnn : ∀ k' (φ' : F →+* ℂ), 0 ≤ (∑ l, InfinitePlace.mk φ' (U k' l)) * max R 0 :=
    fun _ _ => mul_nonneg (Finset.sum_nonneg fun _ _ => AbsoluteValue.nonneg _ _)
      (le_max_right _ _)
  have h1 : ‖φ (a k)‖ ≤ (∑ l, InfinitePlace.mk φ (U k l)) * max R 0 := by
    rw [← InfinitePlace.apply]
    exact place_bound_via_left_inverse V U hU a R h_ceil_bound_2 _ k
  have h2 : (∑ l, InfinitePlace.mk φ (U k l)) * max R 0 ≤
      ∑ k', ∑ φ' : F →+* ℂ, (∑ l, InfinitePlace.mk φ' (U k' l)) * max R 0 :=
    (Finset.single_le_sum (f := fun φ' : F →+* ℂ => (∑ l, InfinitePlace.mk φ' (U k l)) * max R 0)
      (fun φ' _ => hnn k φ') (Finset.mem_univ φ)).trans
      (Finset.single_le_sum (f := fun k' => ∑ φ' : F →+* ℂ,
        (∑ l, InfinitePlace.mk φ' (U k' l)) * max R 0)
        (fun k' _ => Finset.sum_nonneg fun φ' _ => hnn k' φ') (Finset.mem_univ k))
  rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (h1.trans h2) (Nat.cast_nonneg N)

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open NumberField Module Matrix
open bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions (ascending_submodule_chain ascending_chain_full_rank span_equals_ascending_chain)

namespace integral_element_submodule_escape
variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι] {s : ℕ}

theorem integral_implies_finite_place_le_one (w : FinitePlace F) {x : F} (hx : IsIntegral ℤ x) : w x ≤ 1 := by
  have h := FinitePlace.norm_le_one (K := F) (FinitePlace.maximalIdeal w) (⟨x, hx⟩ : 𝓞 F)
  rw [FinitePlace.norm_embedding_eq] at h
  exact h

theorem exists_c_clearing_valuations (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (S : Finset (FinitePlace F)) (hΦ : ∀ w ∉ S, Φ w = 1) :
    ∃ c : ℤ, c ≠ 0 ∧ ∀ (w : FinitePlace F) l j, w ((c : F) * (Φ w * V) l j) ≤ 1 := by
  classical
  let M : Option S → Matrix ι (Fin s) F := fun o => o.elim V fun w => Φ w * V
  obtain ⟨c, hc, hint⟩ := exists_integral_multiples ℤ ℚ
    (Finset.univ.image fun p : Option S × ι × Fin s => M p.1 p.2.1 p.2.2)
  refine ⟨c, hc, fun w l j => ?_⟩
  obtain ⟨o, ho⟩ : ∃ o, Φ w * V = M o := by
    by_cases hw : w ∈ S
    · exact ⟨some ⟨w, hw⟩, rfl⟩
    · exact ⟨none, by simp [M, hΦ w hw]⟩
  rw [ho, ← zsmul_eq_mul]
  exact integral_implies_finite_place_le_one w (hint _ (Finset.mem_image_of_mem _ (Finset.mem_univ (o, l, j))))

theorem exists_element_not_in_proper_submodule (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (S : Finset (FinitePlace F)) (hΦ : ∀ w ∉ S, Φ w = 1) {W : Submodule F (Fin s → F)}
    (hW : W ≠ ⊤) : ∃ z ∈ finite_place_constraint_set V Φ, z ∉ W := by
  obtain ⟨c, hc, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ := exists_c_clearing_valuations V Φ S hΦ
  have hc' : (c : F) ≠ 0 := Int.cast_ne_zero.mpr hc
  obtain ⟨j, hj⟩ : ∃ j : Fin s, (Pi.single j (1 : F) : Fin s → F) ∉ W := by
    by_contra h
    push Not at h
    apply hW
    rw [eq_top_iff, ← (Pi.basisFun F (Fin s)).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    simpa using h j
  refine ⟨Pi.single j (c : F), fun w l => ?_, fun h => hj ?_⟩
  · have h1 : ((Φ w * V) *ᵥ Pi.single j (c : F)) l = (c : F) * (Φ w * V) l j := by
      simp [Matrix.mulVec, dotProduct_single, mul_comm]
    rw [h1]
    exact nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat w l j
  · have h' : (c : F) • (Pi.single j (1 : F) : Fin s → F) ∈ W := by
      rwa [← Pi.single_smul, smul_eq_mul, mul_one]
    exact (Submodule.smul_mem_iff W hc').mp h'

theorem exists_minimal_norm_element_not_in_submodule (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (S : Finset (FinitePlace F)) (hΦ : ∀ w ∉ S, Φ w = 1)
    (hfin : ∀ R : ℝ, {a | a ∈ finite_place_constraint_set V Φ ∧ infinite_place_sup_norm_witt_vector_valuation_filtration_3 V a ≤ R}.Finite)
    {W : Submodule F (Fin s → F)} (hW : W ≠ ⊤) :
    ∃ y ∈ finite_place_constraint_set V Φ, y ∉ W ∧
      ∀ z ∈ finite_place_constraint_set V Φ, z ∉ W → infinite_place_sup_norm_witt_vector_valuation_filtration_3 V y ≤ infinite_place_sup_norm_witt_vector_valuation_filtration_3 V z := by
  obtain ⟨z₀, hz₀, h_not_in⟩ := exists_element_not_in_proper_submodule V Φ S hΦ hW
  have hf : {z | (z ∈ finite_place_constraint_set V Φ ∧ z ∉ W) ∧ infinite_place_sup_norm_witt_vector_valuation_filtration_3 V z ≤ infinite_place_sup_norm_witt_vector_valuation_filtration_3 V z₀}.Finite :=
    (hfin (infinite_place_sup_norm_witt_vector_valuation_filtration_3 V z₀)).subset fun z hz => ⟨hz.1.1, hz.2⟩
  obtain ⟨y, ⟨⟨hy, hy_witness⟩, h_inner_pair⟩, exists_orthogonal_nilpotent_element⟩ :=
    Set.exists_min_image _ (infinite_place_sup_norm_witt_vector_valuation_filtration_3 V) hf ⟨z₀, ⟨hz₀, h_not_in⟩, le_rfl⟩
  refine ⟨y, hy, hy_witness, fun z hz h_witness_34 => ?_⟩
  by_cases h : infinite_place_sup_norm_witt_vector_valuation_filtration_3 V z ≤ infinite_place_sup_norm_witt_vector_valuation_filtration_3 V z₀
  · exact exists_orthogonal_nilpotent_element z ⟨⟨hz, h_witness_34⟩, h⟩
  · exact h_inner_pair.trans (not_le.mp h).le

end integral_element_submodule_escape

open integral_element_submodule_escape in
theorem main_theorem : integral_element_submodule_escape := by
  intro hfin F ι _ _ _ _ s V Φ S hst
  have hΦ : ∀ w ∉ S, Φ w = 1 := fun w hw => (hst.2 w).2.2 hw
  have hex : ∀ U : Submodule F (Fin s → F), U ≠ ⊤ → ∃ y ∈ finite_place_constraint_set V Φ, y ∉ U ∧
      ∀ z ∈ finite_place_constraint_set V Φ, z ∉ U → infinite_place_sup_norm_witt_vector_valuation_filtration_3 V y ≤ infinite_place_sup_norm_witt_vector_valuation_filtration_3 V z :=
    fun U hU => exists_minimal_norm_element_not_in_submodule V Φ S hΦ (hfin F ι s V Φ S hst) hU
  choose! g hgl hgU h_delta_bound_5 using hex
  set x : Fin s → Fin s → F := fun i => g (ascending_submodule_chain g i.val)
  have hrank := ascending_chain_full_rank g hgU
  have threshold_le_u := span_equals_ascending_chain g
  have kernel_nonzero : ∀ k < s, ascending_submodule_chain g k ≠ ⊤ := by
    intro k hk h
    have := hrank k hk.le
    rw [h, finrank_top, Module.finrank_fin_fun] at this
    omega
  have hli : LinearIndependent F x := by
    apply linearIndependent_of_top_le_span_of_card_eq_finrank
    · have htop : ascending_submodule_chain g s = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [hrank s le_rfl, Module.finrank_fin_fun])
      have hr : Set.range x = x '' {j : Fin s | j.val < s} := by
        rw [← Set.image_univ]
        congr 1
        ext j
        simp
      rw [hr, ← htop, ← threshold_le_u s le_rfl]
      rfl
    · simp
  refine ⟨(Matrix.of x)ᵀ, ?_, fun k => ?_⟩
  · rw [det_transpose]
    exact ((Matrix.linearIndependent_rows_iff_isUnit.mp hli).map detMonoidHom).ne_zero
  · have hk := kernel_nonzero k.val k.isLt
    refine ⟨hgl _ hk, fun z hz hzf => h_delta_bound_5 _ hk z hz ?_⟩
    rw [← threshold_le_u k.val k.isLt.le]
    exact hzf

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration

theorem reduced_basis_monotonicity_holds : reduced_basis_monotonicity_statement := by
  intro F ι _ _ _ _ s V Φ C hC k k' hkk'
  obtain ⟨det_bound_divisibility, exists_orthogonal_nilpotent_element⟩ := hC
  have hind : LinearIndependent F fun k i => C i k :=
    Matrix.linearIndependent_cols_of_det_ne_zero det_bound_divisibility
  have hout : k' ∉ {k'' : Fin s | k'' < k} := fun h => absurd hkk' (not_le.mpr h)
  exact (exists_orthogonal_nilpotent_element k).2 _ (exists_orthogonal_nilpotent_element k').1 (hind.notMem_span_image hout)

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open NumberField Module Matrix
open bounded_height_framework.algebraic_number_theory_minkowski (height_offset den_clearing_bound)
open diophantine_approximation_height_bounds (ht)

namespace place_height_bounds

variable {F : Type} [Field F] [NumberField F]

theorem finite_place_integral_le_one_place_height_bounds (w : FinitePlace F) (x : 𝓞 F) : w (x : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one (K := F) (v := FinitePlace.maximalIdeal w) x

theorem finite_place_sum_le_one_place_height_bounds (w : FinitePlace F) {α : Type} (s : Finset α) (f : α → F)
    (hf : ∀ a ∈ s, w (f a) ≤ 1) : w (∑ a ∈ s, f a) ≤ 1 :=
  Finset.sum_induction f (fun x => w x ≤ 1)
    (fun x y hx hy => (FinitePlace.add_le w x y).trans (max_le hx hy)) (by simp) hf

theorem infinite_place_le_house_place_height_bounds (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house x _

theorem house_bound_by_exponential (x : 𝓞 F) : house (x : F) ≤ Real.exp (bounded_height_framework.height_bound_monomial_system.log_house x) := by
  rw [bounded_height_framework.height_bound_monomial_system.log_house, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact le_max_right _ _

end place_height_bounds

theorem scaled_integral_point_implies_upper_bound : place_height_bounds := by
  intro hB F ι _ _ _ _ s V Φ S hS C hC k
  obtain ⟨m, y, hm, -, hy⟩ := hB F (ι × Fin s) Finset.univ (fun p => V p.1 p.2)
  have hm' : (m : F) ≠ 0 := by exact_mod_cast hm
  have hsum : ∑ p ∈ (Finset.univ : Finset (ι × Fin s)), ht (V p.1 p.2) =
      ∑ l, ∑ a, ht (V l a) := Fintype.sum_prod_type _
  have hmul : ∀ i, V *ᵥ Pi.single i (m : F) = fun l => (y (l, i) : F) := by
    intro i
    ext l
    rw [(hy (l, i) (Finset.mem_univ _)).1, mulVec_single]
    simp [mul_comm]
  have hint : ∀ i, Pi.single i (m : F) ∈ finite_place_constraint_set V Φ := by
    intro i w l
    rw [← mulVec_mulVec, hmul i]
    simp only [mulVec, dotProduct]
    refine place_height_bounds.finite_place_sum_le_one_place_height_bounds w _ _ (fun j _ => ?_)
    rw [map_mul]
    calc w (Φ w l j) * w (y (j, i) : F) ≤ 1 * 1 :=
          mul_le_mul ((hS.2 w).2.1 l j) (place_height_bounds.finite_place_integral_le_one_place_height_bounds w _)
            (apply_nonneg _ _) zero_le_one
      _ = 1 := one_mul 1
  have hsize : ∀ i, infinite_place_sup_norm_witt_vector_valuation_filtration_3 V (Pi.single i (m : F)) ≤
      Real.exp (∑ l, ∑ a, ht (V l a) + 2 * height_offset F) := by
    intro i
    rw [infinite_place_sup_norm_witt_vector_valuation_filtration_3, hmul i]
    refine Real.iSup_le (fun w => Real.iSup_le (fun l => ?_) (Real.exp_pos _).le)
        (Real.exp_pos _).le
    refine (place_height_bounds.infinite_place_le_house_place_height_bounds w _).trans
      ((place_height_bounds.house_bound_by_exponential _).trans (Real.exp_le_exp.2 ?_))
    have h := (hy (l, i) (Finset.mem_univ _)).2
    rwa [hsum] at h
  obtain ⟨i, hi⟩ : ∃ i, Pi.single i (m : F) ∉
      Submodule.span F ((fun k' i => C i k') '' {k' | k' < k}) := by
    classical
    by_contra kernel_nonzero
    have h : ∀ i, Pi.single i (m : F) ∈
        Submodule.span F ((fun k' i => C i k') '' {k' | k' < k}) :=
      fun i => by_contra fun hi => kernel_nonzero ⟨i, hi⟩
    set W := Submodule.span F ((fun k' i => C i k') '' {k' | k' < k})
    have htop : W = ⊤ := by
      rw [eq_top_iff, ← (Pi.basisFun F (Fin s)).span_eq, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      have e : Pi.basisFun F (Fin s) j = (m : F)⁻¹ • Pi.single j (m : F) := by
        ext l
        by_cases hl : l = j <;> simp [hl, hm']
      rw [e]
      exact W.smul_mem _ (h j)
    have hle : finrank F W ≤ k := by
      have h1 := finrank_span_finset_le_card (R := F)
        ((Finset.Iio k).image (fun k' (i : Fin s) => C i k'))
      have h2 : (((Finset.Iio k).image (fun k' (i : Fin s) => C i k') : Finset (Fin s → F)) :
          Set (Fin s → F)) = (fun k' i => C i k') '' {k' | k' < k} := by
        rw [Finset.coe_image, Finset.coe_Iio]
        rfl
      rw [h2] at h1
      exact h1.trans (Finset.card_image_le.trans (Fin.card_Iio k).le)
    rw [htop, finrank_top, Module.finrank_fin_fun] at hle
    exact absurd k.isLt (not_lt.2 hle)
  exact ((hC.2 k).2 _ (hint i) hi).trans (hsize i)

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open NumberField Module Matrix
open bounded_height_framework.One (lead)

namespace matrix_submatrix_reindex
variable {F ι : Type} [Field F] {s : ℕ}

theorem matrix_submatrix_product_identity [Fintype ι] (A : Matrix ι ι F) (V : Matrix ι (Fin s) F)
    (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) :
    A * matrix_submatrix_truncation V C j = (A * (V * C)).submatrix id (Fin.castLE j.is_le) := by
  ext i k
  simp [matrix_submatrix_truncation, Matrix.mul_apply]

theorem fin_extension_exists (τ₀ : Fin s → ι) (j : Fin (s + 1)) (τ : Fin j → ι) :
    ∃ τ' : Fin s → ι, τ' ∘ Fin.castLE j.is_le = τ := by
  refine ⟨fun k => if h : k.val < j.val then τ ⟨k.val, h⟩ else τ₀ k, ?_⟩
  funext k
  simp [Fin.castLE, k.isLt]

theorem injective_mulvec_nonempty_index [Fintype ι] (V : Matrix ι (Fin s) F) (hV : Function.Injective V.mulVec) :
    Nonempty (Fin s → ι) := by
  by_cases hι : Nonempty ι
  · exact ⟨fun _ => hι.some⟩
  · rcases Nat.eq_zero_or_pos s with hs | hs
    · subst hs
      exact ⟨Fin.elim0⟩
    · exfalso
      have kernel_nonzero : (Pi.single (⟨0, hs⟩ : Fin s) (1 : F) : Fin s → F) ≠ 0 := by
        intro h
        have := congrFun h ⟨0, hs⟩
        simp at this
      exact kernel_nonzero (hV (funext fun i => (hι ⟨i⟩).elim))

theorem sum_truncation_equality (j : Fin (s + 1)) (f : Fin s → ℝ) :
    ∑ k : Fin j, f (Fin.castLE j.is_le k) = ∑ k : Fin s with k.val < j.val, f k := by
  refine Finset.sum_nbij (fun k => Fin.castLE j.is_le k) ?_ ?_ ?_ ?_
  · intro k _
    simp [Fin.castLE, k.isLt]
  · intro a _ b _ h
    exact Fin.castLE_injective _ h
  · intro k hk
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hk
    exact ⟨⟨k.val, hk⟩, by simp, rfl⟩
  · intro k _
    rfl

end matrix_submatrix_reindex

open matrix_submatrix_reindex in
theorem main_result_10 : matrix_submatrix_reindex := by
  intro h_total_deg_zero bounded_lie_approx F ι _ _ _ _ s V Φ S hSt C hC j T o o' ho ho'
  obtain ⟨h_result_8, conjunction_of_hyp, log_height_upper_bound_height_bounds_and_monotonicity⟩ := h_total_deg_zero F ι s V Φ S hSt C hC j
  obtain ⟨τ₀⟩ := injective_mulvec_nonempty_index V hSt.1
  have key := bounded_lie_approx F ι j (matrix_submatrix_truncation V C j) Φ S h_result_8 conjunction_of_hyp T o o' ?_ ?_
  · rw [← sum_truncation_equality j (fun k => Real.log (infinite_place_sup_norm_witt_vector_valuation_filtration_3 V (fun i => C i k)))]
    simpa only [log_height_upper_bound_height_bounds_and_monotonicity] using key
  · intro w hw τ
    obtain ⟨τ', hτ'⟩ := fin_extension_exists τ₀ j τ
    have h := ho w hw τ'
    rw [matrix_submatrix_product_identity, Matrix.submatrix_submatrix, ← hτ']
    simpa [lead] using h
  · intro w τ
    obtain ⟨τ', hτ'⟩ := fin_extension_exists τ₀ j τ
    have h := ho' w τ'
    rw [← hτ']
    simpa [lead, matrix_submatrix_truncation, Matrix.submatrix_submatrix] using h

end bounded_height_framework.witt_vector_valuation_filtration

end

namespace bounded_height_framework.witt_vector_valuation_filtration
open Module Matrix

namespace injective_matrix_row_span

variable {L ι : Type} [Field L] [Fintype ι] {n : ℕ}

theorem injective_mulVec_implies_rows_span_full (M : Matrix ι (Fin n) L) (h : Function.Injective M.mulVec) :
    Submodule.span L (Set.range M.row) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [← Matrix.rank_eq_finrank_span_row, Matrix.rank]
  exact LinearMap.finrank_range_of_inj (f := M.mulVecLin) h

end injective_matrix_row_span

open injective_matrix_row_span in
theorem rows_span_full_corollary : injective_matrix_row_span := by
  intro L ι _ _ _ n M h
  obtain ⟨κ, a, ha, h_deformation, hli⟩ := exists_linearIndependent' L M.row
  rw [injective_mulVec_implies_rows_span_full M h] at h_deformation
  have : Finite κ := Finite.of_injective a ha
  let _ : Fintype κ := Fintype.ofFinite κ
  let b := Basis.mk hli h_deformation.ge
  have hcard : Fintype.card κ = n := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fin_fun]
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨a ∘ e.symm, ?_⟩
  have hrows : LinearIndependent L (M.submatrix (a ∘ e.symm) id).row :=
    hli.comp e.symm e.symm.injective
  exact (Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_rows_iff_isUnit.mp hrows) |>.ne_zero

end bounded_height_framework.witt_vector_valuation_filtration

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open NumberField Matrix

namespace infinite_place_norm_bounds

variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] {s : ℕ}

theorem place_bound_matrix_vector (V : Matrix ι (Fin s) F) (a : Fin s → F) (w : InfinitePlace F) (l : ι) :
    w ((V *ᵥ a) l) ≤ infinite_place_sup_norm_witt_vector_valuation_filtration_3 V a :=
  (le_ciSup (f := fun l => w ((V *ᵥ a) l)) (Set.finite_range _).bddAbove l).trans
    (le_ciSup (f := fun w : InfinitePlace F => ⨆ l, w ((V *ᵥ a) l))
      (Set.finite_range _).bddAbove w)

theorem place_bound_positive (V : Matrix ι (Fin s) F) (a : Fin s → F) (hV : Function.Injective V.mulVec)
    (ha : a ≠ 0) : 0 < infinite_place_sup_norm_witt_vector_valuation_filtration_3 V a := by
  have main_result_instance_witt_vector_weight_filtration : V *ᵥ a ≠ 0 := fun h => ha (hV (by rw [h, Matrix.mulVec_zero]))
  obtain ⟨l, hl⟩ := Function.ne_iff.mp main_result_instance_witt_vector_weight_filtration
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  exact (w.pos_iff.mpr hl).trans_le (place_bound_matrix_vector V a w l)

end infinite_place_norm_bounds

theorem norm_attainment_statement_witt_vector_valuation_filtration_3_2 : infinite_place_norm_bounds := fun _ _ _ _ _ _ _ V a =>
  ⟨infinite_place_norm_bounds.place_bound_matrix_vector V a, infinite_place_norm_bounds.place_bound_positive V a⟩

end bounded_height_framework.witt_vector_valuation_filtration

end
