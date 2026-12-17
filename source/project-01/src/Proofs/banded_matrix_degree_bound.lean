import Proofs.adelic_height_polynomial

noncomputable section

open Matrix MvPolynomial

namespace ideal_saturation_main_theorems.K

namespace equivariant_pair_congruence

variable {E L ι Λ : Type} [Field E] [Field L] [Fintype ι] [DecidableEq ι]

theorem banded_inverse_preserves_banded (κ : ι → Λ) (h : Matrix ι ι E) (hb : partition_block κ h) (hd : h.det ≠ 0) : partition_block κ h⁻¹ := by
  classical
  intro i j hij
  have hu : IsUnit h.det := isUnit_iff_ne_zero.2 hd
  let P : Matrix ι ι E := diagonal fun k => if κ k = κ i then 1 else 0
  have h1 : P * h = h * P := by
    ext a b
    simp only [P, diagonal_mul, mul_diagonal]
    by_cases hab : κ a = κ b
    · rw [hab, mul_comm]
    · rw [hb a b hab, mul_zero, zero_mul]
  have h2 : h⁻¹ * P = P * h⁻¹ := by
    calc h⁻¹ * P = h⁻¹ * (P * h) * h⁻¹ := by rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one]
      _ = P * h⁻¹ := by rw [h1, ← Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.one_mul]
  have h3 := congrFun (congrFun h2 i) j
  simp only [P, diagonal_mul, mul_diagonal, if_neg (Ne.symm hij), if_pos, mul_zero, one_mul] at h3
  exact h3.symm

omit [DecidableEq ι] in
theorem banded_product_preserves_banded (κ : ι → Λ) (g h : Matrix ι ι L) (hg : partition_block κ g) (hh : partition_block κ h) : partition_block κ (g * h) := by
  intro i j hij
  rw [mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : κ i = κ k
  · rw [hh k j (hk ▸ hij), mul_zero]
  · rw [hg i k hk, zero_mul]

theorem nonarchimedean_sum_le_one_minor_determinant_scaling {α : Type} (v : AbsoluteValue L ℝ) (ratio_le_sum_cross : IsNonarchimedean v) (s : Finset α) (f : α → L) (h : ∀ a, v (f a) ≤ 1) :
    v (∑ a ∈ s, f a) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha]; exact (ratio_le_sum_cross _ _).trans (max_le (h a) ih)

theorem banded_right_multiply_invertible (A : adelic_data E L) (g : A.P → Matrix ι ι L) (hg : adelic_gauge_condition A g) (k : Matrix ι ι E) (hk : k.det ≠ 0) :
    adelic_gauge_condition A fun p => g p * k.map (A.e p) := by
  have hd : ∀ p, (k.map (A.e p)).det = A.e p k.det := fun p => (RingHom.map_det (A.e p) k).symm
  refine ⟨fun p => ?_, ?_⟩
  · rw [det_mul, hd]; exact mul_ne_zero (hg.1 p) ((_root_.map_ne_zero _).2 hk)
  refine (((hg.2.union (Set.finite_iUnion fun q : ι × ι => A.fin (k q.1 q.2))).union (A.fin k.det)).union (A.fin k.det⁻¹)).subset fun p hp => ?_
  by_contra hc
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists, not_lt, not_not] at hc
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
  refine hp (show is_initial_value (A.v p) (g p * k.map (A.e p)) from ⟨fun i j => ?_, ?_⟩)
  · rw [mul_apply]
    refine nonarchimedean_sum_le_one_minor_determinant_scaling _ (A.nonarchimedean_valuation_sum_bound p) _ _ fun a => ?_
    rw [_root_.map_mul]
    exact mul_le_one₀ (h1.1 i a) ((A.v p).nonneg _) (h2 (a, j))
  · rw [det_mul, _root_.map_mul, h1.2, one_mul, hd]
    rw [map_inv₀, map_inv₀, inv_le_one₀ ((A.v p).pos ((_root_.map_ne_zero _).2 hk))] at h4
    exact le_antisymm h3 h4

theorem banded_degree_bound_right_multiply (A : adelic_data E L) (g : A.P → Matrix ι ι L) (κ : ι → Λ) (k : Matrix ι ι E) (hk : k.det ≠ 0) (hb : partition_block κ k) (l : Λ) (a : ℝ)
    (h : height_bound_condition_derivation_valuation_framework A g {j | κ j = l} a) : height_bound_condition_derivation_valuation_framework A (fun p => g p * k.map (A.e p)) {j | κ j = l} a := by
  intro s S hS h0
  have h1 : degree_2 A (fun p => g p * k.map (A.e p)) S = degree_2 A g (k * S) := by
    simp only [degree_2, Matrix.map_mul, Matrix.mul_assoc]
  rw [h1]
  refine h s _ ?_ fun i hi => ?_
  · have h2 := hS.map' k.mulVecLin (LinearMap.ker_eq_bot.2 (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det k).2 (isUnit_iff_ne_zero.2 hk))))
    exact h2
  · funext b
    rw [mul_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : κ j = l
    · rw [hb i j (fun e => hi (e.trans hj)), zero_mul]
    · rw [h0 j hj, Pi.zero_apply, mul_zero]

omit [DecidableEq ι] in
theorem banded_nonzero_entry_index_constraint {m : ℕ} (κ : ι → Λ) (h : Matrix ι ι L) (hb : partition_block κ h) (x : (Fin m → ι) → L) (l : Fin m → Λ) (hx : ∀ I, x I ≠ 0 → κ ∘ I = l)
    (I : Fin m → ι) (hI : H_det_one h x I ≠ 0) : κ ∘ I = l := by
  obtain ⟨J, -, left_kernel_of_one_minus_eps⟩ := Finset.exists_ne_zero_of_sum_ne_zero hI
  rw [mul_ne_zero_iff, Finset.prod_ne_zero_iff] at left_kernel_of_one_minus_eps
  rw [← hx J left_kernel_of_one_minus_eps.2]
  funext s
  by_contra hs
  exact left_kernel_of_one_minus_eps.1 s (Finset.mem_univ s) (hb _ _ hs)

theorem banded_weighted_sum_identity {m : ℕ} (κ : ι → Λ) (a : Λ → ℝ) (l : Fin m → Λ) (d : ℕ) (n : ι → ℕ) (y : (Fin m → ι) → L) (hy : ∀ I, y I ≠ 0 → κ ∘ I = l)
    (h : balanced_weight_condition d n y) : ∑ j, n j * a (κ j) = d * ∑ s, a (l s) := by
  obtain ⟨c, c0, c1, c2⟩ := h
  have hpos : (0 : ℝ) < ∑ I, (c I : ℝ) := by
    obtain ⟨I, hI⟩ := Function.ne_iff.1 c0
    exact Finset.sum_pos' (fun _ _ => Nat.cast_nonneg _) ⟨I, Finset.mem_univ _, Nat.cast_pos.2 (Nat.pos_of_ne_zero hI)⟩
  have h1 : ∀ I, ∑ j, (c I : ℝ) * wt I j * a (κ j) = c I * ∑ s, a (l s) := by
    intro I
    by_cases hI : y I = 0
    · simp [c1 I hI]
    rw [← hy I hI, ← Finset.sum_fiberwise (s := Finset.univ) (g := I), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => a (κ j)) fun s hs => by rw [Function.comp_apply, (Finset.mem_filter.1 hs).2],
      Finset.sum_const, nsmul_eq_mul, mul_assoc, wt]
  have h2 : ∀ j, (∑ I, (c I : ℝ)) * (n j * a (κ j)) = d * ∑ I, (c I : ℝ) * wt I j * a (κ j) := by
    intro j
    have : (d : ℝ) * ∑ I, (c I : ℝ) * wt I j = (∑ I, (c I : ℝ)) * n j := by exact_mod_cast c2 j
    rw [← mul_assoc, ← this, ← Finset.sum_mul, mul_assoc]
  refine mul_left_cancel₀ hpos.ne' ?_
  rw [Finset.mul_sum]
  simp only [h2]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [h1]
  rw [← Finset.sum_mul]; ring

theorem index_type_constructor (hA : weighted_determinant_axioms) (hI : equivariance_preserving) (hF : height_bound_via_homogeneous_polynomial) [CharZero E] [IsAlgClosed L] (A : adelic_data E L) (g : A.P → Matrix ι ι L) (hg : adelic_gauge_condition A g)
    (κ : ι → Λ) (a : Λ → ℝ) (m : ℕ) (l : Fin m → Λ) (x : (Fin m → ι) → E) (hb : ∀ p, partition_block κ (g p)) (hs : ∀ l, height_bound_condition_derivation_valuation_framework A g {j | κ j = l} (a l))
    (hx : ∀ I, x I ≠ 0 → κ ∘ I = l) (Ω : Type) [Field Ω] [CharZero Ω] (ψ : E →+* Ω) (h : Matrix ι ι E) (d : ℕ) (n : ι → ℕ) (h1 : partition_block κ h)
    (h2 : h.det ≠ 0) (hd : 0 < d) (h3 : ∀ I, H_det_one (h.map ψ) (ψ ∘ x) I ≠ 0 → ∑ i, n i ^ 2 ≤ d * ∑ s, n (I s))
    (h4 : ∀ (k : Type) [Field k] (φ : Ω →+* k) (l : Matrix ι ι k), partition_block κ l → partition_block n l → l.det ≠ 0 →
      balanced_weight_condition d n (H_det_one l (φ ∘ lead d n (H_det_one (h.map ψ) (ψ ∘ x))))) : adelic_polynomial_height A g x ≤ ∑ s, a (l s) := by
  have hu : IsUnit h.det := isUnit_iff_ne_zero.2 h2
  have hi : h⁻¹.det ≠ 0 := (isUnit_nonsing_inv_det h hu).ne_zero
  rw [← ((hA E ι m d n h h x).2.2.2.2.1 Ω ψ).1] at h3 h4
  have hl : lead d n (ψ ∘ H_det_one h x) = ψ ∘ lead d n (H_det_one h x) := by
    funext I
    simp only [lead, Function.comp_apply]
    split_ifs <;> simp
  obtain ⟨i, f, i0, f1, f2, pair_three_eq_not⟩ := hI Ω ι (Λ × ℕ) m d n (fun j => (κ j, n j)) _ (fun i j e => congrArg Prod.snd e)
    fun k _ φ l b => h4 k φ l (fun i j e => b i j fun e' => e (congrArg Prod.fst e')) fun i j e => b i j fun e' => e (congrArg Prod.snd e')
  have key := hF E L ι A _ (banded_right_multiply_invertible A g hg h⁻¹ hi) Λ κ a m d i n (H_det_one h x) f
    (fun p => banded_product_preserves_banded κ _ _ (hb p) fun i j e => by rw [map_apply, banded_inverse_preserves_banded κ h h1 h2 i j e, map_zero])
    (fun l => banded_degree_bound_right_multiply A g κ h⁻¹ hi (banded_inverse_preserves_banded κ h h1 h2) l _ (hs l)) hd i0 (fun I hI => h3 I ((_root_.map_ne_zero ψ).2 hI)) f1
    (fun e => f2 (by
      have := comp_aeval_apply (lead d n (H_det_one h x)) ψ.toRatAlgHom f
      rw [e, map_zero] at this
      rw [hl]; exact this.symm))
    (fun k _ _ l y box_power box_scalar_multiple => pair_three_eq_not k l y fun i j e => by
      by_cases c : κ i = κ j
      · exact box_scalar_multiple i j fun c' => e (Prod.ext c c')
      · exact box_power i j c)
  have ht : adelic_polynomial_height A (fun p => g p * h⁻¹.map (A.e p)) (H_det_one h x) = adelic_polynomial_height A g x := by
    have : ∀ p, H_det_one (g p * h⁻¹.map (A.e p)) (A.e p ∘ H_det_one h x) = H_det_one (g p) (A.e p ∘ x) := fun p => by
      rw [((hA E ι m d n h h x).2.2.2.2.1 L (A.e p)).1, ← (hA L ι m d n _ _ _).1, Matrix.mul_assoc, ← Matrix.map_mul, nonsing_inv_mul _ hu,
        Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
    simp only [adelic_polynomial_height, this]
  have hh := h4 Ω (RingHom.id Ω) 1 (fun i j e => one_apply_ne fun e' => e (congrArg κ e')) (fun i j e => one_apply_ne fun e' => e (congrArg n e'))
    (by rw [det_one]; exact one_ne_zero)
  rw [(hA Ω ι m d n 1 1 _).2.1] at hh
  rw [ht, banded_weighted_sum_identity κ a l d n _ (fun I hI => banded_nonzero_entry_index_constraint κ h h1 x l hx I fun e => hI (by simp [lead, e])) hh] at key
  exact le_of_mul_le_mul_left key (Nat.cast_pos.2 hd)

end equivariant_pair_congruence

theorem product_fiber_local_sections : weighted_determinant_axioms → main_implication_framework → matrix_degree_bound_with_field_embedding → equivariance_preserving → height_bound_via_homogeneous_polynomial → adelic_height_bounds := by
  intro hA hE hW hI hF E L ι _ _ _ _ _ _ A g hg Λ κ a m l x hb hs hx0 hx
  let Ω := AlgebraicClosure E
  obtain ⟨h, d, n, h1, h2, hd, h3, h4⟩ := hW Ω ι Λ m κ (algebraMap E Ω ∘ x) fun e => hx0 (funext fun I =>
    (_root_.map_eq_zero (algebraMap E Ω)).1 (congrFun e I))
  let K := FiniteGaloisIntermediateField.adjoin E (Set.range fun q : ι × ι => h q.1 q.2)
  let h' : Matrix ι ι K.toIntermediateField := fun i j => ⟨h i j, FiniteGaloisIntermediateField.subset_adjoin E _ ⟨(i, j), rfl⟩⟩
  let ψ : K.toIntermediateField →+* Ω := algebraMap _ _
  have hm : h'.map ψ = h := rfl
  obtain ⟨A', π, c, c0, H⟩ := hE E L K.toIntermediateField A
  obtain ⟨box_power, box_scalar_multiple, card_le_two_pow_threshold⟩ := H ι g hg
  have : CharZero K.toIntermediateField := algebraRat.charZero _
  have key := equivariant_pair_congruence.index_type_constructor hA hI hF A' (g ∘ π) box_power κ (fun l => c * a l) m l (algebraMap E K.toIntermediateField ∘ x) (fun p => hb _) (fun l => box_scalar_multiple _ _ (hs l))
    (fun I hI => hx I fun e => hI (by simp [e])) Ω ψ h' d n (fun i j e => Subtype.ext (h1 i j e))
    (fun e => h2 (by rw [← hm, ← RingHom.mapMatrix_apply, ← RingHom.map_det, e, map_zero])) hd h3 h4
  rw [card_le_two_pow_threshold m x hx0, ← Finset.mul_sum] at key
  exact le_of_mul_le_mul_left key (Nat.cast_pos.2 c0)

end ideal_saturation_main_theorems.K
