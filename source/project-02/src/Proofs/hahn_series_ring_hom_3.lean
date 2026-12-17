import Proofs.hensel_dvr_implications

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main
open integral_covering_and_lifting

private def hahn_series_independent_index {k : Type} [Field k] {g : ℕ} (v : ℕ → Fin g → k) (j : ℕ) : Prop :=
  j = 0 ∨ (1 ≤ j ∧ v (j - 1) ∈ Submodule.span k (v '' Set.Iio (j - 1)))


private def hahn_series_map_ring_hom_diophantine_approximation_main_7 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') : R⸨X⸩ →+* R'⸨X⸩ where
  toFun y := y.map φ
  map_one' := by ext n; simp [HahnSeries.coeff_one]
  map_mul' _ _ := HahnSeries.map_mul (f := φ.toNonUnitalRingHom)
  map_zero' := by ext n; simp
  map_add' _ _ := by ext n; simp

private theorem hahn_series_map_ring_hom_eq_map {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (y : R⸨X⸩) :
    hahn_series_map_ring_hom_diophantine_approximation_main_7 φ y = y.map φ := rfl

private theorem hahn_series_map_ring_hom_compat_algebra_map {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') :
    (hahn_series_map_ring_hom_diophantine_approximation_main_7 φ).comp (algebraMap R R⸨X⸩) = (algebraMap R' R'⸨X⸩).comp φ := by
  ext a n
  simp only [RingHom.comp_apply, integral_covering_and_lifting.hahn_algebra_map_single_zero, hahn_series_map_ring_hom_eq_map, HahnSeries.map_coeff,
    HahnSeries.coeff_single]
  split_ifs <;> simp

private theorem hahn_series_map_aeval_commutes {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R')
    (X : Fin 3 → R⸨X⸩) (H : MvPolynomial (Fin 3) R) :
    hahn_series_map_ring_hom_diophantine_approximation_main_7 φ (MvPolynomial.aeval X H) =
      MvPolynomial.aeval (fun i => hahn_series_map_ring_hom_diophantine_approximation_main_7 φ (X i)) (MvPolynomial.map φ H) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.hom_eval₂,
    hahn_series_map_ring_hom_compat_algebra_map]

private theorem hahn_series_map_preserves {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R')
    (X : Fin 3 → R⸨X⸩) (hx : ∀ i, (X i).coeff 0 = (![0, 1, 0] : Fin 3 → R) i)
    {y : R⸨X⸩} (hy : is_integral_over_adjoin X y) :
    is_integral_over_adjoin (fun i => hahn_series_map_ring_hom_diophantine_approximation_main_7 φ (X i)) (hahn_series_map_ring_hom_diophantine_approximation_main_7 φ y) := by
  obtain ⟨n, H, hH, h_witness_26⟩ := hy ![1, 0, 0] (by simp [Fin.sum_univ_three, hx])
  obtain ⟨m, H', h_apply_27, h_witness_14⟩ := hy ![0, 0, 1] (by simp [Fin.sum_univ_three, hx])
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, one_smul, zero_smul, zero_add, add_zero] at h_witness_26 h_witness_14
  have e1 := congrArg (hahn_series_map_ring_hom_diophantine_approximation_main_7 φ) h_witness_26
  have e2 := congrArg (hahn_series_map_ring_hom_diophantine_approximation_main_7 φ) h_witness_14
  rw [map_mul, map_pow, hahn_series_map_aeval_commutes] at e1 e2
  intro l hl
  have l_ne_one : l 1 = 0 := by simpa [Fin.sum_univ_three, hahn_series_map_ring_hom_eq_map, hx] using hl
  refine ⟨n + m, ∑ k ∈ Finset.range (n + m + 1), MvPolynomial.C (l 0 ^ k * l 2 ^ (n + m - k) *
      ((n + m).choose k : R')) * (if n ≤ k then MvPolynomial.map φ H * MvPolynomial.X 0 ^ (k - n) *
        MvPolynomial.X 2 ^ (n + m - k) else MvPolynomial.map φ H' * MvPolynomial.X 0 ^ k *
          MvPolynomial.X 2 ^ (n + m - k - m)), ?_, ?_⟩
  · refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k hk => MvPolynomial.IsHomogeneous.C_mul ?_ _
    have hk' := Finset.mem_range.mp hk
    split_ifs with main_result_q_submodule_and_formal_series
    · have h := ((hH.map φ).mul (MvPolynomial.isHomogeneous_X_pow (0 : Fin 3) (k - n))).mul
        (MvPolynomial.isHomogeneous_X_pow (2 : Fin 3) (n + m - k))
      rwa [show n + (k - n) + (n + m - k) = n + m by omega] at h
    · have h := ((h_apply_27.map φ).mul (MvPolynomial.isHomogeneous_X_pow (0 : Fin 3) k)).mul
        (MvPolynomial.isHomogeneous_X_pow (2 : Fin 3) (n + m - k - m))
      rwa [show m + k + (n + m - k - m) = n + m by omega] at h
  · simp only [Fin.sum_univ_three, l_ne_one, zero_smul, add_zero]
    rw [add_pow, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with main_result_q_submodule_and_formal_series
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le main_result_q_submodule_and_formal_series
      simp only [map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X, map_natCast,
        integral_covering_and_lifting.smul_eq_algebraMap_mul, Nat.add_sub_cancel_left]
      linear_combination (algebraMap R' R'⸨X⸩ (l 0) ^ (n + t) * algebraMap R' R'⸨X⸩ (l 2) ^ (n + m - (n + t)) *
        ((n + m).choose (n + t) : R'⸨X⸩) * hahn_series_map_ring_hom_diophantine_approximation_main_7 φ (X 0) ^ t *
          hahn_series_map_ring_hom_diophantine_approximation_main_7 φ (X 2) ^ (n + m - (n + t))) * e1
    · obtain ⟨s, hs⟩ : ∃ s, n + m - k = m + s := ⟨n + m - k - m, by omega⟩
      rw [show n + m - k - m = s by omega, hs]
      simp only [map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X, map_natCast,
        integral_covering_and_lifting.smul_eq_algebraMap_mul]
      linear_combination (algebraMap R' R'⸨X⸩ (l 0) ^ k * algebraMap R' R'⸨X⸩ (l 2) ^ (m + s) *
        ((n + m).choose k : R'⸨X⸩) * hahn_series_map_ring_hom_diophantine_approximation_main_7 φ (X 0) ^ k * hahn_series_map_ring_hom_diophantine_approximation_main_7 φ (X 2) ^ s) * e2

private theorem val_set_map_ring_hom {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R')
    (X : Fin 3 → R⸨X⸩) (hx : ∀ i, (X i).coeff 0 = (![0, 1, 0] : Fin 3 → R) i)
    {y : R⸨X⸩} (hy : y ∈ special_subalgebra X) : y.map φ ∈ special_subalgebra fun i => (X i).map φ := by
  change hahn_series_map_ring_hom_diophantine_approximation_main_7 φ y ∈ _
  unfold special_subalgebra at hy
  induction hy using Algebra.adjoin_induction with
  | mem z hz => exact Algebra.subset_adjoin (hahn_series_map_preserves φ X hx hz)
  | algebraMap r =>
    rw [← RingHom.comp_apply, hahn_series_map_ring_hom_compat_algebra_map, RingHom.comp_apply]
    exact Subalgebra.algebraMap_mem _ _
  | add a b _ _ ha hb => rw [map_add]; exact Subalgebra.add_mem _ ha hb
  | mul a b _ _ ha hb => rw [map_mul]; exact Subalgebra.mul_mem _ ha hb

private theorem order_and_leading_coeff_from_coeff_pattern {k : Type} [Field k] {y : k⸨X⸩} {j : ℤ} (h1 : y.coeff j = 1)
    (h2 : ∀ n < j, y.coeff n = 0) : y ≠ 0 ∧ y.order = j ∧ y.leadingCoeff = 1 := by
  have hy0 : y ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero (by rw [h1]; exact one_ne_zero)
  have add_order_eq_n : y.order = j := by
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (by rw [h1]; exact one_ne_zero)) ?_
    by_contra hlt
    push Not at hlt
    exact hy0 (HahnSeries.coeff_order_eq_zero.1 (h2 _ hlt))
  refine ⟨hy0, add_order_eq_n, ?_⟩
  rw [HahnSeries.leadingCoeff_eq, add_order_eq_n, h1]

private theorem predicate_equiv_subalgebra_coeff_char {k : Type} [Field k] {g : ℕ} (v : ℕ → Fin g → k)
    (A : Subalgebra k k⸨X⸩) (hA : ∀ c : ℕ →₀ k, (c.sum fun n a => a • v n) = 0 ↔
      ∃ y ∈ A, ∀ n : ℕ, y.coeff (-(n + 1 : ℕ) : ℤ) = c n) {j : ℕ} (hj : 1 ≤ j) :
    hahn_series_independent_index v j ↔ ∃ y ∈ A, y.coeff (-(j : ℤ)) = 1 ∧ ∀ n < -(j : ℤ), y.coeff n = 0 := by
  classical
  have hj0 : j ≠ 0 := by omega
  simp only [hahn_series_independent_index, hj0, false_or, hj, true_and]
  constructor
  · intro h
    obtain ⟨l, hl, hlc⟩ := (Finsupp.mem_span_image_iff_linearCombination k).1 h
    have hl' : ∀ n, j - 1 ≤ n → l n = 0 := fun n hn =>
      (Finsupp.mem_supported' k l).1 hl n (by simpa using hn)
    have hsum : ((Finsupp.single (j - 1) (1 : k) - l).sum fun n a => a • v n) = 0 := by
      rw [← Finsupp.linearCombination_apply, map_sub, Finsupp.linearCombination_single, one_smul,
        hlc, sub_self]
    obtain ⟨y, hyA, hy⟩ := (hA _).1 hsum
    refine ⟨y, hyA, ?_, ?_⟩
    · have := hy (j - 1)
      rw [Nat.sub_add_cancel hj] at this
      rw [this, Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same, hl' _ le_rfl, sub_zero]
    · intro n hn
      have hm : n = -((((-n - 1).toNat + 1 : ℕ)) : ℤ) := by omega
      rw [hm, hy, Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_of_ne (by omega),
        hl' _ (by omega), sub_zero]
  · rintro ⟨y, hyA, hy1, hy2⟩
    let c : ℕ →₀ k := Finsupp.onFinset (Finset.range j) (fun n => y.coeff (-(n + 1 : ℕ) : ℤ))
      (fun n hn => by
        rw [Finset.mem_range]
        by_contra hnj
        exact hn (hy2 _ (by omega)))
    have hc : (c.sum fun n a => a • v n) = 0 :=
      (hA c).2 ⟨y, hyA, fun n => by simp [c, Finsupp.onFinset_apply]⟩
    have hcj : c (j - 1) = 1 := by
      simp only [c, Finsupp.onFinset_apply]
      rw [Nat.sub_add_cancel hj, hy1]
    have hl : c - Finsupp.single (j - 1) 1 ∈ Finsupp.supported k k (Set.Iio (j - 1)) := by
      rw [Finsupp.mem_supported']
      intro n hn
      simp only [Set.mem_Iio, not_lt] at hn
      rw [Finsupp.coe_sub, Pi.sub_apply]
      rcases eq_or_lt_of_le hn with h | h
      · rw [← h, hcj, Finsupp.single_eq_same, sub_self]
      · rw [Finsupp.single_eq_of_ne (by omega), sub_zero]
        simp only [c, Finsupp.onFinset_apply]
        exact hy2 _ (by omega)
    have hmem : Finsupp.linearCombination k v (c - Finsupp.single (j - 1) 1) ∈
        Submodule.span k (v '' Set.Iio (j - 1)) :=
      (Finsupp.mem_span_image_iff_linearCombination k).2 ⟨_, hl, rfl⟩
    rw [map_sub, Finsupp.linearCombination_single, one_smul, Finsupp.linearCombination_apply, hc,
      zero_sub] at hmem
    simpa using neg_mem hmem

private theorem predicate_additive_in_index {k : Type} [Field k] {g : ℕ} (v : ℕ → Fin g → k) (A : Subalgebra k k⸨X⸩)
    (hA : ∀ c : ℕ →₀ k, (c.sum fun n a => a • v n) = 0 ↔
      ∃ y ∈ A, ∀ n : ℕ, y.coeff (-(n + 1 : ℕ) : ℤ) = c n) (i j : ℕ) :
    hahn_series_independent_index v i → hahn_series_independent_index v j → hahn_series_independent_index v (i + j) := by
  intro hi hj
  rcases Nat.eq_zero_or_pos i with rfl | hi1
  · simpa using hj
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · simpa using hi
  rw [predicate_equiv_subalgebra_coeff_char v A hA hi1] at hi
  rw [predicate_equiv_subalgebra_coeff_char v A hA hj1] at hj
  rw [predicate_equiv_subalgebra_coeff_char v A hA (by omega)]
  obtain ⟨y, hyA, hy1, hy2⟩ := hi
  obtain ⟨z, h_z_in_analytic, coordinate_satisfies_H, hz2⟩ := hj
  obtain ⟨-, hyo, opaque_theorem_in_namespace_Y⟩ := order_and_leading_coeff_from_coeff_pattern hy1 hy2
  obtain ⟨-, h_cross_block, h_eval_vanishes⟩ := order_and_leading_coeff_from_coeff_pattern coordinate_satisfies_H hz2
  have hlc : y.leadingCoeff * z.leadingCoeff ≠ 0 := by rw [opaque_theorem_in_namespace_Y, h_eval_vanishes, one_mul]; exact one_ne_zero
  have add_order_eq_n := HahnSeries.order_mul_of_ne_zero hlc
  refine ⟨y * z, A.mul_mem hyA h_z_in_analytic, ?_, ?_⟩
  · have := HahnSeries.coeff_mul_order_add_order y z
    rw [hyo, h_cross_block, opaque_theorem_in_namespace_Y, h_eval_vanishes, one_mul] at this
    rw [← this]
    congr 1
    push_cast
    ring
  · intro n hn
    apply HahnSeries.coeff_eq_zero_of_lt_order
    rw [add_order_eq_n, hyo, h_cross_block]
    push_cast at hn
    omega

private theorem exists_small_spanning_shifted_subset {k : Type} [Field k] {g : ℕ} (v : ℕ → Fin g → k)
    (frame_derivative_formula : Submodule.span k (Set.range v) = ⊤)
    (bound_add_diophantine_approximation_bounds_7 : ∀ i j, hahn_series_independent_index v i → hahn_series_independent_index v j → hahn_series_independent_index v (i + j)) :
    ∃ S : Finset ℕ, S.card = g ∧ (∀ i ∈ S, 1 ≤ i ∧ i < 2 * g) ∧
      Submodule.span k (Set.range fun s : S => v (s.1 - 1)) = ⊤ := by
  classical
  have h0 : hahn_series_independent_index v 0 := Or.inl rfl
  let P : ℕ → Finset ℕ := fun N => (Finset.range N).filter fun j => ¬ hahn_series_independent_index v j
  have hpos : ∀ j, ¬ hahn_series_independent_index v j → 1 ≤ j := fun j hj => by
    rcases Nat.eq_zero_or_pos j with rfl | h
    · exact absurd h0 hj
    · exact h
  have hind : ∀ N, LinearIndepOn k (fun j => v (j - 1)) (P N : Set ℕ) := by
    intro N
    induction N with
    | zero => simp [P, linearIndepOn_empty]
    | succ N ih =>
      by_cases hN : hahn_series_independent_index v N
      · have : P (N + 1) = P N := by
          simp only [P, Finset.range_add_one, Finset.filter_insert, hN, not_true_eq_false, ite_false]
        rw [this]; exact ih
      · have : P (N + 1) = insert N (P N) := by
          simp only [P, Finset.range_add_one, Finset.filter_insert, hN, not_false_eq_true, ite_true]
        rw [this, Finset.coe_insert]
        have scalar_point_eq_zero : N ∉ (P N : Set ℕ) := by simp [P]
        refine (linearIndepOn_insert scalar_point_eq_zero).2 ⟨ih, ?_⟩
        have h1 := hpos N hN
        have h_deformation : Submodule.span k ((fun j => v (j - 1)) '' (P N : Set ℕ)) ≤
            Submodule.span k (v '' Set.Iio (N - 1)) := by
          apply Submodule.span_mono
          rintro _ ⟨j, hj, rfl⟩
          simp only [P, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hj
          exact ⟨j - 1, by have := hpos j hj.2; simp only [Set.mem_Iio]; omega, rfl⟩
        intro hmem
        apply hN
        exact Or.inr ⟨h1, h_deformation hmem⟩
  have hcard : ∀ N, (P N).card ≤ g := by
    intro N
    have h := finrank_span_eq_card (hind N)
    have hle := Submodule.finrank_le
      (Submodule.span k (Set.range fun x : (P N : Set ℕ) => v (x.1 - 1)))
    rw [h, Module.finrank_fin_fun] at hle
    simpa using hle
  have hlt : ∀ j, ¬ hahn_series_independent_index v j → j < 2 * g := by
    intro j hj
    let T := (Finset.range (j + 1)).filter (hahn_series_independent_index v)
    have hT : T.card ≤ (P (j + 1)).card := by
      apply Finset.card_le_card_of_injOn (fun i => j - i)
      · intro i hi
        simp only [T, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi
        simp only [P, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
        refine ⟨by omega, fun h => hj ?_⟩
        have := bound_add_diophantine_approximation_bounds_7 i (j - i) hi.2 h
        rwa [Nat.add_sub_cancel' (by omega)] at this
      · intro i hi i' hi' he
        simp only [T, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi hi'
        simp only at he
        omega
    have hsum := Finset.card_filter_add_card_filter_not (s := Finset.range (j + 1))
      (p := hahn_series_independent_index v)
    rw [Finset.card_range] at hsum
    have := hcard (j + 1)
    change T.card + (P (j + 1)).card = j + 1 at hsum
    omega
  have evaluated_at_t : Submodule.span k (Set.range fun s : P (2 * g) => v (s.1 - 1)) = ⊤ := by
    refine eq_top_iff.2 ?_
    rw [← frame_derivative_formula]
    refine Submodule.span_le.2 (Set.range_subset_iff.2 fun n => ?_)
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases h : hahn_series_independent_index v (n + 1)
      · rcases h with h | ⟨-, h⟩
        · omega
        · simp only [Nat.add_sub_cancel] at h
          refine Submodule.span_le.2 ?_ h
          rintro _ ⟨m, hm, rfl⟩
          exact ih m hm
      · have hmem : n + 1 ∈ P (2 * g) := by
          simp only [P, Finset.mem_filter, Finset.mem_range]
          exact ⟨hlt _ h, h⟩
        exact Submodule.subset_span ⟨⟨n + 1, hmem⟩, by simp⟩
  refine ⟨P (2 * g), ?_, ?_, evaluated_at_t⟩
  · have hli : LinearIndependent k (fun s : P (2 * g) => v (s.1 - 1)) := hind (2 * g)
    have := finrank_span_eq_card hli
    rw [evaluated_at_t, finrank_top, Module.finrank_fin_fun, Fintype.card_coe] at this
    exact this.symm
  · intro i hi
    simp only [P, Finset.mem_filter, Finset.mem_range] at hi
    exact ⟨hpos i hi.2, hi.1⟩

private theorem neg_coeffs_finitely_supported {R : Type} [CommRing R] (y : R⸨X⸩) :
    ∃ c : ℕ →₀ R, ∀ n : ℕ, y.coeff (-(n + 1 : ℕ) : ℤ) = c n := by
  classical
  refine ⟨Finsupp.onFinset (Finset.range y.order.natAbs) (fun n => y.coeff (-(n + 1 : ℕ) : ℤ)) ?_,
    fun n => rfl⟩
  intro n hn
  rw [Finset.mem_range]
  by_contra h
  exact hn (HahnSeries.coeff_eq_zero_of_lt_order (by omega))

open Matrix in
private theorem local_ring_span_gives_surj_and_inj {O : Type} [CommRing O] [IsLocalRing O] {g : ℕ} (w : Fin g → Fin g → O)
    (h : Submodule.span (ResidueField O) (Set.range fun p => residue O ∘ w p) = ⊤) :
    (∀ u : Fin g → O, ∃ a : Fin g → O, ∑ p, a p • w p = u) ∧
      ∀ (R' : Type) [CommRing R'] (φ : O →+* R') (a : Fin g → R'), ∑ p, a p • (φ ∘ w p) = 0 → a = 0 := by
  classical
  let M : Matrix (Fin g) (Fin g) O := Matrix.of fun r p => w p r
  have is_unit_preserved_under_ring_map : ∀ (R' : Type) [CommRing R'] (φ : O →+* R') (a : Fin g → R'),
      (M.map φ) *ᵥ a = ∑ p, a p • (φ ∘ w p) := by
    intro R' _ φ a
    ext r
    simp [M, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hunit : IsUnit M.det := by
    have hk : IsUnit (M.map (residue O)) := by
      rw [← Matrix.mulVec_surjective_iff_isUnit]
      intro u
      have hu : u ∈ Submodule.span (ResidueField O) (Set.range fun p => residue O ∘ w p) :=
        h ▸ Submodule.mem_top
      obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hu
      exact ⟨a, (is_unit_preserved_under_ring_map _ _ a).trans ha⟩
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at hk
    exact (isUnit_map_iff (residue O) _).1 hk
  refine ⟨fun u => ⟨M⁻¹ *ᵥ u, ?_⟩, fun R' _ φ a ha => ?_⟩
  · have h1 := is_unit_preserved_under_ring_map O (RingHom.id O) (M⁻¹ *ᵥ u)
    have hM : M.map (RingHom.id O) = M := by ext; simp
    rw [hM, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec] at h1
    simpa using h1.symm
  · have det_bound_divisibility : IsUnit (M.map φ).det := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact hunit.map φ
    rw [← is_unit_preserved_under_ring_map] at ha
    have h2 := congrArg (fun v => (M.map φ)⁻¹ *ᵥ v) ha
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ det_bound_divisibility] using h2

theorem prop_v_implies_v2_implies_w_2 : prop_v_implies_v2_implies_w := by
  classical
  intro _ cech δ O _ _ _ G X hX
  obtain ⟨θ, hθ⟩ := cech δ O G X hX
  have hx : ∀ i, (X i).coeff 0 = (![0, 1, 0] : Fin 3 → O) i := by
    obtain ⟨ρ, hρ⟩ := hX.2.2.2.2.2
    exact fun i => (hρ.2.1 i).1
  have hk := hθ (ResidueField O) (residue O)
  obtain ⟨S, hcard, hrange, h_deformation⟩ := exists_small_spanning_shifted_subset (fun n => residue O ∘ θ n)
    (hk.2.2 (Field.toIsField _)) (predicate_additive_in_index _ _ hk.1)
  let e : S ≃ Fin (genus_2 δ) := S.equivFinOfCardEq hcard
  let w : Fin (genus_2 δ) → Fin (genus_2 δ) → O := fun p => θ ((e.symm p).1 - 1)
  have hrw : (Set.range fun p => residue O ∘ w p) = Set.range fun s : S => residue O ∘ θ (s.1 - 1) :=
    e.symm.surjective.range_comp (fun s : S => residue O ∘ θ (s.1 - 1))
  obtain ⟨hw, hind⟩ := local_ring_span_gives_surj_and_inj w (by rw [hrw]; exact h_deformation)
  have fiber_product_construction : ∀ y : O⸨X⸩, y.map (RingHom.id O) = y := fun y => by ext; simp
  have hreg : (special_subalgebra fun i => (X i).map (RingHom.id O)) = special_subalgebra X := by simp only [fiber_product_construction]
  have hO := hθ O (RingHom.id O)
  rw [hreg] at hO
  choose a ha using fun j => hw (θ (j - 1))
  let c : ℕ → ℕ →₀ O := fun j =>
    Finsupp.single (j - 1) 1 - ∑ p, Finsupp.single ((e.symm p).1 - 1) (a j p)
  have hc : ∀ j, ((c j).sum fun n b => b • (RingHom.id O ∘ θ n)) = 0 := by
    intro j
    rw [← Finsupp.linearCombination_apply]
    simp only [c, map_sub, map_sum, Finsupp.linearCombination_single, RingHom.coe_id,
      Function.id_comp, one_smul]
    rw [← ha j, sub_eq_zero]
  choose y hyA hyc using fun j => (hO.1 (c j)).1 (hc j)
  let f : ℕ → O⸨X⸩ := fun j =>
    if j = 0 then 1 else if j ∈ S then 0 else y j - algebraMap O O⸨X⸩ ((y j).coeff 0)
  have hfA : ∀ j, f j ∈ special_subalgebra X := by
    intro j
    simp only [f]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
    · exact sub_mem (hyA j) (Subalgebra.algebraMap_mem _ _)
  have hcoeff : ∀ j i, j ∉ S → i ∉ S → (f j).coeff (-(i : ℤ)) = if i = j then 1 else 0 := by
    intro j i hj hi
    by_cases hj0 : j = 0
    · subst hj0
      simp [f, HahnSeries.coeff_one]
    by_cases kernel_preservation_bounded_height_polynomials_and_eigenform_exi : i = 0
    · subst kernel_preservation_bounded_height_polynomials_and_eigenform_exi
      simp [f, hj0, hj, hahn_algebra_map_single_zero, Ne.symm hj0]
    have hi' : (-(i : ℤ)) = -((i - 1 + 1 : ℕ) : ℤ) := by omega
    have kernel_nonzero : (-(i : ℤ)) ≠ 0 := by omega
    simp only [f, hj0, hj, ite_false, HahnSeries.coeff_sub, hahn_algebra_map_single_zero,
      HahnSeries.coeff_single, kernel_nonzero, sub_zero]
    rw [hi', hyc j (i - 1)]
    simp only [c, Finsupp.coe_sub, Finsupp.coe_finsetSum, Pi.sub_apply, Finset.sum_apply,
      Finsupp.single_apply]
    rw [Finset.sum_eq_zero]
    · by_cases hij : i = j
      · simp [hij]
      · simp only [show ¬ (j - 1 = i - 1) by omega, ↓reduceIte]
        simp [hij]
    · intro p _
      have hp := (e.symm p).2
      have h1 := (hrange _ hp).1
      refine ite_eq_right_iff.2 fun h => absurd ?_ hi
      have : (e.symm p).1 = i := by omega
      exact this ▸ hp
  have h_span_eq_5 : ∀ (R' : Type) [CommRing R'] [IsDomain R'] (φ : O →+* R'),
      ∀ z ∈ special_subalgebra (fun i => (X i).map φ), z ∈ Submodule.span R' (Set.range fun j => (f j).map φ) := by
    intro R' _ _ φ z hz
    have hR := hθ R' φ
    let N := z.order.natAbs
    have hN : ∀ i : ℕ, N < i → z.coeff (-(i : ℤ)) = 0 := fun i hi =>
      HahnSeries.coeff_eq_zero_of_lt_order (by omega)
    let T := (Finset.range (N + 1)).filter (· ∉ S)
    let t := z - ∑ i ∈ T, z.coeff (-(i : ℤ)) • (f i).map φ
    have htA : t ∈ special_subalgebra (fun i => (X i).map φ) :=
      sub_mem hz (sum_mem fun i _ => subalgebra_closed_under_smul_from_base _ _ (val_set_map_ring_hom φ X hx (hfA i)))
    have ht : ∀ i, i ∉ S → t.coeff (-(i : ℤ)) = 0 := by
      intro i hi
      have log_height_bound : ∀ i' ∈ T, (z.coeff (-(i' : ℤ)) • (f i').map φ).coeff (-(i : ℤ)) =
          if i' = i then z.coeff (-(i : ℤ)) else 0 := by
        intro i' hi'
        rw [HahnSeries.coeff_smul, HahnSeries.map_coeff,
          hcoeff i' i (Finset.mem_filter.1 hi').2 hi]
        by_cases h : i' = i
        · subst h; simp
        · simp [h, Ne.symm h]
      simp only [t, HahnSeries.coeff_sub, HahnSeries.coeff_sum]
      rw [Finset.sum_congr rfl log_height_bound, Finset.sum_ite_eq']
      split_ifs with h_mem_subring
      · exact sub_self _
      · rw [sub_zero]
        apply hN
        by_contra hle
        exact h_mem_subring (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hi⟩)
    obtain ⟨c', hc'⟩ := neg_coeffs_finitely_supported t
    have hsupp : c'.support ⊆ S.image (· - 1) := by
      intro n hn
      rw [Finsupp.mem_support_iff] at hn
      rw [Finset.mem_image]
      by_contra kernel_nonzero
      apply hn
      rw [← hc' n]
      exact ht (n + 1) fun h => kernel_nonzero ⟨n + 1, h, by omega⟩
    have hsum : (c'.sum fun n b => b • (φ ∘ θ n)) = ∑ p, c' ((e.symm p).1 - 1) • (φ ∘ w p) := by
      rw [Finsupp.sum_of_support_subset c' hsupp (fun n b => b • (φ ∘ θ n)) (fun _ _ => zero_smul _ _),
        Finset.sum_image (fun x hx y hy hxy => by
          have := (hrange x hx).1; have := (hrange y hy).1; omega),
        ← Finset.sum_coe_sort S]
      exact (e.symm.sum_comp (fun s : S => c' (s.1 - 1) • (φ ∘ θ (s.1 - 1)))).symm
    have house_zero_eq_zero_house_function_and_theta_polynomials := hind R' φ _ (hsum ▸ (hR.1 c').2 ⟨t, htA, hc'⟩)
    have imag_lower_bound : ∀ s ∈ S, c' (s - 1) = 0 := by
      intro s hs
      have := congrFun house_zero_eq_zero_house_function_and_theta_polynomials (e ⟨s, hs⟩)
      simpa using this
    have height_of_finite_family_nonneg : t = 0 := by
      refine hR.2.1 t htA fun n hn => ?_
      obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = -(i : ℤ) := ⟨n.natAbs, by omega⟩
      by_cases hi : i ∈ S
      · have h1 := (hrange i hi).1
        have : (-(i : ℤ)) = -((i - 1 + 1 : ℕ) : ℤ) := by omega
        rw [this, hc', imag_lower_bound i hi]
      · exact ht i hi
    have hz' : z = ∑ i ∈ T, z.coeff (-(i : ℤ)) • (f i).map φ := sub_eq_zero.1 height_of_finite_family_nonneg
    rw [hz']
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨⟨S, f⟩, ⟨hcard, hrange, by simp [f], fun j hj => ?_, fun j hj i hi => hcoeff j i hj hi, fun i j => ?_⟩, fun R' _ _ φ => ?_⟩
  · have := (hrange j hj).1
    simp [f, hj, show j ≠ 0 by omega]
  · have := h_span_eq_5 O (RingHom.id O) (f i * f j) (by rw [hreg]; exact mul_mem (hfA i) (hfA j))
    simpa only [fiber_product_construction] using this
  · show Algebra.adjoin R' (Set.range fun j => (f j).map φ) = _
    exact le_antisymm (Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact val_set_map_ring_hom φ X hx (hfA j)))
      (fun z hz => Submodule.span_induction (fun x hx => Algebra.subset_adjoin hx) (zero_mem _)
        (fun x y _ _ hx hy => add_mem hx hy) (fun b x _ hx => subalgebra_closed_under_smul_from_base _ b hx) (h_span_eq_5 R' φ z hz))

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main
