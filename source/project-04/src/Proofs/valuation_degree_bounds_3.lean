import Proofs.valuation_height_bounds_12

set_option autoImplicit false
noncomputable section
namespace valuation_height_framework.valuation_degree_bounds
open IntermediateField E291425 Module
variable {k E : Type} [Field k] [Field E] [Algebra k E]
theorem degree_eq_sum_over_support (X : surjective_valuation_structure k E →₀ ℕ) {T : Finset (surjective_valuation_structure k E)} (h : X.support ⊆ T) : (X.degree : ℤ) = ∑ v ∈ T, (X v : ℤ) := by
  rw [show X.degree = ∑ v ∈ X.support, X v from rfl, Finset.sum_subset h fun v _ m => Finsupp.notMem_support_iff.1 m, Nat.cast_sum]
theorem degree_shifted_map (v : surjective_valuation_structure k E) (n : ℤ) : v.valuation_bound_by_exp (v.pair_AD_satisfies ^ n) n := v.le_valuation_iff_general.2 (Or.inr (by simp))
variable [IsAlgClosed k] [CharZero k] [transcendental_extension_class_derivation_conductor_valuation k E]
theorem existence_nonzero_denominator {n : ℕ} {f : Fin n → E} (li : LinearIndependent k f) {a : surjective_valuation_structure k E → ℤ} (h : ∀ i (v : surjective_valuation_structure k E), v.valuation_bound_by_exp (f i) (a v)) (D : surjective_valuation_structure k E →₀ ℕ) (l : D.degree < n) :
    ∃ g ≠ (0 : E), ∀ v : surjective_valuation_structure k E, v.valuation_bound_by_exp g (D v + a v) := by
  choose α hα using fun (v : surjective_valuation_structure k E) i => v.three_term_max_bound (D v) (f i * v.pair_AD_satisfies ^ (-a v)) (((h i v).mul (degree_shifted_map v _)).mono (add_neg_cancel _).ge)
  have coordinate_cell : ¬ LinearIndependent k fun i (p : Σ v : D.support, Fin (D v)) => α p.1 i p.2 := fun q => by
    have c := q.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sigma, Fintype.card_fin] at c
    simp only [Fintype.card_fin] at c
    rw [Finset.sum_coe_sort D.support fun v => D v] at c
    exact l.not_ge c
  obtain ⟨c, z, i₀, c0⟩ := Fintype.not_linearIndependent_iff.1 coordinate_cell
  refine ⟨∑ i, c i • f i, fun q => c0 (Fintype.linearIndependent_iff.1 li c q i₀), fun v => ?_⟩
  have z' : ∀ j, ∑ i, c i * α v i j = 0 := fun j => by
    have := congrFun z ⟨⟨v, Finsupp.mem_support_iff.2 j.pos.ne'⟩, j⟩
    simpa using this
  have e : ∑ i, c i • f i = (∑ i, c i • (f i * v.pair_AD_satisfies ^ (-a v) - ∑ j, α v i j • v.pair_AD_satisfies ^ (j : ℕ))) * v.pair_AD_satisfies ^ a v := by
    simp only [smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, z', zero_smul, Finset.sum_const_zero, sub_zero, Finset.sum_mul, smul_mul_assoc, mul_assoc, ← zpow_add₀ v.preimage_of_exp_neg_one_ne_zero, neg_add_cancel,
      zpow_zero, mul_one]
  rw [e]
  exact (surjective_valuation_structure.valuation_bound_by_exp.growth_bound_finset_sum fun i _ => (hα v i).smul _).mul (degree_shifted_map v _)
theorem rel_neg_x {f : E} (pair_zero_eq_encode_decode_state : f ≠ 0) {D D' : surjective_valuation_structure k E →₀ ℕ} (h : ∀ v : surjective_valuation_structure k E, v.valuation_bound_by_exp f (D' v + -D v)) : D'.degree ≤ D.degree := by
  classical
  let T := (nonzero_valuation_set_finite (k := k) f).toFinset ∪ (D.support ∪ D'.support)
  have a := finsum_val_eq_zero (k := k) f
  rw [finsum_eq_sum_of_support_subset (s := T) _ fun v m => Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 m)] at a
  have b : ∑ v ∈ T, ((D' v : ℤ) + -D v) ≤ ∑ v ∈ T, v.to_fin_conversion f := Finset.sum_le_sum fun v _ => (v.le_valuation_iff_int pair_zero_eq_encode_decode_state).1 (h v)
  rw [a, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← degree_eq_sum_over_support D (Finset.subset_union_left.trans Finset.subset_union_right),
    ← degree_eq_sum_over_support D' (Finset.subset_union_right.trans Finset.subset_union_right)] at b
  omega
theorem top (D : surjective_valuation_structure k E →₀ ℕ) (n : ℕ) (f : Fin n → E) (li : LinearIndependent k f) (h : ∀ i (v : surjective_valuation_structure k E), v.valuation_bound_by_exp (f i) (-D v)) : n ≤ D.degree + 1 := by
  obtain ⟨t, ht, -⟩ := transcendental_extension_class_derivation_conductor_valuation.out (k := k) (Φ := E)
  obtain ⟨T, -, s⟩ := valuation_sum_equals_degree_derivation_conductor_valuation (k := k) t
  obtain ⟨v, -⟩ := Finset.nonempty_of_sum_ne_zero (s.trans_ne (Nat.cast_ne_zero.2 (volume_positive ht).ne'))
  have e : (D + Finsupp.single v 1).degree = D.degree + 1 := by simp
  refine not_lt.1 fun l => ?_
  obtain ⟨g, degree_bound_s, q⟩ := existence_nonzero_denominator li h (D + Finsupp.single v 1) (e.trans_lt l)
  have := rel_neg_x degree_bound_s q
  omega
theorem lower_tail_sup {t u : E} (h : ∀ v : surjective_valuation_structure k E, v.valuation_bound_by_exp t 0 → v.valuation_bound_by_exp u 0) : ∃ d, join_of_ring_hom_ranges k t u d := by
  refine ⟨∑ v ∈ (nonzero_valuation_set_finite (k := k) u).toFinset, (v.to_fin_conversion u).natAbs, fun v => ?_⟩
  rcases le_or_gt 0 (v.to_fin_conversion t) with l | l
  · rw [min_eq_right l, mul_zero]
    exact h v (v.le_valuation_iff_general.2 (Or.inr l))
  have a : (v.to_fin_conversion u).natAbs ≤ ∑ v ∈ (nonzero_valuation_set_finite (k := k) u).toFinset, (v.to_fin_conversion u).natAbs := by
    by_cases q : v.to_fin_conversion u = 0
    · rw [q]
      exact Nat.zero_le _
    · exact Finset.single_le_sum (f := fun v : surjective_valuation_structure k E => (v.to_fin_conversion u).natAbs) (fun _ _ => Nat.zero_le _) ((Set.Finite.mem_toFinset _).2 q)
  generalize ∑ v ∈ (nonzero_valuation_set_finite (k := k) u).toFinset, (v.to_fin_conversion u).natAbs = d at a ⊢
  have b : (d : ℤ) * v.to_fin_conversion t ≤ d * -1 := mul_le_mul_of_nonneg_left (by omega) d.cast_nonneg
  rw [min_eq_left l.le]
  exact (v.at_valuation u).mono (by omega)
open scoped IntermediateField.algebraAdjoinAdjoin in
theorem basis_repr_decomposition {t : E} (ht : Transcendental k t) : ∃ (ω : Fin (max_fiber_cardinality k t) → E) (d : Fin (max_fiber_cardinality k t) → ℕ), LinearIndependent k⟮t⟯ ω ∧ ∀ j, join_of_ring_hom_ranges k t (ω j) (d j) := by
  have := transcendental_extension_finite_dimensional ht
  have h : ∀ u : E, ∃ (y : k⟮t⟯ˣ) (d : ℕ), join_of_ring_hom_ranges k t (y • u) d := fun u => by
    obtain ⟨y, y_is_nonzero, q⟩ := ((IsFractionRing.isAlgebraic_iff (Algebra.adjoin k {t}) k⟮t⟯ E).2 (Algebra.IsAlgebraic.isAlgebraic u)).exists_integral_multiple
    exact ⟨Units.mk0 (algebraMap (Algebra.adjoin k {t}) k⟮t⟯ y) ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 y_is_nonzero), lower_tail_sup fun v m => v.integral_element_preserves_valuation_support m q⟩
  choose y d h using h
  let b := Module.finBasis k⟮t⟯ E
  exact ⟨_, fun j => d (b j), b.linearIndependent.units_smul fun j => y (b j), fun j => h (b j)⟩

theorem linear_independent_valuation_bound_implies_differentiable_division (linear_independent_valuation_bound_valuation_rank_linear_independence : valuation_height_framework.linear_independent_valuation_bound_valuation_height_framework) : valuation_height_framework.valuation_dimension_property := by
  intro k E _ _ _ _ _ _
  have key : ∀ t : E, Transcendental k t → ∀ (ω : Fin (max_fiber_cardinality k t) → E) (d : Fin (max_fiber_cardinality k t) → ℕ), LinearIndependent k⟮t⟯ ω → (∀ j, join_of_ring_hom_ranges k t (ω j) (d j)) → max_fiber_cardinality k t ≤ ∑ j, d j + 1 ∧
      ∑ j, d j + 1 - max_fiber_cardinality k t ∈ {g | ∀ D : surjective_valuation_structure k E →₀ ℕ, ∃ f : Fin (D.degree + 1 - g) → E, LinearIndependent k f ∧ ∀ i (v : surjective_valuation_structure k E), v.valuation_bound_by_exp (f i) (-D v)} := fun t ht ω d li l => by
    have r := linear_independent_valuation_bound_valuation_rank_linear_independence k E t ht ω d li l
    obtain ⟨f, a, b⟩ := r 0
    have c := top 0 _ f a b
    refine ⟨by omega, fun D => ?_⟩
    rw [show D.degree + 1 - (∑ j, d j + 1 - max_fiber_cardinality k t) = D.degree + max_fiber_cardinality k t - ∑ j, d j by omega]
    exact r D
  obtain ⟨t₀, h₀, -⟩ := transcendental_extension_class_derivation_conductor_valuation.out (k := k) (Φ := E)
  obtain ⟨omega_singleton, d₀, a₀, b₀⟩ := basis_repr_decomposition h₀
  have one : ∀ D : surjective_valuation_structure k E →₀ ℕ, ∃ f : Fin (D.degree + 1 - defect_of_curve k E) → E, LinearIndependent k f ∧ ∀ i (v : surjective_valuation_structure k E), v.valuation_bound_by_exp (f i) (-D v) :=
    Nat.sInf_mem ⟨_, (key t₀ h₀ omega_singleton d₀ a₀ b₀).2⟩
  refine ⟨fun D => ⟨one D, top D, fun D' l => ?_⟩, fun v => ?_, fun t ht ω d li l => ?_⟩
  · obtain ⟨f, a, b⟩ := one D
    exact (existence_nonzero_denominator a b D' (by omega)).imp fun g h => ⟨h.1, fun v => (h.2 v).mono (sub_eq_add_neg _ _).le⟩
  · obtain ⟨f, a, b⟩ := one (Finsupp.single v (defect_of_curve k E + 1))
    have c : ∀ i, ∀ w : surjective_valuation_structure k E, w ≠ v → w.valuation_bound_by_exp (f i) 0 := fun i w q => (b i w).mono (by simp [q])
    obtain ⟨i, q⟩ : ∃ i, ¬ v.valuation_bound_by_exp (f i) 0 := not_forall.1 fun h => by
      have := top 0 _ f a fun i w => (show w.valuation_bound_by_exp (f i) 0 from (eq_or_ne w v).elim (fun e => e ▸ h i) (c i w)).mono (by simp)
      simp only [Finsupp.degree_single, map_zero] at this
      omega
    obtain ⟨pair_zero_eq_encode_decode_state, q⟩ := not_or.1 (v.le_valuation_iff_general.not.1 q)
    have s := finsum_neg_val_eq (k := k) (f i)
    rw [finsum_eq_single _ v fun w m => max_eq_right (neg_nonpos.2 ((w.le_valuation_iff_int pair_zero_eq_encode_decode_state).1 (c i w m)))] at s
    have u := (v.le_valuation_iff_int pair_zero_eq_encode_decode_state).1 (b i v)
    rw [Finsupp.single_eq_same] at u
    exact ⟨f i, ⟨not_le.1 q, c i⟩, by omega⟩
  · obtain ⟨a, b⟩ := key t ht ω d li l
    have c : defect_of_curve k E ≤ _ := Nat.sInf_le b
    omega
end valuation_height_framework.valuation_degree_bounds
