import Proofs.valuation_derivation_data

namespace bounded_height_framework.filter_structure_shift_lift_convexity.ultraproduct_valuation_hierarchy
open smooth_proper_integral_curve smooth_proper_integral_curve.derivation_interpolation_data NumberField Height Module IntermediateField
namespace valuation_subring_height_transfer
variable {K M : Type} [Field K] [Field M] {n₁ n₂ n₃ n₄ k k' : ℕ} {a : Fin n₁ → M} {b : Fin n₂ → M} {a' : Fin n₃ → M}
  {b' : Fin n₄ → M} {l : M}

theorem derivation_transfer (τ : M →+* K) {s : Set K} (ha : a ≠ 0) (hb' : b' ≠ 0) (hl : l ≠ 0)
    (h : Le s k k' (τ l) (τ ∘ a) (τ ∘ b) (τ ∘ a') (τ ∘ b')) : Le (τ ⁻¹' s) k k' l a b a' b' := by
  obtain ⟨j, i', H⟩ := h
  simp only [Function.comp_apply, ← map_pow, ← map_mul] at H
  have ne : b j ^ k' * a' i' ^ k ≠ 0 := fun z => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
    obtain ⟨j', hj⟩ := Function.ne_iff.1 hb'
    obtain ⟨G, -, e⟩ := H i j'
    rw [z, map_zero, mul_zero, map_eq_zero] at e
    exact mul_ne_zero hl (mul_ne_zero (pow_ne_zero _ hi) (pow_ne_zero _ hj)) e
  refine ⟨j, i', fun i j' => ⟨_, ?_, (div_mul_cancel₀ _ ne).symm⟩⟩
  obtain ⟨G, m, e⟩ := H i j'
  rwa [Set.mem_preimage, map_div₀, e, mul_div_cancel_right₀ _ ((map_ne_zero τ).2 ne)]

def ring [NumberField M] (v : FinitePlace M) : ValuationSubring M where
  carrier := {x | v x ≤ 1}
  mul_mem' := fun {x y} h h' => by
    rw [Set.mem_ofPred_eq, map_mul]; exact (mul_le_of_le_one_left (apply_nonneg v y) h).trans h'
  one_mem' := (map_one v).le
  add_mem' := fun {x y} h h' => (v.add_le x y).trans (max_le h h')
  zero_mem' := (map_zero v).trans_le zero_le_one
  neg_mem' := fun {x} h => (map_neg_eq_map v x).trans_le h
  mem_or_inv_mem' := fun x => (le_total (v x) 1).imp id fun h => (map_inv₀ v x).trans_le (inv_le_one_of_one_le₀ h)

theorem cast_succ_2 (τ : M →+* K) (W : ValuationSubring M) : ∃ A : ValuationSubring K, ∀ x, τ x ∈ A → x ∈ W := by
  obtain ⟨A, h, loc⟩ := IsLocalRing.exists_factor_valuationRing (τ.comp W.subtype)
  refine ⟨A, fun x m => (W.mem_or_inv_mem x).elim id fun i => ?_⟩
  by_cases x0 : x = 0
  · exact x0 ▸ W.zero_mem
  have u : IsUnit (⟨x⁻¹, i⟩ : W) := loc.1 _ (.of_mul_eq_one ⟨τ x, m⟩ (Subtype.ext (by
    change τ x⁻¹ * τ x = 1
    rw [← map_mul, inv_mul_cancel₀ x0, map_one])))
  have := (W.valuation_eq_one_iff _).1 u
  rw [map_inv₀, inv_eq_one] at this
  exact (W.valuation_le_one_iff _).1 this.le

theorem extends_embedding_to_complex [CharZero K] [Algebra.IsAlgebraic ℚ K] [NumberField M] (τ : M →+* K) (φ : M →+* ℂ) :
    ∃ χ : K →+* ℂ, ∀ x, χ (τ x) = φ x := by
  let _ := τ.toAlgebra
  let _ := φ.toAlgebra
  have : Algebra.IsAlgebraic M K := Algebra.IsAlgebraic.tower_top (K := ℚ) M
  let χ : K →ₐ[M] ℂ := IsAlgClosed.lift
  exact ⟨χ, χ.commutes⟩

def rel_prod_x {n n' : ℕ} (k k' : ℕ) (x : Fin n → M) (y : Fin n' → M) : Fin (n * n') → M :=
  (fun p : Fin n × Fin n' => (x ^ k) p.1 * (y ^ k') p.2) ∘ finProdFinEquiv.symm

theorem irreducible_maps_to_nonzero_in_completion {n : ℕ} {x : Fin n → M} (h : x ≠ 0) (k : ℕ) : x ^ k ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  exact Function.ne_iff.2 ⟨i, pow_ne_zero k hi⟩

theorem pair_product_nonzero (ha : a ≠ 0) (hb : b ≠ 0) : rel_prod_x k k' a b ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hb
  refine Function.ne_iff.2 ⟨finProdFinEquiv (i, j), ?_⟩
  simp only [rel_prod_x, Function.comp_apply, Equiv.symm_apply_apply]
  exact mul_ne_zero (pow_ne_zero k hi) (pow_ne_zero k' hj)

theorem logHeight_mul_pow [NumberField M] (ha : a ≠ 0) (hb : b ≠ 0) :
    logHeight (rel_prod_x k k' a b) = k * logHeight a + k' * logHeight b := by
  rw [rel_prod_x, logHeight_comp_equiv, logHeight_fun_mul_eq (irreducible_maps_to_nonzero_in_completion ha k) (irreducible_maps_to_nonzero_in_completion hb k'), logHeight_pow, logHeight_pow]

theorem le_implies_existential_factorization {s t : Set M} (st : s ⊆ t) (h : Le s k k' l a b a' b') : ∃ j, ∀ i, ∃ G ∈ t,
    l * rel_prod_x k' k a b' i ^ 1 = G * rel_prod_x k' k b a' j ^ 1 * 1 ^ 0 := by
  obtain ⟨j, i', H⟩ := h
  refine ⟨finProdFinEquiv (j, i'), fun p => ?_⟩
  obtain ⟨⟨i, j'⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨G, m, e⟩ := H i j'
  refine ⟨G, st m, ?_⟩
  simp only [rel_prod_x, Function.comp_apply, Equiv.symm_apply_apply, pow_one, pow_zero, mul_one]
  exact e

theorem index_type_constructor [CharZero K] [Algebra.IsAlgebraic ℚ K] [NumberField M] (τ : M →+* K) (N : ℕ+) (ha : a ≠ 0) (hb : b ≠ 0)
    (ha' : a' ≠ 0) (hb' : b' ≠ 0) (hl : l ≠ 0)
    (h : ∀ β, norm_structure_extended_scheme_height_properties β → Le (β N) k k' (τ l) (τ ∘ a) (τ ∘ b) (τ ∘ a') (τ ∘ b')) :
    k' * (logHeight a - logHeight b) ≤ k * (logHeight a' - logHeight b') + 2 * finrank ℚ M * Real.log (N : ℕ) := by
  have := pole_instance.height_bounds_8 M _ _ 1 0 N (rel_prod_x k' k a b') (rel_prod_x k' k b a') l (fun _ => 1) (fun _ => 1) one_pos N.pos
    (pair_product_nonzero ha hb') (pair_product_nonzero hb ha') hl Set.finite_range_const (fun v => ⟨one_ne_zero, ?_⟩) fun v => ⟨one_ne_zero, ?_⟩
  · rw [logHeight_mul_pow ha hb', logHeight_mul_pow hb ha'] at this
    simp only [Nat.cast_one, Nat.cast_zero, zero_mul] at this
    linarith
  · obtain ⟨χ, e⟩ := extends_embedding_to_complex τ v.embedding
    refine le_implies_existential_factorization (t := {G | v G ≤ (N : ℕ)}) (fun x m => ?_)
      (derivation_transfer τ ha hb' hl (h _ ((pole_instance.h_standard_filtrations K).2.1 χ)))
    rwa [Set.mem_preimage, Set.mem_ofPred_eq, e, InfinitePlace.norm_embedding_eq] at m
  · obtain ⟨A, e⟩ := cast_succ_2 τ (ring v)
    refine le_implies_existential_factorization (t := {G | v ((N : ℕ) * G) ≤ 1}) (fun x m => e _ ?_)
      (derivation_transfer τ ha hb' hl (h _ ((pole_instance.h_standard_filtrations K).1 A)))
    rwa [map_mul, map_natCast]

theorem normal_form {E : Type} [Field E] [NumberField E] [NumberField M] (ι : E →+* M) {n : ℕ} (x : Fin n → E) :
    logHeight (ι ∘ x) = finrank ℚ M * (logHeight x / finrank ℚ E) := by
  let _ := ι.toAlgebra
  have p : (finrank ℚ E : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  refine (pole_instance.log_height_prop E M _ x).trans ?_
  rw [← finrank_mul_finrank ℚ E M, Nat.cast_mul]
  field_simp

theorem ring_hom_preserves_nonzero_valuation_subring_height_transfer {E : Type} [Field E] (ι : E →+* M) {n : ℕ} {x : Fin n → E} (h : x ≠ 0) : ι ∘ x ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  exact Function.ne_iff.2 ⟨i, (map_ne_zero ι).2 hi⟩

theorem derivation_common_divisor [CharZero K] [Algebra.IsAlgebraic ℚ K] {E E' : Type} [Field E] [NumberField E] [Field E']
    [NumberField E'] (σ : E →+* K) (σ' : E' →+* K) (l : K) : ∃ M : IntermediateField ℚ K, NumberField M ∧
      (∀ x, σ x ∈ M) ∧ (∀ x, σ' x ∈ M) ∧ l ∈ M := by
  have : FiniteDimensional ℚ σ.toRatAlgHom.fieldRange := σ.toRatAlgHom.toLinearMap.finiteDimensional_range
  have : FiniteDimensional ℚ σ'.toRatAlgHom.fieldRange := σ'.toRatAlgHom.toLinearMap.finiteDimensional_range
  have := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ) l)
  refine ⟨σ.toRatAlgHom.fieldRange ⊔ σ'.toRatAlgHom.fieldRange ⊔ ℚ⟮l⟯, .of_module_finite ℚ _, fun x => ?_,
    fun x => ?_, le_sup_right (a := _ ⊔ _) (b := ℚ⟮l⟯) (mem_adjoin_simple_self ℚ l)⟩
  · exact (le_sup_left.trans le_sup_left : σ.toRatAlgHom.fieldRange ≤ _) ⟨x, rfl⟩
  · exact (le_sup_right.trans le_sup_left : σ'.toRatAlgHom.fieldRange ≤ _) ⟨x, rfl⟩

end valuation_subring_height_transfer
open valuation_subring_height_transfer

theorem implies_main_conclusions (_h : condition_level_2_ultraproduct_valuation_hierarchy) : measure_minkowski_constructions := by
  intro k k' N hk hk'
  refine ⟨2 * Real.log (N : ℕ) / (k * k'), ?_⟩
  intro K E E' _ _ _ _ _ _ _ σ σ' n₁ n₂ n₃ n₄ a b a' b' l ha hb ha' hb' hl H
  obtain ⟨M, _, m, m', convolution_shift_identity_witt_vector_measure⟩ := derivation_common_divisor σ σ' l
  have := index_type_constructor (k := k) (k' := k') (algebraMap M K) N (ring_hom_preserves_nonzero_valuation_subring_height_transfer (σ.codRestrict M m) ha) (ring_hom_preserves_nonzero_valuation_subring_height_transfer (σ.codRestrict M m) hb)
    (ring_hom_preserves_nonzero_valuation_subring_height_transfer (σ'.codRestrict M m') ha') (ring_hom_preserves_nonzero_valuation_subring_height_transfer (σ'.codRestrict M m') hb') (l := (⟨l, convolution_shift_identity_witt_vector_measure⟩ : M))
    (fun z => hl (congrArg Subtype.val z)) (by exact H)
  simp only [valuation_subring_height_transfer.normal_form] at this
  have p : (0 : ℝ) < finrank ℚ M := Nat.cast_pos.2 finrank_pos
  have q : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have q' : (0 : ℝ) < k' := Nat.cast_pos.2 hk'
  refine le_of_mul_le_mul_left ?_ (mul_pos p (mul_pos q q'))
  convert this using 1 <;> field_simp

end bounded_height_framework.filter_structure_shift_lift_convexity.ultraproduct_valuation_hierarchy
