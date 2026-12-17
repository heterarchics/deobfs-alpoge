module

public import Proofs.sum_check_complexity
public import Proofs.masking_energy_transfer

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.transcendence_height_bounds
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]

section
variable {I I' T T' U : Type} (equiv_via_e6 : I ≃ I') (eT : T ↪ T')
def product_embedding : I × ((Bool ⊕ T) ⊕ U) ↪ I' × ((Bool ⊕ T') ⊕ U) :=
  equiv_via_e6.toEmbedding.prodMap (((Function.Embedding.refl Bool).sumMap eT).sumMap (.refl U))
def extend_along_embedding_masking_complexity_framework (y : I × ((Bool ⊕ T) ⊕ U) → F) : I' × ((Bool ⊕ T') ⊕ U) → F := Function.extend (product_embedding equiv_via_e6 eT) y 0
lemma extend_agrees_on_image_masking_complexity_framework (y : I × ((Bool ⊕ T) ⊕ U) → F) (p) : extend_along_embedding_masking_complexity_framework equiv_via_e6 eT y (product_embedding equiv_via_e6 eT p) = y p :=
  (product_embedding equiv_via_e6 eT).injective.extend_apply ..
lemma extend_preserves_inl_inl (y : I × ((Bool ⊕ T) ⊕ U) → F) (i b) : extend_along_embedding_masking_complexity_framework equiv_via_e6 eT y (equiv_via_e6 i, .inl (.inl b)) = y (i, .inl (.inl b)) :=
  extend_agrees_on_image_masking_complexity_framework equiv_via_e6 eT y (i, .inl (.inl b))
lemma extend_preserves_inr (y : I × ((Bool ⊕ T) ⊕ U) → F) (i u) : extend_along_embedding_masking_complexity_framework equiv_via_e6 eT y (equiv_via_e6 i, .inr u) = y (i, .inr u) :=
  extend_agrees_on_image_masking_complexity_framework equiv_via_e6 eT y (i, .inr u)
lemma extend_preserves_inl_inr (y : I × ((Bool ⊕ T) ⊕ U) → F) (i t) :
    extend_along_embedding_masking_complexity_framework equiv_via_e6 eT y (equiv_via_e6 i, .inl (.inr t)) = Function.extend eT (fun t => y (i, .inl (.inr t))) 0 t := by
  by_cases q : ∃ s, eT s = t
  · obtain ⟨s, rfl⟩ := q
    exact (extend_agrees_on_image_masking_complexity_framework equiv_via_e6 eT y (i, .inl (.inr s))).trans
      (eT.injective.extend_apply (fun t => y (i, .inl (.inr t))) 0 s).symm
  · rw [Function.extend_apply' _ _ _ q, extend_along_embedding_masking_complexity_framework, Function.extend_apply']; · rfl
    rintro ⟨⟨_, (_ | s) | _⟩, h⟩ <;> simp [product_embedding] at h
    exact q ⟨s, h.2⟩
lemma extend_preserves_support_function (y : I × ((Bool ⊕ T) ⊕ U) → F) : valuation_adic_condition (extend_along_embedding_masking_complexity_framework equiv_via_e6 eT y) = valuation_adic_condition y := by
  rw [indicator_eq_sum, indicator_eq_sum]
  simp only [pair_collision_property, equiv_via_e6.surjective.forall, equiv_via_e6.surjective.exists, extend_preserves_inl_inl, extend_preserves_inr, extend_preserves_inl_inr, funext_iff, extend_injective_iff_circuit_complexity_encoding_2,
    equiv_via_e6.injective.eq_iff]
lemma extend_unique_on_complement {y : I' × ((Bool ⊕ T') ⊕ U) → F} (h : ∀ p, (¬ ∃ a, product_embedding equiv_via_e6 eT a = p) → y p = 0) :
    y = extend_along_embedding_masking_complexity_framework equiv_via_e6 eT fun p => y (product_embedding equiv_via_e6 eT p) := funext fun p => by
  by_cases q : ∃ a, product_embedding equiv_via_e6 eT a = p
  · obtain ⟨a, rfl⟩ := q; rw [extend_agrees_on_image_masking_complexity_framework]
  · rw [h p q, extend_along_embedding_masking_complexity_framework, Function.extend_apply' _ _ _ q]; rfl
end

variable {J coproduct_type R L S T : Type} [Fintype J] [Fintype coproduct_type] [Fintype R] [Fintype L] [Fintype S] [Fintype T]
  {k t n w s D i : ℕ} {p : parameter_tuple_circuit_complexity_encoding} {γ : ℝ}

structure complex_structure_circuit_complexity_encoding (coproduct_type R S T : Type) (k t n w : ℕ) where
  e₁ : Bool × Fin k ↪ Fin (t + 1)
  e₂ : Fin 3 × Fin k ↪ Fin w
  e₃ : Bool ⊕ R ↪ Fin w
  e₄ : coproduct_type ↪ Fin t
  e₅ : Fin n ↪ Fin t
  e₆ : subexponential_growth (Bool ⊕ R) ≃ (Bool × Bool) ⊕ S
  e₇ : mu_bound_def (Bool ⊕ R) (t + 1) ↪ T
  flag : ∀ s b, e₆ (.inr (s, some (.inl b))) = .inl (s, b)

variable (E : complex_structure_circuit_complexity_encoding coproduct_type R S T k t n w) (g : ℕ → Equiv.Perm J) (M : ℕ)
  (A : Bool → (indexed_product_type (Bool ⊕ R) w ⊕ Bool × L → F) → main_structure_valuation_derivation_bounds_2)

def complex_structure_circuit_complexity_encoding.equiv_via_e6 (J : Type) : J × subexponential_growth (Bool ⊕ R) ≃ J × ((Bool × Bool) ⊕ S) := (Equiv.refl J).prodCongr E.e₆
def complex_structure_circuit_complexity_encoding.combined_construction (c : J × (Bool ⊕ coproduct_type) → F) (z : J × L → F) (y : (J × subexponential_growth (Bool ⊕ R)) × nested_bool_fin_sum_type (Bool ⊕ R) (t + 1) w → F) : main_structure_valuation_derivation_bounds_2 :=
  multivariate_eval E.e₁ E.e₂ E.e₃ A (case_analysis_map g M E.e₄ E.e₅ c (fin_n_vector g M c n)) (fun p => safe_pair_index g M c (fun y => z (y, p.2.2)) p.2.1 p.1) y
def complex_structure_circuit_complexity_encoding.full_reduction_construction (z : (J × (Bool ⊕ coproduct_type) ⊕ J × L) ⊕ (J × ((Bool × Bool) ⊕ S)) × ((Bool ⊕ T) ⊕ Fin w) → F) : main_structure_valuation_derivation_bounds_2 :=
  ite_one_zero (∀ p, (¬ ∃ a, product_embedding (E.equiv_via_e6 J) E.e₇ a = p) → z (.inr p) = 0) *
    E.combined_construction g M A (fun p => z (.inl (.inl p))) (fun p => z (.inl (.inr p))) fun p => z (.inr (product_embedding (E.equiv_via_e6 J) E.e₇ p))

variable {A}
lemma card_bound_for_encoded_function (hA : ∀ b, expressible_by_small_circuit s (A b)) (hk : card J ≤ 2 ^ k) (hn : card J < 2 ^ n) :
    expressible_by_small_circuit (card J * (card (((Bool × Bool) ⊕ S) × ((Bool ⊕ T) ⊕ Fin w)) + 50 * 2 ^ complexity_bound_masking_complexity_framework M * (n + card (delta_integrality_condition (t + 1) L) + 1) +
      1000 * (s + card (subexponential_growth (Bool ⊕ R) × nested_bool_fin_sum_type (Bool ⊕ R) (t + 1) w) + card (algebraic_extension_properties (Bool ⊕ R) k w L) + 1)))
      (E.full_reduction_construction g M A) := by
  rcases isEmpty_or_nonempty J with left_kernel_of_one_minus_eps | left_kernel_of_one_minus_eps
  · exact measurable_congr_circuit_complexity_encoding constant_one_is_low_complexity fun z => by simp [complex_structure_circuit_complexity_encoding.full_reduction_construction, complex_structure_circuit_complexity_encoding.combined_construction, multivariate_eval]
  let ι := (J × (Bool ⊕ coproduct_type) ⊕ J × L) ⊕ (J × ((Bool × Bool) ⊕ S)) × ((Bool ⊕ T) ⊕ Fin w)
  have nodes := measurable_finprod fun j : J => measurable_precompose (κ := ι ⊕ J × delta_integrality_condition (t + 1) L)
    (bounded_degree_triple_composition E.e₁ E.e₂ E.e₃ A hA ((Fintype.equivFin J j).2.trans_le hk))
    (Sum.elim (fun i => .inr (j, i)) fun p => .inl (.inr (product_embedding (E.equiv_via_e6 J) E.e₇ ((j, p.1), p.2))))
  have color_weight_function := encoding_pair_comparison g M E.e₄ E.e₅ (ι := ι) (fun p => .inl (.inl p)) (fun p => .inl (.inr p)) hn nodes
  have zero := measurable_forall fun p => measurable_ternary_op (ι := ι) (.block_to_move (.inr p)) (.block_to_move (.inr p)) (.block_to_move (.inr p)) fun a _ _ =>
    (¬ ∃ a, product_embedding (E.equiv_via_e6 J) E.e₇ a = p) → a = 0
  refine degree_monotone_circuit_complexity_encoding (measurable_congr_circuit_complexity_encoding (zero.mul color_weight_function) fun z => congrArg (_ * ·) (prod_congr rfl fun j _ => congrArg _ ?_))
    (le_of_eq ?_)
  · ext ((i | i) | i) <;> rfl
  · simp only [Fintype.card_prod J, Fintype.card_prod (J × _), Fintype.card_prod (_ ⊕ S)]; ring

lemma encoded_function_degree_bound (hA : ∀ b y, support_in_range i (i + 1) (A b y) ∧ norm_from_origin D (A b y) ≤ 2 ^ (2 * s)) (z) :
    support_in_range i (i + 1) (E.full_reduction_construction g M A z) ∧ norm_from_origin D (E.full_reduction_construction g M A z) ≤ 2 ^ (card J * (card (algebraic_extension_properties (Bool ⊕ R) k w L) + 4 * s)) :=
  ⟨(is_sign_type_value.ite_one_zero _).poly_range_in_domain.mul (.finset_prod_x fun _ _ => (recursive_step_bound _ _ _ A hA ..).1),
    norm_indicator_mul_le.trans (norm_product_bound_masking_complexity_framework fun _ => (recursive_step_bound _ _ _ A hA ..).2)⟩

lemma sum_reindexing_via (c z) (G : ((J × ((Bool × Bool) ⊕ S)) × ((Bool ⊕ T) ⊕ Fin w) → F) → main_structure_valuation_derivation_bounds_2) :
    ∑ y, G y * (E.full_reduction_construction g M A (Sum.elim (Sum.elim c z) y) * valuation_adic_condition y) =
      ∑ y, G (extend_along_embedding_masking_complexity_framework (E.equiv_via_e6 J) E.e₇ y) * (E.combined_construction g M A c z y * valuation_adic_condition y) := by
  simp only [complex_structure_circuit_complexity_encoding.full_reduction_construction, Sum.elim_inl, Sum.elim_inr, mul_assoc, mul_left_comm (G _) (ite_one_zero _), sum_reindex_via_embedding]
  exact sum_congr rfl fun y _ => by
    change G (extend_along_embedding_masking_complexity_framework _ _ y) * (E.combined_construction g M A c z (fun p => extend_along_embedding_masking_complexity_framework _ _ y _) * valuation_adic_condition (extend_along_embedding_masking_complexity_framework _ _ y)) = _
    simp only [extend_agrees_on_image_masking_complexity_framework, extend_preserves_support_function]

lemma nonzero_factor_surjective_preimage {c z y} (h : E.full_reduction_construction g M A (Sum.elim (Sum.elim c z) y) * valuation_adic_condition y ≠ 0) :
    ∃ y₀, y = extend_along_embedding_masking_complexity_framework (E.equiv_via_e6 J) E.e₇ y₀ ∧ E.combined_construction g M A c z y₀ * valuation_adic_condition y₀ ≠ 0 := by
  rw [complex_structure_circuit_complexity_encoding.full_reduction_construction, mul_assoc] at h
  have e := extend_unique_on_complement (y := y) _ _ (prop_to_field_indicator_nonzero_implies_true (left_ne_zero_of_mul h))
  refine ⟨_, e, ?_⟩
  rw [← extend_preserves_support_function (E.equiv_via_e6 J) E.e₇, ← e]
  exact right_ne_zero_of_mul h

lemma inl_inl_false_case (y : (J × subexponential_growth (Bool ⊕ R)) × nested_bool_fin_sum_type (Bool ⊕ R) (t + 1) w → F) (j s b r) :
    extend_along_embedding_masking_complexity_framework (E.equiv_via_e6 J) E.e₇ y ((j, .inl (s, b)), .inl (.inl r)) = y ((j, .inr (s, some (.inl b))), .inl (.inl r)) := by
  rw [← E.flag]; exact extend_preserves_inl_inl (E.equiv_via_e6 J) E.e₇ y (j, _) r

def count_both_true_false (y : (J × ((Bool × Bool) ⊕ S)) × ((Bool ⊕ T) ⊕ Fin w) → F) (b : Bool) : ℕ :=
  #{p : J × Bool | y ((p.1, .inl (p.2, b)), .inl (.inl true)) = 1 ∧ y ((p.1, .inl (p.2, b)), .inl (.inl false)) = 1}
lemma commutes_with_reindexing (y : (J × subexponential_growth (Bool ⊕ R)) × nested_bool_fin_sum_type (Bool ⊕ R) (t + 1) w → F) : count_both_true_false (extend_along_embedding_masking_complexity_framework (E.equiv_via_e6 J) E.e₇ y) = encard_cover_bound y := by
  funext b; simp only [count_both_true_false, encard_cover_bound, inl_inl_false_case]

variable (hk : card J ≤ 2 ^ k) (hn : card J < 2 ^ n) (h : masking_structure D i p γ A) {c : J × (Bool ⊕ coproduct_type) → F} {μ : J → J}
  (hμ : involution_pairing_structure c μ)
include hk hn h hμ

theorem main_combinatorial_existence_masking_complexity_framework : subexponential_growth_ultrafilter_limit_independence D i p (2 * card J) (card J * card L)
    (fun z : J × L → F => ite_one_zero (∀ a b, compatible_pair_circuit_complexity_encoding (fun j k => c (j, k)) a b → ∀ k, z (a, k) = z (b, k)))
    (fun z y => E.full_reduction_construction g M A (Sum.elim (Sum.elim c z) y) * valuation_adic_condition y) fun _ y => count_both_true_false y := by
  obtain ⟨π, h1, h2⟩ := hμ.bounded_equiv (g := g) (D := M) E.e₄ E.e₅ hn
  refine (precompose_masking_complexity_framework (main_theorem_masking_complexity_framework_2 E.e₁ E.e₂ E.e₃ hk h h1) fun (z : J × L → F) p =>
    safe_pair_index g M c (fun y => z (y, p.2.2)) p.2.1 p.1).congr (fun z => prop_to_field_indicator_iff ?_) fun z m => ?_
  · exact ⟨fun H y k => (h2 fun y => z (y, k)).1 (fun a b m => H a b m k) y,
      fun H a b m k => (h2 fun y => z (y, k)).2 (fun y => H y k) a b m⟩
  · simp only [sum_reindexing_via, commutes_with_reindexing, complex_structure_circuit_complexity_encoding.combined_construction]

theorem weight_bound_by_count_masking_complexity_framework_3 (z y) (H : E.full_reduction_construction g M A (Sum.elim (Sum.elim c z) y) * valuation_adic_condition y ≠ 0) (b) :
    wt (fun r : J × Bool => y ((r.1, .inl (r.2, b)), .inl (.inl true))) ≤ 2 * count_both_true_false y b := by
  obtain ⟨π, h1, -⟩ := hμ.bounded_equiv (g := g) (D := M) E.e₄ E.e₅ hn
  obtain ⟨y, rfl, H'⟩ := nonzero_factor_surjective_preimage E g M H
  simp only [commutes_with_reindexing, inl_inl_false_case]
  exact weight_bound_by_count_masking_complexity_framework_2 E.e₁ E.e₂ E.e₃ hk h.mask h1 H' b

theorem existence_of_constant_rho : ∃ ρ : J × Bool × Bool → F, ∀ z y, E.full_reduction_construction g M A (Sum.elim (Sum.elim c z) y) * valuation_adic_condition y ≠ 0 →
    ∀ r : J × Bool × Bool, y ((r.1, .inl r.2), .inl (.inl false)) = ρ r := by
  obtain ⟨π, h1, -⟩ := hμ.bounded_equiv (g := g) (D := M) E.e₄ E.e₅ hn
  obtain ⟨ρ, hρ⟩ := existence_of_rho_masking_complexity_framework E.e₁ E.e₂ E.e₃ hk h.mask h1
  refine ⟨fun r => ρ r.1 r.2.1, fun z y H r => ?_⟩
  obtain ⟨y, rfl, H'⟩ := nonzero_factor_surjective_preimage E g M H
  exact (inl_inl_false_case E y r.1 r.2.1 r.2.2 _).trans (hρ _ _ H' ..)

theorem lower_bound_on_sum_expression (h_gamma_nonneg : 0 ≤ γ) (α : J × ((Bool × Bool) ⊕ S) → F) :
    main_sieve_estimate (fun r : J × L => decide (c (r.1, .inl false) = 1))
      (wt (case_analysis_map g M E.e₄ E.e₅ c (fin_n_vector g M c n) · none) * (card L + 3 * w) - wt α * w / 4 +
        γ * wt fun r : J × Bool × Bool => α (r.1, .inl r.2))
      fun z => ∑ y, ite_one_zero (∀ j, y (j, .inl (.inl true)) = α j) * (E.full_reduction_construction g M A (Sum.elim (Sum.elim c z) y) * valuation_adic_condition y) := by
  obtain ⟨π, h1, -⟩ := hμ.bounded_equiv (g := g) (D := M) E.e₄ E.e₅ hn
  refine (((main_representation_bound E.e₁ E.e₂ E.e₃ hk h_gamma_nonneg h h1 fun j => α (E.equiv_via_e6 J j)).sub_2 (fun (z : J × L → F) p =>
    safe_pair_index g M c (fun y => z (y, p.2.2)) p.2.1 p.1) ?_).mono (le_of_eq ?_)).congr fun z => ?_
  · rintro ⟨y, _ | _, i⟩ x x' e
    · simp only [recursive_step_false_simplified]
      split_ifs with t
      exacts [e _ (by simp [(inverse_map_yields_false t).2]), rfl]
    · simp only [recursive_step_true_simplified]
      split_ifs with t
      exacts [e _ (by simp [t.2, case_map_none_iff, t]), rfl]
  · have e1 : wt (fun j => α (E.equiv_via_e6 J j)) = wt α := card_equiv (E.equiv_via_e6 J) (by simp)
    rw [e1]
    simp [complex_structure_circuit_complexity_encoding.equiv_via_e6, E.flag]
  · simp only [sum_reindexing_via, (E.equiv_via_e6 J).surjective.forall, extend_preserves_inl_inl, complex_structure_circuit_complexity_encoding.combined_construction]

end
end entropy_decomposition_determinant.circuit_complexity_encoding.transcendence_height_bounds
