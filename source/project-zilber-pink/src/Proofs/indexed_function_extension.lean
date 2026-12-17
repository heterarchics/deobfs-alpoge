module

public import Proofs.masking_complexity_bound
public import Proofs.constraint_score_bounds

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.transcendence_height_bounds
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord approx_norm inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]

section
variable {I I' T T' U : Type} (equiv_prod_congr_e6 : I ≃ I') (eT : T ↪ T')
def product_embedding : I × ((Bool ⊕ T) ⊕ U) ↪ I' × ((Bool ⊕ T') ⊕ U) :=
  equiv_prod_congr_e6.toEmbedding.prodMap (((Function.Embedding.refl Bool).sumMap eT).sumMap (.refl U))
def extend_indexed_function (y : I × ((Bool ⊕ T) ⊕ U) → F) : I' × ((Bool ⊕ T') ⊕ U) → F :=
  Function.extend (product_embedding equiv_prod_congr_e6 eT) y 0
lemma extend_agrees_on_original (y : I × ((Bool ⊕ T) ⊕ U) → F) (p) : extend_indexed_function equiv_prod_congr_e6 eT y (product_embedding equiv_prod_congr_e6 eT p) = y p := by
  exact (product_embedding equiv_prod_congr_e6 eT).injective.extend_apply y 0 p
lemma extend_agrees_on_bool_component (y : I × ((Bool ⊕ T) ⊕ U) → F) (i b) :
    extend_indexed_function equiv_prod_congr_e6 eT y (equiv_prod_congr_e6 i, .inl (.inl b)) = y (i, .inl (.inl b)) := by
  exact extend_agrees_on_original equiv_prod_congr_e6 eT y (i, .inl (.inl b))
lemma extend_eq_on_inr_u (y : I × ((Bool ⊕ T) ⊕ U) → F) (i u) :
    extend_indexed_function equiv_prod_congr_e6 eT y (equiv_prod_congr_e6 i, .inr u) = y (i, .inr u) := by
  exact extend_agrees_on_original equiv_prod_congr_e6 eT y (i, .inr u)
lemma extend_eq_on_inl_inr_t (y : I × ((Bool ⊕ T) ⊕ U) → F) (i t) :
    extend_indexed_function equiv_prod_congr_e6 eT y (equiv_prod_congr_e6 i, .inl (.inr t)) =
      Function.extend eT (fun t => y (i, .inl (.inr t))) 0 t := by
  by_cases ht : ∃ a, eT a = t
  · obtain ⟨a, rfl⟩ := ht
    exact (extend_agrees_on_original equiv_prod_congr_e6 eT y (i, .inl (.inr a))).trans
      (eT.injective.extend_apply (fun t => y (i, .inl (.inr t))) 0 a).symm
  rw [extend_indexed_function, Function.extend_apply', Function.extend_apply' _ _ _ ht]
  · rfl
  rintro ⟨⟨i', (b | a) | u⟩, h⟩ <;> simp_all [product_embedding]
lemma extend_preserves_weight (y : I × ((Bool ⊕ T) ⊕ U) → F) : e7_structure (extend_indexed_function equiv_prod_congr_e6 eT y) = e7_structure y := by
  rw [indicator_eq_sum, indicator_eq_sum]
  refine prop_to_field_indicator_iff ?_
  simp only [pair_collision_property, equiv_prod_congr_e6.surjective.forall, equiv_prod_congr_e6.surjective.exists, extend_agrees_on_bool_component, extend_eq_on_inr_u, extend_eq_on_inl_inr_t,
    equiv_prod_congr_e6.injective.eq_iff, (Function.extend_injective eT.injective 0).eq_iff]
lemma extend_surj_inverse {y : I' × ((Bool ⊕ T') ⊕ U) → F}
    (h : ∀ p, (¬ ∃ a, product_embedding equiv_prod_congr_e6 eT a = p) → y p = 0) :
    y = extend_indexed_function equiv_prod_congr_e6 eT fun p => y (product_embedding equiv_prod_congr_e6 eT p) := by
  funext p
  by_cases hp : ∃ a, product_embedding equiv_prod_congr_e6 eT a = p
  · obtain ⟨a, rfl⟩ := hp
    rw [extend_agrees_on_original]
  rw [h p hp, extend_indexed_function, Function.extend_apply' _ _ _ hp]
  rfl
end

variable {J hensel_lift_structure R L S T : Type} [Fintype J] [Fintype hensel_lift_structure] [Fintype R] [Fintype L] [Fintype S]
  [Fintype T]
  {k t n w s D i : ℕ} {p : parameter_tuple_circuit_complexity_encoding} {γ : ℝ}

structure complex_structure_circuit_complexity_encoding (hensel_lift_structure R S T : Type) (k t n w : ℕ) where
  e₁ : Bool × Fin k ↪ Fin (t + 1)
  e₂ : Fin 3 × Fin k ↪ Fin w
  e₃ : Bool ⊕ R ↪ Fin w
  e₄ : hensel_lift_structure ↪ Fin t
  e₅ : Fin n ↪ Fin t
  e₆ : bounded_by_s_class (Bool ⊕ R) ≃ (Bool × Bool) ⊕ S
  e₇ : structure_main_conditions (Bool ⊕ R) (t + 1) ↪ T
  flag : ∀ s b, e₆ (.inr (s, some (.inl b))) = .inl (s, b)

variable (E : complex_structure_circuit_complexity_encoding hensel_lift_structure R S T k t n w) (g : ℕ → Equiv.Perm J) (M : ℕ)
  (A : Bool → (indexed_product_type (Bool ⊕ R) w ⊕ Bool × L → F) → p_adic_condition)

def complex_structure_circuit_complexity_encoding.equiv_prod_congr_e6 (J : Type) : J × bounded_by_s_class (Bool ⊕ R) ≃ J × ((Bool × Bool) ⊕ S) :=
  (Equiv.refl J).prodCongr E.e₆
def complex_structure_circuit_complexity_encoding.index_type_constructor (c : J × (Bool ⊕ hensel_lift_structure) → F) (z : J × L → F)
    (y : (J × bounded_by_s_class (Bool ⊕ R)) × height_bound_sum_elim (Bool ⊕ R) (t + 1) w → F) : p_adic_condition :=
  multivariate_eval E.e₁ E.e₂ E.e₃ A (unit_conjugate g M E.e₄ E.e₅ c (fin_n_vector g M c n))
    (fun p => closure_implies_universe_membership g M c (fun y => z (y, p.2.2)) p.2.1 p.1) y
def complex_structure_circuit_complexity_encoding.good_point_structure_analytic_rigidity_jet_transfer (z : (J × (Bool ⊕ hensel_lift_structure) ⊕ J × L) ⊕ (J × ((Bool × Bool) ⊕ S)) × ((Bool ⊕ T) ⊕ Fin w) → F) :
    p_adic_condition :=
  lift_equiv (∀ p, (¬ ∃ a, product_embedding (E.equiv_prod_congr_e6 J) E.e₇ a = p) → z (.inr p) = 0) *
    E.index_type_constructor g M A (fun p => z (.inl (.inl p))) (fun p => z (.inl (.inr p)))
      fun p => z (.inr (product_embedding (E.equiv_prod_congr_e6 J) E.e₇ p))

variable {A}
lemma weight_bound_main_construction (hA : ∀ b, expressible_by_small_circuit s (A b)) (hk : card J ≤ 2 ^ k) (hn : card J < 2 ^ n) :
    expressible_by_small_circuit (card J * (card (((Bool × Bool) ⊕ S) × ((Bool ⊕ T) ⊕ Fin w)) +
      50 * 2 ^ complexity_bound_masking_complexity_framework M * (n + card (auxiliary_structure_hypotheses_transcendence_flatness_framework (t + 1) L) + 1) +
      1000 * (s + card (bounded_by_s_class (Bool ⊕ R) × height_bound_sum_elim (Bool ⊕ R) (t + 1) w) + card (algebraic_extension_properties (Bool ⊕ R) k w L) +
        1)))
      (E.good_point_structure_analytic_rigidity_jet_transfer g M A) := by
  rcases isEmpty_or_nonempty J with left_kernel_of_one_minus_eps | left_kernel_of_one_minus_eps
  · exact measurable_congr_circuit_complexity_encoding constant_one_complexity fun z => by simp [complex_structure_circuit_complexity_encoding.good_point_structure_analytic_rigidity_jet_transfer, complex_structure_circuit_complexity_encoding.index_type_constructor, multivariate_eval, lift_equiv]
  exact (combined_encoding_bound g M E.e₄ E.e₅ (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inr) hn ((universal_quantifier_measure_bound fun q =>
    measurable_ternary_op (.projection_2 (Sum.inl (Sum.inr q))) (.const 0) (.const 0) fun a _ _ =>
      (¬ ∃ a', product_embedding (E.equiv_prod_congr_e6 J) E.e₇ a' = q) → a = 0).mul (product_measure_bound fun j =>
    (complexity_of_parametrized_family E.e₁ E.e₂ E.e₃ A hA ((Fintype.equivFin J j).isLt.trans_le hk)).comp
      (g := fun x =>
      Sum.elim (fun q => x (Sum.inr (j, q)))
        fun q => x (Sum.inl (Sum.inr (product_embedding (E.equiv_prod_congr_e6 J) E.e₇ ((j, q.1), q.2)))))
      fun i => by cases i <;> exact .projection_2 _))).mono
    (le_of_eq (by simp only [Fintype.card_prod]; ring)) fun x => rfl

lemma degree_and_weight_bound (hA : ∀ b y, central_idempotent_structure i (i + 1) (A b y) ∧ p_adic_norm_formula D (A b y) ≤ 2 ^ (2 * s)) (z) :
    central_idempotent_structure i (i + 1) (E.good_point_structure_analytic_rigidity_jet_transfer g M A z) ∧
      p_adic_norm_formula D (E.good_point_structure_analytic_rigidity_jet_transfer g M A z) ≤ 2 ^ (card J * (card (algebraic_extension_properties (Bool ⊕ R) k w L) + 4 * s)) := by
  refine ⟨(is_sign_type_value.lift_equiv _).term_soudpy.mul (central_idempotent_structure.height_prod_le fun j _ => (degree_and_bound_of_parametrized_family E.e₁ E.e₂ E.e₃ A hA _ _).1),
    indicator_mul_commute.trans ?_⟩
  exact product_size_bound fun j => (degree_and_bound_of_parametrized_family E.e₁ E.e₂ E.e₃ A hA _ _).2

lemma sum_reindexing_equiv (c z) (G : ((J × ((Bool × Bool) ⊕ S)) × ((Bool ⊕ T) ⊕ Fin w) → F) → p_adic_condition) :
    ∑ y, G y * (E.good_point_structure_analytic_rigidity_jet_transfer g M A (Sum.elim (Sum.elim c z) y) * e7_structure y) =
      ∑ y, G (extend_indexed_function (E.equiv_prod_congr_e6 J) E.e₇ y) * (E.index_type_constructor g M A c z y * e7_structure y) := by
  simp only [complex_structure_circuit_complexity_encoding.good_point_structure_analytic_rigidity_jet_transfer, Sum.elim_inl, Sum.elim_inr, mul_assoc, mul_left_comm (G _)]
  rw [sum_extend_embedding_reindex]
  simp only [← extend_indexed_function.eq_1, extend_agrees_on_original, extend_preserves_weight]

lemma nonzero_factorization_masking_complexity_framework {c z y} (h : E.good_point_structure_analytic_rigidity_jet_transfer g M A (Sum.elim (Sum.elim c z) y) * e7_structure y ≠ 0) :
    ∃ y₀, y = extend_indexed_function (E.equiv_prod_congr_e6 J) E.e₇ y₀ ∧ E.index_type_constructor g M A c z y₀ * e7_structure y₀ ≠ 0 := by
  simp only [complex_structure_circuit_complexity_encoding.good_point_structure_analytic_rigidity_jet_transfer, Sum.elim_inl, Sum.elim_inr, mul_assoc] at h
  have hy := extend_surj_inverse (E.equiv_prod_congr_e6 J) E.e₇ (prop_to_field_indicator_nonzero_implies_true (left_ne_zero_of_mul h))
  refine ⟨_, hy, ?_⟩
  rw [← extend_preserves_weight (E.equiv_prod_congr_e6 J) E.e₇, ← hy]
  exact right_ne_zero_of_mul h

lemma equiv_eval_inl_inl_r (y : (J × bounded_by_s_class (Bool ⊕ R)) × height_bound_sum_elim (Bool ⊕ R) (t + 1) w → F) (j s b r) :
    extend_indexed_function (E.equiv_prod_congr_e6 J) E.e₇ y ((j, .inl (s, b)), .inl (.inl r)) =
      y ((j, .inr (s, some (.inl b))), .inl (.inl r)) := by
  rw [← E.flag s b]
  exact extend_agrees_on_bool_component (E.equiv_prod_congr_e6 J) E.e₇ y (j, .inr (s, some (.inl b))) r

def count_common_support_bool (y : (J × ((Bool × Bool) ⊕ S)) × ((Bool ⊕ T) ⊕ Fin w) → F) (b : Bool) : ℕ :=
  #{p : J × Bool | y ((p.1, .inl (p.2, b)), .inl (.inl true)) = 1 ∧
    y ((p.1, .inl (p.2, b)), .inl (.inl false)) = 1}
lemma count_common_support_equiv (y : (J × bounded_by_s_class (Bool ⊕ R)) × height_bound_sum_elim (Bool ⊕ R) (t + 1) w → F) :
    count_common_support_bool (extend_indexed_function (E.equiv_prod_congr_e6 J) E.e₇ y) = finsupp_of_tuple y := by
  funext b
  simp only [count_common_support_bool, finsupp_of_tuple, equiv_eval_inl_inl_r]

variable (hk : card J ≤ 2 ^ k) (hn : card J < 2 ^ n) (h : masking_structure D i p γ A) {c : J × (Bool ⊕ hensel_lift_structure) → F}
  {μ : J → J}
  (hμ : involution_pairing_structure c μ)
include hk hn h hμ

theorem main_theorem_masking_complexity_framework_3 : subexponential_growth_ultrafilter_limit_independence D i p (2 * card J) (card J * card L)
    (fun z : J × L → F =>
      lift_equiv (∀ a b, compatible_pair_circuit_complexity_encoding (fun j k => c (j, k)) a b → ∀ k, z (a, k) = z (b, k)))
    (fun z y => E.good_point_structure_analytic_rigidity_jet_transfer g M A (Sum.elim (Sum.elim c z) y) * e7_structure y) fun _ y => count_common_support_bool y := by
  obtain ⟨π, hc, boolean_component_weight⟩ := hμ.perm_2 (g := g) (D := M) E.e₄ E.e₅ hn
  refine (precompose_box_counting_inequalities (main_structural_existence E.e₁ E.e₂ E.e₃ hk h hc)
    fun z q => closure_implies_universe_membership g M c (fun y => z (y, q.2.2)) q.2.1 q.1).congr (fun z => prop_to_field_indicator_iff
      ⟨fun H y l => (boolean_component_weight _).1 (fun a b m => H a b m l) y,
        fun H a b m l => (boolean_component_weight _).2 (fun y => H y l) a b m⟩)
    fun z k => (sum_reindexing_equiv E g M c z _).trans ?_
  simp only [count_common_support_equiv, complex_structure_circuit_complexity_encoding.index_type_constructor]

theorem weight_of_true_slice_bound (z y) (H : E.good_point_structure_analytic_rigidity_jet_transfer g M A (Sum.elim (Sum.elim c z) y) * e7_structure y ≠ 0) (b) :
    wt (fun r : J × Bool => y ((r.1, .inl (r.2, b)), .inl (.inl true))) ≤ 2 * count_common_support_bool y b := by
  obtain ⟨π, hc, -⟩ := hμ.perm_2 (g := g) (D := M) E.e₄ E.e₅ hn
  obtain ⟨y₀, rfl, H₀⟩ := nonzero_factorization_masking_complexity_framework E g M H
  rw [count_common_support_equiv]
  simp only [equiv_eval_inl_inl_r]
  exact weight_bound_masking_complexity_framework E.e₁ E.e₂ E.e₃ hk h.mask hc H₀ b

theorem exists_constant_rho_under_nonzero_condition : ∃ ρ : J × Bool × Bool → F, ∀ z y,
    E.good_point_structure_analytic_rigidity_jet_transfer g M A (Sum.elim (Sum.elim c z) y) * e7_structure y ≠ 0 →
    ∀ r : J × Bool × Bool, y ((r.1, .inl r.2), .inl (.inl false)) = ρ r := by
  obtain ⟨π, hc, -⟩ := hμ.perm_2 (g := g) (D := M) E.e₄ E.e₅ hn
  obtain ⟨ρ, hρ⟩ := existence_of_rho_function E.e₁ E.e₂ E.e₃ hk h.mask hc
  refine ⟨fun r => ρ r.1 r.2.1, fun z y H r => ?_⟩
  obtain ⟨y₀, rfl, H₀⟩ := nonzero_factorization_masking_complexity_framework E g M H
  obtain ⟨j, s, b⟩ := r
  rw [equiv_eval_inl_inl_r]
  exact hρ _ _ H₀ _ _ _

theorem weighted_sum_bound_with_cardinality (h_gamma_nonneg : 0 ≤ γ) (α : J × ((Bool × Bool) ⊕ S) → F) :
    involutive_structure (fun r : J × L => decide (c (r.1, .inl false) = 1))
      (wt (unit_conjugate g M E.e₄ E.e₅ c (fin_n_vector g M c n) · none) * (card L + 3 * w) - wt α * w / 4 +
        γ * wt fun r : J × Bool × Bool => α (r.1, .inl r.2))
      fun z => ∑ y, lift_equiv (∀ j, y (j, .inl (.inl true)) = α j) *
        (E.good_point_structure_analytic_rigidity_jet_transfer g M A (Sum.elim (Sum.elim c z) y) * e7_structure y) := by
  obtain ⟨π, hc, -⟩ := hμ.perm_2 (g := g) (D := M) E.e₄ E.e₅ hn
  have e1 : wt (α ∘ E.equiv_prod_congr_e6 J) = wt α := Finset.card_equiv (E.equiv_prod_congr_e6 J) (by simp)
  refine (((main_weighted_sum_bound E.e₁ E.e₂ E.e₃ hk h_gamma_nonneg h hc (α ∘ E.equiv_prod_congr_e6 J)).sub_2
    (fun z q => closure_implies_universe_membership g M c (fun y => z (y, q.2.2)) q.2.1 q.1) ?_).congr
    fun z => (sum_reindexing_equiv E g M c z _).trans ?_).mono (by rw [e1]; simp [complex_structure_circuit_complexity_encoding.equiv_prod_congr_e6, E.flag])
  · rintro ⟨j, _ | _, l⟩ x y H
    · simp only [false_branch_evaluation]; split_ifs with hs; exacts [H _ (by simp [(canonical_index_is_false hs).2]), rfl]
    simp only [true_branch_evaluation]; split_ifs with ht
    exacts [H _ (by simp [ht.2.2 rfl, (none_index_evaluation E.e₄ E.e₅ _ j).2 (.inl ht)]), rfl]
  simp only [(E.equiv_prod_congr_e6 J).surjective.forall, extend_agrees_on_bool_component, Function.comp_apply, complex_structure_circuit_complexity_encoding.index_type_constructor]

end
end entropy_decomposition_determinant.circuit_complexity_encoding.transcendence_height_bounds
