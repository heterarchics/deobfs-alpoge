import Proofs.valuation_main_theorems
import Proofs.valuation_extension_2
import Proofs.valuation_order_reduction

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Loc

open Module reduced_basis_valuation Val
open scoped NNReal Classical

structure hypotheses : Prop where
  extended_scheme_structure_instance : main_prop_structure
  loc : skeleton_structure
  laurent : modular_action_structure.element_representation_property
  gauge : lattice_reduction_dimension_formula.subadditive_monotone_functional
  valuation_separation_bound : valuation_chart_existence.valuation_separation_and_bound_property
  valuation_chart : valuation_chart_existence.valuation_chart_existence_2
  reindex_sum_type : valuation_chart_existence.finite_set_chart_nonempty
  chart_splitting_prop : valuation_chart_existence.chart_splitting_property
  valuation_tower_property : valuation_chart_existence.tower_and_base_valuation_property
  valuation_chart_prop : valuation_chart_existence.valuation_property_valuation_chart_existence_2
  valuation_extension_map : valuation_chart_existence.valuation_property_valuation_chart_existence_3
  drop : valuation_chart_existence.drop_bound_by_cardinality
  rings : main_theorems_and_valuation_conditions.valuation_subring_bundle
  one : main_theorems_and_valuation_conditions.m_condition_admissibility
  deg : main_theorems_and_valuation_conditions.m_condition_degree_expansion
  mul : main_theorems_and_valuation_conditions.m_condition_algebraic_closure
  m_condition_existence_2 : main_theorems_and_valuation_conditions.m_condition_existence
  approximation_existence_with_valuation_bound : main_theorems_and_valuation_conditions.m_condition_finite_pole_approximation
  val : Val.entropy_admissibility

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (X : Frame Ω F) (b : Valuation Ω ℝ≥0)

def bounded_degree_set (n : ℕ) : Set F := {q | q ∈ X.R n 0 ∧ frame_sup_norm_reduced_basis_valuation X n b q ≤ 1}

def derivative_span_set : Set F := {φ | ∃ a ∈ bounded_degree_set X b 7, ∃ a' ∈ bounded_degree_set X b 7, φ = a * X.D a' - a' * X.D a}

def cross_product_finset (A B : Set F) : Set F := {φ | ∃ a ∈ A, ∃ a' ∈ B, φ = a * a'}

variable {S : galois_frame_structure L} (M : reduction_problem_data Ω F S)

def par_span_condition (β : S.dependent_pair_type) (a : F) : Prop := ∃ a₁ ∈ M.computable_with_exp_bound β, ∃ a₂ ∈ M.computable_with_exp_bound β, a = M.par β * a₁ + M.par (S.H_dominates_image β) * a₂

def construct_germ (n : ℕ) (β : S.dependent_pair_type) (q : F) : S.K β.1 := M.red β.1 (q * M.gen X β ^ n)

def adelic_transcendence_setup (β : S.dependent_pair_type) (y : S.K β.1) : Prop := y ≠ 0 ∧ β.2.to_fin_conversion y = if β ∈ S.count_in_N then 1 else 0

def single_map_equivalence_data (S : galois_frame_structure L) (E : Finset S.dependent_pair_type) : Prop := E ⊆ S.two_element_finset ∧ ∀ β ∈ S.two_element_finset, β ∈ E ↔ S.tail_span β ∉ E

structure derivation_on_polynomial_ring (T : Set S.ι) (l : ℝ) : Prop where
  h_small_set : S.small_set_condition T
  two : ∀ i ∈ T, S.val i = 2
  aeval_intertwining : S.degree_nonneg_condition
  alt : ∀ γ ∈ S.count_in_N, γ.1 ∉ T → (S.d γ.1 = 0 ↔ 0 < S.d (S.next T γ).1)
  one : ∀ γ ∈ S.count_in_N, ∀ γ' ∈ S.count_in_N, γ ≠ γ' → γ.1 = γ'.1 → γ.1 ∉ T → S.d γ.1 = 0 →
    ((S.H_dominates_image γ).1 ∈ T ↔ (S.H_dominates_image γ').1 ∉ T)
  len : ∀ γ ∈ S.two_element_finset, if (S.H_dominates_image γ).1 ∈ T then l < M.edge_length γ else M.edge_length γ = l

structure measure_small_structure (E : Finset S.dependent_pair_type) (μ : Ω) : Prop where
  degree_parity_cond : S.degree_parity_condition
  pair_to_index : single_map_equivalence_data S E
  small : μ ≠ 0 ∧ b μ < 1
  len : ∀ β ∈ E, M.edge_length (S.tail_span β) = neg_log (b μ) ∧ neg_log (b μ) < M.edge_length β

structure frame_branch_points_bound (E : Finset S.dependent_pair_type) (k : ℕ) (s t : F) : Prop where
  mem : s ∈ bounded_degree_set X b k ∧ t ∈ bounded_degree_set X b k ∧ s ≠ 0
  node : ∀ β ∈ S.count_in_N, par_span_condition M β (s * M.gen X β ^ k) ∧ par_span_condition M β (t * M.gen X β ^ k)
  long : ∀ β ∈ E, β.2.to_fin_conversion (construct_germ X M k β s) = 1 ∧ β.2.upper_tail_sup 2 (construct_germ X M k β t)
  short : ∀ β ∈ S.two_element_finset, β ∉ E → β.2.to_fin_conversion (construct_germ X M k β s) = 1 ∧ β.2.to_fin_conversion (construct_germ X M k β t) = 1
  smooth : ∀ β ∉ S.count_in_N, 0 < S.d β.1 → β.2.val (construct_germ X M k β s) ≠ 0 ∨ β.2.val (construct_germ X M k β t) ≠ 0

def valid_transition (β : S.dependent_pair_type) (k : ℕ) (s t a : F) : Prop :=
  ∃ u ∈ M.computable_with_exp_bound β, ∃ v ∈ M.computable_with_exp_bound β, a = s * M.gen X β ^ k * u + t * M.gen X β ^ k * v

omit [Algebra L Ω] in
theorem membership_characterization_localization_main_results (P : Finset S.dependent_pair_type) (η : F) :
    η ∈ special_element_set_scheme_height_bounds_3 X b M P ↔ η ∈ bounded_degree_set X b 2 ∧ ∀ β ∈ P, par_span_condition M β (η * M.gen X β ^ 2) :=
  ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩

section greedy_basis_inductive

variable {b} {A B : Set F}

theorem span_equals_integer_span (A : Set F) : bounded_hull (weight_function_sieve_bilinear_intersection_axioms b) A = Submodule.span b.integer A := by
  ext φ
  rw [SetLike.mem_coe, Submodule.mem_span_set']
  constructor
  · rintro ⟨n, c, q, h, rfl⟩
    exact ⟨n, fun i => ⟨c i, by exact_mod_cast (h i).2⟩, fun i => ⟨q i, (h i).1⟩, rfl⟩
  · rintro ⟨n, c, q, rfl⟩
    exact ⟨n, fun i => c i, fun i => q i, fun i => ⟨(q i).2, by exact_mod_cast (c i).2⟩, rfl⟩

theorem element_in_span_localization_main_results {a : F} (h : a ∈ A) : a ∈ bounded_hull (weight_function_sieve_bilinear_intersection_axioms b) A := by
  rw [span_equals_integer_span]; exact Submodule.subset_span h

theorem zero_in_span : (0 : F) ∈ bounded_hull (weight_function_sieve_bilinear_intersection_axioms b) A := by
  rw [span_equals_integer_span]; exact Submodule.zero_mem _

theorem construction_additive {a a' : F} (h : a ∈ bounded_hull (weight_function_sieve_bilinear_intersection_axioms b) A) (h' : a' ∈ bounded_hull (weight_function_sieve_bilinear_intersection_axioms b) A) : a + a' ∈ bounded_hull (weight_function_sieve_bilinear_intersection_axioms b) A := by
  rw [span_equals_integer_span] at *; exact Submodule.add_mem _ h h'

theorem negative_part_smul {a : F} {c : Ω} (hc : b c ≤ 1) (h : a ∈ bounded_hull (weight_function_sieve_bilinear_intersection_axioms b) A) : c • a ∈ bounded_hull (weight_function_sieve_bilinear_intersection_axioms b) A := by
  rw [span_equals_integer_span] at *; exact Submodule.smul_mem _ (⟨c, hc⟩ : b.integer) h

theorem weighted_sum_linearity {ι : Type} (s : Finset ι) (a : ι → F) (h : ∀ i ∈ s, a i ∈ bounded_hull (weight_function_sieve_bilinear_intersection_axioms b) A) :
    ∑ i ∈ s, a i ∈ bounded_hull (weight_function_sieve_bilinear_intersection_axioms b) A := by
  rw [span_equals_integer_span] at *; exact Submodule.sum_mem _ h

theorem span_induction_principle (p : F → Prop) (h0 : p 0) (hA : ∀ a ∈ A, p a) (bound_add_diophantine_approximation_bounds_7 : ∀ a a', p a → p a' → p (a + a'))
    (hs : ∀ (c : Ω) a, b c ≤ 1 → p a → p (c • a)) {a : F} (h : a ∈ bounded_hull (weight_function_sieve_bilinear_intersection_axioms b) A) : p a := by
  rw [span_equals_integer_span] at h
  induction h using Submodule.span_induction with
  | mem x hx => exact hA x hx
  | zero => exact h0
  | add x y _ _ hx hy => exact bound_add_diophantine_approximation_bounds_7 x y hx hy
  | smul c x _ hx => exact hs c x c.2 hx

theorem linear_map_preserves_span_localization_main_results (f : F →ₗ[Ω] F) (hf : ∀ a ∈ A, f a ∈ bounded_hull (weight_function_sieve_bilinear_intersection_axioms b) B) {a : F} (h : a ∈ bounded_hull (weight_function_sieve_bilinear_intersection_axioms b) A) :
    f a ∈ bounded_hull (weight_function_sieve_bilinear_intersection_axioms b) B :=
  span_induction_principle (fun a => f a ∈ bounded_hull (weight_function_sieve_bilinear_intersection_axioms b) B) (by simpa using zero_in_span) hf
    (fun _ _ h h' => by simpa using construction_additive h h') (fun _ _ hc h => by simpa using negative_part_smul hc h) h

theorem span_monotone_localization_main_results (hAB : A ⊆ bounded_hull (weight_function_sieve_bilinear_intersection_axioms b) B) : bounded_hull (weight_function_sieve_bilinear_intersection_axioms b) A ⊆ bounded_hull (weight_function_sieve_bilinear_intersection_axioms b) B := fun _ h => linear_map_preserves_span_localization_main_results .id hAB h

end greedy_basis_inductive

end bounded_height_framework.scheme_height_bounds.Loc
