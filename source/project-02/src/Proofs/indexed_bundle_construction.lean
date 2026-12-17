import Proofs.transcendence_hypotheses_bundle
import Proofs.height_bundle_limit

noncomputable section

namespace bounded_height_framework.algebraic_independence_bounding.indexed_bundle_construction

open Module reduced_basis_valuation IntermediateField special_subvariety_dynamical_conjectures scheme_height_bounds scheme_height_bounds.matrix_step_function_data_structure scheme_height_bounds.ultraproduct_transfer_framework
open scheme_height_bounds.matrix_step_function_data_structure.field_setup (auxiliary_structure_hensel_lift_main_2)
open scoped Classical

abbrev gl_index_type (S : hyperbolic_graph_data) (w : ℕ) : Type := Fin S.g × Fin (dim S.g w) × Fin S.M

abbrev block_index_type_indexed_bundle_construction (S : hyperbolic_graph_data) : Type := Fin S.g ⊕ gl_index_type S 2 ⊕ gl_index_type S S.n₀ ⊕ gl_index_type S S.n₀ ⊕ gl_index_type S S.n₁ ⊕
  gl_index_type S (2 * S.n₀ + S.n₁ - 1) ⊕ gl_index_type S (2 * S.n₀ + S.n₁ + 1) ⊕ (Fin S.g × Fin S.r × Fin (dim S.g 2))

abbrev configuration_type_transcendence_size_parameter_2 (S : hyperbolic_graph_data) : Type := block_index_type_indexed_bundle_construction S ⊕ Fin S.s ⊕ (Fin S.r × Fin S.s) ⊕ Fin S.M ⊕ Fin S.M' ⊕ Fin S.M₁ ⊕
  (Fin (dim S.g S.m) × Fin S.M') ⊕ (Fin S.g × Fin S.M₁)

def identity_basis (S : hyperbolic_graph_data) : solution_data_main_conjecture_and_valuation_frame (configuration_type_transcendence_size_parameter_2 S) S :=
  ⟨fun i => .inr (.inl i), fun a i => .inr (.inr (.inl (a, i))), fun j => .inr (.inr (.inr (.inl j))),
    fun j => .inr (.inr (.inr (.inr (.inl j)))), fun j => .inr (.inr (.inr (.inr (.inr (.inl j))))),
    fun i j => .inr (.inr (.inr (.inr (.inr (.inr (.inl (i, j))))))),
    fun i j => .inr (.inr (.inr (.inr (.inr (.inr (.inr (i, j))))))), fun ν =>
    ⟨.inl (.inl ν), fun i j => .inl (.inr (.inl (ν, i, j))), fun i j => .inl (.inr (.inr (.inl (ν, i, j)))),
      fun i j => .inl (.inr (.inr (.inr (.inl (ν, i, j))))),
      fun i j => .inl (.inr (.inr (.inr (.inr (.inl (ν, i, j)))))),
      fun i j => .inl (.inr (.inr (.inr (.inr (.inr (.inl (ν, i, j))))))),
      fun i j => .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl (ν, i, j)))))))),
      fun i j => .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (ν, i, j))))))))⟩⟩

variable {S : hyperbolic_graph_data}

def mv_polynomial_var_image {k : Type} (z : solution_data_main_conjecture_and_valuation_frame k S) : configuration_type_transcendence_size_parameter_2 S → k :=
  Sum.elim (Sum.elim (fun ν => (z.c ν).q) <| Sum.elim (fun t => (z.c t.1).A t.2.1 t.2.2) <|
    Sum.elim (fun t => (z.c t.1).B t.2.1 t.2.2) <| Sum.elim (fun t => (z.c t.1).B' t.2.1 t.2.2) <|
    Sum.elim (fun t => (z.c t.1).C t.2.1 t.2.2) <| Sum.elim (fun t => (z.c t.1).D t.2.1 t.2.2) <|
    Sum.elim (fun t => (z.c t.1).E t.2.1 t.2.2) fun t => (z.c t.1).p t.2.1 t.2.2) <|
  Sum.elim z.b <| Sum.elim (fun t => z.u t.1 t.2) <| Sum.elim z.ξ <| Sum.elim z.index_map_2 <| Sum.elim z.ξ₁ <|
    Sum.elim (fun t => z.V t.1 t.2) fun t => z.V₁ t.1 t.2

theorem map_eval_index_roundtrip {k : Type} (z : solution_data_main_conjecture_and_valuation_frame k S) : (identity_basis S).map (mv_polynomial_var_image z) = z := rfl

theorem map_inr_unique {k W : Type} (y : W ⊕ configuration_type_transcendence_size_parameter_2 S → k) (z : solution_data_main_conjecture_and_valuation_frame k S) (h : y ∘ Sum.inr = mv_polynomial_var_image z) :
    ((identity_basis S).map Sum.inr).map y = z := by
  rw [← map_eval_index_roundtrip z, ← h]
  rfl

theorem eval_index_naturality {k k' : Type} (z : solution_data_main_conjecture_and_valuation_frame k S) (φ : k → k') : mv_polynomial_var_image (z.map φ) = φ ∘ mv_polynomial_var_image z := by
  funext i
  rcases i with (i | i | i | i | i | i | i | i) | i | i | i | i | i | i | i <;> rfl

theorem xi_l_in_extended_set {k : Type} {z : solution_data_main_conjecture_and_valuation_frame k S} {T : Set k} (h : z.weight_predicate T) (i : configuration_type_transcendence_size_parameter_2 S) : mv_polynomial_var_image z i ∈ T := by
  obtain ⟨h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7, z_sub_x_ne_zero⟩ := h
  rcases i with (i | i | i | i | i | i | i | i) | i | i | i | i | i | i | i
  exacts [(z_sub_x_ne_zero _).1, (z_sub_x_ne_zero _).2.1 _ _, ((z_sub_x_ne_zero _).2.2.1 _ _).1, ((z_sub_x_ne_zero _).2.2.1 _ _).2, (z_sub_x_ne_zero _).2.2.2.1 _ _,
    (z_sub_x_ne_zero _).2.2.2.2.1 _ _, (z_sub_x_ne_zero _).2.2.2.2.2.1 _ _, (z_sub_x_ne_zero _).2.2.2.2.2.2 _ _, h1 _, h2 _ _, h3 _, h4 _, h5 _, reduction_coordinate_height_dichotomy _ _,
    h7 _ _]

abbrev independent_pair_structure (S : hyperbolic_graph_data) (n : ℕ) : Type := auxiliary_structure_hensel_lift_main_2 S.g n S.n₀ S.n₁ S.s S.r

section
variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ} (c : independent_pair_structure S n → k)

def adjoin_element_of_sequence : Fin S.s → k := fun j => c (.inr (.inl j))

def extract_r_s_component : Fin S.r → Fin S.s → k := fun a j => c (.inr (.inr (.inl (a, j))))

def image_subalgebra_adjoin (ν : Fin S.g) (w : ℕ) : Matrix (Fin (dim S.g w)) (Fin (dim S.g w)) k := fun i j =>
  if h : w ∈ weight_set S.n₀ S.n₁ then c (.inr (.inr (.inr (.inr ⟨(ν, ⟨w, h⟩), (i, j)⟩)))) else 0

variable (X : Frame k K) (e : ∀ w, Fin (dim S.g w) → K)

def build_structured_object (f : Fin (dim S.g S.m) ⊕ Fin S.g → K) (Q : Fin S.M ⊕ Fin S.M' ⊕ Fin S.M₁ → valuation_subring_data_reduced_basis_valuation k K) : geometric_setup_linear_recurrence_and_polynomial_bounds k K S :=
  ⟨X, adjoin_element_of_sequence c, extract_r_s_component c, fun ν => c (.inr (.inr (.inr (.inl ν)))), fun ν w i => ∑ j, image_subalgebra_adjoin c ν w i j • e w j,
    fun i => f (.inl i), fun i => f (.inr i), fun j => Q (.inl j), fun j => Q (.inr (.inl j)),
    fun j => Q (.inr (.inr j))⟩

def Core (t : configuration_type_transcendence_size_parameter_2 S → k) : Prop := ∃ f Q, (build_structured_object c X e f Q).frame_data_conditions ∧ t = mv_polynomial_var_image (build_structured_object c X e f Q).color_count

def is_pull_family (t : configuration_type_transcendence_size_parameter_2 S → k) (z : Fin 2 → K) : Prop := auxiliary_polynomial_system_height_bound_transcendence (fun i => c (.inl i)) z ∧
  ∃ X e, frame_branch_basis_condition S.g S.n₀ S.n₁ S.L S.L z X (adjoin_element_of_sequence c) e ∧ Core c X e t

def local_data_update (f : graded_index_type S.g S.n₀ S.n₁ → K) (w : ℕ) (j : Fin (dim S.g w)) : K :=
  if h : w ∈ weight_set S.n₀ S.n₁ then f ⟨⟨w, h⟩, j⟩ else 0

theorem core_invariant_under_extension : Core c X (local_data_update fun j => e j.1 j.2) = Core c X e := by
  have : build_structured_object c X (local_data_update fun j => e j.1 j.2) = build_structured_object c X e := by
    funext f Q
    unfold build_structured_object
    congr 1
    funext ν w i
    by_cases h : w ∈ weight_set S.n₀ S.n₁ <;> simp [image_subalgebra_adjoin, local_data_update, h]
  unfold Core
  rw [this]

end

def uniform_shift_bound_section_bundle_quotient {n n' : ℕ} (p : Fin n' → MvPolynomial (Fin S.s) ℤ) (y : independent_pair_structure S n ⊕ configuration_type_transcendence_size_parameter_2 S → ℂ) : Prop :=
  singular_system_condition p (adjoin_element_of_sequence (y ∘ .inl)) (extract_r_s_component (y ∘ .inl)) ∧ ∃ C : two_generator_field_structure, C.filtered_ring_structure_witt_verschiebung_filtration (2 * n) ∧ is_pull_family (y ∘ .inl) (y ∘ .inr) C.z

section
variable {P : Type} [has_nat_size P] {S : P → hyperbolic_graph_data}

structure uniformly_bounded_params (S : P → hyperbolic_graph_data) : Prop where
  g : admissible_growth fun π => (S π).g
  n₀ : admissible_growth fun π => (S π).n₀
  n₁ : admissible_growth fun π => (S π).n₁
  m : admissible_growth fun π => (S π).m
  s : admissible_growth fun π => (S π).s
  r : admissible_growth fun π => (S π).r
  M : admissible_growth fun π => (S π).M
  M' : admissible_growth fun π => (S π).M'
  M₁ : admissible_growth fun π => (S π).M₁
  L : admissible_growth fun π => (S π).L
  L' : admissible_growth fun π => (S π).L'
  L₁ : admissible_growth fun π => (S π).L₁

theorem size_decomposition (S : hyperbolic_graph_data) :
    sz S = S.g + S.n₀ + S.n₁ + S.A + S.m + S.s + S.r + S.M + S.M' + S.M₁ + S.L + S.L' + S.L₁ := rfl

theorem closure_and_parts (h : admissible_growth S) : uniformly_bounded_params S := by
  constructor <;> exact h.of_size_dominated fun π => by rw [size_decomposition, size_nat_eq_self]; omega

theorem dim_of_bounded_functions {g w : P → ℕ} (hg : admissible_growth g) (hw : admissible_growth w) : admissible_growth fun π => dim (g π) (w π) := by
  unfold scheme_height_bounds.dim
  fun_prop

theorem bounded_element_of_bounded_set {a b w : P → ℕ} (ha : admissible_growth a) (hb : admissible_growth b) (hw : ∀ π, w π ∈ weight_set (a π) (b π)) : admissible_growth w :=
  admissible_growth.weight_dominate (g := fun π => 2 * a π + b π + 2) (by fun_prop) fun π => by
    have := hw π
    simp only [weight_set, Finset.mem_insert, Finset.mem_singleton] at this
    omega

theorem pointwise_bounded (a b : P → ℕ) : uniform_measure_bound fun π => weight_set (a π) (b π) :=
  ⟨fun _ => inferInstance, (admissible_growth.const 5).weight_dominate fun π => by
    rw [Nat.card_eq_finsetCard]
    exact Finset.card_le_five⟩

theorem type_nonempty_indexed_bundle_construction_2 (h : admissible_growth S) : uniform_measure_bound fun π => configuration_type_transcendence_size_parameter_2 (S π) := by
  obtain ⟨g, n₀, n₁, m, s, r, M, M', M₁, -, -, -⟩ := closure_and_parts h
  have e {w : P → ℕ} (hw : admissible_growth w) : uniform_measure_bound fun π => gl_index_type (S π) (w π) :=
    (uniform_measure_bound.fin g).finprod_2 ((uniform_measure_bound.fin (dim_of_bounded_functions g hw)).finprod_2 (.fin M))
  exact ((uniform_measure_bound.fin g).growth_bound_finset_sum <| (e (.const 2)).growth_bound_finset_sum <| (e n₀).growth_bound_finset_sum <| (e n₀).growth_bound_finset_sum <| (e n₁).growth_bound_finset_sum <| (e (by fun_prop)).growth_bound_finset_sum <|
    (e (by fun_prop)).growth_bound_finset_sum ((uniform_measure_bound.fin g).finprod_2 ((uniform_measure_bound.fin r).finprod_2 (.fin (dim_of_bounded_functions g (.const 2)))))).growth_bound_finset_sum <|
    (uniform_measure_bound.fin s).growth_bound_finset_sum <| ((uniform_measure_bound.fin r).finprod_2 (.fin s)).growth_bound_finset_sum <| (uniform_measure_bound.fin M).growth_bound_finset_sum <| (uniform_measure_bound.fin M').growth_bound_finset_sum <| (uniform_measure_bound.fin M₁).growth_bound_finset_sum <|
    ((uniform_measure_bound.fin (dim_of_bounded_functions g m)).finprod_2 (.fin M')).growth_bound_finset_sum ((uniform_measure_bound.fin g).finprod_2 (.fin M₁))

theorem type_nonempty_indexed_bundle_construction_3 (h : admissible_growth S) {n : P → ℕ} (hn : admissible_growth n) : uniform_measure_bound fun π => independent_pair_structure (S π) (n π) := by
  obtain ⟨g, n₀, n₁, -, s, r, -, -, -, -, -, -⟩ := closure_and_parts h
  have f1 : uniform_measure_bound fun π => Fin (n π + 1) := .fin (by fun_prop)
  have f2 : uniform_measure_bound fun p : Σ π, Fin (S π).g × weight_set (S π).n₀ (S π).n₁ => Fin (dim (S p.1).g p.2.2) :=
    .fin (dim_of_bounded_functions (g.comp (.approx_pi .id')) (bounded_element_of_bounded_set (n₀.comp (.approx_pi .id')) (n₁.comp (.approx_pi .id')) fun p => p.2.2.2))
  exact (f1.finprod_2 f1).growth_bound_finset_sum <| (uniform_measure_bound.fin s).growth_bound_finset_sum <| ((uniform_measure_bound.fin r).finprod_2 (.fin s)).growth_bound_finset_sum <| (uniform_measure_bound.fin g).growth_bound_finset_sum <|
    ((uniform_measure_bound.fin g).finprod_2 (pointwise_bounded _ _)).approx_pi (f2.finprod_2 f2)

end

end bounded_height_framework.algebraic_independence_bounding.indexed_bundle_construction
