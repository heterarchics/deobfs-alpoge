import Proofs.valuation_ring_axioms_2

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity
open valuation_derivation_degree.V IsLocalRing Polynomial IntermediateField Module TensorProduct
open scoped Classical Polynomial.Bivariate

def alg_closed_char_zero_extension_quantifier (P : ∀ (K L : Type) [Field K] [Field L] [Algebra K L], Prop) : Prop :=
  ∀ (K L : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [transcendence_cone_data K L], P K L

def valuation_subring_quantifier (P : ∀ {K : Type} (L : Type) [Field K] [Field L] [Algebra K L], ValuationSubring K → Prop) : Prop :=
  alg_closed_char_zero_extension_quantifier fun K L _ _ _ => ∀ W : ValuationSubring K, (∀ q : ℚ, (q : K) ∈ W) → P L W

def transcendental_element_quantifier (P : ∀ {K L : Type} [Field K] [Field L] [Algebra K L], ValuationSubring K → L → Prop) : Prop :=
  valuation_subring_quantifier fun {K} L _ _ _ W => ∀ f : L, Transcendental K f → P W f

def valuation_family_quantifier (P : ∀ {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L} {m : ℕ}
    {Q : Fin m → place_type_measure_minkowski_constructions K L}, counting_bound_axioms W f Q → Prop) : Prop :=
  valuation_subring_quantifier fun {K} L _ _ _ W => ∀ (f : L) (m : ℕ) (Q : Fin m → place_type_measure_minkowski_constructions K L) (ν : counting_bound_axioms W f Q), P ν

def submodule_generation_predicate : Prop := valuation_subring_quantifier fun {K} L _ _ _ W => IsAlgClosed (ResidueField W) ∧ CharZero (ResidueField W) ∧
  (∀ V : lifted_valuation L W, transcendence_cone_data (ResidueField W) V.residue_field_of_lift ∧ (∀ x, ∃ a : K, V.V.valuation x = V.V.valuation (algebraMap K L a)) ∧
    (∀ x, row_op_closed_property K V.V x ↔ Transcendental (ResidueField W) (V.subgroup_map x)) ∧ ∀ x, row_op_closed_property K V.V x → Transcendental K x ∧
      ∀ p : K[X], aeval x p ∈ V.V ↔ ∀ n, p.coeff n ∈ W) ∧
  (∀ b : tower_solution L W, weighted_homogeneous_support_condition W b.ring ∧ ∀ x, ¬ row_op_closed_property K b.ring x ∧ (x ∈ b.ring ↔ x ∈ b.1.V ∧ b.2.1 (b.1.subgroup_map x) ≤ 1) ∧
    (b.ring.valuation x < 1 ↔ x ∈ b.1.V ∧ b.2.1 (b.1.subgroup_map x) < 1)) ∧
  ∀ Q : place_type_measure_minkowski_constructions K L, weighted_homogeneous_support_condition W (core_K_indexed W Q) ∧ ∀ x, ¬ row_op_closed_property K (core_K_indexed W Q) x ∧ (x ∈ core_K_indexed W Q ↔ Q.1 x ≤ 1 ∧ Q.ev x ∈ W) ∧
    ((core_K_indexed W Q).valuation x < 1 ↔ Q.1 x ≤ 1 ∧ W.valuation (Q.ev x) < 1)

def frame_element_transcendence : Prop := transcendental_element_quantifier fun {K L} _ _ _ W f => (relevant_valuations_set W f).Finite ∧ (relevant_valuations_set W f).Nonempty ∧ relevant_valuations_set W f⁻¹ = relevant_valuations_set W f ∧
  (∀ x, x ∈ integral_closure_gen_valuation_ring_axioms (⊤ : Subring K) f ↔ ∀ Q : place_type_measure_minkowski_constructions K L, Q.1 f ≤ 1 → Q.1 x ≤ 1) ∧
  (∀ x, x ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f ↔ x ∈ integral_closure_gen_valuation_ring_axioms (⊤ : Subring K) f ∧ ∀ V ∈ relevant_valuations_set W f, x ∈ V.V) ∧
  (∀ x ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f, ∃ p, trace_represented_by_polynomial f x p ∧ ∀ n, p.coeff n ∈ W) ∧
  (∀ x, (∀ V ∈ relevant_valuations_set W f, x ∈ V.V) → ∃ p : K[X], (∀ V ∈ relevant_valuations_set W f, V.V.valuation (aeval f p) = 1) ∧
    aeval f p * x ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f) ∧
  (∀ V ∈ relevant_valuations_set W f, ∀ x ∈ V.V, ∃ s ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f, V.V.valuation s = 1 ∧ s * x ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f) ∧
  ∀ y : ∀ V : lifted_valuation L W, V.residue_field_of_lift, ∃ x, ∀ V ∈ relevant_valuations_set W f, x ∈ V.V ∧ V.subgroup_map x = y V

def Frame : Prop := transcendental_element_quantifier fun {K L} _ _ _ W f =>
  ∑ᶠ V ∈ relevant_valuations_set W f, finrank (ResidueField W)⟮V.subgroup_map f⟯ V.residue_field_of_lift = finrank K⟮f⟯ L ∧
  (∀ y ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f, (∀ β ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f, ∀ p n, trace_represented_by_polynomial f (y * β) p → W.valuation (p.coeff n) < 1) →
    ∀ V ∈ relevant_valuations_set W f, V.V.valuation y < 1) ∧
  ∃ (β : Basis (Fin (finrank K⟮f⟯ L)) K⟮f⟯ L) (p : Matrix _ _ K[X]) (i : ℕ), (∀ a, β a ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f) ∧
    (∀ a a', trace_represented_by_polynomial f (β a * β a') (p a a')) ∧ is_unit_in_subring_valuation_ring_axioms W.toSubring (p.det.coeff i) ∧
      ∀ x, (∀ V ∈ relevant_valuations_set W f, x ∈ V.V) → ∀ a, ∀ V ∈ relevant_valuations_set W f, (β.repr x a : L) ∈ V.V

def padic_integrality : Prop := transcendental_element_quantifier fun {K L} _ _ _ W f => ∀ E : Submodule K L, FiniteDimensional K E →
  ∃ e : Fin (finrank K E) → L, LinearIndependent K e ∧ Submodule.span K (Set.range e) = E ∧
    LinearIndependent (ResidueField W) (fun i (V : relevant_valuations_set W f) => V.1.subgroup_map (e i)) ∧
      ∀ x, span_over_subring W.toSubring e x ↔ x ∈ E ∧ ∀ V ∈ relevant_valuations_set W f, x ∈ V.V

def derivation_nondegeneracy : Prop := valuation_subring_quantifier fun {K} L _ _ _ W => ∀ d : Derivation K L L, d ≠ 0 → ∀ (V : lifted_valuation L W) x, row_op_closed_property K V.V x →
  d x ≠ 0 ∧ (∀ v, d v / v / d x ∈ V.V) ∧ ∃ δ : Derivation (ResidueField W) V.residue_field_of_lift V.residue_field_of_lift, δ (V.subgroup_map x) = 1 ∧
    ∀ y ∈ V.V, d y / d x ∈ V.V ∧ V.subgroup_map (d y / d x) = δ (V.subgroup_map y)

def valuation_subring_associated_set : Prop := transcendental_element_quantifier fun {K L} _ _ _ W f => ∀ U : ValuationSubring L, weighted_homogeneous_support_condition W U →
  (∀ φ ∈ ({f, f⁻¹} : Set L), φ ∈ U → ∀ x, x ∈ center_subring W f U ↔ ∃ s ∈ integral_closure_gen_valuation_ring_axioms W.toSubring φ, U.valuation s = 1 ∧
    s * x ∈ integral_closure_gen_valuation_ring_axioms W.toSubring φ) ∧ center_subring W f⁻¹ U = center_subring W f U ∧ center_subring W f U ≤ U.toSubring ∧
  (∀ x ∈ center_subring W f U, U.valuation x = 1 → x⁻¹ ∈ center_subring W f U) ∧ (∀ x, IsIntegral (center_subring W f U) x → x ∈ center_subring W f U) ∧
  (row_op_closed_property K U f → center_subring W f U = U.toSubring) ∧
  (¬ row_op_closed_property K U f → ∀ x ∈ center_subring W f U, ∃ a ∈ W, U.valuation (x - algebraMap K L a) < 1) ∧
  (∀ U', weighted_homogeneous_support_condition W U' → (center_subring W f U = center_subring W f U' ↔ ∀ x ∈ center_subring W f U, x ∈ U' ∧ (U.valuation x < 1 → U'.valuation x < 1))) ∧
  ∀ f', Transcendental K f' → f' ∈ center_subring W f U ∨ f'⁻¹ ∈ center_subring W f U → center_subring W f' U ≤ center_subring W f U ∧
    ∀ U', weighted_homogeneous_support_condition W U' → center_subring W f U = center_subring W f U' → center_subring W f' U = center_subring W f' U'

def valuation_subring_representation : Prop := transcendental_element_quantifier fun {K L} _ _ _ W f => ∀ U : ValuationSubring L, weighted_homogeneous_support_condition W U → ¬ row_op_closed_property K U f →
  (∃ b : tower_solution L W, b.1 ∈ relevant_valuations_set W f ∧ b.center_subring f = center_subring W f U) ∧ (∃ Q, center_subring W f (core_K_indexed W Q) = center_subring W f U) ∧
  (∀ V ∈ relevant_valuations_set W f, center_subring W f U ≤ V.V.toSubring → ∃ P, tower_solution.center_subring ⟨V, P⟩ f = center_subring W f U) ∧
    ∀ Q : place_type_measure_minkowski_constructions K L, (∀ x ∈ center_subring W f U, Q.1 x ≤ 1) → center_subring W f (core_K_indexed W Q) = center_subring W f U

def valuation_subring_membership_valuation_ring_axioms : Prop := transcendental_element_quantifier fun {K L} _ _ _ W f => ∀ U : ValuationSubring L, weighted_homogeneous_support_condition W U → ¬ row_op_closed_property K U f → ∀ x,
  (∀ b : tower_solution L W, b.1 ∈ relevant_valuations_set W f → b.center_subring f = center_subring W f U → x ∈ b.1.V) →
  (∀ Q : place_type_measure_minkowski_constructions K L, center_subring W f (core_K_indexed W Q) = center_subring W f U → Q.1 x ≤ 1) → x ∈ center_subring W f U

def def_derivation_height_main_2 : Prop := transcendental_element_quantifier fun {_ L} _ _ _ W f => ∀ S ⊆ relevant_valuations_set W f, S.Nonempty →
  (∀ b b' : tower_solution L W, b.1 ∈ S → b'.1 ∈ relevant_valuations_set W f → b.center_subring f = b'.center_subring f → b'.1 ∈ S) → S = relevant_valuations_set W f

def combinatorial_structure_probabilistic_independence_bounds_2 : Prop := alg_closed_char_zero_extension_quantifier fun K L _ _ _ => (∀ D : valuation_finsupp_type K L, 2 * (genus_2 K L : ℤ) - 1 ≤ D.degree →
  (bounded_dimension D : ℤ) + genus_2 K L = D.degree + 1) ∧ ∀ D E : valuation_finsupp_type K L, E ≤ D → 2 * (genus_2 K L : ℤ) - 1 ≤ E.degree →
    ∀ α ∈ bounded_functional_submodule D, ∃ x ∈ bounded_element_submodule D, (α - fun _ => x) ∈ bounded_functional_submodule E

def divisor_class_properties : Prop := transcendental_element_quantifier fun {K _} _ _ _ W f => (∀ (c : tangent_data W f), (∀ U, weighted_homogeneous_support_condition W U → ¬ row_op_closed_property K U f →
    c.t (center_subring W f U) ≠ 0) ∧ ∀ x ∈ bounded_element_submodule c.D, (∀ V ∈ relevant_valuations_set W f, x ∈ V.V) →
  (∀ U, weighted_homogeneous_support_condition W U → ¬ row_op_closed_property K U f → x / c.t (center_subring W f U) ∈ center_subring W f U) ∧ c.consistency fun V => V.subgroup_map x) ∧
  (∃ c : tangent_data W f, (∀ O, c.t O = if f ∈ O then 1 else f) ∧ c.D = (monomial_weight K f)⁻ ∧
    ∀ V ∈ relevant_valuations_set W f, c.E V = (monomial_weight (ResidueField W) (V.subgroup_map f))⁻) ∧
  ∀ (c c' : tangent_data W f) (n : ℤ), ∃ c'' : tangent_data W f, (∀ O, c''.t O = c.t O * c'.t O ^ n) ∧ c''.D = c.D + n • c'.D ∧
    ∀ V, c''.E V = c.E V + n • c'.E V

def valuation_bound_and_surjectivity : Prop := transcendental_element_quantifier fun {K L} _ _ _ W f => ∀ (c : tangent_data W f) (N : Finset (tower_solution L W)),
  (∀ b ∈ N, b.1 ∈ relevant_valuations_set W f) → c.D.degree + ∑ᶠ V ∈ relevant_valuations_set W f, (V.g - 1) + N.card ≤
    ∑ᶠ V ∈ relevant_valuations_set W f, (c.E V).degree + ((genus_2 K L : ℤ) - 1) + (N.image fun b => b.center_subring f).card

def global_zeta_properties : Prop := valuation_family_quantifier fun {K L} _ _ _ {W f _ Q} ν => 2 * (genus_2 K L : ℤ) - 2 = ∑ᶠ V ∈ relevant_valuations_set W f, (2 * V.g - 2) +
  ν.N.card ∧ (∀ b b' : tower_solution L W, b.1 ∈ relevant_valuations_set W f → b'.1 ∈ relevant_valuations_set W f → b.center_subring f = b'.center_subring f → b ≠ b' → b ∈ ν.N ∧
    ∀ b'' : tower_solution L W, b''.1 ∈ relevant_valuations_set W f → b.center_subring f = b''.center_subring f → b'' = b ∨ b'' = b') ∧
  (∀ c : tangent_data W f, c.D.degree = ∑ᶠ V ∈ relevant_valuations_set W f, (c.E V).degree) ∧
  ∃ ν' : counting_bound_axioms W f⁻¹ Q, ν'.N = ν.N ∧ ν'.log_val_sum_bound = ν.log_val_sum_bound

def Lift : Prop := valuation_family_quantifier fun {_ L} _ _ _ {W f _ _} ν => ∀ (c : tangent_data W f) (S : Set (lifted_valuation L W)),
  (∀ V ∈ S, V.g = 0 ∧ c.E V = 0) → (∀ b ∈ ν.N, ∀ b' ∈ ν.N, b.1 ∈ S → b'.1 ∈ S → b.center_subring f = b'.center_subring f → b = b') →
  (∀ V ∈ relevant_valuations_set W f, V ∉ S → 2 * V.g - 1 + ν.count_in_N V ≤ (c.E V).degree) →
    ∀ y, c.consistency y → ∃ x ∈ bounded_element_submodule c.D, ∀ V ∈ relevant_valuations_set W f, x ∈ V.V ∧ V.subgroup_map x = y V

def finite_generation_condition : Prop := transcendental_element_quantifier fun {_ L} _ _ _ W f => ∃ s : Finset L, ↑s ⊆ (integral_closure_gen_valuation_ring_axioms W.toSubring f : Set L) ∧
  ∀ x ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f, x ∈ Submodule.span (gen W.toSubring {f}) (s : Set L)

def surjective_pair_condition : Prop := valuation_family_quantifier fun {K L} _ _ _ {W f _ _} ν => (∀ y : ∀ V : lifted_valuation L W, V.residue_field_of_lift,
  (∀ b : tower_solution L W, b.1 ∈ relevant_valuations_set W f → f ∈ b.ring → b.2.1 (y b.1) ≤ 1) → (∀ b ∈ ν.N, ∀ b' ∈ ν.N, f ∈ b.ring →
    b.center_subring f = b'.center_subring f → b.2.ev (y b.1) = b'.2.ev (y b'.1)) →
      ∃ x ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f, ∀ V ∈ relevant_valuations_set W f, V.subgroup_map x = y V) ∧
  ∀ b : tower_solution L W, b.1 ∈ relevant_valuations_set W f → b ∉ ν.N → ∀ Q : place_type_measure_minkowski_constructions K L, center_subring W f (core_K_indexed W Q) = b.center_subring f →
    (∃ c : tangent_data W f, c.D = scaled_y0 Q ∧ c.E b.1 = scaled_y0 b.2 ∧ ∀ V ≠ b.1, c.E V = 0) ∧
    ∀ u ∈ b.center_subring f, b.2.to_fin_conversion (b.1.subgroup_map u) = 1 → Q.1 u < 1 → Q.to_fin_conversion u = 1 ∧
      ∀ Q' : place_type_measure_minkowski_constructions K L, center_subring W f (core_K_indexed W Q') = b.center_subring f → Q'.1 u < 1 → Q' = Q

def prime_sum_bounded_measurable : Prop := valuation_subring_quantifier fun {K} L _ _ _ W => ∀ s : Finset L, s.Nonempty → (∀ x ∈ s, Transcendental K x) →
  ∃ f, Transcendental K f ∧ relevant_valuations_set W f = ⋃ x ∈ s, relevant_valuations_set W x ∧ ∀ U, weighted_homogeneous_support_condition W U → ∀ x ∈ s, x ∈ center_subring W f U ∨ x⁻¹ ∈ center_subring W f U

def limit_closure_of_admissible : Prop := alg_closed_char_zero_extension_quantifier fun K L _ _ _ => ∀ x : L, Transcendental K x → ∃ T₀ : Finset K, ∀ (T : Finset K)
  (A : Finset (place_type_measure_minkowski_constructions K L)), (∀ P, P ∈ A ↔ 1 < P.1 x ∨ P.ev x ∈ T) →
    (finrank K⟮x⟯ L : ℤ) * (T.card - 1) ≤ 2 * (genus_2 K L : ℤ) - 2 + A.card ∧
      (T₀ ⊆ T → (finrank K⟮x⟯ L : ℤ) * (T.card - 1) = 2 * (genus_2 K L : ℤ) - 2 + A.card)

def valuation_independence_main_theorems : Prop := valuation_subring_quantifier fun {K} L _ _ _ W => ∀ (m : ℕ) (Q : Fin m → place_type_measure_minkowski_constructions K L), Function.Injective Q →
  ∃ f, Nonempty (counting_bound_axioms W f Q)

def strict_cardinality_reduction : Prop := valuation_family_quantifier fun {K L} _ _ _ {W f m Q} ν => 2 < 2 * genus_2 K L + m → ¬ ν.patching_data_valuation_ring_core →
  ∃ f', Nonempty (counting_bound_axioms W f' Q) ∧ (relevant_valuations_set W f').ncard < (relevant_valuations_set W f).ncard

def frame_data_structure_transcendence_main_implications : Prop := valuation_family_quantifier fun {_ L} _ _ _ {W f _ Q} ν => ∀ c : tangent_data W f,
  (∀ V ∈ relevant_valuations_set W f, 2 * V.g + 2 * ν.total_count V + 2 ≤ (c.E V).degree) → ∃ (η f' : L) (ν' : counting_bound_axioms W f' Q),
    monomial_weight _ η + c.D = (monomial_weight _ f')⁻ ∧ relevant_valuations_set W f' = relevant_valuations_set W f ∧ ν'.N = ν.N ∧ ν'.log_val_sum_bound = ν.log_val_sum_bound ∧ ν'.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation ∧
      ∀ V ∈ relevant_valuations_set W f, V.V.valuation η = 1 ∧ (monomial_weight (ResidueField W) (V.subgroup_map f'))⁻.degree = (c.E V).degree

def reduction_problem_data.hahn_series_embedding_condition {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ} (c : reduction_problem_data K L m) (W : ValuationSubring K)
    (U : ValuationSubring L) : Prop := c.z ∈ integral_closure_gen_valuation_ring_axioms W.toSubring c.φ ∧ integral_closure_gen_valuation_ring_axioms W.toSubring c.φ ≤ c.ring W.toSubring ∧
  c.ring W.toSubring ≤ U.toSubring

def integral_data : Prop := valuation_family_quantifier fun {K L} _ _ _ {W f m _} ν => ∀ b : tower_solution L W, b.1 ∈ relevant_valuations_set W f → f ∈ b.ring →
  (∀ b' ∈ ν.N, b'.center_subring f = b.center_subring f → ∃ a ∈ W, b'.2.to_fin_conversion (b'.1.subgroup_map (f - algebraMap K L a)) = 1) →
  ∃ c : reduction_problem_data K L m, c.φ = f ∧ c.hahn_series_embedding_condition W b.ring ∧ c.G.Monic ∧ c.G.natDegree = finrank K⟮f⟯ L ∧ c.val c.G = 0 ∧
    K⟮f, c.z⟯ = ⊤ ∧ (∀ i j, (c.G.coeff i).coeff j ∈ W ∧ (c.h.coeff i).coeff j ∈ W) ∧ c.val c.h ≠ 0

def monic_root_nondeg_deriv {K L : Type} [Field K] [Field L] [Algebra K L] (W : ValuationSubring K) (d : Derivation K L L) (k : ℕ)
    (D : valuation_finsupp_type K L) (φ η : L) : Prop := (∀ V ∈ relevant_valuations_set W φ, V.V.valuation (η / d φ ^ k) = 1) ∧
  ∀ P : place_type_measure_minkowski_constructions K L, P.1 φ ≤ 1 → P.to_fin_conversion η = -(k • D) P

def chart_data_matrix_quadratic_forms : Prop := valuation_family_quantifier fun {K L} _ _ _ {W f m Q} ν => ν.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation → ∀ (d : Derivation K L L) C, d ≠ 0 → derivation_valuation_condition_valuation_derivation_degree d C →
  (∃ ν' : counting_bound_axioms W f⁻¹ Q, ν'.N = ν.N ∧ ν'.log_val_sum_bound = ν.log_val_sum_bound ∧ ν'.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation) ∧ (∃ c : tangent_data W f,
    c.D = C + ∑ j, scaled_y0 (Q j) + monomial_weight K (d f) ∧ ∀ V ∈ relevant_valuations_set W f, (c.E V).degree = 2 * V.g - 2 + ν.total_count V) ∧
  ∀ k η, monic_root_nondeg_deriv W d k (C + ∑ j, scaled_y0 (Q j)) f η → ∀ U, weighted_homogeneous_support_condition W U → ¬ row_op_closed_property K U f → f ∈ U → ∃ c : reduction_problem_data K L m,
    c.φ = f ∧ c.hahn_series_embedding_condition W U ∧ c.good_function_structure_probabilistic_independence_bounds W.toSubring Q ∧ is_unit_in_subring_valuation_ring_axioms (c.ring W.toSubring) (η / c.log_of_bounded Q d ^ k)

def support_function_maximizer_membership : Prop := valuation_family_quantifier fun {K L} _ _ _ {W f m Q} ν => ν.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation → ∀ (d : Derivation K L L) C, d ≠ 0 → derivation_valuation_condition_valuation_derivation_degree d C →
  ∀ k η, monic_root_nondeg_deriv W d k (C + ∑ j, scaled_y0 (Q j)) f η → ∃ (c : reduction_problem_data K L m) (p : K[X]), c.φ = f ∧ p.Monic ∧
    c.h = Polynomial.C p ∧ c.hahn_series_embedding_condition W ⊤ ∧ c.good_function_structure_probabilistic_independence_bounds W.toSubring Q ∧ is_unit_in_subring_valuation_ring_axioms (c.ring W.toSubring) (η / c.log_of_bounded Q d ^ k)

def local_kahler_spanning : Prop := valuation_family_quantifier fun {K _} _ _ _ {W f _ _} ν =>
  (∀ V ∈ relevant_valuations_set W f, 2 * V.g - 1 + ν.count_in_N V ≤ (monomial_weight (ResidueField W) (V.subgroup_map f))⁻.degree) →
    integral_closure_gen_valuation_ring_axioms W.toSubring f ≤ gen W.toSubring {x | x ∈ bounded_element_submodule (2 • (monomial_weight K f)⁻) ∧ ∀ V ∈ relevant_valuations_set W f, x ∈ V.V}

def existence_of_good_prime : Prop := valuation_subring_quantifier fun {K} L _ _ _ W => ∀ (m : ℕ) (Q : Fin m → place_type_measure_minkowski_constructions K L) (d : Derivation K L L),
  Function.Injective Q → 2 < 2 * genus_2 K L + m → d ≠ 0 → ∃ Δ : geometric_setup_linear_recurrence_and_polynomial_bounds K L m, Δ.good_function_structure_probabilistic_independence_bounds W.toSubring Q d 16

def integral_basis_base_change_valuation_ring_axioms_2 : Prop := alg_closed_char_zero_extension_quantifier fun K L _ _ _ => ∀ (m : ℕ) (Q : Fin m → place_type_measure_minkowski_constructions K L) (R : Subring K) (c : reduction_problem_data K L m),
  c.good_function_structure_probabilistic_independence_bounds R Q → (∀ p, c.val p = 0 ↔ c.G ∣ p) ∧ c.val (derivative c.G) ≠ 0 ∧
    (∀ y, y ∈ gen R {c.φ, c.z} ↔ ∃ p : K[X][Y], p.degree < c.G.degree ∧ (∀ i j, (p.coeff i).coeff j ∈ R) ∧ c.val p = y) ∧
    (∀ y, y ∈ c.ring R ↔ ∃ n : ℕ, c.val c.h ^ n * y ∈ gen R {c.φ, c.z}) ∧ ∀ R', R ≤ R' →
      ∀ [Algebra R R'], (∀ a : R, (algebraMap R R' a : K) = a) → ∃ e : R' ⊗[R] c.ring R ≃+* c.ring R',
        ∀ a y, (e (a ⊗ₜ y) : L) = algebraMap K L a * y

def finitely_generated_subring_property {K : Type} [Field K] (P : Subring K → Prop) : Prop :=
  ∀ R, P R → ∃ s : Finset K, ↑s ⊆ (R : Set K) ∧ ∀ R' : Subring K, ↑s ⊆ (R' : Set K) → P R'

def ultraproduct_transfer_framework : Prop := alg_closed_char_zero_extension_quantifier fun K L _ _ _ => (∀ (s : Set L) y, finitely_generated_subring_property fun R : Subring K => y ∈ gen R s) ∧ ∀ (m : ℕ)
  (Q : Fin m → place_type_measure_minkowski_constructions K L) d k (Δ : geometric_setup_linear_recurrence_and_polynomial_bounds K L m), (finitely_generated_subring_property fun R => Δ.good_function_structure_probabilistic_independence_bounds R Q d k) ∧ ∀ R R', Δ.good_function_structure_probabilistic_independence_bounds R Q d k → R ≤ R' →
    ∀ [Algebra R R'], (∀ a : R, (algebraMap R R' a : K) = a) → ∀ s ∈ ({Set.range fun i => Δ.e i / Δ.u false,
      Set.range fun i => Δ.e i / Δ.u true, Set.range fun x : _ × _ => Δ.e x.1 / Δ.u x.2} : Set (Set L)),
        ∃ e : R' ⊗[R] gen R s ≃+* gen R' s, ∀ a y, (e (a ⊗ₜ y) : L) = algebraMap K L a * y

def height_approximation_main : Prop := valuation_subring_quantifier fun {K} L _ _ _ W => ∀ (m : ℕ) (Q : Fin m → place_type_measure_minkowski_constructions K L) d k (Δ : geometric_setup_linear_recurrence_and_polynomial_bounds K L m), d ≠ 0 →
  Δ.good_function_structure_probabilistic_independence_bounds W.toSubring Q d k → (∀ b, Δ.ring W.toSubring b = integral_closure_gen_valuation_ring_axioms W.toSubring (Δ.φ b)) ∧ ∀ y, span_over_subring W.toSubring Δ.e y ↔
    y ∈ Submodule.span K (Set.range Δ.e) ∧ ∀ (V : lifted_valuation L W) x, row_op_closed_property K V.V x → y / d x ^ k ∈ V.V

def valuation_ring_extension_and_finite_cover : Prop := ∀ (K : Type) [Field K], (∀ (R : Subring K) (Ω : Type) [Field Ω] [IsAlgClosed Ω] (ψ : R →+* Ω),
  ∃ (W : ValuationSubring K) (h : R ≤ W.toSubring) (ψ' : W →+* Ω), (∀ a : R, ψ' ⟨a, h a.2⟩ = ψ a) ∧
    ∀ a : W, ψ' a = 0 ↔ W.valuation (a : K) < 1) ∧ ∀ (A : Set K) (s : ValuationSubring K → Finset K),
  (∀ W : ValuationSubring K, A ⊆ W → ↑(s W) ⊆ (W : Set K)) → ∃ T : Finset (ValuationSubring K),
    (∀ W ∈ T, A ⊆ W) ∧ ∀ W' : ValuationSubring K, A ⊆ W' → ∃ W ∈ T, ↑(s W) ⊆ (W' : Set K)

def orthogonality_idempotent_trichotomy : Prop := alg_closed_char_zero_extension_quantifier fun K L _ _ _ => ∀ (m : ℕ) (Q : Fin m → place_type_measure_minkowski_constructions K L) d k (Δ : geometric_setup_linear_recurrence_and_polynomial_bounds K L m) (R : Subring K),
  d ≠ 0 → (∀ q : ℚ, (q : K) ∈ R) → Δ.good_function_structure_probabilistic_independence_bounds R Q d k → ∀ (Ω : Type) [Field Ω] [Algebra R Ω]
    (h : ∀ b, Δ.ring R b ≤ gen R (Set.range fun x : _ × _ => Δ.e x.1 / Δ.u x.2)), Nontrivial (Ω ⊗[R] Δ.ring R false) ∧
    ∀ ε : ∀ b, Ω ⊗[R] Δ.ring R b, (∀ b, IsIdempotentElem (ε b)) →
      Algebra.TensorProduct.map (AlgHom.id R Ω) (gen_inclusion (h false)) (ε false) =
        Algebra.TensorProduct.map (AlgHom.id R Ω) (gen_inclusion (h true)) (ε true) → (∀ b, ε b = 0) ∨ ∀ b, ε b = 1

def valuation_subring_linear_independence_decomposition : Prop := ∀ (K L ι : Type) [Field K] [CharZero K] [Field L] [Algebra K L] [Fintype ι] (s : ι → Finset K)
  (n : ι → ℕ) (e : ∀ i, Fin (n i) → L), (∀ i, LinearIndependent K (e i)) →
  (∀ W : ValuationSubring K, (∀ q : ℚ, (q : K) ∈ W) → (∃ i, ↑(s i) ⊆ (W : Set K)) ∧ ∀ i i', ↑(s i) ⊆ (W : Set K) →
    ↑(s i') ⊆ (W : Set K) → ∀ a, span_over_subring W.toSubring (e i) (e i' a)) → ∃ (N : ℕ) (ρ r : Fin N → K) (J : Finset (Fin N))
    (τ : Fin N → ι), (∀ i, ∃ j ∈ J, τ j = i) ∧ (∀ j ∈ J, ρ j ≠ 0 ∧ r j ≠ 0 ∧ ↑(s (τ j)) ⊆ (witt_bilinear_form ρ j : Set K)) ∧
    (∀ W : ValuationSubring K, (∀ q : ℚ, (q : K) ∈ W) → ∃ j ∈ J, witt_bilinear_form ρ j ≤ W.toSubring) ∧ ∀ j ∈ J, ∀ j' ∈ J,
      r j' / r j ∈ witt_bilinear_form ρ j ∧ ∀ a, span_over_subring (witt_bilinear_form ρ j) (e (τ j)) ((r j' / r j) • e (τ j') a)

def property_existence : Prop := alg_closed_char_zero_extension_quantifier fun K L _ _ _ => ∀ (m : ℕ) (Q : Fin m → place_type_measure_minkowski_constructions K L) (d : Derivation K L L) (Δ : geometric_setup_linear_recurrence_and_polynomial_bounds K L m)
  (s : Finset K), Function.Injective Q → 2 < 2 * genus_2 K L + m → d ≠ 0 → Δ.good_function_structure_probabilistic_independence_bounds ⊤ Q d 16 →
    ∃ A : extended_polynomial_valuation_conditions Q d 16, ∃ j ∈ A.J, A.Δ j = Δ ∧ ↑s ⊆ (witt_bilinear_form A.ρ j : Set K)

end bounded_height_framework.filter_structure_shift_lift_convexity
