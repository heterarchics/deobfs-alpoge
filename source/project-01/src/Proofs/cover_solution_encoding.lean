import Proofs.subalgebra_integral_norm
import Proofs.gauss_sum_congruence
import Proofs.rational_solution_decidability
import Proofs.matrix_rank_span_orthogonality
import Proofs.padic_norm_computable_bound

namespace matrix_quadratic_forms_2.solution_search_encoding

open galois_stabilizer_spec ring_automorphism_lifting.K

variable {s n g k m j ν : ℕ} {f : Fin (s + 1) → ℤ} (φ : short_element_data f →+* algebraic_closure_Q_galois_stabilizer_arithmetic) (ζ : short_element_data f)
  (y : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) (scaled_tower_exponent_bound g k) → short_element_data f) (c : Finset (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) k))
  (v : Fin m → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) (16 * k * scaled_tower_exponent_bound g k) → short_element_data f) (o : Fin m → short_element_data f)
  (F : Fin j → (Fin (tower_exponent_bound_matrix_quadratic_forms g (16 * k)) → Fin m) → short_element_data f)

noncomputable def computable_structure_def : auxiliary_data_structure_matrix_quadratic_forms g k m where
  classes := c
  table l b := φ (scaled_lift_map_definition k ζ y l b)
  evaluate_quadratic_form b := φ (scaled_lift_map_definition k ζ y (0 : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 1) b)
  value i := φ ∘ v i
  origin := φ ∘ o
  triple_from_pair := List.ofFn fun i => φ ∘ F i

theorem span_conditional_range_eq_image {ι W : Type} [AddCommGroup W] [Module algebraic_closure_Q_galois_stabilizer_arithmetic W] (p : ι → Prop) [DecidablePred p] (u : ι → W) :
    Submodule.span algebraic_closure_Q_galois_stabilizer_arithmetic (Set.range fun i => if p i then u i else 0) = Submodule.span algebraic_closure_Q_galois_stabilizer_arithmetic (u '' {i | p i}) := by
  refine le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => ?_))
    (Submodule.span_mono (Set.image_subset_iff.2 fun i hi => ⟨i, ite_eq_left hi⟩))
  split_ifs with hi
  exacts [Submodule.subset_span ⟨i, hi, rfl⟩, zero_mem _]

theorem predicate_equivalence_span_image {ι : Type} {p q : ι → Prop} [DecidablePred p] (e : ∀ i, p i ↔ q i) {z : ι → short_element_data f} {δ u : algebraic_closure_Q_galois_stabilizer_arithmetic} :
    padic_norm_dominance_matrix_quadratic_forms_2 δ u (Set.range fun i => φ (if p i then z i else 0)) ↔ padic_norm_dominance_matrix_quadratic_forms_2 δ u ((fun i => φ (z i)) '' {i | q i}) := by
  refine forall₄_congr fun _ _ ι _ => ⟨?_, fun ⟨_, ⟨i, hi, e'⟩, k⟩ => ⟨_, ⟨i, (congrArg φ (ite_eq_left ((e i).2 hi))).trans e'⟩, k⟩⟩
  rintro ⟨_, ⟨i, rfl⟩, k⟩
  by_cases hi : p i
  · exact ⟨_, ⟨i, (e i).1 hi, (congrArg φ (ite_eq_left hi)).symm⟩, k⟩
  · simp [hi] at k

theorem index_map_injective_solution_search_encoding {r : ℕ} : Function.Injective (pair_to_fin_equiv (g := g) (r := r)) :=
  Fin.val_injective.comp ((finFunctionFinEquiv.prodCongr finFunctionFinEquiv).trans finProdFinEquiv).injective

theorem scaled_index_predicate_transfer {r : ℕ} {a l : (Fin g → ℤ) × (Fin g → ℤ)} {p : Prop} :
    (sub_module_monotone_structure (r * k) l (r • a) → p) ↔ ∀ t, l = r • (a + k • t) → p := by
  simp only [congruence_iff_lattice_translation, forall_exists_index, smul_add, mul_smul]

theorem zero_up_implies_table_constancy {r t : ℕ} {l : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) t} (hl : approximation_hypotheses_valuation_definitions.up l = 0) (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r) :
    scaled_lift_map_definition k ζ y l b = scaled_lift_map_definition k ζ y (0 : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 1) b := by
  rw [scaled_lift_map_definition, hl]
  rfl

variable {φ ζ y c v o F} {Z : Finset (short_element_data f)} (h : galois_descent_structure Z φ) {K : field_structure_def} [NumberField K]
  {β : Module.Basis (Fin n) ℚ K} {κ : Fin n → short_element_data f} (hκ : ∀ i, φ (κ i) = β i) {δ : short_element_data f} (δ₀ : δ ≠ 0)
  (int : IsIntegral ℤ (φ δ))
include h hκ δ₀ int

theorem cover_conditions_equivalence (k₀ : k ≠ 0) {C : auxiliary_data_structure_matrix_quadratic_forms g k m} (e : C = computable_structure_def φ ζ y c v o F) :
    main_solution_predicate k ζ y Z κ δ c v o F ↔ ((∃ a ∈ C.classes, approximation_hypotheses_valuation_definitions.up a = 0) ∧ main_hypothesis ζ y) ∧
      Submodule.span algebraic_closure_Q_galois_stabilizer_arithmetic (Set.range C.value) = Submodule.span algebraic_closure_Q_galois_stabilizer_arithmetic ((fun b l => C.table l b) '' {b | C.class_determinant_divisibility b}) ∧
      (∀ u, (∀ l, ∑ μ, u μ * ∏ a, C.value (μ a) l = 0) ↔ u ∈ Submodule.span algebraic_closure_Q_galois_stabilizer_arithmetic {Q | Q ∈ C.triple_from_pair}) ∧
      (∀ l, approximation_hypotheses_valuation_definitions.up l = 0 → ∀ i, C.value i l = C.origin i) ∧ C.cover_structure K (2 * φ δ) ∧ C.good_table_structure K (3 * φ δ) := by
  classical
  subst e
  have mul (q : ℕ) [q.AtLeastTwo] : φ (OfNat.ofNat q * δ) = OfNat.ofNat q * φ δ := by rw [map_mul, map_ofNat]
  have ne (q : ℕ) [q.AtLeastTwo] : OfNat.ofNat q * δ ≠ 0 := fun o =>
    mul_ne_zero (OfNat.ofNat_ne_zero q) ((map_ne_zero_iff φ h.injective).2 δ₀) ((mul q).symm.trans (o ▸ map_zero φ))
  have it (q : ℕ) [q.AtLeastTwo] : IsIntegral ℤ (φ (OfNat.ofNat q * δ)) :=
    mul q ▸ (isIntegral_natCast q).mul int
  have : NeZero (16 * k * scaled_tower_exponent_bound g k) := ⟨by
    unfold scaled_tower_exponent_bound tower_exponent_bound_matrix_quadratic_forms
    positivity⟩
  refine and_congr .rfl (and_congr ((rank_eq_iff_same_span h.injective).trans (Eq.congr_right ?_)) (and_congr ?_
    (and_congr (forall₃_congr fun _ _ _ => h.injective.eq_iff.symm) ?_)))
  · rw [← span_conditional_range_eq_image]
    refine congrArg (Submodule.span algebraic_closure_Q_galois_stabilizer_arithmetic <| Set.range ·) (funext fun b => funext fun l => ?_)
    rw [Function.comp_apply, apply_ite φ, map_zero, ite_apply]
    exact ite_congr rfl (fun _ => rfl) fun _ => rfl
  · refine Iff.trans (by simp) ((orthogonal_complement_rank_characterization h.injective (A := F)
      (A' := fun l μ => ∏ a, v (μ a) l)).trans ?_)
    simp only [computable_structure_def, map_prod, Function.comp_apply, List.mem_ofFn']
    rfl
  simp only [h.weight_function_equiv_under_ring_hom index_map_injective_solution_search_encoding (ne _) (it _), h.integral_ratio_equivalence hκ (ne _) (it _), mul,
    predicate_equivalence_span_image φ fun _ => congruence_iff_lattice_translation, scaled_index_predicate_transfer]
  simp only [congruence_iff_lattice_translation, zero_add]
  refine ⟨fun ⟨a, b, d⟩ => ⟨⟨a, fun l x hx t e i i' => (d l x hx i i').1 t e⟩, fun l hl => ?_,
    fun l x hx t e i i' => (d l x hx i i').2 t e⟩, fun ⟨a, b⟩ => ⟨a.distance_is_little_o, ?_, fun l x hx i i' =>
      ⟨fun t e => a.fixed l x hx t e i i', fun t e => b.fixed l x hx t e i i'⟩⟩⟩
  · simpa only [computable_structure_def, zero_up_implies_table_constancy ζ y hl] using b
  · simpa only [computable_structure_def, zero_up_implies_table_constancy ζ y (l := (0 : extended_index_type_sieve_bilinear_intersection_axioms _ (16 * k * scaled_tower_exponent_bound g k))) rfl] using
      b.distance_is_little_o 0 rfl

theorem main_solution_predicate.valid (a : main_solution_predicate k ζ y Z κ δ c v o F) (k₀ : k ≠ 0) (nine : 9 ∣ k)
    (bounded_degree_polynomial_representation_height_integrality_etal : (∀ i, φ (o i) ∈ K) ∧ ∀ i μ, φ (F i μ) ∈ K) (exists_prime_set_bounding_discriminant : ∀ z ∈ K, p_adic_galois_invariance ν z)
    (unit : ∀ (p : ℕ) [Fact p.Prime] (ι : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p), ν < p → ‖ι (2 * φ δ)‖ = 1) :
    (computable_structure_def φ ζ y c v o F).good_hypotheses K ν ∧ (computable_structure_def φ ζ y c v o F).cover_structure K (2 * φ δ) ∧
      (computable_structure_def φ ζ y c v o F).good_table_structure K (3 * φ δ) := by
  obtain ⟨⟨zero, null⟩, finite_rank_spanning_set, kernel, origin, two, three⟩ := (cover_conditions_equivalence h hκ δ₀ int k₀ rfl).1 a
  refine ⟨⟨k₀, zero, null.gauss_sum_injective_transfer (thue_bound_le_siegel_bound g (by omega)) (Dvd.dvd.mul_right (by omega) _)
    (dvd_mul_right _ _) h.injective, finite_rank_spanning_set, kernel, ⟨bounded_degree_polynomial_representation_height_integrality_etal.1, List.forall_mem_ofFn_iff.2 bounded_degree_polynomial_representation_height_integrality_etal.2⟩,
    fun l hl => ⟨origin l hl, fun b b' e => congrArg φ ?_⟩, fun a b p _ ι hp => two.distance_is_little_o a b p ι (unit p ι hp),
    fun l a ha t e i i' p _ ι γ hp fr => two.fixed l a ha t e i i' p ι
      ⟨γ, fun z hz => exists_prime_set_bounding_discriminant z hz p ι γ hp fr⟩ (unit p ι hp) fr⟩, two, three⟩
  rw [zero_up_implies_table_constancy ζ y hl, scaled_lift_map_definition, scaled_lift_map_definition, e, smul_smul]
  congr 2
  rw [scaled_tower_exponent_bound, Nat.mul_div_cancel_left _ (by omega), eq_comm, Nat.div_eq_iff_eq_mul_right (by decide) ⟨_, by
    rw [show 16 * k = 8 * (2 * k) by omega, mul_assoc]⟩]
  ring

theorem cover_conditions_imply_main (null : main_hypothesis ζ y) (valid : (computable_structure_def φ ζ y c v o F).good_hypotheses K ν)
    (two : (computable_structure_def φ ζ y c v o F).cover_structure K (2 * φ δ)) (three : (computable_structure_def φ ζ y c v o F).good_table_structure K (3 * φ δ)) :
    main_solution_predicate k ζ y Z κ δ c v o F := by
  exact (cover_conditions_equivalence h hκ δ₀ int valid.ne_zero rfl).2 ⟨⟨valid.zero_mem, null⟩, valid.finite_rank_spanning_set, valid.kernel,
    fun l hl => (valid.zero l hl).1, two, three⟩

end matrix_quadratic_forms_2.solution_search_encoding
