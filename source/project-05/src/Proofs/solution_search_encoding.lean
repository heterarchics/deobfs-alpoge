import Proofs.peak_norm_periodic_bounds
import Proofs.p_adic_integral_norm
import Proofs.matrix_rank_orthogonality
import Proofs.gaussian_sum_congruence
import Proofs.diophantine_lattice_search

open multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms.solution_search_encoding

variable {s n g k m j ν : ℕ} {f : Fin (s + 1) → ℤ} (φ : short_element_data f →+* algebraic_closure_Q_galois_scheme_definitions) (ζ : short_element_data f)
  (y : pair_of_fin_functions (Fin g) (scaled_tower_exponent_bound g k) → short_element_data f) (c : Finset (pair_of_fin_functions (Fin g) k))
  (v : Fin m → pair_of_fin_functions (Fin g) (16 * k * scaled_tower_exponent_bound g k) → short_element_data f) (o : Fin m → short_element_data f)
  (F : Fin j → (Fin (tower_exponent_bound_matrix_quadratic_forms g (16 * k)) → Fin m) → short_element_data f)

noncomputable def transfer_structure_instance_solution_search_encoding : construction_data_structure_matrix_quadratic_forms g k m where
  classes := c
  table l b := φ (scaled_lattice_point_evaluation k ζ y l b)
  eval_quadratic_form_on_lattice b := φ (scaled_lattice_point_evaluation k ζ y (0 : pair_of_fin_functions (Fin g) 1) b)
  value i := φ ∘ v i
  origin := φ ∘ o
  triple_from_pair := List.ofFn fun i => φ ∘ F i

private theorem span_if_predicate_eq_image {ι W : Type} [AddCommGroup W] [Module algebraic_closure_Q_galois_scheme_definitions W] (p : ι →
    Prop) [DecidablePred p] (u : ι → W) :
    Submodule.span algebraic_closure_Q_galois_scheme_definitions (Set.range fun i => if p i then u i else 0) = Submodule.span algebraic_closure_Q_galois_scheme_definitions
      (u '' {i | p i}) := by
  refine le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => ?_))
    (Submodule.span_mono (Set.image_subset_iff.2 fun i hi => ⟨i, ite_eq_left hi⟩))
  split_ifs with hi
  exacts [Submodule.subset_span ⟨i, hi, rfl⟩, zero_mem _]

private theorem range_eq_image_under_predicate_equiv {ι : Type} {p q : ι → Prop} [DecidablePred p] (e : ∀ i, p i ↔
    q i) {z : ι →
    short_element_data f} {δ u : algebraic_closure_Q_galois_scheme_definitions} :
    p_adic_approximation_property_matrix_quadratic_forms δ u (Set.range fun i => φ (if p i then z i else 0)) ↔
      p_adic_approximation_property_matrix_quadratic_forms δ u ((fun i => φ (z i)) '' {i | q i}) := by
  refine forall₄_congr fun _ _ ι _ => ⟨?_, fun ⟨_, ⟨i, hi, e'⟩, k⟩ =>
    ⟨_, ⟨i, (congrArg φ (ite_eq_left ((e i).2 hi))).trans e'⟩, k⟩⟩
  rintro ⟨_, ⟨i, rfl⟩, k⟩
  by_cases hi : p i
  · exact ⟨_, ⟨i, (e i).1 hi, (congrArg φ (ite_eq_left hi)).symm⟩, k⟩
  · simp [hi] at k

private theorem is_injective_solution_search_encoding_3 {r : ℕ} :
    Function.Injective (pair_to_nat_via_fin_equiv (g := g) (r := r)) :=
  Fin.val_injective.comp ((finFunctionFinEquiv.prodCongr finFunctionFinEquiv).trans
    finProdFinEquiv).injective

private theorem coset_condition_iff_forall_shift {r : ℕ} {a l : (Fin g → ℤ) × (Fin g → ℤ)} {p : Prop} :
    (sub_module_monotone_structure (r * k) l (r • a) → p) ↔ ∀ t, l = r • (a + k • t) → p := by
  simp only [congruence_iff_lattice_translation, forall_exists_index, smul_add, mul_smul]

private theorem bilinear_form_zero_index_invariance {r t : ℕ} {l : pair_of_fin_functions (Fin g) t} (hl : pair_nat_to_int_cast l = 0)
    (b : pair_of_fin_functions (Fin g) r) :
    scaled_lattice_point_evaluation k ζ y l b = scaled_lattice_point_evaluation k ζ y (0 : pair_of_fin_functions (Fin g) 1) b := by
  rw [scaled_lattice_point_evaluation, hl]
  rfl

variable {φ ζ y c v o F} {Z : Finset (short_element_data f)} (h : ring_aut_extension_structure Z φ) {K : intermediate_field_Q_galois_scheme_definitions}
    [NumberField K]
  {β : Module.Basis (Fin n) ℚ K} {κ : Fin n → short_element_data f} (hκ : ∀ i, φ (κ i) = β i) {δ : short_element_data f}
    (δ₀ : δ ≠ 0)
  (int : IsIntegral ℤ (φ δ))
include h hκ δ₀ int

theorem characterization_solution_search_encoding (k₀ : k ≠ 0) {C : construction_data_structure_matrix_quadratic_forms g k m} (e : C = transfer_structure_instance_solution_search_encoding φ ζ y c v o F) :
    complex_algebraic_independence_condition k ζ y Z κ δ c v o F ↔ ((∃ a ∈ C.classes, pair_nat_to_int_cast a = 0) ∧ composite_hypothesis_on_root_and_rank ζ y) ∧
      Submodule.span algebraic_closure_Q_galois_scheme_definitions (Set.range C.value) = Submodule.span algebraic_closure_Q_galois_scheme_definitions ((fun b l =>
        C.table l b) '' {b | C.class_divisibility_condition b}) ∧
      (∀ u, (∀ l, ∑ μ, u μ * ∏ a, C.value (μ a) l = 0) ↔
        u ∈ Submodule.span algebraic_closure_Q_galois_scheme_definitions {Q | Q ∈ C.triple_from_pair}) ∧
      (∀ l, pair_nat_to_int_cast l = 0 → ∀ i, C.value i l = C.origin i) ∧ C.cover_condition K (2 * φ δ) ∧
        C.table_class_structure K (3 * φ δ) := by
  classical
  subst e
  have mul (q : ℕ) [q.AtLeastTwo] : φ (OfNat.ofNat q * δ) = OfNat.ofNat q * φ δ := by
    rw [map_mul, map_ofNat]
  have ne (q : ℕ) [q.AtLeastTwo] : OfNat.ofNat q * δ ≠ 0 := fun o =>
    mul_ne_zero (OfNat.ofNat_ne_zero q) ((map_ne_zero_iff φ h.injective).2 δ₀)
      ((mul q).symm.trans (o ▸ map_zero φ))
  have it (q : ℕ) [q.AtLeastTwo] : IsIntegral ℤ (φ (OfNat.ofNat q * δ)) :=
    mul q ▸ (isIntegral_natCast q).mul int
  have : NeZero (16 * k * scaled_tower_exponent_bound g k) := ⟨by
    unfold scaled_tower_exponent_bound tower_exponent_bound_matrix_quadratic_forms
    positivity⟩
  refine and_congr .rfl (and_congr ((rank_eq_iff_same_span h.injective).trans (Eq.congr_right ?_))
    (and_congr ?_
    (and_congr (forall₃_congr fun _ _ _ => h.injective.eq_iff.symm) ?_)))
  · rw [← span_if_predicate_eq_image]
    refine congrArg (Submodule.span algebraic_closure_Q_galois_scheme_definitions <| Set.range ·) (funext fun b => funext fun l => ?_)
    rw [Function.comp_apply, apply_ite φ, map_zero, ite_apply]
    exact ite_congr rfl (fun _ => rfl) fun _ => rfl
  · refine Iff.trans (by simp) ((orthogonality_span_characterization h.injective (A := F)
      (A' := fun l μ => ∏ a, v (μ a) l)).trans ?_)
    simp only [transfer_structure_instance_solution_search_encoding, map_prod, Function.comp_apply, List.mem_ofFn']
    rfl
  simp only [h.algebraic_independence_equiv is_injective_solution_search_encoding_3 (ne _) (it _),
    h.equivalence_of_relations_via_basis hκ (ne _) (it _), mul,
    range_eq_image_under_predicate_equiv φ fun _ => congruence_iff_lattice_translation, coset_condition_iff_forall_shift]
  simp only [congruence_iff_lattice_translation, zero_add]
  refine ⟨fun ⟨a, b, d⟩ => ⟨⟨a, fun l x hx t e i i' => (d l x hx i i').1 t e⟩, fun l hl => ?_,
    fun l x hx t e i i' => (d l x hx i i').2 t e⟩, fun ⟨a, b⟩ => ⟨a.distance_is_little_o, ?_, fun l x hx i i' =>
      ⟨fun t e => a.fixed l x hx t e i i', fun t e => b.fixed l x hx t e i i'⟩⟩⟩
  · simpa only [transfer_structure_instance_solution_search_encoding, bilinear_form_zero_index_invariance ζ y hl] using b
  · simpa only [transfer_structure_instance_solution_search_encoding,
      bilinear_form_zero_index_invariance ζ y (l := (0 : pair_of_fin_functions _ (16 * k * scaled_tower_exponent_bound g k))) rfl] using
      b.distance_is_little_o 0 rfl

theorem complex_algebraic_independence_condition.valid (a : complex_algebraic_independence_condition k ζ y Z κ δ c v o F) (k₀ : k ≠ 0) (nine : 9 ∣ k)
    (bounded_degree_polynomial_representation_height_integrality_etale_results : (∀ i, φ (o i) ∈ K) ∧ ∀ i μ, φ (F i μ) ∈ K) (unramified_at_good_places : ∀ z ∈ K,
      fixed_by_ring_autos_mod_p ν z)
    (unit : ∀ (p : ℕ) [Fact p.Prime] (ι : algebraic_closure_Q_galois_scheme_definitions →+* PadicAlgCl p), ν < p → ‖ι (2 * φ δ)‖ = 1) :
    (transfer_structure_instance_solution_search_encoding φ ζ y c v o F).good_hypotheses K ν ∧ (transfer_structure_instance_solution_search_encoding φ ζ y c v o F).cover_condition K (2 * φ δ) ∧
      (transfer_structure_instance_solution_search_encoding φ ζ y c v o F).table_class_structure K (3 * φ δ) := by
  obtain ⟨⟨zero, null⟩, y_bound_implies_integral, kernel, origin, two, three⟩ := (characterization_solution_search_encoding h hκ δ₀ int k₀ rfl).1 a
  refine ⟨⟨k₀, zero, null.ring_hom_preserves_gaussian_sum (g_le_solution_search_encoding g (by omega)) (Dvd.dvd.mul_right (by
    omega) _)
    (dvd_mul_right _ _) h.injective, y_bound_implies_integral, kernel,
      ⟨bounded_degree_polynomial_representation_height_integrality_etale_results.1, List.forall_mem_ofFn_iff.2 bounded_degree_polynomial_representation_height_integrality_etale_results.2⟩,
    fun l hl => ⟨origin l hl, fun b b' e => congrArg φ ?_⟩, fun a b p _ ι hp =>
      two.distance_is_little_o a b p ι (unit p ι hp),
    fun l a ha t e i i' p _ ι γ hp fr => two.fixed l a ha t e i i' p ι
      ⟨γ, fun z hz => unramified_at_good_places z hz p ι γ hp fr⟩ (unit p ι hp) fr⟩, two, three⟩
  rw [bilinear_form_zero_index_invariance ζ y hl, scaled_lattice_point_evaluation, scaled_lattice_point_evaluation, e, smul_smul]
  congr 2
  rw [scaled_tower_exponent_bound, Nat.mul_div_cancel_left _ (by omega), eq_comm, Nat.div_eq_iff_eq_mul_right (by
    decide) ⟨_, by
    rw [show 16 * k = 8 * (2 * k) by omega, mul_assoc]⟩]
  ring

theorem sufficiency (null : composite_hypothesis_on_root_and_rank ζ y) (valid : (transfer_structure_instance_solution_search_encoding φ ζ y c v o F).good_hypotheses K ν)
    (two : (transfer_structure_instance_solution_search_encoding φ ζ y c v o F).cover_condition K (2 * φ δ))
      (three : (transfer_structure_instance_solution_search_encoding φ ζ y c v o F).table_class_structure K (3 * φ δ)) :
    complex_algebraic_independence_condition k ζ y Z κ δ c v o F := by
  exact (characterization_solution_search_encoding h hκ δ₀ int valid.ne_zero rfl).2 ⟨⟨valid.zero_mem, null⟩, valid.y_bound_implies_integral,
    valid.kernel,
    fun l hl => (valid.zero l hl).1, two, three⟩

end matrix_quadratic_forms.solution_search_encoding
