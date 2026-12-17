import Proofs.factorization_ring_construction
import Proofs.factorial_bound_search
import Proofs.computable_classification_abelian
import Proofs.quadratic_form_isogeny
import Proofs.number_field_table_property
import Proofs.good_reduction_search
import Proofs.computable_root_solver

namespace matrix_quadratic_forms_2.solution_search_encoding

open galois_stabilizer_spec factorial_growth_bounds_and_computability Finset Module

variable {n : ℕ} {K : field_structure_def} {β : Basis (Fin n) ℚ K}

theorem unique_witness_existence {s g k q d : ℕ} {f : Fin (s + 1) → ℤ} {Z : Finset (short_element_data f)} {κ : Fin n → short_element_data f}
    {L : Finset (configuration_type_solution_search_encoding n g k f)} (h : ∀ x ∈ L, ∀ y ∈ L, ∀ A : proper_integral_group_object_galois_stabilizer_arithmetic K, cone_lift_structure (x.2.2.mv_to_adjoin β) A →
      (related_configurations Z κ q d x y ↔ cone_lift_structure (y.2.2.mv_to_adjoin β) A)) (A : proper_integral_group_object_galois_stabilizer_arithmetic K) :
    ((∃ x ∈ L, cone_lift_structure (x.2.2.mv_to_adjoin β) A) → ∃ w ∈ minimal_related_set Z κ q d L, cone_lift_structure (w.mv_to_adjoin β) A) ∧
      ∀ w ∈ minimal_related_set Z κ q d L, ∀ w' ∈ minimal_related_set Z κ q d L, cone_lift_structure (w.mv_to_adjoin β) A → cone_lift_structure (w'.mv_to_adjoin β) A → w = w' := by
  classical
  simp only [minimal_related_set, mem_image, mem_filter]
  refine ⟨fun ⟨x, hx⟩ => ?_, ?_⟩
  · obtain ⟨y, hy, least⟩ := exists_min_image {x ∈ L | cone_lift_structure (x.2.2.mv_to_adjoin β) A} (·.2.2.encode_2) ⟨x, mem_filter.2 hx⟩
    rw [mem_filter] at hy
    exact ⟨_, ⟨y, ⟨hy.1, fun z hz l => least z (mem_filter.2 ⟨hz, (h y hy.1 z hz A hy.2).1 l⟩)⟩, rfl⟩, hy.2⟩
  · rintro _ ⟨x, ⟨hx, p⟩, rfl⟩ _ ⟨y, ⟨hy, p'⟩, rfl⟩ a b
    exact solution_encoding_type.is_injective_solution_search_encoding_2 ((p y hy ((h x hx y hy A a).2 b)).antisymm (p' x hx ((h y hy x hx A b).2 a)))

variable [NumberField K] {T : Fin n → Matrix (Fin n) (Fin n) ℤ} {δ : Fin n → ℚ}

theorem main_classification_theorem_solution_search_encoding (table : ∀ i j, β i * β j = ∑ k, T i k j • β k) (δ₀ : δ ≠ 0) (int : IsIntegral ℤ (encode_2 β δ))
    {b g ν q d k H : ℕ} {Q : ℕ → ℕ} {D W : ℕ → ℕ → ℕ} (complete : bounded_degree_isogeny_statement (fun _ => b + n) D)
    (submodule_family_from_aux : curve_existence_statement (fun _ => b + n) Q W) (hg : g ≤ b) (hν : height_bound_formula_solution_search_encoding T δ b = ν) (hq : Q ν = q) (q₀ : q ≠ 0)
    (nine : 9 ∣ q) (hd : D ν q = d) (hk : q * q * (degree_bound_formula_matrix_quadratic_forms_3 g q d).factorial = k)
    (hH : W ν k + 2 * scaled_tower_exponent_bound g k ^ 2 = H) {out} (eq : optimal_solution_union (solution_finset T δ g k q d H (dim_param_b_definition T H)) = out) :
    (∀ w ∈ out, ∃ A : proper_integral_group_object_galois_stabilizer_arithmetic K, dim A = g ∧ cover_structure b (encode_2 β δ) A ∧ cone_lift_structure (w.mv_to_adjoin β) A) ∧ ∀ A : proper_integral_group_object_galois_stabilizer_arithmetic K,
      (dim A = g → cover_structure b (encode_2 β δ) A → ∃ w ∈ out, cone_lift_structure (w.mv_to_adjoin β) A) ∧
        ∀ w ∈ out, ∀ w' ∈ out, cone_lift_structure (w.mv_to_adjoin β) A → cone_lift_structure (w'.mv_to_adjoin β) A → w = w' := by
  have k₀ : k ≠ 0 := hk ▸ by positivity
  replace nine : 9 ∣ k := hk ▸ (nine.mul_right _).mul_right _
  obtain ⟨s, f, κ, ζ, φ, real, hκ, short, root, e⟩ := construction_of_ring_and_primitive_root (δ := δ) (q := q) table k₀
    (le_add_self.trans hH.le) (number_field_table_property table H) d
  obtain rfl := e.symm.trans eq
  obtain ⟨sound, all⟩ := main_existence_and_uniqueness (g := g) (ζ := ζ) table δ₀ int k₀ nine hk.dvd (hν ▸ element_satisfies_property table)
    (fun p _ ι l => (padic_norm_unit_at_large_prime table δ₀ int p ι (hν.trans_lt l)).2) real hκ short
  have deg : finrank ℚ K ≤ min (b + n) ν := by
    rw [finrank_eq_card_basis β, Fintype.card_fin, ← hν, height_bound_formula_solution_search_encoding]
    omega
  have field_sum_sq_bound := (discriminant_bound_solution_search_encoding table).trans hν.le
  have above {A : proper_integral_group_object_galois_stabilizer_arithmetic K} (good : cover_structure b (encode_2 β δ) A) : bounded_rank_property (b + n) ν A := ⟨good.1.trans le_self_add,
    fun w E l => good.2 w E (padic_norm_unit_at_large_prime table δ₀ int _ E.e (hν.trans_lt l)).1⟩
  have good_pair_to_element (x) (hx : x ∈ role_composition_with_sign_type g k κ q T δ H (dim_param_b_definition T H) ζ) : ∃ (c : _) (A : proper_integral_group_object_galois_stabilizer_arithmetic K), x.absolute_value_bounds φ β c ∧
      c.good_hypotheses K ν ∧ c.approximation_conditions_one_point_action_gl_transform (φ ζ) q (degree_bound_formula_matrix_quadratic_forms_3 g q d) ∧ c.chamber_condition A ∧ dim A = g ∧ cover_structure b (encode_2 β δ) A :=
    have ⟨c, map_4, valid, two, three, deep⟩ := sound x hx
    have ⟨A, dim, h_dim_3, _⟩ := valid.existence_of_dim_g_field_with_property
    ⟨c, A, map_4, valid, deep, h_dim_3, dim, dim.trans_le hg, (good_reduction_equiv_norm_condition int valid nine h_dim_3).1 ⟨two, three⟩⟩
  have key := unique_witness_existence (β := β) (Z := root_set f (dim_param_b_definition T H)) (κ := κ) (q := q) (d := d) fun x hx y hy A p => by
    obtain ⟨c, A₀, map_4, valid, deep, a, -, good⟩ := good_pair_to_element x hx
    obtain ⟨c', B₀, has_deriv_at_from_fderiv_nonvanishing_interpolation, valid', h_valid_bound, a', -⟩ := good_pair_to_element y hy
    have i := map_4.2.2 A₀ a
    have i' := has_deriv_at_from_fderiv_nonvanishing_interpolation.2.2 B₀ a'
    exact (real.consistency_equivalence hκ map_4 has_deriv_at_from_fderiv_nonvanishing_interpolation).trans ⟨fun l => (i'.satisfaction_downward_closed (main_theorem_statement_holds_matrix_quadratic_forms K _ _ _ _ _ _ _ _ _ _ _ _ _ valid
      valid' deep h_valid_bound a a' l)).satisfaction_downward_closed (p.implies_matrix_quadratic_forms_3 i), fun p' => hd ▸ complete K ν _ _ _ _ _ _ _ _ _ _ _ _ _
        deg field_sum_sq_bound (hg.trans le_self_add) (above good) valid valid' deep h_valid_bound a a'
          ((p'.satisfaction_downward_closed (i.implies_matrix_quadratic_forms_3 p)).implies_matrix_quadratic_forms_3 i')⟩
  refine ⟨fun w hw => ?_, fun A => ⟨fun dim good => (key A).1 ?_, (key A).2⟩⟩
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 hw
    obtain ⟨c, A, map_4, -, -, a, dim, good⟩ := good_pair_to_element x (mem_filter.1 hx).1
    exact ⟨A, dim, good, map_4.2.2 A a⟩
  · subst dim hq
    obtain ⟨m, c, valid, small, a, deep⟩ := submodule_family_from_aux K ν A k _ _ (hν ▸ Nat.le_add_left 2 _) deg field_sum_sq_bound (above good) k₀
      hk.dvd root
    have le := le_self_add.trans hH.le
    obtain ⟨two, three⟩ := (good_reduction_equiv_norm_condition int valid nine a).2 good.2
    exact (all m c valid two three deep ⟨small.1.trans le, fun z hz => (small.2 z hz).imp fun P r =>
      ⟨r.1, r.2.1.trans le, fun i => (r.2.2.1 i).trans le, r.2.2.2⟩⟩).imp fun x r => ⟨r.1, r.2 A a⟩

theorem main_approximation_conjecture_holds : main_approximation_conjecture_solution_search_encoding := by
  intro e C h K _ n β T table δ b δ₀ int
  have s (ν) : existence_property_with_lattice_matrix (b + n) ν (bounding_function_b_n_E (b + n) ν (composed_bound_function_matrix_quadratic_forms e C (b + n))) :=
    existence_from_bound (enumeration_satisfies_coverage h) (second_factor_divides_scaled_enumeration e) le_rfl
  have key (g) (hg : g ∈ range (b + 1)) := main_classification_theorem_solution_search_encoding table δ₀ int (diophantine_representation_via_shifted_formula s).implies_power_four_construction (factorial_product_bound_solution_search_encoding s)
    (mem_range_succ_iff.1 hg) rfl rfl (Nat.factorial_ne_zero _) (nine_divides_factorial _ _) rfl rfl rfl rfl
  simp only [candidate_finset_from_functions, candidate_solution_finset_solution_search_encoding_2, mem_biUnion]
  refine ⟨fun x ⟨g, hg, hx⟩ => ((key g hg).1 x hx).imp fun _ => And.right, fun A good => ?_,
    fun x ⟨g, hg, hx⟩ y ⟨g', hg', hy⟩ A B a b i => ?_⟩
  · have hg := mem_range_succ_iff.2 good.1
    exact (((key _ hg).2 A).1 rfl good).imp fun x r => ⟨⟨_, hg, r.1⟩, r.2⟩
  · obtain ⟨A₀, rfl, -, p⟩ := (key g hg).1 x hx
    obtain ⟨B₀, dim, -, p'⟩ := (key g' hg').1 y hy
    obtain rfl := ((p.implies_matrix_quadratic_forms_3 a).dim_eq_under_morphism.trans (i.dim_eq_under_morphism.trans (b.implies_matrix_quadratic_forms_3 p').dim_eq_under_morphism)).trans dim
    exact ((key _ hg).2 A).2 x hx y hy a (b.satisfaction_downward_closed i)

end matrix_quadratic_forms_2.solution_search_encoding
