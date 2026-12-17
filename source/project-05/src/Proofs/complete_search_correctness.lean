import Proofs.posdef_conjugation_isomorphism
import Proofs.binomial_coefficient_product
import Proofs.hilbert_irreducibility_lift
import Proofs.enumeration_correctness
import Proofs.quasi_isometry_covering
import Proofs.integral_discriminant_bound_2
import Proofs.matrix_table_height_bound

open multivariate_polynomial_homogeneous.galois_scheme_definitions
namespace matrix_quadratic_forms.solution_search_encoding

open factorial_growth_bounds_and_computability Finset Module

variable {n : ℕ} {K : intermediate_field_Q_galois_scheme_definitions} {β : Basis (Fin n) ℚ K}

theorem unique_witness_in_filtered_set {s g k q d : ℕ} {f : Fin (s + 1) → ℤ} {Z : Finset (short_element_data f)} {κ : Fin n →
    short_element_data f}
    {L : Finset (configuration_type_solution_search_encoding n g k f)} (h : ∀ x ∈ L, ∀ y ∈ L, ∀ A : proper_integral_group_obj K,
      compatibility_condition_algebraic_height_bounds_5 (x.2.2.mv_to_adjoin β) A →
      (equivalence_relation_solution_search_encoding Z κ q d x y ↔ compatibility_condition_algebraic_height_bounds_5 (y.2.2.mv_to_adjoin β) A)) (A : proper_integral_group_obj K) :
    ((∃ x ∈ L, compatibility_condition_algebraic_height_bounds_5 (x.2.2.mv_to_adjoin β) A) → ∃ w ∈ minimal_related_set Z κ q d L, compatibility_condition_algebraic_height_bounds_5 (w.mv_to_adjoin β) A) ∧
      ∀ w ∈ minimal_related_set Z κ q d L, ∀ w' ∈ minimal_related_set Z κ q d L, compatibility_condition_algebraic_height_bounds_5 (w.mv_to_adjoin β) A →
        compatibility_condition_algebraic_height_bounds_5 (w'.mv_to_adjoin β) A → w = w' := by
  classical
  simp only [minimal_related_set, mem_image, mem_filter]
  refine ⟨fun ⟨x, hx⟩ => ?_, ?_⟩
  · obtain ⟨y, hy, least⟩ :=
      exists_min_image {x ∈ L | compatibility_condition_algebraic_height_bounds_5 (x.2.2.mv_to_adjoin β) A} (·.2.2.encode_2) ⟨x, mem_filter.2 hx⟩
    rw [mem_filter] at hy
    exact ⟨_, ⟨y, ⟨hy.1, fun z hz l => least z (mem_filter.2 ⟨hz, (h y hy.1 z hz A hy.2).1 l⟩)⟩,
      rfl⟩, hy.2⟩
  · rintro _ ⟨x, ⟨hx, p⟩, rfl⟩ _ ⟨y, ⟨hy, p'⟩, rfl⟩ a b
    exact solution_encoding_type.is_injective_solution_search_encoding_2 ((p y hy ((h x hx y hy A a).2 b)).antisymm
      (p' x hx ((h y hy x hx A b).2 a)))

variable [NumberField K] {T : Fin n → Matrix (Fin n) (Fin n) ℤ} {δ : Fin n → ℚ}

theorem complete_search_output_correctness (table : ∀ i j, β i * β j = ∑ k, T i k j • β k) (δ₀ : δ ≠ 0)
    (int : IsIntegral ℤ (encode_2 β δ))
    {b g ν q d k H : ℕ} {Q : ℕ → ℕ} {D W : ℕ → ℕ → ℕ} (complete : conditional_paired_set_existence (fun _ => b + n) D)
    (setoid_ker_on_subset : existence_with_height_bound_matrix_quadratic_forms (fun _ => b + n) Q W) (hg : g ≤ b) (hν : diophantine_bound T δ b = ν)
      (hq : Q ν = q) (q₀ : q ≠ 0)
    (nine : 9 ∣ q) (hd : D ν q = d) (hk : q * q * (degree_bound_formula_matrix_quadratic_forms_3 g q d).factorial = k)
    (hH : W ν k + 2 * scaled_tower_exponent_bound g k ^ 2 = H) {out}
      (eq : fin_prefix_set (root_of_unity_finset T δ g k q d H (dim_param_b_definition T H)) = out) :
    (∀ w ∈ out, ∃ A : proper_integral_group_obj K, topological_krull_dim A = g ∧ cover_condition b (encode_2 β δ) A ∧
      compatibility_condition_algebraic_height_bounds_5 (w.mv_to_adjoin β) A) ∧ ∀ A : proper_integral_group_obj K,
      (topological_krull_dim A = g → cover_condition b (encode_2 β δ) A → ∃ w ∈ out, compatibility_condition_algebraic_height_bounds_5 (w.mv_to_adjoin β) A) ∧
        ∀ w ∈ out, ∀ w' ∈ out, compatibility_condition_algebraic_height_bounds_5 (w.mv_to_adjoin β) A → compatibility_condition_algebraic_height_bounds_5 (w'.mv_to_adjoin β) A → w = w' := by
  have k₀ : k ≠ 0 := hk ▸ by positivity
  replace nine : 9 ∣ k := hk ▸ (nine.mul_right _).mul_right _
  obtain ⟨s, f, κ, ζ, φ, real, hκ, short, root, e⟩ := hilbert_irreducibility_construction (δ := δ) (q := q) table k₀
    (le_add_self.trans hH.le) (matrix_table_height_bound table H) d
  obtain rfl := e.symm.trans eq
  obtain ⟨sound, all⟩ :=
    hilbert_irreducibility_main_solution_search_encoding (g := g) (ζ := ζ) table δ₀ int k₀ nine hk.dvd (hν ▸ threshold_diophantine_galois_triviality table)
    (fun p _ ι l => (padic_norm_one_below_prime table δ₀ int p ι (hν.trans_lt l)).2) real hκ short
  have deg : finrank ℚ K ≤ min (b + n) ν := by
    rw [finrank_eq_card_basis β, Fintype.card_fin, ← hν, diophantine_bound]
    omega
  have abbrev_polynomial_in_X := (discriminant_bound_via_embeddings table).trans hν.le
  have above {A : proper_integral_group_obj K} (good : cover_condition b (encode_2 β δ) A) : bounded_degree_property_matrix_quadratic_forms (b + n) ν A :=
    ⟨good.1.trans le_self_add,
    fun w E l => good.2 w E (padic_norm_one_below_prime table δ₀ int _ E.e (hν.trans_lt l)).1⟩
  have good_pair_to_element (x) (hx : x ∈ bounded_solution_finset g k κ q T δ H (dim_param_b_definition T H) ζ) :
    ∃ (c : _) (A : proper_integral_group_obj K), x.absolute_value_bounds φ β c ∧
      c.good_hypotheses K ν ∧ c.approximation_conditions_one_point_action_gl_transform (φ ζ) q (degree_bound_formula_matrix_quadratic_forms_3 g q d) ∧ c.character_origin_condition A ∧ topological_krull_dim A = g ∧
        cover_condition b (encode_2 β δ) A :=
    have ⟨c, map_4, valid, two, three, deep⟩ := sound x hx
    have ⟨A, dim, h_dim_4, _⟩ := valid.shafarevich_from_lattice_data
    ⟨c, A, map_4, valid, deep, h_dim_4, dim, dim.trans_le hg,
      (integral_norm_equiv_congruence_condition int valid nine h_dim_4).1 ⟨two, three⟩⟩
  have key := unique_witness_in_filtered_set (β := β) (Z := root_set_of_polynomial f (dim_param_b_definition T H)) (κ := κ) (q := q)
    (d := d) fun x hx y hy A p => by
    obtain ⟨c, A₀, map_4, valid, deep, a, -, good⟩ := good_pair_to_element x hx
    obtain ⟨c', B₀, has_deriv_at_from_fderiv_nonvanishing_interpolation, valid', h_valid_bound, a', -⟩ := good_pair_to_element y hy
    have i := map_4.2.2 A₀ a
    have i' := has_deriv_at_from_fderiv_nonvanishing_interpolation.2.2 B₀ a'
    exact (real.consistency_equivalence hκ map_4 has_deriv_at_from_fderiv_nonvanishing_interpolation).trans ⟨fun l =>
      (i'.membership_sub_abelian_group (main_implication_2 K _ _ _ _ _ _ _ _ _ _ _ _ _ valid
      valid' deep h_valid_bound a a' l)).membership_sub_abelian_group (p.isogeny_from_kernel_and_action i), fun p' =>
        hd ▸ complete K ν _ _ _ _ _ _ _ _ _ _ _ _ _
        deg abbrev_polynomial_in_X (hg.trans le_self_add) (above good) valid valid' deep h_valid_bound a a'
          ((p'.membership_sub_abelian_group (i.isogeny_from_kernel_and_action p)).isogeny_from_kernel_and_action i')⟩
  refine ⟨fun w hw => ?_, fun A => ⟨fun dim good => (key A).1 ?_, (key A).2⟩⟩
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 hw
    obtain ⟨c, A, map_4, -, -, a, dim, good⟩ := good_pair_to_element x (mem_filter.1 hx).1
    exact ⟨A, dim, good, map_4.2.2 A a⟩
  · subst dim hq
    obtain ⟨m, c, valid, small, a, deep⟩ :=
      setoid_ker_on_subset K ν A k _ _ (hν ▸ Nat.le_add_left 2 _) deg abbrev_polynomial_in_X (above good) k₀
      hk.dvd root
    have le := le_self_add.trans hH.le
    obtain ⟨two, three⟩ := (integral_norm_equiv_congruence_condition int valid nine a).2 good.2
    exact (all m c valid two three deep ⟨small.1.trans le, fun z hz => (small.2 z hz).imp fun P r =>
      ⟨r.1, r.2.1.trans le, fun i => (r.2.2.1 i).trans le, r.2.2.2⟩⟩).imp fun x r => ⟨r.1, r.2 A a⟩

theorem main_result_32 : enumeration_correctness_property := by
  intro e C h K _ n β T table δ b δ₀ int
  have s (ν) : modular_form_existence_property (b + n) ν (aux_bne_expression (b + n) ν (composed_bound_function_matrix_quadratic_forms e C (b + n))) :=
    modular_form_existence_from_growth (bounded_by_constructed_function h) (divisibility_of_constructed_function e) le_rfl
  have key (g) (hg : g ∈ range (b + 1)) :=
    complete_search_output_correctness table δ₀ int (bounded_sequence_implies_approximation s).condition_implies_4pow_variant (binomial_coefficient_product s)
    (mem_range_succ_iff.1 hg) rfl rfl (Nat.factorial_ne_zero _) (nine_divides_factorial _ _) rfl rfl rfl
      rfl
  simp only [candidate_finset_from_functions, candidate_solution_finset_solution_search_encoding_2, mem_biUnion]
  refine ⟨fun x ⟨g, hg, hx⟩ => ((key g hg).1 x hx).imp fun _ => And.right, fun A good => ?_,
    fun x ⟨g, hg, hx⟩ y ⟨g', hg', hy⟩ A B a b i => ?_⟩
  · have hg := mem_range_succ_iff.2 good.1
    exact (((key _ hg).2 A).1 rfl good).imp fun x r => ⟨⟨_, hg, r.1⟩, r.2⟩
  · obtain ⟨A₀, rfl, -, p⟩ := (key g hg).1 x hx
    obtain ⟨B₀, dim, -, p'⟩ := (key g' hg').1 y hy
    obtain rfl :=
      ((p.isogeny_from_kernel_and_action a).torsion_data_dim_unfold.trans (i.torsion_data_dim_unfold.trans (b.isogeny_from_kernel_and_action p').torsion_data_dim_unfold)).trans dim
    exact ((key _ hg).2 A).2 x hx y hy a (b.membership_sub_abelian_group i)

end matrix_quadratic_forms.solution_search_encoding
