import Proofs.bounded_dependence_structure
import Proofs.minimal_variety_hull

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.derivation_basis_structure
open Matrix Set almost_complex_lattice_automorphic.good_tuple_structure_polynomial_representation_and_determinant_solvers almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.transfer_structure_congruence.subspace_data_structure MvPolynomial
open automorphic_forms.complex_factorization (separation_iff_pointwise filter_set_subset_of_base)
open matrix_quadratic_form_bounds.F (theta_specialization level_relation)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level shift_le_out)
variable {D' : data_bundle_almost_complex_lattice_automorphic} {κ : Type} [Fintype κ] {θ : vec_2 D'.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} {δ r : ℕ}

variable (θ δ) in
def excluded_index (y : Fin r → vec_2 D'.n ℝ) : Set (vec_2 D'.n ℝ) := {p ∈ {p ∈ D'.X | cyclic_vector_property_cartan_subalgebra_spectral θ δ (Fin.cons p y : Fin (r + 1) → _)} |
  ¬ level_relation D'.X θ D'.neighborhood_set_construction {p ∈ D'.X | cyclic_vector_property_cartan_subalgebra_spectral θ δ (Fin.cons p y : Fin (r + 1) → _)} p}
variable (v : p_adic_data_structure) (zp : main_subgroup_property) (fb : pushout_property) (B : D'.Base 3 θ 𝒯)
include v zp fb B
theorem lift_equiv (t : ℕ) : ∀ (D : data_bundle_almost_complex_lattice_automorphic) (π : Fin r → vec_2 D.n ℝ → vec_2 D'.n ℝ) 𝓕, (∀ l, structure_morphism D D' (π l)) → OpSubgroupStructure D (D.tag_of 3) 𝓕 →
    ∀ Z, matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 D.X 𝓕 Z → ∃ Y c, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X 𝓕 Y ∧ ¬ Z ⊆ Y ∧ ∀ x ∈ Z, x ∉ Y →
      (D.sd x : ℤ) < matrix_quadratic_form_bounds.F.codimension_irreducible_component_dimension_3 D.X 𝓕 D.is_toric_image_set Z + t → bounded_separated_set_def θ c (excluded_index θ δ fun l => π l x) := by
  induction t with
  | zero => exact fun D π 𝓕 _ a Z z => (a.identity_lift_in_equivalence_class v zp z).imp fun Y y => ⟨0, y.1, y.2.1, fun x u w k =>
      absurd (y.2.2 x u w) (by simpa using k)⟩
  | succ t ih =>
    intro D π 𝓕 p a Z z
    obtain ⟨E, e, h⟩ := prime_span_is_prime D D'
    have b := compatible_structure_canonical_family v (arithmetic_condition_from_level_orbit_closure_and_subspace_codimension v.lv ((v.fintype_index E).1 3 three_pos))
    have a' := compatible_structure_from_base v B
    have n0 : ¬ Z ⊆ ∅ := fun l => z.2.1.ne_empty (subset_empty_iff.1 l)
    have c0 := (v.n1 _ _ _ b.n).1 _ _ (filter_product_combination h v (product_relation_base h v) a a' b z.1 (V := D'.X) ⟨∅, empty_subset _, by simp⟩)
      (fiber_set_is_measure_zero v B b (δ := δ) (π := Fin.cons (fun z i => z (e (.inr i))) fun l z => π l fun i => z (e (.inl i)))
        (Fin.cases (at_4 v h).2 fun l => (p l).comp (at_4 v h).1))
    have q : ∀ x y, (fun l => (Fin.cons (fun z i => z (e (.inr i))) fun l z => π l fun i => z (e (.inl i)) :
        Fin (r + 1) → vec_2 E.n ℝ → vec_2 D'.n ℝ) l (vec_concat e x y)) = Fin.cons y fun l => π l x := fun x y =>
      funext (Fin.cases (sumElimReindex_inr_recovers_xprime _ _) fun l => congrArg (π l) (sumElimReindex_inl_recovers_x _ _))
    by_contra H
    obtain ⟨W, l, w, k⟩ := perturbed_point v.n1 b.n (T := fun W => ∃ Y c, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X 𝓕 Y ∧ ¬ Z ⊆ Y ∧ ∀ x ∈ Z, x ∉ Y →
      (D.sd x : ℤ) < matrix_quadratic_form_bounds.F.codimension_irreducible_component_dimension_3 D.X 𝓕 D.is_toric_image_set Z + (t + 1 : ℕ) → bounded_separated_set_def θ c (excluded_index θ δ (fun l => π l x) ∩ fiber_set_bounded_dependence_structure e x W))
      ⟨∅, 0, a.n.empty, n0, fun _ _ _ _ => of_forall_bounded_dependence_structure fun _ u => u.2.elim⟩
      (fun _ _ _ ⟨Y, c, one_le_y_x, y2, h_zero_set_cover⟩ ⟨Y', c', integer_matrix_one, total_scale, power_p_minus_one_in_closure⟩ l => ⟨_, _, a.n.union _ _ one_le_y_x integer_matrix_one,
        fun m => (z.2.2 _ _ one_le_y_x integer_matrix_one m).elim y2 total_scale, fun x u w k => ((h_zero_set_cover x u (not_or.1 w).1 k).add_union_x (power_p_minus_one_in_closure x u (not_or.1 w).2 k)).mono
          fun _ s => (l s.2).imp (And.intro s.1) (And.intro s.1)⟩) c0
      fun ⟨Y, c, one_le_y_x, y2, h_zero_set_cover⟩ => H ⟨Y, c, one_le_y_x, y2, fun x u w k => (h_zero_set_cover x u w k).mono fun y s => ⟨s, mem_pair_set_iff.2 ⟨u, s.1.1⟩,
        (product_domain_iff h x y).2 ⟨filter_set_subset_of_base z.1 u, s.1.1⟩, (congrArg (cyclic_vector_property_cartan_subalgebra_spectral θ δ) (q x y)).mpr s.1.2⟩⟩
    have w_is_grade_zero : ¬ W ⊆ ∅ := fun l => w.2.1.ne_empty (subset_empty_iff.1 l)
    obtain ⟨m, c, W', f1, f2, l_fixes_vector_c, bracket_mul_vec_commute_phi, bracket_c_a_zero⟩ := dimension_decomposition_step v B a h b w fb z fun x y u => (mem_pair_set_iff.1 (l u).1).1
    have m0 : m ≠ 0 := fun o => k W' f1 f2 ⟨∅, c, a.n.empty, n0, fun x _ _ _ => (bracket_c_a_zero o x).mono inter_subset_right⟩
    obtain ⟨Y, c', one_le_y_x, y2, h_zero_set_cover⟩ := ih E (fun l z => π l fun i => z (e (.inl i))) _ (fun l => (p l).comp (at_4 v h).1) b W w
    refine k _ (b.n.union _ _ f1 one_le_y_x) (fun m => (w.2.2 _ _ f1 one_le_y_x m).elim f2 y2) ⟨∅, c', a.n.empty, n0, fun x _ _ d =>
      of_forall_bounded_dependence_structure fun y u => ?_⟩
    obtain ⟨F, g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result⟩ := bracket_mul_vec_commute_phi x y ⟨u.2.1, (not_or.1 u.2.2).1⟩
    have s := construct_submodule_family v B a h b w (Z := Z) (V := {p ∈ D'.X | cyclic_vector_property_cartan_subalgebra_spectral θ δ (Fin.cons p fun l => π l x : Fin (r + 1) → _)})
      (fun Y one_le_y_x y2 => by_contra fun h_zero_set_cover => k ∅ b.n.empty w_is_grade_zero ⟨Y, 0, one_le_y_x, h_zero_set_cover, fun x _ o _ =>
      of_forall_bounded_dependence_structure fun y u => (o (y2 x y u.2.1)).elim⟩) g1 g2 eta2_over_eta3_cubed (fun s i => ⟨filter_set_subset_of_base g1.1 i,
        (congrArg (cyclic_vector_property_cartan_subalgebra_spectral θ δ) (q x s)).mp (l (eta2_over_eta3_cubed s i)).2.2⟩) (by omega) (by omega) u.1.2
    have := h_zero_set_cover _ u.2.1 (not_or.1 u.2.2).2 (by omega)
    simp only [sumElimReindex_inl_recovers_x] at this
    exact this.mono inter_subset_left
theorem height_bind_le (δ r : ℕ) : ∃ c, ∀ y : Fin r → vec_2 D'.n ℝ, (∀ l, y l ∈ D'.X) → bounded_separated_set_def θ c (excluded_index θ δ y) := by
  obtain ⟨D, π, p, o⟩ := nat_poly_bound_growth_bound_predicates v D' r
  have a := compatible_structure_canonical_family v (arithmetic_condition_from_level_orbit_closure_and_subspace_codimension v.lv ((v.fintype_index D).1 3 three_pos))
  by_contra H
  obtain ⟨Z, -, z, k⟩ := perturbed_point v.n1 a.n (T := fun W => ∃ c, ∀ x ∈ W, bounded_separated_set_def θ c (excluded_index θ δ fun l => π l x)) (V := D.X) ⟨0, nofun⟩
    (fun _ _ _ ⟨c, y⟩ ⟨c', z⟩ l => ⟨c + c', fun x u => (l u).elim (fun s => (y x s).le le_self_add) fun s => (z x s).le le_add_self⟩)
    ⟨∅, empty_subset _, by simp⟩ fun ⟨c, y⟩ => H ⟨c, fun s u => let ⟨x, i, j⟩ := o s u; j ▸ y x i⟩
  obtain ⟨Y, c, one_le_y_x, y2, h_zero_set_cover⟩ := lift_equiv v zp fb B (δ := δ) (D.n + 1) D π _ p a Z z
  refine k Y one_le_y_x y2 ⟨c, fun x u => h_zero_set_cover x u.1 u.2 ?_⟩
  obtain ⟨T, t⟩ := (a.snd v).2 Z z
  have := dim_monotone_in_subspace v.n1 a.n t.1.2
  have : D.sd x ≤ D.n := (Nat.div_le_self _ _).trans ((Submodule.finrank_le _).trans (Module.finrank_fin_fun ℝ).le)
  rw [codim_relative_least_subspace v.n1 a.n t]
  omega
theorem few_optimal_unfold (δ : ℕ) : ∃ c, ∀ V, involutive_structure D'.X θ δ V → bounded_separated_set_def θ c {p ∈ V | ¬ level_relation D'.X θ D'.neighborhood_set_construction V p} := by
  obtain ⟨μ, h⟩ := relation_image_theta_series_lie_algebra (X := D'.X) (θ := θ) δ
  choose c k using height_bind_le v zp fb B δ
  refine ⟨(Finset.range (μ + 1)).sup c, fun V u => ?_⟩
  obtain ⟨r, l, y, a, rfl⟩ := h V u
  exact (k r y a).le (Finset.le_sup (Finset.mem_range_succ_iff.2 l))

end almost_complex_lattice_automorphic.derivation_basis_structure
