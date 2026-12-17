import Proofs.subgroup_projection_pairing
import Proofs.homogeneous_variety_dim

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.derivation_basis_structure
open Matrix Set almost_complex_lattice_automorphic.good_tuple_structure_polynomial_representation_and_determinant_solvers almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.transfer_structure_congruence.subspace_data_structure MvPolynomial
open automorphic_forms.complex_factorization (separation_iff_pointwise filter_set_subset_of_base)
open matrix_quadratic_form_bounds.F (theta_specialization level_relation)

section
variable {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {𝓕 : Set (A → ℂ)} {c c' δ : ℕ} {V V' : Set A}
theorem bounded_separated_set_def.mono (h : bounded_separated_set_def θ c V) (l : V' ⊆ V) : bounded_separated_set_def θ c V' := fun S a => h S (a.trans l)
theorem bounded_separated_set_def.le (h : bounded_separated_set_def θ c V) (l : c ≤ c') : bounded_separated_set_def θ c' V := fun S a b => (h S a b).trans l
theorem of_forall_bounded_dependence_structure (h : ∀ p ∈ V, bounded_separated_set_def θ c V) : bounded_separated_set_def θ c V := fun S a =>
  S.eq_empty_or_nonempty.elim (fun z _ => by simp [z]) fun ⟨p, u⟩ => h p (a u) S a
theorem bounded_separated_set_def.add_union_x (h : bounded_separated_set_def θ c V) (h' : bounded_separated_set_def θ c' V') : bounded_separated_set_def θ (c + c') (V ∪ V') := fun S a b => by
  classical
  rw [← Finset.card_filter_add_card_filter_not (s := S) (· ∈ V)]
  have k := fun (P : A → Prop) p (u : p ∈ S.filter P) q (w : q ∈ S.filter P) => b p (Finset.mem_filter.1 u).1 q (Finset.mem_filter.1 w).1
  exact add_le_add (h _ (fun _ u => (Finset.mem_filter.1 u).2) (k _))
    (h' _ (fun _ u => (a (Finset.mem_filter.1 u).1).resolve_left (Finset.mem_filter.1 u).2) (by convert k fun p => p ∉ V))
theorem perturbed_point (n1 : matrix_quadratic_form_bounds.F.height_bound_implications) (n : matrix_quadratic_form_bounds.F.filter_structure_irreducible_component_dimension_3 X 𝓕) {T : Set A → Prop} (t0 : T ∅) (t1 : ∀ Y Z W, T Y → T Z → W ⊆ Y ∪ Z → T W)
    (v : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation X 𝓕 V) (h : ¬ T V) :
    ∃ W ⊆ V, matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W ∧ ∀ W', matrix_quadratic_form_bounds.F.ring_like_structure_on_relation X 𝓕 W' → ¬ W ⊆ W' → ¬ T (W \ W') := by
  obtain ⟨W, ⟨a, b, c⟩, m⟩ := n.wf {W | matrix_quadratic_form_bounds.F.ring_like_structure_on_relation X 𝓕 W ∧ W ⊆ V ∧ ¬ T W} ⟨V, v, subset_rfl, h⟩ fun _ u => u.1
  have k : ∀ Y, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation X 𝓕 Y → ¬ W ⊆ Y → T (W ∩ Y) := fun Y y z => by_contra fun t =>
    z ((m ⟨(n1 _ _ _ n).1 W Y a y, inter_subset_left.trans b, t⟩ inter_subset_left).trans inter_subset_right)
  exact ⟨W, b, ⟨a, nonempty_iff_ne_empty.2 fun z => c (z ▸ t0), fun Y Z y z l => by_contra fun t => c (t1 _ _ _
    (k Y y (not_or.1 t).1) (k Z z (not_or.1 t).2) fun p u => (l u).imp (And.intro u) (And.intro u))⟩,
    fun Y y z t => c (t1 _ _ _ (k Y y z) t (inter_union_diff W Y).ge)⟩
variable (θ δ) in
def cyclic_vector_property_cartan_subalgebra_spectral {r : ℕ} (y : Fin r → A) : Prop :=
  ∀ P : Fin r → MvPolynomial κ ℂ, (∀ i, (P i).IsHomogeneous δ) → (of fun i l => eval (θ (y l)) (P i)).det = 0
theorem relation_image_theta_series_lie_algebra [Fintype κ] (δ : ℕ) : ∃ μ : ℕ, ∀ V, involutive_structure X θ δ V → ∃ r ≤ μ, ∃ y : Fin r → A, (∀ l, y l ∈ X) ∧
    V = {p ∈ X | cyclic_vector_property_cartan_subalgebra_spectral θ δ (Fin.cons p y : Fin (r + 1) → A)} := by
  refine ⟨Module.finrank ℂ (restrictTotalDegree κ ℂ δ), fun V ⟨T, t, e⟩ => ?_⟩
  have extract_witness_from_existential_bounded_field_degree_framework : Module.finrank ℂ (restrictTotalDegree κ ℂ δ) ∈ upperBounds {r | ∃ y : Fin r → A, (∀ l, y l ∈ V) ∧ ¬ cyclic_vector_property_cartan_subalgebra_spectral θ δ y} := by
    rintro r ⟨y, -, d⟩
    obtain ⟨P, d⟩ := not_forall.1 d
    obtain ⟨p, d⟩ := Classical.not_imp.1 d
    simpa using (LinearIndependent.of_comp (v := fun i => (⟨P i, (mem_restrictTotalDegree _ _ _).2 (p i).totalDegree_le⟩ :
      restrictTotalDegree κ ℂ δ)) ((LinearMap.pi fun l => (aeval (θ (y l))).toLinearMap).comp (Submodule.subtype _))
      (linearIndependent_rows_of_det_ne_zero d)).fintype_card_le_finrank
  have m := Nat.sSup_mem (s := {r | ∃ y : Fin r → A, (∀ l, y l ∈ V) ∧ ¬ cyclic_vector_property_cartan_subalgebra_spectral θ δ y}) ⟨0, Fin.elim0, nofun, fun d => one_ne_zero (det_fin_zero.symm.trans (d Fin.elim0 nofun))⟩ ⟨_, extract_witness_from_existential_bounded_field_degree_framework⟩
  obtain ⟨y, a, d⟩ := id m
  refine ⟨_, extract_witness_from_existential_bounded_field_degree_framework m, y, fun l => (e.le (a l)).1, Subset.antisymm (fun p u => ⟨(e.le u).1, by_contra fun z =>
    (Nat.lt_succ_self _).not_ge (le_csSup ⟨_, extract_witness_from_existential_bounded_field_degree_framework⟩ ⟨_, Fin.cases u a, z⟩)⟩) fun p u => e.ge ⟨u.1, fun Q q => by_contra fun z =>
      d fun P w => ?_⟩⟩
  have := u.2 (Fin.cons Q P) (Fin.cases (t Q q) w)
  rw [det_succ_row_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun l _ => by simp [(e.le (a l)).2 Q q], add_zero] at this
  exact (mul_eq_zero.1 this).resolve_left (by simpa using z)
end

variable {D D' E : data_bundle_almost_complex_lattice_automorphic} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} {κ : Type} [Fintype κ] {θ : vec_2 D'.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)}
  {𝓕 : Set (vec_2 D.n ℝ → ℂ)} {𝓖 : Set (vec_2 E.n ℝ → ℂ)} {δ r : ℕ}
structure structure_morphism (D D' : data_bundle_almost_complex_lattice_automorphic) (π : vec_2 D.n ℝ → vec_2 D'.n ℝ) : Prop where
  mem : ∀ x ∈ D.X, π x ∈ D'.X
  product_height : ∀ f ∈ D'.tempered_analytic_functions, (fun x => f (π x)) ∈ D.tempered_analytic_functions
  eqv : ∀ γ ∈ D.tag_of 3, ∃ β ∈ D'.tag_of 3, ∀ x, π (multiplicative_action_instance γ x) = multiplicative_action_instance β (π x)
theorem structure_morphism.comp {π ρ} (a : structure_morphism D D' π) (b : structure_morphism E D ρ) : structure_morphism E D' fun z => π (ρ z) :=
  ⟨fun z u => a.mem _ (b.mem z u), fun f u => b.product_height _ (a.product_height f u), fun γ u =>
    let ⟨β, w, k⟩ := b.eqv γ u; (a.eqv β w).imp fun _ t => ⟨t.1, fun z => (congrArg π (k z)).trans (t.2 _)⟩⟩
variable (v : p_adic_data_structure)
include v
theorem at_4 (h : is_product_embedding e) : structure_morphism E D (fun z i => z (e (.inl i))) ∧ structure_morphism E D' fun z i => z (e (.inr i)) := by
  refine ⟨⟨fun z u => ?_, fun _ => left_inclusion_preserves_class h v.ch, fun γ u => ?_⟩, fun z u => ?_, fun _ => right_inclusion_preserves_class h v.ch, fun γ u => ?_⟩
  · obtain ⟨x, y, rfl⟩ := sumElimReindex_surjective e z
    exact (sumElimReindex_inl_recovers_x x y).symm ▸ ((product_domain_iff h x y).1 u).1
  · obtain ⟨α, a, β, -, rfl⟩ := (product_relation_base h v γ).1 u
    exact ⟨α, a, fun z => by obtain ⟨x, y, rfl⟩ := sumElimReindex_surjective e z; rw [action_pair_decompose, sumElimReindex_inl_recovers_x, sumElimReindex_inl_recovers_x]⟩
  · obtain ⟨x, y, rfl⟩ := sumElimReindex_surjective e z
    exact (sumElimReindex_inr_recovers_xprime x y).symm ▸ ((product_domain_iff h x y).1 u).2
  · obtain ⟨α, -, β, a, rfl⟩ := (product_relation_base h v γ).1 u
    exact ⟨β, a, fun z => by obtain ⟨x, y, rfl⟩ := sumElimReindex_surjective e z; rw [action_pair_decompose, sumElimReindex_inr_recovers_xprime, sumElimReindex_inr_recovers_xprime]⟩
theorem nat_poly_bound_growth_bound_predicates (D' : data_bundle_almost_complex_lattice_automorphic) (r : ℕ) : ∃ (D : data_bundle_almost_complex_lattice_automorphic) (π : Fin r → vec_2 D.n ℝ → vec_2 D'.n ℝ), (∀ l, structure_morphism D D' (π l)) ∧
    ∀ y : Fin r → vec_2 D'.n ℝ, (∀ l, y l ∈ D'.X) → ∃ x ∈ D.X, (fun l => π l x) = y := by
  induction r with
  | zero => exact ⟨D', Fin.elim0, nofun, fun _ _ => ⟨_, lift_to_extended_index D', funext nofun⟩⟩
  | succ r ih =>
    obtain ⟨D, π, a, b⟩ := ih
    obtain ⟨E, e, h⟩ := prime_span_is_prime D D'
    refine ⟨E, Fin.cons (fun z i => z (e (.inr i))) fun l z => π l fun i => z (e (.inl i)),
      Fin.cases (at_4 v h).2 fun l => (a l).comp (at_4 v h).1, fun y u => ?_⟩
    obtain ⟨x, w, k⟩ := b (fun l => y l.succ) fun l => u _
    exact ⟨_, (product_domain_iff h x _).2 ⟨w, u 0⟩, funext (Fin.cases (sumElimReindex_inr_recovers_xprime _ _) fun l => (congrArg (π l) (sumElimReindex_inl_recovers_x _ _)).trans (congrFun k l))⟩
variable (B : D'.Base 3 θ 𝒯) (a : OpSubgroupStructure D (D.tag_of 3) 𝓕)
include B a
theorem fiber_set_is_measure_zero {π : Fin r → vec_2 D.n ℝ → vec_2 D'.n ℝ} (p : ∀ l, structure_morphism D D' (π l)) :
    matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X 𝓕 {x ∈ D.X | cyclic_vector_property_cartan_subalgebra_spectral θ δ fun l => π l x} := by
  refine (a.cl _).2 ⟨separation_iff_pointwise.2 ⟨fun _ u => u.1, fun x u n => ?_⟩, closure_eq_invariant_set.2 fun γ g x u => ⟨group_action_preserves_subset v.lv g u.1, fun P w => ?_⟩⟩
  · obtain ⟨P, d⟩ := not_forall.1 fun z => n ⟨u, z⟩
    obtain ⟨w, d⟩ := Classical.not_imp.1 d
    refine ⟨fun x => (of fun i l => eval (θ (π l x)) (P i)).det, ?_, d, fun y t => t.2 P w⟩
    simp only [det_apply', of_apply]
    exact sum_preserves_S (R := product_height D) fun s _ => mul_mem (const_mem_bounded_diff_on _) (prod_preserves_S (R := product_height D) fun l _ => (p l).product_height _ (mvpoly_eval_mem_bounded_diff_on B.jet_implies _))
  · choose β b k using fun l => (p l).eqv γ g
    choose s _ t using fun l => (B.sep _ ((p l).mem x u.1) _ (group_action_preserves_subset v.lv (b l) ((p l).mem x u.1))).2 ⟨_, b l, rfl⟩
    simp only [k, t, fun i => homogeneous_eval_scalar_mul (w i)]
    exact (det_mul_row (fun l => s l ^ δ) _).trans (mul_eq_zero_of_right _ (u.2 P w))
variable (h : is_product_embedding e) (b : OpSubgroupStructure E (E.tag_of 3) 𝓖) {Z : Set (vec_2 D.n ℝ)} {W : Set (vec_2 E.n ℝ)} (w : matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 E.X 𝓖 W)
include h b w
theorem dimension_decomposition_step (fb : pushout_property) (z : matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 D.X 𝓕 Z) (l : ∀ x y, vec_concat e x y ∈ W → x ∈ Z) :
    ∃ (m c : ℕ) (W' : Set (vec_2 E.n ℝ)), matrix_quadratic_form_bounds.F.ring_like_structure_on_relation E.X 𝓖 W' ∧ ¬ W ⊆ W' ∧ matrix_quadratic_form_bounds.F.dim E.X 𝓖 W ≤ matrix_quadratic_form_bounds.F.dim D.X 𝓕 Z + m ∧
      (∀ x y, vec_concat e x y ∈ W \ W' → ∃ F, matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 D'.X (theta_specialization θ) F ∧ y ∈ F ∧ (∀ t ∈ F, vec_concat e x t ∈ W) ∧
        m ≤ matrix_quadratic_form_bounds.F.dim D'.X (theta_specialization θ) F) ∧ (m = 0 → ∀ x, bounded_separated_set_def θ c {y | vec_concat e x y ∈ W \ W'}) := by
  obtain ⟨_, η, 𝒰, B'⟩ := v.mul_e2_eq_self D 3 three_pos dvd_rfl
  have e1 := a.e.symm.trans (compatible_structure_from_base v B').e
  have e2 := b.e.symm.trans (b.congr fun W => (v.main_result_function_class_preservation_and_block_diagonal_maps D D' E e h 3 _ _ η 𝒰 θ 𝒯 three_pos dvd_rfl B' B W).symm).e
  unfold matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 at z w
  unfold matrix_quadratic_form_bounds.F.dim matrix_quadratic_form_bounds.F.irreducible_chain_indices matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3
  rw [e1] at z ⊢
  rw [e2] at w ⊢
  exact fb _ _ _ _ _ _ _ _ (vec_concat e) η θ _ 𝒰 𝒯 B'.model B.model (sumElimReindex_surjective e) (fun x y => ⟨product_domain_iff h x y, tensor_product_evaluation_formula η θ⟩) Z W z w l
theorem construct_submodule_family {x y F V} (d : ∀ Y, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X 𝓕 Y → (∀ x y, vec_concat e x y ∈ W → x ∈ Y) → Z ⊆ Y)
    (f : matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 D'.X (theta_specialization θ) F) (u : y ∈ F) (l : F ⊆ fiber_set_bounded_dependence_structure e x W) (l' : F ⊆ V) (m : 1 ≤ matrix_quadratic_form_bounds.F.dim D'.X (theta_specialization θ) F)
    (m' : matrix_quadratic_form_bounds.F.dim E.X 𝓖 W ≤ matrix_quadratic_form_bounds.F.dim D.X 𝓕 Z + matrix_quadratic_form_bounds.F.dim D'.X (theta_specialization θ) F) (j : ¬ level_relation D'.X θ D'.neighborhood_set_construction V y) :
    E.sd (vec_concat e x y) + matrix_quadratic_form_bounds.F.codimension_irreducible_component_dimension_3 D.X 𝓕 D.is_toric_image_set Z < D.sd x + matrix_quadratic_form_bounds.F.codimension_irreducible_component_dimension_3 E.X 𝓖 E.is_toric_image_set W := by
  have a' := compatible_structure_from_base v B
  obtain ⟨T, t⟩ := (b.snd v).2 W w
  obtain ⟨G, g, rfl, k⟩ := mem_open_map_mul h v (product_relation_base h v) a' b t.1.1 f (fun _ s => t.1.2 (l s)) u
  have i := a.p_lifts_to_ring _ _ (L.strong_implies_weak_condition (first_component_preserves_property h g))
  have matrix_right_inverse := codimension_dim_inequality (X := D.X) (𝓕 := 𝓕) (orbit_closure_of_point_orbit_is_arithmetic (first_component_preserves_property h g)) (d _ i.1.1 fun p q s => by
    obtain ⟨γ, c, z, o, s⟩ := t.1.2 s
    obtain ⟨α, c', β, -, rfl⟩ := (product_relation_base h v γ).1 c
    obtain ⟨p', q', rfl⟩ := sumElimReindex_surjective e z
    rw [action_pair_decompose] at s
    exact ⟨α, c', p', ⟨((product_domain_iff h _ _).1 o.1).1, mem_span_proj_first_iff_exists.2 ⟨_, (congrArg (· ∈ real_span_lie G) (sum_embedding_sub _ _ _ _)).mp o.2⟩⟩, ((sum_embedding_injective _ _ _ _).1 s).1⟩)
  have n := (second_component_preserves_property h g).1
  obtain ⟨matrix_left_inverse, unit_shift_lemma⟩ := (v.lie_algebra_decomp D' _ y).2 n
  have pair_four_eq_neg_2 := (v.le_H_plus_one_times_pi D' _ y (L.inter_simultaneous_diagonalization_lie n (L.strong_implies_weak_condition (L.projection_satisfies_relation n.1)))).2.2.2.2.2.2.1
  rw [data_bundle_almost_complex_lattice_automorphic.slice, L.complex_span_inf, inf_inf_distrib_right] at pair_four_eq_neg_2
  rw [data_bundle_almost_complex_lattice_automorphic.slice, data_bundle_almost_complex_lattice_automorphic.slice, pair_four_eq_neg_2] at unit_shift_lemma
  have K_difference_in_span := spectral_distortion_product_bound h g
  have o : ∀ p ∈ F, matrix_quadratic_form_bounds.F.dim D'.X (theta_specialization θ) (D'.neighborhood_set_construction p) = D'.sd p := fun p s =>
    (a'.p_lifts_to_ring _ p (L.strong_implies_weak_condition (L.projection_satisfies_relation (filter_set_subset_of_base f.1 s)))).2
  have bounded_isotropic_set_cardinality : ¬ D'.product_height (proj_second_component e G ⊔ D'.minimal_sub_object y) y ≤ D'.sd y + matrix_quadratic_form_bounds.F.dim D'.X (theta_specialization θ) F := fun z => j ⟨F, f, u, l', m, fun p s => by
    rw [o p s, o y u]
    exact ((a'.sd_bounded_by_dim v (orbit_closure_of_point_orbit_is_arithmetic matrix_left_inverse) (orbit_map_monotone (fun _ c => And.intro c.1 (L.real_span_mono.2 le_sup_left c.2)) (k s))).trans
      (a'.p_lifts_to_ring _ _ (L.strong_implies_weak_condition matrix_left_inverse)).2.le).trans z⟩
  rw [codim_relative_least_subspace v.n1 b.n t, (b.p_lifts_to_ring _ _ (L.strong_implies_weak_condition g)).2, discrete_spectrum_product_decomposition h g]
  rw [i.2] at matrix_right_inverse
  change matrix_quadratic_form_bounds.F.codimension_irreducible_component_dimension_3 D.X 𝓕 D.is_toric_image_set Z ≤ _ at matrix_right_inverse
  omega

end almost_complex_lattice_automorphic.derivation_basis_structure
