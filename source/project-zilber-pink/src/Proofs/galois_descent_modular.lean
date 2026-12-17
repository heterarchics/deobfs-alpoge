import Proofs.ackermann_growth_bound_2
import Proofs.cofinite_growth_conclusion
import Proofs.graded_eigenspace_norm
import Proofs.admissible_transform_automorphic
import Proofs.connectedness_defect
import Proofs.automorphic_form_group_action

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.galois_descent_modular_forms
open Matrix Complex almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L automorphic_transfer_framework.good_tuple_structure_polynomial_representation_and_determinant_solvers Set
open automorphic_transfer_framework.analytic_path_structure (bound_predicate is_vanishing_on_set linear_combination_graded_complex_eigenspace)
open fast_growing_bounds_algebraic.B.separating_model_data (partition_data equivariance_data bounded_connected_decomposition)
open automorphic_forms.complex_factorization (separation_iff_pointwise minimal_condition)
open matrix_quadratic_form_bounds.F (theta_image_set)
variable {n : ℕ} {D : theta_structure_torus_fourier_theta_series n} {μ₀ μ : vec_2 n ℂ} {Γ Γ' N : Subgroup (gl_int n)} {γ : gl_int n} {k k' a a' b b' δ δ' i R : ℕ} {χ χ' : vec_2 n ℚ}
  {f f' : period_domain_seminorm_axiom_bundle D μ₀ → ℂ} {B B' : period_domain_seminorm_axiom_bundle D μ₀} {V : Set (vec_2 n ℂ)}

theorem transfer_covering_property {A : Type} {C S : Set A → Prop} {K K' : ℕ → Set A → Prop} {F F' : ℕ → ℕ} (φ ψ : ℕ → ℕ)
    (a : ∀ δ δ' V, φ δ ≤ δ' → K δ V → K' δ' V) (b : ∀ δ V, K' δ V → K (ψ δ) V) (l : ∀ x, x ≤ φ x) (h : bounded_connected_decomposition C S K F)
    (m : ∀ δ, φ (F (ψ δ)) ≤ F' δ) : bounded_connected_decomposition C S K' F' := fun V v => ⟨(h V v).1.elim fun δ k => ⟨_, a δ _ V le_rfl k⟩, fun δ k =>
  have := (h V v).2 _ (b δ V k)
  ⟨this.1, this.2.1.trans ((l _).trans (m δ)), fun W o => (this.2.2 W o).imp fun Z z => ⟨a _ _ Z (m δ) z.1, z.2⟩⟩⟩
theorem fintype_indexed_function_property {A κ : Type} [Fintype κ] (X : Set A) (θ : A → κ → ℂ) : minimal_condition X (matrix_quadratic_form_bounds.F.theta_specialization θ) := fun 𝒞 ne cl => by
  obtain ⟨_, ⟨W, w, rfl⟩, m⟩ := set_has_maximal_iff_noetherian.2 (inferInstance : IsNoetherian (MvPolynomial κ ℂ) (MvPolynomial κ ℂ))
    ((fun W => ⨅ x ∈ W, RingHom.ker (MvPolynomial.eval (θ x))) '' 𝒞) (ne.image _)
  refine ⟨W, w, fun Y y l x u => by_contra fun z => ?_⟩
  obtain ⟨_, ⟨_, P, -, -, rfl⟩, p, q⟩ := (separation_iff_pointwise.1 (cl Y y)).2 x ((separation_iff_pointwise.1 (cl W w)).1 u) z
  refine m _ ⟨Y, y, rfl⟩ (lt_of_le_not_ge (biInf_mono l) fun e => p ?_)
  exact (e.trans (biInf_le _ u)) (by simpa only [Submodule.mem_iInf, RingHom.mem_ker] using q)
def galois_descent_property_galois_descent_modular_forms : Prop := uniform_property_wrapper fun _ D μ₀ => ∀ Γ, galois_scheme_definitions D μ₀ Γ → minimal_condition (affine_set D μ₀) (eval_family_on_support D μ₀ Γ)
theorem galois_descent_under_hypotheses (mu : theta_series_lie_algebra.symmetric_sub_algebra_nonempty) (mul_e2_eq_self : divisibility_base_property) (emb : embedding_existence_automorphic_transfer_framework) (grp : ring_structure_axiom) (weight_ker_subgroup : gamma_function_space_inclusion) (aut : structural_axioms) (embed_to_r_vector : separation_and_eigenvalue_conditions) : galois_descent_property_galois_descent_modular_forms := fun n D μ₀ p Γ a => by
  obtain ⟨g, r, B, 𝔲, ⟨e⟩⟩ := emb n D μ₀ p
  obtain ⟨M, M0, h⟩ := tag_of (tag_of (grp n D μ₀ p g r B 𝔲 e) (weight_ker_subgroup g)) (mu g)
  obtain ⟨⟨⟨Γ₀, gp⟩, weight_ker_subgroup⟩, mu⟩ := h _ (mul_pos three_pos M0) (dvd_mul_left M 3)
  obtain ⟨𝒟⟩ := mu r 𝔲 e.witt_trunc_lift.1
  obtain ⟨_, θ, _, bs⟩ := mul_e2_eq_self B.D _ (mul_pos three_pos M0) (dvd_mul_right 3 M)
  obtain ⟨Λ, l, b, nm⟩ := (aut _ D μ₀ p).2.2 Γ Γ₀ a gp.1
  exact fun 𝒞 ne cl => (diophantine_union aut embed_to_r_vector p gp.1 b (l.trans inf_le_right) nm).minimal_condition_transfer (fun 𝒞 ne cl => fintype_indexed_function_property _ _ 𝒞 ne fun Y y =>
    weight_ker_subgroup r 𝔲 𝒟 (dvd_mul_right 3 M) B _ _ _ bs n D μ₀ e Γ₀ p gp Y (cl Y y)) 𝒞 ne fun Y y =>
      (((diophantine_union aut embed_to_r_vector p a b (l.trans inf_le_left) nm).cl Y).1 (cl Y y)).1

def height_bound_condition_valuation_equivalence_asymptotics (a b : ℕ) (χ : vec_2 n ℚ) : Prop := ∀ i, (χ i).den ∣ a ∧ |χ i| ≤ b
def theta_function_properties_trace_identities_and_valuation_bounds (Γ : Subgroup (gl_int n)) (a b : ℕ) (f : period_domain_seminorm_axiom_bundle D μ₀ → ℂ) : Prop :=
  ∃ k ≤ b, ∃ χ, f ∈ Submodule.span ℂ {F | ∃ χ', modular_form_structure D μ₀ Γ k χ' F ∧ is_vanishing_on_set D χ' χ ∧ height_bound_condition_valuation_equivalence_asymptotics a b χ'}
variable (D μ₀ Γ δ) in
def vanishing_set_function_family : Set (vec_2 n ℂ → ℂ) := {F | ∃ f : period_domain_seminorm_axiom_bundle D μ₀ → ℂ, theta_function_properties_trace_identities_and_valuation_bounds Γ δ.factorial δ f ∧ ∀ μ B, matrix_factorization_of_submodule D μ₀ μ B → (F μ = 0 ↔ f B = 0)}
variable (D μ₀ Γ δ) in
def K : Set (vec_2 n ℂ) → Prop := matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (affine_set D μ₀) (vanishing_set_function_family D μ₀ Γ δ)
theorem Q_to_B (q : ℚ) : (q.num.natAbs : ℚ) = |q| * q.den := by
  rw [Nat.cast_natAbs, Int.cast_abs, ← Rat.mul_den_eq_num, abs_mul, Nat.abs_cast]
theorem conjugate_height_bound (h : diophantine_approximation_bounds_7.rational_bounded_by δ χ) : height_bound_condition_valuation_equivalence_asymptotics δ.factorial δ χ := fun i => ⟨Nat.dvd_factorial (χ i).den_pos (h i).2,
  ((le_mul_of_one_le_right (abs_nonneg _) (Nat.one_le_cast.2 (χ i).den_pos)).trans_eq (Q_to_B _).symm).trans (Nat.cast_le.2 (h i).1)⟩
theorem height_bound_condition_valuation_equivalence_asymptotics.ht (h : height_bound_condition_valuation_equivalence_asymptotics δ.factorial δ χ) (l : (δ + 1).factorial ≤ δ') : diophantine_approximation_bounds_7.rational_bounded_by δ' χ := fun i =>
  have d := Nat.le_of_dvd δ.factorial_pos (h i).1
  ⟨(Nat.cast_le (α := ℚ).1 ((Q_to_B _).trans_le ((mul_le_mul (h i).2 (Nat.cast_le.2 d) (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans_eq
    (Nat.cast_mul _ _).symm))).trans ((Nat.mul_le_mul_right _ δ.le_succ).trans l), d.trans ((Nat.factorial_le δ.le_succ).trans l)⟩
theorem theta_function_properties_trace_identities_and_valuation_bounds.mono (h : theta_function_properties_trace_identities_and_valuation_bounds Γ a b f) (d : a ∣ a') (l : b ≤ b') : theta_function_properties_trace_identities_and_valuation_bounds Γ a' b' f :=
  let ⟨k, u, χ, s⟩ := h
  ⟨k, u.trans l, χ, Submodule.span_mono (by exact fun _ ⟨χ', x, y, z⟩ => ⟨χ', x, y, fun i => ⟨(z i).1.trans d, (z i).2.trans (Nat.cast_le.2 l)⟩⟩) s⟩
theorem theta_function_properties_trace_identities_and_valuation_bounds.map (s : theta_function_properties_trace_identities_and_valuation_bounds Γ a b f) (L : (period_domain_seminorm_axiom_bundle D μ₀ → ℂ) →ₗ[ℂ] (period_domain_seminorm_axiom_bundle D μ₀ → ℂ)) (h : ∀ k χ F, modular_form_structure D μ₀ Γ k χ F → modular_form_structure D μ₀ Γ' k χ (L F)) :
    theta_function_properties_trace_identities_and_valuation_bounds Γ' a b (L f) :=
  let ⟨k, u, χ, s⟩ := s
  ⟨k, u, χ, Submodule.mem_comap.1 (Submodule.span_le.2 (by exact fun _ ⟨χ', x, y⟩ => Submodule.subset_span ⟨χ', h _ _ _ x, y⟩) s)⟩
theorem generating_mul (g : modular_form_structure D μ₀ Γ k χ f) (g' : modular_form_structure D μ₀ Γ k' χ' f') : modular_form_structure D μ₀ Γ (k + k') (χ + χ') (f * f') :=
  have s := (analytic_path_structure.implies_graded_complex_eigenspace_2 (analytic_path_structure.implies_graded_complex_eigenspace_3 g)).mul (analytic_path_structure.implies_graded_complex_eigenspace_2 (analytic_path_structure.implies_graded_complex_eigenspace_3 g'))
  ⟨s.holo, fun μ B v => s.wt B ⟨μ, v⟩, fun γ c μ B v => congrArg₂ (· * ·) (g.inv γ c μ B v) (g'.inv γ c μ B v),
    fun t u μ B v => s.index t u B ⟨μ, v⟩, fun μ B v =>
      let ⟨_, c⟩ := g.bdd μ B v; let ⟨_, c'⟩ := g'.bdd μ B v; ⟨_, fun q t => norm_mul_le_of_le (c q t) (c' q t)⟩⟩
theorem theta_function_properties_trace_identities_and_valuation_bounds.mul (h : theta_function_properties_trace_identities_and_valuation_bounds Γ a b f) (h' : theta_function_properties_trace_identities_and_valuation_bounds Γ a b' f') : theta_function_properties_trace_identities_and_valuation_bounds Γ a (b + b') (f * f') := by
  obtain ⟨k, u, χ, s⟩ := h
  obtain ⟨k', u', χ', s'⟩ := h'
  refine ⟨k + k', add_le_add u u', χ + χ', Submodule.span_mono ?_ ((Submodule.span_mul_span _ _ _).le (Submodule.mul_mem_mul s s'))⟩
  rintro _ ⟨F, ⟨ψ, x, y, z⟩, F', ⟨ψ', x', y', z'⟩, rfl⟩
  exact ⟨_, generating_mul x x', fun t v => by rw [add_dotProduct, add_dotProduct, y t v, y' t v], fun i =>
    ⟨(Rat.add_den_dvd_lcm _ _).trans (Nat.lcm_dvd (z i).1 (z' i).1), (abs_add_le _ _).trans ((add_le_add (z i).2 (z' i).2).trans_eq
      (Nat.cast_add _ _).symm)⟩⟩
theorem spanning_one : theta_function_properties_trace_identities_and_valuation_bounds Γ a 0 (1 : period_domain_seminorm_axiom_bundle D μ₀ → ℂ) :=
  have s := analytic_path_structure.poly_degree_bound_structure.c (D := D) (μ₀ := μ₀) 1
  ⟨0, le_rfl, 0, Submodule.subset_span ⟨0, ⟨s.holo, fun μ B v => s.wt B ⟨μ, v⟩, fun _ _ _ _ _ => rfl, fun t u μ B v => s.index t u B ⟨μ, v⟩,
    fun _ _ _ => ⟨_, fun _ _ => (le_rfl : ‖(1 : ℂ)‖ ≤ _)⟩⟩, fun _ _ => rfl, fun _ => ⟨one_dvd _, by simp⟩⟩⟩
theorem integral_prod_2 {ι : Type} (s : Finset ι) {f : ι → period_domain_seminorm_axiom_bundle D μ₀ → ℂ} (h : ∀ i, theta_function_properties_trace_identities_and_valuation_bounds Γ a b (f i)) : theta_function_properties_trace_identities_and_valuation_bounds Γ a (s.card * b) (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using spanning_one
  | cons i s n e => rw [Finset.card_cons, Finset.prod_cons, add_one_mul, add_comm]; exact (h i).mul e
theorem theta_function_properties_trace_identities_and_valuation_bounds.c_vertex_element (h : theta_function_properties_trace_identities_and_valuation_bounds Γ a b f) : ∃ k ≤ b, ∃ (s : Finset (vec_2 n ℚ)) (g : vec_2 n ℚ → period_domain_seminorm_axiom_bundle D μ₀ → ℂ),
    (∀ χ ∈ s, height_bound_condition_valuation_equivalence_asymptotics a b χ ∧ modular_form_structure D μ₀ Γ k χ (g χ) ∧ ∀ χ' ∈ s, is_vanishing_on_set D χ χ') ∧ ∀ B, f B = ∑ χ ∈ s, g χ B := by
  classical
  obtain ⟨k, u, χ, h⟩ := h
  obtain ⟨m, c, F, rfl⟩ := Submodule.mem_span_set'.1 h
  choose ψ x y z using fun j => (F j).2
  refine ⟨k, u, Finset.univ.image ψ, fun χ B => ∑ j with ψ j = χ, (c j • (F j).1) B, fun χ v => ⟨?_, linear_combination_map_finsum _ fun j w => ?_, fun χ' v' t w => ?_⟩,
    fun B => (Finset.sum_apply _ _ _).trans (Finset.sum_fiberwise_of_maps_to (fun j w => Finset.mem_image_of_mem _ w) _).symm⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 v
    exact z j
  · obtain ⟨-, rfl⟩ := Finset.mem_filter.1 w
    simpa using linear_combination_graded_complex_eigenspace (x j) (x j) (c j) 0
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 v
    obtain ⟨j', -, rfl⟩ := Finset.mem_image.1 v'
    exact (y j t w).trans (y j' t w).symm
theorem cusp_forms_in_vanishing_set : diophantine_approximation_bounds_7.approximation_class_diophantine_approximation_bounds_8 D μ₀ Γ δ ⊆ vanishing_set_function_family D μ₀ Γ δ := fun _ ⟨k, u, s, g, x, y⟩ =>
  ⟨∑ χ ∈ s, g χ, ⟨k, u, s.eq_empty_or_nonempty.elim (fun e => ⟨0, by rw [e]; exact zero_mem _⟩) fun ⟨χ, v⟩ =>
    ⟨χ, sum_mem fun χ' w => Submodule.subset_span ⟨χ', (x χ' w).2.1, (x χ' w).2.2 χ v, conjugate_height_bound (x χ' w).1⟩⟩⟩,
      fun μ B v => (y μ B v).trans (by rw [Finset.sum_apply])⟩
theorem vanishing_set_increasing_delta (l : (δ + 1).factorial ≤ δ') : vanishing_set_function_family D μ₀ Γ δ ⊆ diophantine_approximation_bounds_7.approximation_class_diophantine_approximation_bounds_8 D μ₀ Γ δ' := fun _ ⟨_, h, y⟩ =>
  let ⟨k, u, s, g, x, e⟩ := h.c_vertex_element
  ⟨k, u.trans (δ.le_succ.trans ((Nat.self_le_factorial _).trans l)), s, g, fun χ v => ⟨(x χ v).1.ht l, (x χ v).2⟩,
    fun μ B v => (y μ B v).trans (by rw [e])⟩
theorem vanishing_set_monotone (l : δ ≤ δ') : vanishing_set_function_family D μ₀ Γ δ ⊆ vanishing_set_function_family D μ₀ Γ δ' := fun _ ⟨f, h, y⟩ => ⟨f, h.mono (Nat.factorial_dvd_factorial l) l, y⟩
theorem delta_family_subset_union : vanishing_set_function_family D μ₀ Γ δ ⊆ eval_family_on_support D μ₀ Γ := fun _ h =>
  let ⟨k, _, s, g, x, y⟩ := vanishing_set_increasing_delta le_rfl h; ⟨k, s, g, fun χ v => (x χ v).2, y⟩
theorem exists_delta_membership_galois_descent_modular_forms {F} (h : F ∈ eval_family_on_support D μ₀ Γ) : ∃ δ, F ∈ vanishing_set_function_family D μ₀ Γ δ := by
  obtain ⟨k, s, g, x, y⟩ := h
  obtain ⟨m, z⟩ := (((s ×ˢ Finset.univ).image fun p : _ × Fin n => max (p.1 p.2).num.natAbs (p.1 p.2).den).finite_toSet).bddAbove
  exact ⟨max k m, cusp_forms_in_vanishing_set ⟨k, le_max_left _ _, s, g, fun χ v => ⟨fun i => max_le_iff.1 ((z (Finset.mem_image_of_mem _
    (Finset.mk_mem_product v (Finset.mem_univ i)))).trans (le_max_right _ _)), x χ v⟩, y⟩⟩
theorem matrix_entry_bound_conjTranspose (h : minimal_condition (affine_set D μ₀) (eval_family_on_support D μ₀ Γ)) : partition_data (matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (affine_set D μ₀) (eval_family_on_support D μ₀ Γ)) (K D μ₀ Γ) := by
  refine ⟨fun ⟨T, t, e⟩ => ⟨T, t.trans delta_family_subset_union, e⟩, ?_, fun l ⟨T, t, e⟩ => ⟨T, t.trans (vanishing_set_monotone l), e⟩⟩
  rintro _ ⟨T, t, rfl⟩
  obtain ⟨_, ⟨δ, rfl⟩, m⟩ := h (range fun δ : ℕ => {μ ∈ affine_set D μ₀ | ∀ F ∈ T ∩ vanishing_set_function_family D μ₀ Γ δ, F μ = 0}) (range_nonempty _) (by
    rintro _ ⟨δ, rfl⟩
    exact ⟨_, inter_subset_left.trans t, rfl⟩)
  refine ⟨δ, _, inter_subset_right, Subset.antisymm (fun J a => ⟨a.1, fun f b => a.2 f b.1⟩) fun J a => ⟨a.1, fun f b => ?_⟩⟩
  obtain ⟨k, z⟩ := exists_delta_membership_galois_descent_modular_forms (t b)
  exact (m ⟨max δ k, rfl⟩ (fun J a => ⟨a.1, fun f b => a.2 f ⟨b.1, vanishing_set_monotone (le_max_left _ _) b.2⟩⟩) a).2 f ⟨b, vanishing_set_monotone (le_max_right _ _) z⟩

def map_submodule_by_linear (γ : gl_int n) : period_domain_seminorm_axiom_bundle D μ₀ → period_domain_seminorm_axiom_bundle D μ₀ := analytic_path_structure.map_submodule_by_linear (gl_int_to_matrix_R ℂ γ⁻¹)
theorem transitivity_of (γ β : gl_int n) (B : period_domain_seminorm_axiom_bundle D μ₀) : map_submodule_by_linear (γ * β) B = map_submodule_by_linear γ (map_submodule_by_linear β B) := by
  rw [map_submodule_by_linear, _root_.mul_inv_rev, gl_int_to_matrix_R_mul]; exact (analytic_path_structure.transitivity_of _ _).symm
theorem action_invariance_of_function (h : modular_form_structure D μ₀ Γ k χ f) (u : γ ∈ Γ) (v : matrix_factorization_of_submodule D μ₀ μ B) : f (map_submodule_by_linear γ B) = f B := h.inv _ (inv_mem u) μ B v
variable (c : bound_predicate D μ₀)
def H : Subgroup (gl_int n) where
  carrier := {γ | fixed_weight_structure D μ₀ γ}
  mul_mem' := fun {γ β} u v => show preserves_structure D μ₀ _ by rw [gl_int_to_matrix_R_mul]; exact (c.grp _ _ u v).1
  one_mem' := show preserves_structure D μ₀ _ by rw [gl_int_to_matrix_R_one]; exact ⟨by simp, by simp, by simp, by simp⟩
  inv_mem' := fun {γ} u => show preserves_structure D μ₀ _ by rw [← inv_eq_right_inv (gl_int_to_matrix_R_inv γ).1]; exact (c.grp _ _ u u).2
variable {c}
theorem apply_group_element_at_index (h : γ ∈ H c) (v : matrix_factorization_of_submodule D μ₀ μ B) : matrix_factorization_of_submodule D μ₀ (ac γ μ) (map_submodule_by_linear γ B) := fixed_weight_structure.apply_group_element_at_index (inv_mem h :) v
theorem relation_conjugation_transfer (h : γ ∈ H c) (m : ∀ β ∈ Γ', γ * β * γ⁻¹ ∈ Γ) (a : modular_form_structure D μ₀ Γ k χ f) : modular_form_structure D μ₀ Γ' k χ (f ∘ map_submodule_by_linear γ) :=
  ⟨a.holo.comp (fun B _ => (analytic_path_structure.left_multiply_analytic _ B).analyticWithinAt) fun _ ⟨_, v⟩ => ⟨_, apply_group_element_at_index h v⟩,
    fun _ _ v g d => (congrArg (f · * _) (analytic_path_structure.left_right_multiply_commute _)).trans (a.wt _ _ (apply_group_element_at_index h v) g d),
    fun β u _ B v => (congrArg f (show map_submodule_by_linear γ (map_submodule_by_linear β⁻¹ B) = map_submodule_by_linear (γ * β⁻¹ * γ⁻¹) (map_submodule_by_linear γ B) by
      rw [← transitivity_of, ← transitivity_of, inv_mul_cancel_right])).trans (action_invariance_of_function a (m _ (inv_mem u)) (apply_group_element_at_index h v)),
    fun s u _ B v => (congrArg f ((analytic_path_structure.transitivity_of _ _).trans ((congrArg (analytic_path_structure.map_submodule_by_linear · B) (fixed_weight_structure.nonunit_iff_valuation_lt_one (inv_mem h :) u).symm).trans
      (analytic_path_structure.transitivity_of _ _).symm))).trans (a.index s u _ _ (apply_group_element_at_index h v)),
    fun μ B v => (a.bdd μ B v).imp fun _ e b t => (congrArg (‖f ·‖) ((analytic_path_structure.transitivity_of _ _).trans (congrArg (analytic_path_structure.map_submodule_by_linear · B) (by
      rw [← real_complex_map_coe]; exact (Matrix.map_mul (f := ofRealHom)).symm)))).trans_le (e _ (c.grp _ _ t (inv_mem h :)).1)⟩
variable (c)
include c
theorem kernel_characterization_galois_descent_modular_forms : K D μ₀ Γ δ V ↔ V ⊆ affine_set D μ₀ ∧ ∀ y B, matrix_factorization_of_submodule D μ₀ y B → y ∉ V → ∃ f : period_domain_seminorm_axiom_bundle D μ₀ → ℂ, theta_function_properties_trace_identities_and_valuation_bounds Γ δ.factorial δ f ∧ f B ≠ 0 ∧
    ∀ x ∈ V, ∀ B', matrix_factorization_of_submodule D μ₀ x B' → f B' = 0 := by
  classical
  refine separation_iff_pointwise.trans (and_congr_right fun _ => ⟨fun h y B v z => ?_, fun h y u z => ?_⟩)
  · obtain ⟨F, ⟨f, s, e⟩, p, q⟩ := h y v.1 z
    exact ⟨f, s, mt (e y B v).2 p, fun x u B' w => (e x B' w).1 (q x u)⟩
  obtain ⟨B, v⟩ := c.ex y u
  obtain ⟨f, s, p, q⟩ := h y B v z
  obtain ⟨k, -, t, g, x, e⟩ := s.c_vertex_element
  refine ⟨fun μ => if ∀ B, matrix_factorization_of_submodule D μ₀ μ B → f B = 0 then 0 else 1, ⟨f, s, fun μ B u => ⟨fun e => by_contra fun z =>
    one_ne_zero ((if_neg fun y => z (y B u)).symm.trans e), fun z => if_pos fun B' u' => ?_⟩⟩,
    (if_neg fun y => p (y B v)).trans_ne one_ne_zero, fun x u => if_pos (q x u)⟩
  obtain ⟨w, d, rfl⟩ := c.two μ B' B u' u
  rw [e, ← Finset.sum_congr rfl fun χ v => (x χ v).2.1.wt μ B' u' w d, ← Finset.sum_mul]
  exact mul_eq_zero_of_left ((e _).symm.trans z) _
theorem action_preserves_membership (a : galois_scheme_definitions D μ₀ Γ) (h : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (affine_set D μ₀) (eval_family_on_support D μ₀ Γ) V) : theta_image_set ac Γ V ⊆ V :=
  fun _ ⟨_, u, x, v, e⟩ => (c.relation_image_theta_series_lie_algebra a h).le ⟨x, v, e ▸ box_eqv u x⟩
omit c in
theorem arithmetic_condition_from_level_orbit_closure_and_subspace_codimension (h : diophantine_approximation_bounds_7.witt_eval2_map_commute D μ₀ Γ i) : galois_scheme_definitions D μ₀ Γ := ⟨h.1, h.2.elim fun T k => ⟨T, T.finite_toSet, k.2⟩⟩
variable (nm : ∀ γ ∈ H c, ∀ β ∈ N, γ * β * γ⁻¹ ∈ N)
include nm
theorem kernel_preserved_under_H_action (h : γ ∈ H c) (v : K D μ₀ N δ V) : K D μ₀ N δ (ac γ '' V) := by
  rw [kernel_characterization_galois_descent_modular_forms c] at v ⊢
  refine ⟨forall_mem_image.2 fun x u => fixed_weight_structure.lift_zero_mem h (v.1 u), fun y B w z => ?_⟩
  obtain ⟨f, s, p, q⟩ := v.2 _ _ (apply_group_element_at_index (inv_mem h) w) fun u => z ⟨_, u, ac_inv γ⁻¹ y⟩
  exact ⟨_, s.map (LinearMap.funLeft ℂ ℂ (map_submodule_by_linear γ⁻¹)) fun _ _ _ => relation_conjugation_transfer (inv_mem h) (nm _ (inv_mem h)), p,
    forall_mem_image.2 fun x u B' w => q x u _ (ac_inv γ x ▸ apply_group_element_at_index (inv_mem h) w)⟩
theorem kernel_transfer_between_groups (h : diophantine_approximation_bounds_7.witt_eval2_map_commute D μ₀ N i) (l : Γ ≤ H c) (v : K D μ₀ N δ V) : K D μ₀ Γ (i ^ 2 * δ) (theta_image_set ac Γ V) := by
  have inv_apply_2 := action_preserves_membership c (arithmetic_condition_from_level_orbit_closure_and_subspace_codimension h) (v.imp fun T t => ⟨t.1.trans delta_family_subset_union, t.2⟩)
  obtain ⟨-, S, s1, s2⟩ := h
  obtain ⟨Q, _, o, one_le_I_one, one_le_two_pow_nat, positive_definite_preserved_by⟩ := fast_growing_bounds_algebraic.B.approx_pair_polynomial_approximation_bounds_2.finite_transversal (Λ := Γ) fun γ u => s2 γ (l u)
  replace one_le_I_one := one_le_I_one.trans s1
  refine (kernel_characterization_galois_descent_modular_forms c).2 ⟨fun _ ⟨γ, u, x, w, e⟩ => e ▸ fixed_weight_structure.lift_zero_mem (l u) (((kernel_characterization_galois_descent_modular_forms c).1 v).1 w), fun y B w z => ?_⟩
  choose f f1 f2 l_fixes_vector_c using fun q => ((kernel_characterization_galois_descent_modular_forms c).1 (kernel_preserved_under_H_action c nm (l (inv_mem (one_le_two_pow_nat q))) v)).2 y B w fun ⟨x, u, e⟩ =>
    z ⟨_, inv_mem (one_le_two_pow_nat q), x, u, e.symm⟩
  have h1 := integral_prod_2 Finset.univ f1
  have h2 : (∏ q, f q) B ≠ 0 := (Finset.prod_apply _ _ _).trans_ne (Finset.prod_ne_zero_iff.2 fun q _ => f2 q)
  have h3 : ∀ γ ∈ Γ, ∀ x ∈ V, ∀ B', matrix_factorization_of_submodule D μ₀ (ac γ x) B' → (∏ q, f q) B' = 0 := fun γ u x t B' w =>
    (positive_definite_preserved_by γ u).1.elim fun q d => (Finset.prod_apply _ _ _).trans (Finset.prod_eq_zero (Finset.mem_univ q)
      (l_fixes_vector_c q _ ⟨_, inv_apply_2 ⟨_, d, x, t, rfl⟩, by rw [ac_mul, ac_inv]⟩ B' w))
  generalize ∏ q, f q = g at h1 h2 h3
  obtain ⟨q₀, d⟩ := (positive_definite_preserved_by 1 (one_mem _)).1
  rw [mul_one] at d
  obtain ⟨j, delta_x_expansion_sum, delta_eq_difference⟩ : ∃ j < Fintype.card Q, ∑ q, g (map_submodule_by_linear (o q) B) ^ (j + 1) ≠ 0 := by_contra fun e => h2 (by
    obtain ⟨_, -, t, g', x, y⟩ := h1.c_vertex_element
    rw [y, ← Finset.sum_congr rfl fun χ u => action_invariance_of_function (x χ u).2.1 d w, ← y]
    exact fast_growing_bounds_algebraic.B.approx_pair_polynomial_approximation_bounds_2.power_sum_inverse (fun q => g (map_submodule_by_linear (o q) B)) (fun j u => by_contra fun t => e ⟨j, u, t⟩) q₀)
  have e : ∀ F : period_domain_seminorm_axiom_bundle D μ₀ → ℂ, (∑ q, LinearMap.funLeft ℂ ℂ (map_submodule_by_linear (o q))) F = fun B => ∑ q, F (map_submodule_by_linear (o q) B) := fun F =>
    (LinearMap.sum_apply _ _ _).trans (funext fun B => Finset.sum_apply _ _ _)
  have a := (integral_prod_2 (Finset.range (j + 1)) fun _ => h1).map (Γ' := Γ) (∑ q, LinearMap.funLeft ℂ ℂ (map_submodule_by_linear (o q))) fun k χ F a => by
    have b := linear_combination_map_finsum Finset.univ fun q _ => relation_conjugation_transfer (l (one_le_two_pow_nat q)) (nm _ (l (one_le_two_pow_nat q))) a
    rw [e]
    refine ⟨b.holo, b.wt, fun β u x B' t => ?_, b.index, b.bdd⟩
    obtain ⟨π, p⟩ := (positive_definite_preserved_by _ (inv_mem u)).2
    exact (π.sum_comp fun q => F (map_submodule_by_linear (o q) (map_submodule_by_linear β⁻¹ B'))).symm.trans (Finset.sum_congr rfl fun q _ => (congrArg F (by
      rw [← transitivity_of, ← transitivity_of, inv_mul_cancel_right])).trans (action_invariance_of_function a (p q) (apply_group_element_at_index (l (one_le_two_pow_nat q)) t)))
  rw [e, Finset.prod_const, Finset.card_range] at a
  have i0 := delta_x_expansion_sum.trans_le one_le_I_one
  refine ⟨_, a.mono (Nat.factorial_dvd_factorial (Nat.le_mul_of_pos_left _ (pow_pos (Nat.zero_lt_of_lt i0) 2)))
    ((Nat.mul_le_mul i0 (Nat.mul_le_mul_right δ one_le_I_one)).trans_eq (by ring)), delta_eq_difference, ?_⟩
  rintro _ ⟨γ, u, x, t, rfl⟩ B' w
  exact Finset.sum_eq_zero fun q _ => (congrArg (· ^ (j + 1)) (h3 _ (mul_mem (one_le_two_pow_nat q) u) x t _ (ac_mul _ γ x ▸ apply_group_element_at_index (l (one_le_two_pow_nat q)) w))).trans
    (zero_pow j.succ_ne_zero)
omit c nm in
@[reducible] def admissible_from_relation (n : ℕ) : MulAction (gl_int n) (vec_2 n ℂ) where
  smul := ac
  one_smul := ac_one
  mul_smul := ac_mul
attribute [local instance] admissible_from_relation
theorem finite_tiling_existence (aut : structural_axioms) (sp : gamma_space_is_eigenspace) (col_dot_symm : galois_descent_property_galois_descent_modular_forms) (p : μ₀ ∈ special_mu_set D) (h : diophantine_approximation_bounds_7.witt_eval2_map_commute D μ₀ N i) (h' : diophantine_approximation_bounds_7.witt_eval2_map_commute D μ₀ Γ R) (l : N ≤ Γ) :
    ∃ T : Finset (gl_int n), T.card ≤ i ∧ equivariance_data Γ T (i ^ 2) (matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (affine_set D μ₀) (eval_family_on_support D μ₀ N)) (matrix_quadratic_form_bounds.F.ring_like_structure_on_relation (affine_set D μ₀) (eval_family_on_support D μ₀ Γ))
      (schneider_transcendence_height D μ₀ N) (schneider_transcendence_height D μ₀ Γ) (K D μ₀ N) (K D μ₀ Γ) := by
  classical
  obtain ⟨T, t1, t2⟩ := h.2
  have d := col_dot_symm _ D μ₀ p N (arithmetic_condition_from_level_orbit_closure_and_subspace_codimension h)
  refine ⟨T.filter (· ∈ Γ), (Finset.card_filter_le _ _).trans t1, matrix_entry_bound_conjTranspose d, matrix_entry_bound_conjTranspose (col_dot_symm _ D μ₀ p Γ (arithmetic_condition_from_level_orbit_closure_and_subspace_codimension h')),
    (matrix_entry_bound_conjTranspose d).derivation_vanishes_on_k0 ((kernel_characterization_galois_descent_modular_forms c (δ := 0)).2 ⟨empty_subset _, fun _ _ _ _ => ⟨1, spanning_one, one_ne_zero, nofun⟩⟩), fun Y Z y z =>
      separation_iff_pointwise.2 ⟨union_subset (separation_iff_pointwise.1 y).1 (separation_iff_pointwise.1 z).1, fun x u n =>
        let ⟨_, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := (separation_iff_pointwise.1 y).2 x u fun v => n (.inl v)
        let ⟨_, c1, c2, abs_le_one_cases⟩ := (separation_iff_pointwise.1 z).2 x u fun v => n (.inr v)
        ⟨_, product_of_equivariant_maps bound_iterated c1, mul_ne_zero k_leq_R_bound c2, fun σ v => mul_eq_zero.2 (v.imp (card_le_two_pow_T σ) (abs_le_one_cases σ))⟩⟩, d, fun t m => (Finset.mem_filter.1 m).2,
    fun γ g => ?_, fun ⟨S, z, e⟩ => ⟨S, fun F m => (z m).imp fun f y => ⟨y.1.map .id fun _ _ _ a =>
      ⟨a.holo, a.wt, fun γ g => a.inv γ (l g), a.index, a.bdd⟩, y.2⟩, e⟩,
    fun {δ 𝒱} ⟨V, v⟩ k => separation_iff_pointwise.2 ⟨(sInter_subset_of_mem v).trans (separation_iff_pointwise.1 (k V v)).1, fun x u z => ?_⟩,
    fun k => ⟨fun γ g => kernel_preserved_under_H_action c nm (h'.1 γ g) k, kernel_transfer_between_groups c nm h h'.1 k⟩, action_preserves_membership c (arithmetic_condition_from_level_orbit_closure_and_subspace_codimension h'), fun Y => ?_, fun z => ⟨(sp _ D μ₀ p N _ (arithmetic_condition_from_level_orbit_closure_and_subspace_codimension h) z).1, ?_⟩⟩
  · obtain ⟨t, m, u⟩ := t2 γ (h'.1 γ g)
    exact ⟨t, Finset.mem_filter.2 ⟨m, by simpa using mul_mem g (inv_mem (l u))⟩, fun Y y => fast_growing_bounds_algebraic.B.separating_model_data.sub_smul_eq_map_diag (action_preserves_membership c (arithmetic_condition_from_level_orbit_closure_and_subspace_codimension h) y) u⟩
  · obtain ⟨W, w, y⟩ : ∃ W ∈ 𝒱, x ∉ W := by simpa using z
    exact ((separation_iff_pointwise.1 (k W w)).2 x u y).imp fun F a => ⟨a.1, a.2.1, fun σ s => a.2.2 σ (s W w)⟩
  · simp only [iff_cover_decomposition aut p]
    exact ⟨fun ⟨U, u, t, e⟩ => ⟨_, ⟨U, u, t, rfl⟩, e.trans (orbit_closure_idempotent_orbit_closure_filter l).symm⟩, fun ⟨_, ⟨U, u, t, e⟩, e'⟩ => ⟨U, u, t,
      e'.trans ((congrArg _ e).trans (orbit_closure_idempotent_orbit_closure_filter l))⟩⟩
  · intro γ g
    replace g : γ ∈ H c := h'.1 γ g
    obtain ⟨U, u, t, rfl⟩ := (iff_cover_decomposition aut p).1 z
    obtain ⟨U', u', e⟩ := exists_image_cover g u
    refine (iff_cover_decomposition aut p).2 ⟨U', u', e ▸ t.image _, e ▸ Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨_, ⟨β, v, x, m, rfl⟩, rfl⟩
      exact ⟨_, nm _ g β v, _, ⟨x, m, rfl⟩, show ac γ _ = _ by rw [ac_mul, ac_inv, ac_mul]⟩
    · rintro _ ⟨β, v, _, ⟨x, m, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, nm _ (inv_mem g) β v, x, m, rfl⟩, show ac γ _ = _ by simp only [← ac_mul]; simp [mul_assoc]⟩
end automorphic_transfer_framework.galois_descent_modular_forms
namespace diophantine_approximation_bounds_7
open almost_complex_lattice_automorphic automorphic_transfer_framework automorphic_transfer_framework.galois_descent_modular_forms approximation_growth_bounds

theorem cardinality_growth_bound_instance (aut : structural_axioms) (sp : gamma_space_is_eigenspace) (col_dot_symm : galois_descent_property_galois_descent_modular_forms) : refined_iterate_covering := fun n D μ₀ p Λ Γ R C tower_one_lower_bound _ a b monomial_to_poly h => by
  have c : analytic_path_structure.bound_predicate D μ₀ := ⟨(aut _ D μ₀ p).1, fun μ u => ((aut _ D μ₀ p).2.1 μ u).1, fun _ => linear_map_determinant_properties.complex_solution_decomposition aut p, fun _ _ _ => linear_map_determinant_properties.existence_of_invertible_change_of_basis aut p⟩
  obtain ⟨T, t1, t2⟩ := b.2
  obtain ⟨T', nz_witness, h_t_prop_2⟩ := a.2
  obtain ⟨N, U, n1, shift_two, degree_triple, square_cubic_bound, triple_product_cubic_bound⟩ := fast_growing_bounds_algebraic.B.separating_model_data.index_type_constructor (H := H c) t2 h_t_prop_2
  have i : witt_eval2_map_commute D μ₀ N (R * R).factorial := ⟨fun γ g => b.1 γ (n1 g), U, square_cubic_bound.trans (Nat.factorial_le (Nat.mul_le_mul t1 nz_witness)), triple_product_cubic_bound⟩
  obtain ⟨P, -, u⟩ := finite_tiling_existence c degree_triple aut sp col_dot_symm p i b n1
  obtain ⟨Q, q_bracket_bound, q⟩ := finite_tiling_existence c degree_triple aut sp col_dot_symm p i a shift_two
  let := admissible_from_relation n
  refine transfer_covering_property (fun x => (x + 1).factorial) id (fun _ _ _ l ⟨T, t, e⟩ => ⟨T, t.trans (vanishing_set_increasing_delta l), e⟩) (fun _ _ ⟨T, t, e⟩ => ⟨T, t.trans cusp_forms_in_vanishing_set, e⟩)
    (fun x => x.le_succ.trans (Nat.self_le_factorial _)) (u.up (pow_pos (Nat.factorial_pos _) 2) (q.teichmuller_downward (transfer_covering_property (K := involutive_structure D μ₀ Λ) id
      (fun x => (x + 1).factorial) (fun _ _ _ l ⟨T, t, e⟩ => ⟨T, t.trans (cusp_forms_in_vanishing_set.trans (vanishing_set_monotone l)), e⟩)
      (fun _ _ ⟨T, t, e⟩ => ⟨T, t.trans (vanishing_set_increasing_delta le_rfl), e⟩) (fun _ => le_rfl) h fun _ => le_rfl))) fun δ => ?_
  have f : ∀ {j x}, Le (j + 3) (x + R) (R * R).factorial := ((Le.le_of_le_R (Nat.le_add_left _ _)).mul (Le.le_of_le_R (Nat.le_add_left _ _))).le_factorial
  have s : ∀ {x a}, Le 99 (x + R) a → a ≤ fast_growing_bounds_algebraic.A 1 (x + R) := fun l =>
    have : 65536 ≤ R := tower_one_lower_bound
    (le_one_of_le_enum (growth_param_conditions.mono tower_one_lower_bound (Nat.le_add_left _ _)) l).trans (ekR_bound_by_ackermann6 (by omega) (by omega))
  exact s (((f.pow Le.rational_num_bound).mul ((Le.pow Le.rational_num_bound (Le.Le_antitone q_bracket_bound f)).mul ((Le.Le_antitone q_bracket_bound f).mul (Le.le_of_le_R ((monomial_to_poly
    (s (((f.pow Le.rational_num_bound).mul (Le.le_of_le_R (Nat.le_add_right _ _))).add Le.rational_num_bound).le_factorial)).trans (Nat.le_add_right _ _)))))).add Le.rational_num_bound).le_factorial
theorem property_R_monotone_with_params (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses) (emb : embedding_existence_automorphic_transfer_framework) (grp : ring_structure_axiom) (weight_ker_subgroup : gamma_function_space_inclusion) (aut : structural_axioms) (embed_to_r_vector : separation_and_eigenvalue_conditions) (sp : gamma_space_is_eigenspace) : refined_iterate_covering :=
  cardinality_growth_bound_instance aut sp (galois_descent_under_hypotheses a.b.sym_sub_nonempty x.base emb grp weight_ker_subgroup aut embed_to_r_vector)
end diophantine_approximation_bounds_7
