import Proofs.diophantine_approximation_5
import Proofs.subalgebra_analytic_closure
import Proofs.ring_hom_action_compat

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.truncation_cone_approximation
open Matrix Complex almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L automorphic_transfer_framework automorphic_transfer_framework.S Set matrix_quadratic_form_bounds.F
open automorphic_transfer_framework.analytic_path_structure (nonunit_iff_valuation_lt_one cayley_transform_zero bound_predicate is_vanishing_on_set characters_agree_on_dense_set u_in big_O_add real_to_complex_G_embedding add_mul_single_index_vector_analyticity)
open theta_series_lie_algebra (exp_decay_factor)
open automorphic_forms.complex_factorization (separation_iff_pointwise filter_set_subset_of_base)

section
variable {A : Type} {X : Set A} {𝓕 𝓖 : Set (A → ℂ)} {multiplicative_submultiplicative neighborhood_structure : Set A → Prop} {c : ℕ}
theorem exists_minimal_closure_extension (cl : ∀ W, ring_like_structure_on_relation X 𝓖 W → ring_like_structure_on_relation X 𝓕 W) {W} (w : is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W) :
    ∃ W', is_irreducible_component_irreducible_component_dimension_3 X 𝓖 W' ∧ W ⊆ W' ∧ ∀ Z, ring_like_structure_on_relation X 𝓖 Z → W ⊆ Z → W' ⊆ Z := by
  have k : ∀ Z, ring_like_structure_on_relation X 𝓖 Z → W ⊆ Z → {x ∈ X | ∀ f ∈ {f ∈ 𝓖 | ∀ y ∈ W, f y = 0}, f x = 0} ⊆ Z := by
    rintro _ ⟨T, t, rfl⟩ s x m
    exact ⟨m.1, fun f u => m.2 f ⟨t u, fun y v => (s v).2 f u⟩⟩
  have s : W ⊆ {x ∈ X | ∀ f ∈ {f ∈ 𝓖 | ∀ y ∈ W, f y = 0}, f x = 0} := fun x m => ⟨filter_set_subset_of_base w.1 m, fun f u => u.2 x m⟩
  exact ⟨_, ⟨⟨_, fun _ u => u.1, rfl⟩, w.2.1.mono s, fun Y Z y z u =>
    (w.2.2 Y Z (cl Y y) (cl Z z) (s.trans u)).imp (k Y y) (k Z z)⟩, s, k⟩
theorem order_isomorphism_preservation (cl : ∀ W, ring_like_structure_on_relation X 𝓖 W → ring_like_structure_on_relation X 𝓕 W) (block_extract_lower_right : ∀ W, is_irreducible_component_irreducible_component_dimension_3 X 𝓖 W → is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W)
    (good_dim : ∀ W, is_irreducible_component_irreducible_component_dimension_3 X 𝓖 W → dim X 𝓕 W = dim X 𝓖 W + c ∧ BddAbove (irreducible_chain_indices X 𝓕 W)) (top : neighborhood_structure X)
    (s1 : ∀ S, neighborhood_structure S → multiplicative_submultiplicative S ∧ is_irreducible_component_irreducible_component_dimension_3 X 𝓖 S) (s2 : ∀ S W, multiplicative_submultiplicative S → is_irreducible_component_irreducible_component_dimension_3 X 𝓖 W → W ⊆ S → neighborhood_structure S) {V W} (v : ring_like_structure_on_relation X 𝓖 V)
    (o : is_maximal_irreducible_in X 𝓖 neighborhood_structure V W) : is_maximal_irreducible_in X 𝓕 multiplicative_submultiplicative V W := by
  have sd : ∀ Y Y', W ⊆ Y → Y ⊆ Y' → Y' ⊆ X → (∀ Z, ring_like_structure_on_relation X 𝓖 Z → Y ⊆ Z → Y' ⊆ Z) →
      sInf {n | ∃ S, multiplicative_submultiplicative S ∧ Y ⊆ S ∧ dim X 𝓕 S = n} = sInf {n | ∃ S, neighborhood_structure S ∧ Y' ⊆ S ∧ dim X 𝓖 S = n} + c := fun Y Y' a b x k => by
    obtain ⟨S, p, q, e⟩ := Nat.sInf_mem (s := {n | ∃ S, neighborhood_structure S ∧ Y' ⊆ S ∧ dim X 𝓖 S = n}) ⟨_, X, top, x, rfl⟩
    obtain ⟨S', p', q', e'⟩ := Nat.sInf_mem (s := {n | ∃ S, multiplicative_submultiplicative S ∧ Y ⊆ S ∧ dim X 𝓕 S = n}) ⟨_, X, (s1 X top).1, b.trans x, rfl⟩
    have t := s2 S' W p' o.1 (a.trans q')
    refine le_antisymm (Nat.sInf_le ⟨S, (s1 S p).1, b.trans q, by rw [(good_dim S (s1 S p).2).1, e]⟩) ?_
    rw [← e', (good_dim S' (s1 S' t).2).1]
    refine Nat.add_le_add_right (Nat.sInf_le ?_) c
    exact ⟨S', t, k S' (s1 S' t).2.1 q', rfl⟩
  refine ⟨block_extract_lower_right W o.1, o.2.1, fun W' w l m => ?_⟩
  obtain ⟨W'', u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := exists_minimal_closure_extension cl w
  have := o.2.2 W'' u1 (l.trans_subset double_submodule_via_product) (triple_product_of_t_minus_one_is_zero V v m)
  have d : dim X 𝓕 W' ≤ dim X 𝓕 W'' := csSup_le_csSup' (good_dim _ u1).2 (automorphic_forms.complex_factorization.star_filter_monotone double_submodule_via_product)
  unfold matrix_quadratic_form_bounds.F.codimension_irreducible_component_dimension_3 at this ⊢
  rw [sd W W subset_rfl subset_rfl (filter_set_subset_of_base o.1.1) fun _ _ => id, sd W' W'' l.1 double_submodule_via_product (filter_set_subset_of_base u1.1) triple_product_of_t_minus_one_is_zero, (good_dim W o.1).1]
  rw [(good_dim _ u1).1] at d
  omega
end

variable {n k δ : ℕ} {D : theta_structure_torus_fourier_theta_series n} {μ₀ μ s : vec_2 n ℂ} {Γ : Subgroup (gl_int n)} {W Y Z S : Set (vec_2 n ℂ)} {F : vec_2 n ℂ → ℂ}
  {σ : Finset (vec_2 n ℚ)} {f : vec_2 n ℚ → automorphic_transfer_framework.period_domain_seminorm_axiom_bundle D μ₀ → ℂ} {B : automorphic_transfer_framework.period_domain_seminorm_axiom_bundle D μ₀}
abbrev complex_span_of_rational_lattice (D : theta_structure_torus_fourier_theta_series n) : Submodule ℂ (vec_2 n ℂ) := theta_series_lie_algebra.span_rational_set ℂ (D.u : Set (vec_2 n ℚ))
def matrix_block_embedding (D : theta_structure_torus_fourier_theta_series n) (μ₀ : vec_2 n ℂ) (Z : Set (vec_2 n ℂ)) : Set (vec_2 n ℂ) := {μ ∈ automorphic_transfer_framework.affine_set D μ₀ | ∀ s ∈ complex_span_of_rational_lattice D, nonunit_iff_valuation_lt_one D (-s) *ᵥ μ ∈ Z}
theorem constrained_set_subset_of_Z : matrix_block_embedding D μ₀ Z ⊆ Z := fun μ m => by simpa [cayley_transform_zero] using m.2 0 (zero_mem _)
theorem lattice_subset_implies_constrained_containment (w : W ⊆ automorphic_transfer_framework.affine_set D μ₀) (h : good_tuple_structure_polynomial_representation_and_determinant_solvers.ad_invariant_set D W) (l : W ⊆ Z) : W ⊆ matrix_block_embedding D μ₀ Z :=
  fun μ m => ⟨w m, fun _ u => l (h _ (neg_mem u) μ m)⟩
theorem membership_failure_witness (m : μ ∈ automorphic_transfer_framework.affine_set D μ₀) (h : μ ∉ matrix_block_embedding D μ₀ Z) : ∃ s ∈ complex_span_of_rational_lattice D, nonunit_iff_valuation_lt_one D (-s) *ᵥ μ ∉ Z := by
  by_contra! h'; exact h ⟨m, h'⟩
theorem special_theta_set {χ} {f : automorphic_transfer_framework.period_domain_seminorm_axiom_bundle D μ₀ → ℂ} (h : automorphic_transfer_framework.modular_form_structure D.bot_2 μ₀ Γ k χ f) : automorphic_transfer_framework.modular_form_structure D μ₀ Γ k χ f := ⟨h.1, h.2, h.3, h.4, h.5⟩
theorem vanishing_via_degree_bound (h : involutive_structure D μ₀ Γ δ Z) : involutive_structure D.bot_2 μ₀ Γ δ Z := h.imp fun _ t => ⟨fun _ y =>
  let ⟨k, l, σ, f, p, q⟩ := t.1 y
  ⟨k, l, σ, f, fun χ o => ⟨(p χ o).1, ⟨(p χ o).2.1.1, (p χ o).2.1.2, (p χ o).2.1.3, (p χ o).2.1.4, (p χ o).2.1.5⟩, fun _ _ x v => by
    rw [(Submodule.mem_bot _).1 v, dotProduct_zero, dotProduct_zero]⟩, q⟩, t.2⟩
theorem block_diag (h : μ ∈ automorphic_transfer_framework.special_mu_set D) (u : s ∈ G D ℂ 2) : ad D.L ℂ s *ᵥ μ = s := by
  obtain ⟨J, v, t, h, boolean_component_weight, ht, rfl⟩ := h
  have v1 : unit_conjugate v ∈ G D ℂ 1 := real_to_complex_G_embedding boolean_component_weight
  have e : (1 + ad D.L ℝ v + (2 : ℝ)⁻¹ • ad D.L ℝ v ^ 2).map ofReal =
      1 + ad D.L ℂ (unit_conjugate v) + (2 : ℂ)⁻¹ • (ad D.L ℂ (unit_conjugate v) * ad D.L ℂ (unit_conjugate v)) := by
    have a : ofRealHom.mapMatrix (ad D.L ℝ v) = ad D.L ℂ (unit_conjugate v) := automorphic_transfer_framework.S.map_ad_map ofRealHom v
    show ofRealHom.mapMatrix _ = _
    rw [map_add, map_add, map_one, map_matrix_half_commutes, map_pow, a, pow_two]
  have z : ∀ x, ad D.L ℂ s *ᵥ ad D.L ℂ (unit_conjugate v) *ᵥ x = 0 := fun x => by
    rw [twisted_discriminant, ad_grade_two_times_grade_one_is_zero u v1, ad_zero_simultaneous_diagonalization_lie, zero_mulVec, ad_grade_one_times_grade_two_is_zero v1 (big_O_add u x), add_zero]
  have j : ad D.L ℂ s *ᵥ unit_conjugate J = 0 := by
    have : ∀ x ∈ G D ℝ 2, ad D.L ℂ (unit_conjugate J) *ᵥ unit_conjugate x = 0 := fun x m => by
      have := congrArg (fun y : vec_2 n ℝ => ofRealHom ∘ y) (h.2.2.2 x m)
      simp only [good_tuple_structure_polynomial_representation_and_determinant_solvers.phi_mul_vec_compat, good_tuple_structure_polynomial_representation_and_determinant_solvers.map_ad_map] at this
      exact this.trans (funext fun _ => ofReal_zero)
    obtain ⟨p, p1, q, q_bracket_bound, rfl⟩ := automorphic_transfer_framework.analytic_path_structure.real_imag_parts_preserve_G u
    rw [ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_add, mulVec_smul, this p p1, this q q_bracket_bound, smul_zero, add_zero, neg_zero]
  rw [e, show (fun i => -I * J i - D.w i / 2 : vec_2 n ℂ) = (-I) • unit_conjugate J - (2 : ℂ)⁻¹ • bounded_of_le ℂ D.w from funext fun i => by
    simp [unit_conjugate, automorphic_transfer_framework.bounded_of_le, div_eq_inv_mul], ← mulVec_mulVec, add_mulVec, one_mulVec, mulVec_add, ad_grade_two_times_grade_two_is_zero u (big_O_add ht _), add_zero, add_mulVec,
    add_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec, mulVec_add, mulVec_add, mulVec_smul, z, z, smul_zero, add_zero, add_zero,
    mulVec_sub, mulVec_smul, mulVec_smul, j, ad_on_w_gives_negative_scalar u]
  simp [smul_smul]
theorem integral_extension_property_analytic_subring_integrality (aut : automorphic_transfer_framework.structural_axioms) (p : μ₀ ∈ automorphic_transfer_framework.special_mu_set D) (h : automorphic_transfer_framework.schneider_transcendence_height D μ₀ Γ S) : automorphic_transfer_framework.schneider_transcendence_height D.bot_2 μ₀ Γ S :=
  (good_tuple_structure_polynomial_representation_and_determinant_solvers.iff_cover_decomposition (D := D.bot_2) aut p).2 (((good_tuple_structure_polynomial_representation_and_determinant_solvers.iff_cover_decomposition aut p).1 h).imp fun _ u => ⟨⟨u.1.1, bot_le⟩, u.2⟩)
theorem condition_full_equiv (aut : automorphic_transfer_framework.structural_axioms) (p : μ₀ ∈ automorphic_transfer_framework.special_mu_set D) (a : automorphic_transfer_framework.galois_scheme_definitions D μ₀ Γ) (h : automorphic_transfer_framework.schneider_transcendence_height D.bot_2 μ₀ Γ S) (w : good_tuple_structure_polynomial_representation_and_determinant_solvers.ad_invariant_set D W) (m : μ ∈ W)
    (d : μ ∈ automorphic_transfer_framework.affine_set D μ₀) (l : W ⊆ S) : automorphic_transfer_framework.schneider_transcendence_height D μ₀ Γ S := by
  obtain ⟨U, u, t, rfl⟩ := (good_tuple_structure_polynomial_representation_and_determinant_solvers.iff_cover_decomposition (D := D.bot_2) aut p).1 h
  refine (good_tuple_structure_polynomial_representation_and_determinant_solvers.iff_cover_decomposition aut p).2 ⟨U, ⟨u.1, fun x v => ?_⟩, t, rfl⟩
  have x1 : bounded_of_le ℂ x ∈ complex_span_of_rational_lattice D := Submodule.subset_span ⟨x, v, rfl⟩
  choose γ g y one_le_y_x y2 using fun t : ℂ => l (w _ (Submodule.smul_mem _ t x1) μ m)
  have : Countable (gl_int n) := Function.Injective.countable (β := Fin n → Fin n → ℤ) (Units.val_injective (α := sq_matrix n ℤ))
  have : Uncountable ℂ := ofReal_injective.uncountable
  obtain ⟨t, t', e, ne⟩ := Function.not_injective_iff.1 (not_injective_uncountable_countable γ)
  have e2 : (t - t') • bounded_of_le ℂ x = y t - y t' := by
    have k : ∀ t, good_tuple_structure_polynomial_representation_and_determinant_solvers.ac (γ t) (y t) = μ + t • bounded_of_le ℂ x := fun t => by
      rw [← y2, add_mulVec, one_mulVec, block_diag (connectedComponentIn_subset _ _ d) (u_in (Submodule.smul_mem _ t x1))]
    have f := good_tuple_structure_polynomial_representation_and_determinant_solvers.fixed_weight_structure.span_implies (a.1 _ (inv_mem (g t))) (u_in x1)
    rw [← good_tuple_structure_polynomial_representation_and_determinant_solvers.ac_inv (γ t) (y t), ← good_tuple_structure_polynomial_representation_and_determinant_solvers.ac_inv (γ t') (y t'), k, k, ← e, good_tuple_structure_polynomial_representation_and_determinant_solvers.ac, good_tuple_structure_polynomial_representation_and_determinant_solvers.ac, ← mulVec_sub, add_sub_add_left_eq_sub,
      ← sub_smul, mulVec_smul, f]
  have c0_prime_bound : bounded_of_le ℂ x ∈ theta_series_lie_algebra.span_rational_set ℂ (U : Set (vec_2 n ℚ)) :=
    (Submodule.smul_mem_iff _ (sub_ne_zero.2 ne)).1 (e2 ▸ sub_mem (one_le_y_x t).2 (one_le_y_x t').2)
  obtain ⟨φ, hφ⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℂ).injective)
  have := span_rational_characterization.1 c0_prime_bound φ
  rwa [show φ ∘ bounded_of_le ℂ x = x from funext fun i => LinearMap.congr_fun hφ (x i)] at this

variable (c : bound_predicate D μ₀)
include c
theorem shift (p : ∀ χ ∈ σ, automorphic_transfer_framework.modular_form_structure D μ₀ Γ k χ (f χ)) (q : ∀ μ B, automorphic_transfer_framework.matrix_factorization_of_submodule D μ₀ μ B → (F μ = 0 ↔ ∑ χ ∈ σ, f χ B = 0))
    (y : automorphic_transfer_framework.matrix_factorization_of_submodule D μ₀ μ B) (u : s ∈ complex_span_of_rational_lattice D) : F (nonunit_iff_valuation_lt_one D (-s) *ᵥ μ) = 0 ↔ ∑ χ ∈ σ, exp_decay_factor (bounded_of_le ℂ χ ⬝ᵥ s) * f χ B = 0 :=
  (q _ _ (c.neg_action_preserves_relation (u_in u) y)).trans (Eq.to_iff (congrArg (· = 0) (Finset.sum_congr rfl fun χ v => (p χ v).index s (u_in u) _ _ y)))
theorem split (p : ∀ χ ∈ σ, automorphic_transfer_framework.modular_form_structure D μ₀ Γ k χ (f χ)) (q : ∀ μ B, automorphic_transfer_framework.matrix_factorization_of_submodule D μ₀ μ B → (F μ = 0 ↔ ∑ χ ∈ σ, f χ B = 0))
    (m : μ ∈ automorphic_transfer_framework.affine_set D μ₀) (u : s ∈ complex_span_of_rational_lattice D) (ne : F (nonunit_iff_valuation_lt_one D (-s) *ᵥ μ) ≠ 0) : ∃ σ' ⊆ σ, (∀ χ ∈ σ', ∀ χ' ∈ σ', is_vanishing_on_set D χ χ') ∧
      ∃ Φ : vec_2 n ℂ → ℂ, (∀ μ B, automorphic_transfer_framework.matrix_factorization_of_submodule D μ₀ μ B → (Φ μ = 0 ↔ ∑ χ ∈ σ', f χ B = 0)) ∧ Φ μ ≠ 0 ∧
        ∀ μ' ∈ automorphic_transfer_framework.affine_set D μ₀, (∀ s ∈ complex_span_of_rational_lattice D, F (nonunit_iff_valuation_lt_one D (-s) *ᵥ μ') = 0) → Φ μ' = 0 := by
  classical
  obtain ⟨ψ, hψ⟩ : ∃ ψ : vec_2 n ℚ → Multiplicative (complex_span_of_rational_lattice D) →* ℂ, ∀ χ s, ψ χ s = exp_decay_factor (bounded_of_le ℂ χ ⬝ᵥ s.toAdd.1) :=
    ⟨fun χ => ⟨⟨fun s => exp_decay_factor (bounded_of_le ℂ χ ⬝ᵥ s.toAdd.1), by simp [exp_decay_factor]⟩, fun s t => by simp [add_mul_single_index_vector_analyticity]⟩, fun _ _ => rfl⟩
  have submatrix_2 : ∀ (t : Multiplicative (complex_span_of_rational_lattice D)) B, ∑ χ ∈ σ, exp_decay_factor (bounded_of_le ℂ χ ⬝ᵥ t.toAdd.1) * f χ B =
      ∑ j ∈ σ.image ψ, (∑ χ ∈ σ with ψ χ = j, f χ B) * j t := fun t B => by
    rw [← Finset.sum_fiberwise_of_maps_to (fun χ o => Finset.mem_image_of_mem ψ o : ∀ χ ∈ σ, ψ χ ∈ σ.image ψ)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun χ v => by rw [← (Finset.mem_filter.1 v).2, hψ, mul_comm]
  obtain ⟨B, y⟩ := c.ex μ m
  obtain ⟨j, o, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((submatrix_2 (.ofAdd ⟨s, u⟩) B).symm.trans_ne (mt (shift c p q y u).2 ne))
  have component_x : ∀ χ ∈ σ.filter (ψ · = j), ∀ χ' ∈ σ.filter (ψ · = j), is_vanishing_on_set D χ χ' := fun χ v χ' v' => characters_agree_on_dense_set fun s u =>
    (hψ χ (.ofAdd ⟨s, u⟩)).symm.trans (by rw [(Finset.mem_filter.1 v).2.trans (Finset.mem_filter.1 v').2.symm, hψ]; rfl)
  obtain ⟨χ₁, one_le_I_one, e1⟩ := Finset.mem_image.1 o
  obtain ⟨Φ, -, a2⟩ := c.eval_family_on_support (Γ := Γ) (k := k) (χ := χ₁) (F := ∑ χ ∈ σ with ψ χ = j, f χ) (sum_mem fun χ v =>
    Submodule.subset_span ⟨χ, p χ (Finset.mem_filter.1 v).1, component_x χ v χ₁ (Finset.mem_filter.2 ⟨one_le_I_one, e1⟩)⟩)
  simp only [Finset.sum_apply] at a2
  refine ⟨_, Finset.filter_subset _ _, component_x, Φ, a2, mt (a2 μ B y).1 (left_ne_zero_of_mul ne), fun μ' m' z => ?_⟩
  obtain ⟨B', y'⟩ := c.ex μ' m'
  refine (a2 μ' B' y').2 (linearIndependent_iff'.1 (linearIndependent_monoidHom _ ℂ) _ (fun j => ∑ χ ∈ σ with ψ χ = j, f χ B')
    (funext fun t => ?_) _ o)
  rw [Finset.sum_apply]
  exact (submatrix_2 t B').symm.trans ((shift c p q y' t.toAdd.2).1 (z _ t.toAdd.2))
theorem transfer_across_D_span_invariants_and_embedding_extensions_2 (h : ring_like_structure_on_relation (automorphic_transfer_framework.affine_set D μ₀) (automorphic_transfer_framework.eval_family_on_support D.bot_2 μ₀ Γ) Z) : ring_like_structure_on_relation (automorphic_transfer_framework.affine_set D μ₀) (automorphic_transfer_framework.eval_family_on_support D μ₀ Γ) (matrix_block_embedding D μ₀ Z) :=
  separation_iff_pointwise.2 ⟨fun _ m => m.1, fun μ m z => by
    obtain ⟨s, u, t⟩ := membership_failure_witness m z
    obtain ⟨F, ⟨k, σ, f, p, q⟩, k_leq_R_bound, card_le_two_pow_T⟩ := (separation_iff_pointwise.1 h).2 _ (c.scale_vanishing_closure μ m _ (neg_mem (u_in u))) t
    obtain ⟨σ', l, component_x, Φ, a1, a2, a3⟩ := split (D := D) c (f := f) (fun χ v => special_theta_set (p χ v).1) q m u k_leq_R_bound
    exact ⟨Φ, ⟨k, σ', f, fun χ v => ⟨special_theta_set (p χ (l v)).1, component_x χ v⟩, a1⟩, a2, fun μ' m' => a3 μ' m'.1 fun s u => card_le_two_pow_T _ (m'.2 s u)⟩⟩
theorem transfer_across_D_span_invariants_and_embedding_extensions_3 (h : involutive_structure D.bot_2 μ₀ Γ δ Z) : involutive_structure D μ₀ Γ δ (matrix_block_embedding D μ₀ Z) :=
  (separation_iff_pointwise (X := automorphic_transfer_framework.affine_set D μ₀) (𝓕 := approximation_class_diophantine_approximation_bounds_8 D μ₀ Γ δ)).2 ⟨fun _ m => m.1, fun μ m z => by
    obtain ⟨s, u, t⟩ := membership_failure_witness m z
    obtain ⟨F, ⟨k, kl, σ, f, p, q⟩, k_leq_R_bound, card_le_two_pow_T⟩ := ((separation_iff_pointwise (X := automorphic_transfer_framework.affine_set D μ₀) (𝓕 := approximation_class_diophantine_approximation_bounds_8 D.bot_2 μ₀ Γ δ)).1 h).2 _
      (c.scale_vanishing_closure μ m _ (neg_mem (u_in u))) t
    obtain ⟨σ', l, component_x, Φ, a1, a2, a3⟩ := split (D := D) c (f := f) (fun χ v => special_theta_set (p χ v).2.1) q m u k_leq_R_bound
    exact ⟨Φ, ⟨k, kl, σ', f, fun χ v => ⟨(p χ (l v)).1, special_theta_set (p χ (l v)).2.1, component_x χ v⟩, a1⟩, a2,
      fun μ' m' => a3 μ' m'.1 fun s u => card_le_two_pow_T _ (m'.2 s u)⟩⟩
theorem distributes_over_union (y : ring_like_structure_on_relation (automorphic_transfer_framework.affine_set D μ₀) (automorphic_transfer_framework.eval_family_on_support D.bot_2 μ₀ Γ) Y) (z : ring_like_structure_on_relation (automorphic_transfer_framework.affine_set D μ₀) (automorphic_transfer_framework.eval_family_on_support D.bot_2 μ₀ Γ) Z)
    (m : μ ∈ matrix_block_embedding D μ₀ (Y ∪ Z)) : μ ∈ matrix_block_embedding D μ₀ Y ∪ matrix_block_embedding D μ₀ Z := by
  by_contra h
  obtain ⟨s, u, t⟩ := membership_failure_witness m.1 (mt Or.inl h)
  obtain ⟨s', u', t'⟩ := membership_failure_witness m.1 (mt Or.inr h)
  obtain ⟨B, b⟩ := c.ex μ m.1
  have L : ∀ t : ℂ, s + t • (s' - s) ∈ complex_span_of_rational_lattice D := fun t => add_mem u (Submodule.smul_mem _ t (sub_mem u' u))
  have k : ∀ {Y}, ring_like_structure_on_relation (automorphic_transfer_framework.affine_set D μ₀) (automorphic_transfer_framework.eval_family_on_support D.bot_2 μ₀ Γ) Y → ∀ t₀ : ℂ, nonunit_iff_valuation_lt_one D (-(s + t₀ • (s' - s))) *ᵥ μ ∉ Y → ∃ φ : ℂ → ℂ,
      AnalyticOnNhd ℂ φ univ ∧ φ t₀ ≠ 0 ∧ ∀ t, nonunit_iff_valuation_lt_one D (-(s + t • (s' - s))) *ᵥ μ ∈ Y → φ t = 0 := fun y t₀ n => by
    obtain ⟨F, ⟨k, σ, f, p, q⟩, k_leq_R_bound, card_le_two_pow_T⟩ := (separation_iff_pointwise.1 y).2 _ (c.scale_vanishing_closure μ m.1 _ (neg_mem (u_in (L t₀)))) n
    have sh := fun t => shift (D := D) c (f := f) (fun χ v => special_theta_set (p χ v).1) q b (L t)
    refine ⟨fun t => ∑ χ ∈ σ, exp_decay_factor (bounded_of_le ℂ χ ⬝ᵥ (s + t • (s' - s))) * f χ B, fun t _ => Differentiable.analyticAt ?_ t,
      mt (sh t₀).2 k_leq_R_bound, fun t v => (sh t).1 (card_le_two_pow_T _ v)⟩
    simp only [exp_decay_factor, dotProduct_add, dotProduct_smul, smul_eq_mul]
    fun_prop
  obtain ⟨φ, a1, a2, a3⟩ := k y 0 (by rwa [zero_smul, add_zero])
  obtain ⟨φ', bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := k z 1 (by rwa [one_smul, add_sub_cancel])
  rcases a1.eq_zero_or_eq_zero_of_mul_eq_zero bound_iterated (fun t _ => mul_eq_zero.2 ((m.2 _ (L t)).imp (a3 t) (card_le_two_pow_T t))) isPreconnected_univ
    with o | o
  exacts [a2 (o 0 trivial), k_leq_R_bound (o 1 trivial)]
theorem trivial_equiv (a : automorphic_transfer_framework.galois_scheme_definitions D μ₀ Γ) (w : is_irreducible_component_irreducible_component_dimension_3 (automorphic_transfer_framework.affine_set D μ₀) (automorphic_transfer_framework.eval_family_on_support D μ₀ Γ) W) :
    is_irreducible_component_irreducible_component_dimension_3 (automorphic_transfer_framework.affine_set D μ₀) (automorphic_transfer_framework.eval_family_on_support D.bot_2 μ₀ Γ) W :=
  have h := (c.vanishing_set_iff_equiv_invariant a W).1 w.1
  ⟨h.1, w.2.1, fun _ _ y z l => (w.2.2 _ _ (transfer_across_D_span_invariants_and_embedding_extensions_2 c y) (transfer_across_D_span_invariants_and_embedding_extensions_2 c z) fun _ m =>
    distributes_over_union c y z (lattice_subset_implies_constrained_containment (filter_set_subset_of_base w.1) (good_tuple_structure_polynomial_representation_and_determinant_solvers.fixed_implies_stability h.2) l m)).imp (·.trans constrained_set_subset_of_Z) (·.trans constrained_set_subset_of_Z)⟩

end diophantine_approximation_bounds_7.truncation_cone_approximation
