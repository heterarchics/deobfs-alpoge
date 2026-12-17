import Proofs.local_injective_parametrization
import Proofs.automorphic_forms_approximation
import Proofs.analytic_chart_polynomial_data
import Proofs.lie_module_prime_filter
import Proofs.lie_ideal_theta_series

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_structure_congruence
open Matrix Complex MvPolynomial almost_complex_lattice_automorphic.flatness_data
open matrix_quadratic_form_bounds (sieve_parameter_conditions)
open matrix_quadratic_form_bounds.F (G_composition mapped_sub)
open almost_complex_lattice_automorphic.group_action_analytic_solution (is_full_data_package)

structure transfer_structure_transfer_structure_congruence (D : flatness_data) where
  is_Galois_equivariant_pair : D.nested_sum_type_x
  wf : ∀ σ y y' u, is_Galois_equivariant_pair σ y y' u → y ∈ D.X ∧ y' ∈ D.X ∧ analytic_group_data 3 (u 3) 1 ∧
    (∀ N N', 0 < N' → N ∣ N' → analytic_group_data N (u N) (u N')) ∧ ∀ N : ℕ, 0 < N → ∀ a,
      analytic_group_data N (u N * ad D.L ℤ a) (ad D.L ℤ (u N *ᵥ a) * u N) ∧
        ((∀ x ∈ D.X, ad D.L ℝ x *ᵥ int_to_rat_coe (mv_poly_zero_coeff a) = 0) → ∀ i, (N : ℤ) ∣ (u N *ᵥ a - a) i)
  one : ∀ y ∈ D.X, ∀ y' u, is_Galois_equivariant_pair (RingEquiv.refl ℂ) y y' u ↔
    ∃ γ ∈ D.tag_of 3, y' = H_det_one γ y ∧ ∀ N, 0 < N → analytic_group_data N (u N) γ.1
  inv : ∀ σ y y' u, is_Galois_equivariant_pair σ y y' u → ∃ u', is_Galois_equivariant_pair σ.symm y' y u' ∧ ∀ N, 0 < N → analytic_group_data N (u' N * u N) 1
  mul : ∀ σ σ' y y' y'' u u', is_Galois_equivariant_pair σ y y' u → is_Galois_equivariant_pair σ' y' y'' u' → is_Galois_equivariant_pair (σ.trans σ') y y'' fun N => u' N * u N
  tot : ∀ M σ y y' u, 0 < M → 3 ∣ M → is_Galois_equivariant_pair σ y y' u → ∀ x ∈ D.X, ∃ x' v, is_Galois_equivariant_pair σ x x' v ∧ analytic_group_data M (v M) (u M)
section
variable {D D' E : flatness_data} {n n' : ℕ}
def transfer_from_class (C : D.galois_descent_data_approximation_admissibility) : transfer_structure_transfer_structure_congruence D := ⟨C.is_Galois_equivariant_pair, C.wf, C.one, C.inv, C.mul, fun M σ y y' u a b h x hx =>
  ((C.lin M σ y y' u a b h).choose_spec.2 x hx).1⟩
def transfer_structure_transfer_structure_congruence.transfer_relation_at_N (T : transfer_structure_transfer_structure_congruence D) (σ : ℂ ≃+* ℂ) (u : ℕ → sq_matrix D.n ℤ) (N : ℕ) (x x' : vec_2 D.n ℝ) : Prop :=
  ∃ v, T.is_Galois_equivariant_pair σ x x' v ∧ analytic_group_data N (v N) (u N)
def transfer_structure_transfer_structure_congruence.transfer_set_map (T : transfer_structure_transfer_structure_congruence D) (σ : ℂ ≃+* ℂ) (u : ℕ → sq_matrix D.n ℤ) (B S : Set (vec_2 D.n ℝ)) : Prop :=
  ∀ N, 0 < N → ∀ x ∈ B, ∃ x' ∈ S, T.transfer_relation_at_N σ u N x x'
def approx_def (D : flatness_data) (M : ℕ) (W : Set (vec_2 D.n ℝ)) : Prop := matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X D.tempered_analytic_functions W ∧ orbit_action (D.tag_of M) W = W
def forward_invariant_set_structure (T : transfer_structure_transfer_structure_congruence D) : Prop := ∀ M σ y y' u, 0 < M → 3 ∣ M → T.is_Galois_equivariant_pair σ y y' u → ∀ W, approx_def D M W → approx_def D M (mapped_sub (T.transfer_relation_at_N σ u M) W)
structure unit_congruence_pair (D : flatness_data) (u u' : ℕ → sq_matrix D.n ℤ) : Prop where
  zmod_cast_compatibility : ∀ N N', 0 < N' → N ∣ N' → analytic_group_data N (u N) (u N') ∧ analytic_group_data N (u' N) (u' N')
  single_element : ∀ N, 0 < N → ∀ a, analytic_group_data N (u N * ad D.L ℤ a) (ad D.L ℤ (u N *ᵥ a) * u N) ∧
    analytic_group_data N (u' N * ad D.L ℤ a) (ad D.L ℤ (u' N *ᵥ a) * u' N)
  inv : ∀ N, 0 < N → analytic_group_data N (u' N * u N) 1 ∧ analytic_group_data N (u N * u' N) 1
def specialization_structure_main (u : ℕ → sq_matrix n ℤ) (a a' : vec_2 n ℚ) : Prop := ∃ (d : ℕ) (A A' : vec_2 n ℤ), 0 < d ∧ mv_poly_zero_coeff A = (d : ℚ) • a ∧
  mv_poly_zero_coeff A' = (d : ℚ) • a' ∧ ∀ N : ℕ, 0 < N → ∀ i, (N : ℤ) ∣ (u N *ᵥ A - A') i
def matrix_congruence_compatibility (u : ℕ → sq_matrix n ℤ) (u₁ : ℕ → sq_matrix n' ℤ) (U : rational_submodule n) (α β : Matrix (Fin n') (Fin n) ℚ) : Prop :=
  ∃ (d : ℕ) (A B : Matrix (Fin n') (Fin n) ℤ), 0 < d ∧ A.map (Int.cast : ℤ → ℚ) = (d : ℚ) • α ∧
    B.map (Int.cast : ℤ → ℚ) = (d : ℚ) • β ∧ ∀ N : ℕ, 0 < N → ∀ a, mv_poly_zero_coeff a ∈ U → ∀ i, (N : ℤ) ∣ ((u₁ N * A - B * u N) *ᵥ a) i
def twisted_inner_product_transfer_structure_congruence (D : flatness_data) {R : Type} [CommRing R] (a b : vec_2 D.n R) : R := a ⬝ᵥ kernel_span_preserved D.L R *ᵥ b
def spectral_sl2_analytic (D : flatness_data) (y : vec_2 D.n ℝ) (a : vec_2 D.n ℚ) : Prop := ad D.L ℝ y *ᵥ int_to_rat_coe a = 0
def algebra_intertwining_matrix (D D' : flatness_data) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) : Prop := ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α
def clifford_algebra_relations (D D' : flatness_data) (U : rational_submodule D.n) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (y : vec_2 D.n ℝ) (y₁ : vec_2 D'.n ℝ) : Prop :=
  D.stewart_theorem_identity U y ∧ y₁ ∈ D'.X ∧ ∀ x ∈ U, (∀ x' ∈ U, α *ᵥ (ad D.L ℚ x *ᵥ x') = ad D'.L ℚ (α *ᵥ x) *ᵥ (α *ᵥ x')) ∧
    ad D'.L ℝ y₁ *ᵥ int_to_rat_coe (α *ᵥ x) = rational_to_real_matrix α *ᵥ (ad D.L ℝ y *ᵥ int_to_rat_coe x)
variable (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n)
def probability_x {R : Type} (x : vec_2 D.n R) (x' : vec_2 D'.n R) : vec_2 E.n R := Sum.elim x x' ∘ e.symm
def trace_ball {R : Type} [Zero R] (A : sq_matrix D.n R) (B : sq_matrix D'.n R) : sq_matrix E.n R := reindex e e (fromBlocks A 0 0 B)
def is_product_embedding : Prop := (∀ (R : Type) [CommRing R] x x', ad E.L R (probability_x e x x') = trace_ball e (ad D.L R x) (ad D'.L R x')) ∧
  (∀ x x', probability_x e x x' ∈ E.X ↔ x ∈ D.X ∧ x' ∈ D'.X) ∧ E.y₀ = probability_x e D.y₀ D'.y₀
def good_pair_structure_bounded_linear_combination_extremality (T : transfer_structure_transfer_structure_congruence D) (T' : transfer_structure_transfer_structure_congruence D') (P : transfer_structure_transfer_structure_congruence E) : Prop := ∀ σ z z' w, P.is_Galois_equivariant_pair σ z z' w ↔ ∃ x y u x' y' u',
  T.is_Galois_equivariant_pair σ x y u ∧ T'.is_Galois_equivariant_pair σ x' y' u' ∧ z = probability_x e x x' ∧ z' = probability_x e y y' ∧ ∀ N, 0 < N → analytic_group_data N (w N) (trace_ball e (u N) (u' N))
def slice_by_index {κ κ' : Type} (θ : vec_2 D.n ℝ → κ → ℂ) (θ' : vec_2 D'.n ℝ → κ' → ℂ) (z : vec_2 E.n ℝ) (p : κ × κ') : ℂ :=
  θ (fun i => z (e (.inl i))) p.1 * θ' (fun i => z (e (.inr i))) p.2
def graded_submodule_family (U : rational_submodule D.n) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (G : rational_submodule E.n) : Prop := ∀ z, z ∈ G ↔ ∃ x ∈ U, z = probability_x e x (α *ᵥ x)
def Pair (T : transfer_structure_transfer_structure_congruence D) (T' : transfer_structure_transfer_structure_congruence D') : Prop :=
  ∃ (E : flatness_data) (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n) (P : transfer_structure_transfer_structure_congruence E), is_product_embedding e ∧ good_pair_structure_bounded_linear_combination_extremality e T T' P ∧ forward_invariant_set_structure P
end

def uniform_scaling_bound : Prop := ∀ (A : Type) [AddCommGroup A] (B : A →+ A →+ ℤ) (ρ : A → A), (∀ x y, B x y = B y x) →
  (∀ x, x ≠ 0 → 0 < B x x) → (∀ x y, B (ρ x) (ρ y) = B x y) → (∀ x, ∃ y, ρ x - x = 3 • y) → ∀ x, ρ x = x
def K : Prop := ∀ (D : flatness_data) u u', unit_congruence_pair D u u' → ∀ U U', permutation_agreement_data u U U' → Module.finrank ℚ U ≤ Module.finrank ℚ U' ∧
  (∀ V V', permutation_agreement_data u V V' → permutation_agreement_data u (U ⊓ V) (U' ⊓ V') ∧ permutation_agreement_data u (U ⊔ V) (U' ⊔ V')) ∧ permutation_agreement_data u (D.shift_deriv U) (D.shift_deriv U') ∧
  permutation_agreement_data u' (D.center_submodule U') (D.center_submodule U) ∧ (Module.finrank ℚ U' ≤ Module.finrank ℚ U → permutation_agreement_data u' U' U ∧
    ∀ N v N', D.projection_structure_step_filtration_projection U N v → D.is_dense_orbit_condition U' N' → ∃ v', D.projection_structure_step_filtration_projection U' N v' ∧ ∀ M, 0 < M → analytic_group_data M (u M * v) (v' * u M))
def frobenius_lift_framework : Prop := ∀ (D : flatness_data) u u', unit_congruence_pair D u u' → (∀ a a', specialization_structure_main u a a' → specialization_structure_main u' a' a ∧ (∀ c : ℚ, specialization_structure_main u (c • a) (c • a')) ∧
    (∀ b b', specialization_structure_main u b b' → specialization_structure_main u (a + b) (a' + b') ∧ specialization_structure_main u (ad D.L ℚ a *ᵥ b) (ad D.L ℚ a' *ᵥ b') ∧ twisted_inner_product_transfer_structure_congruence D a b = twisted_inner_product_transfer_structure_congruence D a' b' ∧
      (a = b → a' = b')) ∧ (∀ U U', permutation_agreement_data u U U' → a ∈ U → a' ∈ U') ∧ shift_invariant_data u u (ad D.L ℚ a) (ad D.L ℚ a') ∧
    ∀ A, a = mv_poly_zero_coeff A → ∃ A', a' = mv_poly_zero_coeff A' ∧ ∀ N : ℕ, 0 < N → ∀ i, (N : ℤ) ∣ (u N *ᵥ A - A') i) ∧
  (∀ U U' : rational_submodule D.n, (∀ a ∈ U, ∃ a' ∈ U', specialization_structure_main u a a') → permutation_agreement_data u U U') ∧
  (∀ a B, shift_invariant_data u u (ad D.L ℚ a) B → ∃ a', specialization_structure_main u a a' ∧ B = ad D.L ℚ a') ∧
  ∀ α β (Q : Polynomial ℚ), shift_invariant_data u u α β → shift_invariant_data u u (Polynomial.aeval α Q) (Polynomial.aeval β Q)
def linear_map_compatibility_condition_transfer_structure_congruence_2 : Prop := ∀ (D D' : flatness_data) u u' v v' α, unit_congruence_pair D u u' → unit_congruence_pair D' v v' →
  (∀ β, shift_invariant_data u v α β → β.rank = α.rank ∧ (algebra_intertwining_matrix D D' α → algebra_intertwining_matrix D D' β)) ∧ ∀ U U' β, matrix_congruence_compatibility u v U α β → permutation_agreement_data u U U' →
    (permutation_agreement_data u' U' U → permutation_agreement_data v (U.map α.mulVecLin) (U'.map β.mulVecLin) ∧ permutation_agreement_data v' (U'.map β.mulVecLin) (U.map α.mulVecLin)) ∧
    ∀ V, IsCompl U V → IsCompl U' V → (∀ a ∈ V, specialization_structure_main u a a ∧ ∃ b, specialization_structure_main v (α *ᵥ a) b) →
      ∃ β₁, shift_invariant_data u v α β₁ ∧ ∀ a ∈ U', β₁ *ᵥ a = β *ᵥ a
def galois_analytic_division_framework : Prop := ∀ (D : flatness_data) (T : transfer_structure_transfer_structure_congruence D) σ y y' u, T.is_Galois_equivariant_pair σ y y' u → (∃ u', unit_congruence_pair D u u' ∧ T.is_Galois_equivariant_pair σ.symm y' y u' ∧
    ∀ N, 0 < N → ∀ x x', T.transfer_relation_at_N σ u N x x' ↔ T.transfer_relation_at_N σ.symm u' N x' x) ∧
  (∀ γ ∈ D.tag_of 3, ∀ y'' u'', T.is_Galois_equivariant_pair σ (H_det_one γ y) y'' u'' → ∃ β ∈ D.tag_of 3, y'' = H_det_one β y' ∧
    ∀ N, 0 < N → analytic_group_data N (u'' N * γ.1) (β.1 * u N)) ∧
  (∀ γ ∈ D.tag_of 3, T.is_Galois_equivariant_pair σ y (H_det_one γ y') (fun N => γ.1 * u N) ∧ T.is_Galois_equivariant_pair σ (H_det_one γ y) y' fun N => u N * γ⁻¹.1) ∧
  ∀ M x x', 0 < M → 3 ∣ M → T.transfer_relation_at_N σ u M x x' → (∀ N, N ∣ M → T.transfer_relation_at_N σ u N x x') ∧
    ∀ z z', T.transfer_relation_at_N σ u M z z' → (z ∈ orbit_action (D.tag_of M) {x} ↔ z' ∈ orbit_action (D.tag_of M) {x'})

def filter_measure_preservation_under_transfer : Prop := def_inductive_property_over_bases fun D M _ _ θ => ∀ (T : transfer_structure_transfer_structure_congruence D) σ y y' u, forward_invariant_set_structure T → T.is_Galois_equivariant_pair σ y y' u → ∀ W, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X (G_composition θ) W →
  matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X (G_composition θ) (mapped_sub (T.transfer_relation_at_N σ u M) W) ∧ (∀ x x', T.transfer_relation_at_N σ u M x x' → (x ∈ W ↔ x' ∈ mapped_sub (T.transfer_relation_at_N σ u M) W)) ∧
    (matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 D.X (G_composition θ) W → matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 D.X (G_composition θ) (mapped_sub (T.transfer_relation_at_N σ u M) W)) ∧
    matrix_quadratic_form_bounds.F.irreducible_chain_indices D.X (G_composition θ) (mapped_sub (T.transfer_relation_at_N σ u M) W) = matrix_quadratic_form_bounds.F.irreducible_chain_indices D.X (G_composition θ) W
def zero_sum_existence : Prop := ∀ (D : flatness_data) (C : D.galois_descent_data_approximation_admissibility), forward_invariant_set_structure (transfer_from_class C)
def small_height_null_vector : Prop := ∀ (D : flatness_data) (T : transfer_structure_transfer_structure_congruence D) σ x' x u U y B, forward_invariant_set_structure T → T.is_Galois_equivariant_pair σ x' x u → D.compatible_tau_lie U y → x' ∈ B → B ⊆ D.X → D.prime_set B →
  (∀ b ∈ B, ∃ z ∈ orbit_action (D.tag_of 3) (D.shifted_set U y), T.transfer_relation_at_N σ u 3 b z) →
    ∃ γ ∈ D.tag_of 3, x ∈ H_det_one γ '' D.shifted_set U y ∧ T.transfer_set_map σ u B (H_det_one γ '' D.shifted_set U y)
def pigeonhole_height_bound_height_comparison_framework : Prop := ∀ (D : flatness_data) (T : transfer_structure_transfer_structure_congruence D) σ x' x u U U' B, T.is_Galois_equivariant_pair σ x' x u → D.stewart_theorem_identity U x → D.field_data (D.shifted_set U x) x →
  x' ∈ B → T.transfer_set_map σ u B (D.shifted_set U x) → D.stewart_theorem_identity U' x' → D.subadditive_monotone_function_weight_system_pairing_2 B U' → permutation_agreement_data u U' U
def existence_of_good_step : Prop := ∀ (D : flatness_data) (T : transfer_structure_transfer_structure_congruence D) σ y' y u₀ U y₀, forward_invariant_set_structure T → T.is_Galois_equivariant_pair σ y' y u₀ → D.stewart_theorem_identity U y₀ → ∃ U' x' x u,
  D.stewart_theorem_identity U' x' ∧ D.field_data (D.shifted_set U y₀) x ∧ T.is_Galois_equivariant_pair σ x' x u ∧ permutation_agreement_data u U' U ∧
    mapped_sub (flip (T.transfer_relation_at_N σ u₀ 3)) (orbit_action (D.tag_of 3) (D.shifted_set U y₀)) ⊆ orbit_action (D.tag_of 3) (D.shifted_set U' x')
def rank_preserving_extension : Prop := ∀ (D : flatness_data) (T : transfer_structure_transfer_structure_congruence D) σ y y' u U, forward_invariant_set_structure T → T.is_Galois_equivariant_pair σ y y' u → D.stewart_theorem_identity U y → ∃ U', D.stewart_theorem_identity U' y' ∧
  permutation_agreement_data u U U' ∧ Module.finrank ℚ U' = Module.finrank ℚ U ∧ D.ex_mem_degree_sum U' y' = D.ex_mem_degree_sum U y ∧
    ∀ x ∈ D.shifted_set U y, ∃ x' ∈ D.shifted_set U' y', ∃ v, T.is_Galois_equivariant_pair σ x x' v ∧ ∀ N, 0 < N → ∃ γ ∈ D.tag_of 3,
      H_det_one γ '' D.shifted_set U' y' = D.shifted_set U' y' ∧ analytic_group_data N (v N) (γ.1 * u N)

def divisor_pairs : Prop := ∀ D D' : flatness_data, ∃ (E : flatness_data) (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n), is_product_embedding e
def holds_for_all_fields (P : ∀ D D' E : flatness_data, (Fin D.n ⊕ Fin D'.n ≃ Fin E.n) → Prop) : Prop := ∀ D D' E e, is_product_embedding e → P D D' E e
def direct_sum_preserves_structure : Prop := holds_for_all_fields fun D D' E e => (∀ M γ, 3 ∣ M → (γ ∈ E.tag_of M ↔ ∃ a ∈ D.tag_of M, ∃ b ∈ D'.tag_of M, γ.1 = trace_ball e a.1 b.1)) ∧
  (∀ (a : gl_int D.n) (b : gl_int D'.n), ∃ γ : gl_int E.n, γ.1 = trace_ball e a.1 b.1) ∧ ∀ x ∈ D.X, ∀ x' ∈ D'.X,
    E.co E.y₀ (probability_x e x x') = probability_x e (D.co D.y₀ x) (D'.co D'.y₀ x') ∧ ∀ g g', E.twisted_determinant (trace_ball e g g') (probability_x e x x') = D.twisted_determinant g x * D'.twisted_determinant g' x'
def matrix_entries_regulated : Prop := holds_for_all_fields fun D D' E e => ∀ (T : transfer_structure_transfer_structure_congruence D) (T' : transfer_structure_transfer_structure_congruence D'), ∃ P : transfer_structure_transfer_structure_congruence E, good_pair_structure_bounded_linear_combination_extremality e T T' P
def direct_sum_preserves_base_change : Prop := holds_for_all_fields fun D D' E e => ∀ (M : ℕ) (κ κ' : Type) [Fintype κ] [Fintype κ'] (θ : vec_2 D.n ℝ → κ → ℂ) 𝒯
  (θ' : vec_2 D'.n ℝ → κ' → ℂ) hl_bound, 0 < M → 3 ∣ M → D.Base M θ 𝒯 → D'.Base M θ' hl_bound → ∀ W, approx_def E M W ↔ matrix_quadratic_form_bounds.F.ring_like_structure_on_relation E.X (G_composition (slice_by_index e θ θ')) W
def is_pi_partial_homeomorph : Prop := ∀ (D D' : flatness_data) (C : D.galois_descent_data_approximation_admissibility) (C' : D'.galois_descent_data_approximation_admissibility), Pair (transfer_from_class C) (transfer_from_class C')
def orbit_characterization_via_exponential : Prop := ∀ (D : flatness_data) U y, D.compatible_tau_lie U y → ∀ x, x ∈ D.shifted_set U y ↔ ∃ Y ∈ real_span_lie U, x = NormedSpace.exp (ad D.L ℝ Y) *ᵥ y
def compatibility_of_orbit_translations : Prop := ∀ (D D' : flatness_data) U α y y₁, clifford_algebra_relations D D' U α y y₁ → ∀ x ∈ D.shifted_set U y, y₁ + rational_to_real_matrix α *ᵥ (x - y) ∈ D'.X
def direct_sum_submodule_correspondence : Prop := holds_for_all_fields fun D D' E e => (∀ U α, ∃ G, graded_submodule_family e U α G) ∧
  (∀ G : rational_submodule E.n, (∀ x', probability_x e 0 x' ∈ G → x' = 0) → ∃ U α, graded_submodule_family e U α G) ∧ ∀ U α G, graded_submodule_family e U α G →
    Module.finrank ℚ G = Module.finrank ℚ U ∧ (∀ x x', probability_x e x x' ∈ real_span_lie G ↔ x ∈ real_span_lie U ∧ x' = rational_to_real_matrix α *ᵥ x) ∧
    ∀ y y₁, E.stewart_theorem_identity G (probability_x e y y₁) ↔ clifford_algebra_relations D D' U α y y₁
def tensor_compatibility_under_direct_sum : Prop := ∀ (D D' : flatness_data) (T : transfer_structure_transfer_structure_congruence D) (T' : transfer_structure_transfer_structure_congruence D') σ U α y y' u y₁ tensor_compat_var v, Pair T T' → clifford_algebra_relations D D' U α y y₁ →
  T.is_Galois_equivariant_pair σ y y' u → T'.is_Galois_equivariant_pair σ y₁ tensor_compat_var v → ∃ U' β, clifford_algebra_relations D D' U' β y' tensor_compat_var ∧ permutation_agreement_data u U U' ∧
    Module.finrank ℚ U' = Module.finrank ℚ U ∧ matrix_congruence_compatibility u v U α β ∧ ∀ N, 0 < N → ∀ x ∈ D.shifted_set U y, ∃ x' ∈ D.shifted_set U' y',
      T.transfer_relation_at_N σ u N x x' ∧ T'.transfer_relation_at_N σ v N (y₁ + rational_to_real_matrix α *ᵥ (x - y)) (tensor_compat_var + rational_to_real_matrix β *ᵥ (x' - y'))
def eventual_degree_stabilization : Prop := ∀ D : flatness_data, (∃ U, IsCompl U (D.center_submodule U) ∧ (∀ a, a ∈ D.center_submodule U ↔ ∀ x ∈ D.X, spectral_sl2_analytic D x a) ∧
    ∀ y ∈ D.X, D.stewart_theorem_identity U y ∧ y ∈ real_span_lie U ∧ ∀ V, D.stewart_theorem_identity V y → V ≤ U) ∧ ∀ y ∈ D.X, (∀ a, a ∈ D.center_submodule (D.minimal_sub_object y) ↔ spectral_sl2_analytic D y a) ∧
  (∀ z, ad D.L ℝ y *ᵥ z = 0 → 0 ≤ twisted_inner_product_transfer_structure_congruence D z z → z = 0) ∧ ∀ U, D.shift_deriv U = U → ∀ a ∈ real_span_lie U, ∀ z ∈ real_span_lie (D.center_submodule U), twisted_inner_product_transfer_structure_congruence D a z = 0
def commutant_extension_with_group_action : Prop := ∀ (D D' : flatness_data) β, D.structure_sigma_decomposition_and_lattice D' β → (rational_to_real_matrix β).mulVec '' D.X = D'.X ∧ ∀ M, 0 < M → ∃ M', 0 < M' ∧ M ∣ M' ∧
  ∀ γ ∈ D.tag_of M', ∃ γ' ∈ D'.tag_of M, int_vec_to_rat γ' * β = β * int_vec_to_rat γ
def proper_analytic_action_data {D D' : flatness_data} (T : transfer_structure_transfer_structure_congruence D) (T' : transfer_structure_transfer_structure_congruence D') (σ : ℂ ≃+* ℂ) (u : ℕ → sq_matrix D.n ℤ) (v : ℕ → sq_matrix D'.n ℤ)
    (α β : Matrix (Fin D'.n) (Fin D.n) ℚ) : Prop :=
  ∀ M, 0 < M → ∃ M', 0 < M' ∧ ∀ x x', T.transfer_relation_at_N σ u M' x x' → T'.transfer_relation_at_N σ v M (rational_to_real_matrix α *ᵥ x) (rational_to_real_matrix β *ᵥ x')
def tensor_extension_with_matrix_compatibility : Prop := ∀ (D D' : flatness_data) (T : transfer_structure_transfer_structure_congruence D) (T' : transfer_structure_transfer_structure_congruence D') σ α y y' y'' u v, Pair T T' → D.structure_sigma_decomposition_and_lattice D' α → T.is_Galois_equivariant_pair σ y y' u →
  T'.is_Galois_equivariant_pair σ (rational_to_real_matrix α *ᵥ y) y'' v → ∃ β, D.structure_sigma_decomposition_and_lattice D' β ∧ shift_invariant_data u v α β ∧ y'' = rational_to_real_matrix β *ᵥ y' ∧ proper_analytic_action_data T T' σ u v α β

def exists_multiplicative_polynomial_on_roots : Prop := ∀ f : Polynomial ℚ, f ≠ 0 → ∃ P : Polynomial ℚ, Set.InjOn (Polynomial.aeval · P) (f.rootSet ℂ) ∧
  ∀ a ∈ f.rootSet ℂ, Polynomial.aeval a P ≠ 0 ∧ ∀ b ∈ f.rootSet ℂ, a + b ∈ f.rootSet ℂ →
    Polynomial.aeval (a + b) P = Polynomial.aeval a P * Polynomial.aeval b P
def algebraic_integer_fixed_vector : Prop := ∀ (D : flatness_data), ∀ y ∈ D.X, ∀ a, spectral_sl2_analytic D y a → ∃ (α : sq_matrix D.n ℚ) (Q : Polynomial ℚ), D.structure_sigma_decomposition_and_lattice D α ∧ rational_to_real_matrix α *ᵥ y = y ∧
  Q.eval 1 = 0 ∧ ad D.L ℚ a = Polynomial.aeval α Q
def pair_transition_existence : Prop := ∀ (D : flatness_data) (T : transfer_structure_transfer_structure_congruence D) σ y y' u a, Pair T T → T.is_Galois_equivariant_pair σ y y' u → spectral_sl2_analytic D y a → ∃ a', spectral_sl2_analytic D y' a' ∧ specialization_structure_main u a a'
def wronskian_divisibility_by_gcd {D : flatness_data} (c : is_full_data_package D) (f : Fin (c.N + 1) → vec_2 D.n ℝ → ℂ) (y : vec_2 D.n ℝ) : ℂ := (Matrix.of fun i => Fin.cons (f i y)
  fun p => fderiv ℂ (fun v => f i (c.pt v)) (c.cd y) (Pi.single p 1) : Matrix (Fin (c.N + 1)) (Fin (c.N + 1)) ℂ).det
def nonvanishing_jacobian_condition : Prop := def_inductive_property_over_bases fun D _ κ _ θ => ∀ c : is_full_data_package D, ∀ y ∈ D.X, c.N = D.ex_mem_degree_sum ⊤ y ∧
  ∃ I : Fin (c.N + 1) → κ, wronskian_divisibility_by_gcd c (fun i x => θ x (I i)) y ≠ 0
def determinant_cross_symmetry : Prop := ∀ (D : flatness_data) (C : D.galois_descent_data_approximation_admissibility) (c : is_full_data_package D) σ y y' u (M w : ℕ) (ι : Type) (F F' : ι → vec_2 D.n ℝ → ℂ), 0 < M →
  3 ∣ M → C.is_Galois_equivariant_pair σ y y' u → (∀ i, D.tangent_space_structure M w (F i) ∧ D.tangent_space_structure M w (F' i)) →
  (∀ x x', C.transfer_relation_at_N σ u M x x' → sieve_parameter_conditions (fun i => σ (F i x)) fun i => F' i x') → ∀ I J : Fin (c.N + 1) → ι,
    σ (wronskian_divisibility_by_gcd c (F ∘ I) y) * wronskian_divisibility_by_gcd c (F' ∘ J) y' = σ (wronskian_divisibility_by_gcd c (F ∘ J) y) * wronskian_divisibility_by_gcd c (F' ∘ I) y'
def SL : Prop := ∀ (D : flatness_data) α, D.structure_sigma_decomposition_and_lattice D α → (∀ M, 0 < M → ∃ M', 0 < M' ∧ ∀ k f, D.tangent_space_structure M k f →
    D.tangent_space_structure M' k fun x => f (rational_to_real_matrix α *ᵥ x) / D.twisted_determinant (α.map (Rat.cast : ℚ → ℂ)) x ^ k) ∧ ∀ c : is_full_data_package D, ∀ y ∈ D.X,
  D.twisted_determinant (α.map (Rat.cast : ℚ → ℂ)) y ≠ 0 ∧ AnalyticAt ℂ (fun v => c.cd (rational_to_real_matrix α *ᵥ c.pt v)) (c.cd y) ∧ (rational_to_real_matrix α *ᵥ y = y →
    ∑ p, fderiv ℂ (fun v => c.cd (rational_to_real_matrix α *ᵥ c.pt v)) (c.cd y) (Pi.single p 1) p = (α.map (Rat.cast : ℚ → ℂ) * D.pm y).trace)
def analytic_sym_deriv_in_lie : Prop := ∀ (D : flatness_data) (C : D.galois_descent_data_approximation_admissibility) σ α β y y' u, D.structure_sigma_decomposition_and_lattice D α → D.structure_sigma_decomposition_and_lattice D β → rational_to_real_matrix α *ᵥ y = y → rational_to_real_matrix β *ᵥ y' = y' →
  C.is_Galois_equivariant_pair σ y y' u → proper_analytic_action_data (transfer_from_class C) (transfer_from_class C) σ u u α β →
    σ (α.map (Rat.cast : ℚ → ℂ) * D.pm y).trace = (β.map (Rat.cast : ℚ → ℂ) * D.pm y').trace
def subadditive_max_achieved : Prop := ∀ (D : flatness_data) (C : D.galois_descent_data_approximation_admissibility) σ y y' u a a', C.is_Galois_equivariant_pair σ y y' u → spectral_sl2_analytic D y a → specialization_structure_main u a a' →
  σ (I * (twisted_inner_product_transfer_structure_congruence D y (int_to_rat_coe a) : ℝ)) = I * (twisted_inner_product_transfer_structure_congruence D y' (int_to_rat_coe a') : ℝ)
def main_implication_chain_1_transfer_structure_congruence : Prop := galois_analytic_division_framework → K → frobenius_lift_framework → eventual_degree_stabilization → is_pi_partial_homeomorph → pair_transition_existence → subadditive_max_achieved → F.product_ideal_membership_ideal_membership_bounds
def main_theorem_chain_matrix_quadratic_form_bounds : Prop := F.gram_matrix_determinant → F.galois_gl_finite_fiber → F.field_descent_valuation → F.axiom_dimension_formula → F.special_element_in_closure → F.main_rank_bound → galois_analytic_division_framework → K → zero_sum_existence → rank_preserving_extension → F.product_ideal_membership_ideal_membership_bounds → lie_lattice_transfer_property_matrix_quadratic_form_bounds
def main_implication_chain_3_transfer_structure_congruence : Prop := F.field_descent_valuation → galois_analytic_division_framework → K → frobenius_lift_framework → linear_map_compatibility_condition_transfer_structure_congruence_2 → eventual_degree_stabilization → compatibility_of_orbit_translations → is_pi_partial_homeomorph → tensor_compatibility_under_direct_sum → pair_transition_existence → subadditive_max_achieved → homomorphism_compatibility
def main_implication_chain_4_transfer_structure_congruence : Prop := uniform_scaling_bound → galois_analytic_division_framework → frobenius_lift_framework → eventual_degree_stabilization → is_pi_partial_homeomorph → pair_transition_existence → ring_homomorphism_properties
def relation_preservation_under_U : Prop := ∀ (D : flatness_data) (C : D.galois_descent_data_approximation_admissibility) σ y u U, C.is_Galois_equivariant_pair σ y y u → D.stewart_theorem_identity U y → permutation_agreement_data u U U
def central_element_commutation_transfer_structure_congruence : Prop := ∀ (D : flatness_data) (C : D.galois_descent_data_approximation_admissibility) σ y y' u, C.is_Galois_equivariant_pair σ y y' u → ∀ z : sq_matrix D.n ℤ,
  (∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z) → ∀ N, 0 < N → analytic_group_data N (u N * z) (z * u N)
def main_theorem_analytic_galois_covering : Prop := matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3 → matrix_quadratic_form_bounds.F.base_case_prop → F.theta_abelian_variety_heights → F.axiom_dimension_formula → F.axiom_equivariance → F.special_element_in_closure → F.axiom_finite_centers_finite → F.spec_condition_b → valuation_compatible_data.automorphic_function_algebra → torus_shift_covering → master_axioms → lie_lattice_transfer_property_matrix_quadratic_form_bounds → galois_characterization
def non_abelian_decomposition_property : Prop := holds_for_all_fields fun D D' E e => ∀ (C : D.galois_descent_data_approximation_admissibility) (C' : D'.galois_descent_data_approximation_admissibility) M U α G y y₁, 0 < M → 3 ∣ M → clifford_algebra_relations D D' U α y y₁ →
  graded_submodule_family e U α G → matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 E.X (G_composition (slice_by_index e (C.θ M) (C'.θ M))) (orbit_action (E.tag_of M) (E.shifted_set G (probability_x e y y₁))) ∧ (D.trivial_ad_span_condition y → D'.trivial_ad_span_condition y₁ →
    matrix_quadratic_form_bounds.F.homogeneous_span_condition (slice_by_index e (C.θ M) (C'.θ M)) matrix_quadratic_form_bounds.F.algebraic_closure_Q_galois_stabilizer_arithmetic (orbit_action (E.tag_of M) (E.shifted_set G (probability_x e y y₁))))

def bounded_rational_submodule {n : ℕ} (U : rational_submodule n) (X : ℕ) : Prop := U ≤ Submodule.span ℚ {x ∈ U | ∃ a, x = mv_poly_zero_coeff a ∧ ∀ i, |a i| ≤ X}
def commutator_set (D : flatness_data) (U V : rational_submodule D.n) : rational_submodule D.n := ⨅ x ∈ U, V.comap (ad D.L ℚ x).mulVecLin
def root_data_structure (D : flatness_data) (U : rational_submodule D.n) (t : vec_2 D.n ℤ) (y : vec_2 D.n ℝ) : Prop := mv_poly_zero_coeff t ∈ U ∧ ∀ a ∈ U, ad D.L ℚ a *ᵥ mv_poly_zero_coeff t = 0 → spectral_sl2_analytic D y a
def exists_norm_bounding_vector : Prop := ∀ D : flatness_data, ∃ t : vec_2 D.n ℤ, ∀ x ∈ D.X, ‖x‖ ≤ -twisted_inner_product_transfer_structure_congruence D (int_to_rat_coe (mv_poly_zero_coeff t)) x
def analytic_diophantine_approximation : Prop := ∀ (D : flatness_data) t U y N v, (∀ x ∈ D.X, ‖x‖ ≤ -twisted_inner_product_transfer_structure_congruence D (int_to_rat_coe (mv_poly_zero_coeff t)) x) → D.compatible_tau_lie U y → D.projection_structure_step_filtration_projection U N v →
  ∃ y₁ ∈ D.shifted_set U y, root_data_structure D U (v *ᵥ t) y₁
def bounded_subspace_existence : Prop := ∀ D : flatness_data, ∃ c : ℕ, ∀ U X, bounded_rational_submodule U X → (∀ y, D.compatible_tau_lie U y → ∃ N ≤ (X + 2) ^ c, D.is_dense_orbit_condition U N) ∧
  ∀ V, bounded_rational_submodule V X → bounded_rational_submodule (U ⊓ V) ((X + 2) ^ c) ∧ bounded_rational_submodule (commutator_set D U V) ((X + 2) ^ c)
def existence_of_special_jets : Prop := ∀ (D : flatness_data) P P' (c : ℝ), 0 < c → ∃ C : ℝ, ∀ x x' (A B : sq_matrix D.n ℤ) (ν : ℝ), D.GoodValuationFamily P c x → D.GoodValuationFamily P' c x' →
  (matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds A)ᵀ * D.real_quadratic_operator x' = D.real_quadratic_operator x * matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds B → 0 < ν → (B * A).trace ≤ ν → ∀ i j, |(A i j : ℝ)| ≤ C * ν
def iterated_tower_bounds : Prop := ∀ (D : flatness_data) (C : D.galois_descent_data_approximation_admissibility) σ y u U t y₁, C.is_Galois_equivariant_pair σ y y u → D.stewart_theorem_identity U y → y₁ ∈ D.shifted_set U y → root_data_structure D U t y₁ →
  ∃ t' x v, x ∈ D.shifted_set U y ∧ C.is_Galois_equivariant_pair σ y₁ x v ∧ root_data_structure D U t' x ∧ twisted_inner_product_transfer_structure_congruence D t' t' = twisted_inner_product_transfer_structure_congruence D t t
def approximation_hypotheses_valuation_definitions : Prop := ∀ (D : flatness_data) P P' (c : ℝ), 0 < c → ∃ k : ℕ, ∀ y U (X Y : ℕ), D.GoodValuationFamily P c y → D.stewart_theorem_identity U y → D.is_dense_orbit_condition U X →
  ∃ S : Finset (vec_2 D.n ℝ), S.card ≤ (X + Y + 2) ^ k ∧ ∀ t, ∀ x ∈ D.shifted_set U y, ∀ γ ∈ D.tag_of 3, root_data_structure D U t x → |twisted_inner_product_transfer_structure_congruence D t t| ≤ Y →
    D.GoodValuationFamily P' c (H_det_one γ x) → H_det_one γ x ∈ S
def diophantine_approximation_and_covering : Prop := ∀ (D : flatness_data) (C : D.galois_descent_data_approximation_admissibility) k y, C.closure_under_ops_analytic_closure_operations k y → (∀ γ ∈ D.tag_of 3, C.closure_under_ops_analytic_closure_operations k (H_det_one γ y)) ∧
  (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ∃ u, C.is_Galois_equivariant_pair σ y y u) ∧ ∀ x (S : Finset (vec_2 D.n ℝ)),
    (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ∃ x' ∈ S, ∃ v, C.is_Galois_equivariant_pair σ x x' v) →
      ∃ k₁, C.closure_under_ops_analytic_closure_operations k₁ x ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * S.card
def polynomial_pairing : Prop := ∀ D : flatness_data, (∀ U t y x, D.stewart_theorem_identity U y → U ≤ D.minimal_sub_object y → U ≠ ⊥ → x ∈ D.shifted_set U y → root_data_structure D U t x → D.minimal_sub_object x < D.minimal_sub_object y) ∧
  ∀ y ∈ D.X, (∃ N, D.low_rank_decomposition_circuit_complexity_encoding_3 y N) ∧ ∀ N, D.low_rank_decomposition_circuit_complexity_encoding_3 y N → (∀ γ ∈ D.tag_of 3, D.low_rank_decomposition_circuit_complexity_encoding_3 (H_det_one γ y) N) ∧
    ∃ U, D.good_sequence_properties U y ∧ D.ex_mem_degree_sum U y = D.sd y ∧ D.is_dense_orbit_condition U N
def polynomial_nor_bound : Prop := ∀ D : flatness_data, ∃ k : ℕ, ∀ U y x X N₁, D.compatible_tau_lie U y → U ≤ D.minimal_sub_object y → x ∈ D.shifted_set U y → D.is_dense_orbit_condition U X → D.low_rank_decomposition_circuit_complexity_encoding_3 x N₁ →
  ∃ N, D.low_rank_decomposition_circuit_complexity_encoding_3 y N ∧ N ≤ (X + N₁ + 2) ^ k
def main_conditional_theorem_transfer_structure_congruence : Prop := torus_shift_covering → def_integral_approximation_bound → F.theta_abelian_variety_heights → F.axiom_equivariance → galois_analytic_division_framework → exists_norm_bounding_vector → analytic_diophantine_approximation → iterated_tower_bounds → approximation_hypotheses_valuation_definitions → diophantine_approximation_and_covering → polynomial_pairing → polynomial_nor_bound → ∀ S, subspace_reduction S
def conditional_implication_transfer_structure_congruence : Prop := matrix_quadratic_form_bounds.matrix_bound_from_data.degree_bound_and_log_growth → F.spec_condition_b → polynomial_pairing → second_main_implication_statement

def is_valid_representation_pair {g : ℕ} (D : flatness_data) (ρ : vec_2 D.n ℚ →ₗ[ℚ] matrix_quadratic_form_bounds.real_matrix g ℚ) (π : matrix_quadratic_form_bounds.valuation_ring_structure g → vec_2 D.n ℝ) : Prop := Function.Injective ρ ∧
  (∀ A, matrix_quadratic_form_bounds.subring_second_projection_condition A ↔ A ∈ LinearMap.range ρ) ∧ (∀ a, (∃ b, a = mv_poly_zero_coeff b) ↔ ∃ B, ρ a = matrix_quadratic_form_bounds.int_to_rat_matrix B) ∧
  (∀ x x', ρ (ad D.L ℚ x *ᵥ x') = ρ x * ρ x' - ρ x' * ρ x) ∧ Set.BijOn π (matrix_quadratic_form_bounds.symm_implies g) D.X ∧
  ∀ τ ∈ matrix_quadratic_form_bounds.symm_implies g, matrix_quadratic_form_bounds.cast_to_complex τ = (2 : ℝ) • ∑ i, π τ i • matrix_quadratic_form_bounds.toR (ρ (Pi.single i 1))
def induction_scheme_height_bound_dynamical_systems (P : ∀ (g : ℕ) (D : flatness_data), (vec_2 D.n ℚ →ₗ[ℚ] matrix_quadratic_form_bounds.real_matrix g ℚ) → (matrix_quadratic_form_bounds.valuation_ring_structure g → vec_2 D.n ℝ) → Prop) : Prop :=
  ∀ g D ρ π, is_valid_representation_pair D ρ π → P g D ρ π
def valid_pair_exists_for_all_g : Prop := ∀ g, ∃ (D : flatness_data) (ρ : vec_2 D.n ℚ →ₗ[ℚ] matrix_quadratic_form_bounds.real_matrix g ℚ), ∃ π, is_valid_representation_pair D ρ π
def commuting_representation_condition_transfer_structure_congruence : Prop := induction_scheme_height_bound_dynamical_systems fun g D ρ _ => ∀ γ, preserves_structure D.L D.y₀ γ → ∃ β : matrix_quadratic_form_bounds.multiplicative_submultiplicative g, ∀ a, ρ (int_vec_to_rat γ *ᵥ a) * matrix_quadratic_form_bounds.int_to_rat_matrix β.1 = matrix_quadratic_form_bounds.int_to_rat_matrix β.1 * ρ a
def transition_relation_def {g : ℕ} {D : flatness_data} (ρ : vec_2 D.n ℚ →ₗ[ℚ] matrix_quadratic_form_bounds.real_matrix g ℚ) (π : matrix_quadratic_form_bounds.valuation_ring_structure g → vec_2 D.n ℝ) (T : transfer_structure_transfer_structure_congruence D) : Prop := ∀ σ x x' u,
  T.is_Galois_equivariant_pair σ x x' u ↔ analytic_group_data 3 (u 3) 1 ∧ ∃ τ τ' v, ∃ β : matrix_quadratic_form_bounds.multiplicative_submultiplicative g, matrix_quadratic_form_bounds.is_Galois_equivariant_pair σ τ τ' v ∧ x = π τ ∧ x' = π (matrix_quadratic_form_bounds.H_det_one β.1 τ') ∧
    ∀ N, 0 < N → ∀ a A B, matrix_quadratic_form_bounds.int_to_rat_matrix A = ρ (mv_poly_zero_coeff a) → matrix_quadratic_form_bounds.int_to_rat_matrix B = ρ (mv_poly_zero_coeff (u N *ᵥ a)) → matrix_quadratic_form_bounds.approx_mod_integer N (β.1 * v N * A) (B * (β.1 * v N))
def automorphism_preserves_coefficients : Prop := induction_scheme_height_bound_dynamical_systems fun _ D ρ π => ∃ T : transfer_structure_transfer_structure_congruence D, transition_relation_def ρ π T ∧ ∀ σ τ τ' v, matrix_quadratic_form_bounds.is_Galois_equivariant_pair σ τ τ' v → matrix_quadratic_form_bounds.approx_mod_integer 3 (v 3) 1 →
  ∃ u, T.is_Galois_equivariant_pair σ (π τ) (π τ') u ∧ ∀ N, 0 < N → ∀ a A B, matrix_quadratic_form_bounds.int_to_rat_matrix A = ρ (mv_poly_zero_coeff a) → matrix_quadratic_form_bounds.int_to_rat_matrix B = ρ (mv_poly_zero_coeff (u N *ᵥ a)) →
    matrix_quadratic_form_bounds.approx_mod_integer N (v N * A) (B * v N)
structure separation_and_homogeneous_bound_structure (D : flatness_data) (M M' k : ℕ) {κ : Type} [Fintype κ] (θ : vec_2 D.n ℝ → κ → ℂ) : Prop where
  G_composition : 0 < k ∧ 0 < M' ∧ 3 ∣ M ∧ M ∣ M' ∧ ∀ i, D.tangent_space_structure M' k fun y => θ y i
  sep : ∀ y ∈ D.X, ∀ y' ∈ D.X, sieve_parameter_conditions (θ y) (θ y') → y' ∈ orbit_action (D.tag_of M) {y}
  injective_linear_preserves_rank : ∀ y, D.germ_structure_main_theorem y → ∀ s : ℂ, (∀ i, deriv (fun t => θ (y t) i) 0 = s * θ (y 0) i) →
    ∀ i, deriv (fun t => D.co D.y₀ (y t) i) 0 = 0
  D_orthogonal_to_basis : ∀ x ∈ D.X, ∃ (j : ℕ) (h : MvPolynomial κ ℂ), 0 < j ∧ h.IsHomogeneous j ∧ eval (θ x) h ≠ 0 ∧ ∀ ε : ℝ, 0 < ε →
    ∃ K ⊆ D.X, IsCompact K ∧ ∀ y ∈ D.X, ε * ‖θ y‖ ^ j ≤ ‖eval (θ y) h‖ → θ y ≠ 0 → y ∈ orbit_action (D.tag_of M') K
def separation_implies_finiteness : Prop := ∀ (D : flatness_data) M M' k (κ : Type) [Fintype κ] (θ : vec_2 D.n ℝ → κ → ℂ), separation_and_homogeneous_bound_structure D M M' k θ →
  ∀ W, approx_def D M W → matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X (G_composition θ) W
def product_separation_structure : Prop := holds_for_all_fields fun D D' E e => ∀ M M' k k' (κ κ' : Type) [Fintype κ] [Fintype κ'] (θ : vec_2 D.n ℝ → κ → ℂ)
  (θ' : vec_2 D'.n ℝ → κ' → ℂ), separation_and_homogeneous_bound_structure D M M' k θ → separation_and_homogeneous_bound_structure D' M M' k' θ' → separation_and_homogeneous_bound_structure E M M' (k * k')
    (slice_by_index e (fun x (I : Fin k' → κ) => ∏ j, θ x (I j)) fun x (I : Fin k → κ') => ∏ j, θ' x (I j))
def integral_dependence_pred : Prop := induction_scheme_height_bound_dynamical_systems fun _ D ρ π => ∀ T, transition_relation_def ρ π T → ∀ M, 0 < M → 3 ∣ M → ∃ (M' k r : ℕ) (θ : vec_2 D.n ℝ → Fin r → ℂ),
  separation_and_homogeneous_bound_structure D M M' k θ ∧ ∀ σ y y' u, T.is_Galois_equivariant_pair σ y y' u → ∃ A : Matrix (Fin r) (Fin r) ℂ,
    ∀ x x', T.transfer_relation_at_N σ u M' x x' → sieve_parameter_conditions (fun i => σ (θ x i)) (A *ᵥ θ x')
def T_structure : Prop := induction_scheme_height_bound_dynamical_systems fun _ _ ρ π => ∀ T, transition_relation_def ρ π T → ∀ (D : flatness_data) (C : D.galois_descent_data_approximation_admissibility), Pair (transfer_from_class C) T
def main_theorem_hypotheses_transfer_structure_congruence : Prop := galois_analytic_division_framework → K → linear_map_compatibility_condition_transfer_structure_congruence_2 → tensor_compatibility_under_direct_sum → valid_pair_exists_for_all_g → automorphism_preserves_coefficients → T_structure → real_transfer_property
end almost_complex_lattice_automorphic.transfer_structure_congruence
