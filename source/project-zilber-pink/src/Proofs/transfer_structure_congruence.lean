import Proofs.local_injective_parametrization
import Proofs.automorphic_forms_approximation
import Proofs.analytic_chart_polynomial_data
import Proofs.lie_module_prime_filter
import Proofs.lie_ideal_theta_series

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_structure_congruence
open Matrix Complex MvPolynomial almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open matrix_quadratic_form_bounds.F (theta_specialization g_S_bound)
open almost_complex_lattice_automorphic.group_action_analytic_solution (chart_data_structure)

structure transfer_structure_transfer_structure_congruence (D : data_bundle_almost_complex_lattice_automorphic) where
  is_Galois_equivariant_pair : D.structure_special_element_closure_congruence
  wf : ∀ σ y y' u, is_Galois_equivariant_pair σ y y' u → y ∈ D.X ∧ y' ∈ D.X ∧ congruent_mod_n 3 (u 3) 1 ∧
    (∀ N N', 0 < N' → N ∣ N' → congruent_mod_n N (u N) (u N')) ∧ ∀ N : ℕ, 0 < N → ∀ a,
      congruent_mod_n N (u N * ad D.L ℤ a) (ad D.L ℤ (u N *ᵥ a) * u N) ∧
        ((∀ x ∈ D.X, ad D.L ℝ x *ᵥ int_to_rat_coe (cast_vec_int_to_rat a) = 0) → ∀ i, (N : ℤ) ∣ (u N *ᵥ a - a) i)
  one : ∀ y ∈ D.X, ∀ y' u, is_Galois_equivariant_pair (RingEquiv.refl ℂ) y y' u ↔
    ∃ γ ∈ D.tag_of 3, y' = multiplicative_action_instance γ y ∧ ∀ N, 0 < N → congruent_mod_n N (u N) γ.1
  inv : ∀ σ y y' u, is_Galois_equivariant_pair σ y y' u → ∃ u', is_Galois_equivariant_pair σ.symm y' y u' ∧ ∀ N, 0 < N → congruent_mod_n N (u' N * u N) 1
  mul : ∀ σ σ' y y' y'' u u', is_Galois_equivariant_pair σ y y' u → is_Galois_equivariant_pair σ' y' y'' u' → is_Galois_equivariant_pair (σ.trans σ') y y'' fun N => u' N * u N
  tot : ∀ M σ y y' u, 0 < M → 3 ∣ M → is_Galois_equivariant_pair σ y y' u → ∀ x ∈ D.X, ∃ x' v, is_Galois_equivariant_pair σ x x' v ∧ congruent_mod_n M (v M) (u M)
section
variable {D D' E : data_bundle_almost_complex_lattice_automorphic} {n n' : ℕ}
def transfer_from_class (C : D.galois_descent_data_approximation_admissibility) : transfer_structure_transfer_structure_congruence D := ⟨C.is_Galois_equivariant_pair, C.wf, C.one, C.inv, C.mul, fun M σ y y' u a b h x hx =>
  ((C.lin M σ y y' u a b h).choose_spec.2 x hx).1⟩
def transfer_structure_transfer_structure_congruence.transfer_relation_at_N (T : transfer_structure_transfer_structure_congruence D) (σ : ℂ ≃+* ℂ) (u : ℕ → sq_matrix D.n ℤ) (N : ℕ) (x x' : vec_2 D.n ℝ) : Prop :=
  ∃ v, T.is_Galois_equivariant_pair σ x x' v ∧ congruent_mod_n N (v N) (u N)
def transfer_structure_transfer_structure_congruence.transfer_set_map (T : transfer_structure_transfer_structure_congruence D) (σ : ℂ ≃+* ℂ) (u : ℕ → sq_matrix D.n ℤ) (B S : Set (vec_2 D.n ℝ)) : Prop :=
  ∀ N, 0 < N → ∀ x ∈ B, ∃ x' ∈ S, T.transfer_relation_at_N σ u N x x'
def compatible_subring_structure (D : data_bundle_almost_complex_lattice_automorphic) (M : ℕ) (W : Set (vec_2 D.n ℝ)) : Prop := matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X D.tempered_analytic_functions W ∧ jet_universe_contains_special_set (D.tag_of M) W = W
def weight_pair_condition (T : transfer_structure_transfer_structure_congruence D) : Prop := ∀ M σ y y' u, 0 < M → 3 ∣ M → T.is_Galois_equivariant_pair σ y y' u → ∀ W, compatible_subring_structure D M W → compatible_subring_structure D M (g_S_bound (T.transfer_relation_at_N σ u M) W)
structure unit_congruence_pair (D : data_bundle_almost_complex_lattice_automorphic) (u u' : ℕ → sq_matrix D.n ℤ) : Prop where
  galois_equivariant_pair_implies_approx_sequence : ∀ N N', 0 < N' → N ∣ N' → congruent_mod_n N (u N) (u N') ∧ congruent_mod_n N (u' N) (u' N')
  commutator_x : ∀ N, 0 < N → ∀ a, congruent_mod_n N (u N * ad D.L ℤ a) (ad D.L ℤ (u N *ᵥ a) * u N) ∧
    congruent_mod_n N (u' N * ad D.L ℤ a) (ad D.L ℤ (u' N *ᵥ a) * u' N)
  inv : ∀ N, 0 < N → congruent_mod_n N (u' N * u N) 1 ∧ congruent_mod_n N (u N * u' N) 1
def germ_data_structure (u : ℕ → sq_matrix n ℤ) (a a' : vec_2 n ℚ) : Prop := ∃ (d : ℕ) (A A' : vec_2 n ℤ), 0 < d ∧ cast_vec_int_to_rat A = (d : ℚ) • a ∧
  cast_vec_int_to_rat A' = (d : ℚ) • a' ∧ ∀ N : ℕ, 0 < N → ∀ i, (N : ℤ) ∣ (u N *ᵥ A - A') i
def matrix_congruence_compatibility (u : ℕ → sq_matrix n ℤ) (u₁ : ℕ → sq_matrix n' ℤ) (U : nat_le_mul_class n) (α β : Matrix (Fin n') (Fin n) ℚ) : Prop :=
  ∃ (d : ℕ) (A B : Matrix (Fin n') (Fin n) ℤ), 0 < d ∧ A.map (Int.cast : ℤ → ℚ) = (d : ℚ) • α ∧
    B.map (Int.cast : ℤ → ℚ) = (d : ℚ) • β ∧ ∀ N : ℕ, 0 < N → ∀ a, cast_vec_int_to_rat a ∈ U → ∀ i, (N : ℤ) ∣ ((u₁ N * A - B * u N) *ᵥ a) i
def fixed_subfield_def (D : data_bundle_almost_complex_lattice_automorphic) {R : Type} [CommRing R] (a b : vec_2 D.n R) : R := a ⬝ᵥ transpose_relation D.L R *ᵥ b
def spectral_sl2_analytic (D : data_bundle_almost_complex_lattice_automorphic) (y : vec_2 D.n ℝ) (a : vec_2 D.n ℚ) : Prop := ad D.L ℝ y *ᵥ int_to_rat_coe a = 0
def intertwines_ad (D D' : data_bundle_almost_complex_lattice_automorphic) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) : Prop := ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α
def respects_quadratic_scaling (D D' : data_bundle_almost_complex_lattice_automorphic) (U : nat_le_mul_class D.n) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (y : vec_2 D.n ℝ) (y₁ : vec_2 D'.n ℝ) : Prop :=
  D.stewart_theorem_identity U y ∧ y₁ ∈ D'.X ∧ ∀ x ∈ U, (∀ x' ∈ U, α *ᵥ (ad D.L ℚ x *ᵥ x') = ad D'.L ℚ (α *ᵥ x) *ᵥ (α *ᵥ x')) ∧
    ad D'.L ℝ y₁ *ᵥ int_to_rat_coe (α *ᵥ x) = map_to_real_x α *ᵥ (ad D.L ℝ y *ᵥ int_to_rat_coe x)
variable (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n)
def probability_x {R : Type} (x : vec_2 D.n R) (x' : vec_2 D'.n R) : vec_2 E.n R := Sum.elim x x' ∘ e.symm
def reindex_family_via_equiv_structure_transfer_via_reindexing {R : Type} [Zero R] (A : sq_matrix D.n R) (B : sq_matrix D'.n R) : sq_matrix E.n R := reindex e e (fromBlocks A 0 0 B)
def is_product_embedding : Prop := (∀ (R : Type) [CommRing R] x x', ad E.L R (probability_x e x x') = reindex_family_via_equiv_structure_transfer_via_reindexing e (ad D.L R x) (ad D'.L R x')) ∧
  (∀ x x', probability_x e x x' ∈ E.X ↔ x ∈ D.X ∧ x' ∈ D'.X) ∧ E.y₀ = probability_x e D.y₀ D'.y₀
def good_pair_structure_bounded_linear_combination_extremality (T : transfer_structure_transfer_structure_congruence D) (T' : transfer_structure_transfer_structure_congruence D') (P : transfer_structure_transfer_structure_congruence E) : Prop := ∀ σ z z' w, P.is_Galois_equivariant_pair σ z z' w ↔ ∃ x y u x' y' u',
  T.is_Galois_equivariant_pair σ x y u ∧ T'.is_Galois_equivariant_pair σ x' y' u' ∧ z = probability_x e x x' ∧ z' = probability_x e y y' ∧ ∀ N, 0 < N → congruent_mod_n N (w N) (reindex_family_via_equiv_structure_transfer_via_reindexing e (u N) (u' N))
def slice_by_index {κ κ' : Type} (θ : vec_2 D.n ℝ → κ → ℂ) (θ' : vec_2 D'.n ℝ → κ' → ℂ) (z : vec_2 E.n ℝ) (p : κ × κ') : ℂ :=
  θ (fun i => z (e (.inl i))) p.1 * θ' (fun i => z (e (.inr i))) p.2
def fast_growing_structure (U : nat_le_mul_class D.n) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (G : nat_le_mul_class E.n) : Prop := ∀ z, z ∈ G ↔ ∃ x ∈ U, z = probability_x e x (α *ᵥ x)
def Pair (T : transfer_structure_transfer_structure_congruence D) (T' : transfer_structure_transfer_structure_congruence D') : Prop :=
  ∃ (E : data_bundle_almost_complex_lattice_automorphic) (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n) (P : transfer_structure_transfer_structure_congruence E), is_product_embedding e ∧ good_pair_structure_bounded_linear_combination_extremality e T T' P ∧ weight_pair_condition P
end

def uniform_scaling_bound : Prop := ∀ (A : Type) [AddCommGroup A] (B : A →+ A →+ ℤ) (ρ : A → A), (∀ x y, B x y = B y x) →
  (∀ x, x ≠ 0 → 0 < B x x) → (∀ x y, B (ρ x) (ρ y) = B x y) → (∀ x, ∃ y, ρ x - x = 3 • y) → ∀ x, ρ x = x
def K : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) u u', unit_congruence_pair D u u' → ∀ U U', perm_agreeing_below u U U' → Module.finrank ℚ U ≤ Module.finrank ℚ U' ∧
  (∀ V V', perm_agreeing_below u V V' → perm_agreeing_below u (U ⊓ V) (U' ⊓ V') ∧ perm_agreeing_below u (U ⊔ V) (U' ⊔ V')) ∧ perm_agreeing_below u (D.shift_deriv U) (D.shift_deriv U') ∧
  perm_agreeing_below u' (D.exists_commute U') (D.exists_commute U) ∧ (Module.finrank ℚ U' ≤ Module.finrank ℚ U → perm_agreeing_below u' U' U ∧
    ∀ N v N', D.projection_structure_step_filtration_projection U N v → D.valuation_divisibility_property_bounded_integer_matrix_constructions U' N' → ∃ v', D.projection_structure_step_filtration_projection U' N v' ∧ ∀ M, 0 < M → congruent_mod_n M (u M * v) (v' * u M))
def frobenius_lift_framework : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) u u', unit_congruence_pair D u u' → (∀ a a', germ_data_structure u a a' → germ_data_structure u' a' a ∧ (∀ c : ℚ, germ_data_structure u (c • a) (c • a')) ∧
    (∀ b b', germ_data_structure u b b' → germ_data_structure u (a + b) (a' + b') ∧ germ_data_structure u (ad D.L ℚ a *ᵥ b) (ad D.L ℚ a' *ᵥ b') ∧ fixed_subfield_def D a b = fixed_subfield_def D a' b' ∧
      (a = b → a' = b')) ∧ (∀ U U', perm_agreeing_below u U U' → a ∈ U → a' ∈ U') ∧ canonical_submodule_pair u u (ad D.L ℚ a) (ad D.L ℚ a') ∧
    ∀ A, a = cast_vec_int_to_rat A → ∃ A', a' = cast_vec_int_to_rat A' ∧ ∀ N : ℕ, 0 < N → ∀ i, (N : ℤ) ∣ (u N *ᵥ A - A') i) ∧
  (∀ U U' : nat_le_mul_class D.n, (∀ a ∈ U, ∃ a' ∈ U', germ_data_structure u a a') → perm_agreeing_below u U U') ∧
  (∀ a B, canonical_submodule_pair u u (ad D.L ℚ a) B → ∃ a', germ_data_structure u a a' ∧ B = ad D.L ℚ a') ∧
  ∀ α β (Q : Polynomial ℚ), canonical_submodule_pair u u α β → canonical_submodule_pair u u (Polynomial.aeval α Q) (Polynomial.aeval β Q)
def linear_map_compatibility_condition_transfer_structure_congruence_2 : Prop := ∀ (D D' : data_bundle_almost_complex_lattice_automorphic) u u' v v' α, unit_congruence_pair D u u' → unit_congruence_pair D' v v' →
  (∀ β, canonical_submodule_pair u v α β → β.rank = α.rank ∧ (intertwines_ad D D' α → intertwines_ad D D' β)) ∧ ∀ U U' β, matrix_congruence_compatibility u v U α β → perm_agreeing_below u U U' →
    (perm_agreeing_below u' U' U → perm_agreeing_below v (U.map α.mulVecLin) (U'.map β.mulVecLin) ∧ perm_agreeing_below v' (U'.map β.mulVecLin) (U.map α.mulVecLin)) ∧
    ∀ V, IsCompl U V → IsCompl U' V → (∀ a ∈ V, germ_data_structure u a a ∧ ∃ b, germ_data_structure v (α *ᵥ a) b) →
      ∃ β₁, canonical_submodule_pair u v α β₁ ∧ ∀ a ∈ U', β₁ *ᵥ a = β *ᵥ a
def galois_analytic_division_framework : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (T : transfer_structure_transfer_structure_congruence D) σ y y' u, T.is_Galois_equivariant_pair σ y y' u → (∃ u', unit_congruence_pair D u u' ∧ T.is_Galois_equivariant_pair σ.symm y' y u' ∧
    ∀ N, 0 < N → ∀ x x', T.transfer_relation_at_N σ u N x x' ↔ T.transfer_relation_at_N σ.symm u' N x' x) ∧
  (∀ γ ∈ D.tag_of 3, ∀ y'' u'', T.is_Galois_equivariant_pair σ (multiplicative_action_instance γ y) y'' u'' → ∃ β ∈ D.tag_of 3, y'' = multiplicative_action_instance β y' ∧
    ∀ N, 0 < N → congruent_mod_n N (u'' N * γ.1) (β.1 * u N)) ∧
  (∀ γ ∈ D.tag_of 3, T.is_Galois_equivariant_pair σ y (multiplicative_action_instance γ y') (fun N => γ.1 * u N) ∧ T.is_Galois_equivariant_pair σ (multiplicative_action_instance γ y) y' fun N => u N * γ⁻¹.1) ∧
  ∀ M x x', 0 < M → 3 ∣ M → T.transfer_relation_at_N σ u M x x' → (∀ N, N ∣ M → T.transfer_relation_at_N σ u N x x') ∧
    ∀ z z', T.transfer_relation_at_N σ u M z z' → (z ∈ jet_universe_contains_special_set (D.tag_of M) {x} ↔ z' ∈ jet_universe_contains_special_set (D.tag_of M) {x'})

def filter_measure_preservation_under_transfer : Prop := def_inductive_property_over_bases fun D M _ _ θ => ∀ (T : transfer_structure_transfer_structure_congruence D) σ y y' u, weight_pair_condition T → T.is_Galois_equivariant_pair σ y y' u → ∀ W, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X (theta_specialization θ) W →
  matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X (theta_specialization θ) (g_S_bound (T.transfer_relation_at_N σ u M) W) ∧ (∀ x x', T.transfer_relation_at_N σ u M x x' → (x ∈ W ↔ x' ∈ g_S_bound (T.transfer_relation_at_N σ u M) W)) ∧
    (matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 D.X (theta_specialization θ) W → matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 D.X (theta_specialization θ) (g_S_bound (T.transfer_relation_at_N σ u M) W)) ∧
    matrix_quadratic_form_bounds.F.irreducible_chain_indices D.X (theta_specialization θ) (g_S_bound (T.transfer_relation_at_N σ u M) W) = matrix_quadratic_form_bounds.F.irreducible_chain_indices D.X (theta_specialization θ) W
def zero_sum_existence : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility), weight_pair_condition (transfer_from_class C)
def m_def_11 : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (T : transfer_structure_transfer_structure_congruence D) σ x' x u U y B, weight_pair_condition T → T.is_Galois_equivariant_pair σ x' x u → D.compatible_tau_lie U y → x' ∈ B → B ⊆ D.X → D.irreducible_set_property B →
  (∀ b ∈ B, ∃ z ∈ jet_universe_contains_special_set (D.tag_of 3) (D.shifted_set U y), T.transfer_relation_at_N σ u 3 b z) →
    ∃ γ ∈ D.tag_of 3, x ∈ multiplicative_action_instance γ '' D.shifted_set U y ∧ T.transfer_set_map σ u B (multiplicative_action_instance γ '' D.shifted_set U y)
def functor_preserves_fn : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (T : transfer_structure_transfer_structure_congruence D) σ x' x u U U' B, T.is_Galois_equivariant_pair σ x' x u → D.stewart_theorem_identity U x → D.field_data (D.shifted_set U x) x →
  x' ∈ B → T.transfer_set_map σ u B (D.shifted_set U x) → D.stewart_theorem_identity U' x' → D.subadditive_monotone_function_weight_system_pairing_3 B U' → perm_agreeing_below u U' U
def functor_preserves_tg : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (T : transfer_structure_transfer_structure_congruence D) σ y' y u₀ U y₀, weight_pair_condition T → T.is_Galois_equivariant_pair σ y' y u₀ → D.stewart_theorem_identity U y₀ → ∃ U' x' x u,
  D.stewart_theorem_identity U' x' ∧ D.field_data (D.shifted_set U y₀) x ∧ T.is_Galois_equivariant_pair σ x' x u ∧ perm_agreeing_below u U' U ∧
    g_S_bound (flip (T.transfer_relation_at_N σ u₀ 3)) (jet_universe_contains_special_set (D.tag_of 3) (D.shifted_set U y₀)) ⊆ jet_universe_contains_special_set (D.tag_of 3) (D.shifted_set U' x')
def pair_zmod_function_space : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (T : transfer_structure_transfer_structure_congruence D) σ y y' u U, weight_pair_condition T → T.is_Galois_equivariant_pair σ y y' u → D.stewart_theorem_identity U y → ∃ U', D.stewart_theorem_identity U' y' ∧
  perm_agreeing_below u U U' ∧ Module.finrank ℚ U' = Module.finrank ℚ U ∧ D.product_height U' y' = D.product_height U y ∧
    ∀ x ∈ D.shifted_set U y, ∃ x' ∈ D.shifted_set U' y', ∃ v, T.is_Galois_equivariant_pair σ x x' v ∧ ∀ N, 0 < N → ∃ γ ∈ D.tag_of 3,
      multiplicative_action_instance γ '' D.shifted_set U' y' = D.shifted_set U' y' ∧ congruent_mod_n N (v N) (γ.1 * u N)

def matrix_entries_are_polynomials_of_degree_le : Prop := ∀ D D' : data_bundle_almost_complex_lattice_automorphic, ∃ (E : data_bundle_almost_complex_lattice_automorphic) (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n), is_product_embedding e
def property_holds_on_set (P : ∀ D D' E : data_bundle_almost_complex_lattice_automorphic, (Fin D.n ⊕ Fin D'.n ≃ Fin E.n) → Prop) : Prop := ∀ D D' E e, is_product_embedding e → P D D' E e
def direct_sum_preserves_structure : Prop := property_holds_on_set fun D D' E e => (∀ M γ, 3 ∣ M → (γ ∈ E.tag_of M ↔ ∃ a ∈ D.tag_of M, ∃ b ∈ D'.tag_of M, γ.1 = reindex_family_via_equiv_structure_transfer_via_reindexing e a.1 b.1)) ∧
  (∀ (a : gl_int D.n) (b : gl_int D'.n), ∃ γ : gl_int E.n, γ.1 = reindex_family_via_equiv_structure_transfer_via_reindexing e a.1 b.1) ∧ ∀ x ∈ D.X, ∀ x' ∈ D'.X,
    E.co E.y₀ (probability_x e x x') = probability_x e (D.co D.y₀ x) (D'.co D'.y₀ x') ∧ ∀ g g', E.twisted_determinant (reindex_family_via_equiv_structure_transfer_via_reindexing e g g') (probability_x e x x') = D.twisted_determinant g x * D'.twisted_determinant g' x'
def matrix_entrywise_polynomial_growth_bound : Prop := property_holds_on_set fun D D' E e => ∀ (T : transfer_structure_transfer_structure_congruence D) (T' : transfer_structure_transfer_structure_congruence D'), ∃ P : transfer_structure_transfer_structure_congruence E, good_pair_structure_bounded_linear_combination_extremality e T T' P
def direct_sum_preserves_base_change : Prop := property_holds_on_set fun D D' E e => ∀ (M : ℕ) (κ κ' : Type) [Fintype κ] [Fintype κ'] (θ : vec_2 D.n ℝ → κ → ℂ) 𝒯
  (θ' : vec_2 D'.n ℝ → κ' → ℂ) hl_bound, 0 < M → 3 ∣ M → D.Base M θ 𝒯 → D'.Base M θ' hl_bound → ∀ W, compatible_subring_structure E M W ↔ matrix_quadratic_form_bounds.F.ring_like_structure_on_relation E.X (theta_specialization (slice_by_index e θ θ')) W
def expressible_by_small_circuit : Prop := ∀ (D D' : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) (C' : D'.galois_descent_data_approximation_admissibility), Pair (transfer_from_class C) (transfer_from_class C')
def orbit_characterization_via_exponential : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) U y, D.compatible_tau_lie U y → ∀ x, x ∈ D.shifted_set U y ↔ ∃ Y ∈ real_span_lie U, x = NormedSpace.exp (ad D.L ℝ Y) *ᵥ y
def compatibility_of_orbit_translations : Prop := ∀ (D D' : data_bundle_almost_complex_lattice_automorphic) U α y y₁, respects_quadratic_scaling D D' U α y y₁ → ∀ x ∈ D.shifted_set U y, y₁ + map_to_real_x α *ᵥ (x - y) ∈ D'.X
def direct_sum_submodule_correspondence : Prop := property_holds_on_set fun D D' E e => (∀ U α, ∃ G, fast_growing_structure e U α G) ∧
  (∀ G : nat_le_mul_class E.n, (∀ x', probability_x e 0 x' ∈ G → x' = 0) → ∃ U α, fast_growing_structure e U α G) ∧ ∀ U α G, fast_growing_structure e U α G →
    Module.finrank ℚ G = Module.finrank ℚ U ∧ (∀ x x', probability_x e x x' ∈ real_span_lie G ↔ x ∈ real_span_lie U ∧ x' = map_to_real_x α *ᵥ x) ∧
    ∀ y y₁, E.stewart_theorem_identity G (probability_x e y y₁) ↔ respects_quadratic_scaling D D' U α y y₁
def tensor_compatibility_under_direct_sum : Prop := ∀ (D D' : data_bundle_almost_complex_lattice_automorphic) (T : transfer_structure_transfer_structure_congruence D) (T' : transfer_structure_transfer_structure_congruence D') σ U α y y' u y₁ tensor_compat_var v, Pair T T' → respects_quadratic_scaling D D' U α y y₁ →
  T.is_Galois_equivariant_pair σ y y' u → T'.is_Galois_equivariant_pair σ y₁ tensor_compat_var v → ∃ U' β, respects_quadratic_scaling D D' U' β y' tensor_compat_var ∧ perm_agreeing_below u U U' ∧
    Module.finrank ℚ U' = Module.finrank ℚ U ∧ matrix_congruence_compatibility u v U α β ∧ ∀ N, 0 < N → ∀ x ∈ D.shifted_set U y, ∃ x' ∈ D.shifted_set U' y',
      T.transfer_relation_at_N σ u N x x' ∧ T'.transfer_relation_at_N σ v N (y₁ + map_to_real_x α *ᵥ (x - y)) (tensor_compat_var + map_to_real_x β *ᵥ (x' - y'))
def step_2_commutator_property : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, (∃ U, IsCompl U (D.exists_commute U) ∧ (∀ a, a ∈ D.exists_commute U ↔ ∀ x ∈ D.X, spectral_sl2_analytic D x a) ∧
    ∀ y ∈ D.X, D.stewart_theorem_identity U y ∧ y ∈ real_span_lie U ∧ ∀ V, D.stewart_theorem_identity V y → V ≤ U) ∧ ∀ y ∈ D.X, (∀ a, a ∈ D.exists_commute (D.minimal_sub_object y) ↔ spectral_sl2_analytic D y a) ∧
  (∀ z, ad D.L ℝ y *ᵥ z = 0 → 0 ≤ fixed_subfield_def D z z → z = 0) ∧ ∀ U, D.shift_deriv U = U → ∀ a ∈ real_span_lie U, ∀ z ∈ real_span_lie (D.exists_commute U), fixed_subfield_def D a z = 0
def commutant_extension_with_group_action : Prop := ∀ (D D' : data_bundle_almost_complex_lattice_automorphic) β, D.matroid_isomorphism D' β → (map_to_real_x β).mulVec '' D.X = D'.X ∧ ∀ M, 0 < M → ∃ M', 0 < M' ∧ M ∣ M' ∧
  ∀ γ ∈ D.tag_of M', ∃ γ' ∈ D'.tag_of M, int_vec_to_rat γ' * β = β * int_vec_to_rat γ
def proper_analytic_action_data {D D' : data_bundle_almost_complex_lattice_automorphic} (T : transfer_structure_transfer_structure_congruence D) (T' : transfer_structure_transfer_structure_congruence D') (σ : ℂ ≃+* ℂ) (u : ℕ → sq_matrix D.n ℤ) (v : ℕ → sq_matrix D'.n ℤ)
    (α β : Matrix (Fin D'.n) (Fin D.n) ℚ) : Prop :=
  ∀ M, 0 < M → ∃ M', 0 < M' ∧ ∀ x x', T.transfer_relation_at_N σ u M' x x' → T'.transfer_relation_at_N σ v M (map_to_real_x α *ᵥ x) (map_to_real_x β *ᵥ x')
def tensor_extension_with_matrix_compatibility : Prop := ∀ (D D' : data_bundle_almost_complex_lattice_automorphic) (T : transfer_structure_transfer_structure_congruence D) (T' : transfer_structure_transfer_structure_congruence D') σ α y y' y'' u v, Pair T T' → D.matroid_isomorphism D' α → T.is_Galois_equivariant_pair σ y y' u →
  T'.is_Galois_equivariant_pair σ (map_to_real_x α *ᵥ y) y'' v → ∃ β, D.matroid_isomorphism D' β ∧ canonical_submodule_pair u v α β ∧ y'' = map_to_real_x β *ᵥ y' ∧ proper_analytic_action_data T T' σ u v α β

def bijective_exponent_construction : Prop := ∀ f : Polynomial ℚ, f ≠ 0 → ∃ P : Polynomial ℚ, Set.InjOn (Polynomial.aeval · P) (f.rootSet ℂ) ∧
  ∀ a ∈ f.rootSet ℂ, Polynomial.aeval a P ≠ 0 ∧ ∀ b ∈ f.rootSet ℂ, a + b ∈ f.rootSet ℂ →
    Polynomial.aeval (a + b) P = Polynomial.aeval a P * Polynomial.aeval b P
def algebraic_integer_fixed_vector : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic), ∀ y ∈ D.X, ∀ a, spectral_sl2_analytic D y a → ∃ (α : sq_matrix D.n ℚ) (Q : Polynomial ℚ), D.matroid_isomorphism D α ∧ map_to_real_x α *ᵥ y = y ∧
  Q.eval 1 = 0 ∧ ad D.L ℚ a = Polynomial.aeval α Q
def pair_transition_existence : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (T : transfer_structure_transfer_structure_congruence D) σ y y' u a, Pair T T → T.is_Galois_equivariant_pair σ y y' u → spectral_sl2_analytic D y a → ∃ a', spectral_sl2_analytic D y' a' ∧ germ_data_structure u a a'
def taylor_determinant {D : data_bundle_almost_complex_lattice_automorphic} (c : chart_data_structure D) (f : Fin (c.N + 1) → vec_2 D.n ℝ → ℂ) (y : vec_2 D.n ℝ) : ℂ := (Matrix.of fun i => Fin.cons (f i y)
  fun p => fderiv ℂ (fun v => f i (c.pt v)) (c.cd y) (Pi.single p 1) : Matrix (Fin (c.N + 1)) (Fin (c.N + 1)) ℂ).det
def nonvanishing_jacobian_condition : Prop := def_inductive_property_over_bases fun D _ κ _ θ => ∀ c : chart_data_structure D, ∀ y ∈ D.X, c.N = D.product_height ⊤ y ∧
  ∃ I : Fin (c.N + 1) → κ, taylor_determinant c (fun i x => θ x (I i)) y ≠ 0
def determinant_cross_symmetry : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) (c : chart_data_structure D) σ y y' u (M w : ℕ) (ι : Type) (F F' : ι → vec_2 D.n ℝ → ℂ), 0 < M →
  3 ∣ M → C.is_Galois_equivariant_pair σ y y' u → (∀ i, D.symplectic_change_of_basis M w (F i) ∧ D.symplectic_change_of_basis M w (F' i)) →
  (∀ x x', C.transfer_relation_at_N σ u M x x' → valid_params_probabilistic_independence_bounds (fun i => σ (F i x)) fun i => F' i x') → ∀ I J : Fin (c.N + 1) → ι,
    σ (taylor_determinant c (F ∘ I) y) * taylor_determinant c (F' ∘ J) y' = σ (taylor_determinant c (F ∘ J) y) * taylor_determinant c (F' ∘ I) y'
def SL : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) α, D.matroid_isomorphism D α → (∀ M, 0 < M → ∃ M', 0 < M' ∧ ∀ k f, D.symplectic_change_of_basis M k f →
    D.symplectic_change_of_basis M' k fun x => f (map_to_real_x α *ᵥ x) / D.twisted_determinant (α.map (Rat.cast : ℚ → ℂ)) x ^ k) ∧ ∀ c : chart_data_structure D, ∀ y ∈ D.X,
  D.twisted_determinant (α.map (Rat.cast : ℚ → ℂ)) y ≠ 0 ∧ AnalyticAt ℂ (fun v => c.cd (map_to_real_x α *ᵥ c.pt v)) (c.cd y) ∧ (map_to_real_x α *ᵥ y = y →
    ∑ p, fderiv ℂ (fun v => c.cd (map_to_real_x α *ᵥ c.pt v)) (c.cd y) (Pi.single p 1) p = (α.map (Rat.cast : ℚ → ℂ) * D.pm y).trace)
def auxiliary_condition_b : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) σ α β y y' u, D.matroid_isomorphism D α → D.matroid_isomorphism D β → map_to_real_x α *ᵥ y = y → map_to_real_x β *ᵥ y' = y' →
  C.is_Galois_equivariant_pair σ y y' u → proper_analytic_action_data (transfer_from_class C) (transfer_from_class C) σ u u α β →
    σ (α.map (Rat.cast : ℚ → ℂ) * D.pm y).trace = (β.map (Rat.cast : ℚ → ℂ) * D.pm y').trace
def auxiliary_predicate_property : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) σ y y' u a a', C.is_Galois_equivariant_pair σ y y' u → spectral_sl2_analytic D y a → germ_data_structure u a a' →
  σ (I * (fixed_subfield_def D y (int_to_rat_coe a) : ℝ)) = I * (fixed_subfield_def D y' (int_to_rat_coe a') : ℝ)
def main_implication_chain_1_transfer_structure_congruence : Prop := galois_analytic_division_framework → K → frobenius_lift_framework → step_2_commutator_property → expressible_by_small_circuit → pair_transition_existence → auxiliary_predicate_property → F.product_ideal_membership_ideal_membership_bounds
def main_theorem_chain_matrix_quadratic_form_bounds : Prop := F.gram_matrix_determinant → F.galois_gl_finite_fiber → F.field_descent_valuation → F.axiom_dimension_formula → F.special_element_in_closure → F.main_rank_bound → galois_analytic_division_framework → K → zero_sum_existence → pair_zmod_function_space → F.product_ideal_membership_ideal_membership_bounds → lie_lattice_transfer_property_matrix_quadratic_form_bounds
def main_implication_chain_3_transfer_structure_congruence : Prop := F.field_descent_valuation → galois_analytic_division_framework → K → frobenius_lift_framework → linear_map_compatibility_condition_transfer_structure_congruence_2 → step_2_commutator_property → compatibility_of_orbit_translations → expressible_by_small_circuit → tensor_compatibility_under_direct_sum → pair_transition_existence → auxiliary_predicate_property → homomorphism_compatibility
def main_implication_chain_4_transfer_structure_congruence : Prop := uniform_scaling_bound → galois_analytic_division_framework → frobenius_lift_framework → step_2_commutator_property → expressible_by_small_circuit → pair_transition_existence → ring_homomorphism_properties
def relation_preservation_under_U : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) σ y u U, C.is_Galois_equivariant_pair σ y y u → D.stewart_theorem_identity U y → perm_agreeing_below u U U
def central_element_commutation_transfer_structure_congruence : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) σ y y' u, C.is_Galois_equivariant_pair σ y y' u → ∀ z : sq_matrix D.n ℤ,
  (∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z) → ∀ N, 0 < N → congruent_mod_n N (u N * z) (z * u N)
def main_implication_chain_automorphic_transfer_framework : Prop := matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3 → matrix_quadratic_form_bounds.F.base_case_prop → F.theta_abelian_variety_heights → F.axiom_dimension_formula → F.axiom_equivariance → F.special_element_in_closure → F.axiom_finite_centers_finite → F.spec_condition_b → good_tuple_structure_polynomial_representation_and_determinant_solvers.automorphic_function_algebra → self_referential_property → master_axioms → lie_lattice_transfer_property_matrix_quadratic_form_bounds → sl2_decomposition_existence
def all_decomposable : Prop := property_holds_on_set fun D D' E e => ∀ (C : D.galois_descent_data_approximation_admissibility) (C' : D'.galois_descent_data_approximation_admissibility) M U α G y y₁, 0 < M → 3 ∣ M → respects_quadratic_scaling D D' U α y y₁ →
  fast_growing_structure e U α G → matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 E.X (theta_specialization (slice_by_index e (C.θ M) (C'.θ M))) (jet_universe_contains_special_set (E.tag_of M) (E.shifted_set G (probability_x e y y₁))) ∧ (D.matrix_entrywise_bounded_analytic y → D'.matrix_entrywise_bounded_analytic y₁ →
    matrix_quadratic_form_bounds.F.homogeneous_span_condition (slice_by_index e (C.θ M) (C'.θ M)) matrix_quadratic_form_bounds.F.algebraic_closure_Q_in_C (jet_universe_contains_special_set (E.tag_of M) (E.shifted_set G (probability_x e y y₁))))

def bounded_rational_submodule {n : ℕ} (U : nat_le_mul_class n) (X : ℕ) : Prop := U ≤ Submodule.span ℚ {x ∈ U | ∃ a, x = cast_vec_int_to_rat a ∧ ∀ i, |a i| ≤ X}
def commutator_set (D : data_bundle_almost_complex_lattice_automorphic) (U V : nat_le_mul_class D.n) : nat_le_mul_class D.n := ⨅ x ∈ U, V.comap (ad D.L ℚ x).mulVecLin
def root_data_structure (D : data_bundle_almost_complex_lattice_automorphic) (U : nat_le_mul_class D.n) (t : vec_2 D.n ℤ) (y : vec_2 D.n ℝ) : Prop := cast_vec_int_to_rat t ∈ U ∧ ∀ a ∈ U, ad D.L ℚ a *ᵥ cast_vec_int_to_rat t = 0 → spectral_sl2_analytic D y a
def exists_norm_bounding_vector : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∃ t : vec_2 D.n ℤ, ∀ x ∈ D.X, ‖x‖ ≤ -fixed_subfield_def D (int_to_rat_coe (cast_vec_int_to_rat t)) x
def analytic_diophantine_approximation : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) t U y N v, (∀ x ∈ D.X, ‖x‖ ≤ -fixed_subfield_def D (int_to_rat_coe (cast_vec_int_to_rat t)) x) → D.compatible_tau_lie U y → D.projection_structure_step_filtration_projection U N v →
  ∃ y₁ ∈ D.shifted_set U y, root_data_structure D U (v *ᵥ t) y₁
def Ab_condition_def : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∃ c : ℕ, ∀ U X, bounded_rational_submodule U X → (∀ y, D.compatible_tau_lie U y → ∃ N ≤ (X + 2) ^ c, D.valuation_divisibility_property_bounded_integer_matrix_constructions U N) ∧
  ∀ V, bounded_rational_submodule V X → bounded_rational_submodule (U ⊓ V) ((X + 2) ^ c) ∧ bounded_rational_submodule (commutator_set D U V) ((X + 2) ^ c)
def existence_of_special_jets : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) P P' (c : ℝ), 0 < c → ∃ C : ℝ, ∀ x x' (A B : sq_matrix D.n ℤ) (ν : ℝ), D.approximable_by_witness P c x → D.approximable_by_witness P' c x' →
  (matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds A)ᵀ * D.real_quadratic_operator x' = D.real_quadratic_operator x * matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds B → 0 < ν → (B * A).trace ≤ ν → ∀ i j, |(A i j : ℝ)| ≤ C * ν
def iterated_tower_bounds : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) σ y u U t y₁, C.is_Galois_equivariant_pair σ y y u → D.stewart_theorem_identity U y → y₁ ∈ D.shifted_set U y → root_data_structure D U t y₁ →
  ∃ t' x v, x ∈ D.shifted_set U y ∧ C.is_Galois_equivariant_pair σ y₁ x v ∧ root_data_structure D U t' x ∧ fixed_subfield_def D t' t' = fixed_subfield_def D t t
def irreducible_triple_structure : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) P P' (c : ℝ), 0 < c → ∃ k : ℕ, ∀ y U (X Y : ℕ), D.approximable_by_witness P c y → D.stewart_theorem_identity U y → D.valuation_divisibility_property_bounded_integer_matrix_constructions U X →
  ∃ S : Finset (vec_2 D.n ℝ), S.card ≤ (X + Y + 2) ^ k ∧ ∀ t, ∀ x ∈ D.shifted_set U y, ∀ γ ∈ D.tag_of 3, root_data_structure D U t x → |fixed_subfield_def D t t| ≤ Y →
    D.approximable_by_witness P' c (multiplicative_action_instance γ x) → multiplicative_action_instance γ x ∈ S
def diophantine_approximation_and_covering : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) k y, C.monotone_predicate_le k y → (∀ γ ∈ D.tag_of 3, C.monotone_predicate_le k (multiplicative_action_instance γ y)) ∧
  (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ∃ u, C.is_Galois_equivariant_pair σ y y u) ∧ ∀ x (S : Finset (vec_2 D.n ℝ)),
    (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ∃ x' ∈ S, ∃ v, C.is_Galois_equivariant_pair σ x x' v) →
      ∃ k₁, C.monotone_predicate_le k₁ x ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * S.card
def polynomial_pairing : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, (∀ U t y x, D.stewart_theorem_identity U y → U ≤ D.minimal_sub_object y → U ≠ ⊥ → x ∈ D.shifted_set U y → root_data_structure D U t x → D.minimal_sub_object x < D.minimal_sub_object y) ∧
  ∀ y ∈ D.X, (∃ N, D.bound_predicate y N) ∧ ∀ N, D.bound_predicate y N → (∀ γ ∈ D.tag_of 3, D.bound_predicate (multiplicative_action_instance γ y) N) ∧
    ∃ U, D.good_sequence_properties U y ∧ D.product_height U y = D.sd y ∧ D.valuation_divisibility_property_bounded_integer_matrix_constructions U N
def polynomial_nor_bound : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∃ k : ℕ, ∀ U y x X N₁, D.compatible_tau_lie U y → U ≤ D.minimal_sub_object y → x ∈ D.shifted_set U y → D.valuation_divisibility_property_bounded_integer_matrix_constructions U X → D.bound_predicate x N₁ →
  ∃ N, D.bound_predicate y N ∧ N ≤ (X + N₁ + 2) ^ k
def conditional_main_property_b : Prop := self_referential_property → def_integral_approximation_bound → F.theta_abelian_variety_heights → F.axiom_equivariance → galois_analytic_division_framework → exists_norm_bounding_vector → analytic_diophantine_approximation → iterated_tower_bounds → irreducible_triple_structure → diophantine_approximation_and_covering → polynomial_pairing → polynomial_nor_bound → ∀ S, subspace_reduction S
def conditional_implication_transfer_structure_congruence : Prop := matrix_quadratic_form_bounds.gaussian_sum_period_domain.degree_bound_and_log_growth → F.spec_condition_b → polynomial_pairing → second_main_implication_statement

def is_valid_representation_pair {g : ℕ} (D : data_bundle_almost_complex_lattice_automorphic) (ρ : vec_2 D.n ℚ →ₗ[ℚ] matrix_quadratic_form_bounds.matrix_over g ℚ) (π : matrix_quadratic_form_bounds.triplet_structure g → vec_2 D.n ℝ) : Prop := Function.Injective ρ ∧
  (∀ A, matrix_quadratic_form_bounds.anti_commutes_with_J A ↔ A ∈ LinearMap.range ρ) ∧ (∀ a, (∃ b, a = cast_vec_int_to_rat b) ↔ ∃ B, ρ a = matrix_quadratic_form_bounds.omega_is_good B) ∧
  (∀ x x', ρ (ad D.L ℚ x *ᵥ x') = ρ x * ρ x' - ρ x' * ρ x) ∧ Set.BijOn π (matrix_quadratic_form_bounds.symm_implies g) D.X ∧
  ∀ τ ∈ matrix_quadratic_form_bounds.symm_implies g, matrix_quadratic_form_bounds.cast_to_complex τ = (2 : ℝ) • ∑ i, π τ i • matrix_quadratic_form_bounds.toR (ρ (Pi.single i 1))
def uniform_existence (P : ∀ (g : ℕ) (D : data_bundle_almost_complex_lattice_automorphic), (vec_2 D.n ℚ →ₗ[ℚ] matrix_quadratic_form_bounds.matrix_over g ℚ) → (matrix_quadratic_form_bounds.triplet_structure g → vec_2 D.n ℝ) → Prop) : Prop :=
  ∀ g D ρ π, is_valid_representation_pair D ρ π → P g D ρ π
def valid_pair_exists_for_all_g : Prop := ∀ g, ∃ (D : data_bundle_almost_complex_lattice_automorphic) (ρ : vec_2 D.n ℚ →ₗ[ℚ] matrix_quadratic_form_bounds.matrix_over g ℚ), ∃ π, is_valid_representation_pair D ρ π
def nilpotent_exp_approximation : Prop := uniform_existence fun g D ρ _ => ∀ γ, preserves_structure D.L D.y₀ γ → ∃ β : matrix_quadratic_form_bounds.multiplicative_submultiplicative g, ∀ a, ρ (int_vec_to_rat γ *ᵥ a) * matrix_quadratic_form_bounds.omega_is_good β.1 = matrix_quadratic_form_bounds.omega_is_good β.1 * ρ a
def transition_relation_def {g : ℕ} {D : data_bundle_almost_complex_lattice_automorphic} (ρ : vec_2 D.n ℚ →ₗ[ℚ] matrix_quadratic_form_bounds.matrix_over g ℚ) (π : matrix_quadratic_form_bounds.triplet_structure g → vec_2 D.n ℝ) (T : transfer_structure_transfer_structure_congruence D) : Prop := ∀ σ x x' u,
  T.is_Galois_equivariant_pair σ x x' u ↔ congruent_mod_n 3 (u 3) 1 ∧ ∃ τ τ' v, ∃ β : matrix_quadratic_form_bounds.multiplicative_submultiplicative g, matrix_quadratic_form_bounds.is_Galois_equivariant_pair σ τ τ' v ∧ x = π τ ∧ x' = π (matrix_quadratic_form_bounds.multiplicative_action_instance β.1 τ') ∧
    ∀ N, 0 < N → ∀ a A B, matrix_quadratic_form_bounds.omega_is_good A = ρ (cast_vec_int_to_rat a) → matrix_quadratic_form_bounds.omega_is_good B = ρ (cast_vec_int_to_rat (u N *ᵥ a)) → matrix_quadratic_form_bounds.approx_mod_integer N (β.1 * v N * A) (B * (β.1 * v N))
def field_automorphism_transfer : Prop := uniform_existence fun _ D ρ π => ∃ T : transfer_structure_transfer_structure_congruence D, transition_relation_def ρ π T ∧ ∀ σ τ τ' v, matrix_quadratic_form_bounds.is_Galois_equivariant_pair σ τ τ' v → matrix_quadratic_form_bounds.approx_mod_integer 3 (v 3) 1 →
  ∃ u, T.is_Galois_equivariant_pair σ (π τ) (π τ') u ∧ ∀ N, 0 < N → ∀ a A B, matrix_quadratic_form_bounds.omega_is_good A = ρ (cast_vec_int_to_rat a) → matrix_quadratic_form_bounds.omega_is_good B = ρ (cast_vec_int_to_rat (u N *ᵥ a)) →
    matrix_quadratic_form_bounds.approx_mod_integer N (v N * A) (B * v N)
structure separation_and_homogeneous_bound_structure (D : data_bundle_almost_complex_lattice_automorphic) (M M' k : ℕ) {κ : Type} [Fintype κ] (θ : vec_2 D.n ℝ → κ → ℂ) : Prop where
  theta_specialization : 0 < k ∧ 0 < M' ∧ 3 ∣ M ∧ M ∣ M' ∧ ∀ i, D.symplectic_change_of_basis M' k fun y => θ y i
  sep : ∀ y ∈ D.X, ∀ y' ∈ D.X, valid_params_probabilistic_independence_bounds (θ y) (θ y') → y' ∈ jet_universe_contains_special_set (D.tag_of M) {y}
  derivative_injectivity : ∀ y, D.is_good_embedding_p_adic_galois_framework y → ∀ s : ℂ, (∀ i, deriv (fun t => θ (y t) i) 0 = s * θ (y 0) i) →
    ∀ i, deriv (fun t => D.co D.y₀ (y t) i) 0 = 0
  coannihilator_map_to_series : ∀ x ∈ D.X, ∃ (j : ℕ) (h : MvPolynomial κ ℂ), 0 < j ∧ h.IsHomogeneous j ∧ eval (θ x) h ≠ 0 ∧ ∀ ε : ℝ, 0 < ε →
    ∃ K ⊆ D.X, IsCompact K ∧ ∀ y ∈ D.X, ε * ‖θ y‖ ^ j ≤ ‖eval (θ y) h‖ → θ y ≠ 0 → y ∈ jet_universe_contains_special_set (D.tag_of M') K
def separation_implies_finiteness : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) M M' k (κ : Type) [Fintype κ] (θ : vec_2 D.n ℝ → κ → ℂ), separation_and_homogeneous_bound_structure D M M' k θ →
  ∀ W, compatible_subring_structure D M W → matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X (theta_specialization θ) W
def product_separation_structure : Prop := property_holds_on_set fun D D' E e => ∀ M M' k k' (κ κ' : Type) [Fintype κ] [Fintype κ'] (θ : vec_2 D.n ℝ → κ → ℂ)
  (θ' : vec_2 D'.n ℝ → κ' → ℂ), separation_and_homogeneous_bound_structure D M M' k θ → separation_and_homogeneous_bound_structure D' M M' k' θ' → separation_and_homogeneous_bound_structure E M M' (k * k')
    (slice_by_index e (fun x (I : Fin k' → κ) => ∏ j, θ x (I j)) fun x (I : Fin k → κ') => ∏ j, θ' x (I j))
def integral_dependence_pred : Prop := uniform_existence fun _ D ρ π => ∀ T, transition_relation_def ρ π T → ∀ M, 0 < M → 3 ∣ M → ∃ (M' k r : ℕ) (θ : vec_2 D.n ℝ → Fin r → ℂ),
  separation_and_homogeneous_bound_structure D M M' k θ ∧ ∀ σ y y' u, T.is_Galois_equivariant_pair σ y y' u → ∃ A : Matrix (Fin r) (Fin r) ℂ,
    ∀ x x', T.transfer_relation_at_N σ u M' x x' → valid_params_probabilistic_independence_bounds (fun i => σ (θ x i)) (A *ᵥ θ x')
def integer_matrix_properties : Prop := uniform_existence fun _ _ ρ π => ∀ T, transition_relation_def ρ π T → ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility), Pair (transfer_from_class C) T
def main_theorem_hypotheses_transfer_structure_congruence : Prop := galois_analytic_division_framework → K → linear_map_compatibility_condition_transfer_structure_congruence_2 → tensor_compatibility_under_direct_sum → valid_pair_exists_for_all_g → field_automorphism_transfer → integer_matrix_properties → real_transfer_property
end almost_complex_lattice_automorphic.transfer_structure_congruence
