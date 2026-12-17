import Proofs.modular_forms_vanishing

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining
open Matrix Complex Filter Topology Classical
open frobenius_lift_framework (rule_entry map_int_to_rat is_clearable_by_scaling Eqv OpSubgroupStructure matrix_reduction_relation)
open W (integrality_conditions_main theta_functoriality irreducibility_and_nonzero)
open matrix_determinant_diophantine_approximation (exists_good_decomposition_basis_existence_decomposition map_ofReal_formula)
open E (vector_field_and_frame_conditions rep_pair_admissibility submodule_extension_structure approx_pair_polynomial_approximation_bounds_2 theta_linear_map valuation_det_bounds commutant_of_lie_element)
open almost_complex_lattice_automorphic.Lie (is_good_transform commutator_x)
open almost_complex_lattice_automorphic.Top (is_zero_or_monomial good_subspace_with_prime_rank)
variable (S : zeta_measure_structure)

section
variable {n : ℕ} (L : structure_alt_jac n) {K : Type} [Field K]
abbrev is_symplectic_form (n : ℕ) (K : Type) [Field K] := Submodule K (vec_2 n K)
def wt (h : vec_2 n K) (i : ℤ) : is_symplectic_form n K := Module.End.eigenspace (ad L K h).mulVecLin i
def of_lb_and (h : vec_2 n K) : is_symplectic_form n K := ⨆ i, wt L h i
def top_divides_y0 (V : is_symplectic_form n K) : is_symplectic_form n K := ⨅ b ∈ V, V.comap (ad L K b).mulVecLin
def is_ad_invariant (I : is_symplectic_form n K) : Prop := Minimal (fun V => V ≠ ⊥ ∧ top_divides_y0 L V = ⊤) I
def is_rat_of (I : is_symplectic_form n K) (a : vec_2 n K) : Set (vec_2 n K) := {s ∈ I | ad L K s ∈ Algebra.adjoin K {ad L K a}}
structure reduction_data_lie_adjugation_intertwining (I w_exists : is_symplectic_form n K) (a h : vec_2 n K) (witness_lie : is_symplectic_form n K) : Prop where
  to_onnf_abbrev : h ∈ I ∧ of_lb_and L h = ⊤ ∧ witness_lie ≤ I ⊓ wt L h 0 ∧ witness_lie ≠ I ∧ Lie.Sub L witness_lie
  le : w_exists ≤ witness_lie ⊔ ⨆ i > 0, wt L h i ∧ witness_lie ≤ w_exists ⊔ Submodule.span K (is_rat_of L I a) ⊔ ⨆ i > 0, wt L h i
  red : ∀ b ∈ witness_lie, (∀ b' ∈ witness_lie, b ⬝ᵥ transpose_relation L K *ᵥ b' = 0) → b = 0
  tor : (minpoly K (ad L K a)).Separable ∧ (∀ b, b ∈ is_rat_of L I a ↔ b ∈ witness_lie ∧ commutator_x L K a b = 0) ∧
    is_rat_of L I a ⊆ Submodule.span K {s ∈ is_rat_of L I a | of_lb_and L s = ⊤}
def Pair (I : is_symplectic_form n K) (a : vec_2 n K) (witness_lie : is_symplectic_form n K) : Prop := ∃ x ∈ is_rat_of L I a, ¬ I ≤ of_lb_and L x ∧ ∃ 𝔰 ≤ I ⊓ of_lb_and L x, witness_lie ≤ top_divides_y0 L 𝔰 ∧
  ∃ Z ∈ 𝔰, Z ≠ 0 ∧ IsNilpotent (ad L K Z)
end
def T_valuation_property_template (P : ∀ {n : ℕ} (_ : structure_alt_jac n) (K : Type) [Field K], is_symplectic_form n K → Prop) : Prop := ∀ n (L : structure_alt_jac n) (K : Type) [Field K]
  [CharZero K] [IsAlgClosed K] I, (special_mu_set L).Nonempty → is_ad_invariant L I → P L K I
def reduction_existence_statement : Prop := T_valuation_property_template fun L K _ I => ∀ w_exists < I, ∀ a ∈ w_exists, Lie.Sub L w_exists → w_exists ≠ ⊥ → (minpoly K (ad L K a)).Separable →
  (∀ b ∈ w_exists, (spectrum K (ad L K b)).ncard ≤ (spectrum K (ad L K a)).ncard) → ∃ h witness_lie, reduction_data_lie_adjugation_intertwining L I w_exists a h witness_lie
def charpoly_conjugacy_statement : Prop := T_valuation_property_template fun {n} L K _ I => ∀ w_exists a h witness_lie, reduction_data_lie_adjugation_intertwining L I w_exists a h witness_lie → ∀ b ∈ w_exists, ∃ x ∈ is_rat_of L I a, ∀ (m : ℕ)
  (ρ : vec_2 n K →ₗ[K] sq_matrix m K), (∀ u v, ρ (commutator_x L K u v) = ρ u * ρ v - ρ v * ρ u) → (ρ b).charpoly = (ρ x).charpoly
def p_adic_approximation_condition (D : data_bundle_almost_complex_lattice_automorphic) (y : vec_2 D.n ℝ) {K : Type} [Field K] (ε : sq_matrix D.n K) (w_exists : is_symplectic_form D.n K) : Prop := ∀ σ : ℂ ≃+* K,
  ∃ (s : ℕ) (Z : Fin s → vec_2 D.n ℂ), (∀ i, ad D.L ℂ (Z i) ^ 3 = 0) ∧
    ε *ᵥ (σ ∘ ((List.ofFn fun i => D.e2 (Z i)).prod *ᵥ (-I • unit_conjugate y))) ∈ w_exists
def unit_coefficient_in_valuation_ring (D : data_bundle_almost_complex_lattice_automorphic) {K : Type} [Field K] (ε : sq_matrix D.n K) : Prop := ε * ε = ε ∧ (∀ a, ε * ad D.L K a = ad D.L K a * ε) ∧
  is_ad_invariant D.L (LinearMap.range ε.mulVecLin)
abbrev def_null_condition (l : ℕ) [Fact l.Prime] := PadicAlgCl l
def main_p_adic_implication : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (l : ℕ) [Fact l.Prime] (ε : sq_matrix D.n (def_null_condition l)) w_exists a h witness_lie, ∀ y ∈ D.X, irreducibility_and_nonzero D →
  (¬ ∃ g m, Nonempty (automorphic_forms_lie_algebra.group_action_separation_structure D.L D.y₀ g m)) → unit_coefficient_in_valuation_ring D ε → reduction_data_lie_adjugation_intertwining D.L (LinearMap.range ε.mulVecLin) w_exists a h witness_lie → p_adic_approximation_condition D y ε w_exists →
  Pair D.L (LinearMap.range ε.mulVecLin) a witness_lie

section
variable {l : ℕ} [Fact l.Prime] {n : ℕ}
def option_elim_nat (x : vec_2 n ℚ) : vec_2 n ℚ_[l] := fun i => x i
def mod_p_map {m : ℕ} (α : Matrix (Fin m) (Fin n) ℚ) : Matrix (Fin m) (Fin n) ℚ_[l] := α.map Rat.cast
def span_eps_image (ε : sq_matrix n (def_null_condition l)) (V : Set (vec_2 n ℚ_[l])) : is_symplectic_form n (def_null_condition l) :=
  Submodule.span (def_null_condition l) {b | ∃ a ∈ V, b = ε *ᵥ (algebraMap ℚ_[l] (def_null_condition l) ∘ a)}
def unitary_condition (L : structure_alt_jac n) (g : sq_matrix n ℚ_[l]) : Prop := is_good_transform L g ∧ abs_val_le_pow 1 g ∧ abs_val_le_pow 1 g⁻¹
def matrix_mv_polynomial_entries (𝔥 : is_symplectic_form n ℚ_[l]) (m : ℕ) (g : sq_matrix n ℚ_[l]) : Prop := ∀ a ∈ 𝔥, ‖a‖ ≤ 1 → ∃ b ∈ 𝔥, ‖g *ᵥ a - b‖ ≤ (l : ℝ) ^ (-m : ℤ)
variable (D : data_bundle_almost_complex_lattice_automorphic) (M : ℕ) (ε : sq_matrix D.n ℚ_[l])
def unitary_set_from_matrix : Set (sq_matrix D.n ℚ) := {α ∈ submodule_extension_structure D l M | abs_val_le_pow 1 (ε + (1 - ε) * theta_linear_map α) ∧ abs_val_le_pow 1 (ε + (1 - ε) * theta_linear_map α⁻¹)}
def specialized_witness_weighted_valuation_3 (A : Set (sq_matrix n ℚ)) : Prop := ∃ j, ∀ α ∈ A, is_clearable_by_scaling (l ^ j) α
def field_data (y : vec_2 D.n ℝ) : Prop := y ∈ D.X ∧ specialized_witness_weighted_valuation_3 (l := l) {α ∈ unitary_set_from_matrix D M ε | integrality_conditions_main α y = y} ∧
  ∀ U, D.stewart_theorem_identity U y → U ≠ ⊥ → U ≠ ⊤ → specialized_witness_weighted_valuation_3 (l := l) {α ∈ unitary_set_from_matrix D M ε | U.map α.mulVecLin = U}
def linear_constraints (g : sq_matrix D.n ℚ_[l]) : Prop := ∀ ω ∈ W.commutant_of_lie_element D, g * theta_linear_map ω = theta_linear_map ω * g
def transcendental_witness : Prop := unit_coefficient_in_valuation_ring D ε ∧ abs_val_le_pow 1 ε
def uniform_conjugation_bound : Prop := ∃ c : ℝ, ∀ 𝒞 : Subgroup (GL (Fin D.n) ℚ_[l]), (∃ R, ∀ g ∈ 𝒞, abs_val_le_pow R g.1) →
  (∀ g ∈ 𝒞, is_good_transform D.L g.1 ∧ linear_constraints D g.1 ∧ abs_val_le_pow 1 ((1 - ε) * g.1)) → ∃ β ∈ unitary_set_from_matrix D M ε, ∀ g ∈ 𝒞, abs_val_le_pow c (theta_linear_map β * g.1 * theta_linear_map β⁻¹)
def weight_data_structure_analytic_structural_axioms : Prop := ∃ h, ε *ᵥ h = h ∧ of_lb_and D.L h = ⊤ ∧ ∀ b, ε *ᵥ b = b → commutator_x D.L ℚ_[l] h b = 0 → b ∈ Submodule.span ℚ_[l]
  {v | ∃ ω ∈ W.commutant_of_lie_element D, ∃ s, of_lb_and D.L s = ⊤ ∧ commutator_x D.L ℚ_[l] h s = 0 ∧ (∀ b', commutator_x D.L ℚ_[l] h b' = 0 → commutator_x D.L ℚ_[l] s b' = 0) ∧ v = theta_linear_map ω *ᵥ s}
end
def vector_weight_support (D : data_bundle_almost_complex_lattice_automorphic) (M : ℕ) (W : Set (vec_2 D.n ℝ)) : Prop := matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 D.X {f | ∃ k, D.symplectic_change_of_basis M k f} W
def parametric_scheme (P : ∀ (D : data_bundle_almost_complex_lattice_automorphic) (l : ℕ) [Fact l.Prime], ℕ → sq_matrix D.n ℚ_[l] → Prop) : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (l : ℕ) [Fact l.Prime] M ε,
  irreducibility_and_nonzero D → 3 ≤ M → M.Coprime l → 3 ∣ M * l → transcendental_witness D ε → P D l M ε
def p_adic_log_spectrum_bound : Prop := ∀ n (L : structure_alt_jac n) (l : ℕ) [Fact l.Prime] (g : sq_matrix n ℚ_[l]), (special_mu_set L).Nonempty → unitary_condition L g → (∃ a, auxiliary_structure_hypotheses_transcendence_flatness_framework L g a) ∧
  ∀ a, auxiliary_structure_hypotheses_transcendence_flatness_framework L g a → ad L ℚ_[l] a ∈ Algebra.adjoin ℚ_[l] {g} ∧ (∀ a', auxiliary_structure_hypotheses_transcendence_flatness_framework L g a' → ∃ q : ℚ, 0 < q ∧ a' = (q : ℚ_[l]) • a) ∧
    (approx_pair_polynomial_approximation_bounds_2 (l : ℝ)⁻¹ g 1 → g ∈ Algebra.adjoin ℚ_[l] {ad L ℚ_[l] a})
def property_with_bound : Prop := ∀ n (L : structure_alt_jac n) (l : ℕ) [Fact l.Prime] (𝔥 : is_symplectic_form n ℚ_[l]) (T : sq_matrix n ℚ_[l]), (special_mu_set L).Nonempty → is_good_transform L T →
  IsOfFinOrder T → 𝔥.map T.mulVecLin = 𝔥 → (∃ a, T *ᵥ a - a ∉ top_divides_y0 L 𝔥) → ∀ r > 0, ∃ d c : ℕ, ∀ m,
    (∃ s : Finset (sq_matrix n ℚ_[l]), l ^ (m * (d + 1)) ≤ c * s.card ∧ ∀ g ∈ s, unitary_condition L g ∧ approx_pair_polynomial_approximation_bounds_2 r g 1 ∧ ∀ g' ∈ s, matrix_mv_polynomial_entries 𝔥 m (g⁻¹ * g') → g = g') ∧
    ∃ s : Finset (sq_matrix n ℚ_[l]), s.card ≤ c * l ^ (m * d) ∧ ∀ g, unitary_condition L g → g * T = T * g → ∃ g' ∈ s, unitary_condition L g' ∧ matrix_mv_polynomial_entries 𝔥 m (g'⁻¹ * g)
def bounded_factorization_over_ultrametric : Prop := algebraic_group_decomposition.holds_free_lattice_evaluation fun H _ _ => ∀ (K : Type) [NormedField K] [IsUltrametricDist K] [CharZero K], ∃ c : ℝ, ∀ g, is_good_transform H.L g →
  ∃ a b, ∃ t ∈ algebraic_group_decomposition.T H (⊤ : Subring K), is_good_transform H.L a ∧ is_good_transform H.L b ∧ g = a * t * b ∧ abs_val_le_pow c a ∧ abs_val_le_pow c b
def main_inductive_step_lie_adjugation_intertwining : Prop := parametric_scheme fun D _ _ M ε => is_zero_or_monomial D ∨ (∃ D₀ ι X, is_zero_or_monomial D₀ ∧ theta_functoriality D₀ D ι 1 X) → weight_data_structure_analytic_structural_axioms D ε → uniform_conjugation_bound D M ε
def lie_ideal_nerette_bound : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) M 𝒲 τ, irreducibility_and_nonzero D → 0 < M → 3 ∣ M → transfer_structure_congruence.compatible_subring_structure D M 𝒲 → 𝒲.Nonempty → D.matroid_isomorphism D τ → (∃ x ∈ D.X, integrality_conditions_main τ x = x) →
  ¬ IsOfFinOrder τ → integrality_conditions_main τ '' 𝒲 ⊆ 𝒲 → 𝒲 = D.X
def closure_under_operation : Prop := parametric_scheme fun D l _ M ε => ∀ j 𝒲, transfer_structure_congruence.compatible_subring_structure D (M * l ^ (j + 1)) 𝒲 → 𝒲.Nonempty → 𝒲 ≠ D.X →
  specialized_witness_weighted_valuation_3 (l := l) {α ∈ unitary_set_from_matrix D M ε | integrality_conditions_main α '' 𝒲 ⊆ 𝒲}
def refinement_generator_step : Prop := parametric_scheme fun D l _ M ε => ∀ y j W, field_data D M ε y → vector_weight_support D (M * l ^ (j + 1)) W → y ∈ W → W ≠ D.X →
  specialized_witness_weighted_valuation_3 (l := l) {α ∈ unitary_set_from_matrix D M ε | ∃ j' W', vector_weight_support D (M * l ^ (j + 1 + j')) W' ∧ jet_universe_contains_special_set (D.tag_of (M * l ^ (j + 1))) W' = W ∧ integrality_conditions_main α '' W' ⊆ W}
def refined_iterate_covering : Prop := parametric_scheme fun D l _ M ε => uniform_conjugation_bound D M ε → ∃ c : ℕ, ∀ y j j' W W' (A : Finset (sq_matrix D.n ℚ)), field_data D M ε y →
  vector_weight_support D (M * l ^ (j + 1)) W → vector_weight_support D (M * l ^ (j + 1 + j')) W' → jet_universe_contains_special_set (D.tag_of (M * l ^ (j + 1))) W' = W → y ∈ W → W ≠ D.X →
  (∀ α ∈ A, α ∈ unitary_set_from_matrix D M ε ∧ integrality_conditions_main α '' W' ⊆ W ∧ ∀ β ∈ A, is_clearable_by_scaling 1 (α * β⁻¹) → α = β) → ∃ k₀ > 0, ∃ C, ∀ k C',
    ∃ m, A.card * k ^ matrix_quadratic_form_bounds.F.dim D.X {f | ∃ k, D.symplectic_change_of_basis (M * l ^ (j + 1)) k f} W ≤ c * m ∧
      (k₀ ∣ k + C' → C ≤ C' → independent_on_Z (F_S_inverse D (D.tag_of (M * l ^ (j + 1))) (k + C')) W m)
def nilpotent_element_bound : Prop := parametric_scheme fun D l _ M ε => ∀ (Z : vec_2 D.n ℚ_[l]) w₀ r (z : _ → Fin r → ℂ) Δ, W.embedding_data_automorphic_transfer_framework D 3 w₀ z Δ → uniform_conjugation_bound D M ε → ε *ᵥ Z = Z →
  Z ≠ 0 → IsNilpotent (ad D.L ℚ_[l] Z) → ∃ c : ℕ, ∀ y w f (B : ℕ), field_data D M ε y → D.symplectic_change_of_basis 3 w f → (∃ b ∈ D.X, f b ≠ 0) →
    (∀ (s : ℚ_[l]), ∀ α ∈ submodule_extension_structure D l M, ‖s‖ ≤ l ^ B → approx_pair_polynomial_approximation_bounds_2 1 (theta_linear_map α * IsNilpotent.exp (s • ad D.L ℚ_[l] Z)) 1 → f (integrality_conditions_main α y) = 0) →
    l ^ B ≤ (w + 2) ^ c

structure full_setup_structure {D₀ : data_bundle_almost_complex_lattice_automorphic} (U₀ : nat_le_mul_class D₀.n) (y : vec_2 D₀.n ℝ) (k : vector_field_and_frame_conditions) {l : ℕ} [Fact l.Prime] {p : ℕ} (v : rule_entry p) (E : ℕ) (x : vec_2 D₀.n ℝ)
    (w : ℕ → gl_int D₀.n) (𝔱 : nat_le_mul_class D₀.n) (W : sq_matrix D₀.n ℚ_[l]) : Prop where
  exists_decomposition : good_subspace_with_prime_rank D₀ U₀ ∧ exists_good_decomposition_basis_existence_decomposition D₀ ∧ D₀.minimal_sub_object y = U₀ ∧ Minimal (fun V => D₀.stewart_theorem_identity V y ∧ V ≠ ⊥) U₀ ∧ p.Coprime (15 * l)
  pt : (S.C D₀).monotone_predicate_le k y ∧ (S.C D₀).monotone_predicate_le k x ∧ D₀.good_sequence_properties 𝔱 x ∧ D₀.exists_commute 𝔱 = 𝔱
  span_of_algebra_map_image : ∀ j, w j ∈ D₀.tag_of 3 ∧ congruent_mod_n (l ^ j) (w j).1 (w (j + 1)).1 ∧ matrix_reduction_relation (S.C D₀) v E ((15 * l ^ j) ^ 3) (multiplicative_action_instance (w (3 * j)) x) y
  lim : Tendsto (fun j => theta_linear_map (map_int_to_rat (w j).1)) atTop (𝓝 W)
def existence_of_descent_subspace : Prop := ∀ (D₀ : data_bundle_almost_complex_lattice_automorphic) U₀ y k (l : ℕ) [Fact l.Prime] (ε : sq_matrix D₀.n (def_null_condition l)), good_subspace_with_prime_rank D₀ U₀ → exists_good_decomposition_basis_existence_decomposition D₀ → D₀.minimal_sub_object y = U₀ →
  Minimal (fun V => D₀.stewart_theorem_identity V y ∧ V ≠ ⊥) U₀ → (S.C D₀).monotone_predicate_le k y → unit_coefficient_in_valuation_ring D₀ ε → let h_extended_model_2 := span_eps_image ε (p_adic_span_submodule l (S.C D₀) k y)
  ∃ k' p, ∃ v : rule_entry p, ∃ E x w, ∃ (𝔱 : nat_le_mul_class D₀.n) (W : sq_matrix D₀.n ℚ_[l]) (w_exists : _), ∃ a ∈ h_extended_model_2 ⊓ span_eps_image ε (W.mulVec '' (option_elim_nat '' (𝔱 : Set _))), full_setup_structure S U₀ y k' v E x w 𝔱 W ∧
    p_adic_span_submodule l (S.C D₀) k' y = p_adic_span_submodule l (S.C D₀) k y ∧ h_extended_model_2 ≠ ⊥ ∧ h_extended_model_2 ≤ w_exists ∧ w_exists ≤ LinearMap.range ε.mulVecLin ⊓ top_divides_y0 D₀.L h_extended_model_2 ∧
    Lie.Sub D₀.L w_exists ∧ p_adic_approximation_condition D₀ y ε w_exists ∧ ∀ b ∈ w_exists, (spectrum (def_null_condition l) (ad D₀.L _ b)).ncard ≤ (spectrum (def_null_condition l) (ad D₀.L _ a)).ncard
structure transfer_data_structure_lie_adjugation_intertwining {D₀ D : data_bundle_almost_complex_lattice_automorphic} (ι : compatible_embedding_structure D₀ D) {l : ℕ} [Fact l.Prime] (𝔩 : is_symplectic_form D₀.n ℚ_[l]) (𝔱 : nat_le_mul_class D₀.n) (W : sq_matrix D₀.n ℚ_[l])
    (ε : sq_matrix D.n ℚ_[l]) (t : sq_matrix D.n ℚ) (W' : sq_matrix D.n ℚ_[l]) (𝔥 𝔰 : is_symplectic_form D.n ℚ_[l]) (h Z : vec_2 D.n ℚ_[l]) : Prop where
  quarter_min : irreducibility_and_nonzero D ∧ (∃ X, theta_functoriality D₀ D ι 1 X) ∧ transcendental_witness D ε ∧ ∀ a, cast_vec_int_to_rat a ∈ Submodule.span ℤ {v | ∃ z x, commutant_of_lie_element D ⊤ z ∧ v = map_int_to_rat z *ᵥ ι *ᵥ cast_vec_int_to_rat x}
  tor : D.Hom D t ∧ IsOfFinOrder t ∧ linear_constraints (l := l) D (theta_linear_map t) ∧ (∀ a ∈ 𝔱, t *ᵥ ι *ᵥ a = ι *ᵥ a) ∧ unitary_condition D.L W' ∧ linear_constraints D W' ∧ W' * mod_p_map ι = mod_p_map ι * W
  block_to_move_alt : (∃ ε', transcendental_witness D ε' ∧ ε * ε' = 0 ∧ 𝔥 = Submodule.span ℚ_[l] {b | ∃ ω ∈ almost_complex_lattice_automorphic.W.commutant_of_lie_element D, ∃ a ∈ 𝔩, b = ε' *ᵥ theta_linear_map ω *ᵥ mod_p_map ι *ᵥ a}) ∧
    𝔥.map (W' * theta_linear_map t * W'⁻¹).mulVecLin = 𝔥 ∧ ∃ a, (W' * theta_linear_map t * W'⁻¹) *ᵥ a - a ∉ top_divides_y0 D.L 𝔥
  opaque_triple_implication : of_lb_and D.L h = ⊤ ∧ (∀ a ∈ insert h (𝔰 : Set _), ε *ᵥ a = a ∧ (W' * theta_linear_map t * W'⁻¹) *ᵥ a = a) ∧ Z ∈ 𝔰 ∧ Z ≠ 0 ∧
    IsNilpotent (ad D.L ℚ_[l] Z) ∧ ∀ a ∈ 𝔩, ε *ᵥ mod_p_map ι *ᵥ a ∈ wt D.L h 0 ⊓ top_divides_y0 D.L 𝔰 ⊔ ⨆ i > 0, wt D.L h i
def subalgebra_span_decomposition : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) U₀ U y, irreducibility_and_nonzero D → Top.complex_structure_matrix D U₀ → Minimal (fun V => D.stewart_theorem_identity V y ∧ V ≠ ⊥) U₀ → D.minimal_sub_object y = U₀ →
  D.stewart_theorem_identity U y → U ≠ ⊥ → ∃ F₄ : Subalgebra ℚ (sq_matrix D.n ℚ), ↑F₄ ⊆ W.commutant_of_lie_element D ∧
    U = Submodule.span ℚ {b | ∃ ω ∈ F₄, ∃ a ∈ U₀, b = ω *ᵥ a} ∧ ∃ (m : ℕ) (e : Fin m → vec_2 D.n ℚ), (∀ i, e i ∈ U₀) ∧
      (∀ a ∈ U, ∃ ω : Fin m → _, (∀ i, ω i ∈ F₄) ∧ a = ∑ i, ω i *ᵥ e i) ∧
        ∀ ω : Fin m → _, (∀ i, ω i ∈ W.commutant_of_lie_element D) → ∑ i, ω i *ᵥ e i = 0 → ω = 0
def uniform_existence (P : ∀ {D₀ : data_bundle_almost_complex_lattice_automorphic}, vec_2 D₀.n ℝ → vector_field_and_frame_conditions → ∀ (l : ℕ) [Fact l.Prime], ℕ → vec_2 D₀.n ℝ → (ℕ → gl_int D₀.n) → nat_le_mul_class D₀.n → sq_matrix D₀.n ℚ_[l] → Prop) :
    Prop := ∀ (D₀ : data_bundle_almost_complex_lattice_automorphic) U₀ y k (l : ℕ) [Fact l.Prime] p (v : rule_entry p) E x w 𝔱 W, full_setup_structure S (D₀ := D₀) U₀ y k v E x w 𝔱 W → P y k l p x w 𝔱 W
def jet_extension_local : Prop := uniform_existence S fun {D₀} y k l _ _ _ _ 𝔱 W => ∀ (ε₀ : sq_matrix D₀.n (def_null_condition l)) w_exists a h₀ witness_lie, unit_coefficient_in_valuation_ring D₀ ε₀ → let h_extended_model_2 := span_eps_image ε₀ (p_adic_span_submodule l (S.C D₀) k y)
  let I := LinearMap.range ε₀.mulVecLin
  a ∈ h_extended_model_2 ⊓ span_eps_image ε₀ (W.mulVec '' (option_elim_nat '' (𝔱 : Set _))) → h_extended_model_2 ≠ ⊥ → h_extended_model_2 ≠ I → h_extended_model_2 ≤ w_exists → h_extended_model_2 ≤ top_divides_y0 D₀.L h_extended_model_2 → reduction_data_lie_adjugation_intertwining D₀.L I w_exists a h₀ witness_lie → Pair D₀.L I a witness_lie →
  ∃ D ι ε t W' 𝔥 𝔰 h Z, transfer_data_structure_lie_adjugation_intertwining (D := D) ι (p_adic_span_submodule l (S.C D₀) k y) 𝔱 W ε t W' 𝔥 𝔰 h Z ∧ weight_data_structure_analytic_structural_axioms D ε ∧
    ∀ M, 3 ≤ M → M.Coprime l → ∀ α ∈ unitary_set_from_matrix D M ε, field_data D M ε (integrality_conditions_main (α * ι) y)
section
variable {D₀ D : data_bundle_almost_complex_lattice_automorphic} (ι : compatible_embedding_structure D₀ D) (k : vector_field_and_frame_conditions) (y x : vec_2 D₀.n ℝ) (Γ : Subgroup (gl_int D.n)) (N M : ℕ) (A : Finset (compatible_embedding_structure D₀ D))
def motivic_polynomial_invariant : Prop := ∀ u, rep_pair_admissibility (S.C D) k (integrality_conditions_main ι y) u → ∀ γ ∈ Γ, ∃ γ' ∈ Γ, congruent_mod_n N (u N * γ.1) (γ'.1 * u N)
def bound_predicate : Set (vec_2 D.n ℝ) := {b | ∃ α ∈ A, ∃ γ₀ ∈ D₀.tag_of 3, ∃ u u₀, rep_pair_admissibility (S.C D₀) k y u ∧ rep_pair_admissibility (S.C D₀) k x u₀ ∧
  congruent_mod_n (M ^ 3) (u (M ^ 3) * γ₀.1) (u₀ (M ^ 3)) ∧ b = integrality_conditions_main α (multiplicative_action_instance γ₀ x)}
end
def main_counting_bound_lie_adjugation_intertwining : Prop := ∀ D₀ D (ι : compatible_embedding_structure D₀ D), is_zero_or_monomial D₀ → exists_good_decomposition_basis_existence_decomposition D₀ → ∃ c : ℕ, ∀ (X : ℝ) Γ N M A k x y p (v : rule_entry p) (E d : ℕ),
  auxiliary_large_condition Γ M (insert ι A) D.n X → filtration_pair D Γ N → N ∣ M → (∀ b ∈ ({x, y} : Set _), (S.C D₀).monotone_predicate_le k b ∧ (S.C D₀).bounded_growth_embeddings k b X) →
  (S.C D).monotone_predicate_le k (integrality_conditions_main ι y) → (Module.finrank ℚ k + E + p : ℝ) ≤ X → M.Coprime p → matrix_reduction_relation (S.C D₀) v E (M ^ 3) x y →
  motivic_polynomial_invariant S ι k y Γ N → covering_by_dependence D Γ (bound_predicate S k y x M A) d → d * X ^ c < Γ.relIndex (D.tag_of 3) →
  ∃ (w : ℕ) (f : vec_2 D.n ℝ → ℂ), (w : ℝ) ≤ (N + X) ^ c ∧ D.symplectic_change_of_basis 3 w f ∧ (∃ b ∈ D.X, f b ≠ 0) ∧ ∀ α ∈ A, f (integrality_conditions_main α y) = 0
def inductive_step_construction : Prop := uniform_existence S fun {D₀} y k l _ _ x w 𝔱 W => ∀ D ι ε t W' 𝔥 𝔰 h Z M₀,
  transfer_data_structure_lie_adjugation_intertwining (D := D) ι (p_adic_span_submodule l (S.C D₀) k y) 𝔱 W ε t W' 𝔥 𝔰 h Z → M₀ ∣ 15 → 3 ≤ M₀ → M₀.Coprime l → 3 ∣ M₀ * l →
  ∃ k', k ≤ k' ∧ (S.C D).monotone_predicate_le k' (integrality_conditions_main ι y) ∧ ∀ (c : ℕ) (X₀ : ℝ), ∃ X ≥ X₀, ∃ Γ N j A B d, ∃ α₀ ∈ unitary_set_from_matrix D M₀ ε,
    auxiliary_large_condition Γ (15 * l ^ j) (insert ι A) D.n X ∧ filtration_pair D Γ N ∧ N ∣ 15 * l ^ j ∧ motivic_polynomial_invariant S ι k' y Γ N ∧
    covering_by_dependence D Γ (bound_predicate S k' y (multiplicative_action_instance (w (3 * j)) x) (15 * l ^ j) A) d ∧ d * X ^ c < Γ.relIndex (D.tag_of 3) ∧ (N + X + 2) ^ c < (l : ℝ) ^ (B : ℕ) ∧
    ∀ s : ℚ_[l], ∀ α ∈ submodule_extension_structure D l M₀, ‖s‖ ≤ l ^ B → approx_pair_polynomial_approximation_bounds_2 1 (theta_linear_map α * IsNilpotent.exp (s • ad D.L ℚ_[l] Z)) 1 →
      ∃ γ ∈ D.tag_of 3, ∃ β ∈ A, α * α₀ * ι = map_int_to_rat γ.1 * β
def dichotomy_subspace_or_pair : Prop := ∀ (D₀ : data_bundle_almost_complex_lattice_automorphic) U₀ y k (l : ℕ) [Fact l.Prime] (ε : sq_matrix D₀.n (def_null_condition l)), good_subspace_with_prime_rank D₀ U₀ → exists_good_decomposition_basis_existence_decomposition D₀ → D₀.minimal_sub_object y = U₀ →
  Minimal (fun V => D₀.stewart_theorem_identity V y ∧ V ≠ ⊥) U₀ → (S.C D₀).monotone_predicate_le k y → unit_coefficient_in_valuation_ring D₀ ε → let h_extended_model_2 := span_eps_image ε (p_adic_span_submodule l (S.C D₀) k y)
  let I := LinearMap.range ε.mulVecLin
  h_extended_model_2 = I ∨ ∃ w_exists a h witness_lie, h_extended_model_2 ≤ w_exists ∧ w_exists ≤ top_divides_y0 D₀.L h_extended_model_2 ∧ a ∈ h_extended_model_2 ∧ p_adic_approximation_condition D₀ y ε w_exists ∧ reduction_data_lie_adjugation_intertwining D₀.L I w_exists a h witness_lie ∧ ¬ Pair D₀.L I a witness_lie
def main_theorem_hypotheses_chain_lie_adjugation_intertwining : Prop := matrix_determinant_diophantine_approximation.parametric_transfer_property S → existence_of_descent_subspace S → reduction_existence_statement → jet_extension_local S → main_inductive_step_lie_adjugation_intertwining → inductive_step_construction S → main_counting_bound_lie_adjugation_intertwining S → nilpotent_element_bound → dichotomy_subspace_or_pair S
def extension_case_conclusion : Prop := Ext S → eigenspace_decomposition_condition → p_adic_log_spectrum_bound → main_p_adic_implication → dichotomy_subspace_or_pair S → p_adic_membership_claim S
end almost_complex_lattice_automorphic.lie_adjugation_intertwining
