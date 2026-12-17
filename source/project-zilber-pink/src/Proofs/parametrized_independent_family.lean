import Proofs.analytic_diophantine_approx
import Proofs.constructible_curve_infimum
import Proofs.directional_derivative_analytic
import Proofs.transcendence_main_hypotheses
import Proofs.approximation_growth_bounds

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.analytic_diophantine_approximation
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic Matrix MvPolynomial Complex Filter Topology
open scoped Real

def parametrization_conditions {a : ℕ} {ι : Type} (g : V a → ι → ℂ) (b : ℕ) : Prop := ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J)
  (L : List (zero_count_main.bracket_structure J)) (K : zero_count_main.local_data_structure_local_embedding_approximation_2 14) (z : (J → ℝ) → V a), Fintype.card J ≤ b ∧
  (∀ (κ : Type) [Fintype κ] [DecidableEq κ] (e : J ↪ κ) (S : ℕ), b ≤ S → Fintype.card κ ≤ S → K.ok S (L.map (zero_count_main.pull e))) ∧
  Continuous z ∧ Function.Injective z ∧ Set.range z = bounded_strip_region a ∧ ∀ i, approximation_growth_bounds.re_im_in_power_of_W L b fun t => g (z t) i
def main_hypothesis_parametrization : Prop := ∀ s (ζ : V s) R a n q m (f : V a → V m) (G : V a → complex_matrix_analytic_diophantine_approximation n q) G' T (κ : algebraic_structure_data_centralizer_adjoin_approximation n), growth_param_conditions R → m ≤ R → analytic_with_poly_derivatives R (subspace_data_structure 1000 a) f →
  (∀ i, is_vanishing_on_set ζ R (subspace_data_structure 1000 a) (f · i)) → cell_lifting_data R G G' T → zeta_measure_structure R (fun z => Fin.append (f (exp_decay_factor z)) (exp_decay_factor z)) G → κ.det ≠ 0 →
  (∀ i k, transcendental_witness R (full_partition_conditions (3 / 4) a) (fun z => f (exp_decay_factor z)) fun z => ((G z)ᵀ * κ * G z : algebraic_structure_data_centralizer_adjoin_approximation q) i k) →
  parametrization_conditions (fun z => Sum.elim (f (exp_decay_factor z)) fun p : Fin n × Fin q => G z p.1 p.2) (A 3 R)

def nat_poly_bound_growth_bound_predicates (b : ℕ) (x : ℝ) : ℝ := (b * (1 + x)) ^ b
section
variable (D : data_bundle_almost_complex_lattice_automorphic)
def prime_power_vanishing (y : vec_2 D.n ℝ) (e : vec_2 D.n ℂ) : ℝ := (star e ⬝ᵥ (D.real_quadratic_operator y).map ofReal *ᵥ e).re
structure main_structure_unitary_approximation_setup (b : ℕ) : Prop where
  submatrix_2 : growth_param_conditions b ∧ choice_admissibility D.L b
  scalar_form_under_central_commutation : ∀ (β : ℂ → vec_2 D.n ℝ) z (ρ : ℝ), Set.MapsTo β (Metric.ball z ρ) D.X →
    AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) (Metric.ball z ρ) → ∀ t ∈ Metric.ball z ρ, H.Eqv D ((ρ / (ρ - ‖t - z‖)) ^ b) (β z) (β t)
  hensel_lemma_holds : ∀ y ∈ D.X, ∀ y₁ ∈ D.X, ∀ e, prime_power_vanishing D y₁ (D.pm y₁ *ᵥ D.e2 (-D.co y₁ y) *ᵥ e) ≤ b * prime_power_vanishing D y (D.pm y *ᵥ e)
structure bounded_chart_structure (K : galois_descent_framework.matrix_inverse_data D) (b : ℕ) : Prop where
  sz : ‖D.y₀‖ ≤ b ∧ ∀ i p, ‖K.A p i‖ ≤ b ∧ ‖K.B i p‖ ≤ b
  reindex_family_via_equiv_structure_transfer_via_reindexing : ∀ y ∈ D.X, ‖K.cd y‖ ≤ b ∧ ∀ v ∈ Metric.closedBall (K.cd y) (nat_poly_bound_growth_bound_predicates b ‖y‖)⁻¹, v ∈ K.Ω ∧ ‖K.pt v - y‖ ≤ 1
  mid : ∃ e Ψ : sq_matrix D.n ℂ, e * e = e ∧ (∀ x, e * ad D.L ℂ x = ad D.L ℂ x * e) ∧ e * D.embed_right_real D.y₀ = 0 ∧
    Ψ * ((transpose_relation D.L ℂ)⁻¹ * (Matrix.of fun i j => (D.pm D.y₀ * ad D.L ℂ (Pi.single i 1) * D.pm D.y₀ * ad D.L ℂ (Pi.single j 1)).trace) +
      e - (2 : ℂ)⁻¹ • (D.pm D.y₀ + D.filter_add_step D.y₀)) = 1 ∧ ∀ i j, ‖e i j‖ ≤ b ∧ ‖Ψ i j‖ ≤ b
def filtration_structure_filtration_weight_decomposition {q : ℕ} (S₀ : algebraic_structure_data_centralizer_adjoin_approximation q) (S₁ : complex_matrix_analytic_diophantine_approximation q D.n) (y : vec_2 D.n ℝ) (G : complex_matrix_analytic_diophantine_approximation D.n q) : Prop := S₁ * D.filter_add_step D.y₀ = S₁ ∧
  (∀ v, D.filter_add_step y *ᵥ v = v ↔ ∃ u, (G * S₁) *ᵥ u = v) ∧ ∀ v, D.pm y *ᵥ v = 0 ↔ ∃ u, (G * S₀) *ᵥ u = v
structure local_chart_independence_structure (M : ℕ) {κ : Type} (θ : vec_2 D.n ℝ → κ → ℂ) {s : ℕ} (ζ : V s) (b : ℕ) {r : ℕ} (O : Set (vec_2 D.n ℝ))
    (ψ : vec_2 D.n ℝ → V r) : Prop where
  op : r ≤ b ∧ ∀ y ∈ O, y ∈ D.X ∧ O ∈ 𝓝[D.X] y ∧ ∀ i, galois_descent_framework.analytic_at_point_galois_descent_framework D (ψ · i) y
  inv : ∀ γ ∈ D.tag_of M, ∀ y ∈ O, multiplicative_action_instance γ y ∈ O ∧ ψ (multiplicative_action_instance γ y) = ψ y
  coefficient_true_branch : ∃ ι : κ → Fin r, ∀ y ∈ O, ∃ c : ℂ, c ≠ 0 ∧ ∀ i, θ y i = c * ψ y (ι i)
  im : ∀ y ∈ O, ∀ p, (∀ Q, is_algebraic_relation ζ b Q → (eval (ψ y) Q = 0 ↔ eval p Q = 0)) → p ∈ ψ '' O
  Z_satisfies_relation : ∀ y ∈ O, ∃ γ ∈ D.tag_of M, ‖multiplicative_action_instance γ y‖ ≤ nat_poly_bound_growth_bound_predicates b ‖ψ y‖
structure period_domain_seminorm_axiom_bundle (M b : ℕ) {r q : ℕ} (O : Set (vec_2 D.n ℝ)) (ψ : vec_2 D.n ℝ → V r) (G : vec_2 D.n ℝ → complex_matrix_analytic_diophantine_approximation D.n q) (G' : vec_2 D.n ℝ → complex_matrix_analytic_diophantine_approximation q D.n)
    (S₀ : algebraic_structure_data_centralizer_adjoin_approximation q) (S₁ : complex_matrix_analytic_diophantine_approximation q D.n) : Prop where
  jet_implies : q ≤ b ∧ ∀ y ∈ O, ∀ i k, galois_descent_framework.analytic_at_point_galois_descent_framework D (G · i k) y ∧ galois_descent_framework.analytic_at_point_galois_descent_framework D (G' · k i) y
  inv : ∀ γ ∈ D.tag_of M, (matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D γ - 1) ^ 3 = 0 → ∀ y ∈ O, G (multiplicative_action_instance γ y) = matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D γ * G y ∧ G' (multiplicative_action_instance γ y) * matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D γ = G' y
  fl : ∀ y ∈ O, G y * G' y = 1 ∧ filtration_structure_filtration_weight_decomposition D S₀ S₁ y (G y)
  shift_deriv : ∃ Ω : Fin r → sq_matrix q (MvPolynomial (Fin r) ℂ), (∀ l i k, (Ω l i k).totalDegree ≤ b) ∧ ∀ β : ℂ → vec_2 D.n ℝ,
    (∀ᶠ u in 𝓝 0, β u ∈ O) → AnalyticAt ℂ (fun u => D.co D.y₀ (β u)) 0 → ∀ i k, deriv (fun u => G (β u) i k) 0 =
      (G (β 0) * ∑ l, deriv (fun u => ψ (β u) l) 0 • (Ω l).map (eval (ψ (β 0))) : complex_matrix_analytic_diophantine_approximation D.n q) i k
  gl_int_to_matrix_R : ∃ Γ : sq_matrix q (MvPolynomial (Fin r) ℂ), (∀ i k, (Γ i k).totalDegree ≤ b) ∧
    ∀ y ∈ O, (G y)ᵀ * transpose_relation D.L ℂ * G y = Γ.map (eval (ψ y))
  to_onnf_abbrev : ∀ y ∈ O, ∀ i k, ‖G y i k‖ ≤ nat_poly_bound_growth_bound_predicates b (‖y‖ + ‖ψ y‖) ∧ ‖G' y k i‖ ≤ nat_poly_bound_growth_bound_predicates b (‖y‖ + ‖ψ y‖)
def good_data_structure_padic_valuation_ring (M : ℕ) {κ : Type} (θ : vec_2 D.n ℝ → κ → ℂ) {s : ℕ} (ζ : V s) (b : ℕ) : Prop := ∃ 𝒪 : Finset (Set (vec_2 D.n ℝ)), 𝒪.card ≤ b ∧
  (∀ y ∈ D.X, ∃ O ∈ 𝒪, y ∈ O) ∧ ∀ O ∈ 𝒪, ∃ (r q : ℕ) (ψ : vec_2 D.n ℝ → V r) (G : _ → complex_matrix_analytic_diophantine_approximation D.n q), ∃ G' S₀ S₁,
    local_chart_independence_structure D M θ ζ b O ψ ∧ period_domain_seminorm_axiom_bundle D M b O ψ G G' S₀ S₁
variable {D} {a : ℕ}
def equivariant_projection (M : ℕ) (y : V a → vec_2 D.n ℝ) (T : Fin a → gl_int D.n) : Prop := 3 ∣ M ∧ Set.MapsTo y (full_partition_conditions 1 a) D.X ∧
  AnalyticOnNhd ℂ (fun z => D.co D.y₀ (y z)) (full_partition_conditions 1 a) ∧
    ∀ j, T j ∈ D.tag_of M ∧ (∀ l, Commute (T j) (T l)) ∧ ∀ z ∈ full_partition_conditions 1 a, y (z + Pi.single j 1) = multiplicative_action_instance (T j) (y z)
def cone_vector (N : Fin a → vec_2 D.n ℚ) (z : V a) : vec_2 D.n ℂ := ∑ j, z j • unit_conjugate (int_to_rat_coe (N j))
def nilpotent_triple_condition (R : ℕ) (N : Fin a → vec_2 D.n ℚ) : Prop := a ≤ R ∧ neighborhood_structure R (Matrix.of N) ∧
  ∀ i j k, ad D.L ℚ (N i) *ᵥ N j = 0 ∧ ad D.L ℚ (N i) * ad D.L ℚ (N j) * ad D.L ℚ (N k) = 0
def transcendence_setup_transcendence_approximation_main (e : vec_2 D.n ℝ) : Prop := ∀ w : ℂ, 0 ≤ w.im → ∀ x ∈ D.X, ∃ y, D.structure_morphism_data (w • unit_conjugate e) x y
def principal_element_conditions {K : Type} [Field K] (e h f : vec_2 D.n K) : Prop := ad D.L K e ^ 3 = 0 ∧ ad D.L K e *ᵥ f = h ∧
  ad D.L K h *ᵥ e = (2 : K) • e ∧ ad D.L K h *ᵥ f = -((2 : K) • f)
def eigenvector_condition_analytic_diophantine_approximation (h : vec_2 D.n ℝ) (l : ℤ) (w : vec_2 D.n ℝ) : Prop := ad D.L ℝ h *ᵥ w = (l : ℝ) • w
def point_satisfies_conditions (R : ℕ) (y : vec_2 D.n ℝ) : Prop := y ∈ D.X ∧ ∃ P : sq_matrix D.n ℤ, P.det ≠ 0 ∧ (∀ i j, |P i j| ≤ R) ∧
  ∃ χ, matrix_quadratic_form_bounds.p_adic_condition (1 / R) ((matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds P)ᵀ * D.real_quadratic_operator y * matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds P) χ
end

def jet_patch_extension : Prop := def_inductive_property_over_bases fun D M _ _ θ => ∀ s (ζ : V s) b r O (ψ : _ → V r) a (g : V a → V r), local_chart_independence_structure D M θ ζ b O ψ →
  AnalyticOnNhd ℂ g (subspace_data_structure 1000 a) → Set.MapsTo g (subspace_data_structure 1000 a) (ψ '' O) → ∀ y₁ ∈ O, ψ y₁ = g 1 →
    ∃ y T, equivariant_projection M y T ∧ y 0 = y₁ ∧ ∀ z ∈ full_partition_conditions 1 a, y z ∈ O ∧ ψ (y z) = g (exp_decay_factor z)
def jet_uniqueness_up_to_twist : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) M R a (y : V a → vec_2 D.n ℝ) T, main_structure_unitary_approximation_setup D R → a ≤ R → equivariant_projection M y T → ‖y 0‖ ≤ R → ∃ N, nilpotent_triple_condition (A 1 R) N ∧
  (∀ j, matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D (T j) = D.e2 (unit_conjugate (int_to_rat_coe (N j))) ∧ pure_shimura_bounds_composite_structure (A 1 R) (T j)) ∧ ∀ z ∈ full_partition_conditions (3 / 4) a, ‖y z‖ ≤ A 1 R * (1 + ‖z‖) ^ A 1 R
def antitone_cone_extension : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) e, ad D.L ℝ e ^ 3 = 0 → ∀ x ∈ D.X, (∀ w : ℂ, 0 ≤ w.im → ∃ y, D.structure_morphism_data (w • unit_conjugate e) x y) → transcendence_setup_transcendence_approximation_main e
def main_approximation_bound_analytic_diophantine_approximation : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) M R R' a q (y : V a → vec_2 D.n ℝ) T N (G : _ → complex_matrix_analytic_diophantine_approximation D.n q) G' S₀ S₁, main_structure_unitary_approximation_setup D R → equivariant_projection M y T → ‖y 0‖ ≤ R → nilpotent_triple_condition R N →
  (∀ j, matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D (T j) = D.e2 (unit_conjugate (int_to_rat_coe (N j)))) → cell_lifting_data R' G G' (fun j => matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D (T j)) →
  (∀ z ∈ full_partition_conditions (3 / 4) a, filtration_structure_filtration_weight_decomposition D S₀ S₁ (y z) (G z)) → (∀ j, transcendence_setup_transcendence_approximation_main (int_to_rat_coe (N j))) ∧ ∀ z : V a,
    (∀ j, |(z j).re| ≤ 1 ∧ 0 ≤ (z j).im) → ∃ x ∈ D.X, ‖x‖ ≤ A 1 R ∧ D.structure_morphism_data (cone_vector N fun j => I * (z j).im) x (y z)
def adjoin_range_T : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) R e, main_structure_unitary_approximation_setup D R → ad D.L ℝ e ^ 3 = 0 → transcendence_setup_transcendence_approximation_main e → ∀ t : ℝ, 0 ≤ t → ∀ x ∈ D.X, ∀ y, D.structure_morphism_data ((I * t) • unit_conjugate e) x y →
  (∀ v, prime_power_vanishing D y (D.pm y *ᵥ D.e2 ((I * t) • unit_conjugate e) *ᵥ v) ≤ R * prime_power_vanishing D x v) ∧ t ^ 2 * prime_power_vanishing D y (unit_conjugate e) ≤ A 1 R
def zero_block_matrix : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (R : ℕ) (e h f y : vec_2 D.n ℝ) (t : ℝ), growth_param_conditions R → choice_admissibility D.L R → y ∈ special_mu_set D.L → principal_element_conditions e h f →
  ‖e‖ ≤ R → ‖h‖ ≤ R → ‖f‖ ≤ R → 0 ≤ t → (∀ v, prime_power_vanishing D y (D.pm y *ᵥ D.e2 ((I * t) • unit_conjugate e) *ᵥ v) ≤ R * ‖v‖ ^ 2) →
    ∀ l w, eigenvector_condition_analytic_diophantine_approximation h l w → prime_power_vanishing D y (unit_conjugate w) * (1 + t) ^ l ≤ iterated_power_tower_bounded_height_finiteness 4 R * ‖w‖ ^ 2
def group_action_analytic_chart_data : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (e h f : vec_2 D.n ℝ), principal_element_conditions e h f → transcendence_setup_transcendence_approximation_main e → ∀ x ∈ D.X, ∃ w₁ w₂, eigenvector_condition_analytic_diophantine_approximation h 1 w₁ ∧ eigenvector_condition_analytic_diophantine_approximation h 2 w₂ ∧
  ∀ u y, eigenvector_condition_analytic_diophantine_approximation h 2 u → D.structure_morphism_data (I • unit_conjugate u) x y → almost_complex_lattice_automorphic.N.coefficient_true_branch D y *ᵥ (h + w₁ + w₂) = -(h + w₁ + w₂)
def rational_basis_decomposition : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) R a (N : Fin a → vec_2 D.n ℚ), growth_param_conditions R → choice_admissibility D.L R → nilpotent_triple_condition R N → (∀ j, transcendence_setup_transcendence_approximation_main (int_to_rat_coe (N j))) →
  ∃ (h f : Fin a → vec_2 D.n ℚ) (P : sq_matrix D.n ℤ) (l : Fin a → Fin D.n → ℤ), neighborhood_structure (A 1 R) (Matrix.of h) ∧ neighborhood_structure (A 1 R) (Matrix.of f) ∧
    P.det ≠ 0 ∧ (∀ i j, |P i j| ≤ A 1 R) ∧ ∀ k, principal_element_conditions (∑ j ∈ Finset.Iic k, N j) (h k) (f k) ∧
      (∀ j ≤ k, eigenvector_condition_analytic_diophantine_approximation (int_to_rat_coe (h k)) 2 (int_to_rat_coe (N j))) ∧ (∀ j, eigenvector_condition_analytic_diophantine_approximation (int_to_rat_coe (h k)) 0 (int_to_rat_coe (h j))) ∧
        ∀ i, eigenvector_condition_analytic_diophantine_approximation (int_to_rat_coe (h k)) (l k i) (int_to_rat_coe (cast_vec_int_to_rat (Pᵀ i))) ∧ ∀ j, 0 < l k i → 0 ≤ l j i
def spectral_data_statement : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) R a (N : Fin a → vec_2 D.n ℚ), main_structure_unitary_approximation_setup D R → nilpotent_triple_condition R N → (∀ j, transcendence_setup_transcendence_approximation_main (int_to_rat_coe (N j))) → ∀ t : Fin a → ℝ,
  (∀ j, 0 ≤ t j) → ∀ x ∈ D.X, ‖x‖ ≤ R → ∀ y, D.structure_morphism_data (cone_vector N fun j => I * t j) x y → point_satisfies_conditions (A 3 R) y
def congruence_entry_bound : Prop := ∀ n R (Q : sq_matrix n ℝ) (U : sq_matrix n ℤ) χ χ', growth_param_conditions R → n ≤ R → U.det ≠ 0 → |U.det| ≤ R → matrix_quadratic_form_bounds.p_adic_condition (1 / R) Q χ →
  matrix_quadratic_form_bounds.p_adic_condition (1 / R) ((matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds U)ᵀ * Q * matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds U) χ' → ∀ i j, |U i j| ≤ A 1 R
def fiberwise_approximation_with_scaling : Prop := def_inductive_property_over_bases fun D M _ _ θ => ∀ R 𝔉 c P, growth_param_conditions R → D.n ≤ R → pure_shimura_bounds_composite_structure R P →
  (∀ y ∈ D.X, ∃ γ ∈ D.tag_of M, 𝔉 (multiplicative_action_instance γ y) ∧ point_satisfies_conditions R (multiplicative_action_instance γ y)) → fast_growing_bounds_algebraic.F.dense_point_existence D θ 𝔉 c → fast_growing_bounds_algebraic.F.dense_point_existence D θ (D.approximable_by_witness P (1 / R)) fun δ e => A 3 R * c δ e
def analytic_fiberwise_bound : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (κ : Type) [Fintype κ] (θ : _ → κ → ℂ) M b a m q (y : V a → vec_2 D.n ℝ) T (g : V a → V m) (ι : κ → Fin m)
  (G : V a → complex_matrix_analytic_diophantine_approximation D.n q) S₀ S₁, growth_param_conditions b → D.n ≤ b → equivariant_projection M y T → AnalyticOnNhd ℂ g (bounded_strip_region a) → (∀ i k, AnalyticOnNhd ℂ (G · i k) (bounded_strip_region a)) →
  (∀ z ∈ bounded_strip_region a, (∃ c : ℂ, c ≠ 0 ∧ ∀ i, θ (y z) i = c * g z (ι i)) ∧ filtration_structure_filtration_weight_decomposition D S₀ S₁ (y z) (G z) ∧ ∀ᶠ w in 𝓝[≠] z, y w ≠ y z) →
  parametrization_conditions (fun z => Sum.elim (g z) fun p : Fin D.n × Fin q => G z p.1 p.2) b →
  fast_growing_bounds_algebraic.F.dense_point_existence D θ (· ∈ y '' bounded_strip_region a) fun δ e => iterated_power_tower_bounded_height_finiteness (D.n ^ 2 + 40) (δ + e + b)
def goal_g : Prop := def_inductive_property_over_bases fun D M _ _ θ => ∀ s (ζ : V s) F b, good_growth_bound ζ F → main_structure_unitary_approximation_setup D b → good_data_structure_padic_valuation_ring D M θ ζ b →
  ∀ P, pure_shimura_bounds_composite_structure b P → fast_growing_bounds_algebraic.F.dense_point_existence D θ (D.approximable_by_witness P (1 / b)) (taylor_determinant D.n (one_le_pow_2 (iterate_99 F) b))
def analytic_torsor_property : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (K : galois_descent_framework.matrix_inverse_data D) M b k r (θ : vec_2 D.n ℝ → V r) (J : Fin (K.N + 1) → Fin r), growth_param_conditions b → choice_admissibility D.L b → bounded_chart_structure D K b →
  0 < k → k ≤ b → r ≤ b → (∀ i, D.symplectic_change_of_basis M k (θ · i)) →
  (∀ j f, D.symplectic_change_of_basis M (k * j) f → ∃ P : MvPolynomial (Fin r) ℂ, P.IsHomogeneous j ∧ ∀ y ∈ D.X, f y = eval (θ y) P) →
  (∀ y ∈ D.X, ‖θ y‖ ≤ nat_poly_bound_growth_bound_predicates b ‖y‖ ∧ 1 ≤ nat_poly_bound_growth_bound_predicates b ‖y‖ * ‖θ y‖) → let W := transfer_structure_congruence.taylor_determinant K.tochart_data_structure fun i x => θ x (J i)
  D.symplectic_change_of_basis M (k * (K.N + 1) + 1) W ∧ ∃ (q : ℕ) (G : _ → complex_matrix_analytic_diophantine_approximation D.n q), ∃ G' S₀ S₁, period_domain_seminorm_axiom_bundle D M (A 1 b) {y ∈ D.X | θ y (J 0) ≠ 0 ∧ W y ≠ 0}
    (fun y => (Fin.cons (θ y (J 0) ^ (k * (K.N + 1) + 1) / W y ^ k) fun i => θ y i / θ y (J 0) : V (r + 1))) G G' S₀ S₁
def rank_preserving_integrality : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) M M' b r r' q O O' (ψ : _ → V r) (ψ' : _ → V r') (G : _ → complex_matrix_analytic_diophantine_approximation D.n q) G' S₀ S₁
  (Q : Fin r → MvPolynomial (Fin r') ℂ), growth_param_conditions b → M ∣ M' → O' ⊆ O → period_domain_seminorm_axiom_bundle D M b O ψ G G' S₀ S₁ → (∀ l, (Q l).totalDegree ≤ b) →
  (∀ y ∈ O', y ∈ D.X ∧ (∀ i, galois_descent_framework.analytic_at_point_galois_descent_framework D (ψ' · i) y) ∧ (∀ l, ψ y l = eval (ψ' y) (Q l)) ∧ ‖ψ y‖ ≤ nat_poly_bound_growth_bound_predicates b (‖y‖ + ‖ψ' y‖)) →
    ∀ b', A 1 b ≤ b' → period_domain_seminorm_axiom_bundle D M' b' O' ψ' G G' S₀ S₁
def eventually_good_tower_exists : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∃ K, ∀ᶠ b in atTop, main_structure_unitary_approximation_setup D b ∧ bounded_chart_structure D K b
def eventually_section_approximation : Prop := def_inductive_property_over_bases fun D M _ _ θ => ∃ (s : ℕ) (ζ : V s), ∀ᶠ b in atTop, good_data_structure_padic_valuation_ring D M θ ζ b
def main_implication_chain_analytic_diophantine_approximation : Prop := goal_g → existence_of_iteration_function → eventually_good_tower_exists → eventually_section_approximation → almost_complex_lattice_automorphic.self_referential_property → almost_complex_lattice_automorphic.def_integral_approximation_bound → divisibility_eventual_property
def main_statement_univ (F : ℕ → ℕ) : Prop := ∀ D R b, bounded_integral_element_bounded_integrality D R → F R ≤ b → main_structure_unitary_approximation_setup D b ∧ ∃ K : galois_descent_framework.matrix_inverse_data D, coordinate_integrality ℂ b K.B ∧ bounded_chart_structure D K b
def root_approximation_property_analytic_diophantine_approximation (F : ℕ → ℕ) : Prop := simplified_uniform_bound fun D C M R => ∃ ζ : ℂ, vanishing_ideal_cone_geometry (F R) ζ ∧ ∀ b, F R ≤ b → good_data_structure_padic_valuation_ring D M (C.θ M) ![ζ] b

end fast_growing_bounds_algebraic.analytic_diophantine_approximation
