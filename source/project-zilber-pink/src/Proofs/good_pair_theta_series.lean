import Proofs.bounded_real_approximation
import Proofs.diophantine_bounded_span
import Proofs.schinzel_bundle_existence
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra
open Matrix Complex matrix_quadratic_form_bounds Filter Topology Metric
open approximation_growth_bounds (E growth_param_conditions)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

structure symplectic_change_of_basis (G R : ℕ) : Prop where
  tower_one_lower_bound : growth_param_conditions R
  lin : 2 * G + 1 ≤ R
  sq : (G + G) * (G + G) ≤ R
theorem symplectic_change_of_basis.up {G R : ℕ} (h : symplectic_change_of_basis G R) (k : ℕ) : symplectic_change_of_basis G (E k R) := ⟨h.tower_one_lower_bound.E k, approximation_growth_bounds.le_R_implies_le_E k h.lin, approximation_growth_bounds.le_R_implies_le_E k h.sq⟩
theorem symplectic_change_of_basis.mono {G G' R : ℕ} (h : symplectic_change_of_basis G R) (e : G' ≤ G) : symplectic_change_of_basis G' R :=
  ⟨h.tower_one_lower_bound, by have := h.lin; omega, le_trans (by gcongr) h.sq⟩
theorem symplectic_change_of_basis.b_matrix_equality_from_gamma {g r R : ℕ} (h : symplectic_change_of_basis (g + r) R) : g ≤ R := by have := h.lin; omega
theorem symplectic_change_of_basis.r {g r R : ℕ} (h : symplectic_change_of_basis (g + r) R) : r ≤ R := by have := h.lin; omega
theorem symplectic_change_of_basis.s {G R : ℕ} (h : symplectic_change_of_basis G R) : G ≤ R := by have := h.lin; omega
theorem symplectic_change_of_basis.c {G R a b : ℕ} (h : symplectic_change_of_basis G R) (ha : a ≤ G + G) (hb : b ≤ G + G) : a * b ≤ R := (Nat.mul_le_mul ha hb).trans h.sq
theorem unitary_embedding {a b c R : ℕ} (h : c ≤ E a (E b R)) : c ≤ E (a + b) R := approximation_growth_bounds.E_add_cancel a b R ▸ h

def diophantine_approximation_property_theta_series_lie_algebra : Prop := ∀ g R₀ : ℕ, growth_param_conditions R₀ → g ≤ R₀ → ∃ c : ℝ, c⁻¹ ≤ E 1 R₀ ∧ 0 < c ∧
  ∀ τ ∈ symm_implies g, ∃ γ : multiplicative_submultiplicative g, hermite_reduction_conditions c (multiplicative_action_instance γ.1 τ)
def integer_linear_system_solution_bound : Prop := ∀ (κ : Type) [Fintype κ], ∀ R₀ : ℕ, growth_param_conditions R₀ → Fintype.card κ ≤ R₀ → ∃ e : ℕ, e ≤ E 10 R₀ ∧
  ∀ (ι : Type) (N : ℕ) (A : ι → κ → ℤ) (b : ι → ℤ),
  (∀ i, |b i| ≤ N ∧ ∀ k, |A i k| ≤ N) →
  (∀ x : κ → ℚ, (∀ i, ∑ k, (A i k : ℚ) * x k = 0) → x ∈ Submodule.span ℚ
    {y | ∃ z : κ → ℤ, (∀ k, |z k| ≤ (N + 2) ^ e) ∧ (∀ i, ∑ k, A i k * z k = 0) ∧ y = fun k => (z k : ℚ)}) ∧
  ((∃ x : κ → ℝ, ∀ i, ∑ k, (A i k : ℝ) * x k = b i) → ∃ (q : ℕ) (z : κ → ℤ), 0 < q ∧ q ≤ (N + 2) ^ e ∧
    (∀ k, |z k| ≤ (N + 2) ^ e) ∧ ∀ i, ∑ k, A i k * z k = q * b i)
def Lie_algebra_approximation_property : Prop := ∀ g r (c : ℝ), 0 < c → ∀ R₀ : ℕ, growth_param_conditions R₀ → g ≤ R₀ → r ≤ R₀ → c⁻¹ ≤ R₀ → ∃ e : ℕ, e ≤ E 25 R₀ ∧
  ∀ (𝔩 : Lie (g + r)) T N, bounded_element_condition c T → compatible_tau_lie 𝔩 T → spectral_gap_data 𝔩 N →
  ∃ (q : ℕ) (v₀ : is_product_function g r ℤ) (s₀ : neighborhood_structure r ℤ) (coset_elem : Lie (g + r)), 0 < q ∧ q ≤ (N + 2) ^ e ∧ s₀.IsSymm ∧
    (∀ i j, |v₀ i j| ≤ (N + 2) ^ e) ∧ (∀ i j, |s₀ i j| ≤ (N + 2) ^ e) ∧
    compatible_data (six_zero_instance 1 ((q : ℚ)⁻¹ • v₀.map Int.cast) ((q : ℚ)⁻¹ • s₀.map Int.cast)) coset_elem 𝔩 ∧ central_element g r ∈ coset_elem.normalizer ∧
    (good_sequence_properties 𝔩 T → central_element g r ∈ coset_elem) ∧ bounded_rational_submodule (zeta_eval_pair coset_elem).toSubmodule ((N + 2) ^ e) ∧ bounded_rational_submodule (poly_q_is coset_elem) ((N + 2) ^ e) ∧
    bounded_rational_submodule (p_ne_two_jet_integral_uniqueness coset_elem) ((N + 2) ^ e)
namespace height_bounds_and_theta_series_approximation
section
open matrix_quadratic_form_bounds.number_theoretic_transfer
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (topologically_generates upper_triangle_function sym restrict_upper transcendence_flatness_framework extend_action upper_to_real_block coord_is_special conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds full_point fiber_action_on_point good_set_conditions bounded_coefficient_condition_bounded_growth_radical)
def analytic_function_growth_bound_height_bounds_and_theta_series_approximation : Prop := ∀ R₀ : ℕ, growth_param_conditions R₀ → ∃ c : ℕ, c ≤ E 3 R₀ ∧
  ∀ (G G' : ℕ) (d e : Type) [Fintype d] [Fintype e] (X : ℝ) (h : MvPolynomial (Option d) ℤ)
  (S : Set (full_point G (Option d) e)) (Γ : Subgroup (multiplicative_submultiplicative G)) (f : upper_triangle_function G → upper_triangle_function G') (π : Γ →* multiplicative_submultiplicative G'), 2 ≤ X → size_bound_class X h →
  MvPolynomial.X none ∣ h → good_set_conditions (int_to_complex_polynomial h) S Γ → IsConnected S → finite_covering_number X S Γ → analytic_equivariance_structure S Γ f π (Real.exp (X ^ c)) →
  ∃ s y n β affine_transform T, ∃ (A : Set Γ) (b o : Option d → ℂ) (σ : ℂ → approximation_structure_probabilistic_independence_bounds G e) (a : bounded_by_iterated G') (k : ℕ),
    schinzel_bundle_structure (int_to_complex_polynomial h) S Γ X s y n β affine_transform T ∧ (∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, ‖zero_t s y u‖ ≤ Real.exp (X ^ c)) ∧ X ≤ X ^ c ∧
    a.integral_at_top ∧ a.c = 0 ∧ Real.exp (-X ^ c) ≤ a.R ∧ (∀ t, a.β t = f (σ t).1) ∧
    (∀ t ∈ ball (0 : ℂ) a.R, (b + t • o, σ t) ∈ S ∧ ‖b + t • o‖ ≤ Real.exp (X ^ c)) ∧
    (∀ m Q : ℕ, 0 < Q → m ≤ Q → bounded_rational_point (X ^ c + Real.log Q) (b + ((m : ℂ) / Q) • o)) ∧
    Submonoid.closure A = ⊤ ∧ (k : ℝ) ≤ X ^ c ∧ (∀ γ ∈ A, relation_path_of_length weight_split_data k a (a.map (extend_action (π γ)))) ∧
    ∀ i (G'' : ℕ) (F : upper_triangle_function G' → upper_triangle_function G''), AnalyticOnNhd ℂ F (transcendence_flatness_framework G') → Set.MapsTo F (transcendence_flatness_framework G') (transcendence_flatness_framework G'') →
      Eqv (Real.exp (X ^ c)) (sym (F (a.β 0))) (sym (F (f (β i I).1)))
end
namespace growth_bound_def
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function sym transcendence_flatness_framework extend_action upper_to_real_block coord_is_special conjugate_by_gamma_group_action_analytic_solution)
open matrix_quadratic_form_bounds.number_theoretic_transfer (shift_le_out bounded_by_iterated relation_path_of_length weight_split_data compatible_family_truncated_gauge_approximation sub_module_closure_inductive Eqv conjugated_representation)
def Lie_element_height_bound : Prop := ∀ g r, ∀ R₀ : ℕ, symplectic_change_of_basis (g + r) R₀ → ∃ c : ℕ, c ≤ E 1 R₀ ∧
  ∀ (lam : ℝ), ∀ w ∈ transcendence_flatness_framework (g + r), shift_indicator_def lam w ∈ extended_siegel_domain g r ∧
  (∀ γ : multiplicative_submultiplicative (g + r), fixes_low_vectors γ → shift_indicator_def lam (extend_action γ w) = multiplicative_action_instance γ.1 (shift_indicator_def lam w)) ∧
  ∀ B : ℝ, 2 ≤ B → |lam| ≤ B → shift_le_out B (upper_to_real_block w) → shift_le_out (B ^ c) (shift_indicator_def lam w) ∧ general_block_matrix (B ^ c) (shift_indicator_def lam w)
def group_element_height_bound : Prop := ∀ g r (c : ℝ), 0 < c → ∀ R₀ : ℕ, symplectic_change_of_basis (g + r) R₀ → c⁻¹ ≤ R₀ → ∃ e : ℕ, e ≤ E 4 R₀ ∧
  ∀ T ∈ extended_siegel_domain g r, ∀ (γ : multiplicative_submultiplicative (g + r)) (B : ℝ), 2 ≤ B → general_block_matrix B T → fixes_low_vectors γ →
  bounded_element_condition c (multiplicative_action_instance γ.1 T) → shift_le_out (B ^ e) γ.1 ∧ shift_le_out (B ^ e) γ⁻¹.1
def Lie_submodule_finiteness_bound : Prop := ∀ g r, ∀ R₀ : ℕ, symplectic_change_of_basis (g + r) R₀ → ∃ e : ℕ, e ≤ E 1 R₀ ∧
  (∀ N q v₀ s₀ 𝔥 B L (𝔮 : Lie (g + r)), orthogonal_idempotent_decomposition_spectral_decomposition_core N q v₀ s₀ 𝔥 B L 𝔮 →
    bounded_rational_submodule 𝔮.toSubmodule ((N + 2) ^ e)) ∧ ∀ (N : ℕ) (γ : multiplicative_submultiplicative (g + r)) (𝔮 h_lie_subalgebra : Lie (g + r)), shift_le_out N γ.1 → shift_le_out N γ⁻¹.1 →
    matrix_quadratic_form_bounds.compatible_data (omega_is_good γ.1) 𝔮 h_lie_subalgebra → bounded_rational_submodule h_lie_subalgebra.toSubmodule N → bounded_rational_submodule 𝔮.toSubmodule ((N + 2) ^ e)
def analytic_continuation_at_level_six : Prop := ∀ (m n : Type) [Fintype m] [Fintype n], ∀ R₀ : ℕ, growth_param_conditions R₀ → Fintype.card m * Fintype.card n ≤ R₀ → ∃ e : ℕ, e ≤ E 11 R₀ ∧
  ∀ N : ℕ,
  (∃ 𝒰 : Finset (Submodule ℚ (Matrix m n ℚ)), 𝒰.card ≤ (N + 2) ^ e ∧ ∀ U, bounded_rational_submodule U N → U ∈ 𝒰) ∧
  ∀ (U : Submodule ℚ (Matrix m n ℚ)) x, bounded_rational_submodule U N → x ∉ U → ∃ l : Matrix m n ℤ, shift_le_out ((N + 2) ^ e) l ∧ probability_x l x ≠ 0 ∧
    ∀ y ∈ U, probability_x l y = 0
def matrix_bound_condition : Prop := ∀ g r, ∀ R₀ : ℕ, symplectic_change_of_basis (g + r) R₀ → ∃ e : ℕ, e ≤ E 2 R₀ ∧
  ∀ (𝔥 : Lie g) (B : Submodule ℚ (theta_series_lie_algebra.is_product_function g r ℚ)) τ (X : ℝ), 2 ≤ X → matrix_quadratic_form_bounds.good_sequence_properties 𝔥 τ →
  shift_le_out X (cast_to_complex τ) → (∀ A ∈ 𝔥, ∀ v ∈ B, A * v ∈ B) → ∃ P : Fin r → Fin r → matrix_over g ℚ, (∀ x, cauchy_approximation P x ∈ B) ∧ (∀ x ∈ B, cauchy_approximation P x = x) ∧
    ∀ j k, shift_le_out (X ^ e) (P j k) ∧ ∀ A ∈ 𝔥, A * P j k = P j k * A
def group_action_T_set_property : Prop := ∀ g r, ∀ R₀ : ℕ, symplectic_change_of_basis (g + r) R₀ → ∃ c : ℕ, c ≤ E 14 R₀ ∧
  ∀ (Γ : Type) [Group Γ] (ρ : Γ →* multiplicative_submultiplicative (g + r)) (π : Γ →* multiplicative_submultiplicative g) (𝒯 : Set (Bool → triplet_structure g))
  (A : Set Γ) (B ε : ℝ) (N : ℕ) (𝔥 : Lie g) 𝔮 T₀, compatible_family_truncated_gauge_approximation (fun _ => π) 𝒯 → Submonoid.closure A = ⊤ → 2 ≤ B → (N : ℝ) ≤ B →
  matrix_quadratic_form_bounds.number_theoretic_transfer.approx_condition_A π A B → bounded_rational_submodule 𝔥.toSubmodule N → (∀ T, theta_series_lie_algebra.good_sequence_properties 𝔮 T → matrix_quadratic_form_bounds.good_sequence_properties 𝔥 (delta_i T)) → theta_series_lie_algebra.good_sequence_properties 𝔮 T₀ → (fun _ => delta_i T₀) ∈ 𝒯 →
  galois_sum_bound_prop B T₀ → (∀ γ, delta_i (multiplicative_action_instance (ρ γ).1 T₀) = multiplicative_action_instance (π γ).1 (delta_i T₀)) → (∀ γ, sub_module_closure_inductive A c γ → divisibility_at_point 𝔮 B ε (multiplicative_action_instance (ρ γ).1 T₀)) → 0 ≤ ε →
  ε * B ^ c ≤ 1 → ∀ τ ∈ 𝒯, matrix_quadratic_form_bounds.good_sequence_properties 𝔥 (τ false)
def submodule_character_bound : Prop := ∀ g r, ∀ R₀ : ℕ, symplectic_change_of_basis (g + r) R₀ → ∃ c : ℕ, c ≤ E 12 R₀ ∧
  ∀ (B ε : ℝ) (N q : ℕ) v₀ s₀ 𝔥 U L (𝔮 : Lie (g + r)) T₀ (γ : multiplicative_submultiplicative (g + r)), 2 ≤ B → (N : ℝ) ≤ B →
  orthogonal_idempotent_decomposition_spectral_decomposition_core N q v₀ s₀ 𝔥 U L 𝔮 → theta_series_lie_algebra.good_sequence_properties 𝔮 T₀ → fixes_low_vectors γ → divisibility_at_point 𝔮 B ε (multiplicative_action_instance γ.1 T₀) → matrix_quadratic_form_bounds.good_sequence_properties 𝔥 (delta_i (multiplicative_action_instance γ.1 T₀)) →
  (∀ x : matrix_over g ℚ, (∀ A ∈ 𝔥, A * x = x * A) → omega_is_good (submatrix_top_left_sum_type γ.1) * x = x * omega_is_good (submatrix_top_left_sum_type γ.1)) → 0 ≤ ε → ε * B ^ c ≤ 1 →
    theta_series_lie_algebra.good_sequence_properties 𝔮 (multiplicative_action_instance γ.1 T₀)
def analytic_Lie_finite_set_bound : Prop := ∀ g r c₀, ∀ R₀ : ℕ, symplectic_change_of_basis (g + r) R₀ → c₀ ≤ R₀ → ∃ c : ℕ, c ≤ E 29 R₀ ∧
  ∀ (Γ : Type) [Group Γ] (ρ : Γ →* multiplicative_submultiplicative (g + r)) π 𝒯 A a (lam Y Z : ℝ) (δ : multiplicative_submultiplicative (g + r)),
  main_hypotheses_diophantine_bounded_span c₀ ρ π 𝒯 A a lam Y → fixes_low_vectors δ → shift_le_out (Real.exp Y) (upper_to_real_block (extend_action δ (a.β 0))) → Y ≤ Z → ∃ (𝔮 : Lie (g + r)) (P : Finset ℂ),
    Real.exp Z ≤ P.card ∧ ∀ t ∈ P, t ∈ closedBall a.c (a.R / 18) ∧ shift_indicator_def lam (a.β t) ∈ 𝒯 ∧
      lie_subalgebra_construction ⊥ (multiplicative_action_instance δ.1 (shift_indicator_def lam (a.β t))) = 𝔮 ∧ ∃ (N N' : ℕ) (γ : multiplicative_submultiplicative (g + r)), (N : ℝ) ≤ Z ^ c ∧ (N' : ℝ) ≤ Real.exp (Z ^ c) ∧
        spectral_gap_data (lie_subalgebra_construction ⊥ (shift_indicator_def lam (a.β t))) N ∧ bounded_rational_submodule 𝔮.toSubmodule N' ∧ fixes_low_vectors γ ∧ shift_le_out N' γ.1 ∧ shift_le_out N' γ⁻¹.1 ∧
        ∃ q v₀ s₀ 𝔥 U L, orthogonal_idempotent_decomposition_spectral_decomposition_core N' q v₀ s₀ 𝔥 U L (lie_subalgebra_construction ⊥ (multiplicative_action_instance γ.1 (multiplicative_action_instance δ.1 (shift_indicator_def lam (a.β t)))))
def analytic_Lie_element_existence : Prop := ∀ g r c₀, ∀ R₀ : ℕ, symplectic_change_of_basis (g + r) R₀ → c₀ ≤ R₀ → ∃ c : ℕ, c ≤ E 30 R₀ ∧
  ∀ (Γ : Type) [Group Γ] (ρ : Γ →* multiplicative_submultiplicative (g + r)) π 𝒯 A a (lam Y : ℝ) (δ : multiplicative_submultiplicative (g + r)),
  main_hypotheses_diophantine_bounded_span c₀ ρ π 𝒯 A a lam Y → fixes_low_vectors δ → shift_le_out (Real.exp Y) (upper_to_real_block (extend_action δ (a.β 0))) → ∃ T ∈ 𝒯, ∃ N N' : ℕ, (N : ℝ) ≤ Y ^ c ∧
    (N' : ℝ) ≤ Real.exp (Y ^ c) ∧ spectral_gap_data (lie_subalgebra_construction ⊥ T) N ∧ bounded_rational_submodule (lie_subalgebra_construction ⊥ (multiplicative_action_instance δ.1 T)).toSubmodule N' ∧ ∀ P ∈ 𝒯, theta_series_lie_algebra.good_sequence_properties (lie_subalgebra_construction ⊥ T) P
end growth_bound_def
end height_bounds_and_theta_series_approximation
end theta_series_lie_algebra
