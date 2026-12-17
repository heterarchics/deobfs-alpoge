import Proofs.theta_series_quadratic_forms_5
import Proofs.irreducible_component_dimension_2

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation
open Matrix Complex matrix_quadratic_form_bounds NumberField IsDedekindDomain
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n : ℕ}

abbrev vector_field_and_frame_conditions := IntermediateField ℚ ℂ
abbrev Y (g n : ℕ) := triplet_structure g × (fin_g_coproduct g → ℝ) × (Fin n → ℂ)
abbrev local_chart_structure_nonvanishing_interpolation (g M n : ℕ) := (separating_model_data g M × separating_model_data g M) ⊕ (separating_model_data g M × separating_model_data g M) ⊕ Fin n
def theta_series_height_bounds_and_theta_series_approximation (τ : triplet_structure g) (y : fin_g_coproduct g → ℚ) (z : Fin g → ℂ) : ℂ :=
  ∑' l : Fin g → ℤ, let a : Fin g → ℂ := fun j => -(y (.inr j) : ℂ)
    let u : Fin g → ℂ := fun j => l j + a j
    let b : Fin g → ℂ := fun j => (y (.inl j) : ℂ)
    ex (u ⬝ᵥ τ *ᵥ u / 2 + u ⬝ᵥ (b + z) - a ⬝ᵥ b / 2)
def witt_index_inr_inr_inr_inl (M : ℕ) (τ : triplet_structure g) (p : fin_g_coproduct g → ℝ) (c : separating_model_data g M) : ℂ := theta_series_height_bounds_and_theta_series_approximation τ (fun i => ((c i : ℕ) : ℚ) / M) (affine_transform τ p)
def co (M : ℕ) (x : Y g n) : local_chart_structure_nonvanishing_interpolation g M n → ℂ
  | .inl c => rational_theta_series M x.1 c.1 / rational_theta_series M x.1 c.2
  | .inr (.inl c) => witt_index_inr_inr_inr_inl M x.1 x.2.1 c.1 / witt_index_inr_inr_inr_inl M x.1 x.2.1 c.2
  | .inr (.inr j) => ex (x.2.2 j)
def epsilon_M (M : ℕ) : ℂ := ex (1 / (8 * M ^ 2))
abbrev is_product_function (g M n : ℕ) := separating_model_data g M ⊕ separating_model_data g M ⊕ Fin n
def coefficients_in_K_weighted_homogeneous {M : ℕ} (K : vector_field_and_frame_conditions) (F : MvPolynomial (is_product_function g M n) ℂ) : Prop := (∀ m, F.coeff m ∈ K) ∧
  ∃ e : ℕ × ℕ, F.IsWeightedHomogeneous (Sum.elim (fun _ => (1, 0)) (Sum.elim (fun _ => (0, 1)) fun _ => (0, 0))) e
def constrained_solution_set_height_bound_number_field {M : ℕ} (𝒢 : Set (MvPolynomial (is_product_function g M n) ℂ)) : Set (Y g n) := {x | x.1 ∈ symm_implies g ∧ ∀ F ∈ 𝒢,
  MvPolynomial.eval (Sum.elim (rational_theta_series M x.1) (Sum.elim (witt_index_inr_inr_inr_inl M x.1 x.2.1) fun j => ex (x.2.2 j))) F = 0}
def rigid_point (V : Set (Y g n)) (x : Y g n) : Prop := ∀ (v : Fin g → ℂ) (v' : Fin n → ℂ),
  (∀ (t : ℂ) p', affine_transform x.1 p' = affine_transform x.1 x.2.1 + t • v → (x.1, p', x.2.2 + t • v') ∈ V) → v = 0 ∧ v' = 0

structure data_structure_height_bounds_and_theta_series_approximation (g n : ℕ) where
  𝔥 : Lie g
  B : Submodule ℚ (fin_g_coproduct g → ℚ)
  v₀ : fin_g_coproduct g → ℚ
  L : Submodule ℚ (Fin n → ℚ)
  w₀ : Fin n → ℚ
abbrev data_structure_height_bounds_and_theta_series_approximation.real_span_of_B (D : data_structure_height_bounds_and_theta_series_approximation g n) : Submodule ℝ (fin_g_coproduct g → ℝ) := span_rational_set ℝ (D.B : Set (fin_g_coproduct g → ℚ))
abbrev data_structure_height_bounds_and_theta_series_approximation.lie_algebra_height_and_submodule (D : data_structure_height_bounds_and_theta_series_approximation g n) : Submodule ℂ (Fin n → ℂ) := span_rational_set ℂ (D.L : Set (Fin n → ℚ))
def data_structure_height_bounds_and_theta_series_approximation.base_change_data (D : data_structure_height_bounds_and_theta_series_approximation g n) : Prop := anti_commuting_with_J D.𝔥 ∧ ∀ A ∈ D.𝔥, ∀ b ∈ D.B, A *ᵥ b ∈ D.B
def data_structure_height_bounds_and_theta_series_approximation.affine_set (D : data_structure_height_bounds_and_theta_series_approximation g n) : Set (Y g n) := {x | x.1 ∈ h_omega_set D.𝔥 ∧ (x.2.1 - fun i => (D.v₀ i : ℝ)) ∈ D.real_span_of_B ∧
  (x.2.2 - fun j => (D.w₀ j : ℂ)) ∈ D.lie_algebra_height_and_submodule}
def orbit_is_least_element (x : Y g n) : Set (Y g n) := {x' | ∀ D : data_structure_height_bounds_and_theta_series_approximation g n, D.base_change_data → x ∈ D.affine_set → x' ∈ D.affine_set}
def data_structure_height_bounds_and_theta_series_approximation.bound_predicate (D : data_structure_height_bounds_and_theta_series_approximation g n) (N : ℕ) : Prop := valuation_divisibility_property_bounded_integer_matrix_constructions (D.𝔥 : Set (matrix_over g ℚ)) N ∧
  (∃ P : matrix_over g ℤ, Pᵀ * J (Fin g) ℤ = J (Fin g) ℤ * P ∧ (∀ v, omega_is_good P *ᵥ v ∈ D.B) ∧ ∀ v ∈ D.B, omega_is_good P *ᵥ v = (N : ℚ) • v) ∧
  (∀ i, (D.v₀ i).den ∣ N) ∧ (∀ j, (D.w₀ j).den ∣ N) ∧
  ∃ b : Fin n → Fin n → ℤ, (∀ i j, |b i j| ≤ N) ∧ D.L = Submodule.span ℚ (Set.range fun i j => (b i j : ℚ))
def choice_admissibility (x : Y g n) (X : ℝ) : Prop := ∃ (D : data_structure_height_bounds_and_theta_series_approximation g n) (N : ℕ), D.base_change_data ∧ D.affine_set = orbit_is_least_element x ∧ D.bound_predicate N ∧ (N : ℝ) ≤ X
def data_structure_height_bounds_and_theta_series_approximation.approx_pair_polynomial_approximation_bounds_2 (D : data_structure_height_bounds_and_theta_series_approximation g n) (x : Y g n) : Prop := D.base_change_data ∧ compatible_tau_lie D.𝔥 x.1 ∧ (∀ b ∈ D.real_span_of_B, cast_to_complex x.1 *ᵥ b ∈ D.real_span_of_B) ∧
  ∀ A ∈ D.𝔥, toR A *ᵥ (x.2.1 - fun i => (D.v₀ i : ℝ)) ∈ D.real_span_of_B
def data_structure_height_bounds_and_theta_series_approximation.orbit_set_height_bounds_and_theta_series_approximation (D : data_structure_height_bounds_and_theta_series_approximation g n) (x : Y g n) : Set (Y g n) :=
  {x' | x'.1 ∈ shifted_set D.𝔥 x.1 ∧ x'.2.1 - x.2.1 ∈ D.real_span_of_B ∧ x'.2.2 - x.2.2 ∈ D.lie_algebra_height_and_submodule}
def pair_height_add (x x' : Y g n) : Y (g + g) (n + n) :=
  (reindex finSumFinEquiv finSumFinEquiv (fromBlocks x.1 0 0 x'.1),
    Sum.elim (Fin.append (x.2.1 ∘ .inl) (x'.2.1 ∘ .inl)) (Fin.append (x.2.1 ∘ .inr) (x'.2.1 ∘ .inr)),
    Fin.append x.2.2 x'.2.2)
def Lift (M : ℕ) (ξ : local_chart_structure_nonvanishing_interpolation g M n → ℂ) (x : Y g n) : Prop := x.1 ∈ symm_implies g ∧ co M x = ξ
def m_def_7 (M : ℕ) (X : ℝ) (ξ index_map_2 : local_chart_structure_nonvanishing_interpolation g M n → ℂ) : Prop := ∃ x x', Lift M ξ x ∧ Lift M index_map_2 x' ∧
  ∃ (D : data_structure_height_bounds_and_theta_series_approximation (g + g) (n + n)) (N : ℕ), D.base_change_data ∧ D.bound_predicate N ∧ (N : ℝ) ≤ X ∧ pair_height_add x x' ∈ D.affine_set ∧
    ∀ x'', pair_height_add x x'' ∈ D.affine_set → x'' ∈ orbit_is_least_element x'
def has_nontrivial_orbit (M : ℕ) (𝒩 : Set (data_structure_height_bounds_and_theta_series_approximation g n)) (ξ : local_chart_structure_nonvanishing_interpolation g M n → ℂ) : Prop := ∃ x, Lift M ξ x ∧ ∃ D ∈ 𝒩, D.approx_pair_polynomial_approximation_bounds_2 x ∧
  D.orbit_set_height_bounds_and_theta_series_approximation x ⊆ orbit_is_least_element x ∧ ∃ x' ∈ D.orbit_set_height_bounds_and_theta_series_approximation x, x' ≠ x

section
variable {κ : Type} [Fintype κ]
def compatible_data (K : vector_field_and_frame_conditions) (ξ : κ → ℂ) : Set (κ → ℂ) := {index_map_2 | ∃ σ : ℂ ≃+* ℂ, (∀ a ∈ K, σ a = a) ∧ index_map_2 = fun i => σ (ξ i)}
def ht {k : vector_field_and_frame_conditions} [NumberField k] (y : κ → k) : ℝ := (∑ i, Height.logHeight₁ (y i)) / Module.finrank ℚ k
def normalized_log_discriminant_height_bounds_and_theta_series_approximation (k : vector_field_and_frame_conditions) [NumberField k] : ℝ := Real.log |(discr k : ℝ)| / Module.finrank ℚ k
def valuation_ring_contraction (O : ValuationSubring ℂ) (σ : ℂ ≃+* ℂ) : Prop :=
  ∀ a, IsAlgebraic ℚ a → a ∈ O → O.valuation (σ a - a) < 1
def p_adic_condition (k : vector_field_and_frame_conditions) [NumberField k] (P : ValuationSubring ℂ → Prop) (t : ℝ) : Prop :=
  ∀ S : Finset (HeightOneSpectrum (𝓞 k)), (∀ v ∈ S, ∃ O, P O ∧ ∀ a : 𝓞 k, O.valuation ((a : k) : ℂ) < 1 ↔ a ∈ v.asIdeal) →
    ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) ≤ t * Module.finrank ℚ k
def inner_derivation_mod (ξ index_map_2 : κ → ℂ) (O : ValuationSubring ℂ) : Prop := ∃ σ, valuation_ring_contraction O σ ∧ index_map_2 = fun i => σ (ξ i)
end
def diophantine_triple_conditions {M : ℕ} (ξ : local_chart_structure_nonvanishing_interpolation g M n → ℂ) (O : ValuationSubring ℂ) : Prop := ∃ j, O.valuation (ξ (.inr (.inr j))) ≠ 1

def main_counting_statement : Prop := ∀ g n, chain_threshold_structure fun M => ∀ (K : vector_field_and_frame_conditions) [NumberField K] (𝒢 : Set (MvPolynomial (is_product_function g M n) ℂ)) (C : ℝ → ℝ),
  (∀ F ∈ 𝒢, coefficients_in_K_weighted_homogeneous K F) → ∃ (c κ : ℕ) (𝒩 : Set (data_structure_height_bounds_and_theta_series_approximation g n)), 𝒩.Finite ∧ ∀ x ∈ constrained_solution_set_height_bound_number_field 𝒢, ∀ (k : vector_field_and_frame_conditions) [NumberField k],
    (∀ i, co M x i ∈ k) → rigid_point (constrained_solution_set_height_bound_number_field 𝒢) x →
    (∀ ε X : ℝ, 0 < ε → 1 ≤ X → ({index_map_2 ∈ compatible_data K (co M x) | m_def_7 M X (co M x) index_map_2}.ncard : ℝ) ≤ C ε * X ^ ε) →
      choice_admissibility x (c * (Module.finrank ℚ k : ℝ) ^ κ) ∨ ∃ index_map_2 ∈ compatible_data K (co M x), has_nontrivial_orbit M 𝒩 index_map_2

def extension_existence_property : Prop := ∀ (K : vector_field_and_frame_conditions) [NumberField K], ∃ c : ℝ, ∀ (κ : Type) [Fintype κ] (ξ : κ → ℂ) (k : vector_field_and_frame_conditions) [NumberField k]
  (T : Finset (κ → ℂ)) (lam : (κ → ℂ) → ℝ), k = K ⊔ IntermediateField.adjoin ℚ (Set.range ξ) → ↑T = compatible_data K ξ \ {ξ} →
  (∀ index_map_2 ∈ T, ∀ (k' : vector_field_and_frame_conditions) [NumberField k'], k ≤ k' → (∀ i, index_map_2 i ∈ k') → p_adic_condition k' (inner_derivation_mod ξ index_map_2) (lam index_map_2)) →
    normalized_log_discriminant_height_bounds_and_theta_series_approximation k ≤ c * (Module.finrank ℚ k : ℝ) ^ 2 + ∑ index_map_2 ∈ T, lam index_map_2
def ultrametric_germ_davenport : Prop := ∀ g n, chain_threshold_structure fun M => ∀ (K : vector_field_and_frame_conditions) [NumberField K] (𝒢 : Set (MvPolynomial (is_product_function g M n) ℂ)),
  (∀ F ∈ 𝒢, coefficients_in_K_weighted_homogeneous K F) → ∃ C : ℝ, ∀ x ∈ constrained_solution_set_height_bound_number_field 𝒢, ∀ (k : vector_field_and_frame_conditions) [NumberField k] (y : local_chart_structure_nonvanishing_interpolation g M n → k) (t : ℝ), K ≤ k → epsilon_M M ∈ k →
    (∀ i, (y i : ℂ) = co M x i) → rigid_point (constrained_solution_set_height_bound_number_field 𝒢) x → p_adic_condition k (diophantine_triple_conditions (co M x)) t → ht y ≤ C * (normalized_log_discriminant_height_bounds_and_theta_series_approximation k + t + Module.finrank ℚ k)
def dichotomy_valuation_or_exceptional : Prop := ∀ g n, chain_threshold_structure fun M => ∃ c : ℕ, ∀ A : ℝ, 2 ≤ A → ∃ 𝒩 : Set (data_structure_height_bounds_and_theta_series_approximation g n), 𝒩.Finite ∧
  ∀ (x : Y g n) (index_map_2 : local_chart_structure_nonvanishing_interpolation g M n → ℂ) (k : vector_field_and_frame_conditions) [NumberField k] (y : local_chart_structure_nonvanishing_interpolation g M n → k), x.1 ∈ symm_implies g → epsilon_M M ∈ k →
    (∀ i, (y i : ℂ) = co M x i) → (∀ i, index_map_2 i ∈ k) →
    p_adic_condition k (fun O => inner_derivation_mod (co M x) index_map_2 O ∧ (index_map_2 ≠ co M x ∨ diophantine_triple_conditions index_map_2 O)) (ht y / A + A ^ c) ∨
      has_nontrivial_orbit M 𝒩 index_map_2 ∧ m_def_7 M (A ^ c) (co M x) index_map_2
def lie_algebra_height_and_submodule : Prop := ∀ g n, chain_threshold_structure fun M => ∃ c : ℕ, ∀ (x : Y g n) (k : vector_field_and_frame_conditions) [NumberField k] (y : local_chart_structure_nonvanishing_interpolation g M n → k),
  x.1 ∈ symm_implies g → (∀ i, (y i : ℂ) = co M x i) → choice_admissibility x ((Module.finrank ℚ k + ht y + 2) ^ c)
def main_conclusion_automorphic_transfer_framework : Prop := extension_existence_property → ultrametric_germ_davenport → dichotomy_valuation_or_exceptional → lie_algebra_height_and_submodule → main_counting_statement

def ratio_height_bound_height_bounds_and_theta_series_approximation : Prop := ∀ g, chain_threshold_structure fun M => ∃ C : ℝ, ∀ τ ∈ symm_implies g, ∀ (k : vector_field_and_frame_conditions) [NumberField k] (y : separating_model_data g M × separating_model_data g M → k),
  epsilon_M M ∈ k → (∀ c, (y c : ℂ) = rational_theta_series M τ c.1 / rational_theta_series M τ c.2) → ht y ≤ C * (normalized_log_discriminant_height_bounds_and_theta_series_approximation k + Module.finrank ℚ k)
def compatibility_condition_sigma (σ : ℂ ≃+* ℂ) (τ τ' : triplet_structure g) (u : ℕ → matrix_over g ℤ) (p p' : fin_g_coproduct g → ℝ) (c : ℕ → fin_g_coproduct g → ℤ) : Prop :=
  (∀ (N N' : ℕ) i, 0 < N' → N ∣ N' → (N : ℤ) ∣ c N i - c N' i) ∧ ∀ (N N' : ℕ) (j : ℤ), 0 < N' → 2 * N ^ 2 ∣ N' → ∃ s : ℂ, s ≠ 0 ∧ ∀ a : fin_g_coproduct g → ℤ,
    σ (theta_series_height_bounds_and_theta_series_approximation τ (fun i => (a i : ℚ) / N) (affine_transform τ fun i => j * p i / N)) =
      s * theta_series_height_bounds_and_theta_series_approximation τ' (fun i => ((u N' *ᵥ a) i : ℚ) / N) (affine_transform τ' fun i => j * (p' i + c N' i) / N)
def compatibility_closure_properties : Prop := ∀ g σ (τ τ' : triplet_structure g) u, is_Galois_equivariant_pair σ τ τ' u → (∀ p, ∃ p' c, compatibility_condition_sigma σ τ τ' u p p' c) ∧
  (∀ p p' c q q' e, compatibility_condition_sigma σ τ τ' u p p' c → compatibility_condition_sigma σ τ τ' u q q' e → compatibility_condition_sigma σ τ τ' u (p + q) (p' + q') (c + e)) ∧
  ∀ (φ φ' : matrix_over g ℤ) p p' c, cast_to_complex τ * toR (omega_is_good φ) = toR (omega_is_good φ) * cast_to_complex τ → canonical_submodule_pair u u (omega_is_good φ) (omega_is_good φ') →
    compatibility_condition_sigma σ τ τ' u p p' c → compatibility_condition_sigma σ τ τ' u (toR (omega_is_good φ) *ᵥ p) (toR (omega_is_good φ') *ᵥ p') fun N => φ' *ᵥ c N
def ratio_membership_in_field (M : ℕ) (k : vector_field_and_frame_conditions) (τ : triplet_structure g) (p : fin_g_coproduct g → ℝ) : Prop := ∀ c c', witt_index_inr_inr_inr_inl M τ p c / witt_index_inr_inr_inr_inl M τ p c' ∈ k
def gaussian_lipschitz_bound : Prop := ∀ g, chain_threshold_structure fun M => ∃ c : ℕ, ∀ τ ∈ symm_implies g, ∀ (k : vector_field_and_frame_conditions) [NumberField k] (y : separating_model_data g M × separating_model_data g M → k),
  epsilon_M M ∈ k → (∀ c, (y c : ℂ) = rational_theta_series M τ c.1 / rational_theta_series M τ c.2) → ∃ (G : AddSubgroup (fin_g_coproduct g → ℝ)) (q : (fin_g_coproduct g → ℝ) → ℝ),
    (∀ p, ratio_membership_in_field M k τ p → p ∈ G) ∧ (∀ p ∈ G, 0 ≤ q p ∧ ∀ p' ∈ G, q (p + p') + q (p - p') = 2 * q p + 2 * q p') ∧
    (∀ p (z : separating_model_data g M × separating_model_data g M → k), (∀ c, (z c : ℂ) = witt_index_inr_inr_inr_inl M τ p c.1 / witt_index_inr_inr_inr_inl M τ p c.2) → q p ≤ ht z + c * (ht y + 1)) ∧
    (∀ φ : matrix_over g ℤ, cast_to_complex τ * toR (omega_is_good φ) = toR (omega_is_good φ) * cast_to_complex τ → ∀ p ∈ G, toR (omega_is_good φ) *ᵥ p ∈ G ∧
      q (toR (omega_is_good φ) *ᵥ p) ≤ -((φ * J (Fin g) ℤ * φᵀ * J (Fin g) ℤ).trace : ℝ) * q p) ∧
    ∀ p ∈ G, q p * (Module.finrank ℚ k + ht y + 2) ^ c < 1 → ∃ (e : ℕ) (l : fin_g_coproduct g → ℤ), 0 < e ∧
      (e : ℝ) ≤ (Module.finrank ℚ k + ht y + 2) ^ c ∧ (e : ℝ) • p = fun i => (l i : ℝ)

end theta_series_lie_algebra.height_bounds_and_theta_series_approximation
