import Proofs.adic_lattice_automorphic
import Proofs.transfer_structure_congruence

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.spectral_decomposition_core
open Matrix

section
variable {n : ℕ} (L : structure_alt_jac n) {K : Type} [Field K]
def fixed_weight_structure (g : sq_matrix n K) : Prop := IsUnit g ∧ ∀ x, g * ad L K x = ad L K (g *ᵥ x) * g
def is_derivation_subring_filter_adjoin (d : sq_matrix n K) : Prop := ∀ x, d * ad L K x - ad L K x * d = ad L K (d *ᵥ x)
structure orthogonal_idempotent_decomposition_spectral_decomposition_core (T : Finset ℤ) (P : ℤ → sq_matrix n K) : Prop where
  sum : ∑ k ∈ T, P k = 1
  off : ∀ k ∉ T, P k = 0
  weight_equiv_negation : ∀ k l, k ≠ l → P k * P l = 0
  commutator_x : ∀ k l m x, m ≠ k + l → P m * ad L K (P k *ᵥ x) * P l = 0
def step_function_structure_entropy_decomposition_determinant (P : ℤ → sq_matrix n K) (g : sq_matrix n K) : Prop := ∀ k l, l < k → P l * g * P k = 0
def transcendence_setup_transcendence_approximation_main (P : ℤ → sq_matrix n K) (U : nat_le_mul_class n) : Prop := ∀ a ∈ U, ∀ k < 0, (P k *ᵥ fun i => (a i : K)) = 0
def spectral_torsion_free (g : sq_matrix n ℂ) : Prop := ∀ z ∈ Subgroup.closure {u : ℂˣ | g.charpoly.IsRoot u}, IsOfFinOrder z → z = 1
variable (ℓ : ℕ) [Fact ℓ.Prime]
def p_adic_valuation_bound_spectral_decomposition_core {m : ℕ} (c : ℤ) (g : Matrix (Fin m) (Fin n) ℚ_[ℓ]) : Prop := ∀ i k, ‖g i k‖ ≤ (ℓ : ℝ) ^ (-c)
def embedding_data_automorphic_transfer_framework (j : ℚ_[ℓ] →+* ℂ) : Prop := ∀ z : ℂ, ∃ p : Polynomial ℚ_[ℓ], p ≠ 0 ∧ p.eval₂ j z = 0
end
def property_holds_on_set (P : ∀ (D : data_bundle_almost_complex_lattice_automorphic) (_ : D.galois_descent_data_approximation_admissibility) (ℓ : ℕ) [Fact ℓ.Prime], vec_2 D.n ℝ → Prop) (S : zeta_measure_structure) : Prop :=
  ∀ (D : data_bundle_almost_complex_lattice_automorphic) (ℓ : ℕ) [Fact ℓ.Prime], ∀ y ∈ D.X, P D (S.C D) ℓ y

def extension_rank_statement : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ j, embedding_data_automorphic_transfer_framework ℓ j
def unit_congruence_implies_property : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (j : ℚ_[ℓ] →+* ℂ) n (g : sq_matrix n ℚ_[ℓ]), p_adic_valuation_bound_spectral_decomposition_core ℓ 2 (g - 1) → spectral_torsion_free (g.map j)
def homomorphism_with_transfer : Prop := ∀ n (L : structure_alt_jac n) (g : sq_matrix n ℂ), fixed_weight_structure L g → spectral_torsion_free g → ∃ 𝔥 : Set (sq_matrix n ℂ),
  (∀ x ∈ 𝔥, is_derivation_subring_filter_adjoin L x ∧ ∀ v, g *ᵥ v = v → x *ᵥ v = 0) ∧ ∀ W, filter_structure_shift_lift_convexity 𝔥 W ↔ filter_structure_shift_lift_convexity {g} W
def power_series_order_bound : Prop := ∀ n (L : structure_alt_jac n) (p : sq_matrix n ℂ), is_derivation_subring_filter_adjoin L p → ⨆ t : ℝ, Module.End.eigenspace p.mulVecLin t = ⊤ →
  ∃ (T : Finset ℤ) (P : ℤ → sq_matrix n ℂ) (t : ℤ → ℝ), orthogonal_idempotent_decomposition_spectral_decomposition_core L T P ∧ StrictMonoOn t (insert 0 T) ∧ t 0 = 0 ∧ ∀ k, p * P k = (t k : ℂ) • P k
def finite_class_number_property : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∀ y ∈ D.X, ∀ 𝔥 : Set (sq_matrix D.n ℂ), (∀ x ∈ 𝔥, is_derivation_subring_filter_adjoin D.L x ∧ ∀ c ∈ cons_bit (D.exists_commute (D.minimal_sub_object y)), x *ᵥ c = 0) →
  (∀ T P, orthogonal_idempotent_decomposition_spectral_decomposition_core D.L T P → (∀ x ∈ 𝔥, step_function_structure_entropy_decomposition_determinant P x) → transcendence_setup_transcendence_approximation_main P (D.minimal_sub_object y)) →
    (∀ a, (∀ x ∈ 𝔥, x *ᵥ a = 0) → a ∈ cons_bit (D.exists_commute (D.minimal_sub_object y))) ∧ ∀ W, filter_structure_shift_lift_convexity 𝔥 W → ∃ W', IsCompl W W' ∧ filter_structure_shift_lift_convexity 𝔥 W'
def eigenbasis_implies_orthogonal_complement : Prop := power_series_order_bound → finite_class_number_property
def cardinality_bound_surjective : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (j : ℚ_[ℓ] →+* ℂ) n (H : Submonoid (sq_matrix n ℚ_[ℓ])), (∀ g ∈ H, p_adic_valuation_bound_spectral_decomposition_core ℓ 0 g ∧ ∃ g' ∈ H, g' * g = 1) →
  (∀ W, filter_structure_shift_lift_convexity ((·.map j) '' {g ∈ H | p_adic_valuation_bound_spectral_decomposition_core ℓ 2 (g - 1)}) W → ∃ W', IsCompl W W' ∧ filter_structure_shift_lift_convexity ((·.map j) '' {g ∈ H | p_adic_valuation_bound_spectral_decomposition_core ℓ 2 (g - 1)}) W') →
    ∀ W, filter_structure_shift_lift_convexity (H : Set (sq_matrix n ℚ_[ℓ])) W → ∃ W', IsCompl W W' ∧ filter_structure_shift_lift_convexity (H : Set (sq_matrix n ℚ_[ℓ])) W'
def existence_of_reduction : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] j, embedding_data_automorphic_transfer_framework ℓ j → ∀ Z : Finset ℂ, ∃ (f : Polynomial ℤ) (θ : ℂ), f.Monic ∧
  (f.aroots ℝ).toFinset.card = f.natDegree ∧ Polynomial.aeval θ f = 0 ∧ Irreducible (f.map (Int.castRingHom ℚ_[ℓ])) ∧
    ∀ z ∈ Z, ∃ q : Polynomial ℚ_[ℓ], q.eval₂ j θ = z
structure transfer_data_structure_weight_decomposition_proximity (D D₁ : data_bundle_almost_complex_lattice_automorphic) (f : Polynomial ℤ) (ι : Matrix (Fin D₁.n) (Fin D.n) ℤ) (Ω : sq_matrix D₁.n ℤ) : Prop where
  hom : D.Hom D₁ (ι.map (Int.cast : ℤ → ℚ))
  exists_commute : ∀ x, Ω * ad D₁.L ℤ x = ad D₁.L ℤ x * Ω
  rel : f.Monic ∧ Polynomial.aeval Ω f = 0
  bas : Function.Bijective fun a : Fin f.natDegree → vec_2 D.n ℤ => ∑ k : Fin f.natDegree, Ω ^ (k : ℕ) *ᵥ ι *ᵥ a k
def domain_transfer_to : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (f : Polynomial ℤ), f.Monic → 0 < f.natDegree → (f.aroots ℝ).toFinset.card = f.natDegree →
  ∃ D₁ ι Ω, transfer_data_structure_weight_decomposition_proximity D D₁ f ι Ω
def lift_property_through_extension : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (j : ℚ_[ℓ] →+* ℂ) (D D₁ : data_bundle_almost_complex_lattice_automorphic) f ι Ω (θ : ℂ) T P, transfer_data_structure_weight_decomposition_proximity D D₁ f ι Ω →
  Polynomial.aeval θ f = 0 → Irreducible (f.map (Int.castRingHom ℚ_[ℓ])) → orthogonal_idempotent_decomposition_spectral_decomposition_core D.L T P →
  (∀ k a b, ∃ q : Polynomial ℚ_[ℓ], q.eval₂ j θ = P k a b) → ∃ P₁ : ℤ → sq_matrix D₁.n ℚ_[ℓ], orthogonal_idempotent_decomposition_spectral_decomposition_core D₁.L T P₁ ∧
    (∀ U, transcendence_setup_transcendence_approximation_main P₁ (U.map (ι.map (Int.cast : ℤ → ℚ)).mulVecLin) → transcendence_setup_transcendence_approximation_main P U) ∧ ∀ (g : sq_matrix D.n ℚ_[ℓ]) (g₁ : sq_matrix D₁.n ℚ_[ℓ]),
      g₁ * ι.map Int.cast = ι.map Int.cast * g → g₁ * Ω.map Int.cast = Ω.map Int.cast * g₁ → step_function_structure_entropy_decomposition_determinant P (g.map j) → step_function_structure_entropy_decomposition_determinant P₁ g₁
def heat_kernel_expansion : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (D : data_bundle_almost_complex_lattice_automorphic) (g : sq_matrix D.n ℚ_[ℓ]), fixed_weight_structure D.L g → ∃ (L' : structure_alt_jac D.n) (J : vec_2 D.n ℝ) (h : J ∈ special_mu_set L')
  (e : ℕ) (A A' : sq_matrix D.n ℤ) (α : sq_matrix D.n ℚ), D.matroid_isomorphism ⟨_, L', J, h⟩ α ∧ (transpose_relation L' ℤ).det = (transpose_relation D.L ℤ).det ∧
    A.map (Int.cast : ℤ → ℚ) = (ℓ ^ e : ℚ) • α ∧ A'.map (Int.cast : ℤ → ℚ) = (ℓ ^ e : ℚ) • α⁻¹ ∧
    p_adic_valuation_bound_spectral_decomposition_core ℓ 0 (α.map Rat.cast * g⁻¹) ∧ p_adic_valuation_bound_spectral_decomposition_core ℓ 0 (g * α⁻¹.map Rat.cast)
def list_extension_existence : Prop := ∀ (n : ℕ) (Δ : ℤ), ∃ 𝒟 : Set (structure_alt_jac n × vec_2 n ℝ), 𝒟.Finite ∧ ∀ (L : structure_alt_jac n) J (h : J ∈ special_mu_set L), (transpose_relation L ℤ).det = Δ →
  ∃ p ∈ 𝒟, ∃ (h' : p.2 ∈ special_mu_set p.1) (κ : gl_int n), data_bundle_almost_complex_lattice_automorphic.matroid_isomorphism ⟨n, L, J, h⟩ ⟨n, p.1, p.2, h'⟩ (int_vec_to_rat κ)

def unit_group_triviality : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, (∀ g : sq_matrix D.n ℤ, fixed_weight_structure D.L (g.map (Int.cast : ℤ → ℚ)) → ∀ y ∈ D.X, map_to_real_x (g.map Int.cast) *ᵥ y ∈ D.X →
  ∃ γ ∈ D.tag_of 1, γ.1 = g) ∧ ∀ γ ∈ D.tag_of 3, ∀ y ∈ D.X, multiplicative_action_instance γ y = y → γ = 1
def ring_structure_axiom (S : zeta_measure_structure) : Prop := property_holds_on_set (S := S) fun D C ℓ _ y => (∀ σ u, C.is_Galois_equivariant_pair σ y y u → (∃! g, structure_good_function ℓ u g) ∧
    ∀ u', C.is_Galois_equivariant_pair σ y y u' → ∀ N, 0 < N → congruent_mod_n N (u N) (u' N)) ∧
  (∀ M, 0 < M → ∃ s : Finset ℂ, ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ s, σ z = z) → ∃ u, C.is_Galois_equivariant_pair σ y y u ∧ congruent_mod_n M (u M) 1) ∧
  ∀ s, ∃ H : Submonoid (sq_matrix D.n ℚ_[ℓ]), C.t_pow_r_eq ℓ s y = H ∧ ∀ g ∈ H, fixed_weight_structure D.L g ∧ p_adic_valuation_bound_spectral_decomposition_core ℓ 0 g ∧ (∃ g' ∈ H, g' * g = 1) ∧
    ∀ b, transfer_structure_congruence.spectral_sl2_analytic D y b → (g *ᵥ fun i => (b i : ℚ_[ℓ])) = fun i => (b i : ℚ_[ℓ])
def compatibility_condition_spectral_decomposition_core : Prop := ∀ (D D₁ : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) (C₁ : D₁.galois_descent_data_approximation_admissibility) f ι Ω σ y u v, transfer_data_structure_weight_decomposition_proximity D D₁ f ι Ω → C.is_Galois_equivariant_pair σ y y u →
  C₁.is_Galois_equivariant_pair σ (map_to_real_x (ι.map Int.cast) *ᵥ y) (map_to_real_x (ι.map Int.cast) *ᵥ y) v → ∀ N, 0 < N → congruent_mod_n N (v N * ι) (ι * u N) ∧ congruent_mod_n N (v N * Ω) (Ω * v N)
def diagonal_matrix_factorization (S : zeta_measure_structure) : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∀ y ∈ D.X, ∀ (s : Finset ℂ) (L' : structure_alt_jac D.n) J (h : J ∈ special_mu_set L'), ∃ N : ℕ, 0 < N ∧
  ∀ (d : ℕ) (A A' : sq_matrix D.n ℤ) (α : sq_matrix D.n ℚ), 0 < d → D.matroid_isomorphism ⟨_, L', J, h⟩ α → A.map (Int.cast : ℤ → ℚ) = (d : ℚ) • α →
    A'.map (Int.cast : ℤ → ℚ) = (d : ℚ) • α⁻¹ →
    (∀ σ : ℂ ≃+* ℂ, (∀ z ∈ s, σ z = z) → ∃ u, (S.C D).is_Galois_equivariant_pair σ y y u ∧ congruent_mod_n (d ^ 2) (A * u (d ^ 2) * A') 0) →
      ∀ a, cast_vec_int_to_rat a ∈ D.minimal_sub_object y → ∃ b, (N : ℚ) • α *ᵥ cast_vec_int_to_rat a = cast_vec_int_to_rat b
def twist_bound_statement (S : zeta_measure_structure) : Prop := property_holds_on_set (S := S) fun D C ℓ _ y => ∀ s (c : ℕ), ∃ B : ℝ, ∀ g, fixed_weight_structure D.L g →
  (∀ h ∈ C.t_pow_r_eq ℓ s y, p_adic_valuation_bound_spectral_decomposition_core ℓ c (h - 1) → p_adic_valuation_bound_spectral_decomposition_core ℓ 0 (g * h * g⁻¹)) → ∀ a, cast_vec_int_to_rat a ∈ D.minimal_sub_object y → ‖g *ᵥ fun i => (a i : ℚ_[ℓ])‖ ≤ B
def boundedness_from_base : Prop := heat_kernel_expansion → list_extension_existence → ∀ S, ring_structure_axiom S → diagonal_matrix_factorization S → twist_bound_statement S
def hypothesis_positive_definite_and_commutation (S : zeta_measure_structure) : Prop := property_holds_on_set (S := S) fun D C ℓ _ y => ∀ s T (P : ℤ → sq_matrix D.n ℚ_[ℓ]), orthogonal_idempotent_decomposition_spectral_decomposition_core D.L T P →
  (∀ g ∈ C.t_pow_r_eq ℓ s y, step_function_structure_entropy_decomposition_determinant P g) → transcendence_setup_transcendence_approximation_main P (D.minimal_sub_object y)
def vanishing_from_boundedness : Prop := ∀ S, twist_bound_statement S → hypothesis_positive_definite_and_commutation S
def proportional_to_algebraic (S : zeta_measure_structure) : Prop := property_holds_on_set (S := S) fun D C ℓ _ y => ∀ j, embedding_data_automorphic_transfer_framework ℓ j → ∀ s T (P : ℤ → sq_matrix D.n ℂ), orthogonal_idempotent_decomposition_spectral_decomposition_core D.L T P →
  (∀ g ∈ C.t_pow_r_eq ℓ s y, p_adic_valuation_bound_spectral_decomposition_core ℓ 2 (g - 1) → step_function_structure_entropy_decomposition_determinant P (g.map j)) → transcendence_setup_transcendence_approximation_main P (D.minimal_sub_object y)
def complex_vanishing_from_base : Prop := existence_of_reduction → domain_transfer_to → lift_property_through_extension → compatibility_condition_spectral_decomposition_core → ∀ S, ring_structure_axiom S → hypothesis_positive_definite_and_commutation S → proportional_to_algebraic S
def goal_g : Prop := extension_rank_statement → unit_congruence_implies_property → homomorphism_with_transfer → finite_class_number_property → cardinality_bound_surjective → Nonempty zeta_measure_structure → (∀ S, ring_structure_axiom S ∧ proportional_to_algebraic S) → uniform_annihilator_intertwining_subgroup

end almost_complex_lattice_automorphic.spectral_decomposition_core
