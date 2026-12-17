import Proofs.transcendence_bounded_freeness_7
import Proofs.height_separation_bounds
set_option autoImplicit false

namespace transcendence_bounded_freeness.S
open MvPolynomial IntermediateField Filter reduction_valuation_roth E291425 ENNReal Matrix
noncomputable section
structure smooth_nonvanishing_theta_structure (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] where
  (s M κ δ : ℕ)
  b : Fin s → Ω
  top : adjoin k (Set.range b) = ⊤
  two : 2 ≤ δ
  pos : 0 < κ
  I : Ideal (tangent_space_structure M Ω)
  hom : Hom I
  holds_commutation_under_algebra_map : ∀ (L : Type) [Field L] [Algebra Ω L], (I.map (MvPolynomial.map (algebraMap Ω L))).IsPrime
  dim : Algebra.trdeg Ω (tangent_space_structure M Ω ⧸ I) = (κ + 1 : ℕ)
  F : Fin (M + 1) → tangent_space_structure M Ω
  map_field_element : ∀ j, (F j).IsHomogeneous δ
  maps : ∀ P ∈ I, bind₁ F P ∈ I
  map_aeval_2 : ∀ (L : Type) [Field L] [Algebra Ω L] (O : ValuationSubring L) (x : Fin (M + 1) → L), (∀ c : k, algebraMap Ω L (algebraMap k Ω c) ∈ O) →
    (∀ i, algebraMap Ω L (b i) ∈ O) → I ≤ witt_ideal Ω x → value_group_of_family O (primrec_fst_of_tuple F x) = value_group_of_family O x ^ δ
def main_theorem_transcendence_bounded_freeness_2 : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] (Φ : smooth_nonvanishing_theta_structure ℚ Ω), ∃ (A : auxiliary_data_transcendence_bounded_freeness Φ.I) (l c : ℕ) (b : Fin l → Ω) (w : Fin 2 → ℕ),
  ∀ a m ν, ∃ C : Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) Ω, C.det ≠ 0 ∧ ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra Ω L]
    [CharZero L] n D (y : Fin (n + 1) → L) (x : Fin m → Fin (Φ.M + 1) → L), dual_transcendence_basis_transcendence_bounded_freeness ℚ D y → period_lift_condition Φ.I Φ.κ x →
    (∀ i, y i ∈ adjoin Ω (Set.range x.uncurry)) → ∃ η ∈ adjoin Ω (Set.range x.uncurry), η ≠ 0 ∧ ∀ J,
      is_regular_at_valuation_homogeneous_polynomials_3 D (η * (C.map (algebraMap Ω L) *ᵥ to_function (A.P a) x) J) (Φ.δ ^ ν) fun O =>
        max 1 (value_group_of_family O (algebraMap Ω L ∘ b)) ^ (c * Φ.δ ^ ν) * ∏ i, value_group_of_family O ((primrec_fst_of_tuple Φ.F)^[ν] (x i)) ^ w a

structure exterior_clifford_module_structure (d : ℕ) (σ : ultrafilter_limit_structure_reduction_valuation_roth) extends transcendence_bounded_freeness.exterior_clifford_module_structure σ where
  K : σ.I → number_field_data
  deg : ∀ i, Module.finrank ℚ (K i).F ≤ d
  ω : σ.I → ℝ
  nn : ∀ i, 0 ≤ ω i
variable {σ : ultrafilter_limit_structure_reduction_valuation_roth} {d : ℕ}
def poly_roots_set (K : σ.I → number_field_data) (a : σ.Q) : Prop := ∀ᶠ i in σ.U, σ.rep a i ∈ (K i).F
def exterior_clifford_module_structure.domain_conditions (D : exterior_clifford_module_structure d σ) (c : ℕ) : Set (Fin (D.M + 1) → σ.Q) := {x | x ≠ 0 ∧ D.I ≤ witt_ideal σ.Q x ∧ (∀ j, poly_roots_set D.K (x j)) ∧
  ∀ᶠ i in σ.U, ∃ C : ℝ, ∀ n, weighted_sum_sieve_parameters_and_approximation ((primrec_fst_of_tuple (D.f i))^[n] fun j => σ.rep (x j) i) ≤ c * D.ω i * D.δ ^ n + C}
def exterior_clifford_module_structure.P (D : exterior_clifford_module_structure d σ) : Set (Fin (D.M + 1) → σ.Q) := ⋃ c, D.domain_conditions c
structure enriched_data (d : ℕ) (σ : ultrafilter_limit_structure_reduction_valuation_roth) extends toS : exterior_clifford_module_structure d σ where
  κ : ℕ
  pos : 0 < κ
  dim : Algebra.trdeg σ.Q (tangent_space_structure M σ.Q ⧸ I) = (κ + 1 : ℕ)
  stab_u : ∀ x ∈ toS.P, ∃ c : σ.Q, c • primrec_fst_of_tuple F x ∈ toS.P
  dense : ∀ (G : tangent_space_structure M σ.Q) e, G.IsHomogeneous e → G ∉ I → ∃ x ∈ toS.domain_conditions 1, eval x G ≠ 0
def enriched_data.integral_span_condition (D : enriched_data d σ) : Prop := (∀ G ∈ D.I, G.IsHomogeneous 1 → G = 0) ∧ ∀ (L : Type) [Field L] [Algebra σ.Q L] (x : Fin (D.M + 1) → L),
  witt_ideal σ.Q x = D.I → ∀ a ∈ adjoin σ.Q (Set.range x), (∀ O : ValuationSubring L, Over σ.Q O → O.valuation a ≤ value_group_of_family O x) →
    a ∈ Submodule.span σ.Q (Set.range x)
structure full_data_transcendence_bounded_freeness (d : ℕ) (σ : ultrafilter_limit_structure_reduction_valuation_roth) extends enriched_data d σ where
  transfer_ideal_transfer : toenriched_data.integral_span_condition
  frame : 1 ∈ toS.P ∧ ∀ j, Pi.single j 1 ∈ toS.P
  s : ℕ
  y : Fin s → Fin (M + 1) → σ.Q
  mem : ∀ i, y i ∈ toS.P ∧ y i 0 = 1
  small : σ.limsup_ratio ω = 0
  one : σ.norm_tuple y.uncurry = 1
  rel_iff_char_equiv : is_eigenform_under_fixing_subgroup (adjoin ℚ (Set.range y.uncurry)) I F
abbrev full_data_transcendence_bounded_freeness.E (D : full_data_transcendence_bounded_freeness d σ) : IntermediateField ℚ σ.Q := adjoin ℚ (Set.range D.y.uncurry)
abbrev full_data_transcendence_bounded_freeness.J (D : full_data_transcendence_bounded_freeness d σ) : Ideal (tangent_space_structure D.M D.E) := D.I.comap (MvPolynomial.map (algebraMap D.E σ.Q))
def enriched_data.omega_tends_to_zero (D : enriched_data d σ) : Prop := Tendsto D.ω σ.U (nhds 0)
def torus_shift_covering : Prop := ¬ choice_admissibility → ∃ σ, ∃ D : enriched_data 1 σ, D.omega_tends_to_zero
def every_data_has_dense_range : Prop := ∀ σ (D : enriched_data 1 σ), D.omega_tends_to_zero → ∃ D : enriched_data 1 σ, D.omega_tends_to_zero ∧ D.integral_span_condition
def dense_implies_nonempty_extension : Prop := ∀ σ (D : enriched_data 1 σ), D.omega_tends_to_zero → D.integral_span_condition → ∃ σ', Nonempty (full_data_transcendence_bounded_freeness 1 σ')
def existence_of_full_data : Prop := ¬ orbit_height_bound → ∃ d σ, Nonempty (full_data_transcendence_bounded_freeness d σ)
def main_implication_full_chain_def : Prop := choice_admissibility → exp_dominance_condition
def bounded_value_group_property : Prop := ∀ d σ (D : full_data_transcendence_bounded_freeness d σ), ∃ C ≠ ⊤, ∀ x ∈ D.toS.P, σ.norm_tuple x ≤ C
def lam_phi_x_submodule (d : ℕ) : Prop := ∃ c : ℕ, ∀ (σ : ultrafilter_limit_structure_reduction_valuation_roth) (K : σ.I → number_field_data) (T : Set σ.Q) (H : ℝ≥0∞), (∀ i, Module.finrank ℚ (K i).F ≤ d) → H ≠ ⊤ →
  (∀ a ∈ T, poly_roots_set K a ∧ σ.norm_tuple ![1, a] ≤ H) → ∀ (L : Type) [Field L] [IsAlgClosed L] [CharZero L] (e : L →+* σ.Q) n
  (D : Fin n → Derivation ℚ L L) y (U : Finset (Fin n → L)), dual_transcendence_basis_transcendence_bounded_freeness ℚ D y → (∀ i, e (y i) ∈ adjoin ℚ T) →
  (∀ u ∈ U, normalized_jacobian_ratio D u ≠ 0 ∧ ∀ i, e (u i) ∈ adjoin ℚ T) → σ.bounded_approximation_def (fun u : U => e (normalized_jacobian_ratio D u.1)) (fun u i => e (u.1 i)) (c * H)
def matrix_bound_from_data (d : ℕ) : Prop := ∀ σ (D : full_data_transcendence_bounded_freeness d σ), ∃ (A : auxiliary_data_transcendence_bounded_freeness D.J) (C₀ : ℝ≥0∞), C₀ ≠ ⊤ ∧ ∀ a m, ∃ C : Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) σ.Q,
  C.det ≠ 0 ∧ ∀ x : Fin m → Fin (D.M + 1) → σ.Q, (∀ i, x i ∈ D.toS.P) → period_lift_condition D.J D.κ x → σ.norm_tuple (C *ᵥ to_function (A.P a) x) ≤ C₀
def compatible_complex_real_algebra_structure (d : ℕ) : Prop := ∀ σ (D : full_data_transcendence_bounded_freeness d σ), ∃ (A : auxiliary_data_transcendence_bounded_freeness D.J) (B : ∀ a, Matrix (Fin (A.r a)) (Fin (A.r a)) σ.Q) (Y : Set (Fin (D.M + 1) → σ.Q)),
  (∀ a, (B a).det ≠ 0) ∧ (∀ (G : tangent_space_structure D.M σ.Q) e, G.IsHomogeneous e → G ∉ D.I → ∃ x ∈ Y, eval x G ≠ 0) ∧ ∀ x ∈ Y, x ∈ D.toS.P ∧
    ∀ a, ∀ z ∈ ({x, primrec_fst_of_tuple D.F x} : Set (Fin (D.M + 1) → σ.Q)), σ.norm_tuple (B a *ᵥ fun j => aeval z (A.P a j)) = 0
def chain_to_matrix_bound : Prop := bounded_value_group_property → (lam_phi_x_submodule 1 → transcendence_bounded_freeness.main_theorem_transcendence_bounded_freeness_2 → matrix_bound_from_data 1) ∧ ∀ d, lam_phi_x_submodule d → main_theorem_transcendence_bounded_freeness_2 → matrix_bound_from_data d
def chain_to_annihilation : Prop := ∀ d, matrix_bound_from_data d → compatible_complex_real_algebra_structure d
def emptiness_of_extension : Prop := bounded_value_group_property → ∀ d, compatible_complex_real_algebra_structure d → ∀ σ, IsEmpty (full_data_transcendence_bounded_freeness d σ)

theorem main_theorem_dim_one (red : torus_shift_covering) (hermitian_norm : every_data_has_dense_range) (main_result_6_2 : dense_implies_nonempty_extension) (hb : bounded_value_group_property) (integrated_slice_measure : lam_phi_x_submodule 1) (matrix_determinant_bound_corollary : transcendence_bounded_freeness.main_theorem_transcendence_bounded_freeness_2) (main_composite_result_height_bounds : chain_to_matrix_bound) (cr : chain_to_annihilation) (en : emptiness_of_extension) : choice_admissibility :=
  by_contra fun h => by
    obtain ⟨σ, D, t⟩ := red h
    obtain ⟨D, t, c⟩ := hermitian_norm σ D t
    obtain ⟨σ, ⟨G⟩⟩ := main_result_6_2 σ D t c
    exact (en hb 1 (cr 1 ((main_composite_result_height_bounds hb).1 integrated_slice_measure matrix_determinant_bound_corollary)) σ).false G
theorem main_theorem_general (red : existence_of_full_data) (hb : bounded_value_group_property) (integrated_slice_measure : ∀ d, lam_phi_x_submodule d) (matrix_determinant_bound_corollary : main_theorem_transcendence_bounded_freeness_2) (main_composite_result_height_bounds : chain_to_matrix_bound) (cr : chain_to_annihilation) (en : emptiness_of_extension) : orbit_height_bound := by_contra fun h => by
  obtain ⟨d, σ, ⟨G⟩⟩ := red h
  exact (en hb d (cr d ((main_composite_result_height_bounds hb).2 d (integrated_slice_measure d) matrix_determinant_bound_corollary)) σ).false G

end
end transcendence_bounded_freeness.S
