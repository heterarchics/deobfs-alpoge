import Proofs.transcendence_bounded_freeness
import Proofs.height_separation_bounds
set_option autoImplicit false

namespace transcendence_bounded_freeness.S
open MvPolynomial IntermediateField Filter reduction_valuation_roth E291425 ENNReal Matrix
noncomputable section
structure good_tuple_structure_truncated_gauge_approximation (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] where
  (s M κ δ : ℕ)
  b : Fin s → Ω
  top : adjoin k (Set.range b) = ⊤
  two : 2 ≤ δ
  pos : 0 < κ
  I : Ideal (tangent_space_structure M Ω)
  hom : Hom I
  property_transfer_to_module : ∀ (L : Type) [Field L] [Algebra Ω L], (I.map (MvPolynomial.map (algebraMap Ω L))).IsPrime
  dim : Algebra.trdeg Ω (tangent_space_structure M Ω ⧸ I) = (κ + 1 : ℕ)
  F : Fin (M + 1) → tangent_space_structure M Ω
  map_field_element : ∀ j, (F j).IsHomogeneous δ
  maps : ∀ P ∈ I, bind₁ F P ∈ I
  binomial_poly_def : ∀ (L : Type) [Field L] [Algebra Ω L] (O : ValuationSubring L) (x : Fin (M + 1) → L), (∀ c : k, algebraMap Ω L (algebraMap k Ω c) ∈ O) →
    (∀ i, algebraMap Ω L (b i) ∈ O) → I ≤ witt_ideal Ω x → value_group_of_family O (ack_le_add_iter F x) = value_group_of_family O x ^ δ
def main_theorem_transcendence_bounded_freeness_2 : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] (Φ : good_tuple_structure_truncated_gauge_approximation ℚ Ω), ∃ (A : auxiliary_data_transcendence_bounded_freeness Φ.I) (l c : ℕ) (b : Fin l → Ω) (w : Fin 2 → ℕ),
  ∀ a m ν, ∃ C : Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) Ω, C.det ≠ 0 ∧ ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra Ω L]
    [CharZero L] n D (y : Fin (n + 1) → L) (x : Fin m → Fin (Φ.M + 1) → L), dual_transcendence_basis_transcendence_bounded_freeness ℚ D y → unit_independent_family Φ.I Φ.κ x →
    (∀ i, y i ∈ adjoin Ω (Set.range x.uncurry)) → ∃ η ∈ adjoin Ω (Set.range x.uncurry), η ≠ 0 ∧ ∀ J,
      is_regular_at_valuation_homogeneous_polynomials_3 D (η * (C.map (algebraMap Ω L) *ᵥ to_function (A.P a) x) J) (Φ.δ ^ ν) fun O =>
        max 1 (value_group_of_family O (algebraMap Ω L ∘ b)) ^ (c * Φ.δ ^ ν) * ∏ i, value_group_of_family O ((ack_le_add_iter Φ.F)^[ν] (x i)) ^ w a

structure extended_structure_with_deg_bound (d : ℕ) (σ : ultrafilter_limit_structure_reduction_valuation_roth) extends transcendence_bounded_freeness.extended_structure_with_deg_bound σ where
  K : σ.I → number_field_data
  deg : ∀ i, Module.finrank ℚ (K i).F ≤ d
  ω : σ.I → ℝ
  nn : ∀ i, 0 ≤ ω i
variable {σ : ultrafilter_limit_structure_reduction_valuation_roth} {d : ℕ}
def option_eval_logheight (K : σ.I → number_field_data) (a : σ.Q) : Prop := ∀ᶠ i in σ.U, σ.rep a i ∈ (K i).F
def extended_structure_with_deg_bound.exponential_nilpotent (D : extended_structure_with_deg_bound d σ) (c : ℕ) : Set (Fin (D.M + 1) → σ.Q) := {x | x ≠ 0 ∧ D.I ≤ witt_ideal σ.Q x ∧ (∀ j, option_eval_logheight D.K (x j)) ∧
  ∀ᶠ i in σ.U, ∃ C : ℝ, ∀ n, abs_log_height ((ack_le_add_iter (D.f i))^[n] fun j => σ.rep (x j) i) ≤ c * D.ω i * D.δ ^ n + C}
def extended_structure_with_deg_bound.P (D : extended_structure_with_deg_bound d σ) : Set (Fin (D.M + 1) → σ.Q) := ⋃ c, D.exponential_nilpotent c
structure diophantine_data (d : ℕ) (σ : ultrafilter_limit_structure_reduction_valuation_roth) extends toS : extended_structure_with_deg_bound d σ where
  κ : ℕ
  pos : 0 < κ
  dim : Algebra.trdeg σ.Q (tangent_space_structure M σ.Q ⧸ I) = (κ + 1 : ℕ)
  stab_u : ∀ x ∈ toS.P, ∃ c : σ.Q, c • ack_le_add_iter F x ∈ toS.P
  dense : ∀ (G : tangent_space_structure M σ.Q) e, G.IsHomogeneous e → G ∉ I → ∃ x ∈ toS.exponential_nilpotent 1, eval x G ≠ 0
def diophantine_data.integral_span_condition (D : diophantine_data d σ) : Prop := (∀ G ∈ D.I, G.IsHomogeneous 1 → G = 0) ∧ ∀ (L : Type) [Field L] [Algebra σ.Q L] (x : Fin (D.M + 1) → L),
  witt_ideal σ.Q x = D.I → ∀ a ∈ adjoin σ.Q (Set.range x), (∀ O : ValuationSubring L, Over σ.Q O → O.valuation a ≤ value_group_of_family O x) →
    a ∈ Submodule.span σ.Q (Set.range x)
structure full_diophantine_data (d : ℕ) (σ : ultrafilter_limit_structure_reduction_valuation_roth) extends diophantine_data d σ where
  exists_compl_x : todiophantine_data.integral_span_condition
  frame : 1 ∈ toS.P ∧ ∀ j, Pi.single j 1 ∈ toS.P
  s : ℕ
  y : Fin s → Fin (M + 1) → σ.Q
  mem : ∀ i, y i ∈ toS.P ∧ y i 0 = 1
  small : σ.limsup_ratio ω = 0
  one : σ.norm_tuple y.uncurry = 1
  ideal_subset_vanishing_set : set_closed_under_vanishing_equivalence (adjoin ℚ (Set.range y.uncurry)) I F
abbrev full_diophantine_data.E (D : full_diophantine_data d σ) : IntermediateField ℚ σ.Q := adjoin ℚ (Set.range D.y.uncurry)
abbrev full_diophantine_data.J (D : full_diophantine_data d σ) : Ideal (tangent_space_structure D.M D.E) := D.I.comap (MvPolynomial.map (algebraMap D.E σ.Q))
def diophantine_data.omega_tends_to_zero (D : diophantine_data d σ) : Prop := Tendsto D.ω σ.U (nhds 0)
def valuation_basis_expansion : Prop := ¬ choice_admissibility → ∃ σ, ∃ D : diophantine_data 1 σ, D.omega_tends_to_zero
def implies_integral_closure : Prop := ∀ σ (D : diophantine_data 1 σ), D.omega_tends_to_zero → ∃ D : diophantine_data 1 σ, D.omega_tends_to_zero ∧ D.integral_span_condition
def implies_full_data : Prop := ∀ σ (D : diophantine_data 1 σ), D.omega_tends_to_zero → D.integral_span_condition → ∃ σ', Nonempty (full_diophantine_data 1 σ')
def existence_of_full_data : Prop := ¬ orbit_height_bound → ∃ d σ, Nonempty (full_diophantine_data d σ)
def main_implication_arithmetic_setup : Prop := choice_admissibility → exp_dominance_condition
def ultrametric_germ_davenport : Prop := ∀ d σ (D : full_diophantine_data d σ), ∃ C ≠ ⊤, ∀ x ∈ D.toS.P, σ.norm_tuple x ≤ C
def lam_phi_x_submodule (d : ℕ) : Prop := ∃ c : ℕ, ∀ (σ : ultrafilter_limit_structure_reduction_valuation_roth) (K : σ.I → number_field_data) (T : Set σ.Q) (H : ℝ≥0∞), (∀ i, Module.finrank ℚ (K i).F ≤ d) → H ≠ ⊤ →
  (∀ a ∈ T, option_eval_logheight K a ∧ σ.norm_tuple ![1, a] ≤ H) → ∀ (L : Type) [Field L] [IsAlgClosed L] [CharZero L] (e : L →+* σ.Q) n
  (D : Fin n → Derivation ℚ L L) y (U : Finset (Fin n → L)), dual_transcendence_basis_transcendence_bounded_freeness ℚ D y → (∀ i, e (y i) ∈ adjoin ℚ T) →
  (∀ u ∈ U, normalized_jacobian_ratio D u ≠ 0 ∧ ∀ i, e (u i) ∈ adjoin ℚ T) → σ.bounded_approximation_def (fun u : U => e (normalized_jacobian_ratio D u.1)) (fun u i => e (u.1 i)) (c * H)
def gaussian_sum_period_domain (d : ℕ) : Prop := ∀ σ (D : full_diophantine_data d σ), ∃ (A : auxiliary_data_transcendence_bounded_freeness D.J) (C₀ : ℝ≥0∞), C₀ ≠ ⊤ ∧ ∀ a m, ∃ C : Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) σ.Q,
  C.det ≠ 0 ∧ ∀ x : Fin m → Fin (D.M + 1) → σ.Q, (∀ i, x i ∈ D.toS.P) → unit_independent_family D.J D.κ x → σ.norm_tuple (C *ᵥ to_function (A.P a) x) ≤ C₀
def compatible_complex_real_algebra_structure (d : ℕ) : Prop := ∀ σ (D : full_diophantine_data d σ), ∃ (A : auxiliary_data_transcendence_bounded_freeness D.J) (B : ∀ a, Matrix (Fin (A.r a)) (Fin (A.r a)) σ.Q) (Y : Set (Fin (D.M + 1) → σ.Q)),
  (∀ a, (B a).det ≠ 0) ∧ (∀ (G : tangent_space_structure D.M σ.Q) e, G.IsHomogeneous e → G ∉ D.I → ∃ x ∈ Y, eval x G ≠ 0) ∧ ∀ x ∈ Y, x ∈ D.toS.P ∧
    ∀ a, ∀ z ∈ ({x, ack_le_add_iter D.F x} : Set (Fin (D.M + 1) → σ.Q)), σ.norm_tuple (B a *ᵥ fun j => aeval z (A.P a j)) = 0
def chain_to_matrix_bound : Prop := ultrametric_germ_davenport → (lam_phi_x_submodule 1 → transcendence_bounded_freeness.main_theorem_transcendence_bounded_freeness_2 → gaussian_sum_period_domain 1) ∧ ∀ d, lam_phi_x_submodule d → main_theorem_transcendence_bounded_freeness_2 → gaussian_sum_period_domain d
def chain_to_annihilation : Prop := ∀ d, gaussian_sum_period_domain d → compatible_complex_real_algebra_structure d
def emptiness_of_extension : Prop := ultrametric_germ_davenport → ∀ d, compatible_complex_real_algebra_structure d → ∀ σ, IsEmpty (full_diophantine_data d σ)

theorem main_theorem_dim_one (red : valuation_basis_expansion) (norm_from_origin : implies_integral_closure) (lifted_char_poly_eval : implies_full_data) (hb : ultrametric_germ_davenport) (integrated_slice_measure : lam_phi_x_submodule 1) (effective_hilbert_nullstellensatz_char_zero_reduction_valuation : transcendence_bounded_freeness.main_theorem_transcendence_bounded_freeness_2) (two_pow_le_ack_three : chain_to_matrix_bound) (cr : chain_to_annihilation) (en : emptiness_of_extension) : choice_admissibility :=
  by_contra fun h => by
    obtain ⟨σ, D, t⟩ := red h
    obtain ⟨D, t, c⟩ := norm_from_origin σ D t
    obtain ⟨σ, ⟨G⟩⟩ := lifted_char_poly_eval σ D t c
    exact (en hb 1 (cr 1 ((two_pow_le_ack_three hb).1 integrated_slice_measure effective_hilbert_nullstellensatz_char_zero_reduction_valuation)) σ).false G
theorem main_theorem_general (red : existence_of_full_data) (hb : ultrametric_germ_davenport) (integrated_slice_measure : ∀ d, lam_phi_x_submodule d) (effective_hilbert_nullstellensatz_char_zero_reduction_valuation : main_theorem_transcendence_bounded_freeness_2) (two_pow_le_ack_three : chain_to_matrix_bound) (cr : chain_to_annihilation) (en : emptiness_of_extension) : orbit_height_bound := by_contra fun h => by
  obtain ⟨d, σ, ⟨G⟩⟩ := red h
  exact (en hb d (cr d ((two_pow_le_ack_three hb).2 d (integrated_slice_measure d) effective_hilbert_nullstellensatz_char_zero_reduction_valuation)) σ).false G

end
end transcendence_bounded_freeness.S
