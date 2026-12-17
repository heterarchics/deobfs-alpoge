module
public import Proofs.elliptic_curve_torsion
public import Proofs.cocycle_log_series
public import Proofs.elliptic_invariants_lattice

@[expose] public section

open valuation_height_bounds_3 diophantine_approximation_height_bounds UpperHalfPlane Matrix Real NumberField IsDedekindDomain Module Filter Topology
open scoped MatrixGroups Classical

namespace modular_forms_core
noncomputable section

abbrev int_matrix_2x2 := Matrix (Fin 2) (Fin 2) ℤ
abbrev subgroup_map (N : ℕ) (X : int_matrix_2x2) : mat2_zmod_p N := X.map ((↑) : ℤ → ZMod N)
abbrev Sub (p : ℕ) := Submodule (ZMod p) (mat2_zmod_p p)

section section_name_9
variable {p : ℕ} [Fact p.Prime]

def is_orthogonal_family (U : Sub p) (X : mat2_zmod_p p) : Prop := ∀ Y ∈ U, matrix_trace_product_adjugate X Y = 0
def map_scalar_mult (g h : mat2_zmod_p p) (U : Sub p) : Sub p := U.map (LinearMap.mulLeftRight (ZMod p) (g, h))
def local_data_structure_local_embedding_approximation_2 (i : ℕ) (U : Sub p) : Prop := finrank (ZMod p) U = i ∧
  (i = 3 ∧ (∀ X, is_orthogonal_family U X → X.det = 0) ∨ i = 2 ∧ ∃ X ∈ U, X.det ≠ 0)
def wt (i y : ℕ) (U : Sub p) (X : mat2_zmod_p p) (m : ℝ) : ℝ :=
  (if X ∈ U then exp (-2 * π * m / √y) else 0) +
    if is_orthogonal_family U X then y / p ^ (4 - i) * exp (-2 * π * m * √y / p ^ 2) else 0

structure fourier_coefficient_structure (i y N m₀ : ℕ) (c : Sub p → ℤ → mat2_zmod_p p → ℤ) (F : Sub p → mat2_zmod_p p → ℍ → ℂ) (U : Sub p) : Prop where
  expansion : ∀ X, qparam_expansion_property p m₀ (F U X) fun k => (c U ((k : ℤ) - m₀) X : ℂ)
  inversion : ∀ X τ, F U X (ModularGroup.S • τ) = ((p : ℂ) ^ 2)⁻¹ * ∑ Y, ZMod.stdAddChar (matrix_trace_product_adjugate X Y) * F U Y τ
  dvd : ∀ m X, (2 * p : ℤ) ∣ c U m X
  low : ∀ m X, m < -(m₀ : ℤ) → c U m X = 0
  off : ∀ (m : ℤ) X, (m : ZMod p) ≠ -X.det → c U m X = 0
  const : ∀ X, X.det = 0 → X ≠ 0 → c U 0 X = N * wt i y U X 0
  polar : ∀ (m : ℕ) X, 0 < m → m ≤ m₀ → (m : ZMod p) = X.det →
    N * wt i y U X m / 2 ≤ c U (-(m : ℤ)) X ∧ c U (-(m : ℤ)) X ≤ 2 * N * wt i y U X m
  move : ∀ g h : mat2_zmod_p p, g.det * h.det = 1 → ∀ m X, c (map_scalar_mult g h U) m (g * X * h) = c U m X
  adj : ∀ U' : Sub p, (∀ X, X.adjugate ∈ U' ↔ X ∈ U) → ∀ m X, c U' m X.adjugate = c U m X

def analytic_order (f : ℍ → ℂ) (τ : ℍ) : ℕ∞ := analyticOrderAt (fun z => f (ofComplex z)) τ
def wt_sum (i y : ℕ) (U : Sub p) (τ₁ τ₂ : ℍ) : ℝ := ∑' X : {X // perm_preserves_agreement_sets X τ₁ τ₂}, wt i y U (subgroup_map p X.1) X.1.det
def wt_support_condition (y : ℕ) (U : Sub p) (X : int_matrix_2x2) : Prop := subgroup_map p X ≠ 0 ∧ subgroup_map p X ∈ U ∧ X.det ^ 2 ≤ y
def lo (y : ℕ) (U : Sub p) (τ₁ τ₂ : ℍ) : ℕ := {X | perm_preserves_agreement_sets X τ₁ τ₂ ∧ wt_support_condition y U X}.ncard

structure Core (i N A r : ℕ) (b : Fin r → ℍ → ℂ) (β : Fin r → ℕ → teichmuller_ring p) (n : ℕ)
    (m : Sub p → Fin r → Fin r → teichmuller_ring p) (R : Sub p → ℍ → ℍ → ℂ) : Prop where
  pos : 0 < N ∧ 0 < n
  pole : A ≤ 10 ^ 8 * p * N
  expansion : ∀ k, qparam_expansion_property p A (b k) fun e => β k e
  equiv_index : ∀ (g : SL(2, ℤ)) k, ∃ k', ∀ τ, b k (g • τ) = b k' τ
  level : ∀ (g : SL(2, ℤ)) k, subgroup_map p g.1 = 1 → ∀ τ, b k (g • τ) = b k τ
  tensor : ∀ U τ₁ τ₂, local_data_structure_local_embedding_approximation_2 i U → n * R U τ₁ τ₂ = ∑ k, ∑ k', m U k k' * b k τ₁ * b k' τ₂
  twist : ∀ σ : teichmuller_ring p ≃+* teichmuller_ring p, ∃ u : Equiv.Perm (Fin r),
    (∀ k e, σ (β k e) = β (u k) e) ∧ ∀ U, local_data_structure_local_embedding_approximation_2 i U → ∃ U', local_data_structure_local_embedding_approximation_2 i U' ∧ ∀ τ₁ τ₂,
      n * R U' τ₁ τ₂ = ∑ k, ∑ k', (σ (m U k k') : ℂ) * b (u k) τ₁ * b (u k') τ₂
  isometry_equivariance_of_bilinear_form : ∀ U (g h : SL(2, ℤ)) τ₁ τ₂, local_data_structure_local_embedding_approximation_2 i U →
    R (map_scalar_mult (subgroup_map p g.1) (subgroup_map p h.1) U) τ₁ (g • τ₂) = R U (h • τ₁) τ₂
  integral : ∀ U, local_data_structure_local_embedding_approximation_2 i U → ∀ e e', (n : teichmuller_ring p) ∣ ∑ k, ∑ k', m U k k' * β k e * β k' e'

structure Lift (i y N A r : ℕ) (b : Fin r → ℍ → ℂ) (β : Fin r → ℕ → teichmuller_ring p) (n : ℕ)
    (m : Sub p → Fin r → Fin r → teichmuller_ring p) (R : Sub p → ℍ → ℍ → ℂ) : Prop
    extends Core i N A r b β n m R where
  order : ∀ U τ₁ τ₂, local_data_structure_local_embedding_approximation_2 i U → ∃ μ : ℕ, analytic_order (R U τ₁) τ₂ = μ ∧ N * lo y U τ₁ τ₂ ≤ 100 * μ ∧
    μ ≤ 100 * N * wt_sum i y U τ₁ τ₂
  size : ∀ U τ₁ τ₂, local_data_structure_local_embedding_approximation_2 i U → log ‖R U τ₁ τ₂‖ ≤ 10 ^ 30 * N * (log⁺ ‖modular_j_invariant_ratio τ₁‖ + log⁺ ‖modular_j_invariant_ratio τ₂‖ + log p ^ 3)
end section_name_9

def reduction_step_mod_p : Prop := ∀ (p : ℕ) [Fact p.Prime] (i y : ℕ), 37 ≤ p → 1 ≤ y → y ≤ p ^ (4 - i) →
  ∃ N m₀ c F, 0 < N ∧ p ^ 2 ≤ m₀ ∧ ∀ U : Sub p, local_data_structure_local_embedding_approximation_2 i U → fourier_coefficient_structure i y N m₀ c F U
def poincare_system_exists : Prop := ∀ (p : ℕ) [Fact p.Prime] (i y : ℕ), 37 ≤ p → 1 ≤ y → y ≤ p ^ (4 - i) →
  ∃ N A r b β n m R, Lift (p := p) i y N A r b β n m R

structure dual_pair_separation where
  τ : ℍ
  u : ℂ
  abbrev_polynomial_in_X : u ^ 6 = discriminant_j_invariant τ

def dual_pair_separation.c₄ (P : dual_pair_separation) : ℂ := eisenstein_g2_scaled P.τ / P.u ^ 2
def dual_pair_separation.c₆ (P : dual_pair_separation) : ℂ := eisenstein_g3_scaled P.τ / P.u ^ 3
def dual_pair_separation.x (P : dual_pair_separation) (N : ℕ) (a : Fin 2 → ZMod N) : ℂ := weierstrass_p_at_lattice_point N a P.τ / P.u
def no_nontrivial_self_pairs (τ : ℍ) : Prop := ∀ X, perm_preserves_agreement_sets X τ τ → ∃ k : ℤ, X = k • 1
def primitive (X : int_matrix_2x2) : Prop := ∀ (k : ℤ) (Y : int_matrix_2x2), X = k • Y → IsUnit k
def uniform_shift_bound_section_bundle_quotient (σ : ℂ ≃+* ℂ) (P P' : dual_pair_separation) (N : ℕ) (M : mat2_zmod_p N) : Prop :=
  σ P.c₄ = P'.c₄ ∧ σ P.c₆ = P'.c₆ ∧ IsUnit M.det ∧ ∀ a, a ≠ 0 → σ (P.x N a) = P'.x N (M *ᵥ a)
def witt_congruence_pair (O : ValuationSubring ℂ) (N : ℕ) (P P' : dual_pair_separation) : Prop :=
  P.c₄ - P'.c₄ ∈ O.nonunits ∧ P.c₆ - P'.c₆ ∈ O.nonunits ∧ ∀ a, a ≠ 0 → P.x N a - P'.x N a ∈ O.nonunits

def separates_points_by_algebra_maps : Prop := ∀ (O : ValuationSubring ℂ) (N : ℕ) (P : dual_pair_separation), 1 < N → (6 * N : ℂ)⁻¹ ∈ O → P.c₄ ∈ O →
  ∀ a, a ≠ 0 → P.x N a ∈ O ∧ ∀ a', a' ≠ 0 → P.x N a - P.x N a' ∈ O.nonunits → a = a' ∨ a = -a'
def Loc : Prop := ∀ (O : ValuationSubring ℂ) (p A : ℕ) [Fact p.Prime] (f : ℍ → ℂ), 37 ≤ p → (6 * p : ℂ)⁻¹ ∈ O →
  (∀ g : SL(2, ℤ), (subgroup_map p g.1 = 1 → ∀ τ, f (g • τ) = f τ) ∧
    ∃ β, (∀ e, β e ∈ O) ∧ qparam_expansion_property p A (fun τ => f (g • τ)) β) →
  ∀ (P : dual_pair_separation) (s : Finset dual_pair_separation) (m : dual_pair_separation → ℕ) (δ : dual_pair_separation → ℂ) (μ : ℕ) (ρ : ℂ), P.c₄ ∈ O → P ∉ s →
  (∀ Q ∈ insert P s, no_nontrivial_self_pairs Q.τ) → Set.InjOn (fun Q : dual_pair_separation => (Q.c₄, Q.c₆)) (insert P s : Finset dual_pair_separation) →
  (∀ Q ∈ s, witt_congruence_pair O p Q P ∧ m Q ≤ analytic_order f Q.τ ∧ δ Q ≠ 0 ∧ (Q.c₄ - P.c₄) / δ Q ∈ O ∧ (Q.c₆ - P.c₆) / δ Q ∈ O) →
  Tendsto (fun τ => f τ / (modular_j_invariant_ratio τ - modular_j_invariant_ratio P.τ) ^ μ) (𝓝[≠] P.τ) (𝓝 ρ) →
  ρ * (modular_j_invariant_ratio P.τ * (modular_j_invariant_ratio P.τ - 1728)) ^ μ / ∏ Q ∈ s, δ Q ^ m Q ∈ O

section Field
variable {L : Type} [Field L] [NumberField L]
def residue_char_at_height_one (w : HeightOneSpectrum (𝓞 L)) : ℤ := valuation_log_at w (ringChar (𝓞 L ⧸ w.asIdeal) : L)
def weighted_log_norm_sum_modular_forms_core (b : HeightOneSpectrum (𝓞 L) → ℝ) : ℝ := (∑ᶠ w, b w * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L
def binomial_poly_def (p : ℕ) (j : L) : ℝ := weighted_log_norm_sum_modular_forms_core fun w => if valuation_log_at w j < 0 ∧ valuation_log_at w (6 * p : L) = 0 then residue_char_at_height_one w else 0
def valuation_approximately_fixed (w : HeightOneSpectrum (𝓞 L)) (σ : L ≃ₐ[ℚ] L) : Prop :=
  ∀ x : L, w.valuation L x ≤ 1 → w.valuation L (σ x - x) < 1
variable (L) in
def normalized_log_discriminant_modular_forms_core : ℝ := log |(discr L : ℝ)| / finrank ℚ L
def approx_mod_integer (ι : L →+* ℂ) (w : HeightOneSpectrum (𝓞 L)) (k : ℕ) (z z' : ℂ) : Prop :=
  ∃ a, ι a = z - z' ∧ w.valuation L a ≤ WithZero.exp (-k : ℤ)
end Field

def witt_vector_bound : Prop := ∀ (p : ℕ) [Fact p.Prime] (i y : ℕ) (U : Sub p), 37 ≤ p → 1 ≤ y → y ≤ p ^ (4 - i) → local_data_structure_local_embedding_approximation_2 i U →
  ∀ (L : Type) [Field L] [NumberField L] (ι : L →+* ℂ) (τ : ℍ) (P : dual_pair_separation) (j j' : L), ι j = modular_j_invariant_ratio τ → ι j' = modular_j_invariant_ratio P.τ →
  no_nontrivial_self_pairs τ → no_nontrivial_self_pairs P.τ → ∀ (s : HeightOneSpectrum (𝓞 L) → Finset dual_pair_separation) (k : HeightOneSpectrum (𝓞 L) → dual_pair_separation → ℕ),
  (∀ w, P ∉ s w ∧ Set.InjOn (fun Q : dual_pair_separation => (Q.c₄, Q.c₆)) (insert P (s w) : Finset dual_pair_separation) ∧ ∀ Q ∈ s w,
    valuation_log_at w (6 * p : L) = 0 ∧ 0 ≤ valuation_log_at w j ∧ 0 ≤ valuation_log_at w j' ∧ 1 ≤ k w Q ∧ approx_mod_integer ι w (k w Q) Q.c₄ P.c₄ ∧
      approx_mod_integer ι w (k w Q) Q.c₆ P.c₆ ∧ ∀ a, a ≠ 0 → approx_mod_integer ι w 1 (Q.x p a) (P.x p a)) →
  weighted_log_norm_sum_modular_forms_core (fun w => ∑ Q ∈ s w, lo y U τ Q.τ * k w Q) ≤
    10 ^ 40 * (1 + wt_sum i y U τ P.τ) * (ht j + ht j' + log p ^ 3 + binomial_poly_def p j + binomial_poly_def p j')

def frobenius_data_unitary_approximation_setup : Prop := ∀ (σ : ℂ ≃+* ℂ) (P : dual_pair_separation), (∃ P' : dual_pair_separation, σ P.c₄ = P'.c₄ ∧ σ P.c₆ = P'.c₆) ∧
  ∀ P' : dual_pair_separation, no_nontrivial_self_pairs P.τ → σ P.c₄ = P'.c₄ → σ P.c₆ = P'.c₆ → no_nontrivial_self_pairs P'.τ ∧ ∀ (N : ℕ) [NeZero N], 1 < N →
    ∃ M, uniform_shift_bound_section_bundle_quotient σ P P' N M ∧ σ (std_add_char_zmod N) = std_add_char_zmod N ^ M.det.val
def pair_compatibility_modular_forms_core : Prop := ∀ (σ : ℂ ≃+* ℂ) (P Q P' Q' : dual_pair_separation) (X : int_matrix_2x2), no_nontrivial_self_pairs P.τ → perm_preserves_agreement_sets X P.τ Q.τ →
  σ (modular_j_invariant_ratio P.τ) = modular_j_invariant_ratio P'.τ → σ (modular_j_invariant_ratio Q.τ) = modular_j_invariant_ratio Q'.τ → ∃ X', perm_preserves_agreement_sets X' P'.τ Q'.τ ∧ X'.det = X.det ∧
    (primitive X → primitive X') ∧ ∀ N M M', 1 < N → uniform_shift_bound_section_bundle_quotient σ P P' N M → uniform_shift_bound_section_bundle_quotient σ Q Q' N M' →
      subgroup_map N X' * M = M' * subgroup_map N X ∨ subgroup_map N X' * M = -(M' * subgroup_map N X)

def Ext : Prop := ∀ (K : Type) [Field K] [NumberField K] (ι : K →+* ℂ),
  (∀ ι' : K →+* ℂ, ∃ σ : ℂ ≃+* ℂ, ∀ x, σ (ι x) = ι' x) ∧
    ∀ z, (∀ σ : ℂ ≃+* ℂ, (∀ x, σ (ι x) = ι x) → σ z = z) → z ∈ ι.range

def is_g_invariant_measurable {p : ℕ} (σ : ℂ ≃+* ℂ) (τ : ℍ) (φ : mat2_zmod_p p) : Prop :=
  ∃ (P P' : dual_pair_separation) (M : mat2_zmod_p p) (c : ZMod p), P.τ = τ ∧ P'.τ = τ ∧ uniform_shift_bound_section_bundle_quotient σ P P' p M ∧ M * φ = c • (φ * M)
structure good_ordinary_point {p : ℕ} {K : Type} [Field K] (ι : K →+* ℂ) (τ : ℍ) (φ : mat2_zmod_p p) : Prop where
  cm : no_nontrivial_self_pairs τ
  ne : φ ≠ 0
  tr : φ.trace = 0
  fix : ∀ σ : ℂ ≃+* ℂ, (∀ x, σ (ι x) = ι x) → is_g_invariant_measurable σ τ φ
def sup_value (p : ℕ) (X : int_matrix_2x2) : ℕ := ordCompl[p] X.det.natAbs
def squarefree_det_condition (p : ℕ) (τ : ℍ) : Prop := ∀ (t : Fin 3 → ℍ) (X Y Z : int_matrix_2x2), (∀ k, ∃ σ : ℂ ≃+* ℂ, σ (modular_j_invariant_ratio τ) = modular_j_invariant_ratio (t k)) →
  primitive X → primitive Y → primitive Z → perm_preserves_agreement_sets X (t 0) (t 1) → perm_preserves_agreement_sets Y (t 1) (t 2) → perm_preserves_agreement_sets Z (t 0) (t 2) →
  Squarefree (sup_value p X) ∧ sup_value p Z * (sup_value p X).gcd (sup_value p Y) ^ 2 = sup_value p X * sup_value p Y

def special_inverse_set : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (ι : K →+* ℂ) τ (φ : mat2_zmod_p p),
  37 ≤ p → good_ordinary_point ι τ φ → ∃ (τ' : ℍ) (φ' : mat2_zmod_p p), good_ordinary_point ι τ' φ' ∧ φ'.det = φ.det ∧ squarefree_det_condition p τ'
def sum_inverse_fourth_power_bound : Prop := ∀ s : Finset ℕ, (∀ a ∈ s, Squarefree a ∧ ∀ b ∈ s, a * b / a.gcd b ^ 2 ∈ s) →
  ∑ a ∈ s, (a : ℝ) ^ (-1 / 4 : ℝ) ≤ exp (2 * (1 + log s.card) ^ (3 / 4 : ℝ))
def Dual : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (ι : K →+* ℂ) τ (φ : mat2_zmod_p p),
  37 ≤ p → good_ordinary_point ι τ φ → φ.det = 0 → squarefree_det_condition p τ → ∃ (τ' : ℍ) (φ' : mat2_zmod_p p) (X : int_matrix_2x2), good_ordinary_point ι τ' φ' ∧ φ'.det = 0 ∧
    squarefree_det_condition p τ' ∧ perm_preserves_agreement_sets X τ τ' ∧ X.det = p

def height_bound_galois_extension : Prop := ∀ (L K : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field K] [NumberField K] [Algebra K L]
  (b : HeightOneSpectrum (𝓞 L) → ℝ), b.support.Finite →
  (∀ w, residue_char_at_height_one w * (1 + Nat.log (ringChar (𝓞 L ⧸ w.asIdeal)) (finrank ℚ K)) ≤ b w ∨ ∃ t : L, w.valuation L t ≤ 1 ∧
    (∀ σ, valuation_approximately_fixed w σ → σ t = t → ∀ x : K, σ (algebraMap K L x) = algebraMap K L x) ∧
    ∑ᶠ t' ∈ {t' | ∃ σ, valuation_approximately_fixed w σ ∧ σ t = t'}, (valuation_log_at w (t' - t) : ℝ) ≤ b w) → normalized_log_discriminant_modular_forms_core K ≤ weighted_log_norm_sum_modular_forms_core b
def height_bound_nontrivial_galois : Prop := ∀ (L K : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field K] [NumberField K] [Algebra K L],
  {w : HeightOneSpectrum (𝓞 L) | ∃ σ, valuation_approximately_fixed w σ ∧ σ ≠ 1}.Finite ∧
  weighted_log_norm_sum_modular_forms_core (fun w : HeightOneSpectrum (𝓞 L) => if ∃ σ, valuation_approximately_fixed w σ ∧ ∃ x : K, σ (algebraMap K L x) ≠ algebraMap K L x
    then residue_char_at_height_one w else 0) ≤ 2 * normalized_log_discriminant_modular_forms_core K
def ultrafilter_approximation : Prop := ∀ (L : Type) [Field L] [NumberField L], (∀ w : HeightOneSpectrum (𝓞 L), 1 ≤ residue_char_at_height_one w ∧ residue_char_at_height_one w ≤ finrank ℚ L) ∧
  (∀ l : ℕ, l.Prime → weighted_log_norm_sum_modular_forms_core (fun w : HeightOneSpectrum (𝓞 L) => if valuation_log_at w (l : L) = 0 then 0 else residue_char_at_height_one w) = log l) ∧
  (∀ (K : Type) [Field K] [NumberField K] (f : K →+* L) (p : ℕ) (j : K), binomial_poly_def p (f j) = binomial_poly_def p j) ∧
  ∀ (ι : L →+* ℂ) (w : HeightOneSpectrum (𝓞 L)), ∃ O : ValuationSubring ℂ, ∀ x,
    (ι x ∈ O ↔ w.valuation L x ≤ 1) ∧ (ι x ∈ O.nonunits ↔ w.valuation L x < 1)
def local_height : Prop := ∀ l : ℕ, l.Prime → ∃ Ψ : MvPolynomial (Fin 2) ℤ, (∀ k, Ψ.degreeOf k ≤ l) ∧ Ψ.totalDegree < 2 * l ∧
  ∀ (τ : ℍ) (z : ℂ), ∏ B, (z - modular_j_invariant_ratio (farey_transform l B τ)) =
    (z - modular_j_invariant_ratio τ ^ l) * (z ^ l - modular_j_invariant_ratio τ) + l * MvPolynomial.aeval ![modular_j_invariant_ratio τ, z] Ψ
def cross_term_type : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (ι : K →+* ℂ) τ (j : K), 37 ≤ p →
  ι j = modular_j_invariant_ratio τ → (∀ φ : mat2_zmod_p p, good_ordinary_point ι τ φ → φ.det ≠ 0 → p * binomial_poly_def p j ≤ finrank ℚ K * ht j) ∧
    ∀ τ' (j' : K) (X : int_matrix_2x2), ι j' = modular_j_invariant_ratio τ' → perm_preserves_agreement_sets X τ τ' → X.det = p → p * binomial_poly_def p j ≤ finrank ℚ K * (ht j + ht j')

def determinant_weight {p : ℕ} (φ : mat2_zmod_p p) : ℝ := (p : ℝ) ^ (if φ.det = 0 then 1 / 4 else 1 / 2 : ℝ)
def main_height_bound_modular_forms_core_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (ι : K →+* ℂ) (P : dual_pair_separation) (φ : mat2_zmod_p p)
  (j : K), 37 ≤ p → ι j = modular_j_invariant_ratio P.τ → good_ordinary_point ι P.τ φ → squarefree_det_condition p P.τ → finrank ℚ K ≤ p →
  (∀ σ : ℂ ≃+* ℂ, (∀ x, σ (ι x) = ι x) ↔ is_g_invariant_measurable σ P.τ φ ∧ σ P.c₄ = P.c₄ ∧ σ P.c₆ = P.c₆) →
  normalized_log_discriminant_modular_forms_core K ≤ 10 ^ 50 * (finrank ℚ K / determinant_weight φ + exp (2 * (1 + log p) ^ (3 / 4 : ℝ)) / p ^ (1 / 80 : ℝ)) *
    (ht j + log p ^ 3 + binomial_poly_def p j) + 10 * log p * (1 + binomial_poly_def p j)
def weighted_family : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (ι : K →+* ℂ) τ (φ : mat2_zmod_p p)
  (j : K), 37 ≤ p → ι j = modular_j_invariant_ratio τ → good_ordinary_point ι τ φ → squarefree_det_condition p τ →
  determinant_weight φ ^ 2 ≤ 10 ^ 50 * (finrank ℚ K + determinant_weight φ * √(finrank ℚ K)) * (ht j + log p ^ 3 + binomial_poly_def p j) + 100 * normalized_log_discriminant_modular_forms_core K
def elliptic_curve_reduction_property : Prop := ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) [W.IsElliptic] (p : ℕ)
  [Fact p.Prime], 37 ≤ p → elliptic_curve_torsion_height.no_nontrivial_self_pairs W → (elliptic_curve_torsion_height.growth_param_conditions W p → ¬(p : ℤ) ∣ discr F → elliptic_curve_torsion_height.normalization_structure W p) ∧
  (¬elliptic_curve_torsion_height.growth_param_conditions W p ∨ elliptic_curve_torsion_height.modular_forms_eisenstein_galois W p → ∃ (K : Type) (_ : Field K) (_ : NumberField K) (ι : K →+* ℂ) (τ : ℍ) (φ : mat2_zmod_p p),
    finrank ℚ K ≤ 60 * finrank ℚ F ∧ good_ordinary_point ι τ φ ∧ (φ.det = 0 → elliptic_curve_torsion_height.rational_cyclic_torsion W p ∧ ¬elliptic_curve_torsion_height.modular_forms_eisenstein_galois W p))
def prime_sum_bounded_measurable : Prop := ultrafilter_approximation → Ext → frobenius_data_unitary_approximation_setup → elliptic_curve_reduction_property → special_inverse_set → Dual → cross_term_type → main_height_bound_modular_forms_core_3 → weighted_family → elliptic_curve_torsion_height.lifted_basis_structure

end
end modular_forms_core
