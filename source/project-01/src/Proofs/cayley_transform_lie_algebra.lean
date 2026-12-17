import Proofs.adelic_cover_integral_basis
import Proofs.lie_algebra_data

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.Lie
open Matrix Complex
variable {n : ℕ} (L : structure_alt_jac n)

def single_element (R : Type) [CommRing R] (x y : Fin n → R) : Fin n → R := ad L R x *ᵥ y
def Sub {R : Type} [Field R] (U : Submodule R (Fin n → R)) : Prop := ∀ x ∈ U, ∀ y ∈ U, single_element L R x y ∈ U
def is_good_transform {R : Type} [CommRing R] (g : Matrix (Fin n) (Fin n) R) : Prop := IsUnit g ∧ ∀ x, g * ad L R x = ad L R (g *ᵥ x) * g

def neg_j_times_tau (J : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := -(kernel_span_preserved L ℝ * (1 + (2 : ℝ) • ad L ℝ J ^ 2))
def pp (J : Fin n → ℝ) : Submodule ℝ (Fin n → ℝ) := LinearMap.ker (mulVecLin (1 + ad L ℝ J ^ 2))
def ramsey_all_set_countable (J : Fin n → ℝ) : Set (Fin n → ℝ) := {b ∈ pp L J | (neg_j_times_tau L J * (1 - ad L ℝ b ^ 2)).PosDef}
def local_height (J b : Fin n → ℝ) : Fin n → ℝ := ((1 - ad L ℝ b)⁻¹ * (1 + ad L ℝ b)) *ᵥ J
def exists_measurable (J b : Fin n → ℝ) : Fin n → ℂ := aeval_comp_C_eq_algebraMap b + I • aeval_comp_C_eq_algebraMap (single_element L ℝ J b)
def cayley_transform_exponential (x : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ := 1 + ad L ℂ x + (2 : ℂ)⁻¹ • ad L ℂ x ^ 2
structure tangent_space_structure (J b : Fin n → ℝ) {s : ℕ} (t : Fin s → ℝ) (c : Fin s → Fin n → ℝ) : Prop where
  sum : b = ∑ a, t a • c a
  pos : ∀ a, 0 < t a ∧ c a ≠ 0 ∧ c a ∈ pp L J ∧ ad L ℝ (c a) ^ 3 *ᵥ J = ad L ℝ (c a) *ᵥ J
  weight_equiv_negation : ∀ a a', a ≠ a' → single_element L ℝ (c a) (c a') = 0 ∧ single_element L ℝ (c a) (single_element L ℝ (c a') J) = 0
  scale_factor : ∀ ε : Fin s → ℤˣ, let A := ad L ℝ (∑ a, ε a • c a); A * (A ^ 2 - 1) * ((4 : ℝ) • A ^ 2 - 1) = 0
def dense_implies_nonempty_extension : Prop := ∀ n (L : structure_alt_jac n), ∀ J ∈ matrix_factorization_consequence L, ∀ b ∈ pp L J, ∃ (s : ℕ) (t : Fin s → ℝ) (c : Fin s → Fin n → ℝ),
  tangent_space_structure L J b t c ∧ (b ∈ ramsey_all_set_countable L J ↔ ∀ a, t a < 1) ∧ ∀ U, Sub L U → (∀ x ∈ U, single_element L ℝ J x ∈ U) → b ∈ U → ∀ a, c a ∈ U
def main_structural_properties : Prop := ∀ n (L : structure_alt_jac n), ∀ J ∈ matrix_factorization_consequence L, Set.BijOn (local_height L J) (ramsey_all_set_countable L J) (affine_set L J) ∧ Convex ℝ (ramsey_all_set_countable L J) ∧
  Bornology.IsBounded (ramsey_all_set_countable L J) ∧ IsClosed (affine_set L J) ∧ Module.finrank ℝ (pp L J) = 2 * half_rank L J ∧
  (∀ J' ∈ affine_set L J, ∃ Y ∈ pp L J, is_good_transform L (NormedSpace.exp (ad L ℝ Y)) ∧ J' = NormedSpace.exp (ad L ℝ Y) *ᵥ J) ∧
  ∀ b ∈ ramsey_all_set_countable L J, is_good_transform L (cayley_transform_exponential L (exists_measurable L J b)) ∧ (∀ B, matrix_submodule_retraction L J J B → matrix_submodule_retraction L J (local_height L J b) (cayley_transform_exponential L (exists_measurable L J b) * of B)) ∧
    ∀ U, Sub L U → (∀ x ∈ U, single_element L ℝ J x ∈ U) → (local_height L J b - J ∈ U ↔ b ∈ U)
def gaussian_integral_decomposition : Prop := ∀ D : flatness_data, ∀ y ∈ D.X, affine_set D.L y = D.X ∧ pp D.L y = D.pp y ∧ ∀ b ∈ ramsey_all_set_countable D.L y,
  D.co y (local_height D.L y b) = exists_measurable D.L y b ∧ D.periodicity_data_structure (exists_measurable D.L y b) y (local_height D.L y b)
def every_data_has_dense_range : Prop := ∀ n (L : structure_alt_jac n), ∀ J ∈ matrix_factorization_consequence L, ∀ b ∈ ramsey_all_set_countable L J, ∀ s (t : Fin s → ℝ) c, tangent_space_structure L J b t c → ∀ B, matrix_submodule_retraction L J J B →
  ((cayley_transform_exponential L (exists_measurable L J b) * of B)ᴴ * kernel_span_preserved L ℂ * (cayley_transform_exponential L (exists_measurable L J b) * of B)).det =
    (∏ a, (1 - t a ^ 2) ^ (c a ⬝ᵥ kernel_span_preserved L ℝ *ᵥ c a) : ℝ) * ((of B)ᴴ * kernel_span_preserved L ℂ * of B).det
def coefficient_nonvanishing : Prop := ∀ n (L : structure_alt_jac n) (K : Type) [Field K] [CharZero K], (matrix_factorization_consequence L).Nonempty → ∀ U : Submodule K (Fin n → K),
  Sub L U → U ≠ ⊥ → (∀ x ∈ U, IsNilpotent (ad L K x)) → ∃ h : Fin n → K,
    let W := fun k : ℤ => Module.End.eigenspace (mulVecLin (ad L K h)) k
    ⨆ k, W k = ⊤ ∧ U ≤ ⨆ k > 0, W k ∧
      ∀ g, is_good_transform L g → U.map (mulVecLin g) = U → (⨆ k > 0, W k).map (mulVecLin g) = ⨆ k > 0, W k

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ)
inductive weight_lattice_closure (ϖ : ι → ℤ) : (ι → ℤ) → Prop
  | z : weight_lattice_closure ϖ 0
  | s (m : ι → ℤ) (i : ι) : weight_lattice_closure ϖ m → weight_lattice_closure ϖ (m + Pi.single i ((ϖ - m ᵥ* A) i))
def local_solution_data_group_action_analytic_solution (v : ι → ℤ) : Prop := ∃ i m, weight_lattice_closure A (A i) m ∧ v = Pi.single i 1 - m
def dominant_weight_condition (μ : ι → ℤ) : Prop := ∀ v, local_solution_data_group_action_analytic_solution A v → |v ⬝ᵥ μ| ≤ 1
def is_fundamental_weight (ϖ : ι → ℤ) : Prop := ϖ ≠ 0 ∧ dominant_weight_condition Aᵀ ϖ
def W_x_T_l (μ μ' : ι → ℤ) : Prop := ∃ m, weight_lattice_closure Aᵀ μ m ∧ μ' = μ - A *ᵥ m
def paired_orthogonality (ϖ μ : ι → ℤ) : Prop := ∀ m m', weight_lattice_closure A ϖ m → weight_lattice_closure A ϖ m' → (m - m') ⬝ᵥ μ ≤ 1
structure dual_anticommuting_system : Prop where
  two : ∀ i, A i i = 2
  neg : ∀ i j, i ≠ j → A i j ≤ 0
  pos : ∃ d : ι → ℤ, (∀ i, 0 < d i) ∧ (A * diagonal d).PosDef
  con : ∀ S : Set ι, S.Nonempty → (∀ i ∈ S, ∀ j, A i j ≠ 0 → j ∈ S) → S = Set.univ
def Is {r : ℕ} (B : Matrix (Fin r) (Fin r) ℤ) : Prop := ∃ e : ι ≃ Fin r, reindex e e A = B
def Ab (𝓜 : Set (ι → ℤ)) : Prop := ∃ ϖ, is_fundamental_weight A ϖ ∧ ∀ μ ∈ 𝓜, paired_orthogonality A ϖ μ
end
open CartanMatrix in
def root_system_classification_disjunction : Prop := ∀ r (M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ), dual_anticommuting_system M → Is M (A (r + 1)) ∨ Is M (B (r + 1)) ∨ Is M (C (r + 1)) ∨
  (3 ≤ r ∧ Is M (D (r + 1))) ∨ Is M E₆ ∨ Is M E₇ ∨ Is M E₈ ∨ Is M F₄ ∨ Is M G₂
open CartanMatrix in
def abelian_or_exceptional_root_system : Prop := ∀ r (M : Matrix (Fin r) (Fin r) ℤ) (𝓜 : Set (Fin r → ℤ)), dual_anticommuting_system M → (∀ μ ∈ 𝓜, dominant_weight_condition M μ) → (∃ μ ∈ 𝓜, μ ≠ 0) →
  Ab M 𝓜 ∨ Is M E₆ ∨ Is M E₇ ∨ (4 ≤ r ∧ Is M (D r))

def trivial_ad_span_condition (E : IntermediateField ℚ ℂ) : Prop := FiniteDimensional ℚ E ∧ (∃ a ∈ E, a.im ≠ 0) ∧
  ∀ σ : ℂ ≃+* ℂ, ∀ a ∈ E, σ a ∈ E ∧ σ (star a) = star (σ a)
structure root_data_structure (J : Fin n → ℝ) (E : IntermediateField ℚ ℂ) {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ)
    (U : Submodule ℚ (Fin n → ℚ)) where
  e : Fin r → Fin n → ℂ
  f : Fin r → Fin n → ℂ
  c : Fin r → ℂ
  μ : (ℂ ≃+* ℂ) → Fin r → ℤ
  eval_shift_hom : dual_anticommuting_system A ∧ 0 < r
  mem : ∀ i, e i ≠ 0 ∧ (∀ k, e i k ∈ E ∧ f i k ∈ E) ∧ star (e i) = c i • f i
  rel : ∀ i j, single_element L ℂ (single_element L ℂ (e j) (f j)) (e i) = A i j • e i ∧ (i ≠ j → single_element L ℂ (e i) (f j) = 0)
  main_theorem_assembly_3 : ∀ (σ : ℂ ≃+* ℂ) i, single_element L ℂ (aeval_comp_C_eq_algebraMap J) (σ ∘ e i) = (I * μ σ i) • σ ∘ e i
  tor : ∀ (σ : ℂ ≃+* ℂ) i j, single_element L ℂ (σ ∘ single_element L ℂ (e i) (f i)) (single_element L ℂ (e j) (f j)) = 0
  gen : IsLeast {W : Submodule ℂ (Fin n → ℂ) | Sub L W ∧ ∀ (σ : ℂ ≃+* ℂ) i, σ ∘ e i ∈ W}
    (Submodule.span ℂ ((fun (x : Fin n → ℚ) k => (x k : ℂ)) '' U))
  witt_ideal : ∀ W : Submodule ℂ (Fin n → ℂ), Sub L W → (∀ i, e i ∈ W ∧ f i ∈ W) → ∀ (σ : ℂ ≃+* ℂ) i j,
    single_element L ℂ (σ ∘ e i) (e j) ∈ W
variable {L}
def root_data_structure.normalization_structure {J E r U} {A : Matrix (Fin r) (Fin r) ℤ} (P : root_data_structure L J E A U) : Prop := ∀ σ : ℂ ≃+* ℂ,
  (∀ a ∈ E, star a = a → σ a = a) ∨ ∀ i j, single_element L ℂ (σ ∘ P.e i) (P.e j) = 0 ∧ single_element L ℂ (σ ∘ P.e i) (P.f j) = 0
variable (L)
def finite_dg_structure : Prop := 0 < n ∧ ∀ U : Submodule ℚ (Fin n → ℚ), (∀ x, ∀ y ∈ U, single_element L ℚ x y ∈ U) → U = ⊥ ∨ U = ⊤
def padic_data {m : ℕ} (L' : structure_alt_jac m) (φ : Matrix (Fin n) (Fin m) ℤ) : Prop :=
  φ.rank = m ∧ ∀ x, φ * ad L' ℤ x = ad L ℤ (φ *ᵥ x) * φ
def int_matrix_to_real_lie_algebra_foundations {a b : Type} (φ : Matrix a b ℤ) : Matrix a b ℝ := φ.map Int.cast
def existence_of_root_data_with_weight : Prop := ∀ n (L : structure_alt_jac n), ∀ J ∈ matrix_factorization_consequence L, finite_dg_structure L → ∃ J' ∈ affine_set L J, ∃ E r A, trivial_ad_span_condition E ∧
  ∃ P : root_data_structure L J' E (r := r) A ⊤, ∀ σ, dominant_weight_condition A (P.μ σ)
def field_extension_lift_root_data : Prop := ∀ m (L' : structure_alt_jac m), ∀ J' ∈ matrix_factorization_consequence L', ∀ E' r A (P' : root_data_structure L' J' E' (r := r) A ⊤) E, trivial_ad_span_condition E' → trivial_ad_span_condition E → E' ≤ E →
  ∃ (n : ℕ) (L : structure_alt_jac n) (φ : Matrix (Fin n) (Fin m) ℤ), padic_data L L' φ ∧ int_matrix_to_real_lie_algebra_foundations φ *ᵥ J' ∈ matrix_factorization_consequence L ∧
    ∃ P : root_data_structure L (int_matrix_to_real_lie_algebra_foundations φ *ᵥ J') E A ⊤, P.normalization_structure ∧ P.μ = P'.μ
def weight_extension_under_galois : Prop := ∀ n (L : structure_alt_jac n), ∀ J ∈ matrix_factorization_consequence L, ∀ E r A (P : root_data_structure L J E (r := r) A ⊤), trivial_ad_span_condition E → P.normalization_structure →
  ∀ μ : (ℂ ≃+* ℂ) → Fin r → ℤ, (∀ σ, W_x_T_l A (P.μ σ) (μ σ)) → (∀ σ σ', (∀ a ∈ E, σ' a = star (σ a)) → μ σ' = -μ σ) →
    ∃ J' ∈ affine_set L J, ∃ P' : root_data_structure L J' E A ⊤, P'.normalization_structure ∧ P'.μ = μ
def iteration_data_exists : Prop := ∀ n (L : structure_alt_jac n), ∀ J ∈ matrix_factorization_consequence L, ∀ E r A (P : root_data_structure L J E (r := r) A ⊤), trivial_ad_span_condition E →
  ((J = 0 ∨ Ab A (Set.range P.μ)) ↔ ∃ g m, Nonempty (automorphic_forms_lie_algebra.abelian_variety_data L J g m))
structure skew_product_data (J : Fin n → ℝ) (E : IntermediateField ℚ ℂ) (U : Submodule ℚ (Fin n → ℚ)) : Prop where
  sum_inl_extension : ∃ (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (P : root_data_structure L J E A U), 3 ≤ r ∧ P.normalization_structure ∧ Ab A (Set.range P.μ) ∧
    ∃ σ v w, local_solution_data_group_action_analytic_solution A v ∧ local_solution_data_group_action_analytic_solution A w ∧ v ⬝ᵥ P.μ σ = 1 ∧ w ⬝ᵥ P.μ σ = 1 ∧ v ≠ w ∧ ¬ local_solution_data_group_action_analytic_solution A (v - w)
  inv : ∃ t : Matrix (Fin n) (Fin n) ℚ, is_good_transform L t ∧ t * t = 1 ∧ (∀ x ∈ U, t *ᵥ x = x) ∧ ∀ x ∈ affine_set L J,
    t.map (Rat.cast : ℚ → ℝ) *ᵥ x = x ↔ x - J ∈ Submodule.span ℝ ((fun (y : Fin n → ℚ) k => (y k : ℝ)) '' U)
def non_abelian_decomposition_property : Prop := ∀ n (L : structure_alt_jac n), ∀ J ∈ matrix_factorization_consequence L, ∀ E r A (P : root_data_structure L J E (r := r) A ⊤), trivial_ad_span_condition E → P.normalization_structure → J ≠ 0 →
  ¬ Ab A (Set.range P.μ) → ∃ J' ∈ affine_set L J, ∃ U₁ U₂, skew_product_data L J' E U₁ ∧ skew_product_data L J' E U₂ ∧ ∃ y, single_element L ℝ y J' = 0 ∧
    let S := fun U : Submodule ℚ (Fin n → ℚ) => Submodule.span ℝ ((fun (x : Fin n → ℚ) k => (x k : ℝ)) '' U)
    pp L J' ≤ S U₁ ⊔ (S U₂).map (mulVecLin (NormedSpace.exp (ad L ℝ y)))
def subalgebra_projection_property : Prop := ∀ n (L : structure_alt_jac n), ∀ J ∈ matrix_factorization_consequence L, ∀ E r A U (P : root_data_structure L J E (r := r) A U), trivial_ad_span_condition E →
  ∃ (m : ℕ) (L' : structure_alt_jac m) (φ : Matrix (Fin n) (Fin m) ℤ), ∃ J' ∈ matrix_factorization_consequence L', padic_data L L' φ ∧ ad L ℝ (J - int_matrix_to_real_lie_algebra_foundations φ *ᵥ J') * int_matrix_to_real_lie_algebra_foundations φ = 0 ∧
    (∀ x, mv_poly_zero_coeff x ∈ U ↔ ∃ y, x = φ *ᵥ y) ∧ (fun y => J + int_matrix_to_real_lie_algebra_foundations φ *ᵥ (y - J')) '' affine_set L' J' = {x ∈ affine_set L J | x - J ∈ real_span_lie U} ∧
    (∃ q : ℚ, 0 < q ∧ (int_matrix_to_real_lie_algebra_foundations φ)ᵀ * kernel_span_preserved L ℝ * int_matrix_to_real_lie_algebra_foundations φ = q • kernel_span_preserved L' ℝ) ∧ ∃ P' : root_data_structure L' J' E A ⊤, P'.μ = P.μ ∧ (P.normalization_structure → P'.normalization_structure)

section
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {H : LieSubalgebra ℂ 𝔤} {r : ℕ} (b : LieAlgebra.Basis (Fin r) H)
def holds_operator_norm_indicator_properties (x : 𝔤) : Submodule ℂ 𝔤 := ⨆ k : ℤ, Module.End.eigenspace (LieAlgebra.ad ℂ 𝔤 x) k
def sl3_generators (𝔥 : LieSubalgebra ℂ 𝔤) : Set (Fin r → ℤ) := {μ | dominant_weight_condition b.A μ ∧ ∃ x ∈ 𝔥 ⊓ H, ∀ i, ⁅x, b.e i⁆ = μ i • b.e i}
def GoodValuationFamily (H 𝔥 : LieSubalgebra ℂ 𝔤) : Prop := (∀ x ∈ 𝔥, (∀ y ∈ 𝔥, killingForm ℂ 𝔤 x y = 0) → x = 0) ∧
  (∀ x ∈ 𝔥, (∀ y ∈ 𝔥 ⊓ H, ⁅x, y⁆ = 0) → x ∈ H) ∧ (𝔥 ⊓ H).toSubmodule ≤ Submodule.span ℂ {x ∈ 𝔥 ⊓ H | holds_operator_norm_indicator_properties x = ⊤}
end
def universally_quantified_basis_property (P : ∀ {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {H : LieSubalgebra ℂ 𝔤} {r : ℕ}, LieAlgebra.Basis (Fin r) H → Prop) :
    Prop := ∀ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤] [LieAlgebra.IsSimple ℂ 𝔤] (H : LieSubalgebra ℂ 𝔤) r
  (b : LieAlgebra.Basis (Fin r) H), P b
def main_inductive_step_property : Prop := universally_quantified_basis_property fun {𝔤 _ _ H _} b => ∀ 𝔥, GoodValuationFamily H 𝔥 → 𝔥 ≠ ⊤ → (∃ μ ∈ sl3_generators b 𝔥, μ ≠ 0) → ¬ Ab b.A (sl3_generators b 𝔥) →
  ∃ x ∈ 𝔥 ⊓ H, holds_operator_norm_indicator_properties x ≠ ⊤ ∧ ∃ 𝔰 : LieSubalgebra ℂ 𝔤, 𝔰 ≠ ⊥ ∧ LieAlgebra.IsKilling ℂ 𝔰 ∧ 𝔥 ≤ 𝔰.normalizer ∧ 𝔰.toSubmodule ≤ holds_operator_norm_indicator_properties x
def exists_reduction_family : Prop := universally_quantified_basis_property fun {𝔤 _ _ _ r} b => ∀ ϖ, is_fundamental_weight b.A ϖ → ∃ (s : Finset (Fin r → ℤ)) (ρ : 𝔤 →ₗ[ℂ] Matrix s s ℂ),
  (∀ m, m ∈ s ↔ weight_lattice_closure b.A ϖ m) ∧ (∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x) ∧ ∀ i,
    ρ (b.e i) = (of fun m m' : s => if m'.1 = m.1 + Pi.single i 1 then 1 else 0) ∧ ρ (b.f i) = (ρ (b.e i))ᵀ

def matrix_split_data : Prop := ∃ S : Set (Fin n), (∀ i ∈ S, (L.c i).IsDiag) ∧ ∀ j, j ∈ S ↔ ∀ i ∈ S, L.c i j j = 0
def uniform_reduction_to_diagonal : Prop := ∀ n, ∃ (c : ℕ) (𝒮 : Set (structure_alt_jac n)), 𝒮.Finite ∧ (∀ L₀ ∈ 𝒮, matrix_split_data L₀) ∧
  ∀ (R : Type) [CommRing R] [IsDomain R] [HenselianLocalRing R] [IsAlgClosed (IsLocalRing.ResidueField R)],
    IsUnit (c.factorial : R) → ∀ C : Fin n → Matrix (Fin n) (Fin n) R, (∀ i j k, C i k j = -C j k i) →
      (∀ i j, C i * C j - C j * C i = ∑ k, C i k j • C k) → IsUnit (of fun i j => (C i * C j).trace).det →
        ∃ L₀ ∈ 𝒮, ∃ P : Matrix (Fin n) (Fin n) R, IsUnit P ∧ ∀ x, P * ad L₀ R x = (∑ k, (P *ᵥ x) k • C k) * P

end almost_complex_lattice_automorphic.Lie
