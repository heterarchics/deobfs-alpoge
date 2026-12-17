import Proofs.adelic_cover_integral_basis
import Proofs.lie_algebra_data

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.Lie
open Matrix Complex
variable {n : ℕ} (L : structure_alt_jac n)

def commutator_x (R : Type) [CommRing R] (x y : Fin n → R) : Fin n → R := ad L R x *ᵥ y
def Sub {R : Type} [Field R] (U : Submodule R (Fin n → R)) : Prop := ∀ x ∈ U, ∀ y ∈ U, commutator_x L R x y ∈ U
def is_good_transform {R : Type} [CommRing R] (g : Matrix (Fin n) (Fin n) R) : Prop := IsUnit g ∧ ∀ x, g * ad L R x = ad L R (g *ᵥ x) * g

def neg_j_times_tau (J : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := -(transpose_relation L ℝ * (1 + (2 : ℝ) • ad L ℝ J ^ 2))
def pp (J : Fin n → ℝ) : Submodule ℝ (Fin n → ℝ) := LinearMap.ker (mulVecLin (1 + ad L ℝ J ^ 2))
def ramsey_countable_set_all (J : Fin n → ℝ) : Set (Fin n → ℝ) := {b ∈ pp L J | (neg_j_times_tau L J * (1 - ad L ℝ b ^ 2)).PosDef}
def epsilon_lift (J b : Fin n → ℝ) : Fin n → ℝ := ((1 - ad L ℝ b)⁻¹ * (1 + ad L ℝ b)) *ᵥ J
def evaluated_family_in_kernel (J b : Fin n → ℝ) : Fin n → ℂ := unit_conjugate b + I • unit_conjugate (commutator_x L ℝ J b)
def nat_mul_exp_sub_one_le (x : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ := 1 + ad L ℂ x + (2 : ℂ)⁻¹ • ad L ℂ x ^ 2
structure symplectic_change_of_basis (J b : Fin n → ℝ) {s : ℕ} (t : Fin s → ℝ) (c : Fin s → Fin n → ℝ) : Prop where
  sum : b = ∑ a, t a • c a
  pos : ∀ a, 0 < t a ∧ c a ≠ 0 ∧ c a ∈ pp L J ∧ ad L ℝ (c a) ^ 3 *ᵥ J = ad L ℝ (c a) *ᵥ J
  weight_equiv_negation : ∀ a a', a ≠ a' → commutator_x L ℝ (c a) (c a') = 0 ∧ commutator_x L ℝ (c a) (commutator_x L ℝ (c a') J) = 0
  scale_factor : ∀ ε : Fin s → ℤˣ, let A := ad L ℝ (∑ a, ε a • c a); A * (A ^ 2 - 1) * ((4 : ℝ) • A ^ 2 - 1) = 0
def analytic_torsor_property : Prop := ∀ n (L : structure_alt_jac n), ∀ J ∈ special_mu_set L, ∀ b ∈ pp L J, ∃ (s : ℕ) (t : Fin s → ℝ) (c : Fin s → Fin n → ℝ),
  symplectic_change_of_basis L J b t c ∧ (b ∈ ramsey_countable_set_all L J ↔ ∀ a, t a < 1) ∧ ∀ U, Sub L U → (∀ x ∈ U, commutator_x L ℝ J x ∈ U) → b ∈ U → ∀ a, c a ∈ U
def main_structural_properties : Prop := ∀ n (L : structure_alt_jac n), ∀ J ∈ special_mu_set L, Set.BijOn (epsilon_lift L J) (ramsey_countable_set_all L J) (affine_set L J) ∧ Convex ℝ (ramsey_countable_set_all L J) ∧
  Bornology.IsBounded (ramsey_countable_set_all L J) ∧ IsClosed (affine_set L J) ∧ Module.finrank ℝ (pp L J) = 2 * good_dim L J ∧
  (∀ J' ∈ affine_set L J, ∃ Y ∈ pp L J, is_good_transform L (NormedSpace.exp (ad L ℝ Y)) ∧ J' = NormedSpace.exp (ad L ℝ Y) *ᵥ J) ∧
  ∀ b ∈ ramsey_countable_set_all L J, is_good_transform L (nat_mul_exp_sub_one_le L (evaluated_family_in_kernel L J b)) ∧ (∀ B, matrix_factorization_of_submodule L J J B → matrix_factorization_of_submodule L J (epsilon_lift L J b) (nat_mul_exp_sub_one_le L (evaluated_family_in_kernel L J b) * of B)) ∧
    ∀ U, Sub L U → (∀ x ∈ U, commutator_x L ℝ J x ∈ U) → (epsilon_lift L J b - J ∈ U ↔ b ∈ U)
def coefficient_integral_formula : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∀ y ∈ D.X, affine_set D.L y = D.X ∧ pp D.L y = D.pp y ∧ ∀ b ∈ ramsey_countable_set_all D.L y,
  D.co y (epsilon_lift D.L y b) = evaluated_family_in_kernel D.L y b ∧ D.structure_morphism_data (evaluated_family_in_kernel D.L y b) y (epsilon_lift D.L y b)
def m_def_14 : Prop := ∀ n (L : structure_alt_jac n), ∀ J ∈ special_mu_set L, ∀ b ∈ ramsey_countable_set_all L J, ∀ s (t : Fin s → ℝ) c, symplectic_change_of_basis L J b t c → ∀ B, matrix_factorization_of_submodule L J J B →
  ((nat_mul_exp_sub_one_le L (evaluated_family_in_kernel L J b) * of B)ᴴ * transpose_relation L ℂ * (nat_mul_exp_sub_one_le L (evaluated_family_in_kernel L J b) * of B)).det =
    (∏ a, (1 - t a ^ 2) ^ (c a ⬝ᵥ transpose_relation L ℝ *ᵥ c a) : ℝ) * ((of B)ᴴ * transpose_relation L ℂ * of B).det
def auxiliary_system_transfer : Prop := ∀ n (L : structure_alt_jac n) (K : Type) [Field K] [CharZero K], (special_mu_set L).Nonempty → ∀ U : Submodule K (Fin n → K),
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
def paired_relation_structure (ϖ μ : ι → ℤ) : Prop := ∀ m m', weight_lattice_closure A ϖ m → weight_lattice_closure A ϖ m' → (m - m') ⬝ᵥ μ ≤ 1
structure finite_type_cartan_matrix : Prop where
  two : ∀ i, A i i = 2
  neg : ∀ i j, i ≠ j → A i j ≤ 0
  pos : ∃ d : ι → ℤ, (∀ i, 0 < d i) ∧ (A * diagonal d).PosDef
  con : ∀ S : Set ι, S.Nonempty → (∀ i ∈ S, ∀ j, A i j ≠ 0 → j ∈ S) → S = Set.univ
def Is {r : ℕ} (B : Matrix (Fin r) (Fin r) ℤ) : Prop := ∃ e : ι ≃ Fin r, reindex e e A = B
def Ab (𝓜 : Set (ι → ℤ)) : Prop := ∃ ϖ, is_fundamental_weight A ϖ ∧ ∀ μ ∈ 𝓜, paired_relation_structure A ϖ μ
end
open CartanMatrix in
def root_system_classification_disjunction : Prop := ∀ r (M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ), finite_type_cartan_matrix M → Is M (A (r + 1)) ∨ Is M (B (r + 1)) ∨ Is M (C (r + 1)) ∨
  (3 ≤ r ∧ Is M (D (r + 1))) ∨ Is M E₆ ∨ Is M E₇ ∨ Is M E₈ ∨ Is M F₄ ∨ Is M G₂
open CartanMatrix in
def abelian_or_exceptional_root_system : Prop := ∀ r (M : Matrix (Fin r) (Fin r) ℤ) (𝓜 : Set (Fin r → ℤ)), finite_type_cartan_matrix M → (∀ μ ∈ 𝓜, dominant_weight_condition M μ) → (∃ μ ∈ 𝓜, μ ≠ 0) →
  Ab M 𝓜 ∨ Is M E₆ ∨ Is M E₇ ∨ (4 ≤ r ∧ Is M (D r))

def matrix_entrywise_bounded_analytic (E : IntermediateField ℚ ℂ) : Prop := FiniteDimensional ℚ E ∧ (∃ a ∈ E, a.im ≠ 0) ∧
  ∀ σ : ℂ ≃+* ℂ, ∀ a ∈ E, σ a ∈ E ∧ σ (star a) = star (σ a)
structure root_data_structure (J : Fin n → ℝ) (E : IntermediateField ℚ ℂ) {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ)
    (U : Submodule ℚ (Fin n → ℚ)) where
  e : Fin r → Fin n → ℂ
  f : Fin r → Fin n → ℂ
  c : Fin r → ℂ
  μ : (ℂ ≃+* ℂ) → Fin r → ℤ
  eval_shift_hom : finite_type_cartan_matrix A ∧ 0 < r
  mem : ∀ i, e i ≠ 0 ∧ (∀ k, e i k ∈ E ∧ f i k ∈ E) ∧ star (e i) = c i • f i
  rel : ∀ i j, commutator_x L ℂ (commutator_x L ℂ (e j) (f j)) (e i) = A i j • e i ∧ (i ≠ j → commutator_x L ℂ (e i) (f j) = 0)
  eigenvalue_equation_for_P_e : ∀ (σ : ℂ ≃+* ℂ) i, commutator_x L ℂ (unit_conjugate J) (σ ∘ e i) = (I * μ σ i) • σ ∘ e i
  tor : ∀ (σ : ℂ ≃+* ℂ) i j, commutator_x L ℂ (σ ∘ commutator_x L ℂ (e i) (f i)) (commutator_x L ℂ (e j) (f j)) = 0
  gen : IsLeast {W : Submodule ℂ (Fin n → ℂ) | Sub L W ∧ ∀ (σ : ℂ ≃+* ℂ) i, σ ∘ e i ∈ W}
    (Submodule.span ℂ ((fun (x : Fin n → ℚ) k => (x k : ℂ)) '' U))
  witt_ideal : ∀ W : Submodule ℂ (Fin n → ℂ), Sub L W → (∀ i, e i ∈ W ∧ f i ∈ W) → ∀ (σ : ℂ ≃+* ℂ) i j,
    commutator_x L ℂ (σ ∘ e i) (e j) ∈ W
variable {L}
def root_data_structure.normalization_structure {J E r U} {A : Matrix (Fin r) (Fin r) ℤ} (P : root_data_structure L J E A U) : Prop := ∀ σ : ℂ ≃+* ℂ,
  (∀ a ∈ E, star a = a → σ a = a) ∨ ∀ i j, commutator_x L ℂ (σ ∘ P.e i) (P.e j) = 0 ∧ commutator_x L ℂ (σ ∘ P.e i) (P.f j) = 0
variable (L)
def finite_dg_structure : Prop := 0 < n ∧ ∀ U : Submodule ℚ (Fin n → ℚ), (∀ x, ∀ y ∈ U, commutator_x L ℚ x y ∈ U) → U = ⊥ ∨ U = ⊤
def embedding_data_automorphic_transfer_framework {m : ℕ} (L' : structure_alt_jac m) (φ : Matrix (Fin n) (Fin m) ℤ) : Prop :=
  φ.rank = m ∧ ∀ x, φ * ad L' ℤ x = ad L ℤ (φ *ᵥ x) * φ
def delta_to_real_matrix {a b : Type} (φ : Matrix a b ℤ) : Matrix a b ℝ := φ.map Int.cast
def coefficient_valuation_transfer : Prop := ∀ n (L : structure_alt_jac n), ∀ J ∈ special_mu_set L, finite_dg_structure L → ∃ J' ∈ affine_set L J, ∃ E r A, matrix_entrywise_bounded_analytic E ∧
  ∃ P : root_data_structure L J' E (r := r) A ⊤, ∀ σ, dominant_weight_condition A (P.μ σ)
def algebra_extension_step : Prop := ∀ m (L' : structure_alt_jac m), ∀ J' ∈ special_mu_set L', ∀ E' r A (P' : root_data_structure L' J' E' (r := r) A ⊤) E, matrix_entrywise_bounded_analytic E' → matrix_entrywise_bounded_analytic E → E' ≤ E →
  ∃ (n : ℕ) (L : structure_alt_jac n) (φ : Matrix (Fin n) (Fin m) ℤ), embedding_data_automorphic_transfer_framework L L' φ ∧ delta_to_real_matrix φ *ᵥ J' ∈ special_mu_set L ∧
    ∃ P : root_data_structure L (delta_to_real_matrix φ *ᵥ J') E A ⊤, P.normalization_structure ∧ P.μ = P'.μ
def conjugate_symmetry_step : Prop := ∀ n (L : structure_alt_jac n), ∀ J ∈ special_mu_set L, ∀ E r A (P : root_data_structure L J E (r := r) A ⊤), matrix_entrywise_bounded_analytic E → P.normalization_structure →
  ∀ μ : (ℂ ≃+* ℂ) → Fin r → ℤ, (∀ σ, W_x_T_l A (P.μ σ) (μ σ)) → (∀ σ σ', (∀ a ∈ E, σ' a = star (σ a)) → μ σ' = -μ σ) →
    ∃ J' ∈ affine_set L J, ∃ P' : root_data_structure L J' E A ⊤, P'.normalization_structure ∧ P'.μ = μ
def function_growth_property : Prop := ∀ n (L : structure_alt_jac n), ∀ J ∈ special_mu_set L, ∀ E r A (P : root_data_structure L J E (r := r) A ⊤), matrix_entrywise_bounded_analytic E →
  ((J = 0 ∨ Ab A (Set.range P.μ)) ↔ ∃ g m, Nonempty (automorphic_forms_lie_algebra.group_action_separation_structure L J g m))
structure torus_chart_compatibility (J : Fin n → ℝ) (E : IntermediateField ℚ ℂ) (U : Submodule ℚ (Fin n → ℚ)) : Prop where
  linear_form_in_ideal : ∃ (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (P : root_data_structure L J E A U), 3 ≤ r ∧ P.normalization_structure ∧ Ab A (Set.range P.μ) ∧
    ∃ σ v w, local_solution_data_group_action_analytic_solution A v ∧ local_solution_data_group_action_analytic_solution A w ∧ v ⬝ᵥ P.μ σ = 1 ∧ w ⬝ᵥ P.μ σ = 1 ∧ v ≠ w ∧ ¬ local_solution_data_group_action_analytic_solution A (v - w)
  inv : ∃ t : Matrix (Fin n) (Fin n) ℚ, is_good_transform L t ∧ t * t = 1 ∧ (∀ x ∈ U, t *ᵥ x = x) ∧ ∀ x ∈ affine_set L J,
    t.map (Rat.cast : ℚ → ℝ) *ᵥ x = x ↔ x - J ∈ Submodule.span ℝ ((fun (y : Fin n → ℚ) k => (y k : ℝ)) '' U)
def all_decomposable : Prop := ∀ n (L : structure_alt_jac n), ∀ J ∈ special_mu_set L, ∀ E r A (P : root_data_structure L J E (r := r) A ⊤), matrix_entrywise_bounded_analytic E → P.normalization_structure → J ≠ 0 →
  ¬ Ab A (Set.range P.μ) → ∃ J' ∈ affine_set L J, ∃ U₁ U₂, torus_chart_compatibility L J' E U₁ ∧ torus_chart_compatibility L J' E U₂ ∧ ∃ y, commutator_x L ℝ y J' = 0 ∧
    let S := fun U : Submodule ℚ (Fin n → ℚ) => Submodule.span ℝ ((fun (x : Fin n → ℚ) k => (x k : ℝ)) '' U)
    pp L J' ≤ S U₁ ⊔ (S U₂).map (mulVecLin (NormedSpace.exp (ad L ℝ y)))
def subalgebra_projection_property : Prop := ∀ n (L : structure_alt_jac n), ∀ J ∈ special_mu_set L, ∀ E r A U (P : root_data_structure L J E (r := r) A U), matrix_entrywise_bounded_analytic E →
  ∃ (m : ℕ) (L' : structure_alt_jac m) (φ : Matrix (Fin n) (Fin m) ℤ), ∃ J' ∈ special_mu_set L', embedding_data_automorphic_transfer_framework L L' φ ∧ ad L ℝ (J - delta_to_real_matrix φ *ᵥ J') * delta_to_real_matrix φ = 0 ∧
    (∀ x, cast_vec_int_to_rat x ∈ U ↔ ∃ y, x = φ *ᵥ y) ∧ (fun y => J + delta_to_real_matrix φ *ᵥ (y - J')) '' affine_set L' J' = {x ∈ affine_set L J | x - J ∈ real_span_lie U} ∧
    (∃ q : ℚ, 0 < q ∧ (delta_to_real_matrix φ)ᵀ * transpose_relation L ℝ * delta_to_real_matrix φ = q • transpose_relation L' ℝ) ∧ ∃ P' : root_data_structure L' J' E A ⊤, P'.μ = P.μ ∧ (P.normalization_structure → P'.normalization_structure)

section
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {H : LieSubalgebra ℂ 𝔤} {r : ℕ} (b : LieAlgebra.Basis (Fin r) H)
def span_implies (x : 𝔤) : Submodule ℂ 𝔤 := ⨆ k : ℤ, Module.End.eigenspace (LieAlgebra.ad ℂ 𝔤 x) k
def onepoint_image_finset_probabilistic_independence_bounds (𝔥 : LieSubalgebra ℂ 𝔤) : Set (Fin r → ℤ) := {μ | dominant_weight_condition b.A μ ∧ ∃ x ∈ 𝔥 ⊓ H, ∀ i, ⁅x, b.e i⁆ = μ i • b.e i}
def approximable_by_witness (H 𝔥 : LieSubalgebra ℂ 𝔤) : Prop := (∀ x ∈ 𝔥, (∀ y ∈ 𝔥, killingForm ℂ 𝔤 x y = 0) → x = 0) ∧
  (∀ x ∈ 𝔥, (∀ y ∈ 𝔥 ⊓ H, ⁅x, y⁆ = 0) → x ∈ H) ∧ (𝔥 ⊓ H).toSubmodule ≤ Submodule.span ℂ {x ∈ 𝔥 ⊓ H | span_implies x = ⊤}
end
def universal_frame_implication (P : ∀ {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {H : LieSubalgebra ℂ 𝔤} {r : ℕ}, LieAlgebra.Basis (Fin r) H → Prop) :
    Prop := ∀ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤] [LieAlgebra.IsSimple ℂ 𝔤] (H : LieSubalgebra ℂ 𝔤) r
  (b : LieAlgebra.Basis (Fin r) H), P b
def main_inductive_step_property : Prop := universal_frame_implication fun {𝔤 _ _ H _} b => ∀ 𝔥, approximable_by_witness H 𝔥 → 𝔥 ≠ ⊤ → (∃ μ ∈ onepoint_image_finset_probabilistic_independence_bounds b 𝔥, μ ≠ 0) → ¬ Ab b.A (onepoint_image_finset_probabilistic_independence_bounds b 𝔥) →
  ∃ x ∈ 𝔥 ⊓ H, span_implies x ≠ ⊤ ∧ ∃ 𝔰 : LieSubalgebra ℂ 𝔤, 𝔰 ≠ ⊥ ∧ LieAlgebra.IsKilling ℂ 𝔰 ∧ 𝔥 ≤ 𝔰.normalizer ∧ 𝔰.toSubmodule ≤ span_implies x
def m_property : Prop := universal_frame_implication fun {𝔤 _ _ _ r} b => ∀ ϖ, is_fundamental_weight b.A ϖ → ∃ (s : Finset (Fin r → ℤ)) (ρ : 𝔤 →ₗ[ℂ] Matrix s s ℂ),
  (∀ m, m ∈ s ↔ weight_lattice_closure b.A ϖ m) ∧ (∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x) ∧ ∀ i,
    ρ (b.e i) = (of fun m m' : s => if m'.1 = m.1 + Pi.single i 1 then 1 else 0) ∧ ρ (b.f i) = (ρ (b.e i))ᵀ

def matrix_split_data : Prop := ∃ S : Set (Fin n), (∀ i ∈ S, (L.c i).IsDiag) ∧ ∀ j, j ∈ S ↔ ∀ i ∈ S, L.c i j j = 0
def prop_canonical_bound : Prop := ∀ n, ∃ (c : ℕ) (𝒮 : Set (structure_alt_jac n)), 𝒮.Finite ∧ (∀ L₀ ∈ 𝒮, matrix_split_data L₀) ∧
  ∀ (R : Type) [CommRing R] [IsDomain R] [HenselianLocalRing R] [IsAlgClosed (IsLocalRing.ResidueField R)],
    IsUnit (c.factorial : R) → ∀ C : Fin n → Matrix (Fin n) (Fin n) R, (∀ i j k, C i k j = -C j k i) →
      (∀ i j, C i * C j - C j * C i = ∑ k, C i k j • C k) → IsUnit (of fun i j => (C i * C j).trace).det →
        ∃ L₀ ∈ 𝒮, ∃ P : Matrix (Fin n) (Fin n) R, IsUnit P ∧ ∀ x, P * ad L₀ R x = (∑ k, (P *ᵥ x) k • C k) * P

end almost_complex_lattice_automorphic.Lie
