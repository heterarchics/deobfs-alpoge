import Proofs.spectral_sl2_triple

noncomputable section

open Filter Topology Asymptotics Metric UniformSpace Complex
open Matrix hiding vec
open scoped InnerProductSpace
open derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic

namespace ideal_saturation_main_theorems.spectral_sl2_analytic

structure operator_data_spectral_sl2_analytic (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] where
  n : ℕ
  d : Module.End ℂ S
  (N L Λ h : S →L[ℂ] S)

variable {S S₀ : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [NormedAddCommGroup S₀] [InnerProductSpace ℂ S₀]

abbrev to_end (X : S →L[ℂ] S) : Module.End ℂ S := X.toLinearMap

namespace operator_data_spectral_sl2_analytic
variable (P : operator_data_spectral_sl2_analytic S)

def T : S →L[ℂ] S := P.N + I • (P.L - P.Λ)
def σ : S →L[ℂ] S := sign_of_bool P.n P.T
def Q (u v : S) : ℂ := ⟪u, P.σ v⟫_ℂ
def commutator_N_d : Module.End ℂ S := to_end P.N * P.d - P.d * to_end P.N
def d_plus : Module.End ℂ S := (1 / 2 : ℂ) • (P.d + P.commutator_N_d)
def d_minus : Module.End ℂ S := (1 / 2 : ℂ) • (P.d - P.commutator_N_d)
def d' : Module.End ℂ S := -(to_end P.σ * P.d * to_end P.σ)
def neg_composite_sigma_hodge_spectral_operators_and_structures_2 : Module.End ℂ S := -(to_end P.σ * P.d_minus * to_end P.σ)
def neg_composite_sigma_hodge_spectral_operators_and_structures_3 : Module.End ℂ S := -(to_end P.σ * P.d_plus * to_end P.σ)
def adjoin_algebraic_of_algebraically_independent : Subalgebra ℂ (S →L[ℂ] S) := Algebra.adjoin ℂ {P.N, P.L, P.Λ}

structure hodge_structure_props : Prop where
  sl : sl2_triple_structure_spectral_sl2_analytic P.L P.Λ P.h
  commute_p_n_p_l : Commute P.N P.L
  commute_p_lambda : Commute P.N P.Λ
  subring_of_pairs : is_nodal_root P.n P.T
  weight_split : auxiliary_data_transcendence_bounded_freeness (to_end P.N) (to_end P.N)
  weight_split_data : auxiliary_data_transcendence_bounded_freeness (to_end P.L) (to_end P.Λ)
  sq : P.d * P.d = 0
  unique_min_weight_coeff : Commute (to_end P.L) P.d
  hd : weight_data (to_end P.h) P.d 1
  good_data_structure_homogeneous_approximation_4 : to_end P.N * P.commutator_N_d - P.commutator_N_d * to_end P.N = P.d
  h_antisymmetry : ∀ u v, P.Q (P.d u) v = -P.Q u (P.d v)

structure approx_sequence_props (J : ℕ → S →L[ℂ] S) : Prop where
  symm : ∀ k u v, P.Q (J k u) v = P.Q u (J k v)
  bdd : ∃ C, ∀ k, ‖J k‖ ≤ C
  approx_diff_bound : ∃ C, ∀ k u, ‖P.d (J k u) - J k (P.d u)‖ ≤ C * ‖u‖
  comm : ∀ b ∈ P.adjoin_algebraic_of_algebraically_independent, ∃ C, ∀ k u, ‖P.d (b (J k u) - J k (b u))‖ ≤ C * ‖u‖
  smooth : ∀ k, ∃ C, ∀ u, ‖P.d (J k u)‖ ≤ C * ‖u‖
  homotopy : ∀ ε > (0 : ℝ), ∀ᶠ k in atTop, ∃ A R : S →L[ℂ] S, ‖A‖ ≤ ε ∧ ‖R‖ ≤ ε ∧
    ∀ u, J k u - u = P.d (A u) + A (P.d u) + R u
  compact : ∀ k, ∀ δ > (0 : ℝ), ∃ (m : ℕ) (F : S →L[ℂ] (Fin m → ℂ)), ∀ u, ‖J k u‖ ≤ δ * ‖u‖ + ‖F u‖

def main_hypothesis_hodge_spectral_operators_and_structures : Prop := P.hodge_structure_props ∧ ∃ J, P.approx_sequence_props J

def is_orthogonal_family (X : Module.End ℂ S) (u : Completion S) : Prop := ∀ s : S, ⟪((X s : S) : Completion S), u⟫_ℂ = 0

def joint_orthogonal_complement : Submodule ℂ (Completion S) where
  carrier := {u | is_orthogonal_family P.d u ∧ is_orthogonal_family P.d' u}
  add_mem' := fun hu ratio_le_sum_cross => ⟨fun s => by rw [inner_add_right, hu.1 s, ratio_le_sum_cross.1 s, add_zero],
    fun s => by rw [inner_add_right, hu.2 s, ratio_le_sum_cross.2 s, add_zero]⟩
  zero_mem' := ⟨fun _ => inner_zero_right _, fun _ => inner_zero_right _⟩
  smul_mem' := fun c _ hu => ⟨fun s => by rw [inner_smul_right, hu.1 s, mul_zero],
    fun s => by rw [inner_smul_right, hu.2 s, mul_zero]⟩

def structure_good_function (X : Module.End ℂ S) (u a : Completion S) : Prop := ∃ s : ℕ → S,
  Tendsto (fun j => (s j : Completion S)) atTop (𝓝 u) ∧ Tendsto (fun j => ((X (s j) : S) : Completion S)) atTop (𝓝 a)

def vanishing_under_operators (u : Completion S) : Prop := ∃ s : ℕ → S, Tendsto (fun j => (s j : Completion S)) atTop (𝓝 u) ∧
  ∀ X ∈ [P.d_plus, P.d_minus, P.neg_composite_sigma_hodge_spectral_operators_and_structures_2, P.neg_composite_sigma_hodge_spectral_operators_and_structures_3], Tendsto (fun j => X (s j)) atTop (𝓝 0)

def matrix_submodule_retraction {r : ℕ} (b : Fin r → Completion S) : Prop := Orthonormal ℂ b ∧ Submodule.span ℂ (Set.range b) = P.joint_orthogonal_complement

def multivariate_ideal_membership (X : Module.End ℂ S) (y : S →L[ℂ] S) : Prop := ∃ w : S →L[ℂ] S, to_end y = X * to_end w + to_end w * X

structure isomorphism_props (P₀ : operator_data_spectral_sl2_analytic S₀) (e : S →L[ℂ] S₀) (e' : S₀ →L[ℂ] S) : Prop where
  n_eq : P.n = P₀.n
  left : ∀ u, e' (e u) = u
  right : ∀ u, e (e' u) = u
  d : ∀ u, e (P.d u) = P₀.d (e u)
  h : ∀ u, e (P.h u) = P₀.h (e u)
  Q : ∀ u v, P₀.Q (e u) (e v) = P.Q u v

end operator_data_spectral_sl2_analytic

open operator_data_spectral_sl2_analytic

def co {r : ℕ} (b : Fin r → Completion S) (u : Completion S) : Fin r → ℂ := fun i => ⟪b i, u⟫_ℂ
def matrix_representation_spectral_sl2_analytic_2 {r₀ r : ℕ} (b₀ : Fin r₀ → Completion S₀) (b : Fin r → Completion S) :
    (S →L[ℂ] S₀) →ₗ[ℂ] Matrix (Fin r₀) (Fin r) ℂ where
  toFun X := Matrix.of fun i j => ⟪b₀ i, X.completion (b j)⟫_ℂ
  map_add' X Y := by
    ext i j
    have : (X + Y).completion (b j) = X.completion (b j) + Y.completion (b j) := by
      induction b j using Completion.induction_on with
      | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
      | ih a => simp [Completion.coe_add]
    simp [this, inner_add_right]
  map_smul' c X := by
    ext i j
    have : (c • X).completion (b j) = c • X.completion (b j) := by
      induction b j using Completion.induction_on with
      | hp => exact isClosed_eq (c • X).completion.continuous (c • X.completion).continuous
      | ih a => simp [Completion.coe_smul]
    simp [this, inner_smul_right]
abbrev self_matrix_representation {r : ℕ} (b : Fin r → Completion S) := matrix_representation_spectral_sl2_analytic_2 b b

def conjugate_operator (e : S →L[ℂ] S₀) (e' : S₀ →L[ℂ] S) (y : S →L[ℂ] S) : S₀ →L[ℂ] S₀ := e ∘L y ∘L e'

def rep {r₀ r : ℕ} (b₀ : Fin r₀ → Completion S₀) (b : Fin r → Completion S) (e : S →L[ℂ] S₀) (e' : S₀ →L[ℂ] S)
    (j : Fin r₀) : Completion S₀ := e.completion (∑ i, matrix_representation_spectral_sl2_analytic_2 b b₀ e' i j • b i)

def universally_quantified_property_spectral_sl2_analytic (p : ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (_P : operator_data_spectral_sl2_analytic S), Prop) : Prop :=
  ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (P : operator_data_spectral_sl2_analytic S), p S P

def structural_identities_prop : Prop := universally_quantified_property_spectral_sl2_analytic fun _ _ _ P => P.hodge_structure_props → kahler_pair_anticommutation P.d_minus P.neg_composite_sigma_hodge_spectral_operators_and_structures_3 P.d_plus P.neg_composite_sigma_hodge_spectral_operators_and_structures_2 ∧ P.d = P.d_plus + P.d_minus ∧
  P.d' = P.neg_composite_sigma_hodge_spectral_operators_and_structures_2 + P.neg_composite_sigma_hodge_spectral_operators_and_structures_3 ∧ auxiliary_data_transcendence_bounded_freeness (to_end P.σ) (to_end P.σ) ∧ P.σ * P.σ = 1 ∧ P.σ ∈ P.adjoin_algebraic_of_algebraically_independent ∧ P.h ∈ P.adjoin_algebraic_of_algebraically_independent ∧
  weight_data (to_end P.N) P.d_plus 1 ∧ weight_data (to_end P.N) P.d_minus (-1) ∧ weight_data (to_end P.h) P.d_plus 1 ∧ weight_data (to_end P.h) P.d_minus 1 ∧
  Commute (to_end P.L) P.d_plus ∧ Commute (to_end P.L) P.d_minus ∧
  to_end P.Λ * P.d_minus - P.d_minus * to_end P.Λ = -I • P.neg_composite_sigma_hodge_spectral_operators_and_structures_2 ∧ to_end P.Λ * P.d_plus - P.d_plus * to_end P.Λ = I • P.neg_composite_sigma_hodge_spectral_operators_and_structures_3 ∧
  (∀ y ∈ P.adjoin_algebraic_of_algebraically_independent, ∃ y' ∈ P.adjoin_algebraic_of_algebraically_independent, auxiliary_data_transcendence_bounded_freeness (to_end y) (to_end y')) ∧
  ∀ u, ‖(P.d + P.d') u‖ ^ 2 = ‖P.d u‖ ^ 2 + ‖P.d' u‖ ^ 2 ∧ ‖(P.d_minus + P.neg_composite_sigma_hodge_spectral_operators_and_structures_3) u‖ ^ 2 = ‖P.d_minus u‖ ^ 2 + ‖P.neg_composite_sigma_hodge_spectral_operators_and_structures_3 u‖ ^ 2 ∧
    ‖(P.d_plus + P.neg_composite_sigma_hodge_spectral_operators_and_structures_2) u‖ ^ 2 = ‖P.d_plus u‖ ^ 2 + ‖P.neg_composite_sigma_hodge_spectral_operators_and_structures_2 u‖ ^ 2 ∧
    ‖(P.d + P.d') u‖ ^ 2 = 2 * ‖(P.d_minus + P.neg_composite_sigma_hodge_spectral_operators_and_structures_3) u‖ ^ 2 ∧ ‖(P.d_plus + P.neg_composite_sigma_hodge_spectral_operators_and_structures_2) u‖ = ‖(P.d_minus + P.neg_composite_sigma_hodge_spectral_operators_and_structures_3) u‖

def approximation_convergence_prop : Prop := ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (X : Module.End ℂ S)
  (J J' : ℕ → S →L[ℂ] S), auxiliary_data_transcendence_bounded_freeness X X → (∀ k, auxiliary_data_transcendence_bounded_freeness (to_end (J k)) (to_end (J' k))) → (∃ C, ∀ k, ‖J k‖ ≤ C) →
  (∀ s s', Tendsto (fun k => ⟪s', J k s⟫_ℂ) atTop (𝓝 ⟪s', s⟫_ℂ)) → (∀ k, ∃ C, ∀ u, ‖X (J k u)‖ ≤ C * ‖u‖) →
  (∃ C, ∀ k u, ‖X (J k u) - J k (X u)‖ ≤ C * ‖u‖) → ∀ u, is_orthogonal_family X u → structure_good_function X u 0

def domain_invariance_prop : Prop := universally_quantified_property_spectral_sl2_analytic fun _ _ _ P => P.main_hypothesis_hodge_spectral_operators_and_structures →
  (∀ u, (u ∈ P.joint_orthogonal_complement ↔ P.vanishing_under_operators u) ∧ (u ∈ P.joint_orthogonal_complement ↔ is_orthogonal_family (P.d_minus + P.neg_composite_sigma_hodge_spectral_operators_and_structures_3) u) ∧ (u ∈ P.joint_orthogonal_complement ↔ is_orthogonal_family (P.d_plus + P.neg_composite_sigma_hodge_spectral_operators_and_structures_2) u) ∧
    (u ∈ P.joint_orthogonal_complement ↔ is_orthogonal_family (P.d + P.d') u)) ∧ ∀ y ∈ P.adjoin_algebraic_of_algebraically_independent, ∀ u ∈ P.joint_orthogonal_complement, y.completion u ∈ P.joint_orthogonal_complement

def finite_dim_approximation_prop : Prop := universally_quantified_property_spectral_sl2_analytic fun S _ _ P => P.main_hypothesis_hodge_spectral_operators_and_structures → FiniteDimensional ℂ P.joint_orthogonal_complement ∧
  (∃ b : Fin (Module.finrank ℂ P.joint_orthogonal_complement) → Completion S, P.matrix_submodule_retraction b) ∧
  ∃ C, ∀ s : S, ∃ k ∈ P.joint_orthogonal_complement, ‖(s : Completion S) - k‖ ≤ C * ‖(P.d + P.d') s‖

def orthogonal_complement_solvability_prop : Prop := universally_quantified_property_spectral_sl2_analytic fun _ _ _ P => P.main_hypothesis_hodge_spectral_operators_and_structures → ∀ a ∈ P.joint_orthogonal_complementᗮ,
  ∀ X ∈ [(P.d, P.d'), (P.d_plus, P.neg_composite_sigma_hodge_spectral_operators_and_structures_2), (P.d_minus, P.neg_composite_sigma_hodge_spectral_operators_and_structures_3)], is_orthogonal_family X.2 a → ∃ u ∈ P.joint_orthogonal_complementᗮ, structure_good_function X.1 u a

def basis_characterization_prop : Prop := universally_quantified_property_spectral_sl2_analytic fun S _ _ P => P.main_hypothesis_hodge_spectral_operators_and_structures → ∀ (r : ℕ) (b : Fin r → Completion S), P.matrix_submodule_retraction b →
  r = Module.finrank ℂ P.joint_orthogonal_complement ∧ self_matrix_representation b 1 = 1 ∧
  (∀ y ∈ P.adjoin_algebraic_of_algebraically_independent, (∀ x, self_matrix_representation b (y * x) = self_matrix_representation b y * self_matrix_representation b x ∧ self_matrix_representation b (x * y) = self_matrix_representation b x * self_matrix_representation b y) ∧
    ∀ u, co b (y.completion u) = self_matrix_representation b y *ᵥ co b u) ∧
  (∀ x x', auxiliary_data_transcendence_bounded_freeness (to_end x) (to_end x') → self_matrix_representation b x' = (self_matrix_representation b x)ᴴ) ∧ is_nodal_root P.n (self_matrix_representation b P.T) ∧ self_matrix_representation b P.σ = sign_of_bool P.n (self_matrix_representation b P.T) ∧
  sl2_triple_structure_spectral_sl2_analytic (self_matrix_representation b P.L) (self_matrix_representation b P.Λ) (self_matrix_representation b P.h) ∧
  (∀ u, squared_norm_vector (co b u) ≤ ‖u‖ ^ 2 ∧ (u ∈ P.joint_orthogonal_complement → squared_norm_vector (co b u) = ‖u‖ ^ 2) ∧ (co b u = 0 ↔ u ∈ P.joint_orthogonal_complementᗮ)) ∧
  (∀ x β, squared_norm_vector (self_matrix_representation b x *ᵥ β) ≤ ‖x‖ ^ 2 * squared_norm_vector β) ∧
  (∀ X ∈ [P.d, P.d_plus, P.d_minus], (∀ s : S, co b (X s : S) = 0) ∧ (∀ y, multivariate_ideal_membership X y → self_matrix_representation b y = 0) ∧
    ∀ (x : S →L[ℂ] S) (s : S), Commute (to_end x) X → X s = 0 → co b (x s : S) = self_matrix_representation b x *ᵥ co b s) ∧
  ∀ s : S, P.d s = 0 → P.T s = (P.n : ℂ) • s → (s : Completion S) ∈ P.joint_orthogonal_complement

def pairwise_relation_prop (p : ∀ (S S₀ : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] [NormedAddCommGroup S₀]
    [InnerProductSpace ℂ S₀] (_P : operator_data_spectral_sl2_analytic S) (h_s0_data : operator_data_spectral_sl2_analytic S₀) (_e : S →L[ℂ] S₀) (f_inverse : S₀ →L[ℂ] S) (r r₀ : ℕ)
    (_b : Fin r → Completion S) (h_completion_map : Fin r₀ → Completion S₀), Prop) : Prop :=
  universally_quantified_property_spectral_sl2_analytic fun S _ _ P => universally_quantified_property_spectral_sl2_analytic fun S₀ _ _ P₀ => ∀ e e' r r₀ b b₀, P.main_hypothesis_hodge_spectral_operators_and_structures → P₀.main_hypothesis_hodge_spectral_operators_and_structures → P.isomorphism_props P₀ e e' →
    P.matrix_submodule_retraction b → P₀.matrix_submodule_retraction b₀ → p S S₀ P P₀ e e' r r₀ b b₀

def isomorphism_invariance_prop : Prop := pairwise_relation_prop fun S _ _ _ _ _ P P₀ e e' r r₀ b b₀ => r = r₀ ∧ matrix_representation_spectral_sl2_analytic_2 b₀ b e * matrix_representation_spectral_sl2_analytic_2 b b₀ e' = 1 ∧
  matrix_representation_spectral_sl2_analytic_2 b b₀ e' * matrix_representation_spectral_sl2_analytic_2 b₀ b e = 1 ∧ (matrix_representation_spectral_sl2_analytic_2 b b₀ e')ᴴ * self_matrix_representation b P.σ * matrix_representation_spectral_sl2_analytic_2 b b₀ e' = self_matrix_representation b₀ P₀.σ ∧
  (∀ s : S, P.d s = 0 → co b₀ (e s : _) = matrix_representation_spectral_sl2_analytic_2 b₀ b e *ᵥ co b s) ∧
  (∀ y i j, (self_matrix_representation b₀ P₀.σ * (matrix_representation_spectral_sl2_analytic_2 b₀ b e * self_matrix_representation b y * matrix_representation_spectral_sl2_analytic_2 b b₀ e')) i j =
    ⟪rep b₀ b e e' i, (P₀.σ * conjugate_operator e e' y).completion (rep b₀ b e e' j)⟫_ℂ) ∧
  (∀ j, (∃ u, structure_good_function P₀.d u (rep b₀ b e e' j - b₀ j)) ∧
    ∀ y ∈ P.adjoin_algebraic_of_algebraically_independent, structure_good_function P₀.d ((conjugate_operator e e' y).completion (rep b₀ b e e' j)) 0) ∧
  (multivariate_ideal_membership P₀.d (conjugate_operator e e' P.L - P₀.L) → matrix_representation_spectral_sl2_analytic_2 b₀ b e * self_matrix_representation b P.L * matrix_representation_spectral_sl2_analytic_2 b b₀ e' = self_matrix_representation b₀ P₀.L ∧
    matrix_representation_spectral_sl2_analytic_2 b₀ b e * self_matrix_representation b P.Λ * matrix_representation_spectral_sl2_analytic_2 b b₀ e' = self_matrix_representation b₀ P₀.Λ)

def dual_height_comparison : Prop := pairwise_relation_prop fun S _ _ _ _ _ P P₀ e e' _ _ b b₀ => conjugate_operator e e' P.N = P₀.N →
  matrix_representation_spectral_sl2_analytic_2 b₀ b e * self_matrix_representation b P.N * matrix_representation_spectral_sl2_analytic_2 b b₀ e' = self_matrix_representation b₀ P₀.N ∧
  (∀ x, Commute (to_end x) P.d_minus → matrix_representation_spectral_sl2_analytic_2 b₀ b e * self_matrix_representation b x * matrix_representation_spectral_sl2_analytic_2 b b₀ e' = self_matrix_representation b₀ (conjugate_operator e e' x)) ∧
  (∀ s : S, P.d_minus s = 0 → co b₀ (e s : _) = matrix_representation_spectral_sl2_analytic_2 b₀ b e *ᵥ co b s) ∧
  (multivariate_ideal_membership P₀.d (conjugate_operator e e' P.L - P₀.L) → matrix_representation_spectral_sl2_analytic_2 b b₀ e' = (matrix_representation_spectral_sl2_analytic_2 b₀ b e)ᴴ)

structure continuous_family_structure {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] (O : Set B) {S : B → Type}
    [∀ t, NormedAddCommGroup (S t)] [∀ t, InnerProductSpace ℂ (S t)] (P : ∀ t, operator_data_spectral_sl2_analytic (S t))
    (x x' : ∀ t, B → S t →L[ℂ] S t) (P₀ : operator_data_spectral_sl2_analytic S₀) (e : ∀ t, S t →L[ℂ] S₀) (e' : ∀ t, S₀ →L[ℂ] S t) : Prop where
  isOpen : IsOpen O
  hodge_spectral : P₀.main_hypothesis_hodge_spectral_operators_and_structures
  pack : ∀ t ∈ O, (P t).main_hypothesis_hodge_spectral_operators_and_structures
  iso : ∀ t ∈ O, (P t).isomorphism_props P₀ (e t) (e' t)
  cls : ∀ t ∈ O, multivariate_ideal_membership P₀.d (conjugate_operator (e t) (e' t) (P t).L - P₀.L)
  cont : ContinuousOn (fun t => conjugate_operator (e t) (e' t) (P t).σ) O
  wt : ∀ t ∈ O, ∀ v, weight_data (P t).N (x t v) (-2)
  adj : ∀ t ∈ O, ∀ v u w, (P t).Q (x t v u) w = (P t).Q u (x' t v w)
  deriv : ∀ s ∈ O, coefficient_factorization_sieve_bilinear_intersection_axioms (fun t => conjugate_operator (e t) (e' t) (P t).N - conjugate_operator (e s) (e' s) (P s).N -
    (2 : ℂ) • conjugate_operator (e s) (e' s) (x s (t - s) + x' s (t - s))) s

def parametrized_relation_prop (p : ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B] (set_b : Set B) (S : B → Type)
    [∀ t, NormedAddCommGroup (S t)] [∀ t, InnerProductSpace ℂ (S t)] (_P : ∀ t, operator_data_spectral_sl2_analytic (S t))
    (_x : ∀ t, B → S t →L[ℂ] S t) (S₀ : Type) [NormedAddCommGroup S₀] [InnerProductSpace ℂ S₀] (h_s0_data : operator_data_spectral_sl2_analytic S₀)
    (_e : ∀ t, S t →L[ℂ] S₀) (f_inverse : ∀ t, S₀ →L[ℂ] S t) (r : ℕ) (_b : ∀ t, Fin r → Completion (S t))
    (h_completion_map : Fin r → Completion S₀), Prop) : Prop :=
  holds_for_all_complex_spaces fun B _ _ _ => universally_quantified_property_spectral_sl2_analytic fun S₀ _ _ P₀ => ∀ (O : Set B) (S : B → Type) [∀ t, NormedAddCommGroup (S t)]
    [∀ t, InnerProductSpace ℂ (S t)] (P : ∀ t, operator_data_spectral_sl2_analytic (S t)) (x x' : ∀ t, B → S t →L[ℂ] S t) e e' r b b₀,
    continuous_family_structure O P x x' P₀ e e' → (∀ t ∈ O, (P t).matrix_submodule_retraction (b t)) → P₀.matrix_submodule_retraction b₀ → p B O S P x S₀ P₀ e e' r b b₀

def basis_transfer_continuity_prop : Prop := parametrized_relation_prop fun _ _ _ _ O _ _ _ _ _ _ _ _ _ e e' _ b b₀ =>
  ∀ j, ContinuousOn (fun t => rep b₀ (b t) (e t) (e' t) j) O

def connection_form_prop : Prop := parametrized_relation_prop fun B _ _ _ O _ _ _ P x _ _ _ P₀ e e' r b b₀ =>
  ∀ θ : B → B →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ, (∀ t ∈ O, ∀ v, θ t v = self_matrix_representation (b t) (x t v)) →
    (∀ s ∈ O, ∃ C, ∀ v, ‖x s v‖ ≤ C * ‖v‖) →
    star_analytic_gauge_data matrix_entries_o_at_point P₀.n O (fun t => self_matrix_representation (b t) (P t).T) θ (fun t => matrix_representation_spectral_sl2_analytic_2 b₀ (b t) (e t)) fun t => matrix_representation_spectral_sl2_analytic_2 (b t) b₀ (e' t)

end ideal_saturation_main_theorems.spectral_sl2_analytic
