import Proofs.valuation_extension_2
import Proofs.scheme_approximation_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

open Module reduced_basis_valuation
open scoped NNReal Classical Matrix

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ}

abbrev multiplicative_submultiplicative (F : Type) (ρ : ℕ) : Type := (Fin ρ → F) × F

variable (F) in
def up (e : Fin ρ → Ω) : multiplicative_submultiplicative F ρ := (fun j => algebraMap Ω F (e j), 0)

def valuation_subring_ring_hom_quadratic_adjoin_valuation (κ : Fin ρ → Ω) (g : multiplicative_submultiplicative F ρ) : F × F := (∑ j, κ j • g.1 j, g.2)

def ratio_pair (a a' : F → F) (f : F) : F × F := (a f / f, a' f / f)

def hyperbolic_graph_data (E P : Set (Fin ρ → Ω)) (G : Set (multiplicative_submultiplicative F ρ)) (V : ValuationSubring F) (u x σ : F) : Prop :=
  ∃ p ∈ E, (∃ c : Ω, ∃ p₀ ∈ P, p = c • p₀) ∧ ∃ w,
    Submodule.span V G = .span V ((fun e => u • up F e) '' E ∪ {(u / x) • up F p, (w, σ)})

section Base

variable {t : Ω} {V : Type} [AddCommGroup V] [Module Ω V]

def borel_step (ν : ring_hom_data L t → V → ℝ≥0) (ε : Fin r → V) (i : Fin r) : ℝ :=
  volume_of_submodule ν (.span Ω (ε '' {j | j ≤ i})) - volume_of_submodule ν (.span Ω (ε '' {j | j < i}))

variable (ν : ring_hom_data L t → (Fin r → Ω) → ℝ≥0)

def finite_approximation_set_exists (κ : Fin r → Ω) : Prop :=
  ∃ Z : Finset L, ∀ b, ∃ c ∈ Z, ∀ v, ν b v ≤ 1 → b.1 (κ ⬝ᵥ v * (t - algebraMap L Ω c)) ≤ 1

def derivation_on_polynomial_ring (ε : Matrix (Fin r) (Fin r) Ω) (m : ring_hom_data L t → Matrix (Fin r) (Fin r) Ω) : Prop :=
  ∀ b, (∀ i j, i < j → m b i j = 0) ∧ orthogonal_basis b.1 (ν b) (m b * ε)

def lift_scale_factor (Ξ : Matrix (Fin ρ) (Fin r) Ω) (b : ring_hom_data L t) : ℝ :=
  drop (ν b) (ν b ⊔ fun v => Finset.univ.sup fun a => b.1 ((Ξ *ᵥ v) a)) (⊤ : Submodule Ω (Fin r → Ω))

end Base

def not_algebraically_independent_wrt_bound {t : Ω} (ν : ring_hom_data L t → (Fin (r + 1) → Ω) → ℝ≥0) (P : Finset (Fin (r + 1) → Ω)) (a : Ω)
    (ε : Matrix (Fin (r + 1)) (Fin (r + 1)) Ω) : Prop := ∀ b, b.1 a ≠ 1 → ∀ p ∈ P,
  ∀ v ∈ Submodule.span Ω (Set.range fun i : Fin r => ε i.castSucc), ν b p ≤ ν b (p + v)

section fibered_determinant_existence

variable {K : Type} [Field K] [Algebra Ω K]

variable (L) in
structure derivation_pair_structure (t : Ω) (x : K) (A A' : Derivation ℤ K K) : Prop where
  const : ∀ c : L, A (card_le_pow_self Ω c) = 0
  edge_point : A (algebraMap Ω K t) = 1
  vert : ∀ c, A' (algebraMap Ω K c) = 0
  one : A' x = 1

structure approx_condition_A {t : Ω} (A A' : Derivation ℤ K K) (κ : Fin r → Ω) (ν : ring_hom_data L t → (Fin r → Ω) → ℝ≥0)
    (P : Finset (Fin r → Ω)) (G : Finset (multiplicative_submultiplicative K r)) (D full_reduction_construction admissible_degree_instances : lattice_integral_closure K) : Prop where
  combined_axioms : admissible_norm ν (⊤ : Submodule Ω (Fin r → Ω))
  shape : ∀ b V, adjoin_simple_condition b.1 V → ∃ u θ x, good_element_structure_derivation_valuation_approximation D V u ∧ good_element_structure_derivation_valuation_approximation full_reduction_construction V θ ∧ good_element_structure_derivation_valuation_approximation (-admissible_degree_instances) V x ∧ x ∈ V ∧
    hyperbolic_graph_data {v | ν b v ≤ 1} P G V u x (u * θ * x)
  flat : generic_valuation_property fun b : ring_hom_data L t => ∀ V, adjoin_simple_condition b.1 V → good_element_structure_derivation_valuation_approximation admissible_degree_instances V 1
  log : ∃ Ψ : Finset K, ∀ V, Over L Ω V → ∀ u, good_element_structure_derivation_valuation_approximation D V u → ∀ g ∈ G,
    valuation_subring_ring_hom_quadratic_adjoin_valuation κ g ∈ Submodule.span V ((fun f => u • ratio_pair A A' f) '' Ψ)

def basis_from_matrix_condition (ε : Matrix (Fin r) (Fin r) Ω) (e : Basis (Fin (r + 1)) K (multiplicative_submultiplicative K r)) : Prop :=
  (∀ i, e i.castSucc = up K (ε i)) ∧ e (Fin.last r) = (0, 1)

variable (L Ω) in
def bilinear_form_nonneg_extended_scheme_cofinal_bounds (B : lattice_integral_closure K →ₗ[ℚ] lattice_integral_closure K →ₗ[ℚ] ℝ) (H : lattice_integral_closure K) : Prop := ∀ E, algebraic_independence_bounding L Ω E → 0 ≤ B H E

variable (L) in
structure arithmetic_intersection_structure (t : Ω) (B : lattice_integral_closure K →ₗ[ℚ] lattice_integral_closure K →ₗ[ℚ] ℝ) (D full_reduction_construction admissible_degree_instances : lattice_integral_closure K) (z : ℝ) : Prop where
  h_bilinear_nonneg_3 : bilinear_form_nonneg_extended_scheme_cofinal_bounds L Ω B D
  h_bilinear_nonneg_2 : bilinear_form_nonneg_extended_scheme_cofinal_bounds L Ω B full_reduction_construction
  d_dx2 : B (ef K t) (ef K t) = 0
  fL : 0 < B (ef K t) full_reduction_construction
  bounded_element_submodule : 0 ≤ B full_reduction_construction full_reduction_construction
  main_upper_bound_expression : B (ef K t) admissible_degree_instances = 0
  polynomial_automorphism_dynamics : B D admissible_degree_instances = 0
  matrix_factorization_inductive : B full_reduction_construction admissible_degree_instances = 0
  commutation_relation_with_lifting : -z ≤ B admissible_degree_instances admissible_degree_instances

end fibered_determinant_existence

variable (Ω F ρ r) in
structure Ext where
  X : Frame Ω F
  a : Derivation ℤ F F
  h : Fin ρ → F
  κ : Fin ρ → Ω
  Ξ : Matrix (Fin r) (Fin ρ) Ω
  l : Finset F
  k : ℕ

variable (Ω F ρ) in
structure ExtData where
  g : multiplicative_submultiplicative F ρ
  s : F
  e : Fin ρ → Ω
  c : Ω
  φ : F

def ExtData.smul_2 (c : Ω) (i : ExtData Ω F ρ) : ExtData Ω F ρ := ⟨c • i.g, c • i.s, c • i.e, c * i.c, i.φ⟩

def ExtData.map_4 (j : FieldIsomorphism Ω F F) (i : ExtData Ω F ρ) : ExtData Ω F ρ :=
  ⟨(j.σ ∘ i.g.1, j.σ i.g.2), j.σ i.s, j.τ ∘ i.e, j.τ i.c, j.σ i.φ⟩

def ExtData.matrix_action (m : Matrix (Fin ρ) (Fin ρ) Ω) (i : ExtData Ω F ρ) : ExtData Ω F ρ :=
  ⟨(i.g.1 ᵥ* m.map (algebraMap Ω F), i.g.2), i.s, i.e ᵥ* m, i.c, i.φ⟩

variable (L) in
def derivation_valuation_condition_valuation_derivation_degree (t : Ω) (X : Frame Ω F) (l : Finset F) (k : ℕ) : Prop := ∀ b : ring_hom_data L t,
  (∀ q ∈ l, q ∈ X.R 3 0 ∧ frame_sup_norm_reduced_basis_valuation X 3 b.1 q ≤ max 1 (b.1 t) ^ k) ∧ ∀ v ∈ X.R 3 0, frame_sup_norm_reduced_basis_valuation X 3 b.1 v ≤ max 1 (b.1 t) ^ k →
    ∃ c : F → Ω, (∀ q, b.1 (c q) ≤ 1) ∧ v = ∑ q ∈ l, c q • q

def weighted_sum_with_shift (X : Frame Ω F) (μ : valuation_subring_data_reduced_basis_valuation Ω F → ℝ) (n : ℤ) (q : F) : ℝ := (property_closed_under_division Ω q + n • X.K).sum fun y k => k * μ y

namespace Ext

variable (E : Ext Ω F ρ r)

def place_product_bound (V : ValuationSubring F) (j : Fin ρ) : F := if E.X.x ∈ V then 0 else E.h j

def matrix_action (m : Matrix (Fin ρ) (Fin ρ) Ω) : Ext Ω F ρ r :=
  { E with h := E.h ᵥ* m⁻¹.map (algebraMap Ω F), κ := m *ᵥ E.κ, Ξ := E.Ξ * mᵀ }

variable (L) in
structure Is (t : Ω) (η : Fin ρ → F) (ξ : Fin r → F →ₗ[Ω] Ω) : Prop where
  span : Submodule.span Ω (Set.range η) = E.X.R 2 0
  ind : LinearIndependent Ω η
  dual : ∀ i j, ∑ᶠ y : valuation_subring_data_reduced_basis_valuation Ω F, E.X.residue_map_abbrev y (E.place_product_bound y.R i * η j) = if i = j then 1 else 0
  lift : ∃ d : Derivation ℤ Ω Ω, d t = 1 ∧ (∀ c, d (algebraMap L Ω c) = 0) ∧ good_element_condition_growth_sequence_moments d E.a
  pair : ∀ j, E.κ j = frame_deriv_sum E.X E.a (η j)
  reg : ∀ y : valuation_subring_data_reduced_basis_valuation Ω F, y.upper_tail_sup (E.X.K y) (E.a y.frame_K_of_other_place / E.X.D y.frame_K_of_other_place - ∑ j, E.κ j • E.place_product_bound y.R j)
  triple_from_pair : ∀ a j, E.Ξ a j = ξ a (η j)
  can : derivation_valuation_condition_valuation_derivation_degree L t E.X E.l E.k

variable (L) in
structure frame_branch_basis_condition (t : Ω) (j : FieldIsomorphism Ω F F) : Prop where
  const : ∀ c, j.τ (algebraMap L Ω c) = algebraMap L Ω c
  base : j.τ t = t
  x : j.σ E.X.x = E.X.x
  a : ∀ f, E.a (j.σ f) = j.σ (E.a f)
  h : ∀ i, j.σ (E.h i) = E.h i
  κ : ∀ i, j.τ (E.κ i) = E.κ i
  Ξ : ∀ a i, j.τ (E.Ξ a i) = E.Ξ a i
  l : ∀ q ∈ E.l, j.σ q = q

end Ext

section good_function_structure_probabilistic_independence_bounds

variable (t : Ω) (E : Ext Ω F ρ r) (n : ℕ) (b : Valuation Ω ℝ≥0) (d : Finset (ExtData Ω F ρ))

def g_image_finset : Finset (multiplicative_submultiplicative F ρ) := d.image ExtData.g

def e_image_finset : Finset (Fin ρ → Ω) := d.image ExtData.e

def value_group_s (V : ValuationSubring F) : V.ValueGroup := d.sup fun i => V.valuation i.s

def sign_of_bool (V : ValuationSubring F) : V.ValueGroup := d.sup fun i => V.valuation i.g.2

def level_weight (V : ValuationSubring F) : V.ValueGroup := max 1 (V.valuation (algebraMap Ω F t)) ^ E.k

def bounded_degree_set : Set (Fin ρ → Ω) := {v | ∀ i ∈ d, i.c • v ∈ Submodule.span b.integer (e_image_finset d : Set (Fin ρ → Ω))}

structure ext_is_good : Prop where
  base : (∃ i ∈ d, i.c ≠ 0) ∧ Submodule.span Ω (e_image_finset d : Set (Fin ρ → Ω)) = ⊤
  sec : ∀ V : ValuationSubring F, (∀ a, algebraMap Ω F a ∈ V) → value_group_s d V ^ 3 = E.l.sup V.valuation ^ n ∧
    sign_of_bool d V ^ 3 = E.l.sup V.valuation ^ (n + 1) ∧ ∀ i ∈ d, ∀ j, V.valuation (i.g.1 j - i.g.2 * E.place_product_bound V j) ≤ value_group_s d V

def approximation_conditions_one_point_action_gl_transform (V : ValuationSubring F) : Prop := ∃ u x σ : F, u ≠ 0 ∧ x ≠ 0 ∧ σ ≠ 0 ∧ V.valuation u = value_group_s d V ∧ x ∈ V ∧
  hyperbolic_graph_data (bounded_degree_set b d) (e_image_finset d) (g_image_finset d) V u x σ ∧
    V.valuation σ ^ 3 * level_weight t E V = V.valuation (x * u) ^ 3 * E.l.sup V.valuation

def ext_kappa_in_span (V : ValuationSubring F) : Prop :=
  ∀ i ∈ d, valuation_subring_ring_hom_quadratic_adjoin_valuation E.κ i.g ∈ Submodule.span V {ω | ∃ i' ∈ d, ∃ i'' ∈ d, ω = i'.s • ratio_pair E.a E.X.D i''.φ}

variable (L) in
structure quotient_etale_pderiv_vanishing : Prop where
  adm : ext_is_good E n d
  submodule_family_from_aux : ∀ V, adjoin_simple_condition b V → approximation_conditions_one_point_action_gl_transform t E b d V
  log : ∀ V, adjoin_simple_condition b V → ext_kappa_in_span E d V
  monic_degree_bound : ∃ c : L, ∀ v ∈ bounded_degree_set b d, b (E.κ ⬝ᵥ v * (t - algebraMap L Ω c)) ≤ 1

def ext_is_approximable (z y : ℝ) : Prop := ∃ m m' : Matrix (Fin ρ) (Fin ρ) Ω,
  (∀ v ∈ bounded_degree_set b d, v ∈ Submodule.span b.integer (Set.range m)) ∧
  (∀ j, m' j ∈ bounded_degree_set b d ∧ ∀ a, b ((E.Ξ *ᵥ m' j) a) ≤ 1) ∧ m'.det ≠ 0 ∧
    (2 * genus_2 Ω F - 2) * (neg_log (b m'.det) - neg_log (b m.det)) + 3 * z ≤ y

def ext_is_bounded_by_mu (μ : valuation_subring_data_reduced_basis_valuation Ω F → ℝ) : Prop := ∀ (y : valuation_subring_data_reduced_basis_valuation Ω F) (V : ValuationSubring F),
  (∀ f, f ∈ V ↔ y.upper_tail_sup 0 f ∧ b (y.val f) ≤ 1) → ∃ c : Ω, c ≠ 0 ∧ neg_log (b c) ≤ μ y ∧
    (V.valuation (algebraMap Ω F c) * value_group_s d V) ^ 3 * E.l.sup V.valuation ≤ sign_of_bool d V ^ 3 * level_weight t E V

structure bounded_depth_valuation_condition (μ : valuation_subring_data_reduced_basis_valuation Ω F → ℝ) (𝒱 : Finset (ValuationSubring F)) (z : ℝ) : Prop where
  t_maps_to_aeval : ∀ V ∈ 𝒱, adjoin_simple_condition b V
  depth : ext_is_bounded_by_mu t E b d μ
  top : ∀ q ∈ E.X.R (n + 1) 0, q ≠ 0 → (∀ V ∈ 𝒱, V.valuation q = sign_of_bool d V) → weighted_sum_with_shift E.X μ (n + 1) q ≤ z
  twist : ∀ q ∈ E.X.R n 0, q ≠ 0 → (∀ V ∈ 𝒱, V.valuation q = value_group_s d V) → weighted_sum_with_shift E.X μ n q ≤ 0
  can : ∀ q ∈ E.X.R 3 0, q ≠ 0 → (∀ V ∈ 𝒱, V.valuation q = E.l.sup V.valuation) → weighted_sum_with_shift E.X μ 3 q ≤ 0

variable (L) in
def good_function_structure_probabilistic_independence_bounds (y : ℝ) : Prop := quotient_etale_pderiv_vanishing L t E n b d ∧ ∃ z μ 𝒱, ext_is_approximable E b d z y ∧ bounded_depth_valuation_condition t E n b d μ 𝒱 z

def val_subring_condition (i : ExtData Ω F ρ) : Prop :=
  (∀ V, adjoin_simple_condition b V → i.g ∈ energy_vector (g_image_finset d) V ∧ V.valuation i.s ≤ value_group_s d V) ∧
    i.e ∈ Submodule.span b.integer (e_image_finset d : Set (Fin ρ → Ω)) ∧ b i.c ≤ d.sup fun i' => b i'.c

end good_function_structure_probabilistic_independence_bounds

section Model

variable {S : galois_frame_structure L} (E : Ext Ω F ρ r) (X : Frame Ω F) (b : Valuation Ω ℝ≥0) (M : reduction_problem_data Ω F S) (P : Finset S.dependent_pair_type)

def threshold_power (ξ : Fin r → F →ₗ[Ω] Ω) : ℝ := (2 * genus_2 Ω F - 2) * drop (norm_closure b (special_element_set_scheme_height_bounds_3 X b M P))
  (norm_closure b (special_element_set_scheme_height_bounds_3 X b M P) ⊔ fun η => Finset.univ.sup fun a => b (ξ a η)) (X.R 2 0) + 3 * ∑ β ∈ P, M.edge_length β

def par_or_unit (β : S.dependent_pair_type) : F := if β ∈ P ∨ S.H_dominates_image β ∈ P then M.par β else 1

structure growth_param_conditions (n : ℕ) (G : S.dependent_pair_type → F) : Prop where
  eval_term : gauss_valuation_nondegeneracy M G
  neg_low_s : gauss_valuation_on_polynomials M G = n • X.K
  deg : ∀ i, S.d i + S.val i + 2 < gauss_valuation_exponent M G i

structure eigenbasis_span_condition (η : Fin ρ → F) (w : Fin ρ → Ω) (io : S.dependent_pair_type → Fin ρ) : Prop where
  on : orthogonal_basis b (frame_sup_norm_reduced_basis_valuation X 2 b) fun j => (w j)⁻¹ • η j
  ball : orthogonal_basis b (norm_closure b (special_element_set_scheme_height_bounds_3 X b M P)) η
  edge : ∀ β ∈ P, S.H_dominates_image β ∉ P
  H_dominates_image : ∀ β, io (S.H_dominates_image β) = io β
  inj : Set.InjOn io P
  width : ∀ β ∈ P, M.par β * M.par (S.H_dominates_image β) = algebraMap Ω F (w (io β))
  one : ∀ j, (∀ β ∈ P, io β ≠ j) → w j = 1
  value : ∀ β ∈ P, ∀ j, ∃ a ∈ M.computable_with_exp_bound β, ∃ a' ∈ M.computable_with_exp_bound β,
    (w j)⁻¹ • η j * M.gen X β ^ 2 - (if j = io β then 1 else 0) = M.par β * a + M.par (S.H_dominates_image β) * a'

structure regularity_lift_condition (io : S.dependent_pair_type → Fin ρ) (f : Fin ρ → F) (lam : S.dependent_pair_type → Fin ρ → F) : Prop where
  reg : ∀ β y, M.Over y β → ∀ j, y.upper_tail_sup 0 ((E.place_product_bound y.R j - lam β j) / M.gen E.X β)
  of_target : ∀ β j, M.v β.1 ((lam β j - f j) / M.gen E.X β) ≤ 1
  iterated_99_composition : ∀ β j, lam (S.H_dominates_image β) j = lam β j +
    if (β ∈ P ∨ S.H_dominates_image β ∈ P) ∧ j = io β then M.gen E.X β / (M.par β * M.par (S.H_dominates_image β)) else 0

def scaled_lift_vector_extended_scheme_cofinal_bounds (lam : S.dependent_pair_type → Fin ρ → F) (β : S.dependent_pair_type) : multiplicative_submultiplicative F ρ := (par_or_unit M P β / M.gen X β) • (lam β, 1)

def lift_preservation_proofs (lam : S.dependent_pair_type → Fin ρ → F) (G : S.dependent_pair_type → F) (β : S.dependent_pair_type) (g : multiplicative_submultiplicative F ρ) (a a' : F) : Prop :=
  ∃ o : Fin ρ → F, (∀ j, o j ∈ M.computable_with_exp_bound β) ∧ g = G β • ((o, 0) + a • scaled_lift_vector_extended_scheme_cofinal_bounds X M P lam β + a' • scaled_lift_vector_extended_scheme_cofinal_bounds X M P lam (S.H_dominates_image β))

structure scaling_preservation_condition (τ : Ω) (lam : S.dependent_pair_type → Fin ρ → F) : Prop where
  base : ∀ j, b (τ * E.κ j) ≤ 1
  lift : ∀ β, τ • (∑ j, E.κ j • lam β j - E.a (M.par β) / E.X.D (M.par β)) / M.gen E.X β ∈ M.computable_with_exp_bound β
  keep : ∀ β, ∀ o ∈ M.computable_with_exp_bound β, τ • (E.a o - E.a (M.par β) / E.X.D (M.par β) * E.X.D o) ∈ M.computable_with_exp_bound β

structure valuation_span_compatibility (τ : Ω) (lam : S.dependent_pair_type → Fin ρ → F) (G : S.dependent_pair_type → F) (d : Finset (ExtData Ω F ρ)) : Prop where
  analytic_factorization_through_s : (∀ i ∈ d, i.c = 1) ∧ (e_image_finset d : Set (Fin ρ → Ω)) = insert 0 (Set.range fun j => Pi.single j 1)
  size : ∀ β (V : ValuationSubring F), (∀ a ∈ M.computable_with_exp_bound β, a ∈ V) → value_group_s d V = V.valuation (G β)
  span : ∀ β (V : ValuationSubring F), (∀ a ∈ M.computable_with_exp_bound β, a ∈ V) → energy_vector (g_image_finset d) V = .span V ((G β • ·) ''
    (Set.range (fun j => (Pi.single j 1, 0)) ∪ {scaled_lift_vector_extended_scheme_cofinal_bounds X M P lam β, scaled_lift_vector_extended_scheme_cofinal_bounds X M P lam (S.H_dominates_image β)}))
  base : ∃ i ∈ d, i.φ = algebraMap Ω F τ
  node : ∀ β ∈ S.count_in_N, ∃ i ∈ d, i.φ = M.par β
  smooth : ∀ β ∉ S.count_in_N, ∃ i ∈ d, i.φ ∈ M.computable_with_exp_bound β ∧ X.D i.φ ≠ 0 ∧ M.gen X β * X.D i.φ ∈ M.computable_with_exp_bound β ∧
    (M.gen X β * X.D i.φ)⁻¹ ∈ M.computable_with_exp_bound β

end Model

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds
