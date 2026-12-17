import Proofs.covering_group_action

noncomputable section

open Set Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)
open Order

structure dynamical_system_data (X : Type) [TopologicalSpace X] : Type 1 where
  G : Type
  [grp : Group G]
  Z : Type
  [top : TopologicalSpace Z]
  [act : MulAction G Z]
  π : Z → X
  principal : valid_polarization_structure G π univ
  N : ℕ → Subgroup G
  residual : residual_finiteness N
  anti : Antitone N
  free : ∀ (g : G) (n : ℕ), 0 < n → g ^ n = 1 → g = 1
  T : Type
  [universal_parametrization_main : MulAction G T]
  t₀ : T
  c : T → T → ℝ
  w_bounded_cocycle : bounded_antisymmetric_cocycle c
  int_matrix_to_rat_smul : ∀ (g : G) s t, c (g • s) (g • t) = c s t

attribute [instance] dynamical_system_data.grp dynamical_system_data.top dynamical_system_data.act dynamical_system_data.universal_parametrization_main

variable {X : Type} [TopologicalSpace X] {n : ℕ}

def structure_with_polynomial_data.power_series_interpolation_condition (U : structure_with_polynomial_data X n) (σ : ℂ → X) : Prop :=
  (∀ᶠ s in 𝓝[≠] (0 : ℂ), ContinuousAt σ s ∧ σ s ∈ U.Ω) ∧ ∀ i, MeromorphicAt (fun s => U.p (σ s) i) 0

def structure_with_polynomial_data.countability_condition (U : structure_with_polynomial_data X n) (θ : X → ℝ) : Prop := ∀ (Y : Type) [TopologicalSpace Y] (C : structure_with_polynomial_data Y 1) (ι : Y → X),
  C.connected_branch_chart → ContinuousOn ι C.Ω → MapsTo ι C.Ω U.Ω → (∀ i, C.polynomial_growth_holomorphic fun y => U.p (ι y) i) → C.Le (θ ∘ ι) 0 →
    ∃ ξ, ∀ y ∈ C.Ω, U.p (ι y) = ξ

namespace dynamical_system_data
variable (A : dynamical_system_data X)

abbrev finite_intermediate_fields (j : ℕ) : Type := Quotient (MulAction.orbitRel (A.N j) A.Z)

def proj (j : ℕ) : A.finite_intermediate_fields j → X := Quotient.lift A.π fun _ b ⟨g, h⟩ => h ▸ A.principal.inv g.1 b

def borel_step {i j : ℕ} (h : i ≤ j) : A.finite_intermediate_fields j → A.finite_intermediate_fields i :=
  Quotient.map' id fun _ _ ⟨g, e⟩ => ⟨⟨g.1, A.anti h g.2⟩, e⟩

def subadditive_monotone_function_weight_system_pairing_2 (σ : ℂ → X) (P : A.G → Prop) : Prop := ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ γ : ℝ → A.Z,
  ContinuousOn γ (Icc 0 (2 * Real.pi)) → (∀ θ ∈ Icc 0 (2 * Real.pi), A.π (γ θ) = σ (circleMap 0 r θ)) →
    ∀ g : A.G, γ (2 * Real.pi) = g • γ 0 → P g

def has_linear_cocycle (m : ℝ) (g : A.G) : Prop := ∃ l : ℕ, 0 < l ∧ ∃ b, ∀ t, A.c t (g ^ l • b) = A.c t b + l * m

def meromorphic_order_bound (U : structure_with_polynomial_data X n) (ψ : X → ℝ) : Prop := ∀ σ a, U.power_series_interpolation_condition σ → log_growth_condition_height_bound_conjectures_3 σ ψ a → A.subadditive_monotone_function_weight_system_pairing_2 σ (A.has_linear_cocycle (-a))

def trivial_order_condition (U : structure_with_polynomial_data X n) (θ : X → ℝ) : Prop := ∀ σ a, U.power_series_interpolation_condition σ → log_growth_condition_height_bound_conjectures_3 σ θ a → A.subadditive_monotone_function_weight_system_pairing_2 σ fun g => g = 1 ↔ a = 0

def constant_pullback (U : structure_with_polynomial_data X n) : Prop := ∀ (Y : Type) [TopologicalSpace Y] (C : structure_with_polynomial_data Y 1) (ι : Y → A.Z),
  C.connected_branch_chart → ContinuousOn ι C.Ω → MapsTo (A.π ∘ ι) C.Ω U.Ω → (∀ i, C.polynomial_growth_holomorphic fun y => U.p (A.π (ι y)) i) →
    ∃ ξ, ∀ y ∈ C.Ω, U.p (A.π (ι y)) = ξ

def order_growth_condition (U : structure_with_polynomial_data X n) (θ : X → ℝ) : Prop := ∃ h, U.polynomial_growth_holomorphic h ∧ (∃ x ∈ U.Ω, h x ≠ 0) ∧ ∀ m : ℝ, ∀ᶠ j in atTop,
  ∀ σ a, (U.pull (A.proj j)).power_series_interpolation_condition σ → (∃ᶠ s in 𝓝[≠] (0 : ℂ), h (A.proj j (σ s)) ≠ 0) →
    log_growth_condition_height_bound_conjectures_3 σ (θ ∘ A.proj j) a → a = 0 ∨ a ≤ -m

def sublevel_set_inclusion (U : structure_with_polynomial_data X n) (κ Λ : X → ℝ) : Prop :=
  ∀ j, (U.pull (A.proj j)).submatrix_adjugate_row (Λ ∘ A.proj j) ⊆ (U.pull (A.proj j)).bounded_function_subalgebra ((κ + Λ) ∘ A.proj j)

def height_bounded_by (U : structure_with_polynomial_data X n) (ψ : X → ℝ) : Prop := ∀ (i k : ℕ) (V : structure_with_polynomial_data (A.finite_intermediate_fields i) (k + 1)) (L : A.finite_intermediate_fields i → ℝ)
  (c : ℝ), V.connected_branch_chart → MapsTo (A.proj i) V.Ω U.Ω → (∀ l, V.polynomial_growth_holomorphic fun x => U.p (A.proj i x) l) → V.is_difference_of_basis_elements L →
  0 < c → (∃ᶠ j in atTop, ∃ h : i ≤ j, c * (A.N j).index ≤ dim ((V.pull (A.borel_step h)).bounded_function_subalgebra (L ∘ A.borel_step h))) →
    ∃ᶠ l in integer_real_part_set k, (V.line_chart l).frame_degree (ψ ∘ A.proj i) ≤ 2 * (V.line_chart l).frame_degree L

end dynamical_system_data

def dual_subfield_closure : Prop := ∀ (X : Type) [TopologicalSpace X] (A : dynamical_system_data X) (j : ℕ), 0 < (A.N j).index ∧
  (∀ (n : ℕ) (U : structure_with_polynomial_data X n), U.degree_d_covering (A.proj j) (A.N j).index) ∧ IsCoveringMap (A.proj j) ∧
  valid_polarization_structure (A.N j) (Quotient.mk'' : A.Z → A.finite_intermediate_fields j) univ ∧
  (∀ g : A.G, ∃ e : A.finite_intermediate_fields j ≃ₜ A.finite_intermediate_fields j, ∀ z, e (Quotient.mk'' z) = Quotient.mk'' (g • z)) ∧
  ∀ i (h : i ≤ j), A.proj i ∘ A.borel_step h = A.proj j ∧ IsCoveringMap (A.borel_step h) ∧
    ∀ (n : ℕ) (V : structure_with_polynomial_data (A.finite_intermediate_fields i) n), V.degree_d_covering (A.borel_step h) ((A.N j).relIndex (A.N i))

def admissible_axioms : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X n), U.valid_branch_chart →
  (∀ σ, U.power_series_interpolation_condition σ → (∀ f, U.polynomial_growth_holomorphic f → MeromorphicAt (f ∘ σ) 0) ∧ (∀ φ, U.is_difference_of_basis_elements φ → ∃ a : ℤ, log_growth_condition_height_bound_conjectures_3 σ φ a) ∧
    ∀ φ, U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation φ → ∃ a, log_growth_condition_height_bound_conjectures_3 σ φ a) ∧
  ∀ (k : ℕ) (Y : Type) [TopologicalSpace Y] (V : structure_with_polynomial_data Y k) (ι : Y → X), V.valid_branch_chart → ContinuousOn ι V.Ω →
    MapsTo ι V.Ω U.Ω → (∀ i, V.polynomial_growth_holomorphic fun y => U.p (ι y) i) → (∀ σ, V.power_series_interpolation_condition σ → U.power_series_interpolation_condition (ι ∘ σ)) ∧
      (∀ f, U.polynomial_growth_holomorphic f → V.polynomial_growth_holomorphic (f ∘ ι)) ∧ (∀ B, U.admissible_data_condition_linear_recurrence_and_polynomial_bounds B → V.admissible_data_condition_linear_recurrence_and_polynomial_bounds (B ∘ ι)) ∧
      ∀ φ, U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation φ → V.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation (φ ∘ ι)

def nevanlinna_main_theorem : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X n) (A : dynamical_system_data X) (ψ : X → ℝ),
  U.valid_branch_chart → U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation ψ → A.meromorphic_order_bound U ψ → A.height_bounded_by U ψ

def order_triviality_main : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X n) (A : dynamical_system_data X) (θ : X → ℝ),
  U.valid_branch_chart → U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation θ → A.trivial_order_condition U θ → U.countability_condition θ → A.constant_pullback U

end bounded_height_framework.height_bound_conjectures_2
