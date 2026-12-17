import Mathlib

noncomputable section

open Filter Topology
open scoped InnerProductSpace

namespace derivation_frame_existence.spectral_sl2_analytic

variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]

def auxiliary_data_transcendence_bounded_freeness (X Y : Module.End ℂ S) : Prop := ∀ u v, ⟪X u, v⟫_ℂ = ⟪u, Y v⟫_ℂ

theorem auxiliary_data_transcendence_bounded_freeness.symm {X Y : Module.End ℂ S} (h : auxiliary_data_transcendence_bounded_freeness X Y) : auxiliary_data_transcendence_bounded_freeness Y X := fun u v => by
  rw [← inner_conj_symm, ← h v u, inner_conj_symm]

section w_section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure canonical_commutation_relations (c c' : ι → Module.End ℂ S) (π : ℕ → Module.End ℂ S) : Prop where
  adj : ∀ i, auxiliary_data_transcendence_bounded_freeness (c i) (c' i)
  comm : ∀ i j, Commute (c i) (c j)
  comm' : ∀ i j, Commute (c' i) (c' j)
  commutation_rel : ∀ i j, c i * c' j - c' j * c i = if i = j then 1 else 0
  symm : ∀ k, auxiliary_data_transcendence_bounded_freeness (π k) (π k)
  idem : ∀ j k, j ≤ k → π j * π k = π j ∧ π k * π j = π j
  zero : π 0 = 0
  shift : ∀ i k, c i * π (k + 1) = π k * c i
  shift' : ∀ i k, c' i * π k = π (k + 1) * c' i

structure projection_approximation_properties (c c' : ι → Module.End ℂ S) (π : ℕ → Module.End ℂ S) : Prop where
  fin : ∀ k, FiniteDimensional ℂ (LinearMap.range (π k))
  lim : ∀ u, Tendsto (fun k => π k u) atTop (𝓝 u)
  distance_p1X_2L : ∀ (k : ℕ) u, k * ‖u - π k u‖ ^ 2 ≤ ∑ i, ‖c i u‖ ^ 2
  cyc : ∀ W : Submodule ℂ S, (∀ w, (∀ i, c i w = 0) → w ∈ W) → (∀ i, ∀ u ∈ W, c' i u ∈ W) → ∀ k u, π k u ∈ W

def bounded_orbit_subsequence_convergence (c : ι → Module.End ℂ S) : Prop := ∀ u : ℕ → S, (∃ B, ∀ k, ‖u k‖ ≤ B) →
  (∀ i (j : ℕ), ∃ B, ∀ k, ‖(c i ^ j) (u k)‖ ≤ B) → ∃ (v : S) (σ : ℕ → ℕ), StrictMono σ ∧ Tendsto (u ∘ σ) atTop (𝓝 v)

structure anticommutation_relations (e e' : ι → Module.End ℂ S) : Prop where
  adj : ∀ i, auxiliary_data_transcendence_bounded_freeness (e i) (e' i)
  anti : ∀ i j, e i * e j + e j * e i = 0
  anticomm_relation : ∀ i j, e' i * e' j + e' j * e' i = 0
  eval_shift_hom : ∀ i j, e i * e' j + e' j * e i = if i = j then 1 else 0

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

structure coefficient_isometry (co : S →ₗ[ℂ] (ι → ℕ) → V) : Prop where
  inner : ∀ u v, HasSum (fun α => ⟪co u α, co v α⟫_ℂ) ⟪u, v⟫_ℂ
  range : ∀ f, (∃ u, co u = f) ↔ ∀ j : ℕ, Summable fun α : ι → ℕ => (1 + ∑ i, (α i : ℝ)) ^ j * ‖f α‖ ^ 2

structure creation_annihilation_cutoff_action (co : S →ₗ[ℂ] (ι → ℕ) → V) (c c' : ι → Module.End ℂ S) (π : ℕ → Module.End ℂ S) : Prop where
  down : ∀ i u α, co (c i u) α = ((Real.sqrt ((α i : ℝ) + 1) : ℝ) : ℂ) • co u (α + Pi.single i 1)
  up : ∀ i u α, co (c' i u) α = ((Real.sqrt (α i : ℝ) : ℝ) : ℂ) • co u (α - Pi.single i 1)
  cut : ∀ k u α, co (π k u) α = if ∑ i, α i < k then co u α else 0

end w_section

def exists_fock_space_realization : Prop := ∀ (ι V : Type) [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V],
  ∃ (S : Type) (_ : NormedAddCommGroup S) (_ : InnerProductSpace ℂ S) (co : S →ₗ[ℂ] (ι → ℕ) → V), coefficient_isometry co

def fock_realization_uniqueness : Prop := ∀ (ι V S : Type) [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup S] [InnerProductSpace ℂ S] (co : S →ₗ[ℂ] (ι → ℕ) → V), coefficient_isometry co →
  Function.Injective co ∧ (∃ c c' π, creation_annihilation_cutoff_action co c c' π) ∧
    ∀ T : Module.End ℂ V, ∃ X : Module.End ℂ S, ∀ u α, co (X u) α = T (co u α)

def fock_implies_ccr : Prop := ∀ (ι V S : Type) [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] (co : S →ₗ[ℂ] (ι → ℕ) → V) (c c' : ι → Module.End ℂ S)
  (π : ℕ → Module.End ℂ S), coefficient_isometry co → creation_annihilation_cutoff_action co c c' π → canonical_commutation_relations c c' π

def fock_implies_projection_approximation : Prop := ∀ (ι V S : Type) [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup S] [InnerProductSpace ℂ S] (co : S →ₗ[ℂ] (ι → ℕ) → V)
  (c c' : ι → Module.End ℂ S) (π : ℕ → Module.End ℂ S), coefficient_isometry co → creation_annihilation_cutoff_action co c c' π → projection_approximation_properties c c' π

def fock_implies_bounded_orbit_convergence_fock_space_operator_algebra_2 : Prop := ∀ (ι V S : Type) [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup S] [InnerProductSpace ℂ S] (co : S →ₗ[ℂ] (ι → ℕ) → V)
  (c c' : ι → Module.End ℂ S) (π : ℕ → Module.End ℂ S), coefficient_isometry co → creation_annihilation_cutoff_action co c c' π → bounded_orbit_subsequence_convergence c

def decomposition_data_ball_containment_transcendence : Prop := ∀ (κ V S : Type) [Fintype κ] [DecidableEq κ] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] (co : S →ₗ[ℂ] (κ ⊕ κ → ℕ) → V) (c c' : κ ⊕ κ → Module.End ℂ S)
  (π : ℕ → Module.End ℂ S) (v : V), coefficient_isometry co → creation_annihilation_cutoff_action co c c' π → ∃ l : S →ₗ[ℂ] ℂ,
    (∀ u, HasSum (fun α : κ → ℕ => ⟪v, co u (Sum.elim α α)⟫_ℂ) (l u)) ∧ ∀ i u, l (c (.inr i) u) = l (c' (.inl i) u)

def exists_orthogonal_nilpotent_pair : Prop := ∀ n : ℕ, ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V)
  (_ : FiniteDimensional ℂ V) (e e' : Fin n ⊕ Fin n → Module.End ℂ V) (v : V), anticommutation_relations e e' ∧ ‖v‖ = 1 ∧
    ∀ i, e' (.inl i) v = 0 ∧ e (.inr i) v = 0

def elliptic_regularity_estimate : Prop := ∀ (ι S : Type) [Fintype ι] [DecidableEq ι] [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  (c c' : ι → Module.End ℂ S) (π : ℕ → Module.End ℂ S) (Q : Module.End ℂ S) (B : Set (Module.End ℂ S)),
  canonical_commutation_relations c c' π → projection_approximation_properties c c' π → bounded_orbit_subsequence_convergence c → auxiliary_data_transcendence_bounded_freeness Q Q → Q ∈ B → (∀ i, c i ∈ B) →
  (∀ X ∈ B, ∀ i, c i * X - X * c i ∈ B ∧ c' i * X - X * c' i ∈ B) → (∀ X ∈ B, ∃ C, ∀ u, ‖X u‖ ≤ C * (‖u‖ + ‖Q u‖)) →
    ∃ (m : ℕ) (C : ℝ), (∀ u, ‖u‖ ≤ C * (‖Q u‖ + ‖π m u‖)) ∧ Function.Surjective (Q * Q + π m : Module.End ℂ S)

variable (S) in
structure cone_polynomial_data where
  (D D' H G : Module.End ℂ S)
  γ : ℝ
  gamma_nonneg_2 : 0 ≤ γ
  adj : auxiliary_data_transcendence_bounded_freeness D D'
  sq : D * D = 0
  sq' : D' * D' = 0
  weight_split_5 : auxiliary_data_transcendence_bounded_freeness H H
  weight_split_4 : auxiliary_data_transcendence_bounded_freeness G G
  split : H + (D * D' + D' * D) * G = 1
  d_h_eq_zero : D * H = 0
  h_d_prime_h_eq_zero : D' * H = 0
  HD : H * D = 0
  h_d_prime_zero : H * D' = 0
  group_action_analytic_chart_data : H * G = 0
  comm : ∀ X, Commute X (D * D' + D' * D) → Commute X H ∧ Commute X G
  fin : FiniteDimensional ℂ (LinearMap.range H)
  distance_p1X_2L : ∀ u, ‖u - H u‖ ≤ γ * (‖D u‖ + ‖D' u‖)

def kahler_decomposition_exists : Prop := ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (D D' π : Module.End ℂ S) (C : ℝ),
  auxiliary_data_transcendence_bounded_freeness D D' → D * D = 0 → auxiliary_data_transcendence_bounded_freeness π π → π * π = π → FiniteDimensional ℂ (LinearMap.range π) →
  (∀ u, ‖u‖ ≤ C * (‖(D + D') u‖ + ‖π u‖)) → Function.Surjective ((D + D') * (D + D') + π : Module.End ℂ S) →
    ∃ h : cone_polynomial_data S, h.D = D ∧ h.D' = D'

def inv_fun_decode (D D' : Module.End ℂ S) (u : S) : ℝ := ‖u‖ + ‖D u‖ + ‖D' u‖

structure kahler_pair_anticommutation (D D' P P' : Module.End ℂ S) : Prop where
  adj : auxiliary_data_transcendence_bounded_freeness D D'
  sq : D * D = 0
  h_weight_split : auxiliary_data_transcendence_bounded_freeness P P'
  nilpotency : P * P = 0
  sq' : D' * D' = 0
  nilpotent_sq : P' * P' = 0
  mv_poly_with_list_vars_type : D * P + P * D = 0
  anticommutator_zero : D * P' + P' * D = 0
  anticommutation_eq : D' * P + P * D' = 0
  anticommutator_eq_zero : D' * P' + P' * D' = 0
  real_laplacian_complex : P * P' + P' * P = D * D' + D' * D

structure shift_operator_data (D D' P P' x x' A A' : Module.End ℂ S) : Prop where
  adj : auxiliary_data_transcendence_bounded_freeness x x'
  normal : Commute x x'
  weight_split_2 : auxiliary_data_transcendence_bounded_freeness A A'
  formal_derivative_coefficientwise : Commute D x
  commute_d_x : Commute D' x'
  ten_var_poly : Commute P' x
  commute_condition : Commute P x'
  linear_expansion_of_A : A = P * x - x * P
  commutator_eq_x : A' = x' * P' - P' * x'
  h_a_sq_zero : A * A = 0
  a_prime_sq_zero : A' * A' = 0

structure perturbation_bound_data (h h₁ : cone_polynomial_data S) (P P' x x' A A' : Module.End ℂ S) (δ : ℝ) : Prop where
  kahler : kahler_pair_anticommutation h.D h.D' P P'
  shift : shift_operator_data h.D h.D' P P' x x' A A'
  divided_power_deriv_eq_coeff_mul : h₁.D = h.D + A
  perturbation_eq : h₁.D' = h.D' + A'
  nonneg : 0 ≤ δ
  small : δ ≤ 1 / 4
  bound : ∀ u, (h.γ + 1) * ‖A u‖ ≤ δ * inv_fun_decode h.D h.D' u
  bound' : ∀ u, (h.γ + 1) * ‖A' u‖ ≤ δ * inv_fun_decode h.D h.D' u

def cone_polynomial_data.swap_2 (h : cone_polynomial_data S) : cone_polynomial_data S where
  D := h.D'
  D' := h.D
  H := h.H
  G := h.G
  γ := h.γ
  gamma_nonneg_2 := h.gamma_nonneg_2
  adj := h.adj.symm
  sq := h.sq'
  sq' := h.sq
  weight_split_5 := h.weight_split_5
  weight_split_4 := h.weight_split_4
  split := by rw [add_comm (h.D' * h.D)]; exact h.split
  d_h_eq_zero := h.h_d_prime_h_eq_zero
  h_d_prime_h_eq_zero := h.d_h_eq_zero
  HD := h.h_d_prime_zero
  h_d_prime_zero := h.HD
  group_action_analytic_chart_data := h.group_action_analytic_chart_data
  comm := fun X hX => h.comm X (by rwa [add_comm] at hX)
  fin := h.fin
  distance_p1X_2L := fun u => by rw [add_comm]; exact h.distance_p1X_2L u

theorem perturbation_bound_data.swap_2 {h h₁ : cone_polynomial_data S} {P P' x x' A A' : Module.End ℂ S} {δ : ℝ} (N : perturbation_bound_data h h₁ P P' x x' A A' δ) :
    perturbation_bound_data h.swap_2 h₁.swap_2 P' P (-x') (-x) A' A δ where
  kahler := ⟨N.kahler.adj.symm, N.kahler.sq', N.kahler.h_weight_split.symm, N.kahler.nilpotent_sq, N.kahler.sq, N.kahler.nilpotency,
    N.kahler.anticommutator_eq_zero, N.kahler.anticommutation_eq, N.kahler.anticommutator_zero, N.kahler.mv_poly_with_list_vars_type, by
      rw [add_comm, N.kahler.real_laplacian_complex, add_comm]; rfl⟩
  shift := ⟨fun u v => by simp [N.shift.adj.symm u v], N.shift.normal.symm.neg_left.neg_right, N.shift.weight_split_2.symm,
    N.shift.commute_d_x.neg_right, N.shift.formal_derivative_coefficientwise.neg_right, N.shift.commute_condition.neg_right, N.shift.ten_var_poly.neg_right,
    by rw [N.shift.commutator_eq_x]; noncomm_ring, by rw [N.shift.linear_expansion_of_A]; noncomm_ring, N.shift.a_prime_sq_zero, N.shift.h_a_sq_zero⟩
  divided_power_deriv_eq_coeff_mul := N.perturbation_eq
  perturbation_eq := N.divided_power_deriv_eq_coeff_mul
  nonneg := N.nonneg
  small := N.small
  bound := fun u => by have := N.bound' u; simp only [inv_fun_decode, cone_polynomial_data.swap_2] at this ⊢; linarith
  bound' := fun u => by have := N.bound u; simp only [inv_fun_decode, cone_polynomial_data.swap_2] at this ⊢; linarith

def cone_polynomial_data.term (h : cone_polynomial_data S) (A : Module.End ℂ S) (k : ℕ) : Module.End ℂ S := (-(h.D' * h.G * A)) ^ k

def eight_fold_decomposition (h h₁ : cone_polynomial_data S) (A : Module.End ℂ S) (β w : S) : Prop :=
  Tendsto (fun N => h₁.H (∑ k ∈ Finset.range N, h.term A k β)) atTop (𝓝 w)

def witt_vector_bounded_forms : Prop := ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (h h₁ : cone_polynomial_data S)
  (P P' x x' A A' : Module.End ℂ S) (δ : ℝ), perturbation_bound_data h h₁ P P' x x' A A' δ → ∀ β, h.H β = β →
  (∀ k, h.D (h.term A (k + 1) β) = -A (h.term A k β) ∧ h.D' (h.term A k β) = 0 ∧ h.H (h.term A (k + 1) β) = 0 ∧
    inv_fun_decode h.D h.D' (h.term A k β) ≤ δ ^ k * ‖β‖) ∧ ‖h.term A 1 β‖ ^ 2 = ‖x β‖ ^ 2 - ‖h.H (x β)‖ ^ 2

def perturbation_solvability : Prop := ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (h h₁ : cone_polynomial_data S)
  (P P' x x' A A' : Module.End ℂ S) (δ : ℝ), perturbation_bound_data h h₁ P P' x x' A A' δ →
  (∃ U : Module.End ℂ S, ∀ β, h.H β = β → eight_fold_decomposition h h₁ A β (U β) ∧ h₁.H (U β) = U β) ∧
    ∀ u, h₁.H u = u → h.H u = 0 → u = 0

def solution_norm_estimate : Prop := ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (h h₁ : cone_polynomial_data S)
  (P P' x x' A A' : Module.End ℂ S) (δ : ℝ), perturbation_bound_data h h₁ P P' x x' A A' δ → ∀ β w, h.H β = β → eight_fold_decomposition h h₁ A β w →
    ‖w‖ ^ 2 ≤ ‖β‖ ^ 2 + ‖h.H (x' β)‖ ^ 2 - ‖h.H (x β)‖ ^ 2 + 20 * δ ^ 3 * ‖β‖ ^ 2

def cons_derivations (K A y : Module.End ℂ S) : Module.End ℂ S :=
  y - (y * K * A + A * K * y) + (y * K * A * K * A + A * K * y * K * A + A * K * A * K * y)

def inner_product_approximation_bound_fock_space_operator_algebra : Prop := ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (h h₁ : cone_polynomial_data S)
  (P P' x x' A A' : Module.End ℂ S) (δ : ℝ), perturbation_bound_data h h₁ P P' x x' A A' δ → ∀ β β' w w', h.H β = β → h.H β' = β' →
  eight_fold_decomposition h h₁ A β w → eight_fold_decomposition h.swap_2 h₁.swap_2 A' β' w' → ⟪w', w⟫_ℂ = ⟪β', β⟫_ℂ ∧
    ∀ (y : Module.End ℂ S) (c : ℝ), Commute y h₁.D → (∀ u v, ‖⟪v, y u⟫_ℂ‖ ≤ c * inv_fun_decode h.D h.D' v * inv_fun_decode h.D h.D' u) →
      ‖⟪w', y w⟫_ℂ - ⟪β', cons_derivations (h.D' * h.G) A y β⟫_ℂ‖ ≤ 20 * c * δ ^ 3 * ‖β'‖ * ‖β‖

end derivation_frame_existence.spectral_sl2_analytic
