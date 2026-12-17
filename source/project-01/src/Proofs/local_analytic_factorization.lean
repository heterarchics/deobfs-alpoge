import Proofs.product_manifold_charts
import Proofs.algebraic_patching_data

noncomputable section

open MvPolynomial Topology derivation_frame_existence MeasureTheory UniformSpace
open Filter hiding map
open Matrix hiding vec
open scoped InnerProductSpace ContDiff ComplexOrder

namespace ideal_saturation_main_theorems

variable {σ : monomial_kind} {J' : Type}

def approx_def.nil_list (J : Type) (ϑ : multilinear_map_type σ J') : Prop :=
  universal_patching_property J J' fun _ U _ G' P => ∀ y ∈ U, ∀ v : Fin (σ.r * σ.n + 1) → _, iterate_system ϑ G' P y v = 0
def approx_def.const (J : Type) (ν : (J' → hermitian_complex_structure σ.N') → algebraic_patch_data σ ℂ → ℝ) : Prop :=
  universal_patching_property J J' fun _ U _ G' P => ∀ y ∈ U, ∀ᶠ y' in 𝓝 y, ν (G' y') (P y') = ν (G' y) (P y)
def approx_def.hensel_derivative_val_one_factorization (J : Type) (θ : V_sum σ.N' J') (ϑ : multilinear_map_type σ J') (ν : (J' → hermitian_complex_structure σ.N') → algebraic_patch_data σ ℂ → ℝ) : Prop :=
  universal_patching_property J J' fun _ U _ G' P => ∀ y ∈ U, ∀ (j : ℕ) (v₀) (v : Fin j → _),
    ‖iterate_system ϑ G' P y (Fin.cons v₀ v : Fin (j + 1) → _)‖ ≤ ν (G' y) (P y) * ‖coefficient_true_branch σ.d' θ G' y v₀‖ * ‖iterate_system ϑ G' P y v‖
def approx_def.c_prime_is_valid (J : Type) (ϑ : multilinear_map_type σ J') : Prop :=
  universal_patching_property J J' fun p U _ G' P => ∀ y ∈ U, ∃ (m : ℕ) (T : (Fin p → ℂ) → (Fin m → ℂ) →ₗ[ℂ] lp_two_complex),
    (∀ a b, ContinuousAt (fun y' => ⟪T y' a, T y' b⟫_ℂ) y) ∧ Function.Injective (T y) ∧ ∀ (j : ℕ) (v : Fin j → _),
      ∃ η : (Fin p → ℂ) → Fin m → ℂ, AnalyticAt ℂ η y ∧ ∀ᶠ y' in 𝓝 y, iterate_system ϑ G' P y' v = T y' (η y')
def approx_def.last_active_index (J : Type) (ϑ : multilinear_map_type σ J') : Prop :=
  universal_patching_property J J' fun p U _ G' P => ∀ y ∈ U, ∀ (j m : ℕ) (v : Fin m → Fin j → Fin p → ℂ),
    (∀ a v₀, iterate_system ϑ G' P y (Fin.cons v₀ (v a) : Fin (j + 1) → _) = 0) → 0 < gram_determinant_derivation_frame_existence (fun a => iterate_system ϑ G' P y (v a)) → ∀ w,
      local_lower_bound_via_analytic (fun t => gram_determinant_derivation_frame_existence fun a => iterate_system ϑ G' P (y + t • w) (v a)) 0 0
def approx_def.first (J : Type) (ϑ : multilinear_map_type σ J') : Prop :=
  universal_patching_property J J' fun _ U _ G' P => ∀ y ∈ U, iterate_system ϑ G' P y ![] ≠ 0 → ∀ w,
    local_lower_bound_via_analytic (fun t => ‖iterate_system ϑ G' P (y + t • w) ![]‖ ^ 2) 0 (-(‖iterate_system ϑ G' P y ![w]‖ ^ 2 / ‖iterate_system ϑ G' P y ![]‖ ^ 2))
def approx_def.map_ne_zero_2 (J : Type) (ϑ : multilinear_map_type σ J') : Prop :=
  universal_patching_property J J' fun _ U _ G' P => ∀ y ∈ U, iterate_system ϑ G' P y ![] = 0 → ∀ x ∈ span_set (G' y), ∀ β w,
    (∀ a, w a ∈ base_to_add_hom (gen (G' y)) (RingHom.id ℂ) x) → (P y).eval_2 (RingHom.id ℂ) β x w = 0
def approx_def.growth_estimate (J : Type) (u u' : ℕ) (ϑ : multilinear_map_type σ J') : Prop :=
  ∃ B : ℝ, universal_patching_property J J' fun p U G G' P => ∀ (G₁ : (Fin p → ℂ) → J → hermitian_complex_structure σ.N)
    (g : (Fin p → ℂ) → Matrix (Fin σ.N) (Fin σ.N) ℂ), good_family_structure σ.n σ.d 0 0 U G₁ →
    (∀ i j, AnalyticOnNhd ℂ (fun y => g y i j) U) →
    (∀ y ∈ U, (g y).det ≠ 0 ∧ ∀ x, x ∈ span_set (G₁ y) ↔ (g y).mulVec x ∈ span_set (G y)) →
    ∀ y ∈ U, ∀ (j : ℕ) (v : Fin j → Fin p → ℂ) (R ρ : ℝ), 1 ≤ R → 0 ≤ ρ →
      (∀ m α, ‖(G₁ y m).coeff α‖ ≤ R ∧ ∀ i, ‖(tuple_l_a_P_Q_R σ.d G₁ y (v i) m).coeff α‖ ≤ 1) →
      (∀ x ∈ span_set (G₁ y), ‖x‖ = 1 → ∃ (ι : Fin (σ.N - (σ.n + 1)) → J) (κ : Fin (σ.N - (σ.n + 1)) → Fin σ.N),
        ρ ≤ ‖eval x (det_update_col_def (G₁ y) ι κ)‖) →
      ‖iterate_system ϑ G' P y v‖ * ρ ^ (u' * j) ≤ (B * R ^ u) ^ j * ‖iterate_system ϑ G' P y ![]‖
def approx_def.sup_2 (J : Type) (ϑ : multilinear_map_type σ J') (ν : (J' → hermitian_complex_structure σ.N') → algebraic_patch_data σ ℂ → ℝ) : Prop :=
  universal_patching_property J J' fun _ U G G' P => ∀ y ∈ U, ∀ s : ℝ, (∀ x ∈ span_set (G' y), ∀ β, eval x ((P y).h β) ≠ 0 →
      ∀ w : Fin σ.r → Fin (σ.n + 1) → Fin σ.N → ℂ,
        (∀ i, (∀ a, w i a ∈ base_to_add_hom (gen (G y)) (RingHom.id ℂ) ((P y).scaled_y0 (RingHom.id ℂ) β x i)) ∧
          ∀ S : Fin (σ.n + 1) → Fin σ.N,
            ‖(Matrix.of fun a b => w i a (S b)).det‖ ≤ ‖(P y).scaled_y0 (RingHom.id ℂ) β x i‖ ^ (σ.n + 1)) →
        ‖eval x ((P y).u β) / eval x ((P y).h β) *
          ∏ i, (Matrix.of fun a b => w i a ((Fin.cons (σ.l β i) (σ.S β i) : Fin (σ.n + 1) → _) b)).det‖ ≤ s) →
    ‖iterate_system ϑ G' P y ![]‖ ^ 2 ≤ ν (G' y) (P y) * s ^ 2
def approx_def.top_val (J : Type) (ϑ : multilinear_map_type σ J') : Prop :=
  universal_patching_property J J' fun p U _ G' P => Nonempty (Fin σ.q) →
    ∃ (D : ℕ → Set ((Fin p → ℂ) × (Fin σ.r × Fin σ.n → ℂ)))
      (x : ℕ → (Fin p → ℂ) × (Fin σ.r × Fin σ.n → ℂ) → Fin σ.N' → ℂ) (β : ℕ → Fin σ.q),
      (∀ i, MeasurableSet (D i) ∧ ∀ z ∈ D i, z.1 ∈ U ∧ AnalyticAt ℂ (x i) z ∧ eval (x i z) ((P z.1).h (β i)) ≠ 0 ∧
        (∀ᶠ z' in 𝓝 z, x i z' ∈ span_set (G' z'.1)) ∧
        ∀ i', ∀ z' ∈ D i', ∀ t : ℂ, z'.1 = z.1 → x i' z' = t • x i z → i' = i ∧ z' = z) ∧
      ∀ y ∈ U, ENNReal.ofReal (‖iterate_system ϑ G' P y ![]‖ ^ 2) ≤ ∑' i, ∫⁻ z in {z | (y, z) ∈ D i},
        ‖(P y).eval_2 (RingHom.id ℂ) (β i) (x i (y, z)) fun a => fderiv ℂ (x i) (y, z) (0, Pi.single a 1)‖ₑ ^ 2

end ideal_saturation_main_theorems

namespace ideal_saturation_main_theorems.spectral_sl2_analytic
open derivation_frame_existence.spectral_sl2_analytic

variable {σ : monomial_kind} {J J' : Type}

def main_result_6_2 (p : E (σ.r * σ.n) → E σ.N') (y : E (σ.r * σ.n)) (a : Fin σ.r × Fin σ.n) : E σ.N' := primrec_encode_pair_iff p y (finProdFinEquiv a)

def omega_consistency (G' : J' → hermitian_complex_structure σ.N') (P : algebraic_patch_data σ ℂ) {Z : compact_riemannian_manifold_data (σ.r * σ.n)} (ε : Z.M → sq_matrix σ.N') (Ω : Z.M → ℂ) : Prop :=
  good_configuration_coupling_entropy_bounds (n := σ.r * σ.n) Ω ∧ ∀ (c : refined_local_solution_data (σ.r * σ.n) Z.M) p x β, complex_differentiable_chart c → sieve_parameter_conditions G' ε c p x → eval (p (c x)) (P.h β) ≠ 0 →
    pullback_scalar_scaled Ω c (c x) = P.eval_2 (RingHom.id ℂ) β (p (c x)) (main_result_6_2 p (c x))
def e_consistency (G' : J' → hermitian_complex_structure σ.N') (P : algebraic_patch_data σ ℂ) {M : Type} (ε : M → sq_matrix σ.N') (g : sq_matrix σ.N) (e : Fin σ.r → M → sq_matrix σ.N) :
    Prop := ∀ x ∈ span_set G', ∀ β z i, eval x (P.h β) ≠ 0 → ε z = proj_comp_distrib x → e i z = proj_comp_distrib (g *ᵥ P.scaled_y0 (RingHom.id ℂ) β x i)

structure matrix_step_function_data_structure (σ : monomial_kind) (J' : Type) where
  m : ℕ
  𝒢 : clifford_module_structure (σ.r * σ.n) (Fin m → ℂ)
  Z : (J' → hermitian_complex_structure σ.N') → compact_riemannian_manifold_data (σ.r * σ.n)
  ε : ∀ G', (Z G').M → sq_matrix σ.N'
  K : ∀ G', cone_data_transcendence_cone_existence 𝒢 (Z G')
  Ω : ∀ G', algebraic_patch_data σ ℂ → (Z G').M → ℂ
  e : ∀ G', algebraic_patch_data σ ℂ → Fin σ.r → (Z G').M → sq_matrix σ.N
  γ : ∀ G', algebraic_patch_data σ ℂ → Fin σ.r → (Z G').M → sq_matrix (σ.r * σ.n)
  θ : V_sum σ.N' J'
  ϑ : multilinear_map_type σ J'

def matrix_step_function_data_structure.ν (D : matrix_step_function_data_structure σ J') (G' : J' → hermitian_complex_structure σ.N') (P : algebraic_patch_data σ ℂ) : ℝ := √((D.K G').rank_in_subset : ℝ) +
  (σ.N : ℝ) ^ ((σ.n + 1) * σ.r) * |∫ x, (∑ i, D.γ G' P i x).det.re / ((D.Z G').g x).det.re ∂(D.K G').μ|

def matrix_step_function_data_structure.density_condition_good_points_density (D : matrix_step_function_data_structure σ J') (J : Type) : Prop := ∀ G',
  (∃ (Z' : compact_riemannian_manifold_data (σ.r * σ.n)) (ε' : Z'.M → sq_matrix σ.N'), projection_structure_step_filtration_projection σ.d' G' Z' ε') → projection_structure_step_filtration_projection σ.d' G' (D.Z G') (D.ε G') ∧
    (∀ k, (D.K G').rank_in_subset = k → ∃ (b : Fin k → Completion (D.K G').S) (ι : EuclideanSpace ℂ (Fin k × Fin k) →ₗᵢ[ℂ] lp_two_complex)
      (ι' : EuclideanSpace ℂ (Fin k) →ₗᵢ[ℂ] lp_two_complex), (D.K G').P.matrix_submodule_retraction b ∧
      (∀ ξ μ, homogeneous_ideal_vanishing_condition σ.d' G' ξ (D.ε G') μ → D.θ G' ξ = ((√(k : ℝ) : ℝ) : ℂ)⁻¹ • ι (to_int_finsupp (self_matrix_representation b ((D.K G').a_component μ)))) ∧
      ∀ P (j : ℕ) (ξ : Fin j → _) (μ : Fin j → _), (∀ i, homogeneous_ideal_vanishing_condition σ.d' G' (ξ i) (D.ε G') (μ i)) →
        D.ϑ G' P j ξ = ι' (ev ((D.K G').mk_word b (List.ofFn μ) (D.Ω G' P)))) ∧
    ∀ (G : J → hermitian_complex_structure σ.N) P, patching_condition G G' P → omega_consistency G' P (D.ε G') (D.Ω G' P) ∧ e_consistency G' P (D.ε G') 1 (D.e G' P) ∧
      ∀ i, is_semi_positive_with_factorization (D.e G' P i) (D.γ G' P i)

def induction_on_construction (q : ∀ (σ : monomial_kind) (J J' : Type) [Fintype J] [Fintype J'] (h_data : matrix_step_function_data_structure σ J'), Prop) : Prop :=
  ∀ (σ : monomial_kind) (J J' : Type) [Fintype J] [Fintype J'] (D : matrix_step_function_data_structure σ J'), D.density_condition_good_points_density J → q σ J J' D

def universal_property_spectral_sl2_analytic_2 (q : ∀ (σ : monomial_kind) (J J' : Type) (_G : J → hermitian_complex_structure σ.N) (spectral_param : J' → hermitian_complex_structure σ.N') (_P : algebraic_patch_data σ ℂ)
    (Z : compact_riemannian_manifold_data (σ.r * σ.n)) (_ε : Z.M → sq_matrix σ.N'), Prop) : Prop := ∀ (σ : monomial_kind) (J J' : Type) (G : J → hermitian_complex_structure σ.N)
  (G' : J' → hermitian_complex_structure σ.N') (P : algebraic_patch_data σ ℂ) (Z : compact_riemannian_manifold_data (σ.r * σ.n)) (ε : Z.M → sq_matrix σ.N'), patching_condition G G' P → projection_structure_step_filtration_projection σ.d' G' Z ε →
    q σ J J' G G' P Z ε

def analytic_homogeneity_condition : Prop := ∀ (σ : monomial_kind) (J J' : Type), ideal_saturation_main_theorems.universal_patching_property (σ := σ) J J' fun p U _ _ P => ∀ y ∈ U, ∀ x β,
  AnalyticAt ℂ (fun q : E σ.N' × E p => eval q.1 ((P q.2).h β)) (x, y) ∧
  (∀ a : ℂ, a ≠ 0 → eval (a • x) ((P y).h β) = a ^ σ.e * eval x ((P y).h β) ∧
    (P y).scaled_y0 (RingHom.id ℂ) β (a • x) = (P y).scaled_y0 (RingHom.id ℂ) β x) ∧
  (eval x ((P y).h β) ≠ 0 → (∀ i, AnalyticAt ℂ (fun q : E σ.N' × E p => (P q.2).scaled_y0 (RingHom.id ℂ) β q.1 i) (x, y)) ∧
    ∀ w, AnalyticAt ℂ (fun q : (E σ.N' × E p) × (Fin σ.r × Fin σ.n → E σ.N') =>
      (P q.1.2).eval_2 (RingHom.id ℂ) β q.1.1 q.2) ((x, y), w))

def cramer_determinant_formula : Prop := universal_property_spectral_sl2_analytic_2 fun σ _ _ _ G' P _ ε => (∃ Ω, omega_consistency G' P ε Ω) ∧
  (omega_consistency G' P ε 0 → ∀ x ∈ span_set G', ∀ β w, (∀ a, w a ∈ base_to_add_hom (gen G') (RingHom.id ℂ) x) →
    P.eval_2 (RingHom.id ℂ) β x w = 0) ∧
  ∀ (p : E (σ.r * σ.n) → E σ.N') y β, AnalyticAt ℂ p y → eval (p y) (P.h β) ≠ 0 →
    (∀ i, AnalyticAt ℂ (fun z => P.scaled_y0 (RingHom.id ℂ) β (p z) i) y) ∧ P.eval_2 (RingHom.id ℂ) β (p y) (main_result_6_2 p y) =
      eval (p y) (P.u β) / eval (p y) (P.h β) * (Matrix.of fun a b : Fin σ.r × Fin σ.n =>
        primrec_encode_pair_iff (fun z => P.scaled_y0 (RingHom.id ℂ) β (p z) b.1) y (finProdFinEquiv a) (σ.S β b.1 b.2)).det
def invertible_matrix_section_property : Prop := universal_property_spectral_sl2_analytic_2 fun σ _ _ _ G' P Z ε => ∀ g : sq_matrix σ.N, g.det ≠ 0 → (∃ e, e_consistency G' P ε g e) ∧
  ∀ e, e_consistency G' P ε g e → (∀ i x, ∃ c q, local_analytic_factorization_spectral_sl2_analytic (e i) c q x) ∧
    ∀ (c : refined_local_solution_data (σ.r * σ.n) Z.M) p x β i, complex_differentiable_chart c → sieve_parameter_conditions G' ε c p x → eval (p (c x)) (P.h β) ≠ 0 →
      local_analytic_factorization_spectral_sl2_analytic (e i) c (fun y => g *ᵥ P.scaled_y0 (RingHom.id ℂ) β (p y) i) x

def existence_of_data : Prop := ∀ (σ : monomial_kind) (J J' : Type), ∃ D : matrix_step_function_data_structure σ J', D.density_condition_good_points_density J

def local_smooth_trivialization : Prop := induction_on_construction fun σ J J' _ _ D => ideal_saturation_main_theorems.universal_patching_property J J' fun p U _ G' P => ∀ (s : E p) (O : Set (E p)) Φ A c₀ c φ Q,
  O ⊆ U → trivialization_compatibility_data G' O (fun t => D.Z (G' t)) (fun t => D.ε (G' t)) s Φ A c₀ c φ Q → ∀ q ∈ A, ∃ A', IsOpen A' ∧ q ∈ A' ∧
    A' ⊆ A ∧ ∃ F : E (σ.r * σ.n) × E p → ℂ, ContDiffOn ℝ ∞ F A' ∧
      (∀ q ∈ A', DifferentiableAt ℂ (fun t => F (q.1, t)) q.2) ∧
      ∀ (t : O) y, (y, t.1) ∈ A' → pullback_scalar_scaled (D.Ω (G' t) (P t)) (c t) (φ (y, t)) = F (y, t)
def nonvanishing_trace_condition : Prop := induction_on_construction fun _ J J' _ _ D => ideal_saturation_main_theorems.universal_patching_property J J' fun p U _ G' P => ∀ (s : E p) (O : Set (E p)) (hs : s ∈ O)
  (Φ : ∀ t : O, (D.Z (G' s)).M ≃ₜ (D.Z (G' t)).M), O ⊆ U → Φ ⟨s, hs⟩ = Homeomorph.refl _ →
  (∀ x, ∃ A c₀ c φ Q, trivialization_compatibility_data G' O (fun t => D.Z (G' t)) (fun t => D.ε (G' t)) s Φ A c₀ c φ Q ∧ x ∈ c₀.source ∧
    (c₀ x, s) ∈ A) →
  ∀ᶠ t in 𝓝 s, ∀ (ht : t ∈ O) i x, trace (D.e (G' s) (P s) i x * D.e (G' t) (P t) i (Φ ⟨t, ht⟩ x)) ≠ 0

def local_trivialization_with_trace : Prop := induction_on_construction fun σ J J' _ _ D => ideal_saturation_main_theorems.universal_patching_property J J' fun p U _ G' P => ∀ s ∈ U, ∃ O : Set (E p), s ∈ O ∧
  O ⊆ U ∧ ∃ Φ μ', local_chart_family O (fun t => D.Z (G' t)) (D.Z (G' s)) Φ μ' {fun t => D.Ω (G' t) (P t)} ∧
    (∀ t ∈ O, ∀ v μ, homogeneous_ideal_vanishing_condition σ.d' (G' t) (tuple_l_a_P_Q_R σ.d' G' t v) (D.ε (G' t)) μ → global_connection_exists (μ' t v - μ)) ∧
    ∀ᶠ t in 𝓝 s, ∀ (ht : t ∈ O) i x, trace (D.e (G' s) (P s) i x * D.e (G' t) (P t) i (Φ ⟨t, ht⟩ x)) ≠ 0
def orthonormal_frame_existence : Prop := induction_on_construction fun σ J J' _ _ D => ideal_saturation_main_theorems.universal_patching_property J J' fun p U _ G' P => ∀ s ∈ U, ∃ (k : ℕ) (O : Set (E p))
  (θ' : E p → E p →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ) (x : E p → Fin k → ℂ), s ∈ O ∧
    gauge_frame_existence (σ.r * σ.n) k O θ' (fun _ => {x}) ∧ ∀ t ∈ O, (D.K (G' t)).rank_in_subset = k ∧
      (∀ v, ‖to_int_finsupp (θ' t v)‖ = √(k : ℝ) * ‖coefficient_true_branch σ.d' D.θ G' t v‖) ∧ ∃ ι' : EuclideanSpace ℂ (Fin k) →ₗᵢ[ℂ] lp_two_complex,
        ∀ (j : ℕ) (v : Fin j → E p), iterate_system D.ϑ G' P t v = ι' (ev ((List.ofFn fun i => θ' t (v i)).prod *ᵥ x t))

def integral_norm_identity : Prop := induction_on_construction fun _ J J' _ _ D => ideal_saturation_main_theorems.universal_patching_property J J' fun _ U _ G' P => ∀ y ∈ U,
  Continuous (fun x => ‖D.Ω (G' y) (P y) x‖ ^ 2 / ((D.Z (G' y)).g x).det.re) ∧ ‖iterate_system D.ϑ G' P y ![]‖ ^ 2 =
    ∫ x, ‖D.Ω (G' y) (P y) x‖ ^ 2 / ((D.Z (G' y)).g x).det.re ∂(D.K (G' y)).μ

def measurable_partition_of_unity : Prop := ∀ (σ : monomial_kind) (J J' : Type) [Fintype J'], ideal_saturation_main_theorems.universal_patching_property (σ := σ) J J' fun p U _ G' P =>
  Nonempty (Fin σ.q) → ∃ (Q : ℕ → E (σ.r * σ.n) × E p → E σ.N') (β : ℕ → Fin σ.q) (A : ℕ → Set (E (σ.r * σ.n) × E p)),
    (∀ i, MeasurableSet (A i) ∧ (∃ Ω D O l L, analytic_slice_structure G' Ω D O l L (Q i) ∧ O ⊆ U ∧ A i ⊆ D ×ˢ O) ∧ ∀ z ∈ A i,
      eval (Q i z) ((P z.2).h (β i)) ≠ 0 ∧ ∀ i', ∀ z' ∈ A i', ∀ a : ℂ, z'.2 = z.2 → Q i' z' = a • Q i z → i' = i ∧ z' = z) ∧
    ∀ t ∈ U, ∀ x ∈ span_set (G' t), ∃ i y, ∃ a : ℂ, (y, t) ∈ A i ∧ x = a • Q i (y, t)

def inverse_matrix_section_transfer : Prop := universal_property_spectral_sl2_analytic_2 fun σ J _ G G' P Z ε => ∀ (G₁ : J → hermitian_complex_structure σ.N) (X : compact_riemannian_manifold_data σ.n) (ε₁ : X.M → sq_matrix σ.N) (g : sq_matrix σ.N) Ω,
  projection_structure_step_filtration_projection σ.d G₁ X ε₁ → g.det ≠ 0 → (∀ x, x ∈ span_set G₁ ↔ g *ᵥ x ∈ span_set G) → omega_consistency G' P ε Ω →
    ∃ ψ : Fin σ.r → Z.M → X.M, e_consistency G' P ε g⁻¹ (fun i z => ε₁ (ψ i z)) ∧ change_of_variables_formula_spectral_sl2_analytic ψ Ω

def push {p : ℕ} (P : E p → algebraic_patch_data σ ℂ) (g : E p → sq_matrix σ.N) (β : Fin σ.q) (i : Fin σ.r) (q : E σ.N' × E p) : E σ.N :=
  (g q.2)⁻¹ *ᵥ (P q.2).scaled_y0 (RingHom.id ℂ) β q.1 i

def joint_kernel_condition {N : ℕ} (G ξ : J → hermitian_complex_structure N) (x ν : E N) : Prop :=
  x ∈ span_set G ∧ (∀ j, polynomial_evaluation_pairing G x ν j + eval x (ξ j) = 0) ∧ ∀ w, polynomial_evaluation_pairing G x w = 0 → fisher_metric_coefficient x ν w = 0

def derivative_compatibility_condition (q : ∀ (σ : monomial_kind) (Z : compact_riemannian_manifold_data (σ.r * σ.n)) (X : compact_riemannian_manifold_data σ.n) (h_sum_finrank : Fin σ.r → Z.M → X.M)
    (_μ : Z.M → E (σ.r * σ.n) →L[ℝ] E (σ.r * σ.n)) (w_sum_index : X.M → E σ.n →L[ℝ] E σ.n)
    (h_prop_arg : (Fin σ.r → Z.M → E σ.n) → Prop), Prop) : Prop :=
  ∀ (σ : monomial_kind) (J J' : Type) [Fintype J] [Fintype J'], ideal_saturation_main_theorems.universal_patching_property (σ := σ) J J' fun p U G G' P =>
  ∀ (G₁ : E p → J → hermitian_complex_structure σ.N) (g : E p → sq_matrix σ.N), ideal_saturation_main_theorems.good_family_structure σ.n σ.d 0 0 U G₁ →
    (∀ i j, AnalyticOnNhd ℂ (fun y => g y i j) U) →
    (∀ y ∈ U, (g y).det ≠ 0 ∧ ∀ x, x ∈ span_set (G₁ y) ↔ g y *ᵥ x ∈ span_set (G y)) → ∀ y ∈ U,
    ∀ (Z : compact_riemannian_manifold_data (σ.r * σ.n)) (ε : Z.M → sq_matrix σ.N') (X : compact_riemannian_manifold_data σ.n) (ε₁ : X.M → sq_matrix σ.N) (ψ : Fin σ.r → Z.M → X.M) v μ ν,
      projection_structure_step_filtration_projection σ.d' (G' y) Z ε → projection_structure_step_filtration_projection σ.d (G₁ y) X ε₁ → e_consistency (G' y) (P y) ε (g y)⁻¹ (fun i z => ε₁ (ψ i z)) →
      (∀ i, Continuous (ψ i)) → homogeneous_ideal_vanishing_condition σ.d' (G' y) (tuple_l_a_P_Q_R σ.d' G' y v) ε μ → homogeneous_ideal_vanishing_condition σ.d (G₁ y) (tuple_l_a_P_Q_R σ.d G₁ y v) ε₁ ν →
      q σ Z X ψ μ ν fun w => ∀ z i x η β (c' : refined_local_solution_data σ.n X.M) p₁ (s : ℂ), ε z = proj_comp_distrib x →
        joint_kernel_condition (G' y) (tuple_l_a_P_Q_R σ.d' G' y v) x η → eval x ((P y).h β) ≠ 0 → complex_differentiable_chart c' → sieve_parameter_conditions (G₁ y) ε₁ c' p₁ (ψ i z) →
        push P g β i (x, y) = s • p₁ (c' (ψ i z)) → continuous_linear_map c' (c' (ψ i z)) (w i z) =
          correction_direction p₁ (fun _ => s⁻¹ • fderiv ℂ (push P g β i) (x, y) (η, v)) (c' (ψ i z))

def push_analyticity_and_scaling : Prop := ∀ (σ : monomial_kind) (J J' : Type) [Fintype J] [Fintype J'], ideal_saturation_main_theorems.universal_patching_property (σ := σ) J J' fun p U G G' P =>
  ∀ (G₁ : E p → J → hermitian_complex_structure σ.N) (g : E p → sq_matrix σ.N), ideal_saturation_main_theorems.good_family_structure σ.n σ.d 0 0 U G₁ →
    (∀ i j, AnalyticOnNhd ℂ (fun y => g y i j) U) →
    (∀ y ∈ U, (g y).det ≠ 0 ∧ ∀ x, x ∈ span_set (G₁ y) ↔ g y *ᵥ x ∈ span_set (G y)) → ∀ y ∈ U, ∀ x ∈ span_set (G' y), ∀ β i,
      eval x ((P y).h β) ≠ 0 → AnalyticAt ℂ (push P g β i) (x, y) ∧ push P g β i (x, y) ∈ span_set (G₁ y) ∧ ∀ v η,
        (∀ j, polynomial_evaluation_pairing (G' y) x η j + eval x (tuple_l_a_P_Q_R σ.d' G' y v j) = 0) →
        (∀ j, polynomial_evaluation_pairing (G₁ y) (push P g β i (x, y)) (fderiv ℂ (push P g β i) (x, y) (η, v)) j +
          eval (push P g β i (x, y)) (tuple_l_a_P_Q_R σ.d G₁ y v j) = 0) ∧
        ∀ β' (a b : ℂ), a ≠ 0 → eval (a • x) ((P y).h β') ≠ 0 → ∃ a' b' : ℂ,
          push P g β' i (a • x, y) = a' • push P g β i (x, y) ∧ fderiv ℂ (push P g β' i) (a • x, y) (a • η + b • x, v) =
            a' • fderiv ℂ (push P g β i) (x, y) (η, v) + b' • push P g β i (x, y)
def push_condition_satisfiable : Prop := derivative_compatibility_condition fun _ _ _ _ _ _ H => ∃ w, H w
def prop_via : Prop := derivative_compatibility_condition fun _ _ _ ψ μ ν _ => multi_connection_compatibility ψ μ ν

structure extended_hypothesis_bundle : Prop extends full_hypothesis_bundle_spectral_sl2_analytic where
  (edge_valuation_dichotomy : analytic_homogeneity_condition) (bounded_height_and_index : cramer_determinant_formula) (flattening_exists : invertible_matrix_section_property) (linear_dependence_coefficient_bound : local_trivialization_with_trace) (cardinality_degree_inequality : orthonormal_frame_existence) (primitive_element : integral_norm_identity) (iterate_growth_properties : measurable_partition_of_unity) (state_sequence_bound : inverse_matrix_section_transfer) (quaternionic_adjoin_extension : prop_via)

structure full_hypothesis_structure : Prop where
  edge_valuation_dichotomy : analytic_homogeneity_condition
  bounded_height_and_index : full_hypothesis_bundle_spectral_sl2_analytic → cramer_determinant_formula
  flattening_exists : full_hypothesis_bundle_spectral_sl2_analytic → cramer_determinant_formula → invertible_matrix_section_property
  factorization_of_derivative : full_hypothesis_bundle_spectral_sl2_analytic → cramer_determinant_formula → invertible_matrix_section_property → existence_of_data
  local_smooth_trivialization_2 : full_hypothesis_bundle_spectral_sl2_analytic → analytic_homogeneity_condition → local_smooth_trivialization
  local_trivialization_transition : full_hypothesis_bundle_spectral_sl2_analytic → analytic_homogeneity_condition → nonvanishing_trace_condition
  linear_dependence_coefficient_bound : full_hypothesis_bundle_spectral_sl2_analytic → local_smooth_trivialization → nonvanishing_trace_condition → local_trivialization_with_trace
  cardinality_degree_inequality : full_hypothesis_bundle_spectral_sl2_analytic → local_trivialization_with_trace → orthonormal_frame_existence
  primitive_element : full_hypothesis_bundle_spectral_sl2_analytic → integral_norm_identity
  iterate_growth_properties : full_hypothesis_bundle_spectral_sl2_analytic → analytic_homogeneity_condition → measurable_partition_of_unity
  state_sequence_bound : full_hypothesis_bundle_spectral_sl2_analytic → cramer_determinant_formula → invertible_matrix_section_property → inverse_matrix_section_transfer
  quaternionic_adjoin_extension : full_hypothesis_bundle_spectral_sl2_analytic → analytic_homogeneity_condition → push_analyticity_and_scaling
  homogeneous_scaling_chart_compat : full_hypothesis_bundle_spectral_sl2_analytic → push_analyticity_and_scaling → push_condition_satisfiable
  second_order_fderiv_expansion : full_hypothesis_bundle_spectral_sl2_analytic → push_analyticity_and_scaling → push_condition_satisfiable → prop_via
  matrix_product_vector : extended_hypothesis_bundle → induction_on_construction fun _ J _ _ _ D => approx_def.nil_list J D.ϑ ∧ approx_def.hensel_derivative_val_one_factorization J D.θ D.ϑ D.ν ∧ approx_def.c_prime_is_valid J D.ϑ
  homogeneous_generation_property : extended_hypothesis_bundle → induction_on_construction fun _ J _ _ _ D => approx_def.last_active_index J D.ϑ ∧ approx_def.first J D.ϑ
  induction_compat_and_involution : extended_hypothesis_bundle → induction_on_construction fun _ J _ _ _ D => approx_def.const J D.ν ∧ approx_def.map_ne_zero_2 J D.ϑ
  height_spectrum_bounds : extended_hypothesis_bundle → induction_on_construction fun _ J _ _ _ D => approx_def.sup_2 J D.ϑ D.ν
  reindex_chart_construction : extended_hypothesis_bundle → induction_on_construction fun _ J _ _ _ D => approx_def.top_val J D.ϑ
  induction_construction : extended_hypothesis_bundle → ∀ N n d : ℕ, ∃ u u' : ℕ, induction_on_construction fun σ J _ _ _ D => σ.N = N → σ.n = n → σ.d = d → approx_def.growth_estimate J u u' D.ϑ

theorem full_hypothesis_structure.ratio_le_sum_cross (R : full_hypothesis_structure) (o : full_hypothesis_bundle_spectral_sl2_analytic) (tm : closure_under_operation_property_spectral_sl2_analytic) : ideal_saturation_main_theorems.transcendence_prop_statement := by
  have term_one_x := R.bounded_height_and_index o
  have total_scale := R.flattening_exists o term_one_x
  have four_vector_interleave := R.linear_dependence_coefficient_bound o (R.local_smooth_trivialization_2 o R.edge_valuation_dichotomy) (R.local_trivialization_transition o R.edge_valuation_dichotomy)
  have h_adjoin_ext_2 := R.quaternionic_adjoin_extension o R.edge_valuation_dichotomy
  have q : extended_hypothesis_bundle := ⟨o, R.edge_valuation_dichotomy, term_one_x, total_scale, four_vector_interleave, R.cardinality_degree_inequality o four_vector_interleave, R.primitive_element o, R.iterate_growth_properties o R.edge_valuation_dichotomy, R.state_sequence_bound o term_one_x total_scale, R.second_order_fderiv_expansion o h_adjoin_ext_2 (R.homogeneous_scaling_chart_compat o h_adjoin_ext_2)⟩
  intro N n d
  obtain ⟨u, u', hl⟩ := R.induction_construction q N n d
  refine ⟨u, u', fun σ J J' _ _ hN hn hd => ?_⟩
  obtain ⟨D, hD⟩ := R.factorization_of_derivative o term_one_x total_scale σ J J'
  obtain ⟨κ, hκ⟩ := tm (σ.r * σ.n) σ.N' σ.d' J' D.θ ⟨D.m, D.𝒢, D.Z, D.ε, D.K, fun G' hG => ⟨(hD G' hG).1, fun k hk =>
    let ⟨b, ι, _, h1, h2, _⟩ := (hD G' hG).2.1 k hk; ⟨b, ι, h1, h2⟩⟩⟩ 0 0
  have a := R.matrix_product_vector q σ J J' D hD
  have b := R.homogeneous_generation_property q σ J J' D hD
  have e := R.induction_compat_and_involution q σ J J' D hD
  exact ⟨κ, D.θ, D.ϑ, D.ν, hκ, a.1, e.1, a.2.1, a.2.2, b.1, b.2, e.2, hl σ J J' D hD hN hn hd, R.height_spectrum_bounds q σ J J' D hD,
    R.reindex_chart_construction q σ J J' D hD⟩

end ideal_saturation_main_theorems.spectral_sl2_analytic
