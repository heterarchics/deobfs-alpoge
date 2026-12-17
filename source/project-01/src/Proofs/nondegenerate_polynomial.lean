import Proofs.homogeneous_form_derivations
import Proofs.canonical_commutation_relations

noncomputable section

open MvPolynomial Filter Topology MeasureTheory Matrix
open scoped InnerProductSpace

namespace derivation_frame_existence.spectral_sl2_analytic

variable {n : ℕ} {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]

def size (F : hermitian_complex_structure n) : ℝ := ∑ α ∈ F.support, ‖F.coeff α‖

def nonarchimedean_coefficient_bounds (F : hermitian_complex_structure n) : Prop := ∀ x : Fin n → ℂ, (∀ i, eval x (pderiv i F) = 0) → x = 0

def coefficient_height_control : Prop := ∀ n d : ℕ, (∀ (F G : hermitian_complex_structure n) (a : ℂ) α, ‖F.coeff α‖ ≤ size F ∧ size (F + G) ≤ size F + size G ∧
    size (a • F) = ‖a‖ * size F) ∧
  (∃ s : Finset (Fin n →₀ ℕ), (∀ α ∈ s, (monomial α (1 : ℂ)).IsHomogeneous d) ∧ ∀ F : hermitian_complex_structure n, F.IsHomogeneous d →
    F = ∑ α ∈ s, F.coeff α • monomial α (1 : ℂ) ∧ size F = ∑ α ∈ s, ‖F.coeff α‖) ∧
  (∀ (T : Type) (l : Filter T) (Φ : T → hermitian_complex_structure n) (F : hermitian_complex_structure n), F.IsHomogeneous d → (∀ᶠ t in l, (Φ t).IsHomogeneous d) →
    (limit_of_homogeneous_family d l Φ F ↔ Tendsto (fun t => size (Φ t - F)) l (𝓝 0))) ∧
  ∀ (Φ : ℂ → hermitian_complex_structure n) (t₀ : ℂ), derivation_frame_structure d Φ t₀ → limit_of_homogeneous_family d (𝓝 t₀) Φ (Φ t₀) ∧ (∃ η : ℂ → hermitian_complex_structure n, derivation_frame_structure d η t₀ ∧
    ∀ᶠ t in 𝓝 t₀, coefficientwise_derivative Φ (η t) t) ∧ ∀ η, coefficientwise_derivative Φ η t₀ → η.IsHomogeneous d ∧
      ∃ C : ℝ, ∀ᶠ t in 𝓝 t₀, size (Φ t - Φ t₀ - (t - t₀) • η) ≤ C * ‖t - t₀‖ ^ 2

def bounded_multilinear_analytic : Prop := ∀ (n d : ℕ) (B₀ : hermitian_complex_structure n →ₗ[ℂ] ℂ) (B₁ : hermitian_complex_structure n →ₗ[ℂ] hermitian_complex_structure n →ₗ[ℂ] ℂ)
  (B₂ : hermitian_complex_structure n →ₗ[ℂ] hermitian_complex_structure n →ₗ[ℂ] hermitian_complex_structure n →ₗ[ℂ] ℂ), (∃ C : ℝ, 0 ≤ C ∧ ∀ ζ ξ : hermitian_complex_structure n, ζ.IsHomogeneous d → ξ.IsHomogeneous d →
    ‖B₀ ξ‖ ≤ C * size ξ ∧ ‖B₁ ζ ξ‖ ≤ C * size ζ * size ξ ∧ ‖B₂ ζ ζ ξ‖ ≤ C * size ζ ^ 2 * size ξ) ∧
  ∀ (ζ ξ : ℂ → hermitian_complex_structure n) (t₀ : ℂ), derivation_frame_structure d ζ t₀ → derivation_frame_structure d ξ t₀ →
    AnalyticAt ℂ (fun t => B₀ (ξ t) + B₁ (ζ t) (ξ t) + B₂ (ζ t) (ζ t) (ξ t)) t₀

def nondegenerate_implies_isolated_zero : Prop := ∀ (n d : ℕ) (F : hermitian_complex_structure n), 1 ≤ d → F.IsHomogeneous d → (nondegenerate_polynomial F ↔ nonarchimedean_coefficient_bounds F) ∧
  (nonarchimedean_coefficient_bounds F → ∀ i, ∃ N : ℕ, (X i : hermitian_complex_structure n) ^ N ∈ Ideal.span (Set.range fun j => pderiv j F))

def perturbation_derivative_bound : Prop := ∀ (n d : ℕ) (F : hermitian_complex_structure n), 1 ≤ d → periodicity_data d F → ∃ δ > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ ζ : hermitian_complex_structure n,
  ζ.IsHomogeneous d → size ζ < δ → periodicity_data d (F + ζ) ∧
    ∀ x : Fin n → ℂ, ε * ‖x‖ ^ (d - 1) * ‖x‖ ≤ ‖fun i => eval x (pderiv i (F + ζ))‖ * ‖x‖

def local_invariant_is_global : Prop := ∀ (n d : ℕ) (r : hermitian_complex_structure n → ℕ), 1 ≤ d → (∀ F, periodicity_data d F → ∃ δ > (0 : ℝ), ∀ ζ : hermitian_complex_structure n,
  ζ.IsHomogeneous d → size ζ < δ → r (F + ζ) = r F) → ∀ F G, periodicity_data d F → periodicity_data d G → r F = r G

def subst_properties : Prop := ∀ (A : Type) [CommRing A] (n d : ℕ) (g g' : Matrix (Fin n) (Fin n) A)
  (F : MvPolynomial (Fin n) A), subst 1 F = F ∧ subst g (subst g' F) = subst (g' * g) F ∧
  (F.IsHomogeneous d → (subst g F).IsHomogeneous d) ∧ (IsUnit g → nondegenerate_polynomial F → nondegenerate_polynomial (subst g F)) ∧
  (∀ j, pderiv j (subst g F) = ∑ i, g i j • subst g (pderiv i F)) ∧ (∀ x, eval x (subst g F) = eval (g *ᵥ x) F) ∧
  ∀ (B : Type) [CommRing B] (φ : A →+* B), map φ (subst g F) = subst (g.map φ) (map φ F)

def subst_analytic_limit_properties : Prop := ∀ n d : ℕ, (∀ (g : ℂ → Matrix (Fin n) (Fin n) ℂ) (Φ : ℂ → hermitian_complex_structure n) (t₀ : ℂ),
    (∀ i j, AnalyticAt ℂ (fun t => g t i j) t₀) → derivation_frame_structure d Φ t₀ → derivation_frame_structure d (fun t => subst (g t) (Φ t)) t₀) ∧
  (∀ (T : Type) (l : Filter T) (g : T → Matrix (Fin n) (Fin n) ℂ) (g₀ : Matrix (Fin n) (Fin n) ℂ) (Φ : T → hermitian_complex_structure n)
    (F : hermitian_complex_structure n), Tendsto g l (𝓝 g₀) → limit_of_homogeneous_family d l Φ F → limit_of_homogeneous_family d l (fun t => subst (g t) (Φ t)) (subst g₀ F)) ∧
  ∀ (g Y : Matrix (Fin n) (Fin n) ℂ) (Φ : ℂ → hermitian_complex_structure n) (η : hermitian_complex_structure n) (t₀ : ℂ), derivation_frame_structure d Φ t₀ → coefficientwise_derivative Φ η t₀ →
    coefficientwise_derivative (fun t => subst g (Φ t)) (subst g η) t₀ ∧
    coefficientwise_derivative (fun t => subst (1 + (t - t₀) • Y) (Φ t)) (η + ∑ i, ∑ j, Y i j • (X j * pderiv i (Φ t₀))) t₀

def weighted_bound_with_powers : Prop := ∀ (n d : ℕ) (F g : hermitian_complex_structure n), 2 ≤ d → periodicity_data d F → g.totalDegree ≤ d - 1 →
  ∃ C ≥ (0 : ℝ), ∀ x, ‖eval x g‖ ^ 2 ≤ C * ∑ i, ‖eval x (pderiv i F)‖ ^ 2 + C

def pair_sum_zero_structure : Prop := ∀ (σ R : Type) [Ring R] [Algebra ℂ R] (z : σ → R), (∀ i j, Commute (z i) (z j)) →
  ∃ φ : MvPolynomial σ ℂ →ₐ[ℂ] R, ∀ i, φ (X i) = z i

variable (n S) in
structure cone_data_transcendence_cone_existence where
  (c c' e e' : Fin n ⊕ Fin n → Module.End ℂ S)
  π : ℕ → Module.End ℂ S
  m : hermitian_complex_structure n →ₐ[ℂ] Module.End ℂ S
  m' : hermitian_complex_structure n → Module.End ℂ S
  w : S
  l : S →ₗ[ℂ] ℂ
  alg : canonical_commutation_relations c c' π
  top : projection_approximation_properties c c' π
  main_implication_18 : bounded_orbit_subsequence_convergence c
  eval_shift_hom : anticommutation_relations e e'
  aeval_tower_composition_algebra_tower_analytic_eval : ∀ i j, Commute (e i) (c j) ∧ Commute (e i) (c' j) ∧ Commute (e' i) (c j) ∧ Commute (e' i) (c' j)
  h_height_bound_25 : ∀ i, m (X i) = c' (.inl i) + c (.inr i)
  ring_hom_preserves_adjoin_membership : ∀ g, auxiliary_data_transcendence_bounded_freeness (m g) (m' g)
  computable_snd_fst_projection : ∀ i, c i w = 0
  e_w : ∀ i, e (.inr i) w = 0
  weight_eq_one : l w = 1
  vanishes_on_inl : ∀ i u, l (e (.inl i) u) = 0
  l_eq_x : ∀ i u, l (c (.inr i) u) = l (c' (.inl i) u)

namespace cone_data_transcendence_cone_existence
variable (M : cone_data_transcendence_cone_existence n S)

def p (i : Fin n) : Module.End ℂ S := (1 / 2 : ℂ) • (M.c (.inl i) - M.c' (.inr i))
def p' (i : Fin n) : Module.End ℂ S := (1 / 2 : ℂ) • (M.c' (.inl i) - M.c (.inr i))
def A (ζ : hermitian_complex_structure n) : Module.End ℂ S := ∑ i, M.e (.inl i) * M.m (pderiv i ζ)
def A' (ζ : hermitian_complex_structure n) : Module.End ℂ S := ∑ i, M.e' (.inl i) * M.m' (pderiv i ζ)
def D (F : hermitian_complex_structure n) : Module.End ℂ S := M.A F - ∑ i, M.e (.inr i) * M.p' i
def D' (F : hermitian_complex_structure n) : Module.End ℂ S := M.A' F - ∑ i, M.e' (.inr i) * M.p i
def P (F : hermitian_complex_structure n) : Module.End ℂ S := ∑ i, M.e (.inl i) * M.p i + ∑ i, M.e (.inr i) * M.m' (pderiv i F)
def P' (F : hermitian_complex_structure n) : Module.End ℂ S := ∑ i, M.e' (.inl i) * M.p' i + ∑ i, M.e' (.inr i) * M.m (pderiv i F)

structure operator_relations : Prop where
  weight_split_3 : ∀ i, auxiliary_data_transcendence_bounded_freeness (M.p i) (M.p' i)
  add' : ∀ g h, M.m' (g + h) = M.m' g + M.m' h
  isRat_smul : ∀ (a : ℂ) g, M.m' (a • g) = starRingEnd ℂ a • M.m' g
  mul' : ∀ g h, M.m' (g * h) = M.m' g * M.m' h
  one' : M.m' 1 = 1
  X' : ∀ i, M.m' (X i) = M.c (.inl i) + M.c' (.inr i)
  mm : ∀ g h, Commute (M.m g) (M.m h) ∧ Commute (M.m g) (M.m' h) ∧ Commute (M.m' g) (M.m' h)
  cm : ∀ i g, M.c (.inl i) * M.m g - M.m g * M.c (.inl i) = M.m (pderiv i g) ∧ Commute (M.c (.inr i)) (M.m g) ∧
    Commute (M.c' (.inl i)) (M.m g) ∧ M.m g * M.c' (.inr i) - M.c' (.inr i) * M.m g = M.m (pderiv i g)
  valuation_comap_inequality : ∀ i g, M.c (.inr i) * M.m' g - M.m' g * M.c (.inr i) = M.m' (pderiv i g) ∧ Commute (M.c (.inl i)) (M.m' g) ∧
    Commute (M.c' (.inr i)) (M.m' g) ∧ M.m' g * M.c' (.inl i) - M.c' (.inl i) * M.m' g = M.m' (pderiv i g)
  pm : ∀ i g, M.p i * M.m g - M.m g * M.p i = M.m (pderiv i g) ∧ Commute (M.p' i) (M.m g) ∧
    Commute (M.p i) (M.m' g) ∧ M.m' g * M.p' i - M.p' i * M.m' g = M.m' (pderiv i g)
  pp : ∀ i j, Commute (M.p i) (M.p j) ∧ Commute (M.p i) (M.p' j) ∧ Commute (M.p' i) (M.p' j)
  em : ∀ s g, Commute (M.e s) (M.m g) ∧ Commute (M.e s) (M.m' g) ∧ Commute (M.e' s) (M.m g) ∧ Commute (M.e' s) (M.m' g)
  poly_range_in_domain : ∀ s i, Commute (M.e s) (M.p i) ∧ Commute (M.e s) (M.p' i) ∧ Commute (M.e' s) (M.p i) ∧ Commute (M.e' s) (M.p' i)
  enorm : ∀ s u, ‖M.e s u‖ ≤ ‖u‖ ∧ ‖M.e' s u‖ ≤ ‖u‖
  max_normalized_valuation_ratio : ∀ g u, ‖M.m' g u‖ = ‖M.m g u‖
  pair_norm_function : ∀ i u, ‖M.p' i u‖ = ‖M.p i u‖

def support_degree_constraint_hensel_witt_truncation (d : ℕ) (F : hermitian_complex_structure n) : Prop :=
  (∀ g : hermitian_complex_structure n, g.totalDegree ≤ d - 1 → ∃ C, ∀ u, ‖M.m g u‖ ≤ C * inv_fun_decode (M.D F) (M.D' F) u) ∧
    ∀ i, ∃ C, ∀ u, ‖M.p i u‖ ≤ C * inv_fun_decode (M.D F) (M.D' F) u

end cone_data_transcendence_cone_existence

def parametric_predicate_wrapper (Q : ∀ (n : ℕ) (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S], cone_data_transcendence_cone_existence n S → Prop) : Prop :=
  ∀ (n : ℕ) (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (M : cone_data_transcendence_cone_existence n S), Q n S M

def exists_presentation_x : Prop := ∀ n : ℕ, ∃ (S : Type) (_ : NormedAddCommGroup S) (_ : InnerProductSpace ℂ S),
  Nonempty (cone_data_transcendence_cone_existence n S)

def entropy_admissibility : Prop := parametric_predicate_wrapper fun _ _ _ _ M => M.operator_relations

def all_models_satisfy_leibniz_rule : Prop := parametric_predicate_wrapper fun n _ _ _ M => ∀ F : hermitian_complex_structure n, ∀ L, L = ∑ i, M.p' i * M.p i +
    ∑ i, M.m' (pderiv i F) * M.m (pderiv i F) + ∑ i, ∑ j, (M.e (.inl i) * M.e' (.inr j) * M.m (pderiv i (pderiv j F)) +
      M.e (.inr i) * M.e' (.inl j) * M.m' (pderiv i (pderiv j F))) →
  M.D F * M.D' F + M.D' F * M.D F = L ∧ M.P F * M.P' F + M.P' F * M.P F = L

def kahler_pair_anticommutation_holds_for_all_models : Prop := parametric_predicate_wrapper fun n _ _ _ M => ∀ F : hermitian_complex_structure n, kahler_pair_anticommutation (M.D F) (M.D' F) (M.P F) (M.P' F)

def nonvanishing_conjecture : Prop := parametric_predicate_wrapper fun n _ _ _ M => ∀ F ζ : hermitian_complex_structure n,
  shift_operator_data (M.D F) (M.D' F) (M.P F) (M.P' F) (M.m ζ) (M.m' ζ) (M.A ζ) (M.A' ζ) ∧ M.D (F + ζ) = M.D F + M.A ζ ∧
    M.D' (F + ζ) = M.D' F + M.A' ζ ∧ (∀ i, M.m (pderiv i F) = M.D F * M.e' (.inl i) + M.e' (.inl i) * M.D F) ∧
      ∀ u, M.l (M.D F u) = 0

def height_bound_system : Prop := ∀ n : ℕ, ∃ μ : Measure (Fin n → ℂ), ∀ α β : Fin n → ℕ,
  Integrable (fun x => ∏ i, (x i ^ α i * starRingEnd ℂ (x i) ^ β i)) μ ∧
    ∫ x, ∏ i, (x i ^ α i * starRingEnd ℂ (x i) ^ β i) ∂μ = if α = β then ∏ i, ((α i).factorial : ℂ) else 0

def monomial_inner_product_formula : Prop := parametric_predicate_wrapper fun n _ _ _ M => ∀ (α β : Fin n →₀ ℕ) u v, (∀ i, M.c i u = 0) → (∀ i, M.c i v = 0) →
  ⟪M.m (monomial β 1) v, M.m (monomial α 1) u⟫_ℂ = (if α = β then ∏ i, ((α i).factorial : ℂ) else 0) * ⟪v, u⟫_ℂ

def height_bound_tower_estimates : Prop := parametric_predicate_wrapper fun n S _ _ M => (∀ k u, ∃ (s : ℕ) (g h : Fin s → hermitian_complex_structure n) (v : Fin s → S),
  (∀ a i, M.c i (v a) = 0) ∧ M.π k u = ∑ a, M.m (g a) (M.m' (h a) (v a))) ∧
    ∀ (g : hermitian_complex_structure n) u, Tendsto (fun k => M.m g (M.π k u)) atTop (𝓝 (M.m g u))

def polynomial_norm_transfer_inequality : Prop := parametric_predicate_wrapper fun n _ _ _ M => ∀ (g : hermitian_complex_structure n) (h : Fin n → hermitian_complex_structure n) (a b : ℝ),
  (∀ x, ‖eval x g‖ ^ 2 ≤ a * ∑ i, ‖eval x (h i)‖ ^ 2 + b) → ∀ u, ‖M.m g u‖ ^ 2 ≤ a * ∑ i, ‖M.m (h i) u‖ ^ 2 + b * ‖u‖ ^ 2

def boundedness_implies_weighted_bound_for_all_models : Prop := parametric_predicate_wrapper fun n _ _ _ M => ∀ (d : ℕ) (F : hermitian_complex_structure n), 2 ≤ d → periodicity_data d F → M.support_degree_constraint_hensel_witt_truncation d F

def separating_polynomial_property_bounded_degree_variety_conjectures : Prop := parametric_predicate_wrapper fun n _ _ _ M => ∀ (d : ℕ) (F : hermitian_complex_structure n), 2 ≤ d → M.support_degree_constraint_hensel_witt_truncation d F → ∃ C > (0 : ℝ),
  ∀ ζ : hermitian_complex_structure n, ζ.IsHomogeneous d → ∀ u v, ‖M.A ζ u‖ ≤ C * size ζ * inv_fun_decode (M.D F) (M.D' F) u ∧
    ‖M.A' ζ u‖ ≤ C * size ζ * inv_fun_decode (M.D F) (M.D' F) u ∧
      ‖⟪v, M.m ζ u⟫_ℂ‖ ≤ C * size ζ * inv_fun_decode (M.D F) (M.D' F) v * inv_fun_decode (M.D F) (M.D' F) u

def existence_of_operator_pair : Prop := parametric_predicate_wrapper fun n S _ _ M => ∀ (d : ℕ) (F : hermitian_complex_structure n), 2 ≤ d → F.IsHomogeneous d → M.support_degree_constraint_hensel_witt_truncation d F →
  ∃ h : cone_polynomial_data S, h.D = M.D F ∧ h.D' = M.D' F

def algebraic_separation_property : Prop := parametric_predicate_wrapper fun n S _ _ M => ∀ (d : ℕ) (F ξ : hermitian_complex_structure n) (φ : hermitian_complex_structure n →ₐ[ℂ] Module.End ℂ S), 1 ≤ d →
  (∀ i, φ (X i) = (2 : ℂ) • M.c (.inr i)) → F.IsHomogeneous d → ξ.IsHomogeneous d → ξ ∉ base_to_add_hom F →
    ∃ q, (∀ i, M.e (.inr i) q = 0 ∧ φ (pderiv i F) q = 0) ∧ φ ξ q = M.w

def ring_like_structure_on_relation : Prop := parametric_predicate_wrapper fun n _ _ _ M => ∀ (d : ℕ) (F ξ : hermitian_complex_structure n), 1 ≤ d → F.IsHomogeneous d → ξ.IsHomogeneous d →
  ξ ∉ base_to_add_hom F → ∃ u, M.D F u = 0 ∧ M.l (M.m ξ u) = 1

def matrix_submodule_retraction {r : ℕ} (h : cone_polynomial_data S) (b : Fin r → S) : Prop :=
  Orthonormal ℂ b ∧ ∀ u, h.H u = ∑ i, ⟪b i, u⟫_ℂ • b i

def matrix_of_D_r_w {r : ℕ} (b : Fin r → S) (Y : Module.End ℂ S) : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun i j => ⟪b i, Y (b j)⟫_ℂ

def squared_norm_vector {r : ℕ} (v : Fin r → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2

def integer_symplectic_pairing {r : ℕ} (T U V : Matrix (Fin r) (Fin r) ℂ) (ε : ℝ) : Prop := Vᴴ * U = 1 ∧
  (∀ β, squared_norm_vector (U *ᵥ β) ≤ squared_norm_vector β + squared_norm_vector (Tᴴ *ᵥ β) - squared_norm_vector (T *ᵥ β) + ε * squared_norm_vector β) ∧
    ∀ β, squared_norm_vector (V *ᵥ β) ≤ squared_norm_vector β + squared_norm_vector (T *ᵥ β) - squared_norm_vector (Tᴴ *ᵥ β) + ε * squared_norm_vector β

def V_sum : Prop := parametric_predicate_wrapper fun n S _ _ M => ∀ (d r : ℕ) (F : hermitian_complex_structure n) (h : cone_polynomial_data S) (b : Fin r → S), 1 ≤ d → periodicity_data d F →
  h.D = M.D F → matrix_submodule_retraction h b → (∀ ξ η, Commute (matrix_of_D_r_w b (M.m ξ)) (matrix_of_D_r_w b (M.m η))) ∧
    ∀ ξ : hermitian_complex_structure n, ξ.IsHomogeneous d → IsNilpotent (matrix_of_D_r_w b (M.m ξ)) ∧ (matrix_of_D_r_w b (M.m ξ) = 0 ↔ ξ ∈ base_to_add_hom F)

def pair_nonvanishing_indexed_family : Prop := ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S],
  (∀ (h : cone_polynomial_data S) (r : ℕ), Module.finrank ℂ (LinearMap.range h.H) = r → ∃ b : Fin r → S, matrix_submodule_retraction h b) ∧
  ∀ (h h₁ : cone_polynomial_data S) (P P' x x' A A' : Module.End ℂ S) (δ : ℝ), perturbation_bound_data h h₁ P P' x x' A A' δ →
    Module.finrank ℂ (LinearMap.range h₁.H) = Module.finrank ℂ (LinearMap.range h.H) ∧
    ∀ (r : ℕ) (b b₁ : Fin r → S), matrix_submodule_retraction h b → matrix_submodule_retraction h₁ b₁ → ∃ U V, integer_symplectic_pairing (matrix_of_D_r_w b x) U V (20 * δ ^ 3) ∧
      ∀ (y : Module.End ℂ S) (c : ℝ), Commute y h₁.D → (∀ u v, ‖⟪v, y u⟫_ℂ‖ ≤ c * inv_fun_decode h.D h.D' v * inv_fun_decode h.D h.D' u) →
        ∀ i j, ‖(Vᴴ * matrix_of_D_r_w b₁ y * U - matrix_of_D_r_w b (cons_derivations (h.D' * h.G) A y)) i j‖ ≤ 20 * c * δ ^ 3

structure gauge_frame_existence (d r : ℕ) (θ : hermitian_complex_structure n → hermitian_complex_structure n →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) : Prop where
  comm : ∀ F ξ η, periodicity_data d F → Commute (θ F ξ) (θ F η)
  nil : ∀ F ξ, periodicity_data d F → ξ.IsHomogeneous d → IsNilpotent (θ F ξ)
  ker : ∀ F ξ, periodicity_data d F → ξ.IsHomogeneous d → (θ F ξ = 0 ↔ ξ ∈ base_to_add_hom F)
  frame : ∀ F, periodicity_data d F → ∃ (B₁ : hermitian_complex_structure n →ₗ[ℂ] hermitian_complex_structure n →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ)
    (B₂ : hermitian_complex_structure n →ₗ[ℂ] hermitian_complex_structure n →ₗ[ℂ] hermitian_complex_structure n →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) (C δ : ℝ), 0 ≤ C ∧ 0 < δ ∧
    ∀ ζ : hermitian_complex_structure n, ζ.IsHomogeneous d → size ζ < δ → ∃ U V, integer_symplectic_pairing (θ F ζ) U V (C * size ζ ^ 3) ∧
      ∀ ξ : hermitian_complex_structure n, ξ.IsHomogeneous d → ∀ i j,
        ‖(Vᴴ * θ (F + ζ) ξ * U - (θ F ξ + B₁ ζ ξ + B₂ ζ ζ ξ)) i j‖ ≤ C * size ζ ^ 3 * size ξ

def existence_taylor_approx_matrix : Prop := ∀ n d : ℕ, 2 ≤ d → ∃ (r : ℕ) (θ : hermitian_complex_structure n → hermitian_complex_structure n →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ), gauge_frame_existence d r θ

end derivation_frame_existence.spectral_sl2_analytic
