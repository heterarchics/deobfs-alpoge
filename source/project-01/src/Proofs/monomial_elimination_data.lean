import Proofs.witt_vector_filtration_13
import Proofs.tower_diophantine_bound
import Proofs.jacobian_criterion_height

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial NumberField Module entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.V.primcodable_structure number_field_data
open bounded_height_framework_2.algebraic_number_theory_minkowski bounded_height_framework_2.algebraic_number_theory_minkowski.approximation_teichmuller bounded_height_framework_2.field_jacobian_criterion_main
open bounded_height_framework_2.One (lead matrix_reduction_existence_hensel_lift_main_2_2 coefficient_expansion_of_next_lead_hensel_lift_main_2_2 degree_factorial_bound)
open bounded_height_framework_2.height_bound_implications.ratio_in_submodule (local_chart_data_theta_series_lie_algebra witt_eval_hom_witt_vector_polynomial_idioms)
open bounded_height_framework_2.V.abelian_variety_data (witt_filter_submodule derivation_in_unit_ball)
open bounded_height_framework_2.V.height_bound_framework_2.recursive_height_bound_chain (subst)
open diophantine_approximation_height_bounds (ht)
open Fintype (card)

structure monomial_kind (ι : Type) where
  kind : Fin 3
  real : Bool
  e : ι → ℤ
  i₀ : ι

def monomial_kind.monomial_kind_bounded {ι : Type} (κ : monomial_kind ι) (W : ℕ) : Prop :=
  (∀ l, (κ.e l).natAbs ≤ W) ∧ (κ.kind = 0 → κ.e = 0) ∧ (κ.kind = 1 → κ.e κ.i₀ ≠ 0)
def monomial_kind.valuation_log_sup {ι : Type} [Fintype ι] (κ : monomial_kind ι) (D W : ℕ) : ℕ :=
  ![0, D + 2 * ∑ l, (κ.e l).natAbs + 1, W + ∑ l, (κ.e l).natAbs] κ.kind

structure elimination_data_witt_vector_valuation_filtration_3 (s r : ℕ) (φ : Type) where
  j₁ : ℕ
  π : ℕ → Fin (s + r) → Fin s ⊕ Fin r
  σ : ℕ → Fin (s + r) → ℕ
  y : ℕ → ℕ
  G : ℕ → ℕ
  shape : φ → monomial_kind (Fin s ⊕ Fin r)
  l₁ : Fin s ⊕ Fin r

structure subadditive_bound_class (s r : ℕ) (φ R : Type) where
  x : Fin s ⊕ Fin r → R
  ν : Matrix (Fin s ⊕ Fin r) (Fin s) R
  u : Bool → R
  v : Bool → R
  u' : φ → Fin s ⊕ Fin r → R
  t : φ → Fin s ⊕ Fin r → R
  y : Fin (s + 1) → φ → Option (Fin s ⊕ Fin r) × Fin (s + r) → R
  b : Fin (s + 1) → φ → Fin (s + r) × Fin (s + r) → R
  β : Option (Fin (s + 1)) → φ → R

abbrev extended_variable_index (s r : ℕ) : Type := ((Option (Fin s ⊕ Fin r) ⊕ (Fin s ⊕ Fin r)) ⊕ Option (Fin s ⊕ Fin r) × Fin (s + r)) ⊕
  Option (Fin (s + r) × Fin (s + r))

namespace elimination_data_witt_vector_valuation_filtration_3
variable {s r : ℕ} {φ R : Type} [CommRing R] (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (z : subadditive_bound_class s r φ R)
def extend_derivations_to_adjoin (j : ℕ) : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) R := fun l k =>
  if h : (k : ℕ) < j ∧ (k : ℕ) < s then z.ν l ⟨k, h.2⟩ else if l = P.π j k then 1 else 0
def indicator_map (j : Option (Fin (s + 1))) (f : φ) : extended_variable_index s r → R :=
  Sum.elim (Sum.elim (Sum.elim (fun o => o.elim (z.u (P.shape f).real) (z.u' f)) (z.t f)) (z.y (j.getD 0) f))
    fun o => o.elim (z.v (P.shape f).real) (z.b (j.getD 0) f)
def tendsto_cubic_bound (D W T e t : ℕ) : Prop := z.v false = 1 ∧ ∀ f, let κ := P.shape f; let u := z.u κ.real; let v := z.v κ.real
  (∀ l, z.x l * u ^ (-κ.e l).toNat = u ^ (κ.e l).toNat * z.u' f l ∧
    z.t f l * z.u' f l = u ^ if κ.kind = 2 then 1 else 0) ∧
  z.β none f = z.x P.l₁ ^ (if 0 ≤ κ.e P.l₁ then e + t else e) ∧ ∀ j : Fin (s + 1),
    (κ.kind ≠ 1 → ∀ i, z.y j f (none, i) = 0) ∧ (∀ q, q.2 < q.1 → z.b j f q = 0) ∧
    (∀ l k, u * v ^ P.σ j k * P.extend_derivations_to_adjoin z j l k =
      ∑ i, (u * z.y j f (some l, i) + κ.e l * z.y j f (none, i)) * z.b j f (i, k)) ∧
    z.β (some j) f * u ^ κ.valuation_log_sup D W * v ^ P.G j =
      (∏ l, z.x l) ^ D * (∏ i : Fin (s + r) with j.val ≤ i.val, z.b j f (i, i)) ^ (T - 2 * P.y j - 1)
def lifting_hypotheses (q : R → Prop) : Prop := (∀ l, q (z.x l)) ∧ (∀ a, q (z.u a) ∧ q (z.v a)) ∧ ∀ j : Fin (s + 1),
  q ((P.extend_derivations_to_adjoin z j).submatrix finSumFinEquiv.symm id).det ∧ ∀ f i, q (z.b j f (i, i))
def elimination_full_membership (q : R → Prop) : Prop := (∀ l, q (z.x l) ∧ ∀ k, q (z.ν l k)) ∧ (∀ a, q (z.u a) ∧ q (z.v a)) ∧
  ∀ j f i, q (P.indicator_map z j f i)
def parameter_constraints_germ_weight_and_complexity_bounds (W T θ g : ℕ) : Prop := 1 ≤ P.j₁ ∧ P.j₁ ≤ s ∧ r * T + 3 ≤ θ + P.y s ∧ (∀ f, (P.shape f).monomial_kind_bounded W) ∧
  (∀ j, P.G j ≤ g ∧ ∀ k, P.σ j k ≤ g) ∧
  (∀ k : Fin (s + r), P.j₁ ≤ k → (k : ℕ) < s → T * ∑ i, P.σ (k + 1) i + Finset.univ.sup (P.σ (k + 1)) +
    P.y (k + 1) * P.σ (k + 1) k ≤ P.G (k + 1) + P.y k * P.σ (k + 1) k) ∧
  ∃ a, (∀ k : Fin (s + r), (k : ℕ) < P.j₁ → a ≤ P.σ P.j₁ k) ∧
    T * ∑ i, P.σ P.j₁ i + Finset.univ.sup (P.σ P.j₁) + (P.y P.j₁ + 3) * a ≤ P.G P.j₁ + T * a
end elimination_data_witt_vector_valuation_filtration_3

def kernel_eval_hom {s r : ℕ} {φ R : Type} [CommRing R] (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) R) (z : subadditive_bound_class s r φ R)
    (i : Fin r × Option (Fin s)) : R :=
  i.2.elim (eval z.x (ρ i.1)) fun a => ∑ l, eval z.x (pderiv l (ρ i.1)) * (z.x l * z.ν l a)

def main_effective_bound_statement (G : ℕ → ℕ → ℕ) : Prop := ∀ m D : ℕ, ∃ e ≤ G m (D + 1), ∀ (s r W T θ B t g : ℕ) (φ : Type) (P : elimination_data_witt_vector_valuation_filtration_3 s r φ),
  P.parameter_constraints_germ_weight_and_complexity_bounds W T θ g → D + 1 ≤ T → 2 * (s + r) ^ 2 * (D + 1) < B → m + s + r + W + T + B + t + G m (D + 1) ≤ g →
  ∃ len ≤ 10 * (m + 1) * ((s + r + 1) * (D + 2)) ^ 3, ∃ fg_implies_finite_span : ℕ → Option (Fin (s + 1)),
    (∀ a j, fg_implies_finite_span a = some j → P.j₁ ≤ j.val) ∧ ∀ (p : ℕ) [Fact p.Prime], g < p →
    ∀ (K S η : Type) [Field K] [CharP K p] [Infinite K] [Field S] [Algebra K S]
      (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : local_chart_data_theta_series_lie_algebra K (m + 1) (Fin s ⊕ Fin r))
      (z : subadditive_bound_class s r φ (WittVector p S)) (w : η → WittVector p S), (∀ i, (ρ i).totalDegree ≤ g) →
      wit_good_polynomial p m K ρ D W θ Q → polynomial_membership_product_condition p m ρ θ g Q → bounded_support_index_condition p m B (T - 1) Q → P.tendsto_cubic_bound z D W T e t →
      P.lifting_hypotheses z (witt_vector_is_unit p m K w g) → witt_vector_is_unit p m K w g (witt_eval_hom_witt_vector_polynomial_idioms p K z.x (det_ratio_def ρ)) →
      P.elimination_full_membership z (derivation_in_unit_ball p K (m + 1) w g) → ∀ k ≥ (g + 2) ^ 100, filtration_existence_witt_vector_valuation_filtration_3 (witt_filter_submodule p K (m + 1) w k)
        (eigenform_submodule_witt_vector_valuation_filtration_3 p K (m + 1) k (kernel_eval_hom (fun i => (ρ i).map (WittVector.map (algebraMap K S))) z))
        (fun a f => Submodule.span K {(z.β (fg_implies_finite_span a) f).coeff 0 ^ p ^ m} * witt_filter_submodule p K (m + 1) (P.indicator_map z (fg_implies_finite_span a) f) k) len

def auxiliary_approximation_statement : Prop := ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ] (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (𝓛 : system_data (Fin s) r),
  P.parameter_constraints_germ_weight_and_complexity_bounds W T θ g → 𝓛.size_bound_class g → s + r + D + W + T + e + t + card φ ≤ g →
  ∃ (ι : Type) (_ : Fintype ι) (𝒜 : multivariate_polynomial_data_witt_vector_valuation_filtration_3 𝓛.γ ι (extended_variable_index s r) φ (Option (Fin (s + 1))) (Fin r × Option (Fin s))),
    card ι ≤ (card φ + 1) * (s + r + 2) ^ 3 ∧ 𝒜.size_bound_class ((g + 2) ^ 20) ∧
    (∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : ι → R) (E : R), ring_hom_from_pq c x 𝒜.D * E = 1 →
      let q := fun a : R => ∃ A : MvPolynomial (𝓛.γ ⊕ ι) ℤ, A.totalDegree ≤ (g + 2) ^ 20 ∧ a = E * ring_hom_from_pq c x A
      let q' := fun a : R => q a ∧ ∃ a', a * a' = 1 ∧ q a'
      ∃ z : subadditive_bound_class s r φ R, P.tendsto_cubic_bound z D W T e t ∧ P.lifting_hypotheses z q' ∧ q' (eval z.x (det_ratio_def fun i => subst c (𝓛.ρ i))) ∧
        P.elimination_full_membership z q ∧ (∀ j f, z.β j f = E * ring_hom_from_pq c x (𝒜.β j f) ∧ ∀ i, P.indicator_map z j f i = E * ring_hom_from_pq c x (𝒜.z j f i)) ∧
        ∀ i, kernel_eval_hom (fun i => subst c (𝓛.ρ i)) z i = ring_hom_from_pq c x (𝒜.ρ i)) ∧
    ∀ (F : Type) [Field F] (c : 𝓛.γ → F) (z : subadditive_bound_class s r φ F) (q : F → Prop), P.tendsto_cubic_bound z D W T e t → P.lifting_hypotheses z (· ≠ 0) →
      eval z.x (det_ratio_def fun i => subst c (𝓛.ρ i)) ≠ 0 → P.elimination_full_membership z q → ∃ x : ι → F, (∀ l, q (x l)) ∧
        ring_hom_from_pq c x 𝒜.D ≠ 0 ∧ (∀ j f, ring_hom_from_pq c x (𝒜.β j f) / ring_hom_from_pq c x 𝒜.D = z.β j f ∧
          ∀ i, ring_hom_from_pq c x (𝒜.z j f i) / ring_hom_from_pq c x 𝒜.D = P.indicator_map z j f i) ∧
        ∀ i, ring_hom_from_pq c x (𝒜.ρ i) = kernel_eval_hom (fun i => subst c (𝓛.ρ i)) z i

def diophantine_approximation_statement_witt_vector_valuation_filtration_3 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] [Nonempty ι] (K D W : ℕ) (x : ι → F) (J : ℝ),
  card ι ≤ K → D ≤ W → 0 < W → (∀ l, x l ≠ 0) → (100 * (K + 1) * (W + 1) ^ 2 : ℕ) * height_bound_constant_def F ≤ J →
  ∑ l, ht (x l) ≤ K * J → ∃ (u : Bool → F) (infinite_place_coefficient_data : InfinitePlace F → monomial_kind ι) (κ₁ : FinitePlace F → monomial_kind ι)
    (S : Finset (FinitePlace F)), (∀ a, u a ≠ 0 ∧ ht (u a) ≤ (6 * K + 1) * J) ∧
    (∀ w, (infinite_place_coefficient_data w).monomial_kind_bounded W ∧ (infinite_place_coefficient_data w).real = true ∧ (infinite_place_coefficient_data w).kind = 2 ∧ w (u true) ≤ 1 ∧
      ∀ l, w (x l * u true ^ (-(infinite_place_coefficient_data w).e l)) ≤ 1 ∧ w (u true ^ ((infinite_place_coefficient_data w).e l + 1) / x l) ≤ 1) ∧
    (∀ w, (κ₁ w).monomial_kind_bounded W ∧ (κ₁ w).real = false ∧ (w ∉ S → (κ₁ w).kind = 0) ∧ w (u false) ≤ 1 ∧
      (∀ l, w (x l * u false ^ (-(κ₁ w).e l)) ≤ 1 ∧
        w (u false ^ ((κ₁ w).e l + if (κ₁ w).kind = 2 then 1 else 0) / x l) ≤ 1) ∧
      ((κ₁ w).kind = 1 → order w (u false) = 1 ∧ w ((κ₁ w).e (κ₁ w).i₀) = 1)) ∧
    -(∑ w : InfinitePlace F, w.mult * (infinite_place_coefficient_data w).valuation_log_sup D W * Real.log (w (u true)) +
      ∑ w ∈ S, (κ₁ w).valuation_log_sup D W * Real.log (w (u false))) ≤
      (D + 1) * -(∑ w ∈ S with (κ₁ w).kind = 1, Real.log (w (u false))) + finrank ℚ F * (10 * (K + 1) ^ 2 * J)

def matrix_reduction_statement : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι] (s : ℕ) (V : Matrix ι (Fin s) F)
  (Φ : FinitePlace F → Matrix ι ι F) (S : Finset (FinitePlace F)), Function.Injective V.mulVec →
  (∀ w, (Φ w).det ≠ 0 ∧ (∀ i l, w (Φ w i l) ≤ 1) ∧ (w ∉ S → Φ w = 1)) →
  ∃ (C : Matrix (Fin s) (Fin s) F) (L : Fin s → ℝ), C.det ≠ 0 ∧ Monotone L ∧
    (∀ l k, (∀ w : FinitePlace F, w ((Φ w * (V * C)) l k) ≤ 1) ∧ ∀ w : InfinitePlace F, w ((V * C) l k) ≤ Real.exp (L k)) ∧
    (∀ k, L k ≤ ∑ l, ∑ a, ht (V l a) + 2 * height_bound_constant_def F) ∧
    ∀ (j : Fin (s + 1)) (T : Finset (FinitePlace F)) (o : FinitePlace F → ℝ) (o' : InfinitePlace F → ℝ),
      (∀ w ∈ T, ∀ τ, w (lead (Φ w * (V * C)) τ j) ≤ Real.exp (o w)) →
      (∀ (w : InfinitePlace F) τ, w (lead (V * C) τ j) ≤ Real.exp (o' w)) →
      finrank ℚ F * ∑ k : Fin s with k.val < j.val, L k ≤ ∑ w ∈ T, o w + ∑ w : InfinitePlace F, w.mult * o' w +
        finrank ℚ F * (2 * (card ι + 1) ^ 2 * height_bound_constant_def F)

def irreducible_decomposition : Prop := ∀ (L ι : Type) [Field L] (n : ℕ) (M : Matrix ι (Fin n) L) (τ : Fin n ≃ ι),
  (∀ i, lead M τ i ≠ 0) → ∃ (Y : Matrix ι (Fin n) L) (B : Matrix (Fin n) (Fin n) L), M = Y * B ∧
    (∀ i k, k < i → B i k = 0) ∧ (∀ i, B i i * lead M τ i.castSucc = lead M τ i.succ) ∧
    (∀ l i, bounded_rational_expression ((n + 1) ^ 2) (fun q : ι × Fin n => M q.1 q.2) (Y l i)) ∧
    (∀ i k, bounded_rational_expression ((n + 1) ^ 2) (fun q : ι × Fin n => M q.1 q.2) (B i k)) ∧
    ∀ w : AbsoluteValue L ℝ, (∀ i l, w (One.det_update_col_def M τ i l) ≤ w (lead M τ i.succ)) → ∀ c : ℝ,
      ((2 : ℝ) ^ n ^ 2 ≤ c ∨ 1 ≤ c ∧ IsNonarchimedean w) → (∀ l i, w (Y l i) ≤ 1) ∧
      (∀ k (X : ℝ), (∀ l, w (M l k) ≤ X) → ∀ i, w (B i k) ≤ c * X) ∧ ∀ τ' j, w (lead M τ' j) ≤ c * w (lead M τ j)

def small_linear_combination_exists {F σ ι : Type} [Field F] [NumberField F] [Fintype σ] (x : ι → F) (V : Matrix σ ι F) (X : ℝ) : Prop :=
  ∃ a : σ → F, a ≠ 0 ∧ (∀ w, padic_valuation_condition w x (Matrix.vecMul a V)) ∧
    ∀ (w : InfinitePlace F) l, w (Matrix.vecMul a V l / x l) ≤ Real.exp X

def main_contradiction_statement (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (K k s r D W T θ y g : ℕ) (𝓛 : system_data (Fin s) r)
  (c : 𝓛.γ → F) (x : Fin s ⊕ Fin r → F) V A (J : ℝ), 0 < k → 0 < s → s + r ≤ K → D + 1 ≤ T → T ≤ W → (K + 1) ^ K ≤ W →
  r * T + 3 ≤ θ + y → 20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) ≤ T → W ≤ g → 𝓛.size_bound_class g →
  tale_point_data 𝓛 c x V A → G g * (conductor_sum c + height_bound_constant_def F) ≤ J → ∑ l, ht (x l) ≤ K * J → ¬ small_linear_combination_exists x V (J / k) →
  ∃ (φ : Type) (_ : Fintype φ) (P : elimination_data_witt_vector_valuation_filtration_3 s r φ), card φ ≤ (W + 2) ^ (4 * K) ∧ P.parameter_constraints_germ_weight_and_complexity_bounds W T θ (G g) ∧ ∀ e : ℕ,
    ∃ (z : subadditive_bound_class s r φ F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ), z.x = x ∧ P.tendsto_cubic_bound z D W T e (G g) ∧
      P.lifting_hypotheses z (· ≠ 0) ∧ P.elimination_full_membership z (ht · ≤ G g * J) ∧ (∀ i, kernel_eval_hom (fun i => subst c (𝓛.ρ i)) z i = 0) ∧
      (∀ j (w : InfinitePlace F) i, w (P.indicator_map z j (a w) i) ≤ 1) ∧ (∀ j (w : FinitePlace F) i, w (P.indicator_map z j (b w) i) ≤ 1) ∧
      ∀ j, (∀ j' : Fin (s + 1), j = some j' → P.j₁ ≤ j'.val) → finrank ℚ F * J ≤ logarithmic_height_sum_diophantine_approximation_framework_2 (z.β j) a b

def explicit_constant_formula_witt_vector_valuation_filtration_3 (K k L s : ℕ) : ℕ := 10 ^ 25 * k * (K + 1) ^ 7 * (2 ^ s * (s + 2).factorial) * (L + 1)

def sufficient_condition_for_small_combination_witt_vector_valuation_filtration_3_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (K k L s r : ℕ) (𝓛 : system_data (Fin s) r) (c : 𝓛.γ → F)
  (x : Fin s ⊕ Fin r → F) V A (J : ℝ), 0 < k → k ≤ 2 ^ L → 0 < s → 0 < r → s + r ≤ K → 𝓛.size_bound_class (2 ^ 2 ^ L) → tale_point_data 𝓛 c x V A →
  (2 ^ 2 ^ explicit_constant_formula_witt_vector_valuation_filtration_3 K k L s : ℕ) * (conductor_sum c + height_bound_threshold (2 ^ explicit_constant_formula_witt_vector_valuation_filtration_3 K k L s) F) ≤ J → ∑ l, ht (x l) ≤ K * J →
  small_linear_combination_exists x V (J / k)

def tower_growth_bounds : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d n L : ℕ) (x₀ : F)
  (𝓛 : system_data (Fin d) 0) (c : 𝓛.γ → k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 → 𝓛.size_bound_class (2 ^ 2 ^ L) →
  full_solution_conditions 𝓛 c (charpoly_coeff_vector k d x₀) → 0 < 𝓛.s → d + n + 2 ≤ L → ht x₀ / (n + 2) ≤ defect_at_b x₀ →
  let M := explicit_constant_formula_witt_vector_valuation_filtration_3 (degree_factorial_bound d ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) d
  let g := step_three d 3 (2 ^ 2 ^ (L + 8 * (d + 3)))
  (2 ^ 2 ^ M : ℕ) * (conductor_sum c + height_bound_threshold (2 ^ M) k) ≤ ht x₀ → height_bound_exists_diophantine_approximation_framework_2 g (g * conductor_sum c) (charpoly_coeff_vector k d x₀ ∘ 𝓛.e)

def main_theorem_implication_witt_vector_valuation_filtration_3_3 : Prop := abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2 → linear_map_laurent_valuation → ax_hth_main_step → ax_hth_extended_step → ax_hth_with_units_step_witt_vector_valuation_filtration_3_2 → matrix_coefficient_bound_witt_vector_valuation_filtration_3 →
  ∀ G, multi_step_construction G → main_effective_bound_statement G
def auxiliary_implication_witt_vector_valuation_filtration_3 : Prop := polynomial_l1_norm_height → auxiliary_approximation_statement
def place_log_height_bounds : Prop := pi_transcendence_via_valuation → infinite_place_height_bound_number_field_height_approximation → diophantine_approximation_statement_witt_vector_valuation_filtration_3
def matrix_reduction_implication : Prop := height_discriminant_bounds → matrix_reduction_statement
def product_formula_2 : Prop := growth_hierarchy_axioms_number_field_approximation_and_witt_vectors → polynomial_l1_norm_height → height_discriminant_bounds → height_bound_from_witness (step_three 0 1) → matrix_reduction_existence_hensel_lift_main_2_2 → diophantine_approximation_statement_witt_vector_valuation_filtration_3 →
  matrix_reduction_statement → irreducible_decomposition → main_contradiction_statement (step_three 0 2)
def witt_vector_degree_monotone : Prop := degree_function_properties → growth_hierarchy_axioms_number_field_approximation_and_witt_vectors → abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2 → witt_vector_weighted_frobenius → (main_effective_bound_statement fun m d => step_three (m + 2) 2 d) →
  auxiliary_approximation_statement → main_contradiction_statement (step_three 0 2) → (number_field_height_bound_witt_vector_valuation_filtration_3 fun y => (y + 2) ^ 10 ^ 20) → sufficient_condition_for_small_combination_witt_vector_valuation_filtration_3_2
def height_degree_bounds : Prop := degree_function_properties → growth_hierarchy_axioms_number_field_approximation_and_witt_vectors → field_jacobian_criterion → (∀ d, alternative_height_or_vanishing d (step_three d 3)) → auxiliary_system_construction →
  height_bound_algebraic_evaluation → schanuel_height_assembly → sufficient_condition_for_small_combination_witt_vector_valuation_filtration_3_2 → tower_growth_bounds
def linear_independence_from_norm_bound_implies_main_conjecture : Prop := degree_function_properties → growth_hierarchy_axioms_number_field_approximation_and_witt_vectors → iterative_reduction_property → (∀ d, height_sum_bound_field_jacobian_criterion_main_2 d (step_three d 3)) → height_bound_algebraic_evaluation →
  tower_growth_bounds → tower_degree_bound_witt_vector_valuation_filtration_3_2

end bounded_height_framework_2.witt_vector_valuation_filtration
