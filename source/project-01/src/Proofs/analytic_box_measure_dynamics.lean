import Proofs.skew_product_system

set_option autoImplicit false
noncomputable section
namespace analytic_box_measure_dynamics
open MeasureTheory Filter Topology Metric Set

abbrev E (k : ℕ) := Fin k → ℂ
def B (N : ℕ) : Set (E N) := ball 0 1
def structure_differentiable_at_zero {k N : ℕ} (O : Set (E k)) (ψ : E k → E N) : Prop := IsOpen O ∧ AnalyticOnNhd ℂ ψ O ∧ MapsTo ψ O (B N)
def padic_data {k n : ℕ} (O : Set (E k)) (ψ : E k → E n) : Prop :=
  IsOpen O ∧ AnalyticOnNhd ℂ ψ O ∧ InjOn ψ O ∧ ∀ t ∈ O, Function.Injective (fderiv ℂ ψ t)

structure periodicity_data_structure (N : ℕ) where
  T : ∀ {k : ℕ}, Set (E k) → (E k → E N) → Measure (E k)
  loc : ∀ {k} (O O' : Set (E k)) ψ ψ', structure_differentiable_at_zero O ψ → IsOpen O' → O' ⊆ O → EqOn ψ ψ' O' → T O' ψ' = (T O ψ).restrict O'
  pull : ∀ {k} (O O' : Set (E k)) ψ γ, structure_differentiable_at_zero O ψ → padic_data O' γ → MapsTo γ O' O →
    ∀ A ⊆ O', MeasurableSet A → T O' (ψ ∘ γ) A = T O ψ (γ '' A)
  up : ∀ {k} (O K : Set (E k)), IsCompact K → K ⊆ O → ∃ C : NNReal, ∀ ψ, structure_differentiable_at_zero O ψ → T O ψ K ≤ C
  cont : ∀ {k} (O : Set (E k)) (ψ : ℕ → E k → E N) ψ', (∀ l, structure_differentiable_at_zero O (ψ l)) → structure_differentiable_at_zero O ψ' → TendstoLocallyUniformlyOn ψ ψ' atTop O →
    ∀ χ : E k → ℝ, Continuous χ → HasCompactSupport χ → tsupport χ ⊆ O → Tendsto (fun l => ∫ t, χ t ∂T O (ψ l)) atTop (𝓝 (∫ t, χ t ∂T O ψ'))
  null : ∀ {k} (O : Set (E k)) ψ (h : E k → ℂ), structure_differentiable_at_zero O ψ → IsPreconnected O → AnalyticOnNhd ℂ h O → (∃ t ∈ O, h t ≠ 0) → T O ψ {t | h t = 0} = 0

structure Box (N s κ : ℕ) where
  I : Type
  [nat_seq_to_real_seq : Countable I]
  β : I → E N → E N
  n : I → ℕ
  d : NNReal
  C : ℝ
  V : Set (E N)
  X : periodicity_data_structure N
  M : periodicity_data_structure N
  q : E N → E s
  l : E s → E κ
  open_subset_ball : IsOpen V ∧ V ⊆ ball 0 (1 / 8)
  emb : ∀ i, padic_data (B N) (β i) ∧ MapsTo (β i) (B N) (ball 0 (1 / 4)) ∧ MapsTo (β i) V V ∧ LipschitzOnWith (1 / 2) (β i) (B N)
  anti : ∀ i, ∀ x ∈ B N, ∀ v, ‖v‖ ≤ Real.exp (C * n i) * ‖fderiv ℂ (β i) x v‖
  disjoint_spans_preserved : Pairwise fun i j => Disjoint (β i '' V) (β j '' V)
  hd : 1 < d ∧ ∀ i, 0 < n i
  sum : HasSum (fun i => ((d : ℝ) ^ (N * n i))⁻¹) 1 ∧ Summable fun i => n i * ((d : ℝ) ^ (N * n i))⁻¹
  scale : ∀ i k (O : Set (E k)) ψ, structure_differentiable_at_zero O ψ →
    X.T O ψ = (d ^ (k * n i)) • X.T O (β i ∘ ψ) ∧ M.T O ψ = (d ^ (k * n i)) • M.T O (β i ∘ ψ)
  pos : X.T V id V ≠ 0
  sub : AnalyticOnNhd ℂ q (B N) ∧ AnalyticOnNhd ℂ l (q '' B N) ∧
    ∀ x ∈ B N, Function.Surjective (fderiv ℂ q x) ∧ Function.Surjective (fderiv ℂ (l ∘ q) x)
  analytic_extension_3 : ∀ i, ∃ γ : E s → E s, AnalyticOnNhd ℂ γ (q '' B N) ∧ EqOn (q ∘ β i) (γ ∘ q) (B N)
  Mq : ∀ k (O : Set (E k)) ψ ψ', structure_differentiable_at_zero O ψ → structure_differentiable_at_zero O ψ' → EqOn (q ∘ ψ) (q ∘ ψ') O → M.T O ψ = M.T O ψ'
  regular_add_scalar : ∃ e : Fin κ → ℂ, (∀ j, 1 < ‖e j‖) ∧ ∀ i, ∃ (c : E κ) (a : Fin κ → Fin κ → ℂ), (∀ j k, a j k ≠ 0 → ‖e k‖ < ‖e j‖) ∧
    ∀ x ∈ B N, ∀ j, l (q x) j = e j ^ n i * l (q (β i x)) j + ∑ k, a j k * l (q (β i x)) k + c j

variable {N s κ : ℕ}
def Box.μ (X : Box N s κ) : Measure (E N) := (X.X.T X.V id X.V)⁻¹ • X.X.T X.V id
def divisibility_at_point {k : ℕ} (b : ℕ) (h : E k → ℂ) (t : E k) : Prop := h =O[𝓝 t] fun u => ‖u - t‖ ^ (b + 1)
abbrev bounded_poly_property (N b : ℕ) := Fin N → Fin (b + 1)
def map_aeval_2 {b : ℕ} (c : bounded_poly_property N b → ℂ) (z : E N) : ℂ := ∑ m, c m * ∏ i, z i ^ (m i : ℕ)
def quasi_norm_structure (X : Box N s κ) (r' j : ℕ) (O : Set (E (r' + j))) (ψ : E (r' + j) → E N) : Prop :=
  (∀ᵐ t ∂X.X.T O ψ, j ≤ Module.finrank ℂ (LinearMap.range (fderiv ℂ (X.q ∘ ψ) t).toLinearMap)) ∧
  (∃ L : Submodule ℂ (E κ), Module.finrank ℂ L + s ≤ κ + j ∧ ∀ t ∈ O, ∀ t' ∈ O, X.l (X.q (ψ t)) - X.l (X.q (ψ t')) ∈ L) ∧
  ∀ (O₁ : Set (E r')) (O₂ : Set (E j)) (γ : E (r' + j) → E (r' + j)) (a₀ : E r'), IsOpen O₁ → IsOpen O₂ → a₀ ∈ O₁ →
    padic_data (image2 Fin.append O₁ O₂) γ → MapsTo γ (image2 Fin.append O₁ O₂) O →
    (∀ a ∈ O₁, ∀ t ∈ O₂, X.q (ψ (γ (Fin.append a t))) = X.q (ψ (γ (Fin.append a₀ t)))) →
    ∀ S, MeasurableSet S → (X.X.T (image2 Fin.append O₁ O₂) (ψ ∘ γ) S = 0 ↔
      ∀ᵐ t ∂X.M.T O₂ (fun t => ψ (γ (Fin.append a₀ t))), X.X.T O₁ (fun a => ψ (γ (Fin.append a t))) {a | Fin.append a t ∈ S} = 0)

structure symbolic_dynamics_data (X : Box N s κ) (r : ℕ) (approx_condition_A : (E r → E N) → Prop) where
  Y : Type
  [def_height_bounds_and_constructions_5 : MeasurableSpace Y]
  [sY : StandardBorelSpace Y]
  P : Measure Y
  [analytic_shift : IsProbabilityMeasure P]
  T : Y ≃ᵐ Y
  inv : MeasurePreserving T P P
  a : Y → X.I
  x : Y → E N
  J : ∀ b, Y → Submodule ℂ (bounded_poly_property N b → ℂ)
  image_measurable_set : (∀ i, MeasurableSet {y | a y = i}) ∧ Measurable x ∧ ∀ b c, Measurable fun y => infDist c (J b y : Set (bounded_poly_property N b → ℂ))
  law : P.map x = X.μ
  step : ∀ᵐ y ∂P, x y = X.β (a y) (x (T y)) ∧ ∀ b c c', divisibility_at_point b (map_aeval_2 c ∘ X.β (a y) - map_aeval_2 c') (x (T y)) → (c ∈ J b y ↔ c' ∈ J b (T y))
  entropy_upper_bound_by_distribution : ∀ η > (0 : ENNReal), ∃ (ν : Measure ℝ) (ψ : ℝ → E r → E N) (π : ℝ × E r → Y) (K : ProbabilityTheory.Kernel ℝ (E r)),
    IsFiniteMeasure ν ∧ ProbabilityTheory.IsFiniteKernel K ∧ Measurable (Function.uncurry ψ) ∧ Measurable π ∧
    (ν.compProd K).map π ≤ P ∧ 1 ≤ ν.compProd K univ + η ∧
    ∀ g, approx_condition_A (ψ g) ∧ padic_data (B r) (ψ g) ∧ MapsTo (ψ g) (B r) (B N) ∧
      (∃ O ⊆ B r, IsOpen O ∧ MapsTo (ψ g) O X.V ∧ K g = X.X.T O (ψ g)) ∧ ∀ᵐ t ∂K g,
      x (π (g, t)) = ψ g t ∧ (∀ b c, c ∈ J b (π (g, t)) ↔ divisibility_at_point b (map_aeval_2 c ∘ ψ g) t) ∧
      ∀ᵐ t' ∂K g, ∀ k, a (T.symm^[k + 1] (π (g, t))) = a (T.symm^[k + 1] (π (g, t')))

end analytic_box_measure_dynamics


namespace analytic_box_measure_dynamics
open MeasureTheory ProbabilityTheory Filter Topology Metric Set G
open scoped Matrix.Norms.Elementwise
attribute [instance] Box.nat_seq_to_real_seq symbolic_dynamics_data.def_height_bounds_and_constructions_5 symbolic_dynamics_data.sY symbolic_dynamics_data.analytic_shift

structure weight_data (N : ℕ) where
  lam : Fin N → ℝ
  b : ℕ
  top : ℝ
  pos : ∀ i, 0 < lam i ∧ lam i ≤ top ∧ top < (b + 1) * lam i
variable {N R s κ : ℕ} (Λ : weight_data N)
def weight_data.wt (m : bounded_poly_property N (Λ.b + 1)) : ℝ := ∑ i, (m i : ℕ) * Λ.lam i
def weight_data.ι : Type := {i : bounded_poly_property N (Λ.b + 1) × Bool // Λ.wt i.1 ≤ Λ.top ∧ (i.1 = 0 → i.2 = true)}
instance : Fintype Λ.ι := by classical exact inferInstanceAs (Fintype (Subtype _))
instance : DecidableEq Λ.ι := Classical.decEq _
def weight_data.base_weighted_sum (i : Λ.ι) : ℝ := Λ.wt i.1.1
def weight_data.monomial_real_component (z : E N) (i : Λ.ι) : ℝ := (if i.1.2 then Complex.re else Complex.im) (∏ j, z j ^ (i.1.1 j : ℕ))
def weight_data.H_det_one (g : real_matrix Λ.ι) (z : E N) (j : Fin N) : ℂ :=
  ∑ i : Λ.ι, if i.1.1 = Pi.single j 1 then (if i.1.2 then 1 else Complex.I) * (g.mulVec (Λ.monomial_real_component z) i : ℝ) else 0
def weight_data.exists_renaming_subgroup (g : real_matrix Λ.ι) : Prop := IsUnit g ∧ (∀ i j, g i j ≠ 0 → Λ.base_weighted_sum j ≤ Λ.base_weighted_sum i) ∧ Differentiable ℂ (Λ.H_det_one g) ∧ ∀ z, g.mulVec (Λ.monomial_real_component z) = Λ.monomial_real_component (Λ.H_det_one g z)
def weight_data.is_analytic_transition (φ : E N → E N) : Prop := AnalyticAt ℂ φ 0 ∧ ∀ z, Tendsto (fun t => Λ.H_det_one (diagonal_exp_weight Λ.base_weighted_sum t) (φ (Λ.H_det_one (diagonal_exp_weight Λ.base_weighted_sum (-t)) z))) atTop (𝓝 z)
def weight_data.ef (Λ : weight_data (R + s)) : weight_data R := ⟨fun i => Λ.lam (Fin.castAdd s i), Λ.b, Λ.top, fun _ => Λ.pos _⟩
instance (X : Box N s κ) : MeasurableSpace X.I := ⊤
def Box.p (X : Box N s κ) : Measure X.I := Measure.sum fun i => ((X.d ^ (N * X.n i))⁻¹ : NNReal) • Measure.dirac i
def Box.τ (X : Box N s κ) : Measure (ℕ → X.I) := Measure.infinitePi fun _ => X.p

structure box_coordinate_data (X : Box (R + s) s κ) where
  Λ : weight_data (R + s)
  z : (ℕ → X.I) × E (R + s) → E (R + s) → E (R + s)
  A : E (R + s) → real_matrix Λ.ι
  F : E (R + s) → E (R + s)
  a : E (R + s) → X.I
  image_measurable_set : Measurable (Function.uncurry z) ∧ Measurable F ∧ Measurable a ∧ Measurable A ∧ ∀ i, ∀ x ∈ X.V, F (X.β i x) = x ∧ a (X.β i x) = i
  from_good : height_bound_algebraic_independence (X.τ.prod X.μ) (fun y => (primrec_fin_cons (a y.2) y.1, F y.2)) Λ.base_weighted_sum fun y => A y.2
  emb : ∀ᵐ y ∂X.τ.prod X.μ, padic_data (B _) (z y) ∧ z y y.2 = 0 ∧
    (∃ ζ : E s → E s, AnalyticOnNhd ℂ ζ (X.q '' B _) ∧ ∀ u ∈ B _, ∀ j, z y u (Fin.natAdd R j) = ζ (X.q u) j) ∧
    (∀ i, Λ.exists_renaming_subgroup (A (X.β i y.2)) ∧ EqOn (z (primrec_fin_cons i y.1, y.2)) (Λ.H_det_one (A (X.β i y.2)) ∘ z (y.1, X.β i y.2) ∘ X.β i) (B _)) ∧
    (∀ᵐ x ∂X.μ, ∃ g, Λ.exists_renaming_subgroup g ∧ EqOn (z (y.1, x)) (Λ.H_det_one g ∘ z y) (B _)) ∧
    ∀ᵐ α ∂X.τ, ∃ γ, Λ.is_analytic_transition γ ∧ z y =ᶠ[𝓝 y.2] γ ∘ z (α, y.2)
  two : ∃ G : Set ((ℕ → X.I) × E (R + s)), (∀ᵐ y ∂X.τ.prod X.μ, y ∈ G) ∧ ∀ y ∈ G, ∀ y' ∈ G,
    (y.1 = y'.1 → ∃ g, Λ.exists_renaming_subgroup g ∧ EqOn (z y') (Λ.H_det_one g ∘ z y) (B _)) ∧ (y.2 = y'.2 → ∃ γ, Λ.is_analytic_transition γ ∧ z y =ᶠ[𝓝 y.2] γ ∘ z y')
def number_field_data : Prop := ∀ (R s κ : ℕ) (X : Box (R + s) s κ), Nonempty (box_coordinate_data X)

def independent_pair_structure {X : Box N s κ} {r : ℕ} {approx_condition_A} (S : symbolic_dynamics_data X r approx_condition_A) : Prop :=
  (∀ i (c : ℕ → (b : ℕ) × (bounded_poly_property N b → ℂ)) (D : Set (E N × (ℕ → ℝ))), MeasurableSet D →
    S.P {y | S.a (S.T.symm y) = i ∧ (S.x y, fun k => infDist (c k).2 (S.J (c k).1 y : Set _)) ∈ D} =
      X.p {i} * S.P {y | (S.x y, fun k => infDist (c k).2 (S.J (c k).1 y : Set _)) ∈ D}) ∧
  ∃ (z : E N → E N) (D k : ℕ), r + k = N ∧ padic_data (B N) z ∧ ∀ᵐ y ∂S.P, ∃ (c : Fin k → bounded_poly_property N D → ℂ) (ψ : E r → E N),
    Function.Surjective (fderiv ℂ (fun u i => map_aeval_2 (c i) (z u)) (S.x y)) ∧ AnalyticAt ℂ ψ 0 ∧ ψ 0 = S.x y ∧ Function.Injective (fderiv ℂ ψ 0) ∧
    (∀ᶠ t in 𝓝 0, ∀ i, map_aeval_2 (c i) (z (ψ t)) = 0) ∧ ∀ b c', c' ∈ S.J b y ↔ divisibility_at_point b (map_aeval_2 c' ∘ ψ) 0
def is_infinitesimal_good {X : Box (R + s) s κ} (Z : box_coordinate_data X) : Prop := ∀ᵐ y ∂X.τ.prod X.μ, let Λ := Z.Λ.ef
  ∃ (k g : Submodule ℝ (real_matrix Λ.ι)) (G₁ : Submonoid (real_matrix Λ.ι)), polynomial_data_structure Λ.base_weighted_sum k ∧ (∀ u ∈ exp_image k, Λ.exists_renaming_subgroup u) ∧ (∃ v ∈ k, Λ.H_det_one v 0 ≠ 0) ∧
    (∀ a ∈ G₁, Λ.exists_renaming_subgroup a ∧ matrix_entries_are_polynomials_of_bounded_degree Λ.base_weighted_sum a ∧ a⁻¹ ∈ G₁ ∧ conjugate_clm a k = k ∧ conjugate_clm a g = g) ∧ Matrix.diagonal Λ.base_weighted_sum ∉ g ∧
    (∀ v ∈ g, (∀ t : ℝ, NormedSpace.exp (t • v) ∈ G₁) ∧ ∀ v' ∈ g, v * v' - v' * v ∈ g) ∧
    (∀ (c : ℝ → real_matrix Λ.ι) v, HasDerivAt c v 0 → c 0 = 1 → (∀ᶠ t in 𝓝 0, c t ∈ G₁) → v ∈ g) ∧
    ∀ᵐ α ∂X.τ, ∃ γ, Λ.is_analytic_transition γ ∧
      (∀ᶠ u in 𝓝 y.2, X.q u = X.q y.2 → γ (fun i => Z.z (α, y.2) u (Fin.castAdd s i)) = fun i => Z.z y u (Fin.castAdd s i)) ∧
      ∀ᶠ u in 𝓝[exp_image k] 1, ∃ u' ∈ exp_image k, ∃ a ∈ G₁, Λ.is_analytic_transition (Λ.H_det_one (u' * a)⁻¹ ∘ γ ∘ Λ.H_det_one u)
def project_to_tail (z : E (R + s)) : E s := fun j => z (Fin.natAdd R j)
structure shift_invariant_data {X : Box (R + s) s κ} {r : ℕ} {approx_condition_A} (S : symbolic_dynamics_data X r approx_condition_A) (Z : box_coordinate_data X) where
  L : skew_product_data Z.Λ.base_weighted_sum
  ok : L.ergodicity_and_injectivity
  e : L.I ≃ X.I
  al : L.Ξ → ℕ → X.I
  cod : (ℕ → L.I) → E (R + s)
  c : (ℕ → X.I) → E (R + s) → E (R + s)
  b : L.valuation_ring_structure → real_matrix Z.Λ.ι
  a : L.Ξ → real_matrix Z.Λ.ι
  f : L.Ξ → (Fin r ↪ Fin (R + s))
  subring_of_pairs : L.Ξ → E r → E (R + s)
  pr : S.Y → L.valuation_ring_structure
  ρ : Measure ((ℕ → L.I) × ℝ)
  Θ : (ℕ → X.I) × (ℕ → L.I) × ℝ → L.valuation_ring_structure
  mp : L.p.map e = X.p ∧ MeasurePreserving al L.τ X.τ ∧ MeasurePreserving cod L.μ X.μ ∧ MeasurePreserving pr S.P L.P ∧
    IsProbabilityMeasure ρ ∧ MeasurePreserving Θ (X.τ.prod ρ) L.P
  image_measurable_set : Measurable (Function.uncurry c) ∧ Measurable b ∧ Measurable a ∧ ∀ φ, MeasurableSet {ξ | f ξ = φ}
  code : (∀ x, cod x ∈ closure X.V ∧ cod x = X.β (e (x 0)) (cod fun k => x (k + 1))) ∧ (∀ z, al (L.S z) = primrec_fin_cons (e z.2) (al z.1)) ∧
    (∀ ξ t, subring_of_pairs ξ t = Z.Λ.H_det_one (a ξ) (Function.extend (f ξ) t 0)) ∧ (∀ y, matrix_entries_are_polynomials_of_bounded_degree Z.Λ.base_weighted_sum (b y)) ∧ (∀ z, al (Θ z).1 = z.1 ∧ (Θ z).2 = z.2.1) ∧
    ∀ ξ index_map_x x, al ξ = al index_map_x → L.s (ξ, x) = L.s (index_map_x, x) ∧ b (ξ, x) = b (index_map_x, x)
  fr : ∀ᵐ y ∂L.P, Z.Λ.exists_renaming_subgroup (L.s y) ∧ Z.Λ.exists_renaming_subgroup (b y) ∧ Z.Λ.exists_renaming_subgroup (L.u (y.1, y.2 0)) ∧ Z.Λ.exists_renaming_subgroup (a y.1) ∧ matrix_entries_are_polynomials_of_bounded_degree Z.Λ.base_weighted_sum (a y.1) ∧
    EqOn (c (al y.1)) (Z.Λ.H_det_one (L.s y * b y) ∘ Z.z (al y.1, cod y.2)) (B _) ∧ (∀ g ∈ [L.s y, b y, L.a y], ∀ z z', project_to_tail z = project_to_tail z' ↔ project_to_tail (Z.Λ.H_det_one g z) = project_to_tail (Z.Λ.H_det_one g z')) ∧
    (b (L.T y))⁻¹ * L.a y * b y = Z.A (cod y.2) ∧ range (subring_of_pairs (L.T y).1) = Z.Λ.H_det_one (L.a y) '' range (subring_of_pairs y.1)
  inj : ∃ G, (∀ᵐ ξ ∂L.τ, ξ ∈ G) ∧ InjOn (fun ξ => (al ξ, range (subring_of_pairs ξ))) G
  cons_derivations : ∀ᵐ y ∂S.P, pr (S.T y) = L.T (pr y) ∧ cod (pr y).2 = S.x y ∧ (∀ k, al (pr y).1 k = S.a (S.T.symm^[k + 1] y)) ∧
    ∃ ψ : E r → E (R + s), AnalyticAt ℂ ψ 0 ∧ ψ 0 = S.x y ∧ c (al (pr y).1) ∘ ψ =ᶠ[𝓝 0] Z.Λ.H_det_one (L.s (pr y)) ∘ subring_of_pairs (pr y).1 ∧
      ∀ k c', c' ∈ S.J k y ↔ divisibility_at_point k (map_aeval_2 c' ∘ ψ) 0
  fn : ∀ v, L.triple_complementary_flag v → ∃ v' : L.Ξ → Submodule ℝ (real_matrix Z.Λ.ι), measurable_submodule_family v' ∧ ∀ᵐ y ∂L.P, v y = v' y.1
  all : ∀ v, L.triple_complementary_flag v → ∀ᵐ z ∂(X.τ.prod X.τ).prod ρ, conjugate_clm (b (Θ (z.1.1, z.2)))⁻¹ (v (Θ (z.1.1, z.2))) = conjugate_clm (b (Θ (z.1.2, z.2)))⁻¹ (v (Θ (z.1.2, z.2))) ∧
    Z.Λ.H_det_one (b (Θ (z.1.1, z.2)))⁻¹ '' range (subring_of_pairs (Θ (z.1.1, z.2)).1) = Z.Λ.H_det_one (b (Θ (z.1.2, z.2)))⁻¹ '' range (subring_of_pairs (Θ (z.1.2, z.2)).1)
  shift : ∃ F : (ℕ → L.I) × ℝ → (ℕ → L.I) × ℝ, MeasurePreserving (fun z => (primrec_fin_cons (e (z.2.1 0)) z.1, F z.2)) (X.τ.prod ρ) (X.τ.prod ρ) ∧
    ∀ᵐ z ∂X.τ.prod ρ, L.T (Θ z) = Θ (primrec_fin_cons (e (z.2.1 0)) z.1, F z.2)
section
variable {r' j : ℕ} {X : Box (R + s) s κ} {approx_condition_A : (E (r' + j) → E (R + s)) → Prop} {S : symbolic_dynamics_data X (r' + j) approx_condition_A} {Z : box_coordinate_data X} (Y : shift_invariant_data S Z)
def shift_invariant_data.affine_set (ξ : Y.L.Ξ) (g : real_matrix Z.Λ.ι) : Set (E (r' + j)) := (Z.Λ.H_det_one g ∘ Y.subring_of_pairs ξ) ⁻¹' (Y.c (Y.al ξ) '' B _)
def shift_invariant_data.negation_equiv (ξ : Y.L.Ξ) (g : real_matrix Z.Λ.ι) : E (r' + j) → E (R + s) := Function.invFunOn (Y.c (Y.al ξ)) (B _) ∘ Z.Λ.H_det_one g ∘ Y.subring_of_pairs ξ
def shift_invariant_data.main_structure_unitary_approximation_setup (P : exterior_clifford_module_structure Y.L) : Prop := (∀ i, P.e i = X.d ^ ((r' + j) * X.n (Y.e i))) ∧ (∀ ξ index_map_x, Y.al ξ = Y.al index_map_x → P.m ξ = P.m index_map_x) ∧ ∀ᵐ ξ ∂Y.L.τ,
  (∀ g ∈ exp_image (P.m ξ), Z.Λ.exists_renaming_subgroup g ∧ (∀ z z', project_to_tail z = project_to_tail z' → project_to_tail (Z.Λ.H_det_one g z) = project_to_tail (Z.Λ.H_det_one g z')) ∧
    (g ∈ exp_image (P.n ξ) ↔ range (project_to_tail ∘ Z.Λ.H_det_one g ∘ Y.subring_of_pairs ξ) = range (project_to_tail ∘ Y.subring_of_pairs ξ))) ∧
  (∀ g ∈ exp_image (P.l ξ), range (Z.Λ.H_det_one g ∘ Y.subring_of_pairs ξ) = range (Y.subring_of_pairs ξ)) ∧ ∀ g, (ξ, g) ∈ P.adic_completion_fundamentals → Z.Λ.exists_renaming_subgroup g ∧ quasi_norm_structure X r' j (Y.affine_set ξ g ∩ Y.negation_equiv ξ g ⁻¹' X.V) (Y.negation_equiv ξ g) ∧
    (P.t (ξ, g)).map Y.cod = ((X.X.T (Y.affine_set ξ g) (Y.negation_equiv ξ g)).map (Y.negation_equiv ξ g)).restrict X.V ∧
    ∀ᵐ x ∂P.t (ξ, g), (∀ k, Y.cod (fun n => x (n + k)) ∈ X.V) ∧ Z.Λ.H_det_one (Y.L.s (ξ, x)) 0 = Y.c (Y.al ξ) (Y.cod x)
def shift_invariant_data.paired_orthogonality {H : partial_rref_form Y.L} (W : extended_pair_structure H) : Prop := W.b = Y.b ∧ (∀ ξ index_map_x, W.pa ξ = W.pa index_map_x ↔ Y.al ξ = Y.al index_map_x) ∧
  W.Q = ((X.τ.prod X.τ).prod Y.ρ).map (fun z => (Y.Θ (z.1.1, z.2), Y.Θ (z.1.2, z.2))) ∧ ∀ᵐ z ∂W.Q, ∃ (γ : E (R + s) → E (R + s)) (d : real_matrix Z.Λ.ι → real_matrix Z.Λ.ι),
    Z.Λ.is_analytic_transition γ ∧ Z.z (Y.al z.1.1, Y.cod z.1.2) =ᶠ[𝓝 (Y.cod z.1.2)] γ ∘ Z.z (Y.al z.2.1, Y.cod z.1.2) ∧ AnalyticAt ℝ d 1 ∧
    ∀ᶠ g in 𝓝[exp_image (conjugate_clm (Y.b z.1)⁻¹ (H.m z.1.1))] 1, Z.Λ.exists_renaming_subgroup (d g) ∧ matrix_entries_are_polynomials_of_bounded_degree Z.Λ.base_weighted_sum (d g) ∧ Z.Λ.is_analytic_transition (Z.Λ.H_det_one (W.Γ z g * d g)⁻¹ ∘ γ ∘ Z.Λ.H_det_one g)
def shift_invariant_data.approximation_structure_probabilistic_independence_bounds (H K : partial_rref_form Y.L) : Prop := ∀ᵐ ξ ∂Y.L.τ, ∃ k : Submodule ℝ (real_matrix Z.Λ.ι), polynomial_data_structure Z.Λ.base_weighted_sum k ∧
  (∀ v, v ∈ k ↔ v ∈ K.l ξ ∧ project_to_tail (Z.Λ.H_det_one v 0) = 0) ∧ k ⊔ H.l ξ = K.l ξ ∧ (∀ v ∈ k, (∀ z, project_to_tail z = 0 → Z.Λ.H_det_one v z = 0) → v ∈ H.l ξ) ∧
  (K.l ξ ≠ H.l ξ → ∃ v ∈ k, Z.Λ.H_det_one v 0 ≠ 0)
def shift_invariant_data.lift_chain_structure (P : exterior_clifford_module_structure Y.L) (H : partial_rref_form Y.L) : Prop := H.l = P.l ∧ H.n = P.n ∧ H.m = P.m ∧ (∀ z, H.e z = P.e z.2) ∧
  ∀ᵐ y ∂Y.L.P, (∀ᵐ g ∂H.lam y.1, (y.1, g) ∈ P.adic_completion_fundamentals) ∧ ∀ g,
    (H.κ (y.1, g)).restrict (ball (Y.L.s y) (P.r y)) = ((P.t (y.1, g)).map fun x => Y.L.s (y.1, x)).restrict (ball (Y.L.s y) (P.r y))
end
def holds_free_lattice_evaluation (p : ∀ {R s κ r' j : ℕ} {X : Box (R + s) s κ} {approx_condition_A : (E (r' + j) → E (R + s)) → Prop} {S : symbolic_dynamics_data X (r' + j) approx_condition_A} {Z : box_coordinate_data X}, shift_invariant_data S Z → Prop) : Prop :=
  ∀ (R s κ r' j : ℕ) (X : Box (R + s) s κ) (approx_condition_A : (E (r' + j) → E (R + s)) → Prop) (S : symbolic_dynamics_data X (r' + j) approx_condition_A) (Z : box_coordinate_data X) (Y : shift_invariant_data S Z),
    (∀ ψ, approx_condition_A ψ → quasi_norm_structure X r' j (B _) ψ) → p Y
def witness_existence_2 : Prop := ∀ (R s κ r : ℕ) (X : Box (R + s) s κ) (approx_condition_A : (E r → E (R + s)) → Prop) (S : symbolic_dynamics_data X r approx_condition_A) (Z : box_coordinate_data X), Nonempty (shift_invariant_data S Z)
def existence_of_alpha_cocycle : Prop := holds_free_lattice_evaluation fun Y => ∃ P, Y.main_structure_unitary_approximation_setup P
def reduced_index_type : Prop := holds_free_lattice_evaluation fun Y => ∀ P H, Y.main_structure_unitary_approximation_setup P → Y.lift_chain_structure P H → ∃ W : extended_pair_structure H, Y.paired_orthogonality W
def complement_existence_property : Prop := holds_free_lattice_evaluation fun Y => ∀ P H K, Y.main_structure_unitary_approximation_setup P → Y.lift_chain_structure P H → K.Over H → Y.approximation_structure_probabilistic_independence_bounds H K
def equal_case_conclusion : Prop := holds_free_lattice_evaluation fun {_ _ _ _ _ _ _ S _} Y => ∀ P (H K : partial_rref_form Y.L) (W : extended_pair_structure H), Y.main_structure_unitary_approximation_setup P → Y.lift_chain_structure P H → K.Over H → K.immediate_successor → Y.paired_orthogonality W →
  (∀ᵐ ξ ∂Y.L.τ, K.l ξ = H.l ξ) → independent_pair_structure S
def unequal_case_conclusion : Prop := holds_free_lattice_evaluation fun {_ _ _ _ _ _ _ _ Z} Y => ∀ P H K (W : extended_pair_structure H), Y.main_structure_unitary_approximation_setup P → Y.lift_chain_structure P H → K.Over H → K.immediate_successor → Y.paired_orthogonality W → Y.approximation_structure_probabilistic_independence_bounds H K →
  ¬ (∀ᵐ ξ ∂Y.L.τ, K.l ξ = H.l ξ) → is_infinitesimal_good Z
def main_dichotomy_analytic_box_measure_dynamics : Prop := ∀ (R s κ r' j : ℕ) (X : Box (R + s) s κ) (approx_condition_A : (E (r' + j) → E (R + s)) → Prop) (S : symbolic_dynamics_data X (r' + j) approx_condition_A) (Z : box_coordinate_data X),
  (∀ ψ, approx_condition_A ψ → quasi_norm_structure X r' j (B _) ψ) → independent_pair_structure S ∨ is_infinitesimal_good Z
theorem main_theorem_analytic_box_measure_dynamics (h1 : witness_existence_2) (h2 : existence_of_alpha_cocycle) (h3 : kernel_construction_exists) (h4 : final_contradiction) (h5 : reduced_index_type) (reduction_coordinate_height_dichotomy : complement_existence_property) (h7 : equal_case_conclusion) (z_sub_x_ne_zero : unequal_case_conclusion) : main_dichotomy_analytic_box_measure_dynamics := by
  intro R s κ r' j X approx_condition_A S Z h
  obtain ⟨Y⟩ := h1 R s κ _ X approx_condition_A S Z
  obtain ⟨P, hP⟩ := h2 R s κ r' j X approx_condition_A S Z Y h
  obtain ⟨H, hH⟩ := h3 _ _ Y.L P Y.ok
  obtain ⟨K, hK, hM⟩ := h4 _ _ Y.L H Y.ok
  obtain ⟨W, hW⟩ := h5 R s κ r' j X approx_condition_A S Z Y h P H hP hH
  by_cases hc : ∀ᵐ ξ ∂Y.L.τ, K.l ξ = H.l ξ
  · exact .inl (h7 R s κ r' j X approx_condition_A S Z Y h P H K W hP hH hK hM hW hc)
  · exact .inr (z_sub_x_ne_zero R s κ r' j X approx_condition_A S Z Y h P H K W hP hH hK hM hW (reduction_coordinate_height_dichotomy R s κ r' j X approx_condition_A S Z Y h P H K hP hH hK) hc)

end analytic_box_measure_dynamics
