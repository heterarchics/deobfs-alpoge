import Proofs.matrix_cocycle_lyapunov

set_option autoImplicit false
noncomputable section
def analytic_box_measure_dynamics.primrec_fin_cons {I : Type} (i : I) (α : ℕ → I) : ℕ → I := fun n => Nat.casesOn n i α
namespace analytic_box_measure_dynamics.G
open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped Matrix.Norms.Elementwise

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Y : Type} [MeasurableSpace Y]
def measure_preserving_entropy_identity : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Y Z I : Type) [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace Z]
  [StandardBorelSpace Z] [Countable I] (P : Measure Y) [IsProbabilityMeasure P] (T : Y ≃ᵐ Y) (x : Y → Z) (a : Z → I) (S : Z → Z) (p : I → ℝ)
  (A : Z → real_matrix ι) (v : Y → Submodule ℝ (ι → ℝ)), MeasurePreserving T P P → Measurable x → Measurable S → (∀ i, MeasurableSet {z | a z = i}) →
    Function.Injective (fun z => (a z, S z)) → (∀ᵐ y ∂P, x (T y) = S (x y)) →
    (∀ i D, MeasurableSet D → P.real {y | a (x y) = i ∧ x (T y) ∈ D} = p i * P.real (x ⁻¹' D)) → Summable (fun i => p i * Real.log (p i)) →
    Measurable A → height_bound_algebraic_independence P T 0 (A ∘ x) → log_norm_integrable P (A ∘ x) → measurable_submodule_family v → (∀ᵐ y ∂P, (v y).map (A (x y)).mulVecLin = v (T y)) →
    ∀ i (c : ℕ → ι → ℝ) (D : Set (Z × (ℕ → ℝ))), MeasurableSet D →
      P.real {y | a (x y) = i ∧ (x (T y), fun k => infDist (c k) (v (T y) : Set (ι → ℝ))) ∈ D} =
        p i * P.real {y | (x y, fun k => infDist (c k) (v y : Set (ι → ℝ))) ∈ D}

structure skew_product_data (w : ι → ℝ) where
  Ξ : Type
  I : Type
  [inst_measurable_space : MeasurableSpace Ξ] [h_borel_space : StandardBorelSpace Ξ] [mem_span_singleton_iff_dvd : MeasurableSpace I] [nat_seq_to_real_seq : Countable I] [derivation_i : DiscreteMeasurableSpace I]
  τ : Measure Ξ
  p : Measure I
  [h_prob_measure : IsProbabilityMeasure τ] [pp : IsProbabilityMeasure p]
  S : Ξ × I ≃ᵐ Ξ
  inv : MeasurePreserving S (τ.prod p) τ
  A : Ξ × I → real_matrix ι
  u : Ξ × I → real_matrix ι
  s : Ξ × (ℕ → I) → real_matrix ι
  image_measurable_set : Measurable A ∧ Measurable u ∧ Measurable s
  lo : (∀ z, matrix_entries_are_polynomials_of_bounded_degree w (A z) ∧ ge_pow_two w (u z - 1)) ∧ ∀ y, ge_pow_two w (s y - 1)
attribute [instance] skew_product_data.inst_measurable_space skew_product_data.h_borel_space skew_product_data.mem_span_singleton_iff_dvd skew_product_data.nat_seq_to_real_seq skew_product_data.derivation_i skew_product_data.h_prob_measure skew_product_data.pp
variable {w : ι → ℝ} (L : skew_product_data w)
abbrev skew_product_data.valuation_ring_structure := L.Ξ × (ℕ → L.I)
def skew_product_data.μ : Measure (ℕ → L.I) := Measure.infinitePi fun _ => L.p
def skew_product_data.P : Measure L.valuation_ring_structure := L.τ.prod L.μ
def skew_product_data.T (y : L.valuation_ring_structure) : L.valuation_ring_structure := (L.S (y.1, y.2 0), fun n => y.2 (n + 1))
def skew_product_data.a (y : L.valuation_ring_structure) : real_matrix ι := L.A (y.1, y.2 0)
def skew_product_data.Φ (z : L.Ξ × L.I) (g : real_matrix ι) : real_matrix ι := L.u z * L.A z * g * (L.A z)⁻¹
def skew_product_data.ergodicity_and_injectivity : Prop := height_bound_algebraic_independence L.P L.T w L.a ∧ (∀ᵐ y ∂L.P, L.s (L.T y) = L.Φ (y.1, y.2 0) (L.s y)) ∧
  ∃ G, (∀ᵐ y ∂L.P, y ∈ G) ∧ InjOn (fun y : L.valuation_ring_structure => (y.1, L.s y)) G
def skew_product_data.triple_complementary_flag (v : L.valuation_ring_structure → Submodule ℝ (real_matrix ι)) : Prop := measurable_submodule_family v ∧ ∀ᵐ y ∂L.P, polynomial_data_structure w (v y) ∧ v (L.T y) = conjugate_clm (L.a y) (v y)

def main_coupling_theorem : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (L : skew_product_data w) (π : L.valuation_ring_structure → ℝ) (c : Kernel (L.Ξ × ℝ) (ℕ → L.I))
  [IsMarkovKernel c] (G : Set L.valuation_ring_structure), L.ergodicity_and_injectivity → Measurable π → (L.P.map fun y => (y.1, π y)).compProd c = L.P.map (fun y => ((y.1, π y), y.2)) →
    (∀ᵐ y ∂L.P, y ∈ G) → (∀ y ∈ G, ∀ y' ∈ G, y.1 = y'.1 → y.2 0 = y'.2 0 → (π y = π y' ↔ π (L.T y) = π (L.T y'))) →
    ∃ v : L.Ξ × ℝ → Submodule ℝ (real_matrix ι), measurable_submodule_family v ∧ L.triple_complementary_flag (fun y => v (y.1, π y)) ∧
      ∀ᵐ y ∂L.P, eval_separating_set (v (y.1, π y)) ((c (y.1, π y)).map fun x => (L.s y)⁻¹ * L.s (y.1, x))

structure partial_rref_form where
  l : L.Ξ → Submodule ℝ (real_matrix ι)
  n : L.Ξ → Submodule ℝ (real_matrix ι)
  m : L.Ξ → Submodule ℝ (real_matrix ι)
  σ : Kernel L.Ξ (real_matrix ι)
  lam : Kernel L.Ξ (real_matrix ι)
  κ : Kernel (L.Ξ × real_matrix ι) (real_matrix ι)
  e : L.Ξ × L.I → NNReal
  sf : IsSFiniteKernel σ ∧ IsSFiniteKernel lam ∧ IsSFiniteKernel κ ∧ Measurable e
  approximation_step_frobenius_approximation_convergence : L.triple_complementary_flag (l ·.1) ∧ L.triple_complementary_flag (n ·.1) ∧ L.triple_complementary_flag (m ·.1) ∧ ∀ ξ, l ξ ≤ n ξ ∧ n ξ ≤ m ξ
  eqv : ∀ᵐ z ∂L.τ.prod L.p, L.p {z.2} • σ (L.S z) = (σ z.1).map (L.Φ z) ∧ 0 < e z ∧
    ∀ g, κ (L.S z, L.Φ z g) = e z • (κ (z.1, g)).map (L.Φ z)
  pt : ∀ᵐ y ∂L.P, L.μ.map (fun x => L.s (y.1, x)) ≤ σ y.1 ∧ (∃ O ∈ 𝓝 (L.s y), σ y.1 O = L.μ.map (fun x => L.s (y.1, x)) O) ∧
    eval_separating_set (m y.1) ((σ y.1).map ((L.s y)⁻¹ * ·)) ∧ eval_separating_set (l y.1) ((κ (y.1, L.s y)).map ((L.s y)⁻¹ * ·))
  and_subspace_intersection_trivial : ∀ᵐ ξ ∂L.τ, IsLocallyFiniteMeasure (lam ξ) ∧ (∀ X ∈ l ξ, (lam ξ).map (· * ex X) = lam ξ ∧ ∀ g, κ (ξ, g * ex X) = κ (ξ, g)) ∧
    (∀ g, ∀ᵐ g' ∂κ (ξ, g), ge_pow_two w (g - 1) ∧ ∃ X ∈ l ξ, g' = g * ex X) ∧ (∀ᵐ g ∂lam ξ, κ (ξ, g) ≠ 0) ∧ (∀ R, ∃ C : NNReal, ∀ g, κ (ξ, g) (ball 0 R) ≤ C) ∧
    ∀ F φ, Measurable F → Measurable φ → ∫⁻ g, F g * to_algebra_object (l ξ) φ g ∂σ ξ = ∫⁻ g, φ g * ∫⁻ g', F g' ∂κ (ξ, g) ∂lam ξ
variable {L}
def partial_rref_form.immediate_successor (H : partial_rref_form L) : Prop := ∀ᵐ ξ ∂L.τ, ∀ X ∈ H.n ξ, (∀ t : ℝ, (H.lam ξ).map (· * ex (t • X)) = H.lam ξ) → X ∈ H.l ξ
def partial_rref_form.Over (K H : partial_rref_form L) : Prop := K.n = H.n ∧ K.m = H.m ∧ K.σ = H.σ ∧ K.lam = H.lam ∧
  ∀ᵐ ξ ∂L.τ, H.l ξ ≤ K.l ξ ∧ ∀ g, K.κ (ξ, g) = (gaussian_measure_on_submodule (gamma_bound_to_self_bound (K.l ξ) (H.l ξ))).bind fun v => H.κ (ξ, g * ex v)
def final_contradiction : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (L : skew_product_data w) (H : partial_rref_form L), L.ergodicity_and_injectivity → ∃ K : partial_rref_form L, K.Over H ∧ K.immediate_successor
def block_diagonal_combination : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (L : skew_product_data w) (K : partial_rref_form L), L.ergodicity_and_injectivity → ∀ η > (0 : ENNReal),
  ∃ G, MeasurableSet G ∧ L.P Gᶜ ≤ η ∧ ∀ (ψ : real_matrix ι → ℝ) (R : ℝ), Continuous ψ → HasCompactSupport ψ → ∀ ε > (0 : ENNReal), ∃ c₀, ∀ c ≥ c₀,
    ∀ y ∈ G, L.T^[c] y ∈ G → ∫⁻ g in ball 0 R, ‖∫ h, ψ ((L.s y)⁻¹ * h) ∂K.κ (y.1, L.s y * (matrix_cocycle L.T L.a c y)⁻¹ * g * matrix_cocycle L.T L.a c y) -
      ∫ h, ψ ((L.s y)⁻¹ * h) ∂K.κ (y.1, L.s y)‖ₑ ∂(K.lam (L.T^[c] y).1).map ((L.s (L.T^[c] y))⁻¹ * ·) ≤ ε

structure Pair (K : partial_rref_form L) where
  Q : Measure (L.valuation_ring_structure × L.valuation_ring_structure)
  b : L.valuation_ring_structure → real_matrix ι
  D : L.valuation_ring_structure → NNReal
  Γ : L.valuation_ring_structure × L.valuation_ring_structure → real_matrix ι → real_matrix ι
  inv : Measure.QuasiMeasurePreserving (Prod.map L.T L.T) Q Q ∧ Q.map Prod.fst = L.P ∧ Q.map Prod.swap = Q
  image_measurable_set : Measurable b ∧ Measurable D ∧ ∀ y, matrix_entries_are_polynomials_of_bounded_degree w (b y) ∧ 0 < D y
  tendsto_diff : ∀ F : L.valuation_ring_structure → ℝ, Measurable F → TendstoInMeasure Q (fun n z => F (L.T^[n] z.1) - F (L.T^[n] z.2)) atTop 0
  equiv_centers : ∀ᵐ z ∂Q, z.1.2 = z.2.2 ∧ (b (L.T z.1))⁻¹ * L.a z.1 * b z.1 = (b (L.T z.2))⁻¹ * L.a z.2 * b z.2 ∧
    (∀ v ∈ [K.l, K.n, K.m], conjugate_clm (b z.1)⁻¹ (v z.1.1) = conjugate_clm (b z.2)⁻¹ (v z.2.1)) ∧
    K.e (z.1.1, z.1.2 0) * D (L.T z.1) / D z.1 = K.e (z.2.1, z.2.2 0) * D (L.T z.2) / D z.2
  norm_tuple : ∀ᵐ z ∂Q, let M := exp_image (conjugate_clm (b z.1)⁻¹ (K.m z.1.1))
    AnalyticAt ℝ (Γ z) 1 ∧ (∀ g ∈ M, Tendsto (fun t => diagonal_exp_weight w t * Γ z (diagonal_exp_weight w (-t) * g * diagonal_exp_weight w t) * diagonal_exp_weight w (-t)) atTop (𝓝 g)) ∧
    (∀ᶠ g in 𝓝[M] 1, g⁻¹ * Γ z g ∈ exp_image (conjugate_clm (b z.1)⁻¹ (K.n z.1.1)) ∧ Γ z.swap (Γ z g) = g) ∧
    ∃ O ∈ 𝓝 (1 : real_matrix ι), ∀ᵐ x ∂L.μ, (b z.2)⁻¹ * (L.s z.2)⁻¹ * L.s (z.2.1, x) * b z.2 ∈ O →
      Γ z ((b z.2)⁻¹ * (L.s z.2)⁻¹ * L.s (z.2.1, x) * b z.2) = (b z.1)⁻¹ * (L.s z.1)⁻¹ * L.s (z.1.1, x) * b z.1
def Pair.independent_pair_structure {K : partial_rref_form L} (Z : Pair K) : Prop :=
  ∀ᵐ z ∂Z.Q, ∀ᶠ g in 𝓝[exp_image (conjugate_clm (Z.b z.1)⁻¹ (K.l z.1.1))] 1, Z.Γ z g ∈ exp_image (conjugate_clm (Z.b z.1)⁻¹ (K.l z.1.1))
def pair_containment_goal : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (L : skew_product_data w) (K : partial_rref_form L) (Z : Pair K), L.ergodicity_and_injectivity → K.immediate_successor → Z.independent_pair_structure

def growth_bound_existence_matrix_cocycle_lyapunov : Prop := ∀ (J : Type) [Fintype J] (ρ j : J → ℝ) (i₀ : J), (∀ i, 0 < ρ i ∧ ρ i < j i) → ∃ c > (0 : ℝ), ∃ k : ℕ, ∀ ε ∈ Ioo 0 c,
  ∀ (N : J → ℕ → ℕ → ℝ) (C : ℕ → ℝ), (∀ n, 1 ≤ C n) → (∀ i a b, 0 ≤ N i a b) → 0 < N i₀ 0 0 →
    (∀ i (a b a' b' : ℕ), N i a' b' ≤ C a * C b * C a' * C b' *
      Real.exp (ρ i * (b' - b) - j i * (a' - a) + ε * (|(a' : ℝ) - a| + |(b' : ℝ) - b|)) * N i a b) →
    ∃ b : ℕ → ℕ, ∀ᶠ a : ℕ in atTop, (1 + c) * a ≤ b a ∧ ρ i₀ * b a ≤ 2 * j i₀ * a ∧ b a ≤ b (a + 1) ∧ b a < b (a + k) ∧
      (∀ i, c * N i a (b a) ≤ C a * C (b a)) ∧ ∃ i, 1 ≤ C a * C (b a) * N i a (b a)
def derivative_integral_vanishing : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (L : skew_product_data w) (K : partial_rref_form L), L.ergodicity_and_injectivity → K.immediate_successor → ∀ᵐ y ∂L.P,
  ∀ ξ : real_matrix ι → real_matrix ι, (∀ i j, good_pair_structure_bounded_linear_combination_extremality (ξ · i j)) → (∀ g ∈ exp_image (K.m y.1), ξ g ∈ K.n y.1 ∧
      Tendsto (fun t => diagonal_exp_weight w (-t) * ξ (diagonal_exp_weight w t * g * diagonal_exp_weight w (-t)) * diagonal_exp_weight w t) atTop (𝓝 0)) →
    (∀ φ : real_matrix ι → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → ∫ g, fderiv ℝ φ g (g * ξ g) ∂(K.lam y.1).map ((L.s y)⁻¹ * ·) = 0) →
    ∀ g ∈ exp_image (K.m y.1), ξ g ∈ K.l y.1
structure exterior_clifford_module_structure (L : skew_product_data w) where
  l : L.Ξ → Submodule ℝ (real_matrix ι)
  n : L.Ξ → Submodule ℝ (real_matrix ι)
  m : L.Ξ → Submodule ℝ (real_matrix ι)
  t : Kernel (L.Ξ × real_matrix ι) (ℕ → L.I)
  e : L.I → NNReal
  adic_completion_fundamentals : Set (L.Ξ × real_matrix ι)
  O : L.Ξ → Set (real_matrix ι)
  r : L.valuation_ring_structure → NNReal
  sf : IsSFiniteKernel t ∧ MeasurableSet adic_completion_fundamentals ∧ Measurable r ∧ ∀ i, 0 < e i
  approximation_step_frobenius_approximation_convergence : L.triple_complementary_flag (l ·.1) ∧ L.triple_complementary_flag (n ·.1) ∧ L.triple_complementary_flag (m ·.1) ∧ ∀ ξ, l ξ ≤ n ξ ∧ n ξ ≤ m ξ
  eqv : ∀ᵐ z ∂L.τ.prod L.p, O (L.S z) ⊆ L.Φ z '' O z.1 ∧ (∀ᵐ x ∂L.μ, x 0 ≠ z.2 → L.Φ z (L.s (z.1, x)) ∉ O (L.S z)) ∧ ∀ g,
    ((L.S z, L.Φ z g) ∈ adic_completion_fundamentals ↔ (z.1, g) ∈ adic_completion_fundamentals) ∧ t (L.S z, L.Φ z g) = e z.2 • ((t (z.1, g)).restrict {x | x 0 = z.2}).map (fun x k => x (k + 1)) ∧
      ∀ᵐ x ∂t (z.1, g), (x 0 = z.2 → L.s (L.T (z.1, x)) = L.Φ z (L.s (z.1, x))) ∧ (x 0 ≠ z.2 → L.Φ z (L.s (z.1, x)) ∉ O (L.S z))
  cos : ∀ᵐ ξ ∂L.τ, ∀ g, t (ξ, g) univ < ⊤ ∧ (∀ X ∈ l ξ, t (ξ, g * ex X) = t (ξ, g) ∧ ((ξ, g) ∈ adic_completion_fundamentals → (ξ, g * ex X) ∈ adic_completion_fundamentals)) ∧
    ∀ᵐ x ∂t (ξ, g), (ξ, g) ∈ adic_completion_fundamentals ∧ ∃ X ∈ l ξ, L.s (ξ, x) = g * ex X
  sym : ∀ F : L.valuation_ring_structure × (ℕ → L.I) → ENNReal, Measurable F →
    ∫⁻ y, ∫⁻ x, F (y, x) ∂t (y.1, L.s y) ∂L.P = ∫⁻ y, ∫⁻ x, F ((y.1, x), y.2) ∂t (y.1, L.s y) ∂L.P
  pt : ∀ᵐ y ∂L.P, 0 < r y ∧ (y.1, L.s y) ∈ adic_completion_fundamentals ∧ ball (L.s y) (r y) ⊆ O y.1 ∧
    (∀ g ∈ ball (L.s y) (r y), (y.1, g) ∈ adic_completion_fundamentals → r y ≤ t (y.1, g) univ ∧ r y * t (y.1, g) {x | L.s (y.1, x) ∈ ball (L.s y) (r y)} ≤ 1) ∧
    eval_separating_set (m y.1) (L.μ.map fun x => (L.s y)⁻¹ * L.s (y.1, x)) ∧ eval_separating_set (l y.1) ((t (y.1, L.s y)).map fun x => (L.s y)⁻¹ * L.s (y.1, x))
def kernel_construction_exists : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (L : skew_product_data w) (Z : exterior_clifford_module_structure L), L.ergodicity_and_injectivity → ∃ H : partial_rref_form L,
  H.l = Z.l ∧ H.n = Z.n ∧ H.m = Z.m ∧ (∀ z, H.e z = Z.e z.2) ∧ ∀ᵐ y ∂L.P, (∀ᵐ g ∂H.lam y.1, (y.1, g) ∈ Z.adic_completion_fundamentals) ∧ ∀ g,
    (H.κ (y.1, g)).restrict (ball (L.s y) (Z.r y)) = ((Z.t (y.1, g)).map fun x => L.s (y.1, x)).restrict (ball (L.s y) (Z.r y))
def partial_rref_form.structure_good_function (K : partial_rref_form L) (y₁ y₂ : L.valuation_ring_structure) : Prop := ∃ (c : Submodule ℝ (real_matrix ι)) (X Φ : real_matrix ι → real_matrix ι → real_matrix ι),
  c ⊓ K.l y₂.1 = ⊥ ∧ c ⊔ K.l y₂.1 = K.m y₂.1 ∧ (∀ v ∈ c, ∀ t, diagonal_exp_weight w t * v * diagonal_exp_weight w (-t) ∈ c) ∧
  (∀ i j, ∃ p : MvPolynomial (ι × ι ⊕ ι × ι) ℝ, ∀ h v, X h v i j = MvPolynomial.eval (Sum.elim (fun a => h a.1 a.2) fun a => v a.1 a.2) p) ∧
  (∀ v ∈ c, X 1 v = 0) ∧ (∃ h ∈ exp_image (K.l y₁.1), ∃ v ∈ c, X h v ≠ 0) ∧
  (∀ h ∈ exp_image (K.l y₁.1), Measurable (Φ h) ∧ ∀ v ∈ c, X h v ∈ c ∧ ex (-v) * ex (v + X h v) ∈ exp_image (K.n y₂.1) ∧
    Tendsto (fun t => diagonal_exp_weight w (-t) * X h (diagonal_exp_weight w t * v * diagonal_exp_weight w (-t)) * diagonal_exp_weight w t) atTop (𝓝 0) ∧ ∀ k ∈ exp_image (K.l y₂.1), Φ h (ex v * k) = ex (v + X h v) * k) ∧
  ∀ᵐ h ∂(K.κ (y₁.1, L.s y₁)).map ((L.s y₁)⁻¹ * ·),
    ((K.lam y₂.1).map ((L.s y₂)⁻¹ * ·)).map (Φ h) = (K.lam y₂.1).map ((L.s y₂)⁻¹ * ·)
def pair_containment_implies : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (L : skew_product_data w) (K : partial_rref_form L) (Z : Pair K) (G : Set L.valuation_ring_structure), L.ergodicity_and_injectivity → ¬ Z.independent_pair_structure →
  (∀ᵐ y ∂L.P, y ∈ G) → ∃ y₁ ∈ G, ∃ y₂ ∈ G, K.structure_good_function y₁ y₂
def no_on_full_measure_set : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (L : skew_product_data w) (K : partial_rref_form L), L.ergodicity_and_injectivity → K.immediate_successor →
  ∃ G : Set L.valuation_ring_structure, (∀ᵐ y ∂L.P, y ∈ G) ∧ ∀ y₁ ∈ G, ∀ y₂ ∈ G, ¬ K.structure_good_function y₁ y₂
theorem relation_subgroup (a : pair_containment_implies) (b : no_on_full_measure_set) : pair_containment_goal := fun ι _ _ w L K Z hL hK => by
  by_contra hn
  obtain ⟨G, hG, h⟩ := b ι w L K hL hK
  obtain ⟨y₁, h₁, y₂, h₂, hl⟩ := a ι w L K Z G hL hn hG
  exact h y₁ h₁ y₂ h₂ hl

structure extended_pair_structure (H : partial_rref_form L) extends Pair H where
  tau_pow_mem_A : Measure ℝ
  ρ : Measure ((ℕ → L.I) × ℝ)
  Θ : ℝ × (ℕ → L.I) × ℝ → L.valuation_ring_structure
  pa : L.Ξ → ℝ
  pr : IsProbabilityMeasure tau_pow_mem_A ∧ IsProbabilityMeasure ρ ∧ Measurable pa ∧ MeasurePreserving Θ (tau_pow_mem_A.prod ρ) L.P ∧
    Q = ((tau_pow_mem_A.prod tau_pow_mem_A).prod ρ).map fun z => (Θ (z.1.1, z.2), Θ (z.1.2, z.2))
  dep : (∀ᵐ z ∂tau_pow_mem_A.prod ρ, pa (Θ z).1 = z.1 ∧ (Θ z).2 = z.2.1) ∧ (∀ y, D y = 1) ∧
    ∀ ξ index_map_x x, pa ξ = pa index_map_x → L.s (ξ, x) = L.s (index_map_x, x) ∧ b (ξ, x) = b (index_map_x, x) ∧ H.m ξ = H.m index_map_x
  all : ∀ v, L.triple_complementary_flag v → ∀ᵐ z ∂Q, conjugate_clm (b z.1)⁻¹ (v z.1) = conjugate_clm (b z.2)⁻¹ (v z.2)
def quadratic_form_entry {e : ℕ} (h : Submodule ℝ (real_matrix ι)) (X : Fin e × Bool → real_matrix ι) : ℝ := Matrix.det (Matrix.of fun i j =>
  inner ℝ ((h.comap matrix_to_euclidean_space_matrix_cocycle_lyapunov)ᗮ.starProjection (WithLp.toLp 2 fun a => X (i, true) a.1 a.2)) (WithLp.toLp 2 fun a => X (j, false) a.1 a.2))
def card_ge_three_bound (l : Submodule ℝ (real_matrix ι)) (a : ι × ι) : real_matrix ι := proj_comp_distrib l (Matrix.single a.1 a.2 1)
def main_technical_condition : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (L : skew_product_data w) (H K : partial_rref_form L) (Z : extended_pair_structure H), L.ergodicity_and_injectivity → K.Over H → K.immediate_successor →
  (∀ᵐ z ∂Z.Q, ∀ᶠ g in 𝓝[exp_image (conjugate_clm (Z.b z.1)⁻¹ (K.l z.1.1))] 1, Z.Γ z g ∈ exp_image (conjugate_clm (Z.b z.1)⁻¹ (K.l z.1.1))) ∧
  ∃ (c : Kernel L.Ξ L.Ξ) (t : Kernel L.valuation_ring_structure (ℕ → L.I)) (m : L.valuation_ring_structure → ℝ), IsMarkovKernel c ∧ IsMarkovKernel t ∧ Measurable m ∧ (∀ y, 0 < m y) ∧
    (L.τ.compProd c).map Prod.swap = L.τ.compProd c ∧ (∀ᵐ ξ ∂L.τ, ∀ᵐ index_map_x ∂c ξ, Z.pa index_map_x = Z.pa ξ ∧ K.l index_map_x = K.l ξ ∧ c index_map_x = c ξ) ∧
    (L.P.compProd t).map (fun z => (z.1.1, z.2)) = L.P ∧ (∀ᵐ y ∂L.P, eval_separating_set (K.l y.1) ((t y).map fun x => (L.s y)⁻¹ * L.s (y.1, x))) ∧
    ∀ᵐ z ∂Z.Q, ∃ O ∈ 𝓝 (L.s z.2), ∀ᵐ x ∂t z.2, L.s (z.2.1, x) ∈ O →
      let B := Z.b (z.1.1, x) * (Z.b (z.2.1, x))⁻¹ * Z.b z.2 * (Z.b z.1)⁻¹
      conjugate_clm B (K.l z.1.1) = K.l z.1.1 ∧ ∀ e, let ν := (c z.1.1).restrict {ξ | Module.finrank ℝ (K.l ξ) = Module.finrank ℝ (H.l ξ) + e}
        ν.map (fun ξ (a : Fin e × Bool → ι × ι) => quadratic_form_entry (H.l ξ) (fun i => pred_iff_subst B (card_ge_three_bound (K.l z.1.1) (a i))) / m (ξ, z.1.2) ^ 2) =
          ν.map fun ξ (a : Fin e × Bool → ι × ι) => quadratic_form_entry (H.l ξ) (fun i => card_ge_three_bound (K.l z.1.1) (a i)) / m (ξ, z.1.2) ^ 2

end analytic_box_measure_dynamics.G
