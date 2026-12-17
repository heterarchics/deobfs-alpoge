import Proofs.schneider_transcendence_height_2

noncomputable section

open MvPolynomial bounded_height_framework.V bounded_height_framework.V.extended_scheme_height_properties NumberField Module Height

namespace bounded_height_framework.schneider_transcendence_height

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def delta_structure.valuation_subring_condition_schneider_transcendence_height {Y : presentation_data_descent_data_frobenius_lifting k K} (Δ : delta_structure Y) {F : Type} [Field F] [Algebra k F] (T : Finset F)
    (y : Fin (Y.M + 1) → F) : Prop := ∀ O : ValuationSubring F, (∀ c ∈ T, c ∈ O) → ∀ j b, y b ≠ 0 → (∀ i, y i / y b ∈ O) →
  (∃ l, 1 ≤ O.valuation (aeval y (Δ.eqn j l) / y b ^ Δ.deg j)) ∨ ∃ x, O.valuation x < 1 ∧
    ∀ l, O.valuation (aeval y (Δ.eqn j l) / y b ^ Δ.deg j) ^ Δ.weight j ≤ O.valuation x ^ Δ.level

def finite_solution_set_property_schneider_transcendence_height_2 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (Y : presentation_data_descent_data_frobenius_lifting k K)
  (Δ : delta_structure Y) (p m e : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K) (q : Fin (p + 1) → MvPolynomial (Fin (Y.M + 1)) k)
  (c : K), (⊤ : IntermediateField ℚ k).FG → Δ.delta_solution_property m τ f → c ≠ 0 →
  (∀ i, (q i).IsHomogeneous e ∧ aeval Y.x (q i) = c * f i) →
    ∃ (G : MvPolynomial (Fin (Y.M + 1)) k) (g : ℕ), G.IsHomogeneous g ∧ aeval Y.x G ≠ 0 ∧
      ∀ (F : Type) [Field F] [Algebra k F] (T : Finset F), (⊤ : IntermediateField k F).FG →
        {v : Fin p → F | ∃ y, specialization_property_schneider_transcendence_height Y y ∧ aeval y G ≠ 0 ∧ Δ.valuation_subring_condition_schneider_transcendence_height T y ∧
          ∀ i, v i * aeval y (q 0) = aeval y (q i.succ)}.Finite

def non_degeneracy_implies_property_schneider_transcendence_height_2 : Prop := ∀ (k : Type) [Field k] [CharZero k] (V : projective_scheme_data k) (F : Type) [Field F]
  [Algebra k F] [FiniteDimensional k F], (⊤ : IntermediateField ℚ k).FG → ¬ V.has_nullstellary_property F →
    no_valuation_bound_exists k V.function_field_adjoin

def homogeneous_polynomial_finiteness_schneider_transcendence_height_2 : Prop := ∀ (k : Type) [Field k] [CharZero k] (V : projective_scheme_data k) (n : ℕ),
  0 < n → (⊤ : IntermediateField ℚ k).FG → property_v_valuation_subring_cover k V.function_field_adjoin n →
    ∃ (G : MvPolynomial (Fin (V.M + 1)) k) (g : ℕ), G.IsHomogeneous g ∧ G ∉ V.ideal ∧
      ∀ (F : Type) [Field F] [Algebra k F], (⊤ : IntermediateField k F).FG →
        {x : Projectivization F (Fin (V.M + 1) → F) | V.is_cone_point x.rep ∧ aeval x.rep G ≠ 0}.Finite

def algebraic_independence_valuation_bound_schneider_transcendence_height : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (Y : presentation_data_descent_data_frobenius_lifting k K)
  (Δ : delta_structure Y) (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), Δ.delta_solution_property m τ f →
  AlgebraicIndependent k τ ∧ (∀ i, IsAlgebraic (IntermediateField.adjoin k (Set.range τ)) (f i)) ∧
  ∃ D : Fin p → Derivation k K K, (∀ a i, D a (τ i) = if a = i then 1 else 0) ∧
    ∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) → ∃ (u : Fin p → K) (y : K),
      (∀ i, u i ∈ IntermediateField.adjoin k (Set.range τ ∪ Set.range f)) ∧ det_ratio_def D u ≠ 0 ∧ y ≠ 0 ∧
      (∀ i, (f i / det_ratio_def D u ^ m) ^ Δ.level / y ^ m ∈ O) ∧ (((∀ i, O.valuation (u i) = 1) ∧ y = 1) ∨
        ∃ x, O.valuation x < 1 ∧ (y = x ^ Δ.level ∨ ∃ j, Δ.delta_minimal_valuation_condition O j x ∧ y = x ^ Δ.weight j))

def delta_structure.local_valuation_bound {Y : presentation_data_descent_data_frobenius_lifting k K} (Δ : delta_structure Y) {F : Type} [Field F] [NumberField F] (z : pointed_stalk_hom K F)
    (w : FinitePlace F) : Prop := ∀ j b l, aeval Y.x (Δ.eqn j l) ≠ 0 →
  (∀ i, Y.x i / Y.x b ∈ z.A ∧ w (z.val (Y.x i / Y.x b)) ≤ 1) →
  (∀ l', aeval Y.x (Δ.eqn j l') / aeval Y.x (Δ.eqn j l) ∈ z.A ∧
    w (z.val (aeval Y.x (Δ.eqn j l') / aeval Y.x (Δ.eqn j l))) ≤ 1) →
  aeval Y.x (Δ.eqn j l) / Y.x b ^ Δ.deg j ∈ z.A → w (z.val (aeval Y.x (Δ.eqn j l) / Y.x b ^ Δ.deg j)) < 1 →
    w (z.val (aeval Y.x (Δ.eqn j l) / Y.x b ^ Δ.deg j)) ^ Δ.weight j *
      (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ Δ.level ≤ 1

def valuation_integrality_condition_schneider_transcendence_height {F : Type} [Field F] (z : pointed_stalk_hom K F) (G : Finset K) : Prop :=
  ∀ a ∈ G, a ∈ z.A ∨ (a⁻¹ ∈ z.A ∧ z.val a⁻¹ = 0)

def main_height_bound_schneider_transcendence_height : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (Y : presentation_data_descent_data_frobenius_lifting k K)
  (Δ : delta_structure Y) (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), Δ.delta_solution_property m τ f →
  ∃ (D : Fin p → Derivation k K K) (r : ℕ) (u : Fin r → Fin p → K) (G G₀ : Finset K) (S : Finset k) (C : ℝ),
    (∀ a i, D a (τ i) = if a = i then 1 else 0) ∧ (∀ β, det_ratio_def D (u β) ≠ 0 ∧ ∀ i, u β i ∈ G₀) ∧
    (∀ a ∈ G₀, a ∈ IntermediateField.adjoin k (Set.range τ ∪ Set.range f)) ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : pointed_stalk_hom K F) (T : Finset F), valuation_integrality_condition_schneider_transcendence_height z G → (∀ a ∈ G₀, a ∈ z.A) →
      (∀ w : FinitePlace F, (∀ c ∈ T, w c ≤ 1) → Δ.local_valuation_bound z w) → ∃ a b, logHeight (fun i => z.val (f i)) ≤
        m * height_sum_diophantine_approximation_framework_2_2 (fun β => z.val (det_ratio_def D (u β))) (fun β i => z.val (u β i)) a b +
          C * (finrank ℚ F + ∑ c ∈ S, logHeight₁ (z.val (algebraMap k K c)) + ∑ c ∈ T, logHeight₁ c)

def algebraic_height_bound : Prop := ∀ (K ι : Type) [Field K] [CharZero K] [Fintype ι] (g : ι → K) (G₀ : Finset K),
  (∀ a ∈ G₀, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range g)) a) → ∃ (h : MvPolynomial ι ℤ) (C : ℝ),
    aeval g h ≠ 0 ∧ ∀ (F : Type) [Field F] [NumberField F] (z : pointed_stalk_hom K F), (∀ i, g i ∈ z.A) → (aeval g h)⁻¹ ∈ z.A →
      ∀ a ∈ insert (aeval g h)⁻¹ (G₀ : Set K), a ∈ z.A →
        logHeight₁ (z.val a) ≤ C * (finrank ℚ F + ∑ i, logHeight₁ (z.val (g i)))

def ackermann_rate_bounds : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (Y : presentation_data_descent_data_frobenius_lifting k K)
  (Δ : delta_structure Y) (p m r : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K) (t : Fin r → k), (⊤ : IntermediateField ℚ k).FG →
  IsTranscendenceBasis ℚ t → Δ.delta_solution_property m τ f → ∃ G G₀ : Finset K, (∀ i, f i / f 0 ∈ G₀) ∧ ∀ d, ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F] (z : pointed_stalk_hom K F) (T : Finset F), finrank ℚ F = d → valuation_integrality_condition_schneider_transcendence_height z G →
      (∀ a ∈ G₀, a ∈ z.A) → (∀ q : ℚ, (q : K) ∈ z.A) → (∀ w : FinitePlace F, (∀ c ∈ T, w c ≤ 1) → Δ.local_valuation_bound z w) →
        ∀ a ∈ G₀, logHeight₁ (z.val a) ≤ C * (1 + Real.log |(discr F : ℝ)| +
          ∑ i, logHeight₁ (z.val (algebraMap k K (t i))) + ∑ c ∈ T, logHeight₁ c)

def valuation_trivial_on_inverse {F E : Type} [Field F] [Field E] (π : pointed_stalk_hom F E) : Prop := ∀ a, a ∈ π.A ∨ (a⁻¹ ∈ π.A ∧ π.val a⁻¹ = 0)

def valuation_extension_from_minpoly : Prop := ∀ (F E : Type) [Field F] [CharZero F] [Field E] [CharZero E] (r : ℕ) (t : Fin r → F)
  (θ : F) (P : Polynomial (MvPolynomial (Fin r) ℚ)) (t₀ : Fin r → ℚ) (lattice_height_bound : E), AlgebraicIndependent ℚ t →
  IntermediateField.adjoin ℚ (insert θ (Set.range t)) = ⊤ → P.Monic → Irreducible P →
  P.eval₂ (aeval t : MvPolynomial (Fin r) ℚ →ₐ[ℚ] F).toRingHom θ = 0 →
  Polynomial.aeval lattice_height_bound (P.map (eval t₀)) = 0 → Polynomial.aeval lattice_height_bound (P.map (eval t₀)).derivative ≠ 0 →
    ∃ π : pointed_stalk_hom F E, valuation_trivial_on_inverse π ∧ θ ∈ π.A ∧ π.val θ = lattice_height_bound ∧ ∀ i, t i ∈ π.A ∧ π.val (t i) = t₀ i

def finite_solution_set_schneider_transcendence_height_2 : Prop := ∀ (r : ℕ) (ι : Type) [Finite ι] (h : MvPolynomial (Fin r) ℚ) (C : ℝ), h ≠ 0 →
  {c : ι → FractionRing (MvPolynomial (Fin r) ℚ) | ∀ (a : ι → MvPolynomial (Fin r) ℚ) (b : MvPolynomial (Fin r) ℚ)
    (t₀ : Fin r → ℤ), (∀ i, c i * algebraMap _ _ b = algebraMap _ _ (a i)) → eval (fun j => (t₀ j : ℚ)) (h * b) ≠ 0 →
      ∀ i, logHeight₁ (eval (fun j => (t₀ j : ℚ)) (a i) / eval (fun j => (t₀ j : ℚ)) b) ≤
        C * (1 + ∑ j, logHeight₁ (t₀ j : ℚ))}.Finite

def finite_height_bounded_set_schneider_transcendence_height : Prop := ∀ (F ι : Type) [Field F] [CharZero F] [Finite ι] (r : ℕ) (t : Fin r → F)
  (C : ℕ → ℝ), (⊤ : IntermediateField ℚ F).FG → IsTranscendenceBasis ℚ t →
  {σ : ι → F | ∀ (E : Type) [Field E] [NumberField E] (π : pointed_stalk_hom F E), valuation_trivial_on_inverse π → (∀ j, t j ∈ π.A) → (∀ i, σ i ∈ π.A) →
    ∀ i, logHeight₁ (π.val (σ i)) ≤
      C (finrank ℚ E) * (1 + Real.log |(discr E : ℝ)| + ∑ j, logHeight₁ (π.val (t j)))}.Finite

def implication_chain_1_schneider_transcendence_height : Prop := ax_schneider_transcendence → char_p_evaluation_identity → algebraic_independence_valuation_bound_schneider_transcendence_height

def implication_chain_2_schneider_transcendence_height : Prop := ax_finite_valuation_cover → ax_nonarchimedean_valuation_subring → algebraic_independence_valuation_bound_schneider_transcendence_height → main_height_bound_schneider_transcendence_height

def derivation_interpolation_setup : Prop := pair_nonvanishing_indexed_family → algebraic_independence_valuation_bound_schneider_transcendence_height → main_height_bound_schneider_transcendence_height → algebraic_height_bound → ackermann_rate_bounds

def implication_chain_4_schneider_transcendence_height : Prop := valuation_extension_from_minpoly → finite_solution_set_schneider_transcendence_height_2 → finite_height_bounded_set_schneider_transcendence_height

def implication_chain_5_schneider_transcendence_height : Prop :=
  ax_nonarchimedean_valuation_subring → ax_homogeneous_polynomial_nonvanishing → algebraic_height_bound → ackermann_rate_bounds → finite_height_bounded_set_schneider_transcendence_height → finite_solution_set_property_schneider_transcendence_height_2

def implication_chain_6_schneider_transcendence_height : Prop := finite_solution_set_property_schneider_transcendence_height_2 → non_degeneracy_implies_property_schneider_transcendence_height_2

def finite_solution_set_implies_homogeneous_polynomial_finiteness_schneider_transcendence_height_2 : Prop := finite_solution_set_property_schneider_transcendence_height_2 → homogeneous_polynomial_finiteness_schneider_transcendence_height_2

theorem main_conjunction_of_three_properties (frames : pair_nonvanishing_indexed_family) (loc : ax_schneider_transcendence) (ev : char_p_evaluation_identity) (finite_cover_valuation_subrings_valuation_lemmas : ax_finite_valuation_cover)
    (place : ax_nonarchimedean_valuation_subring) (point : ax_homogeneous_polynomial_nonvanishing) (alg : algebraic_height_bound) (above : valuation_extension_from_minpoly)
    (rat : finite_solution_set_schneider_transcendence_height_2) (bound : implication_chain_1_schneider_transcendence_height) (rel : implication_chain_2_schneider_transcendence_height) (height : derivation_interpolation_setup)
    (height_bound_from_finite_field : implication_chain_4_schneider_transcendence_height) (image : implication_chain_5_schneider_transcendence_height) (dense : implication_chain_6_schneider_transcendence_height)
    (lang : finite_solution_set_implies_homogeneous_polynomial_finiteness_schneider_transcendence_height_2) : finite_solution_set_property_schneider_transcendence_height_2 ∧ non_degeneracy_implies_property_schneider_transcendence_height_2 ∧ homogeneous_polynomial_finiteness_schneider_transcendence_height_2 :=
  have h := image place point alg (height frames (bound loc ev) (rel finite_cover_valuation_subrings_valuation_lemmas place (bound loc ev)) alg) (height_bound_from_finite_field above rat)
  ⟨h, dense h, lang h⟩

end bounded_height_framework.schneider_transcendence_height
