import Mathlib
import Proofs.ideal_transcendence_geometry
import Proofs.analytic_foundation_beta

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ideal_geometry_conjectures.Z

open abc_analytic_foundation (j_related_by_hecke j_invariant_of_algebraic_tau complex_affine_variety algebraic_closure_Q_in_C)

noncomputable section

abbrev hyp : Filter ℕ := (Filter.hyperfilter ℕ : Filter ℕ)

abbrev germ_abbrev (β : Type) : Type := hyp.Germ β

def germ_ring_hom_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) : germ_abbrev A →+* germ_abbrev B where
  toFun := Filter.Germ.map f
  map_one' := congrArg Filter.Germ.ofFun (funext fun _ => f.map_one)
  map_mul' := fun u v => Filter.Germ.inductionOn₂ u v fun u v =>
    congrArg Filter.Germ.ofFun (funext fun m => f.map_mul (u m) (v m))
  map_zero' := congrArg Filter.Germ.ofFun (funext fun _ => f.map_zero)
  map_add' := fun u v => Filter.Germ.inductionOn₂ u v fun u v =>
    congrArg Filter.Germ.ofFun (funext fun m => f.map_add (u m) (v m))

def complex_germ_coe : ℂ →+* germ_abbrev ℂ := (Filter.Germ.coeRingHom hyp).comp (Pi.constRingHom ℕ ℂ)

def sequence_to_germ_tuple {n : ℕ} (x : ℕ → Fin n → ℂ) : Fin n → germ_abbrev ℂ :=
  fun i => (Filter.Germ.ofFun (fun m => x m i) : germ_abbrev ℂ)

def germ_transcendence_degree_germ_foundation (K0 : IntermediateField ℚ ℂ) (s : Set (germ_abbrev ℂ)) : ℕ∞ :=
  letI : Algebra K0 (germ_abbrev ℂ) := (complex_germ_coe.comp (algebraMap K0 ℂ)).toAlgebra
  ideal_geometry_conjectures.rank_in_subset K0 s

def germ_vanishing_ideal {n : ℕ} (K0 : IntermediateField ℚ ℂ) (x : ℕ → Fin n → ℂ) :
    Set (MvPolynomial (Fin n) K0) :=
  {F | ∀ᶠ m in hyp, MvPolynomial.aeval (x m) F = 0}

def germ_injective_hom_prop : Prop :=
  ∀ (C F : Type) [Field C] [Field F] (f : C →+* F), Function.Injective (germ_ring_hom_map f)

def germ_alg_closed_prop : Prop := ∀ (C : Type) [Field C] [IsAlgClosed C], IsAlgClosed (germ_abbrev C)

def germ_derivation_kernel_prop : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] (D : Derivation C F F),
    (∀ f : F, D f = 0 → ∃ c : C, algebraMap C F c = f) →
      ∀ f : germ_abbrev F, Filter.Germ.map D f = 0 → ∃ c : germ_abbrev C, germ_ring_hom_map (algebraMap C F) c = f

def germ_derivation_lift_prop : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] (D : Derivation C F F),
    letI : Algebra (germ_abbrev C) (germ_abbrev F) := (germ_ring_hom_map (algebraMap C F)).toAlgebra
    ∃ D' : Derivation (germ_abbrev C) (germ_abbrev F) (germ_abbrev F), ∀ f : germ_abbrev F, D' f = Filter.Germ.map D f

def germ_polynomial_eventually_nonzero_prop : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] (σ : Type) [Fintype σ]
    (S : Finset (σ →₀ ℕ)) (c : (σ →₀ ℕ) → ℕ → C) (y : ℕ → σ → F),
    ((∑ s ∈ S, MvPolynomial.monomial s (Filter.Germ.ofFun (c s) : germ_abbrev C)) ≠ 0 ↔
        ∀ᶠ m in hyp, (∑ s ∈ S, MvPolynomial.monomial s (c s m)) ≠ 0) ∧
      (MvPolynomial.eval₂ (germ_ring_hom_map (algebraMap C F))
          (fun i => (Filter.Germ.ofFun (fun m => y m i) : germ_abbrev F))
          (∑ s ∈ S, MvPolynomial.monomial s (Filter.Germ.ofFun (c s) : germ_abbrev C)) = 0 ↔
        ∀ᶠ m in hyp,
          MvPolynomial.eval₂ (algebraMap C F) (y m) (∑ s ∈ S, MvPolynomial.monomial s (c s m)) = 0)

def finite_type_eventually_constant_prop : Prop := ∀ (β : Type) [Finite β] (f : ℕ → β), ∃ b : β, ∀ᶠ m in hyp, f m = b

abbrev unit_interval : Type := Set.Ioo (0 : ℝ) 1

def analytic_functions_on_unit_interval : Set (unit_interval → ℂ) :=
  {f | ∃ F : ℝ → ℂ, AnalyticOnNhd ℝ F (Set.Ioo 0 1) ∧ ∀ t : unit_interval, f t = F t}

def matrix_entrywise_analytic_complex_structure_analytic_matrices : Subalgebra ℂ (unit_interval → ℂ) where
  carrier := analytic_functions_on_unit_interval
  mul_mem' := by
    rintro f g ⟨F, hF, hf⟩ ⟨G, hG, hg⟩
    exact ⟨fun t => F t * G t, hF.mul hG, fun t => by simp only [Pi.mul_apply, hf, hg]⟩
  add_mem' := by
    rintro f g ⟨F, hF, hf⟩ ⟨G, hG, hg⟩
    exact ⟨fun t => F t + G t, hF.add hG, fun t => by simp only [Pi.add_apply, hf, hg]⟩
  algebraMap_mem' := fun c => ⟨fun _ => c, analyticOnNhd_const, fun _ => rfl⟩

def extend_by_zero_germ_foundation (f : unit_interval → ℂ) : ℝ → ℂ := fun t => if h : t ∈ Set.Ioo (0 : ℝ) 1 then f ⟨t, h⟩ else 0

def dot_product_eval (f : unit_interval → ℂ) : unit_interval → ℂ := fun t => deriv (extend_by_zero_germ_foundation f) t

def is_integral_domain_germ_foundation : Prop := IsDomain matrix_entrywise_analytic_complex_structure_analytic_matrices

def zero_sets_countable : Prop := ∀ f ∈ matrix_entrywise_analytic_complex_structure_analytic_matrices, f ≠ 0 → {t : unit_interval | f t = 0}.Countable

def derivation_closure_property_germ_foundation : Prop :=
  ∀ [IsDomain matrix_entrywise_analytic_complex_structure_analytic_matrices], ∃ D : Derivation ℂ (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices),
    (∀ f : matrix_entrywise_analytic_complex_structure_analytic_matrices, ∃ g : matrix_entrywise_analytic_complex_structure_analytic_matrices, (g : unit_interval → ℂ) = dot_product_eval f ∧
      D (algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) f) = algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) g) ∧
    ∀ u : FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices, D u = 0 → ∃ c : ℂ, algebraMap ℂ (FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices) c = u

def nonconstant_implies_transcendental : Prop := ∀ f : matrix_entrywise_analytic_complex_structure_analytic_matrices, (∃ s t : unit_interval, (f : unit_interval → ℂ) s ≠ (f : unit_interval → ℂ) t) → Transcendental ℂ f

def slice_height_bound : Prop :=
  ∀ τ : UpperHalfPlane,
    Derivative.normalizedDerivOfComplex EisensteinSeries.E2 τ =
        (EisensteinSeries.E2 τ ^ 2 - ModularForm.E₄ τ) / 12 ∧
      Derivative.normalizedDerivOfComplex (⇑ModularForm.E₄) τ =
        (EisensteinSeries.E2 τ * ModularForm.E₄ τ - ModularForm.E₆ τ) / 3 ∧
      Derivative.normalizedDerivOfComplex (⇑ModularForm.E₆) τ =
        (EisensteinSeries.E2 τ * ModularForm.E₆ τ - ModularForm.E₄ τ ^ 2) / 2

def asymptotic_height_bound : Prop :=
  ∀ z : unit_interval → ℂ, z ∈ matrix_entrywise_analytic_complex_structure_analytic_matrices → ∀ hz : ∀ s, 0 < (z s).im,
    (fun s => 2 * Real.pi * Complex.I * z s / 12) ∈ matrix_entrywise_analytic_complex_structure_analytic_matrices ∧
      (fun s => EisensteinSeries.E2 ⟨z s, hz s⟩) ∈ matrix_entrywise_analytic_complex_structure_analytic_matrices ∧
      (fun s => ModularForm.E₄ ⟨z s, hz s⟩) ∈ matrix_entrywise_analytic_complex_structure_analytic_matrices ∧
      (fun s => ModularForm.E₆ ⟨z s, hz s⟩) ∈ matrix_entrywise_analytic_complex_structure_analytic_matrices ∧
      (∀ s : unit_interval,
        let t : unit_interval → ℂ := fun s => 2 * Real.pi * Complex.I * z s / 12
        let P : unit_interval → ℂ := fun s => EisensteinSeries.E2 ⟨z s, hz s⟩
        let Q : unit_interval → ℂ := fun s => ModularForm.E₄ ⟨z s, hz s⟩
        let R : unit_interval → ℂ := fun s => ModularForm.E₆ ⟨z s, hz s⟩
        dot_product_eval P s = dot_product_eval t s * (P s ^ 2 - Q s) ∧ dot_product_eval Q s = dot_product_eval t s * (4 * (P s * Q s - R s)) ∧
          dot_product_eval R s = dot_product_eval t s * (6 * (P s * R s - Q s ^ 2)) ∧ Q s ^ 3 ≠ R s ^ 2 ∧
            ideal_geometry_conjectures.append_five Q R s = ideal_geometry_conjectures.upper_half_part (z s)) ∧
      ((∃ s s' : unit_interval, z s ≠ z s') → ∃ s s' : unit_interval, ideal_geometry_conjectures.upper_half_part (z s) ≠ ideal_geometry_conjectures.upper_half_part (z s'))

def analytic_diophantine_approximation : Prop :=
  ∀ z w : unit_interval → ℂ, z ∈ matrix_entrywise_analytic_complex_structure_analytic_matrices → w ∈ matrix_entrywise_analytic_complex_structure_analytic_matrices → (∀ s, 0 < (z s).im) → (∀ s, 0 < (w s).im) →
    (∃ s s' : unit_interval, z s ≠ z s') → (∃ s s' : unit_interval, w s ≠ w s') →
    ∀ H G : MvPolynomial (Fin 2) ℂ, H ≠ 0 → G ≠ 0 →
      (∀ s, MvPolynomial.eval ![z s, w s] H = 0) →
      (∀ s, MvPolynomial.eval ![ideal_geometry_conjectures.upper_half_part (z s), ideal_geometry_conjectures.upper_half_part (w s)] G = 0) →
        ∃ N : ℕ, N ≤ G.degreeOf 1 ∧ ∀ s, j_related_by_hecke N (ideal_geometry_conjectures.upper_half_part (z s)) (ideal_geometry_conjectures.upper_half_part (w s))

def iterated_tower_bounds : Prop :=
  ∀ (kappa_injective : Type) [Field kappa_injective] [Algebra kappa_injective ℂ] (n : ℕ) (x0 : Fin n → ℂ) (I : Finset (Fin n)),
    I.Nonempty → AlgebraicIndependent kappa_injective (fun i : I => x0 i) →
      (∀ i, IsAlgebraic (IntermediateField.adjoin kappa_injective (x0 '' (I : Set (Fin n)))) (x0 i)) →
        ∃ z : Fin n → unit_interval → ℂ, (∀ i, z i ∈ matrix_entrywise_analytic_complex_structure_analytic_matrices) ∧ (∀ i s, 0 < (z i s).im) ∧
          (∀ F : MvPolynomial (Fin n) kappa_injective,
            (∀ s, MvPolynomial.aeval (fun i => ideal_geometry_conjectures.upper_half_part (z i s)) F = 0) ↔ MvPolynomial.aeval x0 F = 0) ∧
          (∀ i ∈ I, ∃ s s' : unit_interval, z i s ≠ z i s') ∧
          ∀ i ∈ I, ∀ i' ∈ I, ∃ c : ℂ, ∀ s, z i s - z i' s = c

def countable_field_transcendence_bound : Prop :=
  ∀ K : IntermediateField ℚ ℂ, Countable K → ∀ r : ℕ, ∃ t : Fin r → ℂ, AlgebraicIndependent K t

def lie_element_determined_by_data : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) (L : Type) [Field L] [Algebra K L] (r : ℕ) (b : Fin r → L),
    AlgebraicIndependent K b → Algebra.IsAlgebraic (IntermediateField.adjoin K (Set.range b)) L →
      ∀ t : Fin r → ℂ, AlgebraicIndependent K t → ∃ ι : L →ₐ[K] ℂ, ∀ i, ι (b i) = t i

def poly_consequence : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) (L : IntermediateField K ℂ), Countable L →
    ∀ ι : L →ₐ[K] ℂ, ∃ σ σ' : ℂ →+* ℂ, (∀ y : L, σ (y : ℂ) = ι y) ∧ ∀ y : L, σ' (ι y) = (y : ℂ)

def ring_endomorphism_preserves_relations : Prop :=
  ∀ σ : ℂ →+* ℂ, (∀ (N : ℕ) (x y : ℂ), j_related_by_hecke N (σ x) (σ y) ↔ j_related_by_hecke N x y) ∧
    ∀ x : ℂ, j_invariant_of_algebraic_tau (σ x) ↔ j_invariant_of_algebraic_tau x

def tuple_relation_property_singleton {n : ℕ} (x : Fin n → ℂ) (r : ℕ) : Prop := ideal_geometry_conjectures.bounded_coordinate_growth {x} r

def asymptotic_independence_condition {n : ℕ} (K0 : IntermediateField ℚ ℂ) (x : ℕ → Fin n → ℂ) (r w : ℕ) : Prop :=
  (∀ᶠ m in hyp, tuple_relation_property_singleton (x m) r ∧ (w : ℕ∞) ≤ ideal_geometry_conjectures.rank_in_subset K0 (Set.range (x m))) ∧
    ∀ (N : ℕ) (i k : Fin n), (i ≠ k ∨ 2 ≤ N) → ∀ᶠ m in hyp, ¬ j_related_by_hecke N (x m i) (x m k)

def endomorphism_invariance_of_asymptotic_condition : Prop :=
  ∀ (n : ℕ) (K0 : IntermediateField ℚ ℂ) (x : ℕ → Fin n → ℂ) (r w : ℕ) (σ : ℕ → ℂ →ₐ[K0] ℂ),
    (asymptotic_independence_condition K0 x r w → asymptotic_independence_condition K0 (fun m i => σ m (x m i)) r w) ∧
      germ_vanishing_ideal K0 (fun m i => σ m (x m i)) = germ_vanishing_ideal K0 x

def diophantine_approximation_and_covering : Prop :=
  ∃ C : ℝ, ∀ (g : Matrix (Fin 2) (Fin 2) ℝ) (z w : ℂ), (∀ r s : Fin 2, ∃ m : ℤ, g r s = m) →
    0 < g.det → |z.re| ≤ 1 / 2 → Real.sqrt 3 / 2 ≤ z.im → |w.re| ≤ 1 / 2 → Real.sqrt 3 / 2 ≤ w.im →
      ((g 0 0 : ℝ) : ℂ) * z + ((g 0 1 : ℝ) : ℂ) = w * (((g 1 0 : ℝ) : ℂ) * z + ((g 1 1 : ℝ) : ℂ)) →
        ∀ r s : Fin 2, |g r s| ≤ C * g.det ^ 2

def prime_ideal_specialization_existence : Prop :=
  ∀ (n : ℕ) (q : Ideal (MvPolynomial (Fin n) ℂ)), q.IsPrime → ∀ K0 : IntermediateField ℚ ℂ,
    Countable K0 → ∃ x ∈ complex_affine_variety q, (ideal_geometry_conjectures.ideal_transcendence_degree q : ℕ∞) ≤ ideal_geometry_conjectures.rank_in_subset K0 (Set.range x) ∧
      ∀ F : MvPolynomial (Fin n) algebraic_closure_Q_in_C, MvPolynomial.aeval x F = 0 →
        MvPolynomial.map (algebraMap algebraic_closure_Q_in_C ℂ) F ∈ q

def bounded_growth_height_transcendence : Prop :=
  ∀ (n : ℕ) (q : Ideal (MvPolynomial (Fin n) ℂ)), q.IsPrime → ∀ x ∈ complex_affine_variety q,
    (∀ F : MvPolynomial (Fin n) algebraic_closure_Q_in_C, MvPolynomial.aeval x F = 0 →
      MvPolynomial.map (algebraMap algebraic_closure_Q_in_C ℂ) F ∈ q) →
      (∀ (N : ℕ) (i k : Fin n), j_related_by_hecke N (x i) (x k) → ∀ y ∈ complex_affine_variety q, j_related_by_hecke N (y i) (y k)) ∧
        ∀ r : ℕ, ideal_geometry_conjectures.bounded_coordinate_growth (complex_affine_variety q) r ↔ tuple_relation_property_singleton x r

def polynomial_nor_bound : Prop :=
  ∀ (N : ℕ) (x y : ℂ), j_related_by_hecke N x y → IsAlgebraic (IntermediateField.adjoin algebraic_closure_Q_in_C {x}) y

def is_gamma_transform_of {n : ℕ} (quadratic_form_bound_span : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (main_structure_valuation_subgroup_factorization : Finset (Fin n))
    (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ) : Prop :=
  (∀ (i : Fin n) (r s : Fin 2), ContinuousOn (fun t => g t i r s) (Set.Icc 0 1) ∧
    AnalyticOnNhd ℝ (fun t => g t i r s) (Set.Ioo 0 1)) ∧
  (∀ i : Fin n, ContinuousOn (fun t => z t i) (Set.Icc 0 1) ∧
    AnalyticOnNhd ℝ (fun t => z t i) (Set.Ioo 0 1)) ∧
  (∃ t ∈ Set.Icc (0 : ℝ) 1, z t ≠ z 0) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) 1, ideal_geometry_conjectures.componentwise_lift (z t) ∈ ideal_geometry_conjectures.variety_of_polynomial_system quadratic_form_bound_span ∧ ∀ i : Fin n,
    0 < (z t i).im ∧ (g t i).det ≠ 0 ∧
      g t i 0 0 * z t (a i) + g t i 0 1 = z t i * (g t i 1 0 * z t (a i) + g t i 1 1) ∧
      (i ∈ main_structure_valuation_subgroup_factorization → g t i 1 0 ≠ 0)) ∧
  ∀ (i i' : Fin n) (r s r' s' : Fin 2), ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, MvPolynomial.eval ![g t i r s, g t i' r' s'] H = 0

def counting_to_analytic_path : Prop :=
  ∀ (n : ℕ) (quadratic_form_bound_span : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (main_structure_valuation_subgroup_factorization : Finset (Fin n)),
    (∀ i, a (a i) = a i) → (∀ i, a i ∈ main_structure_valuation_subgroup_factorization → i ∈ main_structure_valuation_subgroup_factorization) → ∀ ε : ℝ, 0 < ε →
    ∃ c : ℝ, ∀ T : ℝ, 1 ≤ T → ∀ (N : Fin n → ℕ) (pure_shimura_bounds_composite_structure : Finset (Fin n → ℂ)),
      (∀ z ∈ pure_shimura_bounds_composite_structure, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ,
        (∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ T) ∧
          (∀ i, (g i).det = N i) ∧ ideal_geometry_conjectures.morse_condition quadratic_form_bound_span a main_structure_valuation_subgroup_factorization g z) →
      c * T ^ ε < (pure_shimura_bounds_composite_structure.card : ℝ) →
        ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
          is_gamma_transform_of quadratic_form_bound_span a main_structure_valuation_subgroup_factorization g z ∧ z 0 ∈ pure_shimura_bounds_composite_structure

def hypothesis_implies_path_existence : Prop := ideal_geometry_conjectures.main_counting_conjecture → counting_to_analytic_path

def main_theorem_statement_general (n : ℕ) : Prop :=
  ∀ K0 : IntermediateField ℚ ℂ, K0.FG → ∀ (x : ℕ → Fin n → ℂ) (r w : ℕ), asymptotic_independence_condition K0 x r w →
    (n : ℕ∞) + w ≤ r + germ_transcendence_degree_germ_foundation K0 (Set.range (sequence_to_germ_tuple x))

def transcendence_degree_bound_w0 (n : ℕ) : Prop :=
  ∀ K0 : IntermediateField ℚ ℂ, K0.FG → ∀ (x : ℕ → Fin n → ℂ) (r : ℕ), asymptotic_independence_condition K0 x r 0 →
    (∀ᶠ m in hyp, ∀ i, IsAlgebraic K0 (x m i)) → (n : ℕ∞) ≤ r + germ_transcendence_degree_germ_foundation K0 (Set.range (sequence_to_germ_tuple x))

def reduction_and_galois_descent : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → elliptic_torsion_conjecture.height_bound_property_elliptic_torsion_conjecture A B → counting_to_analytic_path → ∀ n : ℕ, main_theorem_statement_general n

def CoefficientData {n : ℕ} (T main_structure_valuation_subgroup_factorization : Finset (Fin n)) (a : Fin n → Fin n) (y : Fin n → ℂ) : Prop :=
  (∀ i, i ∈ main_structure_valuation_subgroup_factorization ↔ j_invariant_of_algebraic_tau (y i)) ∧ (∀ i ∈ main_structure_valuation_subgroup_factorization, a i = i) ∧ (∀ i ∈ T, a i = i) ∧
    ∀ i, i ∉ main_structure_valuation_subgroup_factorization → a i ∈ T ∧ a i ∉ main_structure_valuation_subgroup_factorization ∧ ∃ N : ℕ, j_related_by_hecke N (y (a i)) (y i)

open Classical in
def extend_polynomials_to_complex {n : ℕ} {K0 : IntermediateField ℚ ℂ} (quadratic_form_bound_span : Finset (MvPolynomial (Fin n) K0)) :
    Finset (MvPolynomial (Fin n) ℂ) :=
  quadratic_form_bound_span.image (MvPolynomial.map (algebraMap K0 ℂ))

def adjoin_range_T : Prop := ∀ n : ℕ, transcendence_degree_bound_w0 n → main_theorem_statement_general n

def subharmonic_constancy : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → elliptic_torsion_conjecture.height_bound_property_elliptic_torsion_conjecture A B → counting_to_analytic_path →
    ∀ (n : ℕ) (K0 : IntermediateField ℚ ℂ), K0.FG → ∀ (x : ℕ → Fin n → ℂ) (r : ℕ), r < n →
      asymptotic_independence_condition K0 x r 0 → (∀ᶠ m in hyp, ∀ i, IsAlgebraic K0 (x m i)) →
        ∃ (x' : ℕ → Fin n → ℂ) (T main_structure_valuation_subgroup_factorization : Finset (Fin n)) (a : Fin n → Fin n)
          (quadratic_form_bound_span : Finset (MvPolynomial (Fin n) K0)),
          (∀ m, ∃ σ : ℂ →ₐ[K0] ℂ, x' m = fun i => σ (x m i)) ∧ asymptotic_independence_condition K0 x' r 0 ∧
          germ_transcendence_degree_germ_foundation K0 (Set.range (sequence_to_germ_tuple x')) = germ_transcendence_degree_germ_foundation K0 (Set.range (sequence_to_germ_tuple x)) ∧ T.card ≤ r ∧
          (∀ F, F ∈ germ_vanishing_ideal K0 x' ↔ F ∈ Ideal.span (quadratic_form_bound_span : Set (MvPolynomial (Fin n) K0))) ∧
          ∀ᶠ m in hyp, CoefficientData T main_structure_valuation_subgroup_factorization a (x' m) ∧
            ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
              is_gamma_transform_of (extend_polynomials_to_complex quadratic_form_bound_span) a main_structure_valuation_subgroup_factorization g z ∧ ideal_geometry_conjectures.componentwise_lift (z 0) = x' m

def diophantine_bound_condition (c κ : ℝ) : Prop :=
  1 ≤ κ ∧ 1 ≤ c ∧ ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F →
    (∀ (x y : ℂ) (N : ℕ), x ∈ F → y ∈ F → ¬ j_invariant_of_algebraic_tau x → j_related_by_hecke N x y →
        (N : ℝ) ≤ c * (Module.finrank ℚ F : ℝ) ^ κ) ∧
      ∀ x : ℂ, x ∈ F → j_invariant_of_algebraic_tau x →
        ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ c * (Module.finrank ℚ F : ℝ) ^ κ ∧ j_related_by_hecke N x x

def main_conclusion_with_diophantine : Prop :=
  ∀ c κ : ℝ, diophantine_bound_condition c κ → counting_to_analytic_path →
    ∀ (n : ℕ) (K0 : IntermediateField ℚ ℂ), K0.FG → ∀ (x : ℕ → Fin n → ℂ) (r : ℕ), r < n →
      asymptotic_independence_condition K0 x r 0 → (∀ᶠ m in hyp, ∀ i, IsAlgebraic K0 (x m i)) →
        ∃ (x' : ℕ → Fin n → ℂ) (T main_structure_valuation_subgroup_factorization : Finset (Fin n)) (a : Fin n → Fin n)
          (quadratic_form_bound_span : Finset (MvPolynomial (Fin n) K0)),
          (∀ m, ∃ σ : ℂ →ₐ[K0] ℂ, x' m = fun i => σ (x m i)) ∧ asymptotic_independence_condition K0 x' r 0 ∧
          germ_transcendence_degree_germ_foundation K0 (Set.range (sequence_to_germ_tuple x')) = germ_transcendence_degree_germ_foundation K0 (Set.range (sequence_to_germ_tuple x)) ∧ T.card ≤ r ∧
          (∀ F, F ∈ germ_vanishing_ideal K0 x' ↔ F ∈ Ideal.span (quadratic_form_bound_span : Set (MvPolynomial (Fin n) K0))) ∧
          ∀ᶠ m in hyp, CoefficientData T main_structure_valuation_subgroup_factorization a (x' m) ∧
            ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
              is_gamma_transform_of (extend_polynomials_to_complex quadratic_form_bound_span) a main_structure_valuation_subgroup_factorization g z ∧ ideal_geometry_conjectures.componentwise_lift (z 0) = x' m

def diophantine_implies_degree_reduction : Prop := abc_analytic_foundation.shifted_family → main_conclusion_with_diophantine → subharmonic_constancy

theorem diophantine_implies_degree_reduction_base_case : diophantine_implies_degree_reduction := by
  intro effective_transfer_hyp sub_ideal A B hA hU h_meromorphic_entries
  obtain ⟨κ, hκ, h_kappa⟩ := effective_transfer_hyp B
  obtain ⟨c, hc, h_node_preimage⟩ := h_kappa A hA hU
  exact sub_ideal c κ ⟨hκ, hc, h_node_preimage⟩ h_meromorphic_entries

def adjoin_algebraic_closure_with_constants {n : ℕ} (K0 : IntermediateField ℚ ℂ) (witt_index_inl : Fin n → ℂ) (J : Finset (Fin n)) :
    IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ (((algebraicClosure ℚ ℂ : IntermediateField ℚ ℂ) : Set ℂ) ∪
    (K0 : Set ℂ) ∪ witt_index_inl '' (J : Set (Fin n)))

open Classical in
def key_existence_condition {n : ℕ} (K0 : IntermediateField ℚ ℂ) (T main_structure_valuation_subgroup_factorization : Finset (Fin n)) (a : Fin n → Fin n)
    (quadratic_form_bound_span : Finset (MvPolynomial (Fin n) ℂ)) (z : ℝ → Fin n → ℂ) (witt_index_inl : Fin n → ℂ) : Prop :=
  ∃ (J T1 I : Finset (Fin n)) (x0 : Fin n → ℂ),
    (∀ i, i ∈ J ↔ ∀ t ∈ Set.Icc (0 : ℝ) 1, z t i = z 0 i) ∧ J ≠ Finset.univ ∧ Disjoint T1 J ∧
    (∀ i, i ∉ J → ∃ k ∈ T1, ∃ N : ℕ,
      (∀ t ∈ Set.Icc (0 : ℝ) 1, j_related_by_hecke N (ideal_geometry_conjectures.upper_half_part (z t i)) (ideal_geometry_conjectures.upper_half_part (z t k))) ∧ j_related_by_hecke N (x0 i) (x0 k)) ∧
    (∀ i ∈ T1, ∀ k ∈ T1, i ≠ k → ∀ N : ℕ,
      ¬ ∀ t ∈ Set.Icc (0 : ℝ) 1, j_related_by_hecke N (ideal_geometry_conjectures.upper_half_part (z t i)) (ideal_geometry_conjectures.upper_half_part (z t k))) ∧
    I ⊆ T1 ∧ I.Nonempty ∧ T1.card + ((J \ main_structure_valuation_subgroup_factorization).image a).card ≤ I.card + T.card ∧
    x0 ∈ ideal_geometry_conjectures.variety_of_polynomial_system quadratic_form_bound_span ∧ (∀ i ∈ J, x0 i = witt_index_inl i) ∧
    AlgebraicIndependent (adjoin_algebraic_closure_with_constants K0 witt_index_inl J) (fun i : I => x0 i) ∧
    (∀ i, IsAlgebraic (IntermediateField.adjoin (adjoin_algebraic_closure_with_constants K0 witt_index_inl J) (x0 '' (I : Set (Fin n)))) (x0 i)) ∧
    ∀ F : MvPolynomial (Fin n) (adjoin_algebraic_closure_with_constants K0 witt_index_inl J), MvPolynomial.aeval x0 F = 0 → MvPolynomial.aeval witt_index_inl F = 0

def base_case_prop : Prop :=
  ideal_geometry_conjectures.derivation_algebraic_independence_bound → ∀ (n : ℕ) (K0 : IntermediateField ℚ ℂ), K0.FG →
    ∀ (T main_structure_valuation_subgroup_factorization : Finset (Fin n)) (a : Fin n → Fin n) (quadratic_form_bound_span : Finset (MvPolynomial (Fin n) ℂ))
      (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ) (witt_index_inl : Fin n → ℂ),
      CoefficientData T main_structure_valuation_subgroup_factorization a witt_index_inl → is_gamma_transform_of quadratic_form_bound_span a main_structure_valuation_subgroup_factorization g z → ideal_geometry_conjectures.componentwise_lift (z 0) = witt_index_inl → key_existence_condition K0 T main_structure_valuation_subgroup_factorization a quadratic_form_bound_span z witt_index_inl

def residue_ring_homomorphism : Prop :=
  ideal_geometry_conjectures.derivation_algebraic_independence_bound → ∀ n : ℕ, (∀ n' < n, main_theorem_statement_general n') →
    ∀ (K0 : IntermediateField ℚ ℂ), K0.FG → ∀ (x : ℕ → Fin n → ℂ) (r : ℕ), asymptotic_independence_condition K0 x r 0 →
      ∀ (T main_structure_valuation_subgroup_factorization : Finset (Fin n)) (a : Fin n → Fin n) (quadratic_form_bound_span : Finset (MvPolynomial (Fin n) K0)),
        T.card ≤ r → (∀ F, F ∈ germ_vanishing_ideal K0 x ↔ F ∈ Ideal.span (quadratic_form_bound_span : Set (MvPolynomial (Fin n) K0))) →
        (∀ᶠ m in hyp, CoefficientData T main_structure_valuation_subgroup_factorization a (x m) ∧
          ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
            is_gamma_transform_of (extend_polynomials_to_complex quadratic_form_bound_span) a main_structure_valuation_subgroup_factorization g z ∧ ideal_geometry_conjectures.componentwise_lift (z 0) = x m ∧ key_existence_condition K0 T main_structure_valuation_subgroup_factorization a (extend_polynomials_to_complex quadratic_form_bound_span) z (x m)) →
          (n : ℕ∞) ≤ r + germ_transcendence_degree_germ_foundation K0 (Set.range (sequence_to_germ_tuple x))

def combined_hypotheses_germ_foundation : Prop := ideal_geometry_conjectures.derivation_algebraic_independence_bound → adjoin_range_T → subharmonic_constancy → base_case_prop → residue_ring_homomorphism → reduction_and_galois_descent

def coordinate_constancy_or_boundedness {n : ℕ} (Y : Set (Fin n → ℂ)) (T : Finset (Fin n)) : Prop :=
  ∀ i : Fin n, (∃ c : ℂ, j_invariant_of_algebraic_tau c ∧ ∀ x ∈ Y, x i = c) ∨ ∃ a ∈ T, ∃ N : ℕ, ∀ x ∈ Y, j_related_by_hecke N (x a) (x i)

def minimal_coordinate_set {n : ℕ} (p : Ideal (MvPolynomial (Fin n) ℂ)) (T' : Finset (Fin n)) : Prop :=
  coordinate_constancy_or_boundedness (complex_affine_variety p) T' ∧ T'.card = sInf {r : ℕ | ideal_geometry_conjectures.bounded_coordinate_growth (complex_affine_variety p) r}

def prime_ideal_coordinate_separation : Prop :=
  ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), p.IsPrime → ∀ T' : Finset (Fin n), minimal_coordinate_set p T' →
    (∀ i ∈ T', ∀ k ∈ T', ∀ N : ℕ, ¬ ∀ y ∈ complex_affine_variety p, abc_analytic_foundation.projection_pair_data N y i k) ∧
      ∃ X : ℕ, ∀ q : Ideal (MvPolynomial (Fin n) ℂ), q.IsPrime → p ≤ q → ideal_geometry_conjectures.codimension_irreducible_component_dimension_3 q < ideal_geometry_conjectures.codimension_irreducible_component_dimension_3 p →
        ∃ i ∈ T', ∃ k ∈ T', ∃ N : ℕ, N ≤ X ∧ ∀ y ∈ complex_affine_variety q, abc_analytic_foundation.projection_pair_data N y i k

def is_special_vector_id : Prop := (∀ n : ℕ, main_theorem_statement_general n) → prime_ideal_coordinate_separation

def finite_coarsening_of_prime_chain : Prop :=
  ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), p.IsPrime → ∀ e : ℤ,
    ∃ Qs : Finset (Ideal (MvPolynomial (Fin n) ℂ)),
      (∀ q ∈ Qs, q.IsPrime ∧ p ≤ q ∧ ideal_geometry_conjectures.codimension_irreducible_component_dimension_3 q < e) ∧
        ∀ q : Ideal (MvPolynomial (Fin n) ℂ), q.IsPrime → p ≤ q → ideal_geometry_conjectures.codimension_irreducible_component_dimension_3 q < e →
          ∃ q' ∈ Qs, q' ≤ q

def minimal_primes_above_finite : Prop :=
  ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), p.IsPrime →
    {q : Ideal (MvPolynomial (Fin n) ℂ) | q.IsPrime ∧ p ≤ q ∧
      ∀ q' : Ideal (MvPolynomial (Fin n) ℂ), q'.IsPrime → p ≤ q' → q' < q →
        ideal_geometry_conjectures.codimension_irreducible_component_dimension_3 q < ideal_geometry_conjectures.codimension_irreducible_component_dimension_3 q'}.Finite

def linear_map_algebraic_identities : Prop := prime_ideal_coordinate_separation → finite_coarsening_of_prime_chain

def operator_trace_invariance : Prop := finite_coarsening_of_prime_chain → minimal_primes_above_finite

def hypothesis_to_conclusion : Prop := ideal_geometry_conjectures.s_cofinal_finite_cover → ideal_geometry_conjectures.prime_ideal_covering_property

def full_chain_of_implications_germ_foundation : Prop :=
  ideal_geometry_conjectures.main_counting_conjecture → ideal_geometry_conjectures.derivation_algebraic_independence_bound → hypothesis_implies_path_existence → adjoin_range_T → subharmonic_constancy → base_case_prop → residue_ring_homomorphism → is_special_vector_id → linear_map_algebraic_identities → ideal_geometry_conjectures.s_cofinal_finite_cover

def conjunction_of_hypotheses_a_germ_foundation : Prop :=
  ideal_geometry_conjectures.main_counting_conjecture → ideal_geometry_conjectures.derivation_algebraic_independence_bound → hypothesis_implies_path_existence → adjoin_range_T → subharmonic_constancy → base_case_prop → residue_ring_homomorphism → is_special_vector_id → linear_map_algebraic_identities → operator_trace_invariance → ideal_geometry_conjectures.minimal_prime_finite

def conjunction_of_hypotheses_b_germ_foundation : Prop :=
  ideal_geometry_conjectures.main_counting_conjecture → ideal_geometry_conjectures.derivation_algebraic_independence_bound → hypothesis_implies_path_existence → adjoin_range_T → subharmonic_constancy → base_case_prop → residue_ring_homomorphism → is_special_vector_id → linear_map_algebraic_identities → hypothesis_to_conclusion → ideal_geometry_conjectures.prime_ideal_covering_property

theorem iff_forall_real_nat_bound_a : ideal_geometry_conjectures.s_cofinal_finite_cover ↔ ∀ (A : ℝ) (B : ℕ), 1 ≤ A → elliptic_torsion_conjecture.height_bound_property_elliptic_torsion_conjecture A B → finite_coarsening_of_prime_chain := Iff.rfl

theorem iff_forall_real_nat_bound_b : ideal_geometry_conjectures.minimal_prime_finite ↔ ∀ (A : ℝ) (B : ℕ), 1 ≤ A → elliptic_torsion_conjecture.height_bound_property_elliptic_torsion_conjecture A B → minimal_primes_above_finite := Iff.rfl

theorem germ_injective_hom_prop_holds : germ_injective_hom_prop := fun _ _ _ _ f => (germ_ring_hom_map f).injective

theorem product_over_finite_type_satisfies_property_instance {n : ℕ} (y : Fin n → ℂ) (hy : ∀ i, j_invariant_of_algebraic_tau (y i)) :
    CoefficientData ∅ Finset.univ id y :=
  ⟨fun i => ⟨fun _ => hy i, fun _ => Finset.mem_univ i⟩, fun _ _ => rfl,
    fun i hi => absurd hi (Finset.notMem_empty i), fun i hi => absurd (Finset.mem_univ i) hi⟩

end

end ideal_geometry_conjectures.Z
