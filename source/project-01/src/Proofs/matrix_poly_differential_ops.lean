import Proofs.ideal_saturation_main_2
import Proofs.derivation_quadratic_form
import Proofs.bounded_integral_coefficients
import Proofs.matrix_gramian_commutator

noncomputable section

open MvPolynomial NumberField Topology derivation_frame_existence
open Filter hiding map

namespace ideal_saturation_main_theorems

abbrev tree_node_tree_pullback_submodule (s N : ℕ) : Type := Fin (s + 1) × Fin N

abbrev approximate_eigen_valuation (s N : ℕ) (A : Type) [CommRing A] : Type := MvPolynomial (tree_node_tree_pullback_submodule s N) A

abbrev index_data_structure (s N d : ℕ) : Type := ↥(Finset.finsuppAntidiag (Finset.univ : Finset (Fin s × Fin N)) (s * d))

def column_degree_d_exponent_finset (s N d : ℕ) : Finset (tree_node_tree_pullback_submodule s N →₀ ℕ) :=
  (Finset.finsuppAntidiag Finset.univ ((s + 1) * d)).filter fun α => ∀ l, ∑ i, α (l, i) = d

section Defs
variable {s N p : ℕ} {A : Type} [CommRing A]

def matrix_substitution_polynomial (g : Matrix (Fin N) (Fin N) A) (F : approximate_eigen_valuation s N A) : approximate_eigen_valuation s N A := aeval (fun q => ∑ j, C (g q.2 j) * X (q.1, j)) F

def matrix_differential_operator_ideal_saturation_main_theorems (Y : Matrix (Fin N) (Fin N) A) (F : approximate_eigen_valuation s N A) : approximate_eigen_valuation s N A :=
  ∑ l, ∑ i, ∑ j, C (Y i j) * (X (l, j) * pderiv (l, i) F)

def derivation_coefficient_map_ideal_saturation_main_theorems {k : Type} [CommRing k] [Algebra k A] (D : Derivation k A A) (F : approximate_eigen_valuation s N A) : approximate_eigen_valuation s N A :=
  ∑ α ∈ F.support, monomial α (D (F.coeff α))

def coefficient_extraction_ring_hom (F : approximate_eigen_valuation s N A) : MvPolynomial (tree_node_tree_pullback_submodule s N →₀ ℕ) ℤ →+* A := eval₂Hom (Int.castRingHom A) fun α => F.coeff α

def jacobian_coefficient_matrix (I : Fin N × Fin N → tree_node_tree_pullback_submodule s N →₀ ℕ) (F : approximate_eigen_valuation s N A) : Matrix (Fin N × Fin N) (Fin N × Fin N) A :=
  Matrix.of fun q r => (∑ l, X (l, r.2) * pderiv (l, r.1) F).coeff (I q)

def support_bounded_by_degree_ideal_saturation_main_theorems (d : ℕ) (F : approximate_eigen_valuation s N A) : Prop := F.support ⊆ column_degree_d_exponent_finset s N d

def logHeight_sum_bound (d : ℕ) (F : approximate_eigen_valuation s N A) : index_data_structure s N d → exponential_map_posdef N A := fun β =>
  (eval₂ (C.comp C) (fun q : tree_node_tree_pullback_submodule s N => Fin.cases (C (X q.2)) (fun l => X (l, q.2)) q.1) F :
    MvPolynomial (Fin s × Fin N) (exponential_map_posdef N A)).coeff β.1

def matrix_determinant_polynomial_ideal_saturation_main_theorems (G : Fin (s + 1) → exponential_map_posdef N A) : approximate_eigen_valuation s N A := (Matrix.of fun j l => rename (fun i => (l, i)) (G j)).det

def witt_ideal (d : ℕ) (F : approximate_eigen_valuation s N A) : Ideal (exponential_map_posdef N A) := saturation_2 (gen (logHeight_sum_bound d F))

def reconstruct_from_coefficients_ideal_saturation_main_theorems {d : ℕ} (x : column_degree_d_exponent_finset s N d → A) : approximate_eigen_valuation s N A := ∑ α : column_degree_d_exponent_finset s N d, monomial α.1 (x α)

variable {K L : Type} [Field K] [Field L]

structure good_polynomial_structure_ideal_saturation_main_theorems (n d a b : ℕ) (F : approximate_eigen_valuation s N L) : Prop where
  pos : 0 < d
  ne : F ≠ 0
  additive_map_vanishes_on_closure : support_bounded_by_degree_ideal_saturation_main_theorems d F
  alt : ∀ π : Equiv.Perm (Fin (s + 1)), rename (Prod.map π id) F = Equiv.Perm.sign π • F
  rank : Module.finrank L (Submodule.span L (Set.range (logHeight_sum_bound d F))) ≤ s + 1
  nice : full_structural_property n d a b (logHeight_sum_bound d F)
  trans : ∃ I, (jacobian_coefficient_matrix I F).det ≠ 0

def ramification_condition_ramification_uniformization (c d : ℕ) (O : ValuationSubring L) (F : approximate_eigen_valuation s N L) : Prop :=
  ∃ F₀ : approximate_eigen_valuation s N O, map O.subtype F₀ = F ∧ frobenius_energy_measure c (logHeight_sum_bound d F₀) ∧ ∃ I, IsUnit (jacobian_coefficient_matrix I F₀).det

def generic_integral_reduction (c d : ℕ) (O : ValuationSubring K) (F : approximate_eigen_valuation s N K) : Prop :=
  ∃ (F' : approximate_eigen_valuation s N K) (g : GL (Fin N) (AlgebraicClosure K)), ramification_condition_ramification_uniformization c d O F' ∧
    map (algebraMap K (AlgebraicClosure K)) F' = matrix_substitution_polynomial g.val (map (algebraMap K (AlgebraicClosure K)) F)

def good_reduction_over_subfield (k : Type) [Field k] [Algebra k L] (O : ValuationSubring L) (F : approximate_eigen_valuation s N L) (g : GL (Fin N) L)
    (I : Fin N × Fin N → tree_node_tree_pullback_submodule s N →₀ ℕ) : Prop := (∀ i j, g.val i j ∈ O ∧ (g⁻¹).val i j ∈ O) ∧
  (∀ q, (matrix_substitution_polynomial g.val F).coeff (I q) ∈ (algebraMap k L).range) ∧ O.valuation (jacobian_coefficient_matrix I (matrix_substitution_polynomial g.val F)).det = 1

def analytic_weight_continuity {k : Type} [Field k] [Algebra k ℂ] [Algebra k A] (δ : Fin p → Derivation k A A) (W : (A →ₐ[k] ℂ) → ℝ) :
    Prop := (∀ φ, 0 < W φ) ∧ ∀ (U : Set (Fin p → ℂ)) (Φ : (Fin p → ℂ) → A →ₐ[k] ℂ)
  (V : (Fin p → ℂ) → Matrix (Fin p) (Fin p) ℂ), IsOpen U → (∀ a, AnalyticOnNhd ℂ (fun y => Φ y a) U) →
  (∀ y ∈ U, (V y).det ≠ 0 ∧ ∀ a j, fderiv ℂ (fun y' => Φ y' a) y (Pi.single j 1) = ∑ i, V y j i * Φ y (δ i a)) →
    ContinuousOn (fun y => W (Φ y)) U ∧ ∀ y ∈ U, ∃ c > (0 : ℝ), ∀ᶠ y' in 𝓝 y, ∀ v,
      local_lower_bound_via_analytic (fun t => W (Φ (y' + t • v))) 0 (c * ‖v‖ ^ 2)

def bilinear_form_evaluation_ideal_saturation_main_theorems {k : Type} [Field k] [Algebra k ℂ] [Algebra k A] (d : ℕ) (θ : V_sum N (index_data_structure s N d)) (F : approximate_eigen_valuation s N A)
    (φ : A →ₐ[k] ℂ) (D : Derivation k A A) : lp_two_complex :=
  θ (span_2 (φ : A →+* ℂ) (logHeight_sum_bound d F)) (span_2 (φ : A →+* ℂ) (logHeight_sum_bound d (derivation_coefficient_map_ideal_saturation_main_theorems D F)))

def teichmuller_product {k : Type} [Field k] [Algebra k ℂ] [Algebra k A] (d : ℕ) (θ : V_sum N (index_data_structure s N d))
    (δ : Fin p → Derivation k A A) (F : approximate_eigen_valuation s N A) (φ : A →ₐ[k] ℂ) : ℝ := gram_determinant_derivation_frame_existence fun i => bilinear_form_evaluation_ideal_saturation_main_theorems d θ F φ (δ i)

def bounded_coefficients_after_extension (c M : ℕ) [NumberField K] (F : approximate_eigen_valuation s N K) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (g : GL (Fin N) L), Module.finrank ℚ L ≤ c ∧
    ∀ α, size_bound_class (c * ((M : ℝ) * |(discr K : ℝ)|) ^ c) ((matrix_substitution_polynomial g.val (map (algebraMap K L) F)).coeff α)

end Defs

structure NullstellensatzCertificate (s N c d : ℕ) where
  t : ℕ
  φ : Fin t → MvPolynomial (tree_node_tree_pullback_submodule s N →₀ ℕ) ℤ
  good : ∀ (L : Type) [Field L] (O : ValuationSubring L) (F : approximate_eigen_valuation s N L), support_bounded_by_degree_ideal_saturation_main_theorems d F →
    (ramification_condition_ramification_uniformization c d O F ↔ (∀ α, F.coeff α ∈ O) ∧ ∃ l, O.valuation (coefficient_extraction_ring_hom F (φ l)) = 1)
  arch : ∃ (B : ℝ) (e : ℕ), 0 < B ∧ ∀ (l) (F : approximate_eigen_valuation s N ℂ) (R : ℝ), support_bounded_by_degree_ideal_saturation_main_theorems d F → 1 ≤ R → (∀ α, ‖F.coeff α‖ ≤ R) →
    ∀ x ∈ span_set (logHeight_sum_bound d F), ‖x‖ = 1 → ∃ (ι : Fin c → index_data_structure s N d) (κ : Fin c → Fin N),
      ‖coefficient_extraction_ring_hom F (φ l)‖ ≤ B * R ^ e * ‖eval x (det_update_col_def (logHeight_sum_bound d F) ι κ)‖

def nullstellensatz_certificates_exist : Prop := ∀ s N c d, Nonempty (NullstellensatzCertificate s N c d)

def polynomial_action_properties : Prop := ∀ (s N : ℕ) (A : Type) [CommRing A] (F : approximate_eigen_valuation s N A), matrix_substitution_polynomial 1 F = F ∧
  (∀ g h, matrix_substitution_polynomial h (matrix_substitution_polynomial g F) = matrix_substitution_polynomial (g * h) F) ∧ (∀ (a : A) g, matrix_substitution_polynomial g (C a * F) = C a * matrix_substitution_polynomial g F) ∧
  (∀ d, support_bounded_by_degree_ideal_saturation_main_theorems d F → (∀ g, support_bounded_by_degree_ideal_saturation_main_theorems d (matrix_substitution_polynomial g F)) ∧ (∀ (a : A) g, matrix_substitution_polynomial (a • g) F = C (a ^ ((s + 1) * d)) * matrix_substitution_polynomial g F) ∧
    matrix_differential_operator_ideal_saturation_main_theorems 1 F = C (((s + 1) * d : ℕ) : A) * F ∧ reconstruct_from_coefficients_ideal_saturation_main_theorems (fun α : column_degree_d_exponent_finset s N d => F.coeff α.1) = F) ∧
  (∀ d (x : column_degree_d_exponent_finset s N d → A), support_bounded_by_degree_ideal_saturation_main_theorems d (reconstruct_from_coefficients_ideal_saturation_main_theorems x) ∧ ∀ α, (reconstruct_from_coefficients_ideal_saturation_main_theorems x).coeff α.1 = x α) ∧
  (∀ (B : Type) [CommRing B] (f : A →+* B), (∀ g, map f (matrix_substitution_polynomial g F) = matrix_substitution_polynomial (g.map f) (map f F)) ∧
    (∀ Y, map f (matrix_differential_operator_ideal_saturation_main_theorems Y F) = matrix_differential_operator_ideal_saturation_main_theorems (Y.map f) (map f F)) ∧ (∀ I, jacobian_coefficient_matrix I (map f F) = (jacobian_coefficient_matrix I F).map f) ∧
    (∀ φ, coefficient_extraction_ring_hom (map f F) φ = f (coefficient_extraction_ring_hom F φ)) ∧ ∀ d, support_bounded_by_degree_ideal_saturation_main_theorems d F → support_bounded_by_degree_ideal_saturation_main_theorems d (map f F)) ∧
  (∀ Y I q, (matrix_differential_operator_ideal_saturation_main_theorems Y F).coeff (I q) = ∑ r, jacobian_coefficient_matrix I F q r * Y r.1 r.2) ∧
  (∀ (g : GL (Fin N) A) Y, matrix_differential_operator_ideal_saturation_main_theorems Y (matrix_substitution_polynomial g.val F) = matrix_substitution_polynomial g.val (matrix_differential_operator_ideal_saturation_main_theorems (g.val * Y * (g⁻¹).val) F)) ∧
  (∀ (S : Subring A) (g : Matrix (Fin N) (Fin N) A), (∀ α, F.coeff α ∈ S) → (∀ i j, g i j ∈ S) →
    ∀ α, (matrix_substitution_polynomial g F).coeff α ∈ S) ∧
  ∀ (k : Type) [CommRing k] [Algebra k A] (D : Derivation k A A), (∀ α, (derivation_coefficient_map_ideal_saturation_main_theorems D F).coeff α = D (F.coeff α)) ∧
    (∀ d, support_bounded_by_degree_ideal_saturation_main_theorems d F → support_bounded_by_degree_ideal_saturation_main_theorems d (derivation_coefficient_map_ideal_saturation_main_theorems D F)) ∧ (∀ g : Matrix (Fin N) (Fin N) A, derivation_coefficient_map_ideal_saturation_main_theorems D (matrix_substitution_polynomial g F) =
      matrix_substitution_polynomial g (derivation_coefficient_map_ideal_saturation_main_theorems D F) + ∑ l, ∑ i, ∑ j, C (D (g i j)) * (X (l, j) * matrix_substitution_polynomial g (pderiv (l, i) F))) ∧
    ∀ g : GL (Fin N) A, derivation_coefficient_map_ideal_saturation_main_theorems D (matrix_substitution_polynomial g.val F) = matrix_substitution_polynomial g.val (derivation_coefficient_map_ideal_saturation_main_theorems D F) + matrix_differential_operator_ideal_saturation_main_theorems ((g⁻¹).val * g.val.map D) (matrix_substitution_polynomial g.val F)

def d_operator_axioms : Prop := ∀ (s N d : ℕ), (∃ e : index_data_structure s N d → (Fin N →₀ ℕ) → tree_node_tree_pullback_submodule s N →₀ ℕ,
    (∀ γ ∈ column_degree_d_exponent_finset s N d, ∃ β α, e β α = γ) ∧
    ∀ (A : Type) [CommRing A] (F : approximate_eigen_valuation s N A) β α, (logHeight_sum_bound d F β).coeff α = F.coeff (e β α)) ∧
  ∀ (A : Type) [CommRing A] (F : approximate_eigen_valuation s N A), support_bounded_by_degree_ideal_saturation_main_theorems d F → (∀ β, (logHeight_sum_bound d F β).IsHomogeneous d) ∧
    (∀ g : GL (Fin N) A, Submodule.span A (Set.range (logHeight_sum_bound d (matrix_substitution_polynomial g.val F))) =
      Submodule.span A (Set.range fun β => subst g.val (logHeight_sum_bound d F β))) ∧
    ∀ Y β, logHeight_sum_bound d (matrix_differential_operator_ideal_saturation_main_theorems Y F) β - H_det_one Y (logHeight_sum_bound d F β) ∈ Submodule.span A (Set.range (logHeight_sum_bound d F))

def alternating_map_axioms : Prop := ∀ (s N d : ℕ) (A : Type) [CommRing A] (G : Fin (s + 1) → exponential_map_posdef N A), (∀ j, (G j).IsHomogeneous d) →
  support_bounded_by_degree_ideal_saturation_main_theorems d (matrix_determinant_polynomial_ideal_saturation_main_theorems G) ∧ (∀ π : Equiv.Perm (Fin (s + 1)), rename (Prod.map π id) (matrix_determinant_polynomial_ideal_saturation_main_theorems G) = Equiv.Perm.sign π • matrix_determinant_polynomial_ideal_saturation_main_theorems G) ∧
  (∀ β, logHeight_sum_bound d (matrix_determinant_polynomial_ideal_saturation_main_theorems G) β ∈ Submodule.span A (Set.range G)) ∧
  (∀ α j, (matrix_determinant_polynomial_ideal_saturation_main_theorems G).coeff α • G j ∈ Submodule.span A (Set.range (logHeight_sum_bound d (matrix_determinant_polynomial_ideal_saturation_main_theorems G)))) ∧
  (∀ α : Fin (s + 1) → Fin N →₀ ℕ, ∃ γ, (matrix_determinant_polynomial_ideal_saturation_main_theorems G).coeff γ = (Matrix.of fun j l => (G j).coeff (α l)).det) ∧
  (∀ M : Matrix (Fin (s + 1)) (Fin (s + 1)) A, matrix_determinant_polynomial_ideal_saturation_main_theorems (fun j => ∑ i, M j i • G i) = C M.det * matrix_determinant_polynomial_ideal_saturation_main_theorems G) ∧
  (∀ (B : Type) [CommRing B] (f : A →+* B), map f (matrix_determinant_polynomial_ideal_saturation_main_theorems G) = matrix_determinant_polynomial_ideal_saturation_main_theorems (span_2 f G)) ∧
  (∀ Y, matrix_differential_operator_ideal_saturation_main_theorems Y (matrix_determinant_polynomial_ideal_saturation_main_theorems G) = ∑ j, matrix_determinant_polynomial_ideal_saturation_main_theorems (Function.update G j (H_det_one Y (G j)))) ∧
  ∀ (k : Type) [CommRing k] [Algebra k A] (D : Derivation k A A),
    derivation_coefficient_map_ideal_saturation_main_theorems D (matrix_determinant_polynomial_ideal_saturation_main_theorems G) = ∑ j, matrix_determinant_polynomial_ideal_saturation_main_theorems (Function.update G j (extend_derivation_to_poly D (G j)))

def nonvanishing_det_condition : Prop := ∀ (s N n d a b : ℕ) (L : Type) [Field L] [CharZero L] (F : approximate_eigen_valuation s N L), good_polynomial_structure_ideal_saturation_main_theorems n d a b F →
  ∃ G : Fin (s + 1) → exponential_map_posdef N L, F = matrix_determinant_polynomial_ideal_saturation_main_theorems G ∧ ∀ f, f ∈ Submodule.span L (Set.range G) ↔ f ∈ witt_ideal d F ∧ f.IsHomogeneous d

def invariance_properties : Prop := ∀ (s N n d a b : ℕ) (K : Type) [Field K] [CharZero K] (F : approximate_eigen_valuation s N K),
  (good_polynomial_structure_ideal_saturation_main_theorems n d a b F → (∀ g : GL (Fin N) K, good_polynomial_structure_ideal_saturation_main_theorems n d a b (matrix_substitution_polynomial g.val F) ∧ witt_ideal d (matrix_substitution_polynomial g.val F) = move g (witt_ideal d F)) ∧
    (∀ u : Kˣ, good_polynomial_structure_ideal_saturation_main_theorems n d a b (C (u : K) * F) ∧ witt_ideal d (C (u : K) * F) = witt_ideal d F) ∧ ramification_condition_ramification_uniformization (N - (n + 1)) d ⊤ F) ∧
  ∀ (L : Type) [Field L] (φ : K →+* L), good_polynomial_structure_ideal_saturation_main_theorems n d a b (map φ F) ↔ good_polynomial_structure_ideal_saturation_main_theorems n d a b F

def fraction_ring_transfer : Prop := ∀ (s N n d a b : ℕ) (A E : Type) [CommRing A] [IsDomain A] [CharZero A] [Field E] [Algebra A E]
  [IsFractionRing A E] (F : approximate_eigen_valuation s N A), support_bounded_by_degree_ideal_saturation_main_theorems d F →
    local_holds_globally A fun _ _ φ => good_polynomial_structure_ideal_saturation_main_theorems n d a b (map φ F) → good_polynomial_structure_ideal_saturation_main_theorems n d a b (map (algebraMap A E) F)

def valuation_GL_invariance : Prop := ∀ (s N c d : ℕ) (L : Type) [Field L] (O : ValuationSubring L) (F : approximate_eigen_valuation s N L) (g : GL (Fin N) L),
  support_bounded_by_degree_ideal_saturation_main_theorems d F → (∀ i j, g.val i j ∈ O ∧ (g⁻¹).val i j ∈ O) → ramification_condition_ramification_uniformization c d O F → ramification_condition_ramification_uniformization c d O (matrix_substitution_polynomial g.val F)

def trivial_square_zero_spec : Prop := ∀ (s N n d a b : ℕ) (k E : Type) [Field k] [Field E] [CharZero E] [Algebra k E] (F : approximate_eigen_valuation s N E)
  (D : Derivation k E E), good_polynomial_structure_ideal_saturation_main_theorems n d a b F → schanuel_constants (logHeight_sum_bound d F) (logHeight_sum_bound d (derivation_coefficient_map_ideal_saturation_main_theorems D F)) → ∃ Y, derivation_coefficient_map_ideal_saturation_main_theorems D F = matrix_differential_operator_ideal_saturation_main_theorems Y F

def valuation_reduction : Prop := ∀ (s N c d : ℕ) (k L : Type) [Field k] [CharZero k] [Field L] [IsAlgClosed L] [Algebra k L]
  (O : ValuationSubring L) (F : approximate_eigen_valuation s N L), Over k O → ramification_condition_ramification_uniformization c d O F → ∃ g I, good_reduction_over_subfield k O F g I

def derivation_coefficient_control : Prop := ∀ (s N : ℕ) (k L : Type) [Field k] [Field L] [Algebra k L] (O : ValuationSubring L)
  (F : approximate_eigen_valuation s N L) (g : GL (Fin N) L) (I : Fin N × Fin N → tree_node_tree_pullback_submodule s N →₀ ℕ), good_reduction_over_subfield k O F g I →
  (∀ α, F.coeff α ∈ O) → (∀ α, ∃ c : (tree_node_tree_pullback_submodule s N →₀ ℕ) → L, (∀ β, c β ∈ O) ∧ ∀ D : Derivation k L L,
      D ((matrix_substitution_polynomial g.val F).coeff α) = ∑ β ∈ F.support, c β * D (F.coeff β)) ∧
    (∀ D : Derivation k L L, derivation_coefficient_map_ideal_saturation_main_theorems D F = 0 → ∀ i j, D (g.val i j) = 0) ∧
    ∀ (D : Derivation k L L) Y, derivation_coefficient_map_ideal_saturation_main_theorems D (matrix_substitution_polynomial g.val F) = matrix_differential_operator_ideal_saturation_main_theorems Y (matrix_substitution_polynomial g.val F) → derivation_coefficient_map_ideal_saturation_main_theorems D (matrix_substitution_polynomial g.val F) = 0

def Base : Prop := ∀ (s N c d : ℕ) (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (F : approximate_eigen_valuation s N K),
  ramification_condition_ramification_uniformization c d ⊤ (map (algebraMap K (AlgebraicClosure K)) F) →
  ∃ (p : ℕ) (τ : Fin p → K) (g : GL (Fin N) (AlgebraicClosure K)) (I : Fin N × Fin N → tree_node_tree_pullback_submodule s N →₀ ℕ),
    AlgebraicIndependent k τ ∧ good_reduction_over_subfield k ⊤ (map (algebraMap K (AlgebraicClosure K)) F) g I ∧
      ∀ D : Derivation k (AlgebraicClosure K) (AlgebraicClosure K), (∀ a, D (algebraMap K _ (τ a)) = 0) ↔
        derivation_coefficient_map_ideal_saturation_main_theorems D (matrix_substitution_polynomial g.val (map (algebraMap K (AlgebraicClosure K)) F)) = 0

def reduction_to_finite_valuation_sets : Prop := ∀ (s N c d : ℕ) (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (F : approximate_eigen_valuation s N K)
  (𝒯 : Set (Set K)), support_bounded_by_degree_ideal_saturation_main_theorems d F → 𝒯.Finite →
  (∀ T ∈ 𝒯, ∀ O : ValuationSubring K, Over k O → T ⊆ O → generic_integral_reduction c d O F) →
    ∃ (q : ℕ) (g : Fin q → GL (Fin N) (AlgebraicClosure K)),
      (∀ j, ∃ I, good_reduction_over_subfield k ⊤ (map (algebraMap K (AlgebraicClosure K)) F) (g j) I) ∧
      ∀ O : ValuationSubring (AlgebraicClosure K), Over k O → (∃ T ∈ 𝒯, T ⊆ O.comap (algebraMap K _)) → ∃ j,
        ramification_condition_ramification_uniformization c d O (matrix_substitution_polynomial (g j).val (map (algebraMap K (AlgebraicClosure K)) F)) ∧
        ∃ (q' : ℕ) (z : Fin q' → K), (∀ i, (O.comap (algebraMap K _)).valuation (z i) = 1) ∧
          ∀ α, ∃ c : Fin q' → AlgebraicClosure K, (∀ i, c i ∈ O) ∧
            ∀ D : Derivation k (AlgebraicClosure K) (AlgebraicClosure K),
              D ((matrix_substitution_polynomial (g j).val (map (algebraMap K (AlgebraicClosure K)) F)).coeff α) =
                ∑ i, c i * (D (algebraMap K _ (z i)) / algebraMap K _ (z i))

end ideal_saturation_main_theorems
