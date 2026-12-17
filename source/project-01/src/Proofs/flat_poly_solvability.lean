import Proofs.bounded_degree_ideal_span

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module derivation_frame_existence derivation_frame_existence.primcodable_structure
open Filter hiding map

namespace ideal_saturation_main_theorems.E

structure enriched_data where
  (s N n d a b e T : ℕ)
  G : Fin (s + 1) → exponential_map_posdef N ℂ
  y : Fin T → ℂ
  g : Matrix (Fin N) (Fin N) ℂ

def enriched_data.le (D : enriched_data) (σ : ℕ) : Prop := D.s + D.N + D.n + D.d + D.a + D.b + D.e + D.T ≤ σ ∧ ∀ j, (D.G j).totalDegree ≤ σ

def distance_completeness (P : enriched_data → ℕ → ℕ → Prop) : Prop := ∀ D, ∃ k, ∀ E, P D k E

def representable_via (P : enriched_data → ℕ → ℕ → Prop) : Prop := ∀ E : ℕ → ℕ → ℕ, Computable₂ E →
  prime_ideal_containment_set fun σ c => ∀ D : enriched_data, D.le σ → ∃ k ≤ c, P D k (E σ k)

def enriched_data.main_structure_unitary_approximation_setup (D : enriched_data) (k : ℕ) : Prop := ∀ e ≤ k, approximation_sequence D.n D.d D.a D.b e D.G

def nonsingular_solution_bound (D : enriched_data) (k k_param : ℕ) : Prop := D.g.det ≠ 0 → (∀ Y, matrix_differential_operator_ideal_saturation_main_theorems Y (matrix_determinant_polynomial_ideal_saturation_main_theorems D.G) = 0 → Y = 0) →
  (∀ α, (matrix_determinant_polynomial_ideal_saturation_main_theorems D.G).coeff α ∈ zero_adjoined_range D.y) → (∀ α, (matrix_substitution_polynomial D.g (matrix_determinant_polynomial_ideal_saturation_main_theorems D.G)).coeff α ∈ zero_adjoined_range D.y) → ∀ i j, polynomial_data_structure k D.y (D.g i j)

def dependent_solution_bound (D : enriched_data) (k k_param : ℕ) : Prop := D.main_structure_unitary_approximation_setup k → (∀ j, closure_under_ops_analytic_closure_operations (zero_adjoined_range D.y) D.d (D.G j)) → exists_nonzero_valuation_condition D.n D.a D.b k D.G D.y

def case_a_positive_b_zero_interpolation (D : enriched_data) (k E : ℕ) : Prop := 0 < D.a ∧ D.b = 0 → D.main_structure_unitary_approximation_setup k →
  coefficient_set_matrix_factorization (zero_adjoined_range D.y) (D.N - (D.n + 1)) D.e (matrix_determinant_polynomial_ideal_saturation_main_theorems D.G) →
    ∃ p ≤ k, ∃ τ : Fin p → ℂ, herbrand_method_condition E k D.y τ ∧ row_op_closed_property k (matrix_determinant_polynomial_ideal_saturation_main_theorems D.G) D.y τ

def case_a_positive_b_positive_interpolation (D : enriched_data) (k E : ℕ) : Prop := 0 < D.a ∧ 0 < D.b → D.main_structure_unitary_approximation_setup k →
  coefficient_set_matrix_factorization (zero_adjoined_range D.y) (D.N - (D.n + 1)) D.e (matrix_determinant_polynomial_ideal_saturation_main_theorems D.G) →
    ∃ p ≤ k, ∃ τ : Fin p → ℂ, complex_interpolation_data_existence E k D.y τ ∧ row_op_closed_property k (matrix_determinant_polynomial_ideal_saturation_main_theorems D.G) D.y τ

def monotone_majorization : Prop := ∀ f : ℕ → ℕ, Computable f → ∃ g : ℕ → ℕ, Computable g ∧ Monotone g ∧ f ≤ g

def valuation_bound_asymptotic : Prop := ∀ (ι K : Type) [Fintype ι] [Field K] [CharZero K] (p m : ℕ) (y : ι → K) (τ : Fin p → K)
  (π : (Fin m → Fin p) → K), IntermediateField.adjoin ℚ (Set.range y) = ⊤ → AlgebraicIndependent ℚ τ → π ≠ 0 →
  (∀ O : ValuationSubring K, Over ℚ O → integral_condition_over_base ℚ O {z | (∀ i, y i ∈ O) → O.valuation z = 1} τ π) →
    ∀ᶠ k in atTop, ∀ E, complex_interpolation_data_existence E k y τ

def field_embedding_compatibility_main_implication_chain_5 : Prop := ∀ (ι K L : Type) [Fintype ι] [Field K] [Field L] (φ : K →+* L) (E k p : ℕ) (y : ι → K)
  (τ' : Fin p → L), complex_interpolation_data_existence E k (φ ∘ y) τ' ↔ ∃ τ, τ' = φ ∘ τ ∧ complex_interpolation_data_existence E k y τ

def height_bound_main_main_implication_chain_5 : Prop := prime_ideal_containment_set fun σ c => 0 < c ∧ ∀ (k T p q h m : ℕ) (K : Type) [Field K] [CharZero K]
  (y : Fin T → K) (τ : Fin p → K) (z : Fin q → K) (t : Fin h → Fin q → Fin p → K) (π : (Fin m → Fin p) → K)
  (w : AbsoluteValue K ℝ) (v : Fin m → Fin p → K) (r_log_bound : Fin m → Fin q → K) (o : Option (Fin p)), k + q + h + m ≤ σ →
  (∀ l, z l ≠ 0) → (∀ j i a, v i a = ∑ l, t j l a * r_log_bound i l) →
  (auxiliary_structure_for_height_bound k (fun _ : Unit => (0 : K)) (fun j (u : Option (Fin p) × (Fin m → Fin q)) =>
      inv_or_one (u.1.elim 1 τ * rel_prod_x π (t j ∘ u.2))) (fun _ _ => 0) → ∀ Λ : ℝ, 1 ≤ Λ → (∀ i l, w (r_log_bound i l) ≤ Λ) →
    ((∀ N : ℕ, 0 < N → 1 ≤ w N) → w (o.elim 1 τ * rel_prod_x π v) ≤ c * Λ ^ m) ∧
      (IsNonarchimedean w → w (c * (o.elim 1 τ * rel_prod_x π v)) ≤ Λ ^ m)) ∧
  (auxiliary_structure_for_height_bound k y (fun j => Sum.elim (fun u : Option (Fin p) × (Fin m → Fin q) => inv_or_one (u.1.elim 1 τ * rel_prod_x π (t j ∘ u.2)))
      fun l : Fin q ⊕ Fin q => cond_one_or_id (t j (l.elim id id)) (l.elim z fun l => (z l)⁻¹)) (fun _ _ => 0) →
    IsNonarchimedean w → w c = 1 → (∀ i, w (y i) ≤ 1) → (∀ i l, w (z l) = 1 → w (r_log_bound i l) ≤ 1) →
      w (o.elim 1 τ * rel_prod_x π v) ≤ 1)

def number_field_height_bound_main_implication_chain_5 : Prop := prime_ideal_containment_set fun σ c => ∀ (k T : ℕ) (K : Type) [Field K] [NumberField K] (y : Fin T → K) (x : K), k + T ≤ σ →
  scaled_val_at_bound k y x → Height.logHeight₁ x ≤ c * (finrank ℚ K + ∑ i, Height.logHeight₁ (y i))

def number_field_solution_height_bound : Prop := ∃ E : ℕ → ℕ, Computable E ∧ prime_ideal_containment_set fun σ c => ∀ (k T p M : ℕ) (K : Type) [Field K] [NumberField K]
  (y : Fin T → K) (τ : Fin p → K), k + T + finrank ℚ K ≤ σ → 0 < M → complex_interpolation_data_existence (E σ) k y τ →
  (∀ O : ValuationSubring K, O.valuation (M : K) = 1 → ∀ i, y i ∈ O) → ∀ a, Height.logHeight₁ (τ a) ≤
    c * (1 + Real.log M + Real.log |(discr K : ℝ)|) + (∑ i, Height.logHeight₁ (y i)) / (σ + 1)

def inductive_hypothesis_scheme_main_implication_chain_5 (Q : ∀ (_σ _c s N _n _d _a _b : ℕ) (K : Type) [Field K] [NumberField K] (_ : approximate_eigen_valuation s N K), Prop) : Prop :=
  prime_ideal_containment_set fun σ c => ∀ (s N n d a b : ℕ) (K : Type) [Field K] [NumberField K] (F : approximate_eigen_valuation s N K), s + N + n + d + a + b ≤ σ →
    0 < a → good_polynomial_structure_ideal_saturation_main_theorems n d a b F → Q σ c s N n d a b K F

def exists_nonvanishing_homogeneous {K : Type} [Field K] (M : ℕ) (P : ValuationSubring K → Prop) : Prop := ∀ O : ValuationSubring K,
  O.valuation (M : K) = 1 → P O

def ideal_divisor_existence : Prop := ∃ c, ∀ (K : Type) [Field K] [NumberField K] (D : ℕ), 0 < D →
  (∀ I : Ideal (𝓞 K), (D : 𝓞 K) ∈ I → ∃ (x : 𝓞 K) (t : ℕ), x ∈ I ∧ 0 < t ∧ (t : ℝ) ≤ mollified_bound c (finrank ℚ K) |(discr K : ℝ)| ∧
    bounded_growth_embeddings (D * mollified_bound c (finrank ℚ K) |(discr K : ℝ)|) (x : K) ∧ ∀ y ∈ I, x ∣ t * y) ∧
  ∀ y : 𝓞 K, ∃ z : 𝓞 K, bounded_growth_embeddings (D * mollified_bound c (finrank ℚ K) |(discr K : ℝ)|) ((y - D * z : 𝓞 K) : K)

def matrix_inverse_bound : Prop := prime_ideal_containment_set fun σ c => ∀ (μ ν K : Type) [Fintype μ] [DecidableEq μ] [Fintype ν] [Field K] [NumberField K]
  (A : Matrix μ ν K) (M : ℕ) (H : ℝ), Fintype.card μ + Fintype.card ν ≤ σ → 0 < M → 1 ≤ H → (∀ i j, size_bound_class H (A i j)) →
  (exists_nonvanishing_homogeneous M fun O => (∀ i j, A i j ∈ O) ∧ ∃ I : μ → ν, O.valuation (A.submatrix id I).det = 1) → ∃ B : Matrix ν μ K,
    A * B = 1 ∧ ∀ i j, size_bound_class (mollified_bound c (finrank ℚ K) (H * |(discr K : ℝ)|)) (B i j) ∧ exists_nonvanishing_homogeneous M fun O => B i j ∈ O

def bounded_by_Q : Prop := ∀ (s N d : ℕ) (k : Type) [Field k] (F : approximate_eigen_valuation s N k), (d.factorial : k) ≠ 0 → support_bounded_by_degree_ideal_saturation_main_theorems d F →
  ((∀ z : tree_node_tree_pullback_submodule s N → Fin (d + 1), eval (fun q => ((z q : ℕ) : k)) F = 0) → F = 0) ∧ ∀ β, logHeight_sum_bound d F β ∈
    Submodule.span k (Set.range fun z : tree_node_tree_pullback_submodule s N → Fin (d + 1) => build_triple F fun q => ((z q : ℕ) : k))

def integral_solution_existence_computable_height_bounds_4 : Prop := inductive_hypothesis_scheme_main_implication_chain_5 fun _ c _ N n d _ _ K _ _ F => ∀ (M : ℕ) (H : ℝ), 0 < M → 1 ≤ H → (∀ α, size_bound_class H (F.coeff α)) →
  (exists_nonvanishing_homogeneous M fun O => ramification_condition_ramification_uniformization (N - (n + 1)) d O F) → ∃ e ≤ c, ∃ y : Fin c → K, coefficient_set_matrix_factorization (zero_adjoined_range y) (N - (n + 1)) e F ∧
    ∀ i, size_bound_class (mollified_bound c (finrank ℚ K) (H * |(discr K : ℝ)|)) (y i) ∧ exists_nonvanishing_homogeneous (M * d.factorial) fun O => y i ∈ O

def embedding_height_bound_main_implication_chain_5 : Prop := inductive_hypothesis_scheme_main_implication_chain_5 fun σ c _ _ _ _ _ _ K _ _ F => ∀ (k T p : ℕ) (φ : K →+* ℂ) (y : Fin T → K) (τ : Fin p → K)
  (H : ℝ), k ≤ σ → p ≤ σ → 1 ≤ H → row_op_closed_property k (map φ F) (φ ∘ y) (φ ∘ τ) → (∀ i, size_bound_class H (τ i)) →
    exists_field_extension_with_height_bound (c * finrank ℚ K) (mollified_bound c (finrank ℚ K) H) F

def base_change_height_bound : Prop := inductive_hypothesis_scheme_main_implication_chain_5 fun _ c _ N n d _ b K _ _ F => b = 0 → ∀ M : ℕ, 0 < M →
  (exists_nonvanishing_homogeneous M fun O => ramification_condition_ramification_uniformization (N - (n + 1)) d O F) → exists_field_extension_with_height_bound (c * finrank ℚ K) (mollified_bound c (finrank ℚ K) (M * |(discr K : ℝ)|)) F

def computable_height_growth_bound : Prop := ∀ J : ℕ → ℕ, Computable J → inductive_hypothesis_scheme_main_implication_chain_5 fun σ c _ N n d _ b K _ _ F => 0 < b → finrank ℚ K ≤ σ →
  ∀ (M : ℕ) (H : ℝ), 0 < M → 1 ≤ H → (exists_nonvanishing_homogeneous M fun O => ramification_condition_ramification_uniformization (N - (n + 1)) d O F) → (∀ α, size_bound_class H (F.coeff α)) →
    ∃ c₀ ≤ c, σ ≤ c₀ ∧ ∀ H' : ℝ, 1 ≤ H' → H ≤ H' ^ J c₀ →
      exists_field_extension_with_height_bound (c₀ * finrank ℚ K) (mollified_bound c (finrank ℚ K) (M * |(discr K : ℝ)|) * H') F

def nonvanishing_determinant_existence_main_implication_chain_5 : Prop := prime_ideal_containment_set fun σ c => 0 < c ∧ ∀ (s N n d a b : ℕ) (k : Type) [Field k] (F : approximate_eigen_valuation s N k), s + N + d ≤ σ →
  (c : k) ≠ 0 → 0 < a → 0 < d → support_bounded_by_degree_ideal_saturation_main_theorems d F → F ≠ 0 → entropy_axioms_full n d a b (witt_ideal d F) → ∃ I, (jacobian_coefficient_matrix I F).det ≠ 0

def valuation_subring_transfer_main_implication_chain_5 : Prop := inductive_hypothesis_scheme_main_implication_chain_5 fun _ c _ N n d a b _ _ _ F => 0 < c ∧ exists_nonvanishing_homogeneous c fun O => normalized_and_determined n d a b O F →
  ramification_condition_ramification_uniformization (N - (n + 1)) d O F

def gl_matrix_coefficient_bound : Prop := inductive_hypothesis_scheme_main_implication_chain_5 fun _ c _ N _ _ _ _ K _ _ F => ∀ (g : GL (Fin N) K) (H : ℝ), 1 ≤ H →
  (∀ α, size_bound_class H (F.coeff α) ∧ size_bound_class H ((matrix_substitution_polynomial g.val F).coeff α)) → ∀ i j, size_bound_class (mollified_bound c (finrank ℚ K) H) (g.val i j)

def complex_embedding_factorization : Prop := inductive_hypothesis_scheme_main_implication_chain_5 fun _ c s N n d a b K _ _ F => ∀ (φ : K →+* ℂ) (H : ℝ), 1 ≤ H → (∀ α, bounded_growth_embeddings H (F.coeff α)) →
  ∃ (D k e' : ℕ) (G : Fin (s + 1) → exponential_map_posdef N (𝓞 K)) (γ : atom_collection N n a ℂ) (Z : Set ℂ), 0 < D ∧ (D : ℝ) ≤ mollified_bound c (finrank ℚ K) H ∧
    n + 1 ≤ N ∧ (∀ j, (G j).IsHomogeneous d) ∧ gen (span_2 (algebraMap (𝓞 K) K) G) = gen (logHeight_sum_bound d F) ∧
    (∃ α, F.coeff α ≠ 0 ∧ IsIntegral ℤ (D / F.coeff α)) ∧ (∀ t ∈ Z, ∃ x : 𝓞 K, φ x = D * t) ∧
    gamma_degree_bound_with_ideal_conditions Z n a b k e' (span_2 (φ.comp (algebraMap (𝓞 K) K)) G) γ ∧ exists_matrix_factorization_main_implication_chain_5 Z k (span_2 (φ.comp (algebraMap (𝓞 K) K)) G)

def algebra_extension_valuation_bound : Prop := inductive_hypothesis_scheme_main_implication_chain_5 fun _ c _ _ n d a b K _ _ F => ∀ H : ℝ, 1 ≤ H → (∀ α, bounded_growth_embeddings H (F.coeff α)) → ∃ D : ℕ, 0 < D ∧
  (D : ℝ) ≤ mollified_bound c (finrank ℚ K) H ∧ ∀ (L : Type) [Field L] [NumberField L] [Algebra K L],
    exists_nonvanishing_homogeneous D fun O : ValuationSubring L => normalized_with_good_ideal n d a b O (map (algebraMap K L) F)

def base_field_valuation_bound : Prop := inductive_hypothesis_scheme_main_implication_chain_5 fun _ c _ _ n d a b K _ _ F => ∀ H : ℝ, 1 ≤ H → (∀ α, bounded_growth_embeddings H (F.coeff α)) → ∃ D : ℕ, 0 < D ∧
  (D : ℝ) ≤ mollified_bound c (finrank ℚ K) H ∧ ∀ O : ValuationSubring K, witt_congruence_pair n a b O (D : K) (witt_ideal d F)

def matrix_action_coefficient_bound : Prop := inductive_hypothesis_scheme_main_implication_chain_5 fun _ c s N _ d _ _ K _ _ F => ∀ H : ℝ, 1 ≤ H →
  (∀ (g : Matrix (Fin N) (Fin N) K), (∀ α, bounded_growth_embeddings H (F.coeff α)) → (∀ i j, bounded_growth_embeddings H (g i j)) →
    ∀ α, bounded_growth_embeddings (c * H ^ c) ((matrix_substitution_polynomial g F).coeff α)) ∧ ((∀ α, size_bound_class H (F.coeff α)) → ∃ t : ℕ, 0 < t ∧ (t : ℝ) ≤ c * H ^ c ∧
      ∀ α, bounded_growth_embeddings (c * H ^ c) ((C ((t : K) ^ ((s + 1) * d)) * F).coeff α))

def e_lattice_reduction_existence : Prop := inductive_hypothesis_scheme_main_implication_chain_5 fun σ c _ N n d a b K _ _ F => ∀ (M : ℕ) (H : ℝ), 0 < M → 1 ≤ H →
  (exists_nonvanishing_homogeneous M fun O => normalized_and_determined n d a b O F) → exists_field_extension_with_height_bound (σ * finrank ℚ K) H F →
    ∃ g : GL (Fin N) K, ∀ α, bounded_growth_embeddings (mollified_bound c (finrank ℚ K) (M * |(discr K : ℝ)| * H)) ((matrix_substitution_polynomial g.val F).coeff α)

def e_lattice_reduction_dual : Prop := inductive_hypothesis_scheme_main_implication_chain_5 fun _ c _ N n d a b K _ _ F => 0 < b → ∀ (M : ℕ) (g : GL (Fin N) K) (H : ℝ), 1 ≤ H →
  (exists_nonvanishing_homogeneous M fun O => normalized_and_determined n d a b O F) → (∀ α, bounded_growth_embeddings H ((matrix_substitution_polynomial g.val F).coeff α)) →
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ mollified_bound c (finrank ℚ K) H ∧ denominator_clearing_matrix_property M D g

def e_lattice_reduction_complement : Prop := prime_ideal_containment_set fun σ c => ∀ N ≤ σ, ∀ (K : Type) [Field K] [NumberField K] (M D : ℕ) (g : GL (Fin N) K),
  0 < D → denominator_clearing_matrix_property M D g → ∃ (γ : GL (Fin N) K) (t : ℕ), 0 < t ∧ (t : ℝ) ≤ mollified_bound c (finrank ℚ K) |(discr K : ℝ)| ∧
    denominator_clearing_matrix_property (M * t) 1 (g * γ) ∧ ∀ i j, bounded_growth_embeddings (mollified_bound c (finrank ℚ K) (D * |(discr K : ℝ)|)) ((D : K) * γ.val i j)

def e_combined_lattice_reduction : Prop := ∃ c₁ : ℕ → ℕ, Computable c₁ ∧ inductive_hypothesis_scheme_main_implication_chain_5 fun σ c _ N n d a b K _ _ F => 0 < b → ∀ (M : ℕ) (H : ℝ), 0 < M →
  1 ≤ H → (exists_nonvanishing_homogeneous M fun O => normalized_and_determined n d a b O F) → exists_field_extension_with_height_bound (σ * finrank ℚ K) H F → ∃ (g : GL (Fin N) K) (t : ℕ), 0 < t ∧
    (t : ℝ) ≤ mollified_bound (c₁ N) (finrank ℚ K) |(discr K : ℝ)| ∧ denominator_clearing_matrix_property (M * t) 1 g ∧
      ∀ α, size_bound_class (mollified_bound c (finrank ℚ K) (M * |(discr K : ℝ)| * H)) ((matrix_substitution_polynomial g.val F).coeff α)

def e_parameterized_lattice_reduction (ok : ℕ → ℕ → ℕ → Prop) : Prop := inductive_hypothesis_scheme_main_implication_chain_5 fun σ c _ N n d a b K _ _ F => ok b (finrank ℚ K) σ → ∀ M : ℕ, 0 < M →
  (exists_nonvanishing_homogeneous M fun O => normalized_and_determined n d a b O F) →
    ∃ g : GL (Fin N) K, ∀ α, bounded_growth_embeddings (mollified_bound c (finrank ℚ K) (M * |(discr K : ℝ)|)) ((matrix_substitution_polynomial g.val F).coeff α)

def e_finite_set_lattice_reduction : Prop := inductive_hypothesis_scheme_main_implication_chain_5 fun _ c _ N n d a b K _ _ F => ∀ S : Finset (HeightOneSpectrum (𝓞 K)),
  entropy_axioms_full n d a b (witt_ideal d F) → (∀ v ∉ S, well_behaved_after_move n d a b (v.valuation K).valuationSubring (witt_ideal d F)) →
    ∃ (u : Kˣ) (g : GL (Fin N) K) (t : ℕ), 0 < t ∧ (t : ℝ) ≤ mollified_bound c (finrank ℚ K) |(discr K : ℝ)| ∧
      exists_nonvanishing_homogeneous (t * ∏ w ∈ S, Ideal.absNorm w.asIdeal) fun O => normalized_and_determined n d a b O (C (u : K) * matrix_substitution_polynomial g.val F)

def e_ideal_height_bound (ok : ℕ → ℕ → ℕ → Prop) : Prop := prime_ideal_containment_set fun σ c => ∀ (N n d a b : ℕ) (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))) (I : Ideal (exponential_map_posdef N K)), N + d + a + b ≤ σ → 0 < a → ok b (finrank ℚ K) σ →
  entropy_axioms_full n d a b I → linear_generation_condition I → (∀ v ∉ S, well_behaved_after_move n d a b (v.valuation K).valuationSubring I) →
    ∃ (g : GL (Fin N) K) (G : Set (exponential_map_posdef N K)), (∀ f, f ∈ move g I ↔ truncation_cone_approximation (Ideal.span G) f) ∧
      ∀ f ∈ G, f.IsHomogeneous d ∧ ∀ α, Height.logHeight₁ (f.coeff α) ≤ (2 * finrank ℚ K) ^ c * derivation_frame_existence.computable_ideal_enumeration.computable_cond S

def e_ideal_enumeration_bound : Prop := ∀ (N d : ℕ) (K : Type) [Field K] [NumberField K] (B : ℝ), 1 ≤ B →
  ∃ T : Finset (Ideal (exponential_map_posdef N K)), (T.card : ℝ) ≤ Real.exp (16 * finrank ℚ K ^ 2 * ((d + 1) ^ N) ^ 2 * B) ∧ ∀ J, J ∈ T ↔
    ∃ G : Set (exponential_map_posdef N K), (∀ f, f ∈ J ↔ truncation_cone_approximation (Ideal.span G) f) ∧
      ∀ f ∈ G, f.IsHomogeneous d ∧ ∀ α, Height.logHeight₁ (f.coeff α) ≤ B

end ideal_saturation_main_theorems.E
