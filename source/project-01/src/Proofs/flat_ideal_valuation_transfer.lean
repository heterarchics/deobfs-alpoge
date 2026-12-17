import Proofs.analytic_ideal_saturation

noncomputable section

open MvPolynomial NumberField IsDedekindDomain IsLocalRing derivation_frame_existence

namespace ideal_saturation_main_theorems

section Defs
variable {s N n a : ℕ} {A L : Type} [CommRing A] [Field L]

def Flat (I : Ideal (exponential_map_posdef N A)) : Prop := ∀ (u : A) f, u ≠ 0 → C u * f ∈ I → f ∈ I

def ideal_has_good_prime_chain [IsLocalRing A] (I : Ideal (exponential_map_posdef N A)) : Prop := ∀ l : Fin N → A, (∃ i, IsUnit (l i)) →
  ∃ Q P : Ideal (exponential_map_posdef N A), Q.IsPrime ∧ P.IsPrime ∧ I ≤ Q ∧ Q ≤ P ∧ (∀ u, C u ∈ Q → u = 0) ∧
    (maximalIdeal A).map C ≤ P ∧ ∑ i, C (l i) * X i ∉ P ∧ ∀ f ∈ P, ∃ h ∉ P, h * f ∈ I ⊔ (maximalIdeal A).map C

def simultaneous_vanishing_simultaneous_vanishing_lift (e e' : ℕ) (I I' : Ideal (exponential_map_posdef N A)) (γ γ' : atom_collection N n a A) (ι : A →+* L) (g : Matrix (Fin N) (Fin N) L)
    (c₀ : L) : Prop := ∀ (k : Type) [Field k] (φ : L →+* k) (x) (w : Fin (n + 1) → Fin N → k), is_pull_family I (φ.comp ι) x →
  matrix_submodule_retraction I (φ.comp ι) x w → is_pull_family I' (φ.comp ι) ((g.map φ).mulVec x) ∧
    matrix_submodule_retraction I' (φ.comp ι) ((g.map φ).mulVec x) (fun i => (g.map φ).mulVec (w i)) ∧ ∀ c, Val e γ (φ.comp ι) x w c →
      Val e' γ' (φ.comp ι) ((g.map φ).mulVec x) (fun i => (g.map φ).mulVec (w i)) (φ c₀ * c)

def is_primitive_matrix (O : ValuationSubring L) (F : approximate_eigen_valuation s N L) : Prop := (∀ α, F.coeff α ∈ O) ∧ ∃ α, O.valuation (F.coeff α) = 1

def normalized_and_determined (n d a b : ℕ) (O : ValuationSubring L) (F : approximate_eigen_valuation s N L) : Prop :=
  is_primitive_matrix O F ∧ entropy_axioms_full n d a b ((witt_ideal d F).comap (map O.subtype))

def normalized_with_good_ideal (n d a b : ℕ) (O : ValuationSubring L) (F : approximate_eigen_valuation s N L) : Prop := is_primitive_matrix O F ∧ ∃ I : Ideal (exponential_map_posdef N O),
  saturation_2 (I.map (map O.subtype)) = witt_ideal d F ∧ ideal_has_good_prime_chain I ∧ ∃ e γ, exists_good_kahler_form n a b e I γ

def stewart_theorem_identity (F : approximate_eigen_valuation s N L) : Prop := ∀ (K : Type) [Field K] [Algebra L K] (O : ValuationSubring K)
  [PerfectField (ResidueField O)] (g : GL (Fin N) K), Over L O →
    matrix_substitution_polynomial g.val (map (algebraMap L K) F) = map (algebraMap L K) F → ∀ i j, g.val i j ∈ O

end Defs

def valuation_axiom_system : Prop := ∀ (N n a e : ℕ) (A k : Type) [CommRing A] [Field k] (γ : atom_collection N n a A) (φ : A →+* k) (x : Fin N → k)
  (w : Fin (n + 1) → Fin N → k), (∀ (M : Matrix (Fin (n + 1)) (Fin (n + 1)) k) c,
    Val e γ φ x (fun i => ∑ j, M i j • w j) c ↔ Val e γ φ x w (c * M.det ^ a)) ∧
  (x ≠ 0 → LinearIndependent k w → ∀ c c', Val e γ φ x w c → Val e γ φ x w c' → c = c') ∧
  ∀ b I, exists_good_kahler_form n a b e I γ → (∀ c t, Val e γ φ x w c → Val e γ φ (t • x) (fun i => t • w i) (t ^ b * c)) ∧
    (is_pull_family I φ x → matrix_submodule_retraction I φ x w → ∃ c, c ≠ 0 ∧ Val e γ φ x w c)

def flat_implies_good_prime_chain : Prop := ∀ (N n d a b : ℕ) (A : Type) [CommRing A] [IsDomain A] [IsLocalRing A] (I : Ideal (exponential_map_posdef N A)),
  entropy_axioms_full n d a b I → Flat I → ideal_has_good_prime_chain I

def generated_ideal_good_prime_chain : Prop := ∀ (N c : ℕ) (A J : Type) [CommRing A] [IsDomain A] [IsLocalRing A] [Fintype J]
  (G : J → exponential_map_posdef N A), strong_effective_nullstellensatz_c c G → has_rational_expansion (gen G) → ideal_has_good_prime_chain (gen G)

def derivation_extension_from_jacobian_ideal_saturation_main_theorems_2 : Prop := ∀ (N : ℕ) (k E : Type) [Field k] [Field E] [Algebra k E] (x w : Fin N → E),
  IntermediateField.adjoin k (Set.range x) = ⊤ → (∀ f : exponential_map_posdef N k, aeval x f = 0 → ∑ i, aeval x (pderiv i f) * w i = 0) →
    ∃ D : Derivation k E E, ∀ i, D (x i) = w i

def prime_ideal_determined_by_derivations : Prop := ∀ (N n : ℕ) (k E : Type) [Field k] [PerfectField k] [Field E] [Algebra k E] (P : Ideal (exponential_map_posdef N k))
  (x : Fin N → E) (D : Fin (n + 1) → Derivation k E E), P.IsPrime → (∀ (K : Type) [Field K] (φ : k →+* K) y,
    is_pull_family P φ y → ∃ w : Fin (n + 1) → Fin N → K, matrix_submodule_retraction P φ y w) → (∀ f ∈ P, aeval x f = 0) →
  LinearIndependent E (fun i j => D i (x j)) → ∀ f, aeval x f = 0 → f ∈ P

def proportional_mod_ideal : Prop := ∀ (N n d a b : ℕ) (L ι : Type) [Field L] [Fintype ι] (I : Ideal (exponential_map_posdef N L)) (u v : ι → exponential_map_posdef N L)
  (r : ℕ), entropy_axioms_full n d a b I → (∀ i, (u i).IsHomogeneous r ∧ (v i).IsHomogeneous r) →
  (∀ i j, u i * v j - u j * v i ∈ I) →
  (∀ (k : Type) [Field k] (φ : L →+* k) x, is_pull_family I φ x → ∃ i, eval₂ φ x (v i) ≠ 0) → ∃ c : L, ∀ i, u i - C c * v i ∈ I

def most_zeros_in_height_bound : Prop := ∀ (N n d a b e e' : ℕ) (A L : Type) [CommRing A] [Field L] (ι : A →+* L) (I I' : Ideal (exponential_map_posdef N A))
  (γ γ' : atom_collection N n a A) (g : GL (Fin N) L), exists_good_kahler_form n a b e I γ → exists_good_kahler_form n a b e' I' γ' →
  entropy_axioms_full n d a b (saturation_2 (I.map (map ι))) → saturation_2 (I.map (map ι)) = move g (saturation_2 (I'.map (map ι))) →
    ∃ c₀, simultaneous_vanishing_simultaneous_vanishing_lift e e' I I' γ γ' ι g.val c₀

def valuation_witness_basis_over_subring : Prop := ∀ (N n a b e : ℕ) (A F : Type) [CommRing A] [Field F] (O : ValuationSubring F) (f : A →+* O)
  (I : Ideal (exponential_map_posdef N A)) (γ : atom_collection N n a A) (x : Fin N → O), exists_good_kahler_form n a b e I γ → (∃ i, IsUnit (x i)) →
  (∀ g ∈ I, eval₂ f x g = 0) → ∃ (w : Fin (n + 1) → Fin N → O) (c : Oˣ), Val e γ f x w c.val ∧
    matrix_submodule_retraction I (O.subtype.comp f) (fun i => x i) (fun i j => w i j) ∧
    matrix_submodule_retraction I ((residue O).comp f) (fun i => residue O (x i)) (fun i j => residue O (w i j)) ∧
    ∀ v : Fin N → O, (fun i => (v i : F)) ∈ base_to_add_hom I (O.subtype.comp f) (fun i => x i) →
      ∃ m : Fin (n + 1) → O, v = ∑ i, m i • w i

def valuation_scalar_bound : Prop := ∀ (N n d a b e e' : ℕ) (L : Type) [Field L] (O : ValuationSubring L)
  [PerfectField (ResidueField O)] (I I' : Ideal (exponential_map_posdef N O)) (γ γ' : atom_collection N n a O) (g : Matrix (Fin N) (Fin N) O) (c₀ : L),
  exists_good_kahler_form n a b e I γ → exists_good_kahler_form n a b e' I' γ' → ideal_has_good_prime_chain I → (∃ i j, IsUnit (g i j)) →
  simultaneous_vanishing_simultaneous_vanishing_lift e e' I I' γ γ' O.subtype (g.map O.subtype) c₀ →
    1 ≤ O.valuation c₀ ∧ (0 < a → O.valuation c₀ = 1 → entropy_axioms_full n d a b I' → IsUnit g.det)

def separates_points_by_algebra_maps : Prop := ∀ (N n d a b e : ℕ) (L : Type) [Field L] (O : ValuationSubring L) [PerfectField (ResidueField O)]
  (I I' : Ideal (exponential_map_posdef N O)) (γ : atom_collection N n a O) (g : GL (Fin N) L), 0 < a → exists_good_kahler_form n a b e I γ → ideal_has_good_prime_chain I →
  entropy_axioms_full n d a b I' → Flat I' → saturation_2 (I.map (map O.subtype)) = move g (saturation_2 (I'.map (map O.subtype))) →
    ∃ t : Lˣ, ∀ i j, (t : L) * g.val i j ∈ O ∧ (t : L)⁻¹ * (g⁻¹).val i j ∈ O

def integral_span : Prop := ∀ (N : ℕ) (K L : Type) [Field K] [Field L] [Algebra K L] (O : ValuationSubring K)
  (O' : ValuationSubring L) (f : O →+* O') (I : Ideal (exponential_map_posdef N K)), (∀ x : O, (f x : L) = algebraMap K L x) →
    (I.comap (map O.subtype)).map (map O.subtype) = I ∧
    (I.map (map (algebraMap K L))).comap (map O'.subtype) = (I.comap (map O.subtype)).map (map f)

def stable_form_properties : Prop := ∀ (s N n d a b : ℕ) (K : Type) [Field K] (O : ValuationSubring K) (F : approximate_eigen_valuation s N K), support_bounded_by_degree_ideal_saturation_main_theorems d F →
  (F ≠ 0 → (∃ u : Kˣ, is_primitive_matrix O (C (u : K) * F)) ∧ (entropy_axioms_full n d a b (witt_ideal d F) → normalized_and_determined n d a b ⊤ F)) ∧
  (∀ (u : Kˣ) (g : GL (Fin N) K), witt_ideal d (C (u : K) * matrix_substitution_polynomial g.val F) = move g (witt_ideal d F)) ∧
  (normalized_and_determined n d a b O F → normalized_with_good_ideal n d a b O F ∧ (∀ (u : K) (g : GL (Fin N) K), O.valuation u = 1 →
      (∀ i j, g.val i j ∈ O ∧ (g⁻¹).val i j ∈ O) → normalized_and_determined n d a b O (C u * matrix_substitution_polynomial g.val F)) ∧
    ∀ (L : Type) [Field L] [Algebra K L] (O' : ValuationSubring L), O'.comap (algebraMap K L) = O →
      normalized_and_determined n d a b O' (map (algebraMap K L) F))

def stable_form_unit_gl_preservation : Prop := ∀ (s N n d a b : ℕ) (L : Type) [Field L] (O : ValuationSubring L) [PerfectField (ResidueField O)]
  (F : approximate_eigen_valuation s N L) (u : Lˣ) (g : GL (Fin N) L), 0 < a → 0 < d → support_bounded_by_degree_ideal_saturation_main_theorems d F → normalized_and_determined n d a b O F →
  normalized_with_good_ideal n d a b O (C (u : L) * matrix_substitution_polynomial g.val F) → normalized_and_determined n d a b O (C (u : L) * matrix_substitution_polynomial g.val F) ∧
    (u = 1 → ∀ i j, g.val i j ∈ O ∧ (g⁻¹).val i j ∈ O)

def nilpotent_matrix_annihilation : Prop := ∀ s N d : ℕ, ∃ q : ℕ, 0 < q ∧ ∀ (k : Type) [Field k] [IsAlgClosed k] (F : approximate_eigen_valuation s N k)
  (Y : Matrix (Fin N) (Fin N) k), (q : k) ≠ 0 → support_bounded_by_degree_ideal_saturation_main_theorems d F → stewart_theorem_identity F → IsNilpotent Y → matrix_differential_operator_ideal_saturation_main_theorems Y F = 0 → Y = 0

def hensel_lift_transcendence : Prop := ∀ s N d : ℕ, ∃ q : ℕ, 0 < q ∧ ∀ (k : Type) [Field k] [IsAlgClosed k] (F : approximate_eigen_valuation s N k) (y : Fin N → k),
  (q : k) ≠ 0 → support_bounded_by_degree_ideal_saturation_main_theorems d F → stewart_theorem_identity F → matrix_differential_operator_ideal_saturation_main_theorems (Matrix.diagonal y) F = 0 → y = 0

def matrix_conjugation_decomposition : Prop := ∀ (s N d : ℕ) (k : Type) [Field k] [IsAlgClosed k] (F : approximate_eigen_valuation s N k) (Y : Matrix (Fin N) (Fin N) k),
  support_bounded_by_degree_ideal_saturation_main_theorems d F → matrix_differential_operator_ideal_saturation_main_theorems Y F = 0 → ∃ (g : GL (Fin N) k) (y : Fin N → k) (Z : Matrix (Fin N) (Fin N) k), IsNilpotent Z ∧
    Y = g.val * (Matrix.diagonal y + Z) * (g⁻¹).val ∧ matrix_differential_operator_ideal_saturation_main_theorems (Matrix.diagonal y) (matrix_substitution_polynomial g.val F) = 0 ∧
      matrix_differential_operator_ideal_saturation_main_theorems Z (matrix_substitution_polynomial g.val F) = 0

def Stab : Prop := ∀ s N d : ℕ, ∃ q : ℕ, 0 < q ∧ ∀ (n a b : ℕ) (k : Type) [Field k] (F : approximate_eigen_valuation s N k), (q : k) ≠ 0 → 0 < a →
  0 < d → support_bounded_by_degree_ideal_saturation_main_theorems d F → F ≠ 0 → entropy_axioms_full n d a b (witt_ideal d F) → ∃ I, (jacobian_coefficient_matrix I F).det ≠ 0

def span_characterization_ideal_saturation_main_theorems : Prop := ∀ (s N n d a b : ℕ) (L : Type) [Field L] [CharZero L] (O : ValuationSubring L) (F : approximate_eigen_valuation s N O),
  good_polynomial_structure_ideal_saturation_main_theorems n d a b (map O.subtype F) → is_primitive_matrix O (map O.subtype F) → ∀ f : exponential_map_posdef N O,
    f ∈ Submodule.span O (Set.range (logHeight_sum_bound d F)) ↔ map O.subtype f ∈ witt_ideal d (map O.subtype F) ∧ f.IsHomogeneous d

def stable_form_bound : Prop := ∀ s N d : ℕ, ∃ q : ℕ, 0 < q ∧ ∀ (n a b : ℕ) (L : Type) [Field L] [CharZero L]
  (O : ValuationSubring L) (F : approximate_eigen_valuation s N L), 0 < a → O.valuation (q : L) = 1 → good_polynomial_structure_ideal_saturation_main_theorems n d a b F → normalized_and_determined n d a b O F →
    ramification_condition_ramification_uniformization (N - (n + 1)) d O F

def ideal_decomposition_ideal_saturation_main_theorems : Prop := ∀ (N n d a b : ℕ) (K : Type) [Field K] [CharZero K] (I : Ideal (exponential_map_posdef N K)), 0 < a →
  entropy_axioms_full n d a b I → linear_generation_condition I →
    I = ⊥ ∨ ∃ s < (bounded_multi_indices N d).card, ∃ F : approximate_eigen_valuation s N K, good_polynomial_structure_ideal_saturation_main_theorems n d a b F ∧ witt_ideal d F = I

def gl_entry_height_bound : Prop := ∀ s N d r : ℕ, ∃ c : ℕ, ∀ (L : Type) [Field L] [NumberField L] (F : approximate_eigen_valuation s N L) (g : GL (Fin N) L)
  (H : ℝ), Module.finrank ℚ L ≤ r → 1 ≤ H → support_bounded_by_degree_ideal_saturation_main_theorems d F → (∃ I, (jacobian_coefficient_matrix I F).det ≠ 0) →
  (∀ α, size_bound_class H (F.coeff α) ∧ size_bound_class H ((matrix_substitution_polynomial g.val F).coeff α)) → ∀ i j, size_bound_class (c * H ^ c) (g.val i j)

def chain_and_tails_property : Prop := ∀ s N n d a b r : ℕ, ∃ c : ℕ, ∀ (L : Type) [Field L] [NumberField L] (F : approximate_eigen_valuation s N L) (H : ℝ),
  Module.finrank ℚ L ≤ r → 1 ≤ H → good_polynomial_structure_ideal_saturation_main_theorems n d a b F → (∀ α, bounded_growth_embeddings H (F.coeff α)) → ∃ D : ℕ, 0 < D ∧
    (D : ℝ) ≤ c * H ^ c ∧ ∀ O : ValuationSubring L, O.valuation (D : L) = 1 → normalized_with_good_ideal n d a b O F

def coefficient_height_control : Prop := (∀ (L : Type) [Field L] [NumberField L] (O : ValuationSubring L), PerfectField (ResidueField O)) ∧
  ∀ s N d : ℕ, ∃ c : ℕ, ∀ (L : Type) [Field L] [NumberField L] (F : approximate_eigen_valuation s N L) (H : ℝ), support_bounded_by_degree_ideal_saturation_main_theorems d F → 1 ≤ H →
    (∀ (g : Matrix (Fin N) (Fin N) L), (∀ α, bounded_growth_embeddings H (F.coeff α)) → (∀ i j, bounded_growth_embeddings H (g i j)) →
      ∀ α, bounded_growth_embeddings (c * H ^ c) ((matrix_substitution_polynomial g F).coeff α)) ∧
    (0 < d → (∀ α, size_bound_class H (F.coeff α)) → ∃ t : ℕ, 0 < t ∧ (t : ℝ) ≤ c * H ^ c ∧
      ∀ α, bounded_growth_embeddings (c * H ^ c) ((C ((t : L) ^ ((s + 1) * d)) * F).coeff α))

def valuation_stability_transfer (a b : ℕ) : Prop := ∀ s N n d r : ℕ, ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K],
  Module.finrank ℚ K = r → ∀ (M : ℕ) (F : approximate_eigen_valuation s N K), 0 < M → good_polynomial_structure_ideal_saturation_main_theorems n d a b F →
    (∀ O : ValuationSubring K, O.valuation (M : K) = 1 → ramification_condition_ramification_uniformization (N - (n + 1)) d O F) → bounded_coefficients_after_extension c M F

def filtered_submodule_main_theorem (a b : ℕ) : Prop := ∀ s N n d r : ℕ, ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K],
  Module.finrank ℚ K = r → ∀ (M : ℕ) (F : approximate_eigen_valuation s N K), 0 < M → good_polynomial_structure_ideal_saturation_main_theorems n d a b F →
    (∀ O : ValuationSubring K, O.valuation (M : K) = 1 → normalized_and_determined n d a b O F) →
      ∃ g : GL (Fin N) K, ∀ α, bounded_growth_embeddings (c * ((M : ℝ) * |(discr K : ℝ)|) ^ c) ((matrix_substitution_polynomial g.val F).coeff α)

def global_stability_from_local : Prop := ∀ s N n d a b r : ℕ, 0 < a → ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K],
  Module.finrank ℚ K = r → ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (F : approximate_eigen_valuation s N K), good_polynomial_structure_ideal_saturation_main_theorems n d a b F →
    entropy_axioms_full n d a b (witt_ideal d F) → (∀ v ∉ S, well_behaved_after_move n d a b (v.valuation K).valuationSubring (witt_ideal d F)) →
      ∃ (u : Kˣ) (g : GL (Fin N) K) (t : ℕ), 0 < t ∧ (t : ℝ) ≤ c * |(discr K : ℝ)| ^ c ∧ ∀ O : ValuationSubring K,
        O.valuation ((t * ∏ w ∈ S, Ideal.absNorm w.asIdeal : ℕ) : K) = 1 → normalized_and_determined n d a b O (C (u : K) * matrix_substitution_polynomial g.val F)

end ideal_saturation_main_theorems
