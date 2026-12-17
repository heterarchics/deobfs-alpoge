import Proofs.good_ideal_enumeration
import Proofs.equiv_polynomial_axioms

noncomputable section

open MvPolynomial IsLocalRing derivation_frame_existence derivation_frame_existence.primcodable_structure ideal_saturation_main_theorems.E ideal_saturation_main_theorems.good_ideal_structure_2

namespace ideal_saturation_main_theorems.W

def entropy_admissibility : Prop := ∀ (N n : ℕ) (A : Type) [CommRing A] (I : Ideal (exponential_map_posdef N A)),
  (∀ d a b, entropy_axioms_full n d a b I → good_ideal_structure n I ∧ (∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) ∧
    ∀ D, d ≤ D → entropy_axioms_full n D a b I) ∧ (good_ideal_structure n I → (∀ g : GL (Fin N) A, good_ideal_structure n (move g I)) ∧
      (∀ (B : Type) [CommRing B] (ψ : A →+* B), good_ideal_structure n (I.map (map ψ))) ∧ (Nontrivial A → n + 1 ≤ N))

def bounded_degree_nonvanishing_property_ideal_theory_main : Prop := prime_ideal_containment_set fun σ D => ∀ c ≤ σ, ∀ (F L : Type) [Field F] [CharZero F] [Field L] [Algebra F L]
  (G : Fin c → exponential_map_posdef c F) (x : Fin c → L) (t : exponential_map_posdef c F), (∀ j, (G j).totalDegree ≤ σ ∧ aeval x (G j) = 0) →
  aeval x (det_update_col_def G id id) ≠ 0 → t.totalDegree ≤ 1 →
    ∃ χ : Polynomial F, χ ≠ 0 ∧ χ.natDegree ≤ D ∧ Polynomial.aeval (aeval x t) χ = 0

def alg_hom_smoothness : Prop := ∀ (N c D : ℕ) (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L]
  (O : ValuationSubring K) (ξ : Fin N → L) (κ : Fin c → Fin N) (I : Ideal (exponential_map_posdef N O)) (t : Fin N → O)
  (x : Fin N → ResidueField O) (χ : Polynomial (IntermediateField.adjoin K (ξ '' (Set.range κ)ᶜ))),
  (∀ f, f ∈ I ↔ aeval ξ (map O.subtype f) = 0) → (∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) →
  (AlgebraicIndependent K fun i : {i // i ∉ Set.range κ} => ξ i) →
  (∀ i, IsIntegral (Subring.closure (algebraMap K L '' O ∪ ξ '' (Set.range κ)ᶜ)) (ξ i)) → χ ≠ 0 → χ.natDegree ≤ D →
  Polynomial.aeval (∑ i, (t i : K) • ξ i) χ = 0 →
  (∀ (k : Type) [Field k] (φ : ResidueField O →+* k) (z : Fin N → k), (∀ f ∈ I, eval₂ (φ.comp (residue O)) z f = 0) →
    (∀ i ∉ Set.range κ, z i = φ (x i)) → ∑ i, φ (residue O (t i)) * (z i - φ (x i)) = 0 → z = φ ∘ x) →
    ∃ f ∈ I, ∃ m ≤ D, f.IsHomogeneous m ∧ ((∃ g ∈ I, eval₂ (residue O) x g ≠ 0) → eval₂ (residue O) x f ≠ 0) ∧
      ∀ G : Fin c → exponential_map_posdef N O, (∀ j, G j ∈ I) → (∀ g ∈ I, eval₂ (residue O) x g = 0) →
        eval₂ (residue O) x (det_update_col_def G id κ) ≠ 0 →
          ∃ u ≠ 0, ∀ j, eval₂ (residue O) x (pderiv (κ j) f) = u * residue O (t (κ j))

def linear_independence_GL_reduction_property : Prop := ∀ (N n : ℕ) (k : Type) [Field k] [IsAlgClosed k] (I : Ideal (exponential_map_posdef N k))
  (w : Fin (n + 1) → Fin N → k), good_ideal_structure n I → (∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) → LinearIndependent k w →
  ∃ (g : GL (Fin N) k) (κ : Fin (N - (n + 1)) → Fin N), κ.Injective ∧
    (∀ (K : Type) [Field K] (φ : k →+* K) x, is_pull_family (move g I) φ x → ∃ i ∉ Set.range κ, x i ≠ 0) ∧
      ∀ v : Fin N → k, g.val.mulVec v ∈ Submodule.span k (Set.range w) → (∀ i ∉ Set.range κ, v i = 0) → v = 0

def filtration_data_structure_module_map_teichmuller : Prop := ∀ (N : ℕ) (A B : Type) [CommRing A] [IsLocalRing A] [CommRing B] (ι : A →+* B) (I : Ideal (exponential_map_posdef N A))
  (S : Set (Fin N)) (ξ : Fin N → B), (∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) → (∀ f ∈ I, eval₂ ι ξ f = 0) →
  (∀ (k : Type) [Field k] (φ : ResidueField A →+* k) x, is_pull_family I (φ.comp (residue A)) x → ∃ i ∈ S, x i ≠ 0) →
    ∀ i, IsIntegral (Subring.closure (Set.range ι ∪ ξ '' S)) (ξ i)

def degree_transfer_property_ideal_theory_main (Q : ∀ (h_data N _n : ℕ) (K : Type) [Field K] (O : ValuationSubring K) (_ : Ideal (exponential_map_posdef N O)), Prop) : Prop :=
  prime_ideal_containment_set fun σ D => σ ≤ D ∧ ∀ (N n d a b : ℕ) (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (I : Ideal (exponential_map_posdef N K)),
    N + d ≤ σ → entropy_axioms_full n d a b I → good_ideal_structure n (I.comap (map O.subtype)) → Q D N n K O (I.comap (map O.subtype))

def alg_closed_nonvanishing_property : Prop := degree_transfer_property_ideal_theory_main fun D N n K _ O J => IsAlgClosed K → ∀ x : Fin N → ResidueField O, x ≠ 0 →
  (∀ f ∈ J, f.IsHomogeneous D → eval₂ (residue O) x f = 0) → is_pull_family J (residue O) x ∧ ∃ (G : Fin (N - (n + 1)) → exponential_map_posdef N O)
    (κ : _), (∀ j, G j ∈ J ∧ (G j).IsHomogeneous D) ∧ eval₂ (residue O) x (det_update_col_def G id κ) ≠ 0

def discrete_valuation_span_property : Prop := degree_transfer_property_ideal_theory_main fun D N n _ _ O J => ∀ (q : ℕ) (G : Fin q → exponential_map_posdef N O), IsDiscreteValuationRing O →
  (∀ f, f ∈ Submodule.span O (Set.range G) ↔ f ∈ J ∧ f.IsHomogeneous D) →
    frobenius_energy_measure (N - (n + 1)) G ∧ ∀ (k : Type) [Field k] (φ : O →+* k) x, is_pull_family (gen G) φ x → is_pull_family J φ x

def prime_ideal_factorization_property_ideal_theory_main : Prop := ∀ (N c : ℕ) (A k : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Field k]
  (φ : A →+* k) (G : Fin c → exponential_map_posdef N A) (κ : Fin c → Fin N) (x : Fin N → k), (∀ j, eval₂ φ x (G j) = 0) →
  eval₂ φ x (det_update_col_def G id κ) ≠ 0 → ∃ P : Ideal (exponential_map_posdef N A), P.IsPrime ∧ (∀ u, C u ∈ P → u = 0) ∧
    ∀ f, f ∈ P ↔ ∃ h, eval₂ φ x h ≠ 0 ∧ h * f ∈ gen G

def dvr_comap_transfer_property (Q : ∀ (N _n _d _a _b : ℕ) (K : Type) [Field K] (O : ValuationSubring K) (_ : Ideal (exponential_map_posdef N O)), Prop) :
    Prop := ∀ (N n d a b : ℕ) (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (I : Ideal (exponential_map_posdef N K)),
  IsDiscreteValuationRing O → entropy_axioms_full n d a b I → good_ideal_structure n (I.comap (map O.subtype)) →
    Q N n d a b K O (I.comap (map O.subtype))

def main_sieve_estimate : Prop := dvr_comap_transfer_property fun N n _ _ _ _ _ O J => ∀ (q : ℕ) (G : Fin q → exponential_map_posdef N O), (∀ j, G j ∈ J) →
  frobenius_energy_measure (N - (n + 1)) G → (∀ (k : Type) [Field k] (φ : O →+* k) x, is_pull_family (gen G) φ x → is_pull_family J φ x) →
    strong_effective_nullstellensatz_c (N - (n + 1)) G ∧ saturation_2 (gen G) = J

def Order : Prop := dvr_comap_transfer_property fun N _ _ _ _ _ _ O J => ∀ π : O, Irreducible π → J.IsPrime ∧ Flat J ∧
  (saturation_2 (J ⊔ Ideal.span {C π})).IsPrime ∧ ∀ l, X l ∉ saturation_2 (J ⊔ Ideal.span {C π}) ∧ ∀ (f : exponential_map_posdef N O) (m : ℕ), f ∉ J →
    f.IsHomogeneous m → ∃ (k e : ℕ) (f₀ : exponential_map_posdef N O), f₀.IsHomogeneous (e + m) ∧ f₀ ∉ saturation_2 (J ⊔ Ideal.span {C π}) ∧
      X l ^ e * f - C π ^ k * f₀ ∈ J

def growth_function_lower_bounds : Prop := dvr_comap_transfer_property fun N n d a b _ _ O J => ∀ (q : ℕ) (G : Fin q → exponential_map_posdef N O),
  (∀ j, (G j).IsHomogeneous d) → n + 1 ≤ N → strong_effective_nullstellensatz_c (N - (n + 1)) G → saturation_2 (gen G) = J → ∃ e γ, exists_good_kahler_form n a b e J γ

def inductive_step_property_ideal_theory_main : Prop := prime_ideal_containment_set fun σ D => ∀ (N n d a b : ℕ) (K : Type) [Field K] [CharZero K] (I : Ideal (exponential_map_posdef N K)), N + d ≤ σ →
  entropy_axioms_full n d a b I → entropy_axioms_full n D a b I ∧ ∀ O : ValuationSubring K, IsDiscreteValuationRing O → good_ideal_up_to_gal n O I →
    well_behaved_after_move n D a b O I

def height_bound_implication_chain : Prop := (computable_ideal_enumeration.computable_ideal_bound_exists_computable_ideal_enumeration → good_ideal_structure_2.computable_ideal_bound_exists_computable_ideal_enumeration) ∧ (computable_ideal_enumeration.computable_ideal_bound_two_params → good_ideal_structure_2.computable_ideal_bound_two_params)

structure k_data_bundle_prop : Prop where
  f_is_additive : auxiliary_data_spectral_sl2_analytic → closure_under_arithmetic → entropy_admissibility
  degBound : auxiliary_data_spectral_sl2_analytic → closure_under_arithmetic → bounded_degree_nonvanishing_property_ideal_theory_main
  root_valuation_transfer_holds : auxiliary_data_spectral_sl2_analytic → closure_under_arithmetic → alg_hom_smoothness
  position : auxiliary_data_spectral_sl2_analytic → closure_under_arithmetic → homogeneous_ideal_nullstellensatz → linear_independence_GL_reduction_property
  adjusted_value : auxiliary_data_spectral_sl2_analytic → closure_under_arithmetic → filtration_data_structure_module_map_teichmuller
  alg_closed_nonvanishing : auxiliary_data_spectral_sl2_analytic → closure_under_arithmetic → entropy_admissibility → bounded_degree_nonvanishing_property_ideal_theory_main → alg_hom_smoothness → linear_independence_GL_reduction_property → filtration_data_structure_module_map_teichmuller → alg_closed_nonvanishing_property
  discrete_val_span : auxiliary_data_spectral_sl2_analytic → closure_under_arithmetic → entropy_admissibility → alg_closed_nonvanishing_property → discrete_valuation_span_property
  smooth_dim_one_implies_domain : auxiliary_data_spectral_sl2_analytic → closure_under_arithmetic → prime_ideal_factorization_property_ideal_theory_main
  cut : auxiliary_data_spectral_sl2_analytic → closure_under_arithmetic → entropy_admissibility → prime_ideal_factorization_property_ideal_theory_main → main_sieve_estimate
  order : auxiliary_data_spectral_sl2_analytic → closure_under_arithmetic → Order
  generator : auxiliary_data_spectral_sl2_analytic → closure_under_arithmetic → local_ring_unit_property → Order → growth_function_lower_bounds
  inductive_step_prop : auxiliary_data_spectral_sl2_analytic → closure_under_arithmetic → entropy_admissibility → discrete_valuation_span_property → main_sieve_estimate → growth_function_lower_bounds → inductive_step_property_ideal_theory_main
  extend_nnreal_function : auxiliary_data_spectral_sl2_analytic → closure_under_arithmetic → monotone_majorization → inductive_step_property_ideal_theory_main → height_bound_implication_chain

theorem main_composite_bound (o : auxiliary_data_spectral_sl2_analytic) (e : closure_under_arithmetic) (q : k_data_bundle_prop) (q_applied_5 : homogeneous_ideal_nullstellensatz) (q_applied_at_o_2 : local_ring_unit_property)
    (monotone_maj : monotone_majorization) : height_bound_implication_chain :=
  have intro_hypothesis_2 := q.f_is_additive o e
  have deg_bound := q.degBound o e
  have h_val_transfer_2 := q.root_valuation_transfer_holds o e
  have h_position := q.position o e q_applied_5
  have submodule_pi_construction := q.adjusted_value o e
  have h_q_application_3 := q.alg_closed_nonvanishing o e intro_hypothesis_2 deg_bound h_val_transfer_2 h_position submodule_pi_construction
  have q_applied_8 := q.discrete_val_span o e intro_hypothesis_2 h_q_application_3
  have h_q_apply2_2 := q.smooth_dim_one_implies_domain o e
  have h_zero_locus_line := q.cut o e intro_hypothesis_2 h_q_apply2_2
  have h_hypothesis_5 := q.order o e
  have generator_result := q.generator o e q_applied_at_o_2 h_hypothesis_5
  have h_q_apply_12 := q.inductive_step_prop o e intro_hypothesis_2 q_applied_8 h_zero_locus_line generator_result
  have h_multi_conclusion := q.extend_nnreal_function o e monotone_maj h_q_apply_12
  h_multi_conclusion

end ideal_saturation_main_theorems.W
