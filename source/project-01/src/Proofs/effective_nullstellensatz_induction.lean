import Proofs.effective_ideal_finiteness
import Proofs.diophantine_implication_chains

noncomputable section

open MvPolynomial NumberField derivation_frame_existence ideal_saturation_main_theorems.good_ideal_structure_2 ideal_saturation_main_theorems.effective_ideal_finiteness

namespace ideal_saturation_main_theorems.F

def Hom {N : ℕ} {A : Type} [CommRing A] (I : Ideal (exponential_map_posdef N A)) : Prop := ∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I

def partition_of_unity_structure {N : ℕ} {A : Type} [CommRing A] (I P : Ideal (exponential_map_posdef N A)) : Prop := P.IsPrime ∧ Hom P ∧ I ≤ P ∧ (∃ l, X l ∉ P) ∧
  ∃ (e : ℕ) (a : Fin N → exponential_map_posdef N A), ∀ l, (a l).IsHomogeneous e ∧ X l ^ e - a l ∈ P ∧ ∀ f ∈ P, truncation_cone_approximation I (a l * f)

def inductive_predicate_on_ideals (Q : ∀ (N _n : ℕ) (K : Type) [Field K] (O : ValuationSubring K) (_ : O) (_ : Ideal (exponential_map_posdef N K))
    (_ : Ideal (exponential_map_posdef N O)), Prop) : Prop := ∀ (N n : ℕ) (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (π : O)
  (I : Ideal (exponential_map_posdef N K)), IsDiscreteValuationRing O → Irreducible π → good_ideal_structure n I → saturation_2 I = I → Hom I →
    effective_ideal_finiteness.smooth_homogeneous n (I.comap (map O.subtype)) → Q N n K O π I (I.comap (map O.subtype))

def homogeneous_ideal_has_degree_bound : Prop := ∀ (N : ℕ) (k : Type) [Field k] (I : Ideal (exponential_map_posdef N k)), Hom I → ∃ e, uniform_degree_saturation e I

def strong_effective_nullstellensatz_inductive_step : Prop := inductive_predicate_on_ideals fun N n _ _ O _ _ J => ∀ (q : ℕ) (G : Fin q → exponential_map_posdef N O), gen G = J →
  strong_effective_nullstellensatz_c (N - (n + 1)) G

def matrix_split_data : Prop := ∀ (N c : ℕ) (k J : Type) [Field k] [IsAlgClosed k] [Fintype J] (G : J → exponential_map_posdef N k) (x : Fin N → k),
  Hom (gen G) → strong_effective_nullstellensatz_c c G → is_pull_family (gen G) (RingHom.id k) x → ∃ P, partition_of_unity_structure (gen G) P

def prime_ideal_restriction_property : Prop := ∀ (N c : ℕ) (k : Type) [Field k] (G : Fin c → exponential_map_posdef N k) (κ : Fin c → Fin N) (P : Ideal (exponential_map_posdef N k)),
  P.IsPrime → gen G ≤ P → det_update_col_def G id κ ∉ P → (∀ f ∈ P, ∃ h ∉ P, h * f ∈ gen G) →
    ∀ f : MvPolynomial {i // i ∉ Set.range κ} k, rename Subtype.val f ∈ P → f = 0

def bounded_degree_factorization_effective_nullstellensatz_implication_chain : Prop := inductive_predicate_on_ideals fun N _ _ _ O π _ J => ∀ P, partition_of_unity_structure (J ⊔ Ideal.span {C π}) P → ∀ m, ∃ j₀, ∀ (f h : exponential_map_posdef N O) (j : ℕ),
  f.IsHomogeneous m → f ∉ J ⊔ Ideal.span {C π} → h ∉ P → h * f ∈ J ⊔ Ideal.span {C π ^ j} → j ≤ j₀

def witt_vector_valuation_filtration : Prop := inductive_predicate_on_ideals fun _ _ _ _ _ π _ J => ∀ P, partition_of_unity_structure (J ⊔ Ideal.span {C π}) P → P = saturation_2 (J ⊔ Ideal.span {C π})

def primality_preserved_under_field_maps : Prop := ∀ (N : ℕ) (k k₀ k₁ : Type) [Field k] [Field k₀] [IsAlgClosed k₀] [Field k₁] (φ₀ : k →+* k₀)
  (φ₁ : k →+* k₁) (I : Ideal (exponential_map_posdef N k)), (I.map (map φ₀)).IsPrime → (I.map (map φ₁)).IsPrime

def preconnected_nonvanishing_set : Prop := inductive_predicate_on_ideals fun _ _ K _ O _ _ J => ∀ [NumberField K] (k : Type) [Field k] (φ : O →+* k),
  (saturation_2 (J.map (map φ))).IsPrime

def gl_matrix_ideal_condition {N : ℕ} {K : Type} [Field K] (O : ValuationSubring K) (I : Ideal (exponential_map_posdef N K)) (g : GL (Fin N) K) : Prop :=
  (∀ i j, g.val i j ∈ O) ∧ ∀ i l, ∃ (e : ℕ) (f : exponential_map_posdef N O), f.IsHomogeneous (e + 1) ∧
    X l ^ e * ∑ j, C ((g⁻¹).val i j) * X j - map O.subtype f ∈ I

def transcendence_height_bounds : Prop := inductive_predicate_on_ideals fun _ n _ _ O _ I _ => ∀ g, gl_matrix_ideal_condition O I g → effective_ideal_finiteness.smooth_homogeneous n ((move g I).comap (map O.subtype))

def maximal_prime_divisibility : Prop := inductive_predicate_on_ideals fun N _ _ _ O π I J => (saturation_2 (J ⊔ Ideal.span {C π})).IsPrime → ∃ g, gl_matrix_ideal_condition O I g ∧
  ∀ l : Fin N → O, truncation_cone_approximation ((move g I).comap (map O.subtype) ⊔ Ideal.span {C π}) (∑ i, C (l i) * X i) → ∀ i, π ∣ l i

def poly_ring_map_commutes : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K] (S) (I : Ideal (exponential_map_posdef N K)), good_ideal_structure n I →
  (∀ f, f ∈ I ↔ truncation_cone_approximation (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) f) → generic_position_outside_finite_set n S I →
    ∀ v ∉ S, good_ideal_up_to_gal n (v.valuation K).valuationSubring I

structure base_hypotheses_structure : Prop extends auxiliary_data_spectral_sl2_analytic where
  f_is_additive : W.entropy_admissibility
  smooth_dim_one_implies_domain : W.prime_ideal_factorization_property_ideal_theory_main
  proper : D.system_compactness_condition
  summand : D.homogeneous_span_and_approximation

structure implication_chain_structure : Prop where
  degree_bound_4 : base_hypotheses_structure → homogeneous_ideal_has_degree_bound
  implication_3 : base_hypotheses_structure → strong_effective_nullstellensatz_inductive_step
  split : base_hypotheses_structure → matrix_split_data
  prime_ideal_restriction : base_hypotheses_structure → prime_ideal_restriction_property
  implication_chain_19 : base_hypotheses_structure → strong_effective_nullstellensatz_inductive_step → prime_ideal_restriction_property → bounded_degree_factorization_effective_nullstellensatz_implication_chain
  iterate_lift_bounded : base_hypotheses_structure → homogeneous_ideal_has_degree_bound → bounded_degree_factorization_effective_nullstellensatz_implication_chain → witt_vector_valuation_filtration
  primality_preserved : base_hypotheses_structure → primality_preserved_under_field_maps
  connected : base_hypotheses_structure → strong_effective_nullstellensatz_inductive_step → matrix_split_data → witt_vector_valuation_filtration → primality_preserved_under_field_maps → preconnected_nonvanishing_set
  transfer : base_hypotheses_structure → transcendence_height_bounds
  maximal : base_hypotheses_structure → bounded_degree_factorization_effective_nullstellensatz_implication_chain → maximal_prime_divisibility
  natural : base_hypotheses_structure → preconnected_nonvanishing_set → transcendence_height_bounds → maximal_prime_divisibility → poly_ring_map_commutes

theorem main_theorem_effective_nullstellensatz_implication_chain (o : base_hypotheses_structure) (q : implication_chain_structure) : poly_ring_map_commutes :=
  have q_witness := q.degree_bound_4 o
  have term_jdvvvv := q.implication_3 o
  have h_intro_var_2 := q.split o
  have quotient_map_apply := q.prime_ideal_restriction o
  have apply_2 := q.implication_chain_19 o term_jdvvvv quotient_map_apply
  have h_piecewise := q.iterate_lift_bounded o q_witness apply_2
  have h_q_apply_24 := q.primality_preserved o
  have h_connected := q.connected o term_jdvvvv h_intro_var_2 h_piecewise h_q_apply_24
  have transfer_result_2 := q.transfer o
  have h_q_maximal := q.maximal o apply_2
  have q_natural_comp := q.natural o h_connected transfer_result_2 h_q_maximal
  q_natural_comp

theorem arithmetic_function_transfer (l : W.entropy_admissibility) (h : poly_ring_map_commutes) {a b : ℕ} {c : ℕ → ℕ → ℕ → ℕ} (w : good_ideal_structure_2.bounded_support_step a b c) :
    effective_ideal_finiteness.bounded_support_step a b c := fun N n d K _ _ S =>
  (w N n d K S).imp fun _ t => ⟨t.1, t.2.1, fun I m ln g => t.2.2 I m ln (h N n d K S I ((l N n K I).1 d a b m).1 m.cut g)⟩

theorem main_composite_bound (l : W.entropy_admissibility) (h : poly_ring_map_commutes) : (good_ideal_structure_2.computable_ideal_bound_exists_computable_ideal_enumeration → effective_ideal_finiteness.computable_ideal_bound_exists_computable_ideal_enumeration) ∧ (good_ideal_structure_2.computable_ideal_bound_two_params → effective_ideal_finiteness.computable_ideal_bound_two_params) ∧
    (global_computable_selection_property.reduction_axioms → effective_ideal_finiteness.effective_bounded_finiteness) :=
  ⟨Exists.imp fun _ t => ⟨t.1, fun a ha => arithmetic_function_transfer l h (t.2 a ha)⟩,
    Exists.imp fun _ t => ⟨t.1, fun a b ha hb => arithmetic_function_transfer l h (t.2 a b ha hb)⟩,
    Exists.imp fun _ t => ⟨t.1, fun N n d K _ _ S κ e =>
      ⟨fun I i g => (t.2 N n d K S κ e).1 I ⟨i.1, i.2.1, i.2.2, h N n d K S I i.1 i.2.1 g⟩, (t.2 N n d K S κ e).2.imp
        fun _ u => ⟨u.1, fun I i g => u.2 I ⟨i.1, i.2.1, i.2.2, h N n d K S I i.1 i.2.1 g⟩⟩⟩⟩⟩

end ideal_saturation_main_theorems.F
