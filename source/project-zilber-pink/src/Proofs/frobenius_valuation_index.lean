import Proofs.valuation_subring_frobenius

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.derivations_valuations_frobenius
open Matrix MvPowerSeries almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift

variable {T : structure_equiv_lift} (m m' : T.main_structure_graded_algebra_evaluation_complex) (V : ValuationSubring ℂ) (p : ℕ) (s : ℂˣ) (g : T.G) (Φ : T.R ≃ₐ[algebraic_closure_Q_in_C] T.R)
def fintype_index : ℕ := (m'.Γ.comap (MulAut.conj g).toMonoidHom).relIndex m.Γ
structure main_hypothesis_bundle_derivations_valuations_frobenius : Prop where
  h_mu_property : T.galois_invariance_graded_algebra_evaluation_complex ∧ hypothesis_structure_nonzero_weights m V p ∧ hypothesis_structure_nonzero_weights m' V p ∧ m.integrality_expansion V
  pb : rho_structure s g Φ ∧ s.1 ∈ algebraic_closure_Q_in_C ∧ V.valuation (s.1 * p ^ T.k) = 1
  le : fintype_index m' m g⁻¹ ≤ p + 1
def bounded_by_s_class (x : T.X) : Prop := m.triplet_structure V x ∧ m'.triplet_structure V (s • g • x)
abbrev twist_unit : Set T.R := .range fun j => Φ (m'.z j)
def triple_iterated_tower_condition : Prop := ∀ (T : structure_equiv_lift) (m m' : T.main_structure_graded_algebra_evaluation_complex) V p s g Φ, main_hypothesis_bundle_derivations_valuations_frobenius m m' V p s g Φ → (∀ i, IsIntegral (m'.A V ⊤) (Φ.symm (m.z i))) ∧
  (∀ w, m'.height_bound_system V (make_tuple Φ w) → (∃ i, w.valuation (T.ι (m.z i)) = 1) → m.height_bound_system V w ∧ auxiliary_structure_hypotheses_transcendence_flatness_framework V fun K π =>
    p_condition (morphism_data_spectral_diophantine_framework T K (twist_unit m' Φ)) (morphism_data_spectral_diophantine_framework T K (twist_unit m' Φ ∪ .range m.z)) w p (small_nats_distinct_mod_p_private T π) fun i => T.ι (m.z i)) ∧
  ∀ x, bounded_by_s_class m m' V s g x → ∃ w, m'.height_bound_system V (make_tuple Φ w) ∧ ∃ i, w.valuation (T.ι (m.z i)) = 1
def valuation_bound_under_galois : Prop := ∀ (T : structure_equiv_lift) (m m' : T.main_structure_graded_algebra_evaluation_complex) V p s g Φ x, main_hypothesis_bundle_derivations_valuations_frobenius m m' V p s g Φ → bounded_by_s_class m m' V s g x → ∀ N ∈ T.Op,
  (N.subgroupOf m'.Γ).Normal → (∀ γ ∈ N, γ ∈ m'.Γ → g⁻¹ * γ * g ∈ m.Γ) → p ∣ N.relIndex m'.Γ
variable {κ κ' : Type} [Field κ] [Field κ'] {m m' V}
def divisibility_structure (r : m.A V ⊤ →+* κ) : Prop := (∀ a, r a = 0 ↔ a ∈ m.closure_transfer_across_spans V ⊤) ∧ ∀ b, ∃ a a', b = r a / r a'
def one_point_measure_def (m : T.main_structure_graded_algebra_evaluation_complex) (V : ValuationSubring ℂ) (i : m.κ) : m.A V ⊤ := ⟨m.z i, Subring.subset_closure (.inr ⟨i, rfl⟩)⟩
variable (r : m.A V ⊤ →+* κ) (r' : m'.A V ⊤ →+* κ') (φ : κ' →+* κ)
def hat_map_def (j : ℕ) (b : κ) : Prop := ∃ (d : ℕ) (a a' : m.A V ⊤), T.cyclic_vector_property_cartan_subalgebra_spectral (d + j) a.1 ∧ T.cyclic_vector_property_cartan_subalgebra_spectral d a'.1 ∧ r a' ≠ 0 ∧ b * r a' = r a
def ultraproduct_valuation_hierarchy (τ : T.R →ₐ[algebraic_closure_Q_in_C] analytic_path_structure T ℂ) : Prop := ∀ a', lifting_data_pade_approximation_main V (τ (Φ a'.1)) ∧ ∀ a b, φ (r' a') * r b = r a → theta_function_properties_trace_identities_and_valuation_bounds V (τ (Φ a'.1 * b.1 - a.1))
def isomorphism_data_affine_map_intertwining (N : ℕ) : Prop := (∀ j, hat_map_def r 1 (φ (r' (one_point_measure_def m' V j)))) ∧ filtered_ring_structure_witt_verschiebung_filtration φ.fieldRange ⊤ N ∧
  φ '' (r' '' {a | a.1 ∈ T.ring_hom_agreement_on_vanishing_elements V ⊤}) = r '' {a | a.1 ∈ T.ring_hom_agreement_on_vanishing_elements V ⊤}
structure polynomial_function_family : Prop where
  pb : rho_structure s g Φ
  index_to_variable : ∃ w, m.height_bound_system V w ∧ m'.height_bound_system V (make_tuple Φ w) ∧ ∀ a' a b, φ (r' a') * r b = r a ↔ w.valuation (T.ι (Φ a'.1 * b.1 - a.1)) < 1
  gl_int_to_matrix_R : isomorphism_data_affine_map_intertwining r r' φ p
  ins : (∀ y, y ^ p ∈ φ.range) ∧ ¬ Function.Surjective φ
  int : ∀ i, IsIntegral (m'.A V ⊤) (Φ.symm (m.z i))
  reg : ∀ γ ∈ m.Γ, ∀ γ' ∈ m'.Γ, ∀ Φ' x I τ, rho_structure s (γ' * g * γ) Φ' → bounded_spectrum_degree m V x I τ → m'.triplet_structure V (s • (γ' * g * γ) • x) →
    ultraproduct_valuation_hierarchy Φ' r r' φ τ
def universal_property_at_level_3 (P : ∀ (T : structure_equiv_lift) (m m' : T.main_structure_graded_algebra_evaluation_complex) (V : ValuationSubring ℂ) (_ : ℕ) (κ κ' : Type) [Field κ] [Field κ'],
    (m.A V ⊤ →+* κ) → (m'.A V ⊤ →+* κ') → Prop) : Prop := ∀ T m m' V p (κ κ' : Type) [Field κ] [Field κ'] r r',
  hypothesis_structure_nonzero_weights m V p → hypothesis_structure_nonzero_weights m' V p → divisibility_structure r → divisibility_structure r' → P T m m' V p κ κ' r r'
def ring_closure_property : Prop := ∀ (T : structure_equiv_lift) (m m' : T.main_structure_graded_algebra_evaluation_complex) V p s g Φ, main_hypothesis_bundle_derivations_valuations_frobenius m m' V p s g Φ → (∀ i, IsIntegral (m'.A V ⊤) (Φ.symm (m.z i))) →
  ∀ f, T.ι f ∈ morphism_data_spectral_diophantine_framework T ⊤ (.range m.z ∪ twist_unit m' Φ) → (∀ w, m'.height_bound_system V (make_tuple Φ w) → (∃ i, w.valuation (T.ι (m.z i)) = 1) →
    m.height_bound_system V w ∧ T.ι f ∈ w ∧ auxiliary_structure_hypotheses_transcendence_flatness_framework V fun K π => ∀ y ∈ morphism_data_spectral_diophantine_framework T K (.range m.z ∪ twist_unit m' Φ), y ∈ w →
      ∃ a ∈ morphism_data_spectral_diophantine_framework T K (.range m.z), w.valuation (y - a) ≤ w.valuation (small_nats_distinct_mod_p_private T π)) →
  ∀ x I τ, bounded_spectrum_degree m V x I τ → m'.triplet_structure V (s • g • x) → lifting_data_pade_approximation_main V (τ f)
def is_bounded_degree_poly_eval : Prop := universal_property_at_level_3 fun _ m m' V p _ _ _ _ r r' => ∀ s g Φ s' Φ' x x', main_hypothesis_bundle_derivations_valuations_frobenius m m' V p s g Φ → main_hypothesis_bundle_derivations_valuations_frobenius m' m V p s' g⁻¹ Φ' →
  bounded_by_s_class m m' V s g x → bounded_by_s_class m' m V s' g⁻¹ x' → ∃ φ, polynomial_function_family p s g Φ r r' φ
def composition_compatibility : Prop := universal_property_at_level_3 fun T m m' V _ _ κ' _ _ r r' => ∀ (m'' : T.main_structure_graded_algebra_evaluation_complex) (type_var : Type) [Field type_var] (r'' : m''.A V ⊤ →+* type_var)
  s g Φ φ x I τ Φ' (φ' : type_var →+* κ') I' τ', rho_structure s g Φ → bounded_spectrum_degree m V x I τ → ultraproduct_valuation_hierarchy Φ r r' φ τ → bounded_spectrum_degree m' V (s • g • x) I' τ' →
    ultraproduct_valuation_hierarchy Φ' r' r'' φ' τ' → ultraproduct_valuation_hierarchy (Φ'.trans Φ) r r'' (φ.comp φ') τ
def embedding_continuity : Prop := minimal_model_quantifier fun T m V _ => ∀ w, m.height_bound_system V w → ∀ E : Finset T.R, (∀ f ∈ E, T.ι f ∈ w) → ∃ a : m.A V ⊤,
  a ∉ m.closure_transfer_across_spans V ⊤ ∧ ∀ x, (∀ i, T.ev x (m.z i) ∈ V) → V.valuation (T.ev x a.1) = 1 → ∃ γ ∈ m.Γ, ∀ f ∈ E, T.ev (γ • x) f ∈ V ∧
    (V.valuation (T.ev (γ • x) f) < 1 ↔ w.valuation (T.ι f) < 1)

def prime_span_is_prime {σ R : Type} [CommRing R] (i : σ) (F : MvPowerSeries σ R) : MvPowerSeries σ R :=
  fun μ => (μ i + 1) * coeff (μ + .single i 1) F
structure jacobian_criterion_structure (c : m.κ →₀ ℕ) (I : separating_model_data m) (D : Fin (T.n + 1) → Derivation ℤ κ κ) : Prop where
  dual : (of fun i b => D i (r (one_point_measure_def m V (I b)))) = 1
  span : ∀ (L : Type) [Field L] (χ : κ →+* L) (δ : κ →+ L), (∀ a b, δ (a * b) = χ a * δ b + χ b * δ a) →
    ∀ y, δ y = ∑ i, δ (r (one_point_measure_def m V (I i))) * χ (D i y)
  jac : ∀ (I' : separating_model_data m) (J J' : m.A V ⊤), J.1 = m.J I → J'.1 = m.J I' → r J' = r J * (of fun i b => D i (r (one_point_measure_def m V (I' b)))).det ^ T.k
  euler_operator : ∀ j y, hat_map_def r j y → ∑ i, r (one_point_measure_def m V (I i)) * D i y = j * y
  ker : ∀ y, (∀ i, D i y = 0) ↔ ∃ y', y = y' ^ p
  reg : ∀ i (a h : m.A V ⊤), h.1 = h_lift_zmod m c I → ∃ (N : ℕ) (b : m.A V ⊤), r h ^ N * D i (r a) = r b ∧ ∀ x τ, T.ev x h.1 ≠ 0 →
    tau_condition m x I τ → τ h.1 ^ N * prime_span_is_prime i (τ a.1) = τ b.1
def frobenius_kernel_criterion_derivations_valuations_frobenius_3 : Prop := ∀ (κ : Type) [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p] (r : ℕ) (y : Fin r → κ)
  (D : Fin r → Derivation ℤ κ κ), (of fun i b => D i (y b)) = 1 →
    LinearIndependent (frobenius κ p).fieldRange (fun a : Fin r → Fin p => ∏ i, y i ^ (a i).1) ∧
    ((∀ δ : Derivation ℤ κ κ, (∀ b, δ (y b) = 0) → δ = 0) → ∀ x, (∀ i, D i x = 0) → ∃ x', x = x' ^ p)
def jacobian_existence_property : Prop := universal_property_at_level_3 fun T m _ V p _ _ _ _ r _ => T.galois_invariance_graded_algebra_evaluation_complex → ∀ c ∈ m.χ, ∀ I (h : m.A V ⊤), h.1 = h_lift_zmod m c I → r h ≠ 0 → ∃ D, jacobian_criterion_structure p r c I D
def m_def_14 : Prop := universal_property_at_level_3 fun _ m _ V _ κ _ _ _ r _ => ∀ c ∈ m.χ, ∀ I (h : m.A V ⊤), h.1 = h_lift_zmod m c I → ∀ b : κ,
  (∀ O : ValuationSubring κ, (∀ a, r a ∈ O) → O.valuation (r h) = 1 → (∀ y ∈ O, ∃ a a', O.valuation (r a') = 1 ∧ y * r a' = r a) →
    b ∈ O) → ∃ (N : ℕ) (a : m.A V ⊤), r h ^ (N + 1) * b = r a
def homogeneous_polynomial_ratio_decomposition : Prop := universal_property_at_level_3 fun T m m' V _ κ κ' _ _ r r' => T.galois_invariance_graded_algebra_evaluation_complex → m.integrality_expansion V → m'.integrality_expansion V → ∀ χ : κ' →+* κ, isomorphism_data_affine_map_intertwining r r' χ 1 →
  ∃ θ, θ ≠ 0 ∧ hat_map_def r 0 θ ∧ ∀ j, r.IsIntegralElem (θ * χ (r' (one_point_measure_def m' V j)))
def lift_decomposition_property : Prop := universal_property_at_level_3 fun T m m' V p κ κ' _ _ r r' => T.galois_invariance_graded_algebra_evaluation_complex → m.integrality_expansion V → m'.integrality_expansion V → ∀ φ : κ' →+* κ, isomorphism_data_affine_map_intertwining r r' φ (p ^ T.n) →
  (∀ j l, ∃ y, φ (r' (one_point_measure_def m' V j) / r' (one_point_measure_def m' V l)) = y ^ p) → ∃ χ : κ' →+* κ, isomorphism_data_affine_map_intertwining r r' χ 1 ∧ (∀ y, hat_map_def r' 0 y → χ y ^ p = φ y) ∧
    (∀ j, r.IsIntegralElem (χ (r' (one_point_measure_def m' V j)))) ∧ ∀ i, (χ.comp r').IsIntegralElem (r (one_point_measure_def m V i))
def bounded_degree_integrality : Prop := ∀ (T : structure_equiv_lift) (m : T.main_structure_graded_algebra_evaluation_complex) K π s, m.filtration_submodule_set K → ∃ (d : ℕ) (D : T.R), T.cyclic_vector_property_cartan_subalgebra_spectral d D ∧ ∀ K' V p, K ≤ K' → m.filtration_submodule_set K' →
  m.good_function_structure_probabilistic_independence_bounds V K' π s p → ∀ (κ : Type) [Field κ] (r : m.A V ⊤ →+* κ), divisibility_structure r → ∃ D' : m.A V ⊤, D'.1 = D ∧ r D' ≠ 0 ∧
    ∀ j b, hat_map_def r j b → r.IsIntegralElem b → ∃ a : m.A V ⊤, T.cyclic_vector_property_cartan_subalgebra_spectral (d + j) a.1 ∧ r D' * b = r a
def small_valuation_membership (m : T.main_structure_graded_algebra_evaluation_complex) (V : ValuationSubring ℂ) (d : ℕ) (S : Set T.X) : Prop :=
  ∀ a : m.A V ⊤, T.cyclic_vector_property_cartan_subalgebra_spectral d a.1 → (∀ x ∈ S, V.valuation (T.ev x a.1) < 1) → a ∈ m.closure_transfer_across_spans V ⊤
def finite_witness_existence_derivations_valuations_frobenius : Prop := ∀ (T : structure_equiv_lift) (m : T.main_structure_graded_algebra_evaluation_complex) (d : ℕ) (S : Set T.X), (∀ x ∈ S, m.rational_point_def algebraic_closure_Q_in_C x) →
  (∀ f ∈ T.span_implies m.Γ, T.cyclic_vector_property_cartan_subalgebra_spectral d f → (∀ x ∈ S, T.ev x f = 0) → f = 0) →
    ∃ S₀ ⊆ S, S₀.Finite ∧ holds_for_all_large_primes_def fun _ V => small_valuation_membership m V d S₀ ∧ ∀ x ∈ S₀, m.triplet_structure V x
def structure_main_conditions (m : T.main_structure_graded_algebra_evaluation_complex) (x : T.X) (v : Fin T.n → T.R →ₗ[algebraic_closure_Q_in_C] ℂ) : Prop := (∀ i f f', v i (f * f') = T.ev x f * v i f' + T.ev x f' * v i f) ∧
  ∀ (c₀ : ℂ) (c : Fin T.n → ℂ), (∀ j, c₀ * T.ev x (m.z j) + ∑ i, c i * v i (m.z j) = 0) → c = 0
structure compatible_family_truncated_gauge_approximation (r : m.A V ⊤ →+* κ) (x : T.X) (s : Fin T.n → ℂˣ) (δ : Fin T.n → T.G) (Φ : Fin T.n → T.R ≃ₐ[algebraic_closure_Q_in_C] T.R)
    (φ : Fin T.n → κ →+* κ) : Prop where
  pf : ∀ j, polynomial_function_family p (s j) (δ j) (Φ j) r r (φ j)
  fix : m.triplet_structure V x ∧ ∀ j, s j • δ j • x = x ∧ ∀ i, Commute (δ i) (δ j)
  tg : ∃ (v : _) (l : Fin T.n → Fin T.n → ℂ), structure_main_conditions m x v ∧ ∀ j i, (∀ f, v i (Φ j f) = l j i * v i f) ∧
    V.valuation (l j i) = if i = j then V.valuation p else 1
def commuting_product_pth_power_condition : Prop := universal_property_at_level_3 fun T m _ V p _ _ _ _ r _ => T.galois_invariance_graded_algebra_evaluation_complex → ∀ x s δ Φ φ, compatible_family_truncated_gauge_approximation p r x s δ Φ φ → (∀ i j, Commute (φ i) (φ j)) ∧
  isomorphism_data_affine_map_intertwining r r (List.ofFn φ).prod (p ^ T.n) ∧ ∀ j l, ∃ y, (List.ofFn φ).prod (r (one_point_measure_def m V j) / r (one_point_measure_def m V l)) = y ^ p
def extension_step_statement : Prop := universal_property_at_level_3 fun T m _ V p _ _ _ _ r _ => T.galois_invariance_graded_algebra_evaluation_complex → m.integrality_expansion V → ∀ x s δ Φ φ, compatible_family_truncated_gauge_approximation p r x s δ Φ φ → ∀ (d : ℕ) (D : m.A V ⊤) S,
  r D ≠ 0 → (∀ b, hat_map_def r 1 b → r.IsIntegralElem b → ∃ a : m.A V ⊤, T.cyclic_vector_property_cartan_subalgebra_spectral (d + 1) a.1 ∧ r D * b = r a) → small_valuation_membership m V (d + 2) S →
  (∀ y ∈ S, m.triplet_structure V y ∧ (∀ i, V.valuation (T.ev y (m.z i) ^ p - T.ev y (m.z i)) < 1) ∧
    ∀ j, ∃ γ ∈ m.Γ, ∃ γ' ∈ m.Γ, s j • (γ' * δ j * γ) • y = y) →
  ∀ j l, (List.ofFn φ).prod (r (one_point_measure_def m V j) / r (one_point_measure_def m V l)) = (r (one_point_measure_def m V j) / r (one_point_measure_def m V l)) ^ p

end almost_complex_lattice_automorphic.derivations_valuations_frobenius
