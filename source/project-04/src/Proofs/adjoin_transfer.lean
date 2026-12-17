import Proofs.valuation_ring_extension
import Proofs.valuation_transcendence_adjoin
set_option autoImplicit false

open MvPolynomial Set IntermediateField GT

namespace derivation_approximation_framework.wronskian_derivation_frames

theorem generic_transfer_principle (monomial_weight : derivation_approximation_framework.valuation_subring_existence_derivation_approximation_framework) (valuation_extension_property_instance : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) (sub : derivation_approximation_framework.height_transfer_through_algebraic_map_derivation_approximation_framework) (linear_form_in_pi_rho : derivation_approximation_framework.valuation_ring_extension_property_derivation_approximation_framework) {k Ω R L ι ν μ : Type} [Field k] [IsAlgClosed k] [CharZero k]
    [Field Ω] [Field R] [Field L] [Finite ι] [Finite ν] [Finite μ] [Algebra k Ω] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L]
    [Algebra Ω R] [Algebra R L] [Algebra k R] [IsScalarTower Ω R L] [IsScalarTower k R L] [IsScalarTower k Ω R]
    (c : ι → Ω) (top : adjoin k (range c) = ⊤) (ξ : ν → L) (e : μ → ν) (η : μ → R) (scaled_R_element : adjoin Ω (range η) = ⊤)
    (hη : ∀ m, algebraMap R L (η m) = ξ (e m)) :
    ∃ s : MvPolynomial ι k, aeval c s ≠ 0 ∧ ∀ (c' : ι → k) (L' : Type) [Field L'] [Algebra k L'] (index_map_x : ν → L'), aeval c' s ≠ 0 →
      (∀ Q : MvPolynomial (ι ⊕ ν) k, aeval (Sum.elim (algebraMap Ω L ∘ c) ξ) Q = 0 → aeval (Sum.elim (algebraMap k L' ∘ c') index_map_x) Q = 0) →
      (∀ x : ν → k, (∀ Q : MvPolynomial (ι ⊕ ν) k, aeval (Sum.elim (algebraMap Ω L ∘ c) ξ) Q = 0 → aeval (Sum.elim c' x) Q = 0) →
        ∀ P : MvPolynomial ν k, aeval index_map_x P = 0 → aeval x P = 0) → transcendence_basis_derivation_property k (adjoin k (range (index_map_x ∘ e))) → transcendence_basis_derivation_property Ω R := by
  classical
  obtain ⟨Y, hY⟩ := valuation_transcendence_adjoin_properties.basis_repr_decomposition η scaled_R_element
  obtain ⟨Z, morphism_evaluation_at_points⟩ := valuation_transcendence_adjoin_properties.basis_repr_decomposition c top
  have := Fintype.ofFinite Y
  have := Fintype.ofFinite Z
  obtain ⟨s, s0, h⟩ := valuation_transcendence_adjoin_properties.pre c top ξ e η hη (Subtype.val : Y → μ) hY.1
  refine ⟨s, s0, fun c' L' _ _ index_map_x s1 spec cone_set gt => ?_⟩
  obtain ⟨h0, h1, h2⟩ := h c' L' index_map_x s1 spec cone_set
  by_cases eq : ∀ i, c i = algebraMap k Ω (c' i)
  · obtain ⟨j, hj⟩ := valuation_transcendence_adjoin_properties.lift (index_map_x ∘ e) η (h1 eq)
    exact sub k Ω R _ j gt (valuation_transcendence_adjoin_properties.fg_submodule_scaling scaled_R_element) (valuation_transcendence_adjoin_properties.algebraic_identity_TEPQ hY _ fun o => subset_adjoin _ _ (hj _))
  obtain ⟨A, a, spec_inclusion_localization, upper_half_digit, a0, ia, hA⟩ := valuation_transcendence_adjoin_properties.sequence_term c c' h0 (not_forall.1 eq)
  obtain ⟨h_valuation_subring_5, t, i, d₀, lambda_slope, va⟩ := monomial_weight k Ω (valuation_transcendence_adjoin_properties.fg_submodule_scaling top) Z _ A a morphism_evaluation_at_points spec_inclusion_localization upper_half_digit a0 ia
  obtain ⟨O, lt, hO, N, U⟩ := h2 h_valuation_subring_5 (fun x => lambda_slope (A.algebraMap_mem x)) (hA h_valuation_subring_5 lambda_slope va)
  have d : transcendence_basis_special_element k O (Sum.elim (algebraMap Ω R ∘ t) fun j : Y => η j) (.inl i) :=
    ⟨valuation_transcendence_adjoin_properties.basis_2 d₀.1 hY, lt _ d₀.2.1, U Z t i d₀.2.2⟩
  have cubic_polynomial_derivation_existence_localization : field_extension_finitely_generated k R := valuation_transcendence_adjoin_properties.fg_transitivity_top (valuation_transcendence_adjoin_properties.fg_submodule_scaling top) (valuation_transcendence_adjoin_properties.fg_submodule_scaling scaled_R_element)
  obtain ⟨height_data_distance, valuation_subring_from_family, -, -, -, reduction_mod_W⟩ := valuation_extension_property_instance k R cubic_polynomial_derivation_existence_localization (Z ⊕ Y) O _ _ d
  obtain ⟨S, _, _, φ, value_group_s, lo, hc, ev⟩ := valuation_transcendence_adjoin_properties.project_2 (σ := μ) height_data_distance.2
  obtain ⟨element_of_S_j, tsum_power_series⟩ := reduction_mod_W S φ (fun o => φ ⟨_, valuation_subring_from_family o.1⟩) value_group_s lo hc fun o => ⟨_, rfl⟩
  obtain ⟨j, hj⟩ := valuation_transcendence_adjoin_properties.lift (index_map_x ∘ e) (fun m => φ ⟨η m, hO m⟩) fun P => (ev η hO P).trans (N P)
  refine linear_form_in_pi_rho k Ω R S Z Y t _ i O φ (fun o => φ ⟨_, valuation_subring_from_family (.inl o.1)⟩) cubic_polynomial_derivation_existence_localization d₀.1 d value_group_s lo hc (fun o => ⟨_, rfl⟩)
    (sub k _ S _ j gt (valuation_transcendence_adjoin_properties.fg_top_descends element_of_S_j) (valuation_transcendence_adjoin_properties.algebraic_identity_TEPQ tsum_power_series _ ?_))
  rintro ⟨o | o, n⟩
  · have m : φ ⟨_, valuation_subring_from_family (.inl o)⟩ ∈ adjoin k (range fun o : {j // j ≠ i} => φ ⟨_, valuation_subring_from_family (.inl o.1)⟩) :=
      subset_adjoin k _ ⟨⟨o, fun z => n (congrArg _ z)⟩, rfl⟩
    exact IntermediateField.algebraMap_mem _ (⟨_, m⟩ : adjoin k (range fun o : {j // j ≠ i} => φ ⟨_, valuation_subring_from_family (.inl o.1)⟩))
  · exact subset_adjoin _ _ (hj o)

theorem adjoin_transfer_main (monomial_weight : derivation_approximation_framework.valuation_subring_existence_derivation_approximation_framework) (valuation_extension_property_instance : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) (sub : derivation_approximation_framework.height_transfer_through_algebraic_map_derivation_approximation_framework) (linear_form_in_pi_rho : derivation_approximation_framework.valuation_ring_extension_property_derivation_approximation_framework) : derivation_approximation_framework.adjoin_transfer_property_derivation_approximation_framework := by
  intro k _ _ _ L ι ν μ _ _ _ _ _ c ξ e
  obtain ⟨_, _, -⟩ := valuation_transcendence_adjoin_properties.predicate_closed_under_iterate (adjoin k (range c)) (adjoin (adjoin k (range c)) (range (ξ ∘ e)))
  obtain ⟨s, s0, h⟩ := generic_transfer_principle monomial_weight valuation_extension_property_instance sub linear_form_in_pi_rho (k := k) (L := L) _ (valuation_transcendence_adjoin_properties.gen c) ξ e _
    (valuation_transcendence_adjoin_properties.gen (k := adjoin k (range c)) (ξ ∘ e)) fun _ => rfl
  have mem : ∀ {σ M : Type} [Field M] [Algebra k M] (y : σ → M) (P : MvPolynomial σ k), P ∈ reduction_valuation_roth.witt_ideal k y ↔ aeval y P = 0 :=
    fun _ _ => RingHom.mem_ker
  refine ⟨s, fun z => s0 ?_, fun c' L' _ _ index_map_x s1 spec cone_set gt => h c' L' index_map_x (fun z => s1 ((mem _ _).2 z))
    (fun Q z => (mem _ Q).1 (spec ((mem _ Q).2 z)))
    (fun x hx P z => (mem _ P).1 (cone_set x (fun Q m => (mem _ Q).2 (hx Q ((mem _ Q).1 m))) ((mem _ P).2 z))) gt⟩
  rw [← _root_.map_eq_zero (algebraMap (adjoin k (range c)) L), ← aeval_algebraMap_apply]
  exact (mem _ _).1 z

end derivation_approximation_framework.wronskian_derivation_frames
