import Proofs.hahn_series_algebra_map
import Proofs.germ_structure_implications

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.germ_structure_main_theorem

open coefficient_bundle (pair_with_step_bound)
open root_continuation_monodromy (root_continuity_axiom puiseux_root_resolution)
open coefficient_bundle (pair_with_step_bound)
open root_continuation_monodromy (root_continuity_axiom puiseux_root_resolution)
open Set Filter Topology Metric IsLocalRing Cone
open scoped LaurentSeries

namespace ring_hom_map_preservation

variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g : ℕ}

theorem polynomial_map_coeff (ρ : R →+* R') (y : R⸨X⸩) (n : ℤ) : (y.map ρ).coeff n = ρ (y.coeff n) := rfl

theorem map_map_composition_hahn_series_coefficients_and_embeddings (C : step_function_structure_matrix_step_filtration_foundations R g) (ρ : R →+* R') (ρ' : R' →+* R'') :
    (C.map ρ).map ρ' = C.map (ρ'.comp ρ) := rfl

theorem curve_map_id (C : step_function_structure_matrix_step_filtration_foundations R g) : C.map (RingHom.id R) = C := rfl

theorem map_mul' (ρ : R →+* R') (x y : R⸨X⸩) : (x * y).map ρ = x.map ρ * y.map ρ :=
  HahnSeries.map_mul (ρ : R →ₙ+* R')

theorem map_preserves_span_valuation_power_approximation (C : step_function_structure_matrix_step_filtration_foundations R g) (ρ : R →+* R') {y : R⸨X⸩}
    (hy : y ∈ Submodule.span R (Set.range C.f)) :
    y.map ρ ∈ Submodule.span R' (Set.range (C.map ρ).f) := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact Submodule.subset_span ⟨j, rfl⟩
  | zero =>
    have h : (0 : R⸨X⸩).map ρ = 0 := by ext n; simp
    rw [h]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    have h : (x + y).map ρ = x.map ρ + y.map ρ := by ext n; simp
    rw [h]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    have h : (a • x).map ρ = ρ a • x.map ρ := by ext n; simp
    rw [h]; exact Submodule.smul_mem _ _ hx

theorem map_preserves_surjectivity {C : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.good_hypotheses) (ρ : R →+* R') : (C.map ρ).good_hypotheses where
  card := hC.card
  range := hC.range
  one := by
    show (C.f 0).map ρ = 1
    rw [hC.one]; ext n
    rw [polynomial_map_coeff, HahnSeries.coeff_one, HahnSeries.coeff_one]
    split_ifs <;> simp
  zero j hj := by
    show (C.f j).map ρ = 0
    rw [hC.zero j hj]; ext n; simp
  valuation_subring_span_decomposition j hj i hi := by
    show ρ ((C.f j).coeff _) = _
    rw [hC.valuation_subring_span_decomposition j hj i hi]; split_ifs <;> simp
  mul i j := by
    show (C.f i).map ρ * (C.f j).map ρ ∈ _
    rw [← map_mul']
    exact map_preserves_span_valuation_power_approximation C ρ (hC.mul i j)

theorem subsingleton_ring_complex_trivial [Subsingleton R] (C : step_function_structure_matrix_step_filtration_foundations R g) : C.sub_equiv_mapped_inductive ∧ IsUnit C.derivative_product :=
  ⟨⟨HahnSeries.ext (funext fun _ => Subsingleton.elim _ _), fun _ _ _ => Subsingleton.elim _ _⟩,
    isUnit_of_subsingleton _⟩

theorem map_preserves_decomposition (cells : pair_with_step_bound) (hg : 0 < g) (ρ : R →+* R') (C : step_function_structure_matrix_step_filtration_foundations R g) {ι : Type}
    (C' : ι → step_function_structure_matrix_step_filtration_foundations R g) (hs : IsUnit (small g : R)) (hC : C.good_hypotheses) (group_action_jet_smoothness : C.parametrizes_all C') :
    (C.map ρ).parametrizes_all fun a => (C' a).map ρ := by
  refine ⟨fun a => ?_, fun L _ ρ' S b D hD => ?_⟩
  · obtain ⟨b, hb⟩ := group_action_jet_smoothness.1 a
    have hSt := (cells.unique_lift_x R g C hg hs hC).1 _ b (C' a) hb.1
    have h_decomposition_exists : (C.map ρ).transition_condition (C' a).cardinality_delta_norm_bounds (ρ ∘ b) ((C' a).map ρ) := hSt.2.2 R' ρ
    refine ⟨ρ ∘ b, h_decomposition_exists, ?_⟩
    by_cases hR' : Nontrivial R'
    · have : Nontrivial R := ρ.domain_nontrivial
      obtain ⟨P, m, hP⟩ := cells.poly_char_lifting R g C (C' a).cardinality_delta_norm_bounds hg hs hC
      have h1 := (hP R (RingHom.id R) b).1 ⟨C' a, by rw [curve_map_id]; exact hb⟩
      obtain ⟨C'', hC''⟩ : ∃ C'', (C.map ρ).valid_transition (C' a).cardinality_delta_norm_bounds (ρ ∘ b) C'' := by
        refine (hP R' ρ (ρ ∘ b)).2 ⟨?_, fun i => ?_⟩
        · have h := h1.1.map ρ
          rwa [MvPolynomial.eval₂_comp_left, RingHom.comp_id] at h
        · have h := congrArg ρ (h1.2 i)
          rwa [MvPolynomial.eval₂_comp_left, RingHom.comp_id, map_zero] at h
      have hs' : IsUnit (small g : R') := by simpa using hs.map ρ
      have he := ((cells.unique_lift_x R' g (C.map ρ) hg hs' (map_preserves_surjectivity hC ρ)).1 _ _ _
        hC''.1).2.1 _ h_decomposition_exists
      show ((C' a).map ρ).sub_equiv_mapped_inductive ∧ IsUnit ((C' a).map ρ).derivative_product
      rw [he]; exact hC''.2
    · have : Subsingleton R' := not_nontrivial_iff_subsingleton.mp hR'
      exact subsingleton_ring_complex_trivial _
  · rw [map_map_composition_hahn_series_coefficients_and_embeddings] at hD
    obtain ⟨a, rfl⟩ := group_action_jet_smoothness.2 L (ρ'.comp ρ) S b D hD
    exact ⟨a, rfl⟩

theorem existence_of_automorphism_decomposition (cells : pair_with_step_bound) (hg : 0 < g) {K : Type} [Field K] [CharZero K] (C : step_function_structure_matrix_step_filtration_foundations K g)
    (hC : C.good_hypotheses) (P : (K →+* K) → Prop)
    (hP : ∀ (L : Type) [Field L] [Algebra K L], FiniteDimensional K L →
      ∃ τ : L →+* K, P (τ.comp (algebraMap K L))) :
    ∃ τ : K →+* K, P τ ∧ ∃ (r : ℕ) (C' : Fin r → step_function_structure_matrix_step_filtration_foundations K g), (C.map τ).parametrizes_all C' := by
  have hs : IsUnit (small g : K) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have : FaithfulSMul K (AlgebraicClosure K) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr
      (algebraMap K (AlgebraicClosure K)).injective
  obtain ⟨T, hT⟩ := cells.finite_covering_descent_2 K (AlgebraicClosure K) g C hg hs hC
  let L := IntermediateField.adjoin K (T : Set (AlgebraicClosure K))
  have hfd : FiniteDimensional K L :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨r, C'', hC''⟩ := hT L.toSubalgebra (IntermediateField.subset_adjoin _ _)
  obtain ⟨τ, hτ⟩ := hP L hfd
  let i : L.toSubalgebra →+* L :=
    { toFun := fun x => ⟨x.1, x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hs' : IsUnit (small g : L.toSubalgebra) := by simpa using hs.map (algebraMap K L.toSubalgebra)
  have h := map_preserves_decomposition cells hg (τ.comp i) _ C'' hs' (map_preserves_surjectivity hC _) hC''
  rw [map_map_composition_hahn_series_coefficients_and_embeddings] at h
  exact ⟨τ.comp (algebraMap K L), hτ, r, _, h⟩

end ring_hom_map_preservation

theorem ring_hom_map_preservation : implication_chain_to_germ_structure_main_theorem_4 := by
  intro cells puiseux_root_resolution_theorem g hg
  refine ⟨fun R R' ι _ _ ρ C C' hs hC group_action_jet_smoothness => ring_hom_map_preservation.map_preserves_decomposition cells hg ρ C C' hs hC group_action_jet_smoothness,
    fun G C hC => ?_⟩
  obtain ⟨τ, ⟨N, hN, hτ⟩, r, C', h⟩ := ring_hom_map_preservation.existence_of_automorphism_decomposition cells hg C hC
    (fun τ => ∃ N > 0, G.tensor_extension_data N τ) fun L _ _ hfd => by
      obtain ⟨N, hN, τ, hτ⟩ := puiseux_root_resolution_theorem G L hfd
      exact ⟨τ, N, hN, hτ⟩
  exact ⟨N, hN, τ, r, C', hτ, h⟩

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.germ_structure_main_theorem
