import Proofs.derivation_valuation_bounds_4
import Proofs.monomial_vanishing_derivations
import Proofs.vanishing_derivations

namespace bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction.derivation_lifts_and_valuation_bounds

open bounded_height_framework.reduced_basis_valuation

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F]

noncomputable def lift (hP : derivation_extension_and_trace) (X : Frame Ω F) (p : Derivation ℤ Ω Ω × F) :
    Derivation ℤ F F :=
  ((hP Ω F X).1 p.1 p.2).exists.choose

theorem lift_specification (hP : derivation_extension_and_trace) (X : Frame Ω F) (p : Derivation ℤ Ω Ω × F) :
    good_element_condition_growth_sequence_moments p.1 (lift hP X p) ∧ lift hP X p X.x = p.2 :=
  ((hP Ω F X).1 p.1 p.2).exists.choose_spec

theorem lift_uniqueness_derivation_lie_algebra (hP : derivation_extension_and_trace) (X : Frame Ω F) {d : Derivation ℤ Ω Ω} {a : Derivation ℤ F F}
    (h : good_element_condition_growth_sequence_moments d a) : a = lift hP X (d, a X.x) :=
  ((hP Ω F X).1 d (a X.x)).unique ⟨h, rfl⟩ (lift_specification hP X (d, a X.x))

noncomputable def lift_linear_x (hP : derivation_extension_and_trace) (X : Frame Ω F) :
    (Derivation ℤ Ω Ω × F) →ₗ[Ω] Derivation ℤ F F where
  toFun := lift hP X
  map_add' p q := by
    refine ((hP Ω F X).1 (p.1 + q.1) (p.2 + q.2)).unique (lift_specification hP X (p + q))
      ⟨fun z => ?_, ?_⟩
    · rw [Derivation.add_apply, (lift_specification hP X p).1 z, (lift_specification hP X q).1 z,
        Derivation.add_apply, map_add]
    · rw [Derivation.add_apply, (lift_specification hP X p).2, (lift_specification hP X q).2]
  map_smul' c p := by
    show lift hP X (c • p) = c • lift hP X p
    refine ((hP Ω F X).1 (c • p.1) (c • p.2)).unique (lift_specification hP X (c • p))
      ⟨fun z => ?_, ?_⟩
    · rw [Derivation.smul_apply, (lift_specification hP X p).1 z, Derivation.smul_apply, Algebra.smul_def,
        smul_eq_mul, map_mul]
    · rw [Derivation.smul_apply, (lift_specification hP X p).2]

def derivation_submodule_vanishing (hL : conjecture_bundle_reduced_basis_valuation) : Submodule Ω (Derivation ℤ F F) where
  carrier := {a | ∀ Q : valuation_subring_data_reduced_basis_valuation Ω F, Q.upper_tail_sup 0 (a Q.frame_K_of_other_place)}
  add_mem' {a b} ha hb Q := by
    rw [Derivation.add_apply]
    exact hL.multiplicative_to_additive_valuation Ω F Q 0 _ _ (ha Q) (hb Q)
  zero_mem' Q := by
    rw [Derivation.zero_apply]
    exact Q.zero_base_valuation_arithmetic_laurent_series 0
  smul_mem' c a ha Q := by
    rw [Derivation.smul_apply, Algebra.smul_def]
    simpa using Q.field_valuation_mul hL.valuation_log_index_multiplicative_height_valuation_decompositio (Q.zero_algebraMap hL.trivial_on_base c) (ha Q)

variable [Algebra ℂ Ω]

noncomputable def grid_pairs (hL : conjecture_bundle_reduced_basis_valuation) (hP : derivation_extension_and_trace) (X : Frame Ω F) :
    Submodule Ω (vanishing_derivations_submodule Ω × F) :=
  (derivation_submodule_vanishing hL).comap ((lift_linear_x hP X).comp ((vanishing_derivations_submodule Ω).subtype.prodMap LinearMap.id))

theorem pair_in_index_finset (hL : conjecture_bundle_reduced_basis_valuation) (hP : derivation_extension_and_trace) (X : Frame Ω F) (p : vanishing_derivations_submodule Ω × F) :
    p ∈ grid_pairs hL hP X ↔ lift hP X ((p.1 : Derivation ℤ Ω Ω), p.2) ∈ derivation_submodule_vanishing (Ω := Ω) (F := F) hL :=
  Iff.rfl

omit [Algebra ℂ Ω] in
theorem lift_zero_fiber_mem (hL : conjecture_bundle_reduced_basis_valuation) (hP : derivation_extension_and_trace) (X : Frame Ω F) {f : F}
    (hf : f ∈ X.R (-1) 0) : lift hP X (0, f) ∈ derivation_submodule_vanishing (Ω := Ω) (F := F) hL := by
  set e : Derivation ℤ F F := f • X.D.restrictScalars ℤ with e_def
  have he : good_element_condition_growth_sequence_moments (0 : Derivation ℤ Ω Ω) e := fun c => by simp [e]
  have hex : e X.x = f := by simp [e, X.hD]
  have h := lift_uniqueness_derivation_lie_algebra hP X he
  rw [hex] at h
  rw [← h]
  intro Q
  have hz := Q.valuation_uniformizer_val hL.h_val_surjective
  obtain ⟨-, hK⟩ := X.frame_derivative_and_K_identity hL.trivial_on_base hL.exists_derivation_unit hL.derivation_scaling_value hL.frame_k_formula Q hz
  have lin_indep := (hL.valuation_ring_membership Ω F _ f).mp hf Q
  simp only [Finsupp.smul_apply, add_zero, smul_eq_mul, neg_one_mul, neg_neg, hK] at lin_indep
  have h2 := Q.field_valuation_mul hL.valuation_log_index_multiplicative_height_valuation_decompositio lin_indep (Or.inr le_rfl : Q.upper_tail_sup (Q.to_fin_conversion (X.D Q.frame_K_of_other_place)) (X.D Q.frame_K_of_other_place))
  simpa [e] using h2

theorem laplacian_kernel_finrank_le_one (hL : conjecture_bundle_reduced_basis_valuation) (hP : derivation_extension_and_trace) (X : Frame Ω F)
    [Module.Finite Ω (vanishing_derivations_submodule Ω)] [Module.Finite Ω (grid_pairs hL hP X)]
    (θ : Derivation ℤ Ω Ω →ₗ[Ω] X.R 2 0 →ₗ[Ω] Ω)
    (hθ : ∀ d, θ d = 0 ↔ ∃ a, good_element_condition_growth_sequence_moments d a ∧ ∀ P : valuation_subring_data_reduced_basis_valuation Ω F, P.upper_tail_sup 0 (a P.frame_K_of_other_place)) :
    Module.finrank Ω (LinearMap.ker (θ.domRestrict (vanishing_derivations_submodule Ω))) +
      Module.finrank Ω (X.R (-1) 0) ≤ Module.finrank Ω (grid_pairs hL hP X) := by
  set fs : grid_pairs hL hP X →ₗ[Ω] vanishing_derivations_submodule Ω :=
    (LinearMap.fst Ω (vanishing_derivations_submodule Ω) F).comp (grid_pairs hL hP X).subtype with bilinear_form_sub_left
  have hrn := LinearMap.finrank_range_add_finrank_ker fs
  have h1 : LinearMap.ker (θ.domRestrict (vanishing_derivations_submodule Ω)) ≤ LinearMap.range fs := by
    intro d hd
    rw [LinearMap.mem_ker, LinearMap.domRestrict_apply] at hd
    obtain ⟨a, ha, hreg⟩ := (hθ d).mp hd
    refine ⟨⟨(d, a X.x), ?_⟩, rfl⟩
    rw [pair_in_index_finset, ← lift_uniqueness_derivation_lie_algebra hP X ha]
    exact hreg
  set j : X.R (-1) 0 →ₗ[Ω] grid_pairs hL hP X :=
    ((LinearMap.inr Ω (vanishing_derivations_submodule Ω) F).comp (X.R (-1) 0).subtype).codRestrict (grid_pairs hL hP X)
      (fun f => lift_zero_fiber_mem hL hP X f.2) with hj
  have h_ring_hom_inj : Function.Injective j := by
    intro f f' h
    have := congrArg (fun p : grid_pairs hL hP X => p.1.2) h
    exact Subtype.ext this
  have h2 : LinearMap.range j ≤ LinearMap.ker fs := by
    rintro _ ⟨f, rfl⟩
    rfl
  have h3 := Submodule.finrank_mono h1
  have h4 := Submodule.finrank_mono h2
  rw [LinearMap.finrank_range_of_inj h_ring_hom_inj] at h4
  omega

theorem finrank_upper_bound_coprime (hL : conjecture_bundle_reduced_basis_valuation) (hP : derivation_extension_and_trace) (hD : derivation_nondegeneracy) (X : Frame Ω F)
    {m n : ℕ} {c : ℕ × ℕ → Ω} {x y : F} {P : valuation_subring_data_reduced_basis_valuation Ω F} (hX : X.x = x)
    (intertwining_structured_decomposition_partition_3 : quadratic_extension_data F m n c x y P) (hmn : m.Coprime n) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hgm : 2 * genus_2 Ω F ≤ m) (hgn : 2 * genus_2 Ω F ≤ n)
    (halg : Algebra.IsAlgebraic (IntermediateField.adjoin ℂ (c '' restrict_2 m n)) Ω) :
    Module.Finite Ω (grid_pairs hL hP X) ∧
      Module.finrank Ω (grid_pairs hL hP X) + 2 * genus_2 Ω F ≤ m + n + 3 := by
  have hxm := intertwining_structured_decomposition_partition_3.pole.1
  have h_y_pow_ne_zero := intertwining_structured_decomposition_partition_3.pole.2
  have hx0 : x ≠ 0 := fun h => by rw [h, P.valuation_alt_zero_maps_to_zero] at hxm; omega
  have hy0 : y ≠ 0 := fun h => by rw [h, P.valuation_alt_zero_maps_to_zero] at h_y_pow_ne_zero; omega
  have logHeight_nat_bound : ∀ (Q : valuation_subring_data_reduced_basis_valuation Ω F) (k : ℕ), Q.upper_tail_sup 0 (k : F) := fun Q k => by
    simpa using Q.zero_algebraMap hL.trivial_on_base (k : Ω)
  set L1 := bounded_element_submodule Ω (Finsupp.single P ((m + 1 : ℕ) : ℤ)) with complexification_tensor_lift
  set L2 := bounded_element_submodule Ω (Finsupp.single P ((n + 1 : ℕ) : ℤ)) with hL2
  set pade_approximation_main := bounded_element_submodule Ω (Finsupp.single P ((m + n : ℕ) : ℤ)) with pade_approx_main
  have hmem : ∀ (d : Derivation ℤ Ω Ω) (a : Derivation ℤ F F), good_element_condition_growth_sequence_moments d a → a ∈ derivation_submodule_vanishing (Ω := Ω) (F := F) hL →
      a x ∈ L1 ∧ a y ∈ L2 ∧ (n : F) * y * a x - (m : F) * x * a y ∈ pade_approximation_main := by
    intro d a hl hreg
    refine ⟨(hL.valuation_ring_membership Ω F _ _).mpr fun Q => ?_, (hL.valuation_ring_membership Ω F _ _).mpr fun Q => ?_,
      (hL.valuation_ring_membership Ω F _ _).mpr fun Q => ?_⟩ <;> by_cases hQ : Q = P
    · subst hQ
      rw [Finsupp.single_eq_same]
      exact Q.val_mono_valuation_algebraic_properties_3 (by push_cast; omega) (val_neg_degree_bound hL hl Q (hreg Q) hx0 hxm)
    · rw [Finsupp.single_eq_of_ne hQ, neg_zero]
      exact derivation_preserves_valuation_condition_derivation_lifts_and_valuation_bounds hL hl Q (hreg Q) (intertwining_structured_decomposition_partition_3.reg Q hQ).1
    · subst hQ
      rw [Finsupp.single_eq_same]
      exact Q.val_mono_valuation_algebraic_properties_3 (by push_cast; omega) (val_neg_degree_bound hL hl Q (hreg Q) hy0 h_y_pow_ne_zero)
    · rw [Finsupp.single_eq_of_ne hQ, neg_zero]
      exact derivation_preserves_valuation_condition_derivation_lifts_and_valuation_bounds hL hl Q (hreg Q) (intertwining_structured_decomposition_partition_3.reg Q hQ).2
    · subst hQ
      rw [Finsupp.single_eq_same]
      exact Q.val_mono_valuation_algebraic_properties_3 (by push_cast; omega) (derivation_valuation_identity_derivation_lifts_and_valuation_bounds hL hl Q (hreg Q) hx0 hy0 hxm h_y_pow_ne_zero)
    · rw [Finsupp.single_eq_of_ne hQ, neg_zero]
      have hxQ := (intertwining_structured_decomposition_partition_3.reg Q hQ).1
      have ih_witness := (intertwining_structured_decomposition_partition_3.reg Q hQ).2
      have h1 := Q.field_valuation_mul hL.valuation_log_index_multiplicative_height_valuation_decompositio (Q.field_valuation_mul hL.valuation_log_index_multiplicative_height_valuation_decompositio (logHeight_nat_bound Q n) ih_witness)
        (derivation_preserves_valuation_condition_derivation_lifts_and_valuation_bounds hL hl Q (hreg Q) hxQ)
      have h2 := Q.field_valuation_mul hL.valuation_log_index_multiplicative_height_valuation_decompositio (Q.field_valuation_mul hL.valuation_log_index_multiplicative_height_valuation_decompositio (logHeight_nat_bound Q m) hxQ)
        (derivation_preserves_valuation_condition_derivation_lifts_and_valuation_bounds hL hl Q (hreg Q) ih_witness)
      simp only [add_zero] at h1 h2
      exact Q.val_sub_valuation_algebraic_properties_3 hL.valuation_log_index_multiplicative_height_valuation_decompositio hL.multiplicative_to_additive_valuation h1 h2
  let derivation_linear : Derivation ℤ F F →ₗ[Ω] F :=
    { toFun := fun a => a y, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let h_psi_ne_zero_2 : grid_pairs hL hP X →ₗ[Ω] F × F :=
    LinearMap.prod ((LinearMap.snd Ω (vanishing_derivations_submodule Ω) F).comp (grid_pairs hL hP X).subtype)
      (derivation_linear.comp ((lift_linear_x hP X).comp (((vanishing_derivations_submodule Ω).subtype.prodMap LinearMap.id).comp
        (grid_pairs hL hP X).subtype)))
  have has_fderiv_at : ∀ p : grid_pairs hL hP X, h_psi_ne_zero_2 p = (p.1.2, lift hP X ((p.1.1 : Derivation ℤ Ω Ω), p.1.2) y) :=
    fun p => rfl
  have hx : ∀ p : grid_pairs hL hP X, lift hP X ((p.1.1 : Derivation ℤ Ω Ω), p.1.2) x = p.1.2 :=
    fun p => hX ▸ (lift_specification hP X _).2
  have opaque_X_property_from_group_data : ∀ p : grid_pairs hL hP X, h_psi_ne_zero_2 p ∈ L1.prod L2 := by
    intro p
    rw [has_fderiv_at, Submodule.mem_prod]
    obtain ⟨h1, h2, -⟩ := hmem _ _ (lift_specification hP X _).1 ((pair_in_index_finset hL hP X p.1).mp p.2)
    exact ⟨hx p ▸ h1, h2⟩
  let Ψ := h_psi_ne_zero_2.codRestrict (L1.prod L2) opaque_X_property_from_group_data
  have hinj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    have hp' : h_psi_ne_zero_2 p = 0 := congrArg Subtype.val hp
    rw [has_fderiv_at, Prod.mk_eq_zero] at hp'
    obtain ⟨rational_in_zmultiples_implies_zero, hay⟩ := hp'
    set a := lift hP X ((p.1.1 : Derivation ℤ Ω Ω), p.1.2)
    have hax : a x = 0 := (hx p).trans rational_in_zmultiples_implies_zero
    have hsum := derivation_preserves_monomial_vanishing (lift_specification hP X ((p.1.1 : Derivation ℤ Ω Ω), p.1.2)).1 intertwining_structured_decomposition_partition_3.eq hax hay
    have hc := coprime_monomial_independence hL P hx0 hy0 hmn hxm h_y_pow_ne_zero _ hsum
    have moller_character_formula := derivation_vanishing_on_algebraic_set_is_zero hD _ halg _ p.1.1.2 (by
      rintro _ ⟨q, hq, rfl⟩
      exact hc q hq)
    exact Subtype.ext (Prod.ext (Subtype.ext moller_character_formula) rational_in_zmultiples_implies_zero)
  have nonlattice_tuple_shift : Module.Finite Ω L1 := hL.h_finite_dim_7 Ω F _
  have h_minkowski_growth : Module.Finite Ω L2 := hL.h_finite_dim_7 Ω F _
  have h_cone_map_exists : Module.Finite Ω (L1.prod L2) := Module.Finite.equiv (Submodule.prodEquiv L1 L2).symm
  have h_finite_set_2 : Module.Finite Ω (grid_pairs hL hP X) := Module.Finite.of_injective Ψ hinj
  refine ⟨h_finite_set_2, ?_⟩
  obtain ⟨u, hu, hu'⟩ := torsion_point_exponential hL P (N := m) (by omega)
  have kernel_nonzero : LinearMap.range Ψ ≠ ⊤ := by
    intro htop
    have h_mem_13 : (⟨(u, 0), Submodule.mem_prod.mpr ⟨hu, L2.zero_mem⟩⟩ : L1.prod L2) ∈
        LinearMap.range Ψ := htop ▸ Submodule.mem_top
    obtain ⟨p, hp⟩ := h_mem_13
    have hp' : h_psi_ne_zero_2 p = (u, 0) := congrArg Subtype.val hp
    rw [has_fderiv_at, Prod.mk.injEq] at hp'
    obtain ⟨hf, hay⟩ := hp'
    obtain ⟨-, -, h3⟩ := hmem _ _ (lift_specification hP X _).1 ((pair_in_index_finset hL hP X p.1).mp p.2)
    rw [hay, hx p, hf, mul_zero, sub_zero] at h3
    have h_l_apply := (hL.valuation_ring_membership Ω F _ _).mp h3 P
    rw [Finsupp.single_eq_same] at h_l_apply
    have hu0 : u ≠ 0 := fun h => hu' (Or.inl h)
    have height_bounded_of_strict : P.to_fin_conversion u < -m := by
      by_contra h
      exact hu' (Or.inr (by omega))
    have hcz : CharZero Ω := (inferInstance : alg_closed_char_zero_with_transcendental_ext Ω F).char_zero_k
    have quadratic_form_real_part_nonnegativity : (n : Ω) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have H_product_rule : (n : F) * y * u = algebraMap Ω F (n : Ω) * (y * u) := by
      rw [map_natCast, mul_assoc]
    rw [H_product_rule] at h_l_apply
    rcases h_l_apply with h | h
    · rw [← H_product_rule] at h
      simp [hy0, hu0, show (n : F) ≠ 0 from by
        rw [← map_natCast (algebraMap Ω F)]; exact (map_ne_zero _).mpr quadratic_form_real_part_nonnegativity] at h
    · rw [P.valuation_algebra_map_smul hL.valuation_log_index_multiplicative_height_valuation_decompositio hL.trivial_on_base quadratic_form_real_part_nonnegativity, hL.valuation_log_index_multiplicative_height_valuation_decompositio Ω F P y u hy0 hu0, h_y_pow_ne_zero] at h
      push_cast at h
      omega
  have hlt := Submodule.finrank_lt kernel_nonzero
  rw [LinearMap.finrank_range_of_inj hinj, (Submodule.prodEquiv L1 L2).finrank_eq,
    Module.finrank_prod] at hlt
  have hr1 : (Module.finrank Ω L1 : ℤ) = (m + 1 : ℕ) + 1 - genus_2 Ω F :=
    rank_of_finsupp_module hL P (by push_cast; omega)
  have norm_inv_two_real_le_one : (Module.finrank Ω L2 : ℤ) = (n + 1 : ℕ) + 1 - genus_2 Ω F :=
    rank_of_finsupp_module hL P (by push_cast; omega)
  omega

end bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction.derivation_lifts_and_valuation_bounds
