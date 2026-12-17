import Proofs.diophantine_valuation_frame

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.diophantine_approximation_main_3

open Module reduced_basis_valuation IntermediateField NumberField special_subvariety_dynamical_conjectures main_approximation_theorem Polynomial
open smooth_proper_integral_curve (lindelof_integral scheme_pullback_condition quadratic_extension_data sum_log_height_coefficients)
open scoped Classical

namespace algebra_extension_pull

variable {F E : Type} [Field F] [Field E] [Algebra F dual_algebraic_closure_Q] [Algebra E dual_algebraic_closure_Q]

def pull (h : is_rational_over F ≤ is_rational_over E) (a : F) : E := Classical.choose (h (up a) ⟨a, rfl⟩)

lemma ring_hom_pullback_spec (h : is_rational_over F ≤ is_rational_over E) (a : F) :
    algebraMap E dual_algebraic_closure_Q (pull h a) = algebraMap F dual_algebraic_closure_Q a :=
  Classical.choose_spec (h (up a) ⟨a, rfl⟩)

def pair_shift (h : is_rational_over F ≤ is_rational_over E) : F →+* E where
  toFun := pull h
  map_one' := (algebraMap E dual_algebraic_closure_Q).injective (by rw [ring_hom_pullback_spec, map_one, map_one])
  map_mul' a b := (algebraMap E dual_algebraic_closure_Q).injective <| by
    rw [ring_hom_pullback_spec, map_mul, map_mul, ring_hom_pullback_spec, ring_hom_pullback_spec]
  map_zero' := (algebraMap E dual_algebraic_closure_Q).injective (by rw [ring_hom_pullback_spec, map_zero, map_zero])
  map_add' a b := (algebraMap E dual_algebraic_closure_Q).injective <| by
    rw [ring_hom_pullback_spec, map_add, map_add, ring_hom_pullback_spec, ring_hom_pullback_spec]

lemma lift_up_compat (h : is_rational_over F ≤ is_rational_over E) (a : F) : algebraMap E dual_algebraic_closure_Q (pair_shift h a) = algebraMap F dual_algebraic_closure_Q a :=
  ring_hom_pullback_spec h a

end algebra_extension_pull

theorem algebra_extension_pull : prop_long_chain_to := by
  intro orbit_separation h_extend_w hPL h_last_component_13 h_lower_bound_12 hUp h_symplectic_invariance h_one_le_prod h_exists_base h_intro_38 F _ _ C m hg hm
  obtain ⟨n, z, G, hG⟩ := h_one_le_prod F C
  obtain ⟨K, _, _, _, _, j, P, h_p_bound_3, -, -, -, log_height_rational_bound⟩ := h_exists_base F C n z G hG
  obtain ⟨X, s, N₀, b, no_w_ne_one⟩ := h_lower_bound_12 F K n P
  obtain ⟨B, hB⟩ := hUp F K n P X s N₀ m b no_w_ne_one hm
  have key : ∀ (E : Type) [Field E] [NumberField E] [Algebra F E] [Algebra E dual_algebraic_closure_Q]
      (C' : smooth_proper_integral_curve E) (p : C'.X ⟶ C.X), (∀ a : F, up (algebraMap F E a) = up a) →
      scheme_pullback_condition p →
      ∃ j' : C'.field →+* K, (∀ y, P.is_fixed E y ↔ y ∈ Set.range j') ∧
        height_bound_property_diophantine_approximation_main_8 E (Set.range j') X m (finrank ℚ E * B) ∧
        ∀ h, mordell_weil_height_bound C' m h ↔ height_bound_property_diophantine_approximation_main_8 E (Set.range j') X m h := by
    intro E _ _ _ _ C' p hcomp hp
    obtain ⟨j', hL', hR'⟩ := h_intro_38 F K C j h_p_bound_3 n P log_height_rational_bound E C' p hcomp hp
    have hFE : ∀ y, P.is_fixed F y → y ∈ Set.range j' := fun y hy =>
      (hR' y).1 (fun γ _ => hy γ (fun a => γ.commutes a))
    exact ⟨j', hR', hB E C' j' hL' hFE, fun h => h_symplectic_invariance E K C' j' hL' X m h (hFE _ no_w_ne_one.rat) hm⟩
  refine ⟨⟨finrank ℚ F * B, fun E _ _ _ C' p hp => ?_⟩, ?_⟩
  · have : Module.Finite F E := Module.Finite.of_restrictScalars_finite ℚ F E
    have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.of_finite F E
    let ι : E →ₐ[F] dual_algebraic_closure_Q := IsAlgClosed.lift
    let _ : Algebra E dual_algebraic_closure_Q := ι.toRingHom.toAlgebra
    obtain ⟨j', -, hvol, hiff⟩ := key E C' p (fun a => ι.commutes a) hp
    have hd : (finrank F E : ℝ) * (finrank ℚ F * B) = finrank ℚ E * B := by
      rw [← Module.finrank_mul_finrank ℚ F E]; push_cast; ring
    rw [hd]
    exact (hiff _).2 hvol
  · obtain ⟨r, f, h_indep_complement, h_spanning⟩ : ∃ (r : ℕ) (f : Fin r → K), LinearIndependent dual_algebraic_closure_Q f ∧
        Submodule.span dual_algebraic_closure_Q (Set.range f) = X.R m 0 := by
      have : FiniteDimensional dual_algebraic_closure_Q (X.R m 0) := orbit_separation.h_finite_dim_7 dual_algebraic_closure_Q K _
      let bs := Module.finBasis dual_algebraic_closure_Q (X.R m 0)
      refine ⟨_, fun i => (bs i : K), bs.linearIndependent.map' _ (Submodule.ker_subtype _), ?_⟩
      have : Set.range (fun i => (bs i : K)) = (X.R m 0).subtype '' Set.range bs := by
        rw [← Set.range_comp]; rfl
      rw [this, Submodule.span_image, bs.span_eq, Submodule.map_top, Submodule.range_subtype]
    obtain ⟨A, hA⟩ := h_last_component_13 N₀ (m * N₀ ^ 2 + N₀) m r 1 one_pos le_rfl hm
    obtain ⟨Z, morphism_evaluation_at_points⟩ := hA F K n P X s b f no_w_ne_one h_indep_complement h_spanning
    obtain ⟨E, _, _, _, hFE, h_pow_le_e⟩ := (hPL.plain F).2.1 Z
    obtain ⟨T, -⟩ := hPL.ext E
    obtain ⟨γ, γ', h_gamma_exists_5, -⟩ := morphism_evaluation_at_points E hFE h_pow_le_e T
    let _ : Algebra F E := (algebra_extension_pull.pair_shift hFE).toAlgebra
    have : Module.Finite F E := Module.Finite.of_restrictScalars_finite ℚ F E
    have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.of_finite F E
    obtain ⟨⟨C', p, hp⟩, -⟩ := h_extend_w F E C
    obtain ⟨j', hR', -, hiff⟩ := key E C' p (fun a => algebra_extension_pull.lift_up_compat hFE a) hp
    have h_set_eq_singleton : {y | P.is_fixed E y} = Set.range j' := Set.ext hR'
    rw [h_set_eq_singleton] at h_gamma_exists_5
    obtain ⟨V, hV⟩ : ∃ V : ℝ, ∀ h ∈ height_one_set C m, V ≤ (finrank F E : ℝ) * h :=
      ⟨_, fun h hh => (hiff _).1 (hh E C' p hp) r f γ γ' h_gamma_exists_5⟩
    have hpos : (0 : ℝ) < finrank F E := Nat.cast_pos.2 Module.finrank_pos
    refine ⟨V / finrank F E, fun h hh => ?_⟩
    rw [div_le_iff₀ hpos, mul_comm]
    exact hV h hh

end bounded_height_framework.scheme_height_bounds.diophantine_approximation_main_3
